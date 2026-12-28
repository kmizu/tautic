//! Web pages for the browser on the same computer.

mod catalog;
mod machine;
mod studio;
mod web;

pub use machine::{MachineApp, serve as serve_machine};
pub use studio::serve as serve_studio;
pub use web::{ENTRIES, serve as serve_web};

use std::net::Ipv4Addr;
use std::sync::mpsc;
use tautic_elab::json::Json;
use tautic_syntax::names::OWN;
use tiny_http::{Header, Request, Response, Server};

pub struct Question {
    pub method: String,
    /// Without escapes.
    pub path: String,
    /// What comes after `?`, as it was sent.
    pub query: String,
    pub body: String,
}

pub struct Reply {
    pub status: u16,
    pub headers: Vec<(&'static str, String)>,
    pub body: Vec<u8>,
}

impl Reply {
    pub fn new(status: u16, kind: &str, body: impl Into<Vec<u8>>) -> Reply {
        Reply { status, headers: vec![("Content-Type", kind.into())], body: body.into() }
    }

    pub fn json(status: u16, body: &Json) -> Reply {
        Reply::new(status, "application/json; charset=utf-8", body.compact().replace(OWN, ""))
    }

    pub fn with(mut self, header: &'static str, value: &str) -> Reply {
        self.headers.push((header, value.into()));
        self
    }
}

/// The place for the answer to one question. Another thread can give it.
pub struct Asked(Request);

impl Asked {
    pub fn answer(self, reply: Reply) {
        let mut response = Response::from_data(reply.body).with_status_code(reply.status);
        for (name, value) in &reply.headers {
            match Header::from_bytes(*name, value.as_bytes()) {
                Ok(header) => response.add_header(header),
                Err(()) => return self.answer(Reply::new(500, PLAIN, format!("Tautic WebServer error: invalid value of {name}"))),
            }
        }
        // The browser may be gone.
        let _ = self.0.respond(response);
    }
}

pub const PLAIN: &str = "text/plain; charset=utf-8";

/// The text without `%` escapes.
pub fn unescaped(text: &str) -> String {
    let (mut out, mut rest) = (vec![], text.as_bytes());
    while let [first, after @ ..] = rest {
        rest = after;
        let digit = |i: usize| after.get(i).and_then(|c| char::from(*c).to_digit(16));
        match (first, digit(0), digit(1)) {
            (b'%', Some(high), Some(low)) => {
                out.push((high * 16 + low) as u8);
                rest = &after[2..];
            }
            _ => out.push(*first),
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// The names and values of a query or of a form.
pub fn fields(query: &str) -> Vec<(String, String)> {
    let clean = |s: &str| unescaped(&s.replace('+', " "));
    query.split('&').filter_map(|pair| pair.split_once('=')).map(|(k, v)| (clean(k), clean(v))).collect()
}

fn read(request: &mut Request) -> std::io::Result<Question> {
    let mut body = vec![];
    request.as_reader().read_to_end(&mut body)?;
    let (path, query) = request.url().split_once('?').unwrap_or((request.url(), ""));
    Ok(Question {
        method: request.method().to_string(),
        path: unescaped(path),
        query: query.into(),
        body: String::from_utf8_lossy(&body).into_owned(),
    })
}

/// Opens the port, or a free one for 0. Only this computer can reach it.
pub fn open(port: u16) -> Result<(Server, u16), String> {
    let server = Server::http((Ipv4Addr::LOCALHOST, port)).map_err(|e| format!("Error: cannot use port {port}: {e}"))?;
    let port = server.server_addr().to_ip().map_or(port, |a| a.port());
    Ok((server, port))
}

/// Answers questions one after the other on this thread, until the program ends.
pub fn listen(server: Server, mut answer: impl FnMut(Question, Asked)) {
    let (send, questions) = mpsc::channel();
    std::thread::spawn(move || {
        for mut request in server.incoming_requests() {
            let send = send.clone();
            // A slow sender does not keep the others waiting.
            std::thread::spawn(move || {
                if let Ok(question) = read(&mut request) {
                    let _ = send.send((question, Asked(request)));
                }
            });
        }
    });
    questions.into_iter().for_each(|(question, asked)| answer(question, asked));
}

/// Tells that a server runs.
pub fn say_running(lines: &[String]) {
    let rule = "=".repeat(66);
    say!("{rule}");
    lines.iter().for_each(|line| say!("  {line}"));
    say!("  Press Ctrl+C to stop.\n{rule}");
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};

    #[test]
    fn reads_queries() {
        assert_eq!(unescaped("/a%20b%E3%81%82%zz%4"), "/a bあ%zz%4");
        let read = fields("a=1+2&b=%26x&c&d=");
        let pairs: Vec<(&str, &str)> = read.iter().map(|(k, v)| (&**k, &**v)).collect();
        assert_eq!(pairs, [("a", "1 2"), ("b", "&x"), ("d", "")]);
    }

    #[test]
    fn answers_requests() {
        let (server, port) = open(0).unwrap();
        std::thread::spawn(move || {
            listen(server, |q, asked| asked.answer(Reply::new(201, PLAIN, format!("{} {} {} {}", q.method, q.path, q.query, q.body))));
        });
        let mut to = std::net::TcpStream::connect((Ipv4Addr::LOCALHOST, port)).unwrap();
        to.write_all(b"POST /%61?x=%31 HTTP/1.1\r\nHost: a\r\nConnection: close\r\nContent-Length: 2\r\n\r\nhi").unwrap();
        let mut text = String::new();
        to.read_to_string(&mut text).unwrap();
        assert!(text.starts_with("HTTP/1.1 201") && text.ends_with("POST /a x=%31 hi"), "{text}");
    }
}
