//! `tautic serve-web`: runs a `WebApp` of the library `Web`.

use super::{Asked, PLAIN, Question, Reply, listen};
use crate::run::{Runnable, WebApp};
use tiny_http::Server;

/// The definitions that can be the application, the first one that is there.
pub const ENTRIES: [&str; 3] = ["app", "webApp", "main"];

pub fn serve(server: Server, program: &Runnable, name: &str, ready: impl FnOnce() + Send) -> Result<(), String> {
    program.web_app(name, |app| {
        ready();
        listen(server, |q: Question, asked: Asked| asked.answer(answer(app, &q)));
    })
}

fn answer(app: &mut WebApp, q: &Question) -> Reply {
    let method = match &*q.method.to_uppercase() {
        "POST" => "Post",
        "PUT" => "Put",
        "DELETE" => "Delete",
        _ => "Get",
    };
    let path = if q.query.is_empty() { q.path.clone() } else { format!("{}?{}", q.path, q.query) };
    let reply = match app.handle(method, &path, &q.body) {
        Err(why) => return Reply::new(500, PLAIN, format!("Tautic WebServer error: {why}")),
        Ok(reply) => reply,
    };
    let Ok(status) = u16::try_from(reply.status) else {
        return Reply::new(500, PLAIN, format!("Tautic WebServer error: invalid status {}", reply.status));
    };
    let out = match reply.kind.strip_prefix("redirect:") {
        Some(to) => Reply::new(status, PLAIN, reply.body).with("Location", to),
        None => Reply::new(status, &reply.kind, reply.body),
    };
    out.with("Cache-Control", "no-store")
}
