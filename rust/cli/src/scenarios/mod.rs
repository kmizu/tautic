//! `tautic test`: runs a program in the scenarios of its `.test.json`. Each scenario gets a fresh world. Only the checked
//! definitions are shared.

mod computer;
mod databases;

use crate::check::{Facts, Input, with_program};
use crate::projects::Program;
use crate::run::{Runnable, UNHANDLED};
use computer::{Client, Computer, Other, Peer, Setup, Side};
use std::collections::{BTreeMap, BTreeSet};
use tautic_elab::json::Json;
use tautic_elab::obj;

pub struct Outcome {
    pub name: String,
    pub errors: Vec<String>,
}

impl Outcome {
    pub fn json(&self) -> Json {
        obj! {
            "name": &*self.name,
            "ok": self.errors.is_empty(),
            "errors": self.errors.iter().map(|e| &**e).collect::<Json>(),
        }
    }
}

type Object = BTreeMap<String, Json>;
type Texts = BTreeMap<String, String>;

/// What the program must send to a client.
enum Wanted {
    /// These bytes, if anything is asked for.
    Bytes(Option<String>),
    Http { status: i64, headers: Vec<(String, Option<String>)>, response: Option<String>, contains: Vec<String> },
}

struct Rows {
    database: String,
    query: String,
    rows: Vec<Json>,
}

struct Scenario {
    name: String,
    setup: Setup,
    /// For each client, how messages call it and what it must get.
    clients: Vec<(String, Wanted)>,
    /// For each peer what it must get.
    peers: Vec<Option<String>>,
    databases: Vec<(String, String)>,
    commands: Option<Vec<Vec<String>>>,
    rows: Vec<Rows>,
    stdout: String,
    stderr: Option<String>,
    exit_code: Option<i64>,
    files: Option<Texts>,
}

fn quoted(s: &str) -> String {
    Json::from(s).compact()
}

/// The status, the headers with names in lower case, and the body of an HTTP response.
fn http_answer(all: &str) -> Option<(i64, Vec<(String, String)>, &str)> {
    let (head, body) = all.split_once("\r\n\r\n")?;
    let mut lines = head.split("\r\n");
    let status = lines.next()?.split(' ').nth(1)?.parse().ok()?;
    let header = |line: &str| {
        let (name, value) = line.split_once(':').unwrap_or((line, ""));
        (name.to_lowercase(), value.trim().to_owned())
    };
    Some((status, lines.map(header).collect(), body))
}

impl Wanted {
    fn check(&self, got: &str) -> Vec<String> {
        match self {
            Wanted::Bytes(Some(wanted)) if wanted != got => vec![format!("expected {}, got {}", quoted(wanted), quoted(got))],
            Wanted::Bytes(_) => vec![],
            Wanted::Http { status, headers, response, contains } => {
                let Some((code, found, text)) = http_answer(got) else { return vec!["no HTTP response".into()] };
                if code != *status {
                    return vec![format!("status expected {status}, got {code}: {}", quoted(text))];
                }
                let mut errors = vec![];
                for (name, wanted) in headers {
                    let values: Vec<&str> =
                        found.iter().filter(|(n, _)| n.eq_ignore_ascii_case(name)).map(|(_, value)| &**value).collect();
                    let good = wanted.as_ref().map_or(values.is_empty(), |w| values.contains(&&**w));
                    if !good {
                        let show = |all: &[&str]| match all {
                            [] => "<absent>".into(),
                            all => all.iter().map(|v| quoted(v)).collect::<Vec<_>>().join(" and "),
                        };
                        let wanted: Vec<&str> = wanted.as_deref().into_iter().collect();
                        errors.push(format!("header {name} expected {}, got {}", show(&wanted), show(&values)));
                    }
                }
                errors.extend(
                    response.iter().filter(|r| *r != text).map(|r| format!("response expected {}, got {}", quoted(r), quoted(text))),
                );
                let without = contains.iter().filter(|part| !text.contains(&***part));
                errors.extend(without.map(|part| format!("response without {}: {}", quoted(part), quoted(text))));
                errors
            }
        }
    }
}

impl Scenario {
    fn run(self, program: &Result<Runnable, String>) -> Outcome {
        let computer = Computer::new(self.setup);
        let ended = |errors| Outcome { name: self.name.clone(), errors };
        let prepare = |(path, sql): &(String, String)| {
            let done = computer.databases(|all, around| all.prepare(path, sql, around));
            done.err().map(|e| format!("database {}: {e}", quoted(path)))
        };
        let unprepared: Vec<String> = self.databases.iter().filter_map(prepare).collect();
        if !unprepared.is_empty() {
            return ended(unprepared);
        }
        let mut errors = vec![];
        let result = match program {
            Ok(p) => p.run(&computer, u64::MAX),
            Err(e) => Err(e.clone()),
        };
        let mut raised = None;
        if let Err(e) = result {
            let state = computer.state();
            if e.starts_with(UNHANDLED) {
                raised = Some(e);
            } else if !(state.ended_waiting && !self.clients.is_empty() && state.arriving.is_empty()) {
                // A server never ends. It has done its work when every client was served.
                return ended(vec![e]);
            }
        }
        if self.exit_code != Some(1) {
            errors.extend(raised.clone());
        }
        let mut state = computer.state();
        let mut compare = |what: &str, wanted: &str, got: &str| {
            if wanted != got {
                errors.push(format!("{what} expected {}, got {}", quoted(wanted), quoted(got)));
            }
        };
        compare("stdout", &self.stdout, &state.stdout);
        if let Some(wanted) = &self.stderr {
            compare("stderr", wanted, &(state.stderr.clone() + &raised.as_ref().map_or(String::new(), |r| format!("{r}\n"))));
        }
        if let Some(wanted) = self.exit_code {
            let code = if raised.is_some() { 1 } else { state.exit_code };
            compare("exitCode", &wanted.to_string(), &code.to_string());
        }
        let received = |side| String::from_utf8_lossy(state.received.get(&side).map_or(&[], |b| b)).into_owned();
        for (i, (label, wanted)) in self.clients.iter().enumerate() {
            if state.arriving.contains(&i) {
                errors.push(format!("{label}: the program ended before it connected"));
            } else {
                errors.extend(wanted.check(&received(Side::Client(i))).into_iter().map(|e| format!("{label}: {e}")));
            }
        }
        for (i, wanted) in self.peers.iter().enumerate() {
            let got = received(Side::Peer(i));
            if let Some(wanted) = wanted.as_ref().filter(|w| **w != got) {
                let peer = computer.peer_at(i);
                errors.push(format!("data for {}:{} expected {}, got {}", peer.host, peer.port, quoted(wanted), quoted(&got)));
            }
        }
        if let Some(wanted) = self.commands.as_ref().filter(|w| **w != state.ran) {
            let show = |all: &[Vec<String>]| {
                all.iter().map(|c| c.iter().map(|s| &**s).collect::<Json>()).collect::<Json>().compact()
            };
            errors.push(format!("commands expected {}, got {}", show(wanted), show(&state.ran)));
        }
        if let Some(wanted) = &self.files {
            let all: BTreeSet<&String> = wanted.keys().chain(state.files.keys()).collect();
            for path in all.into_iter().filter(|p| wanted.get(*p) != state.files.get(*p)) {
                let show = |files: &Texts| files.get(path).map_or("<absent>".into(), |s| quoted(s));
                errors.push(format!("file {} expected {}, got {}", quoted(path), show(wanted), show(&state.files)));
            }
        }
        state.databases.close_all();
        drop(state);
        for wanted in &self.rows {
            let at = format!("rows of {} in {}", quoted(&wanted.query), quoted(&wanted.database));
            match computer.databases(|all, around| all.query(&wanted.database, &wanted.query, around)) {
                Err(e) => errors.push(format!("{at}: {e}")),
                Ok(got) if got != wanted.rows => {
                    let show = |rows: &[Json]| Json::Arr(rows.to_vec()).compact();
                    errors.push(format!("{at} expected {}, got {}", show(&wanted.rows), show(&got)));
                }
                Ok(_) => {}
            }
        }
        ended(errors)
    }
}

// ---- Reading the scenarios ----

fn fields(j: &Json, at: &str) -> Result<Vec<(String, Json)>, String> {
    let Json::Obj(all) = j else { return Err(format!("{at} must be an object")) };
    let names: BTreeSet<&String> = all.iter().map(|(name, _)| name).collect();
    if names.len() < all.len() { Err(format!("{at} has duplicate keys")) } else { Ok(all.clone()) }
}

fn object(j: &Json, at: &str) -> Result<Object, String> {
    Ok(fields(j, at)?.into_iter().collect())
}

fn known(all: &Object, allowed: &[&str], at: &str) -> Result<(), String> {
    match all.keys().find(|k| !allowed.contains(&&***k)) {
        Some(k) => Err(format!("{at} unknown field '{k}'")),
        None => Ok(()),
    }
}

fn integer(j: &Json, at: &str, low: i64, high: i64) -> Result<i64, String> {
    match j {
        Json::Num(n) if n.fract() == 0.0 && *n >= low as f64 && *n <= high as f64 => Ok(*n as i64),
        _ => Err(format!("{at} must be an integer from {low} to {high}")),
    }
}

/// One case of the file. `at` says which one.
struct Case {
    at: String,
    all: Object,
}

impl Case {
    fn text(&self, key: &str, j: Option<&Json>) -> Result<String, String> {
        j.and_then(Json::str).map(str::to_owned).ok_or_else(|| format!("{} requires a string for '{key}'", self.at))
    }

    fn optional(&self, some: &Object, key: &str) -> Result<Option<String>, String> {
        some.get(key).map(|j| self.text(key, Some(j))).transpose()
    }

    fn needed(&self, at: &str, some: &Object, key: &str) -> Result<String, String> {
        some.get(key).ok_or_else(|| format!("{at} needs '{key}'")).and_then(|j| self.text(key, Some(j)))
    }

    fn texts(&self, key: &str, j: Option<&Json>) -> Result<Vec<String>, String> {
        let Some(j) = j else { return Ok(vec![]) };
        let all = j.arr().ok_or_else(|| format!("{} '{key}' must be a string array", self.at))?;
        all.iter().map(|t| self.text(key, Some(t))).collect()
    }

    fn strings(&self, key: &str) -> Result<Vec<String>, String> {
        self.texts(key, self.all.get(key))
    }

    fn pairs(&self, key: &str) -> Result<Option<Vec<(String, String)>>, String> {
        let Some(j) = self.all.get(key) else { return Ok(None) };
        let all = fields(j, &format!("{} {key}", self.at))?;
        all.into_iter().map(|(p, v)| Ok((p, self.text(key, Some(&v))?))).collect::<Result<_, _>>().map(Some)
    }

    fn map(&self, key: &str) -> Result<Option<Texts>, String> {
        Ok(self.pairs(key)?.map(|all| all.into_iter().collect()))
    }

    /// The objects in the field `key`, each with the words for its place.
    fn records(&self, key: &str, allowed: &[&str]) -> Result<Vec<(String, Object)>, String> {
        let Some(j) = self.all.get(key) else { return Ok(vec![]) };
        let all = j.arr().ok_or_else(|| format!("{} '{key}' must be an array of objects", self.at))?;
        let read = |(i, item): (usize, &Json)| {
            let at = format!("{} {key} {}", self.at, i + 1);
            let some = object(item, &at)?;
            known(&some, allowed, &at)?;
            Ok((at, some))
        };
        all.iter().enumerate().map(read).collect()
    }

    fn port(&self, at: &str, some: &Object) -> Result<Option<u16>, String> {
        some.get("port").map(|j| integer(j, &format!("{at} port"), 1, 65535).map(|p| p as u16)).transpose()
    }

    fn read(self) -> Result<Scenario, String> {
        const KEYS: [&str; 18] = [
            "name", "args", "stdin", "env", "now", "files", "denyWrites", "requests", "clients", "peers", "programs",
            "expectCommands", "databases", "expectRows", "stdout", "stderr", "exitCode", "expectFiles",
        ];
        let at = &self.at;
        known(&self.all, &KEYS, at)?;
        let name = self.text("name", self.all.get("name"))?;
        if name.trim().is_empty() {
            return Err(format!("{at} needs a name"));
        }
        let (mut connecting, mut clients) = (vec![], vec![]);
        for (place, some) in self.records("clients", &["port", "sends", "receives"])? {
            let sends = self.needed(&place, &some, "sends")?.into_bytes();
            connecting.push(Client { port: self.port(&place, &some)?, sends });
            clients.push((place[at.len() + 1..].to_owned(), Wanted::Bytes(self.optional(&some, "receives")?)));
        }
        let allowed = ["port", "method", "path", "headers", "body", "status", "expectHeaders", "response", "contains"];
        for (place, some) in self.records("requests", &allowed)? {
            let (label, sends, wanted) = self.http(&place, &some)?;
            connecting.push(Client { port: self.port(&place, &some)?, sends });
            clients.push((label, wanted));
        }
        let (mut others, mut peers) = (vec![], vec![]);
        for (place, some) in self.records("peers", &["host", "port", "sends", "receives"])? {
            let host = self.needed(&place, &some, "host")?;
            let port = self.port(&place, &some)?.ok_or_else(|| format!("{place} needs 'port'"))?;
            others.push(Peer { host, port, sends: self.needed(&place, &some, "sends")?.into_bytes() });
            peers.push(self.optional(&some, "receives")?);
        }
        let mut programs = vec![];
        for (place, some) in self.records("programs", &["program", "args", "stdout", "stderr", "exitCode"])? {
            programs.push(Other {
                name: self.needed(&place, &some, "program")?,
                args: some.get("args").map(|j| self.texts("args", Some(j))).transpose()?,
                stdout: self.optional(&some, "stdout")?.unwrap_or_default(),
                stderr: self.optional(&some, "stderr")?.unwrap_or_default(),
                exit_code: some.get("exitCode").map_or(Ok(0), |j| integer(j, &format!("{place} exitCode"), 0, 255))? as u8,
            });
        }
        let commands = match self.all.get("expectCommands") {
            None => None,
            Some(Json::Arr(all)) => {
                Some(all.iter().map(|c| self.texts("expectCommands", Some(c))).collect::<Result<_, _>>()?)
            }
            Some(_) => return Err(format!("{at} 'expectCommands' must be an array of string arrays")),
        };
        let mut rows = vec![];
        for (place, some) in self.records("expectRows", &["database", "query", "rows"])? {
            let wanted = some.get("rows").and_then(Json::arr).ok_or_else(|| format!("{place} needs 'rows', an array of arrays"))?;
            let plain = |j: &Json| matches!(j, Json::Null | Json::Num(_) | Json::Str(_));
            if !wanted.iter().all(|row| row.arr().is_some_and(|r| r.iter().all(plain))) {
                return Err(format!("{place} 'rows' must be an array of arrays with texts, numbers and null"));
            }
            let (database, query) = (self.needed(&place, &some, "database")?, self.needed(&place, &some, "query")?);
            rows.push(Rows { database, query, rows: wanted.to_vec() });
        }
        let whole = |key: &str, high| self.all.get(key).map(|j| integer(j, &format!("{at} {key}"), 0, high)).transpose();
        let setup = Setup {
            args: self.strings("args")?,
            stdin: self.strings("stdin")?,
            env: self.map("env")?.unwrap_or_default(),
            now: whole("now", 1 << 52)?.unwrap_or(0) as u64,
            files: self.map("files")?.unwrap_or_default(),
            denied: self.strings("denyWrites")?.into_iter().collect(),
            clients: connecting,
            peers: others,
            programs,
        };
        Ok(Scenario {
            name,
            setup,
            clients,
            peers,
            databases: self.pairs("databases")?.unwrap_or_default(),
            commands,
            rows,
            stdout: self.text("stdout", self.all.get("stdout"))?,
            stderr: self.optional(&self.all, "stderr")?,
            exit_code: whole("exitCode", 255)?,
            files: self.map("expectFiles")?,
        })
    }

    /// A request of a client: how messages call it, its bytes and the answer that it needs.
    fn http(&self, place: &str, some: &Object) -> Result<(String, Vec<u8>, Wanted), String> {
        let usual = if some.contains_key("body") { "POST" } else { "GET" };
        let method = self.optional(some, "method")?.unwrap_or(usual.into());
        let path = self.needed(place, some, "path")?;
        let capital = !method.is_empty() && method.bytes().all(|b| b.is_ascii_uppercase());
        if !capital || path.is_empty() || !path.bytes().all(|b| b.is_ascii_graphic()) {
            return Err(format!("{place} needs a method in capital letters and a path without spaces"));
        }
        let body = self.optional(some, "body")?.unwrap_or_default();
        let mut headers = vec![];
        for (name, value) in some.get("headers").map_or(Ok(vec![]), |j| fields(j, &format!("{place} headers")))? {
            let value = self.text(&name, Some(&value))?;
            let token = |b: u8| b.is_ascii_alphanumeric() || b"!#$%&'*+.^_`|~-".contains(&b);
            if name.is_empty() || !name.bytes().all(token) || value.chars().any(|c| c < ' ') {
                return Err(format!("{place} has the invalid header {}", quoted(&name)));
            }
            headers.push((name, value));
        }
        let mut head = format!("{method} {path} HTTP/1.1\r\n");
        let usual = [("Host", "localhost".to_owned()), ("Content-Length", body.len().to_string())];
        let usual = usual.into_iter().filter(|(n, _)| !headers.iter().any(|(other, _)| other.eq_ignore_ascii_case(n)));
        for (name, value) in usual {
            head += &format!("{name}: {value}\r\n");
        }
        for (name, value) in &headers {
            head += &format!("{name}: {value}\r\n");
        }
        let mut wanted = vec![];
        for (name, value) in some.get("expectHeaders").map_or(Ok(vec![]), |j| fields(j, &format!("{place} expectHeaders")))? {
            let value = if value == Json::Null { None } else { Some(self.text(&name, Some(&value))?) };
            wanted.push((name, value));
        }
        let wanted = Wanted::Http {
            status: some.get("status").map_or(Ok(200), |j| integer(j, &format!("{place} status"), 100, 599))?,
            headers: wanted,
            response: self.optional(some, "response")?,
            contains: self.texts("contains", some.get("contains"))?,
        };
        Ok((format!("{method} {path}"), (head + "\r\n" + &body).into_bytes(), wanted))
    }
}

fn decode(data: &Json) -> Result<Vec<Scenario>, String> {
    let items = data.arr().filter(|a| !a.is_empty()).ok_or("Expected a non-empty array of test cases")?;
    let read = |(i, item): (usize, &Json)| {
        let at = format!("Case {}", i + 1);
        Case { all: object(item, &at)?, at }.read()
    };
    let cases: Vec<Scenario> = items.iter().enumerate().map(read).collect::<Result<_, _>>()?;
    let names: BTreeSet<&String> = cases.iter().map(|c| &c.name).collect();
    if names.len() < cases.len() { Err("Duplicate test names".into()) } else { Ok(cases) }
}

/// Runs the scenarios next to a program.
pub fn run(program: &Program) -> Result<Vec<Outcome>, String> {
    let name = program.file.file_name().unwrap_or_default().to_string_lossy();
    let suite = program.file.with_file_name(format!("{}.test.json", name.strip_suffix(".taut").unwrap_or(&name)));
    if !suite.is_file() {
        return Err(format!("Missing test cases: {}", suite.display()));
    }
    let at = |e: String| format!("{}: {e}", suite.display());
    let text = std::fs::read_to_string(&suite).map_err(|e| at(e.to_string()))?;
    let cases = Json::parse(&text).and_then(|data| decode(&data)).map_err(at)?;
    let runnable = with_program(Input::new(&program.file, &program.paths).strict(program.policy.strict), |e, result| {
        let text = std::fs::read_to_string(&program.file).ok();
        result.map_err(|errors| errors[0].human(text.as_deref()))?;
        let facts = Facts::of(e, program.policy.strict, program.policy.classical);
        if !facts.rejected.is_empty() {
            return Err(format!("Strict test rejected axioms: {}", facts.rejected.join(", ")));
        }
        if program.policy.total && !facts.partial.is_empty() {
            return Err(format!("Total test rejected partial definitions: {}", facts.partial.join(", ")));
        }
        Ok(Runnable::of(e))
    })?;
    Ok(cases.into_iter().map(|c| c.run(&runnable)).collect())
}
