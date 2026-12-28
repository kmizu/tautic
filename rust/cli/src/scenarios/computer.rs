//! A computer in memory for `tautic test`, with the rules of `stdlib/Simulation.taut`.

use super::databases::{Around, Databases};
use crate::run::{Stopped, World};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::{Mutex, MutexGuard};
use tautic_runtime::{Data, Reply, Scan};

/// Connects to `port`, or to any port if there is none.
#[derive(Clone)]
pub struct Client {
    pub port: Option<u16>,
    pub sends: Vec<u8>,
}

/// Sends the same bytes to every connection.
#[derive(Clone)]
pub struct Peer {
    pub host: String,
    pub port: u16,
    pub sends: Vec<u8>,
}

/// Another program. Without `args`, it answers whatever its arguments are.
#[derive(Clone)]
pub struct Other {
    pub name: String,
    pub args: Option<Vec<String>>,
    pub stdout: String,
    pub stderr: String,
    pub exit_code: u8,
}

/// What there is before the program starts.
#[derive(Default)]
pub struct Setup {
    pub args: Vec<String>,
    pub stdin: Vec<String>,
    pub env: BTreeMap<String, String>,
    pub now: u64,
    pub files: BTreeMap<String, String>,
    pub denied: BTreeSet<String>,
    pub clients: Vec<Client>,
    pub peers: Vec<Peer>,
    pub programs: Vec<Other>,
}

/// The two sides that a connection can lead to, with their place in the setup.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Side {
    Client(usize),
    Peer(usize),
}

struct Talk {
    with: Side,
    taken: usize,
}

pub struct State {
    pub stdout: String,
    pub stderr: String,
    pub exit_code: u8,
    pub files: BTreeMap<String, String>,
    /// The other programs that ran, each with its arguments.
    pub ran: Vec<Vec<String>>,
    /// Whether the program waited for something that never happens.
    pub ended_waiting: bool,
    /// The clients that have not connected yet.
    pub arriving: Vec<usize>,
    pub received: BTreeMap<Side, Vec<u8>>,
    pub databases: Databases,
    input: VecDeque<String>,
    clock: BigInt,
    next: i32,
    listeners: BTreeMap<i32, u16>,
    talks: BTreeMap<i32, Talk>,
    /// The answers to `Dialed`.
    dials: BTreeMap<i32, Reply>,
    /// How many random bytes the program has. They count up, so that two tokens are different.
    random: usize,
    /// How often the program has looked for clients in vain while one is on its way.
    looks: u32,
}

pub struct Computer {
    setup: Setup,
    state: Mutex<State>,
}

fn text(s: impl ToString) -> Reply {
    Reply::Texts(vec![s.to_string()])
}

fn failed(why: &str) -> Reply {
    Reply::failed(why)
}

fn number(d: &Data) -> BigInt {
    if let Data::Number(n) = d { n.parse().unwrap_or_default() } else { BigInt::ZERO }
}

fn small(d: &Data) -> Option<i32> {
    number(d).try_into().ok()
}

fn port(d: &Data) -> Option<u16> {
    number(d).try_into().ok()
}

/// Where the first `count` bytes of lines from `start` end, and the lines.
fn read_lines(bytes: &[u8], start: BigInt, count: BigInt) -> Reply {
    if start < BigInt::ZERO || count < BigInt::from(1) {
        return failed("invalid");
    }
    let count = usize::try_from(count).unwrap_or(usize::MAX);
    let mut rest = &bytes[usize::try_from(&start).map_or(bytes.len(), |s| s.min(bytes.len()))..];
    let (mut used, mut texts) = (0, vec![String::new()]);
    while used < count && !rest.is_empty() {
        let end = rest.iter().position(|b| *b == b'\n');
        let line = &rest[..end.unwrap_or(rest.len())];
        used += line.len() + usize::from(end.is_some());
        let line = if end.is_some() { line.strip_suffix(b"\r").unwrap_or(line) } else { line };
        match std::str::from_utf8(line) {
            Ok(line) if !line.contains('\0') => texts.push(line.into()),
            _ => return failed("failed"),
        }
        rest = end.map_or(&[], |end| &rest[end + 1..]);
    }
    texts[0] = (start + used).to_string();
    Reply::Texts(texts)
}

impl Computer {
    pub fn new(setup: Setup) -> Computer {
        let state = State {
            stdout: String::new(),
            stderr: String::new(),
            exit_code: 0,
            files: setup.files.clone(),
            ran: vec![],
            ended_waiting: false,
            arriving: (0..setup.clients.len()).collect(),
            received: BTreeMap::new(),
            databases: Databases::default(),
            input: setup.stdin.iter().cloned().collect(),
            clock: setup.now.into(),
            next: 1,
            listeners: BTreeMap::new(),
            talks: BTreeMap::new(),
            dials: BTreeMap::new(),
            random: 0,
            looks: 0,
        };
        Computer { setup, state: Mutex::new(state) }
    }

    pub fn peer_at(&self, i: usize) -> &Peer {
        &self.setup.peers[i]
    }

    pub fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Calls `f` with the databases and what is around them.
    pub fn databases<T>(&self, f: impl FnOnce(&mut Databases, Around) -> T) -> T {
        let state = &mut *self.state();
        f(&mut state.databases, Around { files: &state.files, denied: &self.setup.denied })
    }

    fn write(&self, state: &mut State, path: &str, text: String) -> bool {
        let ok = !self.setup.denied.contains(path);
        if ok {
            state.files.insert(path.into(), text);
        }
        ok
    }

    fn client_for(&self, state: &State, port: u16) -> Option<usize> {
        state.arriving.iter().copied().find(|c| self.setup.clients[*c].port.is_none_or(|p| p == port))
    }

    /// The other side of a connection, unless nothing can be there.
    fn peer(&self, host: &Data, at: &Data) -> Result<Option<usize>, Reply> {
        let (Data::Text(host), Some(at)) = (host, port(at).filter(|p| *p != 0)) else { return Err(failed("invalid")) };
        if host.is_empty() {
            return Err(failed("invalid"));
        }
        Ok(self.setup.peers.iter().position(|p| p.host == *host && p.port == at))
    }

    fn ready(&self, state: &mut State, reading: &[Data], writing: &[Data], timeout: &Data) -> Result<Reply, Stopped> {
        let listener = |state: &State, id: &Data| small(id).and_then(|id| state.listeners.get(&id).copied());
        let shown = |ids: Vec<&Data>| Reply::Texts(ids.iter().map(|id| number(id).to_string()).collect());
        // Connections come first, so that one client is served before the next one arrives.
        let ready: Vec<&Data> = reading.iter().chain(writing).filter(|id| listener(state, id).is_none()).collect();
        if !ready.is_empty() {
            return Ok(shown(ready));
        }
        let some: Vec<&Data> =
            reading.iter().filter(|id| listener(state, id).is_some_and(|p| self.client_for(state, p).is_some())).collect();
        if some.is_empty() {
            return state.waited(number(timeout), Reply::Texts(vec![]));
        }
        // A program that waits for only a millisecond has other work. The next client comes when the clients before it have
        // answers, or after a thousand of these looks, for a program that needs two clients at a time.
        let unanswered = |t: &Talk| state.received.get(&t.with).is_none_or(Vec::is_empty);
        if number(timeout) == BigInt::from(1) && state.looks < 1000 && state.talks.values().any(unanswered) {
            state.looks += 1;
            return state.waited(1.into(), Reply::Texts(vec![]));
        }
        state.looks = 0;
        Ok(shown(some))
    }
}

impl State {
    fn opened(&mut self, with: Side, second: &str) -> Reply {
        let id = self.number();
        self.talks.insert(id, Talk { with, taken: 0 });
        Reply::Texts(vec![id.to_string(), second.into()])
    }

    fn number(&mut self) -> i32 {
        self.next += 1;
        self.next - 1
    }

    fn waited(&mut self, timeout: BigInt, reply: Reply) -> Result<Reply, Stopped> {
        if timeout > BigInt::ZERO && timeout < BigInt::from(1u64 << 50) {
            self.clock += timeout;
            return Ok(reply);
        }
        self.ended_waiting = true;
        Err(Stopped("The program waits for something that never happens in this test".into()))
    }

    fn names(&self, path: &str) -> Reply {
        let prefix = match path {
            "." => String::new(),
            p if p.ends_with('/') => p.into(),
            p => format!("{p}/"),
        };
        let inside = self.files.keys().filter_map(|p| p.strip_prefix(&prefix));
        let found: BTreeSet<&str> = inside.map(|p| p.split('/').next().unwrap_or(p)).collect();
        if path.is_empty() || (found.is_empty() && path != ".") {
            return failed("failed");
        }
        Reply::Texts(found.into_iter().map(str::to_owned).collect())
    }

    fn absent(&self, id: Option<i32>) -> Reply {
        failed(if id.is_some_and(|id| self.dials.contains_key(&id)) { "failed" } else { "closed" })
    }
}

impl World for Computer {
    fn args(&self) -> &[String] {
        &self.setup.args
    }

    fn print(&self, text: &str, line: bool) -> Result<(), Stopped> {
        let mut state = self.state();
        state.stdout += text;
        state.stdout += if line { "\n" } else { "" };
        Ok(())
    }

    fn read_line(&self) -> Option<String> {
        self.state().input.pop_front()
    }

    fn read_file(&self, path: &str) -> Option<String> {
        self.state().files.get(path).cloned()
    }

    fn write_file(&self, path: &str, text: &str) -> bool {
        self.write(&mut self.state(), path, text.into())
    }

    fn replace_file(&self, path: &str, text: &str) -> bool {
        self.write_file(path, text)
    }

    fn compare_replace(&self, path: &str, expected: &str, text: &str) -> Option<bool> {
        let mut state = self.state();
        if state.files.get(path)? != expected {
            return Some(false);
        }
        self.write(&mut state, path, text.into()).then_some(true)
    }

    fn lines(&self, path: &str, _in_group: bool, each: &mut dyn FnMut(&str) -> bool) -> Scan {
        let Some(text) = self.read_file(path) else { return Scan::Unreadable };
        if text.lines().all(each) { Scan::Done } else { Scan::Stopped }
    }

    fn simulated(&self) -> bool {
        true
    }

    fn request(&self, op: &str, args: &[Data]) -> Result<Reply, Stopped> {
        use Data::{Bytes, List, Text};
        if let ("CallC", [Text(signature), List(args)]) = (op, args) {
            return self.databases(|all, around| all.call(signature, args, around)).map_err(Stopped);
        }
        let mut guard = self.state();
        let state = &mut *guard;
        let denied = |p: &str| self.setup.denied.contains(p);
        Ok(match (op, args) {
            ("PrintError", [Text(s)]) => {
                state.stderr += s;
                state.stderr.push('\n');
                Reply::Texts(vec![])
            }
            ("SetExitCode", [n]) => match number(n).try_into() {
                Ok(code) => {
                    state.exit_code = code;
                    Reply::Texts(vec![])
                }
                Err(_) => failed("failed"),
            },
            ("GetEnv", [Text(name)]) => self.setup.env.get(name).map_or(failed("failed"), text),
            ("Now", _) => text(&state.clock),
            ("AppendFile", [Text(p), Text(s)]) => {
                let all = state.files.get(p).cloned().unwrap_or_default() + s;
                Reply::when(!p.is_empty() && self.write(state, p, all))
            }
            ("DeleteFile", [Text(p)]) => Reply::when(!denied(p) && state.files.remove(p).is_some()),
            ("ListFiles", [Text(p)]) => state.names(p),
            ("ReadBytes", [Text(p)]) => state.files.get(p).map_or(failed("failed"), |s| Reply::Data(s.clone().into_bytes())),
            ("ReadLines", [Text(p), start, count]) => {
                state.files.get(p).map_or(failed("failed"), |s| read_lines(s.as_bytes(), number(start), number(count)))
            }
            ("WriteBytes" | "AppendBytes", [Text(p), Bytes(b)]) => match std::str::from_utf8(b) {
                Err(_) => failed("unavailable"),
                Ok(s) => {
                    let before = if op == "AppendBytes" { state.files.get(p).cloned().unwrap_or_default() } else { String::new() };
                    Reply::when(!p.is_empty() && self.write(state, p, before + s))
                }
            },
            ("MoveFile", [Text(from), Text(to)]) => {
                let moved = if to.is_empty() || denied(from) || denied(to) { None } else { state.files.remove(from) };
                Reply::when(moved.is_some_and(|s| self.write(state, to, s)))
            }
            ("SyncFile", [Text(p)]) => Reply::when(state.files.contains_key(p)),
            ("RandomBytes", [n]) => match usize::try_from(number(n)) {
                Ok(n) if n <= 65536 => {
                    state.random += n;
                    Reply::Data((state.random - n..state.random).map(|i| i as u8).collect())
                }
                _ => failed("invalid"),
            },
            ("Run", [Text(program), List(args), _, List(env), ..]) => {
                let texts = |all: &[Data]| all.iter().map(|a| if let Text(s) = a { s.clone() } else { String::new() }).collect::<Vec<_>>();
                let args = texts(args);
                if program.is_empty() || texts(env).iter().any(|v| v.find('=').is_none_or(|at| at < 1)) {
                    return Ok(failed("invalid"));
                }
                let fits = |p: &&Other| p.name == *program && p.args.as_ref().is_none_or(|a| *a == args);
                match self.setup.programs.iter().find(fits) {
                    None => failed("not found"),
                    Some(p) => {
                        state.ran.push([vec![program.clone()], args].concat());
                        let (out, err) = (p.stdout.clone().into_bytes(), p.stderr.clone().into_bytes());
                        Reply::Values(vec![Data::Number(p.exit_code.to_string()), Bytes(out), Bytes(err)])
                    }
                }
            }
            ("Connect", [host, at, _]) => match self.peer(host, at) {
                Err(why) => why,
                Ok(None) => failed("refused"),
                Ok(Some(peer)) => state.opened(Side::Peer(peer), &self.setup.peers[peer].host),
            },
            // The connection exists or has failed at once, but only `Dialed` tells.
            ("Dial", [host, at, ..]) => match self.peer(host, at) {
                Err(why) => why,
                Ok(peer) => {
                    let id = state.number();
                    let answer = peer.map_or(failed("refused"), |p| text(&self.setup.peers[p].host));
                    state.dials.insert(id, answer);
                    if let Some(peer) = peer {
                        state.talks.insert(id, Talk { with: Side::Peer(peer), taken: 0 });
                    }
                    text(id)
                }
            },
            ("Dialed", [socket]) => {
                let id = small(socket).unwrap_or(0);
                match state.dials.get(&id).cloned() {
                    Some(answer) => {
                        if matches!(answer, Reply::Failed(_)) {
                            state.dials.remove(&id);
                        }
                        answer
                    }
                    None if state.talks.contains_key(&id) || state.listeners.contains_key(&id) => failed("failed"),
                    None => failed("closed"),
                }
            }
            ("Listen", [Text(host), at]) => {
                let Some(wanted) = port(at).filter(|_| !host.is_empty()) else { return Ok(failed("invalid")) };
                let chosen = if wanted == 0 { (49151 + state.next) as u16 } else { wanted };
                if state.listeners.values().any(|p| *p == chosen) {
                    return Ok(failed("in use"));
                }
                let id = state.number();
                state.listeners.insert(id, chosen);
                Reply::Texts(vec![id.to_string(), chosen.to_string()])
            }
            ("Accept", [socket, timeout]) => {
                let id = small(socket);
                let Some(&at) = id.and_then(|id| state.listeners.get(&id)) else { return Ok(state.absent(id)) };
                match self.client_for(state, at) {
                    None => state.waited(number(timeout), failed("timeout"))?,
                    Some(client) => {
                        state.arriving.retain(|c| *c != client);
                        state.opened(Side::Client(client), "127.0.0.1")
                    }
                }
            }
            ("Receive", [socket, limit, _]) => {
                let (id, limit) = (small(socket), number(limit));
                if limit < BigInt::from(1) {
                    return Ok(failed("invalid"));
                }
                let limit = usize::try_from(limit).unwrap_or(usize::MAX).min(65536);
                let Some(talk) = id.and_then(|id| state.talks.get_mut(&id)) else { return Ok(state.absent(id)) };
                let sends = match talk.with {
                    Side::Client(c) => &self.setup.clients[c].sends,
                    Side::Peer(p) => &self.setup.peers[p].sends,
                };
                let part = &sends[talk.taken..sends.len().min(talk.taken + limit)];
                talk.taken += part.len();
                Reply::Data(part.to_vec())
            }
            ("Send" | "SendSome", [socket, Bytes(bytes), ..]) => {
                let id = small(socket);
                let Some(talk) = id.and_then(|id| state.talks.get(&id)) else { return Ok(state.absent(id)) };
                state.received.entry(talk.with).or_default().extend(bytes);
                if op == "Send" { Reply::Texts(vec![]) } else { text(bytes.len()) }
            }
            // A client sends the same bytes with and without TLS.
            ("ServeTls", [socket, ..]) => match small(socket) {
                Some(id) if state.listeners.contains_key(&id) => Reply::Texts(vec![]),
                Some(id) if state.talks.contains_key(&id) => failed("failed"),
                id => state.absent(id),
            },
            ("Ready", [List(reading), List(writing), timeout]) => self.ready(state, reading, writing, timeout)?,
            ("Close", [socket]) => {
                let id = small(socket).unwrap_or(0);
                let gone = [state.dials.remove(&id).is_some(), state.talks.remove(&id).is_some(), state.listeners.remove(&id).is_some()];
                if gone.contains(&true) { Reply::Texts(vec![]) } else { failed("closed") }
            }
            _ => failed("unavailable"),
        })
    }
}
