//! What a running program does to the system: files, standard input and output, sockets, other programs and C functions.
//! The C runtime of native programs does the work.

use std::ffi::{c_char, c_int, c_void};
use std::marker::PhantomData;
use std::sync::atomic::AtomicI32;

include!(concat!(env!("OUT_DIR"), "/tags.rs"));

/// A value of the C runtime.
type V = u64;
const NONE: V = 1;
const UNIT: V = 1;

unsafe extern "C" {
    fn tautic_text(p: *const c_char, n: usize) -> V;
    fn tautic_number(p: *const c_char, n: usize) -> V;
    fn tautic_make(tag: i32, n: u32, fields: *const V) -> V;
    fn tautic_drop(v: V);
    fn tautic_tag(v: V) -> i32;
    fn tautic_field(v: V, i: u32) -> V;
    fn tautic_bytes(v: V, n: *mut usize) -> *const c_char;
    fn tautic_digits(number: V) -> V;
    fn tautic_request(op: V) -> V;
    fn tautic_hash(which: c_int, a: V, b: V, rounds: V) -> V;
    fn tautic_start();
    fn tautic_end() -> c_int;
    fn tautic_join_group(stop: *const AtomicI32);
    fn tautic_leave_group();
    fn tautic_print(text: V, line: c_int);
    fn tautic_read_line() -> V;
    fn tautic_read_file(path: V, allow_nul: c_int) -> V;
    fn tautic_write_file(path: V, text: V) -> c_int;
    fn tautic_replace_file(path: V, text: V) -> c_int;
    fn tautic_compare_replace(path: V, expected: V, text: V) -> c_int;
    fn tautic_scan(path: V, regular: c_int, limit: usize, emit: extern "C" fn(*mut c_void, V) -> c_int, to: *mut c_void) -> c_int;
}

/// An argument of a request, or a part of the answer.
#[derive(Clone, Debug, PartialEq)]
pub enum Data {
    /// In decimal.
    Number(String),
    Text(String),
    Bytes(Vec<u8>),
    Bool(bool),
    List(Vec<Data>),
    /// `CValue.Null`
    Null,
    /// A `CValue` with something in it.
    Some(Box<Data>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Reply {
    Failed(String),
    Texts(Vec<String>),
    Data(Vec<u8>),
    /// Without the constructors around them.
    Values(Vec<Data>),
}

impl Reply {
    pub fn failed(reason: &str) -> Reply {
        Reply::Failed(reason.into())
    }

    pub fn when(ok: bool) -> Reply {
        if ok { Reply::Texts(vec![]) } else { Reply::failed("failed") }
    }
}

/// A value that this side owns.
struct Owned(V);

impl Drop for Owned {
    fn drop(&mut self) {
        // SAFETY: each value has one owner, and `into_raw` gives it away without this.
        unsafe { tautic_drop(self.0) }
    }
}

impl Owned {
    fn into_raw(self) -> V {
        let v = self.0;
        std::mem::forget(self);
        v
    }

    fn bytes(&self) -> &[u8] {
        raw_bytes(self)
    }

    fn text(&self) -> String {
        String::from_utf8_lossy(self.bytes()).into_owned()
    }
}

fn raw_bytes(v: &Owned) -> &[u8] {
    let mut n = 0;
    // SAFETY: the callers have a text, whose bytes stay in place as long as it lives.
    unsafe {
        let p = tautic_bytes(v.0, &mut n);
        if n == 0 { &[] } else { std::slice::from_raw_parts(p.cast(), n) }
    }
}

fn bytes(s: &[u8]) -> Owned {
    // SAFETY: the bytes are copied.
    Owned(unsafe { tautic_text(s.as_ptr().cast(), s.len()) })
}

fn tag(name: &str) -> i32 {
    TAGS.iter().position(|t| *t == name).unwrap_or_else(|| panic!("no tag {name}")) as i32
}

fn make(name: &str, fields: Vec<Owned>) -> Owned {
    let fields: Vec<V> = fields.into_iter().map(Owned::into_raw).collect();
    // SAFETY: the new value owns its fields.
    Owned(unsafe { tautic_make(tag(name), fields.len() as u32, fields.as_ptr()) })
}

fn encode(d: &Data) -> Owned {
    match d {
        // SAFETY: the digits are copied.
        Data::Number(n) => Owned(unsafe { tautic_number(n.as_ptr().cast(), n.len()) }),
        Data::Text(s) => bytes(s.as_bytes()),
        Data::Bytes(b) => bytes(b),
        Data::Bool(b) => make(if *b { "true" } else { "false" }, vec![]),
        Data::List(items) => items.iter().rev().fold(make("nil", vec![]), |tail, head| make("cons", vec![encode(head), tail])),
        Data::Null => make("value_Null", vec![]),
        Data::Some(inner) => {
            let name = match &**inner {
                Data::Number(_) => "value_Number",
                Data::Bytes(_) => "value_Data",
                _ => "value_Text",
            };
            make(name, vec![encode(inner)])
        }
    }
}

/// A part of a value that something else owns.
#[derive(Clone, Copy)]
struct Part<'a>(V, PhantomData<&'a Owned>);

impl<'a> Part<'a> {
    fn of(v: &'a Owned) -> Part<'a> {
        Part(v.0, PhantomData)
    }

    fn is(self, name: &str) -> bool {
        // SAFETY: a constructor, as in all calls here.
        unsafe { tautic_tag(self.0) == tag(name) }
    }

    fn field(self, i: u32) -> Part<'a> {
        // SAFETY: the callers know the constructor and so how many fields it has.
        Part(unsafe { tautic_field(self.0, i) }, PhantomData)
    }

    fn bytes(self) -> Vec<u8> {
        let v = std::mem::ManuallyDrop::new(Owned(self.0));
        raw_bytes(&v).to_vec()
    }

    fn text(self) -> String {
        String::from_utf8_lossy(&self.bytes()).into_owned()
    }

    fn list(self) -> Vec<Part<'a>> {
        let (mut items, mut rest) = (vec![], self);
        while rest.is("cons") {
            items.push(rest.field(0));
            rest = rest.field(1);
        }
        items
    }

    fn value(self) -> Data {
        if self.is("value_Null") {
            Data::Null
        } else if self.is("value_Number") {
            // SAFETY: the field is a number.
            Data::Number(Owned(unsafe { tautic_digits(self.field(0).0) }).text())
        } else if self.is("value_Data") {
            Data::Bytes(self.field(0).bytes())
        } else {
            Data::Text(self.field(0).text())
        }
    }
}

/// Answers a request of `Host.taut`: the name of the constructor and its fields. They must have the types there.
pub fn request(op: &str, args: &[Data]) -> Reply {
    let op = make(&format!("host_{op}"), args.iter().map(encode).collect());
    // SAFETY: the request is given away.
    let reply = Owned(unsafe { tautic_request(op.into_raw()) });
    let part = Part::of(&reply);
    if part.is("reply_Failed") {
        Reply::Failed(part.field(0).text())
    } else if part.is("reply_Data") {
        Reply::Data(part.field(0).bytes())
    } else if part.is("reply_Values") {
        Reply::Values(part.field(0).list().into_iter().map(Part::value).collect())
    } else {
        Reply::Texts(part.field(0).list().into_iter().map(Part::text).collect())
    }
}

/// The functions of `Hash.taut` that would take too long in the interpreter.
pub const HASHES: [&str; 4] = ["sha256", "hmacSha256", "pbkdf2Sha256", "pbkdf2More"];

/// Computes one of [`HASHES`] for one or two lists of bytes, and perhaps a number.
pub fn hash(name: &str, lists: &[Vec<u8>], rounds: &str) -> Option<Vec<u8>> {
    let which = HASHES.iter().position(|h| *h == name)?;
    let list = |i: usize| -> Option<Owned> {
        let items = lists.get(i)?.iter().map(|b| Data::Number(b.to_string())).collect();
        Some(encode(&Data::List(items)))
    };
    let first = list(0)?.into_raw();
    let second = if which == 0 { UNIT } else { list(1)?.into_raw() };
    // SAFETY: the function owns the lists from here on. A number of rounds is only read.
    let rounds = encode(&Data::Number(rounds.into()));
    let result = Owned(unsafe { tautic_hash(which as c_int, first, second, rounds.0) });
    let byte = |v: Part| Owned(unsafe { tautic_digits(v.0) }).text().parse().ok();
    Part::of(&result).list().into_iter().map(byte).collect()
}

/// Prepares standard input and output.
pub fn start() {
    // SAFETY: no conditions.
    unsafe { tautic_start() }
}

/// Closes what C functions opened, when no other thread runs. Returns the exit code that the program chose.
pub fn end() -> i32 {
    // SAFETY: see above.
    unsafe { tautic_end() }
}

/// Runs `f` as a part of a group of threads. What waits in it ends once `stop` is not 0.
pub fn in_group<T>(stop: &AtomicI32, f: impl FnOnce() -> T) -> T {
    struct Leave;
    impl Drop for Leave {
        fn drop(&mut self) {
            // SAFETY: no conditions.
            unsafe { tautic_leave_group() }
        }
    }
    // SAFETY: `Leave` removes the pointer before `stop` can go away.
    unsafe { tautic_join_group(stop) };
    let _leave = Leave;
    f()
}

pub fn print(text: &str, line: bool) {
    let text = bytes(text.as_bytes());
    // SAFETY: `text` is only read.
    unsafe { tautic_print(text.0, line.into()) }
}

fn some(v: V) -> Option<Owned> {
    (v != NONE).then_some(Owned(v))
}

/// The next line of standard input, if there is one.
pub fn read_line() -> Option<String> {
    // SAFETY: no conditions.
    some(unsafe { tautic_read_line() }).map(|v| v.text())
}

/// A file that is valid text.
pub fn read_file(path: &str, allow_nul: bool) -> Option<String> {
    let path = bytes(path.as_bytes());
    // SAFETY: the path is only read, as in the next functions.
    some(unsafe { tautic_read_file(path.0, allow_nul.into()) }).map(|v| v.text())
}

pub fn write_file(path: &str, text: &str) -> bool {
    let (path, text) = (bytes(path.as_bytes()), bytes(text.as_bytes()));
    unsafe { tautic_write_file(path.0, text.0) != 0 }
}

/// Replaces a file at once.
pub fn replace_file(path: &str, text: &str) -> bool {
    let (path, text) = (bytes(path.as_bytes()), bytes(text.as_bytes()));
    unsafe { tautic_replace_file(path.0, text.0) != 0 }
}

/// Replaces a file if it has the content `expected`. None after an error.
pub fn compare_replace(path: &str, expected: &str, text: &str) -> Option<bool> {
    let [path, expected, text] = [path, expected, text].map(|s| bytes(s.as_bytes()));
    match unsafe { tautic_compare_replace(path.0, expected.0, text.0) } {
        -1 => None,
        done => Some(done != 0),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scan {
    Done,
    /// The file cannot be read as text.
    Unreadable,
    TooLong,
    /// `emit` wanted no more.
    Stopped,
}

/// Passes each line of a file to `emit`, until that returns false. A line can have `limit` bytes. `regular` refuses
/// everything that is no ordinary file.
pub fn scan(path: &str, regular: bool, limit: usize, emit: &mut dyn FnMut(&str) -> bool) -> Scan {
    struct To<'a> {
        emit: &'a mut dyn FnMut(&str) -> bool,
        panic: Option<Box<dyn std::any::Any + Send>>,
    }
    extern "C" fn each(to: *mut c_void, line: V) -> c_int {
        let line = Owned(line);
        // SAFETY: `scan` passes its own `To`, which lives until the C function returns.
        let to = unsafe { &mut *to.cast::<To>() };
        // A panic must not run through C.
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| (to.emit)(&line.text()))) {
            Ok(more) => more.into(),
            Err(panic) => {
                to.panic = Some(panic);
                0
            }
        }
    }
    let path = bytes(path.as_bytes());
    let mut to = To { emit, panic: None };
    let result = unsafe { tautic_scan(path.0, regular.into(), limit, each, (&raw mut to).cast()) };
    if let Some(panic) = to.panic {
        std::panic::resume_unwind(panic);
    }
    match result {
        0 => Scan::Done,
        2 => Scan::TooLong,
        3 => Scan::Stopped,
        _ => Scan::Unreadable,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(signature: &str, args: &[Data]) -> Reply {
        let args = args.iter().map(|a| if *a == Data::Null { Data::Null } else { Data::Some(Box::new(a.clone())) }).collect();
        request("CallC", &[Data::Text(signature.into()), Data::List(args)])
    }

    fn bits(d: f64) -> Data {
        Data::Number(d.to_bits().to_string())
    }

    #[test]
    fn calls_c_functions() {
        assert_eq!(call("c strlen size str", &[Data::Text("seven..".into())]), Reply::Values(vec![Data::Number("7".into())]));
        assert_eq!(call("c abs i32 i32", &[Data::Number("-5".into())]), Reply::Values(vec![Data::Number("5".into())]));
        assert_eq!(call("m pow f64 f64 f64", &[bits(2.0), bits(10.0)]), Reply::Values(vec![bits(1024.0)]));
        assert_eq!(call("c no_such_function void", &[]), Reply::failed("missing"));
        assert_eq!(call("c abs i32 i32", &[Data::Number("3000000000".into())]), Reply::failed("range"));
    }

    #[test]
    fn answers_requests() {
        let dir = std::env::temp_dir().join(format!("tautic-runtime-{}", std::process::id()));
        let file = dir.join("a/b.txt").to_string_lossy().into_owned();
        assert!(write_file(&file, "one\r\ntwo\n三"));
        let mut lines = vec![];
        assert_eq!(scan(&file, true, 100, &mut |l| { lines.push(l.to_owned()); true }), Scan::Done);
        assert_eq!(lines, ["one", "two", "三"]);
        assert_eq!(compare_replace(&file, "other", "x"), Some(false));
        assert!(replace_file(&file, "new"));
        assert_eq!(request("ReadBytes", &[Data::Text(file.clone())]), Reply::Data(b"new".to_vec()));
        assert_eq!(request("DeleteFile", &[Data::Text(file)]), Reply::Texts(vec![]));
        assert_eq!(request("RandomBytes", &[Data::Number("99999".into())]), Reply::failed("invalid"));
        assert_eq!(request("Close", &[Data::Number("99999999999999999999999".into())]), Reply::failed("closed"));
        std::fs::remove_dir_all(dir).unwrap();
    }
}
