//! The databases of one scenario. `Sqlite.taut` talks to the real library, but every path of the program stands for a
//! file in a directory that is gone after the scenario.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{CStr, c_char, c_int, c_void};
use tautic_elab::json::Json;
use tautic_runtime::{Data, Reply};
use tempfile::TempDir;

// `foreign.rs` of the elaborator explains the signatures. A program that declares a function of SQLite in another way does not get it,
// because it could reach the memory of this process.
macro_rules! db {
    () => {
        "ptr:SqliteHandle:sqlite3_close"
    };
}
macro_rules! statement {
    () => {
        "ptr:SqliteStatement:sqlite3_finalize"
    };
}
const INITIALIZE: &str = "sqlite3 sqlite3_initialize i32";
const OPEN: &str = concat!("sqlite3 sqlite3_open_v2 i32 str >?", db!(), " =i32:6 =address:0");
const CLOSE: &str = concat!("sqlite3 sqlite3_close i32 own:", db!());
const MESSAGE: &str = concat!("sqlite3 sqlite3_errmsg str ", db!());
const EXECUTE: &str = concat!("sqlite3 sqlite3_exec i32 ", db!(), " str =address:0 =address:0 =address:0");
const PREPARE: &str = concat!("sqlite3 sqlite3_prepare_v2 i32 ", db!(), " str =i32:-1 >?", statement!(), " >str");
const STEP: &str = concat!("sqlite3 sqlite3_step i32 ", statement!());
const WIDTH: &str = concat!("sqlite3 sqlite3_column_count i32 ", statement!());
const KIND: &str = concat!("sqlite3 sqlite3_column_type i32 ", statement!(), " i32");
const WHOLE: &str = concat!("sqlite3 sqlite3_column_int64 i64 ", statement!(), " i32");
const REAL: &str = concat!("sqlite3 sqlite3_column_double f64 ", statement!(), " i32");
const TEXT: &str = concat!("sqlite3 sqlite3_column_text ?sized:str:i32:sqlite3_column_bytes ", statement!(), " i32");
const BLOB: &str = concat!("sqlite3 sqlite3_column_blob ?sized:bytes:i32:sqlite3_column_bytes ", statement!(), " i32");
/// All calls that a scenario can make. A test compares them with `Sqlite.taut`.
const SIGNATURES: [&str; 27] = [
    INITIALIZE,
    OPEN,
    CLOSE,
    MESSAGE,
    EXECUTE,
    PREPARE,
    STEP,
    WIDTH,
    KIND,
    WHOLE,
    REAL,
    TEXT,
    BLOB,
    concat!("sqlite3 sqlite3_extended_errcode i32 ", db!()),
    concat!("sqlite3 sqlite3_busy_timeout i32 ", db!(), " i32"),
    concat!("sqlite3 sqlite3_total_changes i32 ", db!()),
    concat!("sqlite3 sqlite3_changes i32 ", db!()),
    concat!("sqlite3 sqlite3_finalize i32 own:", statement!()),
    concat!("sqlite3 sqlite3_reset i32 ", statement!()),
    concat!("sqlite3 sqlite3_bind_parameter_count i32 ", statement!()),
    concat!("sqlite3 sqlite3_bind_null i32 ", statement!(), " i32"),
    concat!("sqlite3 sqlite3_bind_int64 i32 ", statement!(), " i32 i64"),
    concat!("sqlite3 sqlite3_bind_double i32 ", statement!(), " i32 f64"),
    concat!("sqlite3 sqlite3_bind_text i32 ", statement!(), " i32 sized:str:i32 =address:-1"),
    concat!("sqlite3 sqlite3_bind_blob i32 ", statement!(), " i32 sized:bytes:i32 =address:-1"),
    concat!("sqlite3 sqlite3_bind_zeroblob i32 ", statement!(), " i32 i32"),
    concat!("sqlite3 sqlite3_column_name ?str ", statement!(), " i32"),
];

const DONE: &str = "0";
const ROW: &str = "100";
const END: &str = "101";

#[derive(Default)]
pub struct Databases {
    directory: Option<TempDir>,
    /// The number of the file for each path.
    places: BTreeMap<String, usize>,
    /// The open databases, the oldest first.
    open: Vec<String>,
}

/// What a program sees of the files around its databases.
#[derive(Clone, Copy)]
pub struct Around<'a> {
    pub files: &'a BTreeMap<String, String>,
    pub denied: &'a BTreeSet<String>,
}

fn request(signature: &str, args: &[Data]) -> Reply {
    tautic_runtime::request("CallC", &[Data::Text(signature.into()), Data::List(args.to_vec())])
}

fn some(d: Data) -> Data {
    Data::Some(Box::new(d))
}

fn text(s: &str) -> Data {
    some(Data::Text(s.into()))
}

fn number(n: &str) -> Data {
    some(Data::Number(n.into()))
}

fn number_in(d: Option<&Data>) -> Result<&str, String> {
    match d {
        Some(Data::Number(n)) => Ok(n),
        _ => Err("SQLite gave no number".into()),
    }
}

impl Databases {
    fn place(&mut self, path: &str, around: Around) -> Result<String, String> {
        let failed = |e: std::io::Error| format!("Cannot keep the databases of a test: {e}");
        let dir = match &self.directory {
            Some(dir) => dir,
            None => self.directory.insert(TempDir::with_prefix("tautic-test").map_err(failed)?),
        };
        let shown = |p: std::path::PathBuf| p.to_string_lossy().into_owned();
        if around.denied.contains(path) {
            // SQLite itself then finds that the file cannot be opened.
            return Ok(shown(dir.path().join("denied").join("x.db")));
        }
        let count = self.places.len();
        let file = |n: usize| dir.path().join(format!("{n}.db"));
        if let Some(&known) = self.places.get(path) {
            return Ok(shown(file(known)));
        }
        if let Some(content) = around.files.get(path) {
            std::fs::write(file(count), content).map_err(failed)?;
        }
        self.places.insert(path.into(), count);
        Ok(shown(file(count)))
    }

    /// Performs a call of `Sqlite.taut`. A program has no other C functions in a scenario.
    pub fn call(&mut self, signature: &str, args: &[Data], around: Around) -> Result<Reply, String> {
        let unavailable = Ok(Reply::failed("unavailable"));
        if signature == OPEN {
            let [Data::Some(path)] = args else { return unavailable };
            let Data::Text(path) = &**path else { return unavailable };
            // These two are databases without a file, and a text with U+0000 fails before SQLite sees it.
            let real = if path.is_empty() || path == ":memory:" || path.contains('\0') { path.clone() } else { self.place(path, around)? };
            let reply = request(signature, &[text(&real)]);
            if let Reply::Values(values) = &reply
                && let Some(Data::Number(db)) = values.get(1)
            {
                self.open.push(db.clone());
                let guard = permit as *const () as usize;
                let guarded = request(&format!("sqlite3 sqlite3_set_authorizer i32 {} =address:{guard} =address:0", db!()), &[number(db)]);
                if matches!(guarded, Reply::Failed(_)) {
                    return Err("This SQLite cannot keep a test away from other files".into());
                }
            }
            return Ok(reply);
        }
        if !SIGNATURES.contains(&signature) {
            return unavailable;
        }
        let reply = request(signature, args);
        if signature == CLOSE && !matches!(reply, Reply::Failed(_)) {
            self.open.retain(|db| !args.contains(&number(db)));
        }
        Ok(reply)
    }

    /// Closes what the program left open, which undoes a transaction that has not ended.
    pub fn close_all(&mut self) {
        while let Some(db) = self.open.pop() {
            request(CLOSE, &[number(&db)]);
        }
    }

    fn values(&mut self, signature: &str, args: &[Data], around: Around) -> Result<Vec<Data>, String> {
        match self.call(signature, args, around)? {
            Reply::Values(values) => Ok(values),
            Reply::Failed(why) if why == "missing" => Err("The library SQLite is not installed".into()),
            Reply::Failed(why) => Err(format!("SQLite failed: {why}")),
            _ => Err("SQLite gave another kind of answer".into()),
        }
    }

    fn using<T>(&mut self, path: &str, around: Around, f: impl FnOnce(&mut Self, &str) -> Result<T, String>) -> Result<T, String> {
        // `Sqlite.taut` explains the first call.
        self.values(INITIALIZE, &[], around)?;
        let made = self.values(OPEN, &[text(path)], around)?;
        let Some(Data::Number(db)) = made.get(1) else { return Err("Cannot open the database".into()) };
        let result = self.check(&made, db, around).and_then(|()| f(self, db));
        self.call(CLOSE, &[number(db)], around)?;
        result
    }

    fn check(&mut self, reply: &[Data], db: &str, around: Around) -> Result<(), String> {
        if [DONE, ROW, END].contains(&number_in(reply.first())?) {
            return Ok(());
        }
        match self.values(MESSAGE, &[number(db)], around)?.first() {
            Some(Data::Text(why)) => Err(why.clone()),
            _ => Err("SQLite failed".into()),
        }
    }

    /// Runs statements before the program starts.
    pub fn prepare(&mut self, path: &str, sql: &str, around: Around) -> Result<(), String> {
        self.using(path, around, |all, db| {
            let reply = all.values(EXECUTE, &[number(db), text(sql)], around)?;
            all.check(&reply, db, around)
        })
    }

    /// The rows of a query. Bytes become a text such as x'00ff'.
    pub fn query(&mut self, path: &str, sql: &str, around: Around) -> Result<Vec<Json>, String> {
        self.using(path, around, |all, db| {
            let made = all.values(PREPARE, &[number(db), text(sql)], around)?;
            all.check(&made, db, around)?;
            let [_, Data::Number(statement), Data::Text(tail)] = &made[..] else { return Err("The query is empty".into()) };
            if !tail.trim().is_empty() {
                return Err("Only one statement is allowed here".into());
            }
            let statement = number(statement);
            let ask = |all: &mut Self, signature| all.values(signature, std::slice::from_ref(&statement), around);
            let width: usize = number_in(ask(all, WIDTH)?.first())?.parse().unwrap_or(0);
            let mut rows = vec![];
            loop {
                let step = ask(all, STEP)?;
                if number_in(step.first())? != ROW {
                    all.check(&step, db, around)?;
                    return Ok(rows);
                }
                let mut row = vec![];
                for column in 0..width {
                    let mut at = |signature| {
                        let mut found = all.values(signature, &[statement.clone(), number(&column.to_string())], around)?;
                        if found.is_empty() { Err("SQLite gave no value".to_owned()) } else { Ok(found.remove(0)) }
                    };
                    row.push(match number_in(Some(&at(KIND)?))? {
                        "1" => match number_in(Some(&at(WHOLE)?))?.parse::<i64>() {
                            Ok(n) if n.unsigned_abs() < 1 << 53 => Json::Num(n as f64),
                            // An integer beyond the numbers of JSON is a text, as it would silently change.
                            Ok(n) => Json::Str(n.to_string()),
                            Err(_) => Json::Null,
                        },
                        "2" => Json::Num(f64::from_bits(number_in(Some(&at(REAL)?))?.parse().unwrap_or(0))),
                        "3" => match at(TEXT)? {
                            Data::Text(s) => Json::Str(s),
                            _ => Json::Str(String::new()),
                        },
                        "4" => {
                            let bytes = if let Data::Bytes(b) = at(BLOB)? { b } else { vec![] };
                            Json::Str(format!("x'{}'", bytes.iter().map(|b| format!("{b:02x}")).collect::<String>()))
                        }
                        _ => Json::Null,
                    });
                }
                rows.push(Json::Arr(row));
            }
        })
    }
}

impl Drop for Databases {
    fn drop(&mut self) {
        // Windows cannot delete a file that is open.
        self.close_all();
    }
}

/// SQLite asks this before it runs a statement: 0 allows an action and 1 refuses it.
extern "C" fn permit(
    _data: *mut c_void,
    action: c_int,
    first: *const c_char,
    second: *const c_char,
    _database: *const c_char,
    _trigger: *const c_char,
) -> c_int {
    // SAFETY: SQLite passes NULL or a text that lives during this call.
    let text = |p: *const c_char| (!p.is_null()).then(|| unsafe { CStr::from_ptr(p) }.to_string_lossy().to_lowercase());
    let refused = match action {
        // ATTACH, also as a part of VACUUM. Without a text, the name is known only later.
        24 => !text(first).is_some_and(|name| name.is_empty() || name == ":memory:"),
        19 => text(first).is_some_and(|name| name.ends_with("_store_directory")),
        31 => text(second).is_some_and(|name| name == "load_extension"),
        _ => false,
    };
    refused.into()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;
    use tautic_elab::Elab;
    use tautic_kernel::env::Decl;

    #[test]
    fn exactly_the_calls_of_the_library_are_allowed() {
        let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stdlib");
        let declared: BTreeSet<String> = Elab::run(|e| {
            e.files.paths = vec![library.clone()];
            assert!(e.check_program(&library.join("Sqlite.taut"), None).is_ok());
            let bodies = e.env.order.iter().filter_map(|name| match e.k.env.get(*name).map(|d| &**d) {
                Some(Decl::Def(d)) => Some(e.show_full(d.body)),
                _ => None,
            });
            bodies.flat_map(|b| b.split('"').filter(|s| s.starts_with("sqlite3 sqlite3_") && s.matches(' ').count() > 1).map(str::to_owned).collect::<Vec<_>>()).collect()
        });
        assert_eq!(declared, SIGNATURES.iter().map(|s| s.to_string()).collect());
    }
}
