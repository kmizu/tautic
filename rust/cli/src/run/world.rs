//! What a program that runs can see and change.

use tautic_runtime::{Data, Reply, Scan};

/// The program must end, for this reason.
pub struct Stopped(pub String);

pub trait World: Sync {
    fn args(&self) -> &[String];
    fn print(&self, text: &str, line: bool) -> Result<(), Stopped>;
    fn read_line(&self) -> Option<String>;
    fn read_file(&self, path: &str) -> Option<String>;
    fn write_file(&self, path: &str, text: &str) -> bool;
    /// The file has the old or the new content at every moment.
    fn replace_file(&self, path: &str, text: &str) -> bool;
    /// Replaces a file that has the content `expected`. None after an error.
    fn compare_replace(&self, path: &str, expected: &str, text: &str) -> Option<bool>;
    /// Passes each line to `each`, until that returns false. A group of files has stricter rules than one file.
    fn lines(&self, path: &str, in_group: bool, each: &mut dyn FnMut(&str) -> bool) -> Scan;
    fn request(&self, op: &str, args: &[Data]) -> Result<Reply, Stopped>;

    fn read_both(&self, a: &str, b: &str) -> Option<(String, String)> {
        Some((self.read_file(a)?, self.read_file(b)?))
    }

    /// Whether this is a test, which has only one thread.
    fn simulated(&self) -> bool {
        false
    }
}

/// The computer itself.
pub struct Live {
    pub args: Vec<String>,
}

impl World for Live {
    fn args(&self) -> &[String] {
        &self.args
    }

    fn print(&self, text: &str, line: bool) -> Result<(), Stopped> {
        tautic_runtime::print(text, line);
        Ok(())
    }

    fn read_line(&self) -> Option<String> {
        tautic_runtime::read_line()
    }

    fn read_file(&self, path: &str) -> Option<String> {
        tautic_runtime::read_file(path, true)
    }

    fn write_file(&self, path: &str, text: &str) -> bool {
        tautic_runtime::write_file(path, text)
    }

    fn replace_file(&self, path: &str, text: &str) -> bool {
        tautic_runtime::replace_file(path, text)
    }

    fn compare_replace(&self, path: &str, expected: &str, text: &str) -> Option<bool> {
        tautic_runtime::compare_replace(path, expected, text)
    }

    fn lines(&self, path: &str, in_group: bool, each: &mut dyn FnMut(&str) -> bool) -> Scan {
        tautic_runtime::scan(path, in_group, if in_group { 65536 } else { usize::MAX }, each)
    }

    fn request(&self, op: &str, args: &[Data]) -> Result<Reply, Stopped> {
        Ok(tautic_runtime::request(op, args))
    }

    fn read_both(&self, a: &str, b: &str) -> Option<(String, String)> {
        Some((tautic_runtime::read_file(a, false)?, tautic_runtime::read_file(b, false)?))
    }
}
