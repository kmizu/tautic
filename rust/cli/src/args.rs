//! Reading the arguments of a command.

use std::path::PathBuf;

/// The arguments after the name of a command.
#[derive(Clone, Default)]
pub struct Args(pub Vec<String>);

impl Args {
    pub fn has(&self, flag: &str) -> bool {
        self.0.iter().any(|a| a == flag)
    }

    /// The argument after `flag`.
    pub fn value(&self, flag: &str) -> Option<&str> {
        let i = self.0.iter().position(|a| a == flag)?;
        self.0.get(i + 1).map(String::as_str)
    }

    /// The arguments that are neither flags nor the values of `with_value`.
    pub fn plain(&self, with_value: &[&str]) -> Vec<&str> {
        let values: Vec<usize> = with_value.iter().filter_map(|f| Some(self.0.iter().position(|a| a == f)? + 1)).collect();
        let all = self.0.iter().enumerate();
        all.filter(|(i, a)| !a.starts_with("--") && !with_value.contains(&a.as_str()) && !values.contains(i)).map(|(_, a)| a.as_str()).collect()
    }

    /// Whether there is an option that is not in `known`.
    pub fn unknown(&self, known: &[&str]) -> bool {
        self.0.iter().any(|a| a.starts_with('-') && !known.contains(&a.as_str()))
    }

    /// Takes `--stdlib <dir>` out of the arguments before `--`.
    pub fn take_stdlib(&mut self) -> Option<PathBuf> {
        let i = self.0.iter().take_while(|a| *a != "--").position(|a| a == "--stdlib")?;
        if i + 1 >= self.0.len() {
            return None;
        }
        self.0.remove(i);
        Some(self.0.remove(i).into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(text: &str) -> Args {
        Args(text.split(' ').map(String::from).collect())
    }

    #[test]
    fn values_of_flags_are_no_plain_arguments() {
        let a = args("a --out b c --json --port");
        assert_eq!(a.plain(&["--out"]), ["a", "c"]);
        assert_eq!((a.value("--out"), a.value("--port"), a.value("--tag")), (Some("b"), None, None));
        assert!(a.unknown(&["--out", "--json"]) && !a.unknown(&["--out", "--json", "--port"]));
    }

    #[test]
    fn a_program_keeps_its_own_stdlib_argument() {
        let mut a = args("run --stdlib lib -- --stdlib x");
        assert_eq!(a.take_stdlib(), Some("lib".into()));
        assert_eq!(a.0.join(" "), "run -- --stdlib x");
        assert_eq!(a.take_stdlib(), None);
        assert_eq!(args("check --stdlib").take_stdlib(), None);
    }
}
