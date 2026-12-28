//! Programs that cannot be erased, and what remains of them otherwise.

use std::path::Path;
use tautic_elab::Elab;
use tautic_erase::{Options, extract};

fn erase(program: &str, options: Options) -> Result<Vec<String>, String> {
    Elab::run(|e| {
        e.files.paths = vec![Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stdlib")];
        let errors = e.check_program(Path::new("Test.taut"), Some(program)).err().unwrap_or_default();
        assert!(errors.is_empty(), "{errors:?}");
        let (module, _) = extract(e, &options)?;
        Ok(module.defs.iter().map(|d| e.text(d.name).to_owned()).collect())
    })
}

const CHOICE: &str = "import Classical.*
def pick(P: BigInt => Prop, some: exists (x: BigInt) => P(x)): BigInt = { choose(P, some) }";

#[test]
fn an_axiom_has_no_value() {
    let unused = format!("{CHOICE}\ndef main: BigInt = {{ 1z }}");
    assert!(erase(&unused, Options::default()).unwrap().contains(&"pick".into()));
    let program = "axiom number: BigInt
def twice: BigInt = { number + number }
def main: BigInt = { twice }";
    let error = "'main' cannot run, because 'twice' computes with an axiom: no value is known for the axiom 'number'";
    assert_eq!(erase(program, Options::default()), Err(error.into()));
}

#[test]
fn a_strict_check_names_the_axioms() {
    // Proofs that need a missing tactic use axioms of their own.
    let names = |program: &str, classical: bool| {
        let error = erase(program, Options { axiom_free: true, classical, ..Default::default() }).err().unwrap_or_default();
        let names = error.strip_prefix("Strict extraction rejected: environment uses axiom(s): ").unwrap_or(&error);
        names.split(", ").filter(|n| !n.is_empty() && !n.starts_with("$sorry")).map(str::to_owned).collect::<Vec<_>>()
    };
    assert_eq!(names(CHOICE, false), ["choice", "funext", "propext"]);
    assert_eq!(names(CHOICE, true), [""; 0]);
    // Only the statements of Classical.taut count.
    assert_eq!(names("axiom choice: BigInt", true), ["choice (of this project)"]);
}

#[test]
fn a_total_program_has_no_partial_functions() {
    let program = "partial def loop(n: BigInt): BigInt = { loop(n + 1z) }
def one: BigInt = { 1z }";
    let error = "Total extraction rejected: environment contains partial function(s): loop";
    assert_eq!(erase(program, Options { total: true, ..Default::default() }), Err(error.into()));
    assert_eq!(erase(program, Options::default()), Ok(vec!["loop".into(), "one".into()]));
}
