//! Directives that have to fail, and searches that must not claim more than they saw.

use std::path::Path;
use tautic_elab::json::Json;
use tautic_elab::model::{Limits, Mode, Status};
use tautic_elab::{Diag, Elab, graph};

const COUNTER: &str = "import Prelude.*
import BigUInt.*
import List.*
machine Counter {
  state { n: BigInt = 0z }
  invariant { 0z <= n }
  action inc { state.copy(n = n + 1z) }
  action reset { state.copy(n = 0z) }
}
def monotone(a: Counter, b: Counter): Bool = { a.n <= b.n }
def undecided(s: Counter): Prop = { forall (x: BigInt) -> x === s.n }
def wrongInput(n: BigInt): Bool = { n == 0z }
def wrongResult(s: Counter): BigInt = { s.n }
";

fn check(e: &mut Elab, text: &str) -> Vec<Diag> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    e.files.paths = vec![root.join("stdlib")];
    e.check_program(Path::new("Directives.taut"), Some(text)).err().unwrap_or_default()
}

/// The code of the only error, and what it has for programs.
fn error(text: &str) -> (String, Option<Json>) {
    Elab::run(|e| {
        let errors = check(e, text);
        assert_eq!(errors.len(), 1, "{text}\n{errors:?}");
        (errors[0].problem.code.to_string(), errors[0].ai.clone())
    })
}

#[test]
fn refute_fails_for_what_is_true_or_unknown() {
    for claim in ["(n: BigUInt) -> n === n", "1 === 1", "(n: BigUInt) -> (h: False) -> n === 0"] {
        assert_eq!(error(&format!("{COUNTER}#refute {claim}")).0, "E091", "{claim}");
    }
    let errors = Elab::run(|e| check(e, &format!("{COUNTER}#refute (n: BigUInt) -> n === 0\n#refute 1 === 2")));
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn what_is_false_comes_with_its_counterexample() {
    let property = "property wrong(x: BigInt): x === x + 1z = verify";
    let postcondition = "def badInc(x: BigInt): BigInt ensures (r => (r < x) === true) = { x + 1z }";
    for wrong in [property, postcondition] {
        let (code, data) = error(&format!("{COUNTER}{wrong}"));
        let data = data.expect(wrong).compact();
        assert!(code == "E090" && data.contains(r#""status":"REFUTED","bindings":[{"name":"x","#), "{code} {data}");
    }
}

#[test]
fn queries_that_cannot_pass() {
    let cases = [
        ("step(Counter, monotone)", "E092"),
        ("step(Counter, (c: Counter) => true)", "E092"),
        ("always(Counter, (n: BigInt) => true)", "E092"),
        ("always(Counter, (c: Counter) => c.n)", "E092"),
        ("always(Counter, undecided)", "E093"),
        ("exhaustive(Counter)", "E092"),
    ];
    for (query, code) in cases {
        assert_eq!(error(&format!("{COUNTER}#model_check {query}")).0, code, "{query}");
    }
    let (_, data) = error(&format!("{COUNTER}#model_check step(Counter, (a: Counter) => (b: Counter) => a.n < b.n)"));
    assert_eq!(data.unwrap().get("violationTrace").unwrap().compact(), r#"["reset"]"#);
}

#[test]
fn predicates_of_the_wrong_type_are_errors() {
    Elab::run(|e| {
        assert!(check(e, COUNTER).is_empty());
        for name in ["wrongInput", "wrongResult"] {
            let predicate = e.name(name);
            let predicate = e.constant(predicate);
            let message = e.check_machine(None, Mode::Always(predicate), Limits::default()).err().expect(name);
            assert!(message.to_lowercase().contains("predicate"), "{message}");
            assert!(e.check_graph(None, graph::Mode::Always(predicate), Some(5), 200).is_err());
        }
    });
}

#[test]
fn running_out_of_steps_is_not_an_answer() {
    let program = "import Prelude.*
import BigUInt.*
import List.*
def spend(n: BigUInt): Bool = { n match {
  case BigUInt.Zero => true
  case BigUInt.Succ(k) => if (spend(k)) spend(k) else false
} }
machine Counter {
  state {
    n: BigInt = 0z
    touched: Bool = true
  }
  invariant { 0z <= n }
  action expensive(run: Bool) { state.copy(touched = spend(if (run) 40 else 0)) }
}
def expensive(s: Counter): Bool = { spend(40) }
";
    Elab::run(|e| {
        let errors = check(e, program);
        assert!(errors.is_empty(), "{errors:?}");
        let predicate = e.name("expensive");
        let predicate = e.constant(predicate);
        let limits = Limits { depth: 0, ..Limits::default() };
        let report = e.check_machine(None, Mode::Always(predicate), limits).unwrap();
        assert!(report.status == Status::Incomplete && !report.passed(), "{}", report.human());
        assert!(report.json().compact().contains("predicate-evaluation-failed"), "{}", report.human());
        let report = e.check_machine(None, Mode::Reach(predicate), limits).unwrap();
        assert!(!report.passed(), "{}", report.human());
    });
}
