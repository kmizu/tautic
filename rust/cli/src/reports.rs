//! Results in the formats of other tools: SARIF for code scanning and JUnit XML for test reports.

use crate::VERSION;
use crate::check::Outcome;
use crate::diagnostic::Severity;
use std::collections::BTreeSet;
use tautic_elab::json::Json;
use tautic_elab::obj;

pub fn sarif(outcomes: &[Outcome]) -> Json {
    let mut results = vec![];
    let mut codes = BTreeSet::new();
    for o in outcomes {
        for d in &o.diagnostics {
            codes.insert(&d.code);
            let level = if d.severity == Severity::Info { "note" } else { d.severity.label() };
            let line = d.at.start.line.max(1);
            let region = obj! {
                "startLine": line,
                "startColumn": d.at.start.col.max(1),
                "endLine": d.at.end.line.max(line),
                "endColumn": d.at.end.col.max(1),
            };
            let place = obj! { "artifactLocation": obj! { "uri": o.file.replace('\\', "/") }, "region": region };
            results.push(obj! {
                "ruleId": &d.code,
                "level": level,
                "message": obj! { "text": &d.message },
                "locations": vec![obj! { "physicalLocation": place }],
            });
        }
    }
    let rule = |code: &String| obj! { "id": code, "shortDescription": obj! { "text": format!("Tautic verification rule {code}") } };
    let driver = obj! {
        "name": "Tautic",
        "version": VERSION,
        "informationUri": "https://tautic-lang.github.io/tautic/",
        "rules": codes.into_iter().map(rule).collect::<Json>(),
    };
    obj! {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": vec![obj! { "tool": obj! { "driver": driver }, "results": results }],
    }
}

fn escape(text: &str) -> String {
    text.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;").replace('\'', "&apos;")
}

pub fn junit(suite: &str, outcomes: &[Outcome]) -> String {
    let seconds = |ms: u64| format!("{:.3}", ms as f64 / 1000.0);
    let counts = format!(
        "name=\"{}\" tests=\"{}\" failures=\"{}\" time=\"{}\"",
        escape(suite),
        outcomes.len(),
        outcomes.iter().filter(|o| !o.ok).count(),
        seconds(outcomes.iter().map(|o| o.ms).sum())
    );
    let mut out = format!("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<testsuites {counts}>\n  <testsuite {counts}>\n");
    for o in outcomes {
        let case = format!("classname=\"tautic.verify\" name=\"{}\" time=\"{}\"", escape(&o.file.replace('\\', "/")), seconds(o.ms));
        if o.ok {
            out += &format!("    <testcase {case}/>\n");
            continue;
        }
        let (code, message) = o.first_error().map_or(("ERR", "Verification failed"), |d| (&d.code, &d.message));
        let lines = escape(&o.error_lines().join("\n"));
        out += &format!("    <testcase {case}>\n      <failure type=\"{}\" message=\"{}\">{lines}</failure>\n    </testcase>\n", escape(code), escape(message));
    }
    out + "  </testsuite>\n</testsuites>\n"
}
