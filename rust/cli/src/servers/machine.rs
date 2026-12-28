//! `tautic serve-machine`: runs a `machine` step by step. Its actions come from requests or from a page.

use super::{Question, Reply, fields, listen};
use std::collections::VecDeque;
use std::fmt::Display;
use tautic_elab::context::EMPTY;
use tautic_elab::json::Json;
use tautic_elab::model::{Action, Machine};
use tautic_elab::terms::View;
use tautic_elab::{Elab, Term, obj};
use tautic_syntax::names::OWN;
use tiny_http::Server;

const HTML: &str = "text/html; charset=utf-8";
/// How many of the last actions the answer about the state has.
const RECENT: usize = 20;

pub struct MachineApp {
    machine: Machine,
    /// The names and types of the fields of the state.
    fields: Vec<(String, Term)>,
    properties: Vec<String>,
    axiom_free: bool,
    state: Term,
    steps: usize,
    recent: VecDeque<Json>,
}

fn failed(status: u16, why: impl Display) -> Reply {
    pretty(status, &obj! { "ok": false, "error": why.to_string() })
}

fn pretty(status: u16, body: &Json) -> Reply {
    Reply { body: body.pretty().replace(OWN, "").into(), ..Reply::json(status, &Json::Null) }.with("Access-Control-Allow-Origin", "*")
}

/// The text for a parameter: a number or a string of JSON.
fn text_of(json: &Json) -> Option<String> {
    match json {
        Json::Num(n) => Some((*n as i64).to_string()),
        Json::Str(s) => Some(s.clone()),
        _ => None,
    }
}

/// Reads an argument of an action from JSON or from a form.
fn argument(e: &mut Elab, ty: Term, json: Option<&Json>, raw: Option<&str>) -> Result<Term, String> {
    let normal = e.normalize(EMPTY, ty).unwrap_or(ty);
    let number = || json.and_then(text_of).or_else(|| raw.map(str::to_owned));
    match e.view(normal) {
        View::IntType => {
            let text = number().ok_or("Missing required integer (BigInt) parameter")?;
            let n = text.trim().parse().map_err(|_| format!("Expected integer BigInt, got '{text}'"))?;
            Ok(e.int(&n))
        }
        View::StrType => {
            let text = json.and_then(Json::str).or(raw).ok_or("Missing required String parameter")?;
            let text = e.name(text);
            Ok(e.k.terms.str(text))
        }
        View::Ind(n) if e.text(n) == "Bool" => {
            let raw = raw.map(|r| r.trim().to_lowercase());
            let read = || match raw.as_deref()? {
                "true" | "1" => Some(true),
                "false" | "0" => Some(false),
                _ => None,
            };
            let b = json.and_then(Json::bool).or_else(read).ok_or("Missing or invalid Bool parameter (expected true/false)")?;
            let name = e.name(if b { "True" } else { "False" });
            Ok(e.ctor(n, name))
        }
        View::Ind(n) if e.text(n) == "BigUInt" => {
            let text = number().ok_or("Missing required BigUInt parameter")?;
            let n: num_bigint::BigInt = text.trim().parse().map_err(|_| format!("Expected BigUInt, got '{text}'"))?;
            if n < num_bigint::BigInt::ZERO {
                return Err(format!("BigUInt must be non-negative, got {n}"));
            }
            Ok(e.large_number(&n))
        }
        _ => Err(format!("Unsupported HTTP parameter type: {}", e.show(normal, EMPTY))),
    }
}

fn value_json(e: &Elab, t: Term) -> Json {
    let number = |n: num_bigint::BigInt| Json::Num(n.to_string().parse().unwrap_or(f64::MAX));
    match e.view(t) {
        View::Int => number(e.k.terms.int_value(t)),
        View::Str(s) => e.text(s).into(),
        View::Ctor(ty, c) if e.text(ty) == "Bool" => (e.text(c) == "True").into(),
        _ => e.big_uint_value(t).map_or_else(|| e.show(t, EMPTY).into(), number),
    }
}

impl MachineApp {
    /// The machine that the file calls `name`, or the first one.
    pub fn new(e: &mut Elab, name: Option<&str>) -> Result<MachineApp, String> {
        let machine = crate::models::machine_name(e, name);
        let machine = e.find_machine(machine)?;
        let state = e.first_state(&machine)?;
        let start = format!("{}_", e.text(machine.name));
        let own = e.env.order.iter().filter(|n| e.text(**n).starts_with(&start) && e.def(**n).is_some_and(|d| d.property));
        let mut properties: Vec<String> = own.map(|n| e.text(*n).to_owned()).collect();
        properties.sort();
        properties.dedup();
        let types = e.inductive(machine.name).and_then(|d| d.ctors.first()).map_or(vec![], |c| c.fields.clone());
        let names = e.env.types.get(machine.name).and_then(|t| t.fields.first()).cloned().unwrap_or_default();
        let fields = names.into_iter().map(|n| e.text(n).to_owned()).zip(types).collect();
        let axiom_free = !e.env.order.iter().any(|n| e.is_axiom(*n));
        Ok(MachineApp { machine, fields, properties, axiom_free, state, steps: 0, recent: VecDeque::new() })
    }

    pub fn name<'a>(&self, e: &'a Elab) -> &'a str {
        e.text(self.machine.name)
    }

    fn state_json(&self, e: &Elab) -> Json {
        let (_, args) = e.split(self.state);
        let one = |((name, _), value): (&(String, Term), Term)| (name.clone(), value_json(e, value));
        Json::Obj(self.fields.iter().zip(args).map(one).collect())
    }

    fn spec(&self, e: &Elab) -> Json {
        let typed = |name: &str, ty: Term| obj! { "name": name, "type": e.show_with(ty, &[]) };
        let action = |a: &Action| {
            obj! {
                "name": &a.name,
                "endpoint": format!("/action/{}", a.name),
                "method": "POST",
                "params": a.params.iter().map(|(n, ty)| typed(e.text(*n), *ty)).collect::<Json>(),
            }
        };
        obj! {
            "ok": true,
            "machine": self.name(e),
            "isAxiomFree": self.axiom_free,
            "fields": self.fields.iter().map(|(n, ty)| typed(n, *ty)).collect::<Json>(),
            "actions": self.machine.actions.iter().map(action).collect::<Json>(),
            "verifiedProperties": self.properties.clone(),
        }
    }

    fn act(&mut self, e: &mut Elab, name: &str, q: &Question) -> Reply {
        let found = self.machine.actions.iter().find(|a| a.name == name || a.name.eq_ignore_ascii_case(name));
        let Some(action) = found.cloned() else {
            let names: Vec<&str> = self.machine.actions.iter().map(|a| &*a.name).collect();
            return failed(404, format!("Unknown action '{name}'. Available: {}", names.join(", ")));
        };
        let body = q.body.trim();
        let json = if body.starts_with('{') { Json::parse(body).ok() } else { None };
        let mut forms = if body.starts_with('{') { vec![] } else { fields(body) };
        forms.extend(fields(&q.query));
        let mut args = vec![];
        for (name, ty) in &action.params {
            let name = e.text(*name).to_owned();
            let raw = forms.iter().find(|(n, _)| *n == name).map(|(_, v)| &**v);
            match argument(e, *ty, json.as_ref().and_then(|j| j.get(&name)), raw) {
                Ok(t) => args.push(t),
                Err(why) => return failed(400, format!("Parameter '{name}': {why}")),
            }
        }
        match e.next_state(&self.machine, self.state, action.function, &args) {
            Ok(state) => self.state = state,
            Err(why) => return failed(500, why),
        }
        self.steps += 1;
        let state = self.state_json(e);
        if self.recent.len() == RECENT {
            self.recent.pop_front();
        }
        self.recent.push_back(obj! { "step": self.steps, "action": &action.name, "state": state.clone() });
        let out = obj! { "ok": true, "machine": self.name(e), "action": &action.name, "stepCount": self.steps, "state": state };
        pretty(200, &out)
    }

    fn answer(&mut self, e: &mut Elab, q: &Question) -> Reply {
        if let Some(name) = q.path.strip_prefix("/action/") {
            return self.act(e, name.strip_suffix('/').unwrap_or(name), q);
        }
        if q.path.starts_with("/state") {
            return pretty(200, &obj! {
                "ok": true,
                "machine": self.name(e),
                "stepCount": self.steps,
                "isAxiomFree": self.axiom_free,
                "state": self.state_json(e),
                "recentActions": self.recent.iter().cloned().collect::<Json>(),
            });
        }
        if q.path.starts_with("/spec") {
            return pretty(200, &self.spec(e));
        }
        Reply::new(200, HTML, include_str!("../../template/machine.html").replace("{{name}}", self.name(e)).replace(OWN, ""))
    }
}

pub fn serve(server: Server, e: &mut Elab, mut app: MachineApp) {
    listen(server, |q, asked| asked.answer(app.answer(e, &q)));
}
