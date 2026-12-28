//! A `WebApp` of the library `Web` between two requests.

use super::{End, Live, Machine, Runnable, Step, broken};
use tautic_kernel::eval::Val;

/// How many steps of evaluation one request may take.
const STEPS: u64 = 50_000_000;

pub struct WebApp<'a> {
    m: Machine<'a>,
    /// The state, and the function for requests.
    keep: [Val; 2],
}

pub struct WebReply {
    pub status: i32,
    pub kind: String,
    pub body: String,
}

impl Runnable {
    /// Runs `f` with the application that the definition `name` is.
    pub fn web_app<T: Send>(&self, name: &str, f: impl FnOnce(&mut WebApp) -> T + Send) -> Result<T, String> {
        tautic_kernel::on_stack(|| {
            let world = Live { args: vec![] };
            let mut m = Machine::new(self, &world, STEPS, None);
            let keep = initial(&mut m, name).map_err(|e| told(&m, e))?;
            Ok(f(&mut WebApp { m, keep }))
        })
    }
}

fn initial(m: &mut Machine, name: &str) -> Step<[Val; 2]> {
    let root = m.root;
    let v = m.compute(|k| k.eval(0, root))?;
    match m.made(v)? {
        Some(made) if made.ty == "WebApp" => made.last(),
        _ => {
            let shown = m.show(v)?;
            broken(&format!("Definition '{name}' must evaluate to a `WebApp[S]`, found: {shown}"))
        }
    }
}

fn told(m: &Machine, end: End) -> String {
    match end {
        End::Broken(why) => why,
        end => m.told(end),
    }
}

impl WebApp<'_> {
    /// The answer to a request. After an error the state is as before.
    pub fn handle(&mut self, method: &str, path: &str, body: &str) -> Result<WebReply, String> {
        self.m.steps = STEPS;
        self.m.tidy(&mut self.keep);
        self.reply(method, path, body).map_err(|e| told(&self.m, e))
    }

    fn reply(&mut self, method: &str, path: &str, body: &str) -> Step<WebReply> {
        let m = &mut self.m;
        let method = m.ctor("HttpMethod", method, &[]);
        let [path, body] = [path, body].map(|s| m.e.k.text_value(s));
        let request = m.ctor("HttpRequest", "Mk", &[method, path, body]);
        let [state, handle] = self.keep;
        let out = m.apply(handle, &[state, request])?;
        let Some(made) = m.made(out)?.filter(|o| o.ty == "StepOut") else {
            return broken("WebApp.handle did not return StepOut");
        };
        let [state, response] = made.last()?;
        let Some(made) = m.made(response)?.filter(|r| r.ty == "HttpResponse") else {
            return broken("WebApp.handle did not return an HttpResponse");
        };
        let [status, kind, text] = made.last()?;
        let status = m.integer(status)?.map_or(200, |n| n.try_into().unwrap_or(-1));
        let reply = WebReply { status, kind: m.string(kind)?, body: m.string(text)? };
        self.keep[0] = state;
        Ok(reply)
    }
}
