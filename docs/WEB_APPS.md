# Verified Web Applications & Temporal Logic (`Web.taut`, `Temporal.taut`, `serve-web`)

Tautic lets you build **stateful HTTP Web applications** (HTML UI + JSON API), **serve them live** with zero external dependencies (`tautic serve-web`), and **formally verify** both universal safety invariants ($\square P$), HTTP response safety ($\square \text{No5xx}$), access control, and Linear Temporal Logic (LTL) workflow properties ($P \;\mathcal{U}\; Q$, $\lozenge Q$) with **0 axioms** and **0-byte proof erasure**.

---

## 1. Architecture: Stateful Transition System (`WebApp[S]`)

In [stdlib/Web.taut](https://github.com/kmizu/tautic/blob/main/stdlib/Web.taut), a Web application is a pure, total state machine:

```scala
case class StepOut[State](state: State, response: HttpResponse)

case class WebApp[State](
  init: State,
  handle: State => HttpRequest => StepOut[State]
)
```

Because `handle` is pure and total:
1. **`tautic serve-web`** runs it directly as a live HTTP server (`GET`/`POST`/`PUT`/`DELETE`, HTML & JSON responses, synchronized state updates).
2. **`stdlib/Temporal.taut`** reasons about every possible execution trace `runTrace(app, app.init, reqs)` and every response sequence `runResponses(app, app.init, reqs)`.
3. **5-language extraction** compiles the exact same verified handler to Scala 3, TypeScript, JavaScript, Haskell, or OCaml with all proofs erased to 0 bytes.

---

## 2. Linear Temporal Logic (LTL) & Universal Safety (`stdlib/Temporal.taut`)

[stdlib/Temporal.taut](https://github.com/kmizu/tautic/blob/main/stdlib/Temporal.taut) provides four 0-axiom LTL operators over execution traces:

| Operator | LTL | Meaning |
| --- | --- | --- |
| `Always[S](P, trace)` | $\square P$ | **Safety**: `P(s)` holds in **every** state along the trace |
| `Eventually[S](P, trace)` | $\lozenge P$ | **Liveness**: `P(s)` holds in **at least one** state along the trace |
| `Until[S](P, Q, trace)` | $P \;\mathcal{U}\; Q$ | **Protocol**: `P(s)` holds in every state **until** `Q(s)` becomes true |
| `Next[S](P, trace)` | $\bigcirc P$ | **Step**: `P(s)` holds in the immediate next state |

And two universal inductive meta-properties proven once for ALL `WebApp[S]`:
- **`safetyAlways`**: prove `Inv(app.init)` and single-step preservation `Inv(s) => Inv(handle(s, req).state)` -> automatically proves **`Always(Inv, runTrace(app, app.init, reqs))`** for **EVERY arbitrary HTTP session of ANY length**!
- **`responseSafety`**: prove `Inv(s) => RespOk(handle(s, req).response)` -> automatically proves **`Always(RespOk, runResponses(app, app.init, reqs))`** (for example, **the server can NEVER return HTTP 500**!).

---

## 3. Running a Verified Web App Live (`tautic serve-web`)

Launch the verified authenticated Task Board in [examples/VerifiedWebApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedWebApp.taut):

```bash
./bin/tautic serve-web examples/VerifiedWebApp.taut --port 8080 --strict
```

Then open `http://localhost:8080/` in your browser or test the JSON API:

```bash
curl http://localhost:8080/api/state
curl -X POST http://localhost:8080/api/tasks -d "Unauthorized"   # -> 401
curl -X POST http://localhost:8080/api/login                      # -> 200
curl -X POST http://localhost:8080/api/tasks -d "Ship Tautic Web" # -> 201
```
