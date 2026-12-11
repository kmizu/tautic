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

Routes are written cleanly with **`String` literal pattern matching** (exhaustiveness-checked via `case _`):

```scala
req.path match {
  case "/api/reserve" => doReserve(s)
  case "/api/pay"     => doPay(s)
  case "/api/ship"    => doShip(s)
  case "/api/cancel"  => doCancel(s)
  case "/api/refund"  => doRefund(s)
  case _              => StepOut[ShopState](s, notFound("Route not found"))
}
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

---

## 4. Real-World Verified Business-Logic Web Apps (All Runnable Live!)

Tautic ships with three complete, interactive business-logic Web applications (each with clickable HTML buttons, JSON APIs, and 0-axiom universal safety proofs across **all** HTTP sessions):

1. **E-Commerce Order, Inventory, Payment & Refund ([examples/VerifiedEcommerceApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedEcommerceApp.taut))**:
   - Proves `stock + reserved + shipped === 10` (no overselling), `customerWallet + storeRevenue === 10_000` (no double-charge / no double-refund), unpaid orders can never ship, and zero 5xx errors.
   - Run: `./bin/tautic serve-web examples/VerifiedEcommerceApp.taut --port 8080 --strict`
2. **Double-Entry Bank & Escrow Ledger ([examples/VerifiedEscrowApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedEscrowApp.taut))**:
   - Proves `balA + balB + escrow === 100_000` (exact double-entry conservation), `dailyTransferred <= 50_000`, no double-release, and zero 5xx errors.
   - Run: `./bin/tautic serve-web examples/VerifiedEscrowApp.taut --port 8081 --strict`
3. **Seat Reservation & Cancellation-Fee Refund ([examples/VerifiedBookingApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedBookingApp.taut))**:
   - Proves `available + held + confirmed === 50` (zero double-booking), exact 20% cancellation fee + refund conservation (`customerBalance + venueRevenue === 100_000`), and sold-out rejection.
   - Run: `./bin/tautic serve-web examples/VerifiedBookingApp.taut --port 8082 --strict`
4. **Full-Stack Task Tracker + JSON REST API ([examples/VerifiedTaskTrackerApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedTaskTrackerApp.taut))**:
   - Combines URL query filtering (`GET /api/tasks?status=open`), URL-decoded HTML forms (`POST /tasks` with `redirectTo("/")`), RFC 8259 JSON REST creation (`POST /api/tasks` parsed by `jsonParse`), match-guarded path routing (`POST /api/tasks/<id>/complete`), XSS-safe HTML (`safeLi` / `htmlEscape`), and an LTL `Always` invariant (`openCount + doneCount === totalCount <= nextId`).
   - Run: `./bin/tautic serve-web examples/VerifiedTaskTrackerApp.taut --port 8083 --strict`
