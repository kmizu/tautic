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

To build a server that runs without Tautic, use [HttpServer](DATA_LIBRARY.md#http-servers-and-clients) with the same `handle` function. For a server with users and a database, see [Users and sessions](DATA_LIBRARY.md#users-and-sessions).

---

## 4. Real-World Verified Business-Logic Web Apps (All Runnable Live!)

These interactive examples include HTML forms, JSON APIs and axiom-free proofs of their business rules.

1. **E-Commerce Order, Inventory, Payment & Refund ([examples/VerifiedEcommerceApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedEcommerceApp.taut))**:
   - Proves `stock + reserved + shipped === 10` (no overselling), `customerWallet + storeRevenue === 10_000` (no double-charge / no double-refund), unpaid orders can never ship, and zero 5xx errors.
   - Run: `./bin/tautic serve-web examples/VerifiedEcommerceApp.taut --port 8080 --strict`
2. **Double-Entry Bank & Escrow Ledger ([examples/VerifiedEscrowApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedEscrowApp.taut))**:
   - Proves `balA + balB + escrow === 100_000` (exact double-entry conservation), `dailyTransferred <= 50_000`, no double-release, and zero 5xx errors.
   - Run: `./bin/tautic serve-web examples/VerifiedEscrowApp.taut --port 8081 --strict`
3. **Seat Reservation & Cancellation-Fee Refund ([examples/VerifiedBookingApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedBookingApp.taut))**:
   - Proves conservation of seats and funds, rejection of new holds when sold out, replay safety, and limits on charges and refunds per reservation. [Try the replay example](#retrying-a-booking).
   - Run: `./bin/tautic serve-web examples/VerifiedBookingApp.taut --port 8082 --strict`
4. **Full-Stack Task Tracker + JSON REST API ([examples/VerifiedTaskTrackerApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedTaskTrackerApp.taut))**:
   - Combines URL query filtering (`GET /api/tasks?status=open`), URL-decoded HTML forms (`POST /tasks` with `redirectTo("/")`), RFC 8259 JSON REST creation (`POST /api/tasks` parsed by `jsonParse`), match-guarded path routing (`POST /api/tasks/<id>/complete`), XSS-safe HTML (`safeLi` / `htmlEscape`), and an LTL `Always` invariant (`openCount + doneCount === totalCount <= nextId`).
   - Run: `./bin/tautic serve-web examples/VerifiedTaskTrackerApp.taut --port 8083 --strict`

## Retrying a booking

Each CLI invocation is a separate session. Pass commands as `operation:bookingId:requestId`. This sequence holds two seats, confirms booking 1, retries, cancels and retries the original confirmation once more.

```bash
app=examples/VerifiedBookingApp.taut
args=(hold:1:1 hold:2:2 confirm:1:3 confirm:1:3 cancel:1:4 confirm:1:3 snapshot)
bash bin/tautic check "$app" --strict --total
bash bin/tautic run "$app" --strict -- "${args[@]}"
bash bin/tautic compile "$app" --backend native --strict -o target/booking
./target/booking "${args[@]}"
bash bin/tautic compile "$app" --backend jvm --strict -o target/booking.jar
java -jar target/booking.jar "${args[@]}"
```

Each command prints three tab-separated fields containing the HTTP status, original response JSON and current state JSON with this step's event. The first confirmation charges 5,000. The cancellation refunds 4,000. The final retry returns the original 201 response with a balance of 95,000. The current balance remains 99,000 and the event is `none`. The optional `snapshot` argument prints all seat updates and stored receipts as JSON, newest first.

Start the HTTP version with `bash bin/tautic serve-web examples/VerifiedBookingApp.taut --port 8082 --strict`. Use the [local form](http://127.0.0.1:8082/) or run the following in a second terminal.

```bash
base=http://127.0.0.1:8082/api
curl -i -d 'booking=1&request=1' "$base/hold"
curl -i -d 'booking=2&request=2' "$base/hold"
curl -i -d 'booking=1&request=3' "$base/confirm"
curl -i -d 'booking=1&request=3' "$base/confirm"
curl -i -d 'booking=1&request=4' "$base/cancel"
curl -i -d 'booking=1&request=3' "$base/confirm"
curl "$base/state"
curl "$base/snapshot"
```

All four POST operations (`hold`, `confirm`, `release`, `cancel`) now require the exact body format `booking=1&request=3` in that order. IDs are positive decimal integers without leading zeroes. Invalid or empty bodies return 400 without reserving a request ID. Use a new booking ID after release or cancellation. A well-formed request records the first result, including a refusal when sold out. Reusing the same request ID for another booking or operation returns 409. Read JSON numbers with arbitrary precision for large IDs.

[Replay proofs](../examples/BookingReplay.taut) cover any intervening list of commands. [Accounting proofs](../examples/BookingAccounting.taut) establish nonnegative totals, 50 seats and 100,000 in funds. [Payment proofs](../examples/BookingPayments.taut) relate each balance change to its event and prove `0 ≤ refunds ≤ charges ≤ 1` for each booking ID and every finite command sequence. The HTTP proofs cover the pure handler's states and status codes. Host errors, external payment processing, persistence and multi-process execution are outside this model. A proof relating the aggregate counters to a recount of the latest status of every ID remains open.

Run `sbt "testOnly tautic.backend.BookingParitySuite"` to compare 70 commands and the final snapshot across the reference runner, HTTP, native C and a standalone JAR. The suite also verifies that bypassing receipts breaks the proof. The demo keeps the full history in memory for the lifetime of one process and lookup takes linear time. Use `/api/snapshot` for local diagnostics only.
