# Sales server

A small service that adds up sales. It imports CSV, keeps the sales in a file and answers questions about them as JSON over HTTP.

```bash
tautic compile examples/sales-server -o sales-server
./sales-server sales.csv 8000
```

The server creates `sales.csv` if it does not exist. It listens for programs on this computer only.

```bash
curl --data-binary @december.csv http://127.0.0.1:8000/sales
curl 'http://127.0.0.1:8000/totals?since=2026-12-01&until=2026-12-31'
```

```json
{"total":"0.70","shops":[{"shop":"Kyoto","total":"1.20"},{"shop":"Osaka","total":"-0.50"}]}
```

An import needs the columns `date`, `shop` and `amount` in any order. One bad line refuses the whole import and names the line. `since` and `until` are part of the period, and both can be left out.

## What is proved

`totalsAreComplete` in [Ledger.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Ledger.taut) holds for every list of sales and every period:

> The totals of the shops add up to exactly the sales in the period.

So no sale is lost or counted twice between the list and the answer. `tautic check` verifies the proof without axioms. The proof does not cover reading the CSV, the file or HTTP. Two tests cover those. `tautic test examples/sales-server` sends the requests of [Main.test.json](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.test.json) to a server in a simulated computer. The tests of Tautic start the real one, import sales and start it again.

## Files

| File | Purpose |
| --- | --- |
| [Ledger.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Ledger.taut) | Sales, totals and proofs |
| [Import.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Import.taut) | CSV |
| [Api.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Api.taut) | The answer to each request, without input or output |
| [Main.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.taut) | File, network and start |

## Limits

- All sales are in memory, and each request for totals reads all of them.
- Sales are written to the file before the client gets an answer. The program does not force the disk to write, so a power failure can lose the newest ones.
- There is no login. Put a proxy in front before other computers may connect.
