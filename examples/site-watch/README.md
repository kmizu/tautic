# Site watch

Checks web sites at regular times, keeps the results in SQLite and reports changes to a webhook.

```bash
tautic compile examples/site-watch -o site-watch
./site-watch settings.json watch
```

The settings are JSON. Only `database` and `sites` are needed, with a name and an address for each site.

```json
{
  "database": "watch.db",
  "every": "1m",
  "timeout": "10s",
  "failures": 2,
  "together": 10,
  "webhook": "https://chat.example.com/hooks/42",
  "sites": [
    {"name": "home", "url": "https://example.com/", "contains": "Example"},
    {"name": "old page", "url": "https://example.com/old", "status": 404}
  ]
}
```

A site is good when it answers with `status`, which is 200 if it is left out, and the text contains `contains`. After `failures` failed checks in a row, 2 if left out, the site counts as down. Up to `together` sites are checked at the same time, 10 if left out, so a slow site does not hold up the others. The webhook gets a notice when a site goes down and when it is back:

```json
{"site":"home","state":"down","at":"2026-12-27T00:43:38.254Z","detail":"status 500"}
```

With the environment variable `SITE_WATCH_SECRET`, each notice has a header `X-Signature` with the HMAC-SHA256 of its text, so the receiver can tell that it is genuine.

`./site-watch settings.json once` checks every site once, for example from cron. `report` shows the last 24 hours:

```
home: 99.93% of 1440 checks good, 84 ms on average, now up
```

SQLite must be installed. Compiling needs its development files, such as the package `libsqlite3-dev`.

## What is proved

[Alarm.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Alarm.taut) decides when to send a notice. These hold for every sequence of good and failed checks:

- `noticesTellTheState`: no notice repeats the one before, and the last one tells the present state of the site.
- `failuresAreCounted` and `downNeedsFailures`: a notice that a site is down needs at least `failures` failed checks in a row.

`tautic check` verifies the proofs without axioms. They do not cover the network and the database. `tautic test examples/site-watch` runs the cases of [Main.test.json](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.test.json) with a simulated network and a database that is gone afterwards. Another test runs the program with a real server, a receiver that refuses notices for a while, and a restart after each round.

## How notices survive a failure

A check, the new state of the site and the notice are stored in one transaction. A notice stays in the database until the receiver answers with a status from 200 to 299, and they arrive in their order. If the program stops between the answer and the next write, the receiver gets that notice twice.

## Files

| File | Purpose |
| --- | --- |
| [Alarm.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Alarm.taut) | When to send a notice, with proofs |
| [Settings.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Settings.taut) | Reads and checks the settings |
| [Store.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Store.taut) | SQLite |
| [Main.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.taut) | Requests, notices and commands |

## Limits

- Redirects are not followed. Such an answer has a status like 301.
- Old checks are never deleted.
