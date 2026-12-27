# Private tasks

A web service where each user has a list of tasks that nobody else can see. It has registration, sessions, forms and a SQLite database, and its pages need no JavaScript.

```bash
tautic compile examples/private-tasks -o private-tasks
./private-tasks tasks.db 8000
```

Open <http://127.0.0.1:8000/> and register. The server accepts only programs on the same computer. With a certificate and its key as PEM files, it uses `https`:

```bash
./private-tasks tasks.db 8443 fullchain.pem privkey.pem
```

SQLite 3.35 or later must be installed. Compiling needs its development files, such as the package `libsqlite3-dev`.

## What is proved

[Rules.taut](src/Rules.taut) decides what a request may do before anything reaches the database. These hold for every request:

- `strangersReachNoTask`: without a session, no request reads or changes a task.
- `usersActForThemselves`: with a session, a request acts for the owner of this session and for nobody else.
- `forgedRequestsAreRefused`: a page of another site can do nothing, whoever is signed in.

[Store.taut](src/Store.taut) has the only statements about tasks. `ownerIsTheUser` and `statementsStayWithOwner` say that the first parameter of each is the user, and that its text limits it to tasks of this owner.

`tautic check` verifies the proofs without axioms. They do not cover SQLite, the browser, or the step from a cookie to its user. `tautic test examples/private-tasks` runs the cases of [Main.test.json](src/Main.test.json), where two users try to change each other's tasks. Another test runs the program with real connections, a restart and `https`.

## How it protects users

- The database has a PBKDF2 key with a random salt instead of each password, and a digest instead of the token of each session. A session ends after a week or when the user signs out.
- An address has ten tries to sign in or register in 15 minutes. An unknown name takes as long as a wrong password.
- Scripts cannot read the cookie. Texts of users are escaped, and the header `Content-Security-Policy` forbids all scripts.

## Files

| File | Purpose |
| --- | --- |
| [Rules.taut](src/Rules.taut) | Who may do what, with proofs |
| [Tries.taut](src/Tries.taut) | The limit for passwords |
| [Store.taut](src/Store.taut) | SQLite |
| [Pages.taut](src/Pages.taut) | HTML |
| [Main.taut](src/Main.taut) | Requests, sessions and the start |

## Limits

- Nobody can change or reset a password.
- The server uses one processor core. It checks passwords in parts of about 5 milliseconds and serves the others in between, but three checks at the same time take as long as three after each other.
- Tries are counted in memory, so a restart forgets them. Behind a proxy, all users have the same address and share the ten tries.
