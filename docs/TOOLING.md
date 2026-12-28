# Practical CLI, Project Workflow, LSP & CI/CD

Tautic is designed as a practical everyday engineering tool — not just an academic prover. It ships with fast CLI launchers, project scaffolding (`tautic.toml`), live watch mode, a zero-dependency Language Server Protocol (LSP) server, automatic specification doc generation, and CI-native SARIF / JUnit reporters.

---

## 1. Fast CLI Launcher (`bin/tautic` / `bin/tautic.cmd`)

Instead of paying `sbt` startup time on every command, use the included wrapper script (add `bin/` to your `PATH`):

```bash
# macOS / Linux
./bin/tautic version
./bin/tautic check examples/VerifiedMachineInt.taut --strict

# Windows
.\bin\tautic.cmd version
.\bin\tautic.cmd check examples\VerifiedMachineInt.taut --strict
```

The first invocation caches the compiled classpath under `target/.tautic.classpath` and automatically sets `TAUTIC_STDLIB`. Subsequent commands start directly on the JVM in milliseconds. You can also override the stdlib path with `--stdlib <dir>` or the `TAUTIC_STDLIB` environment variable.

Run `tautic` without arguments to list all commands. Besides those on this page, `tautic repl` reads declarations and `#eval` commands interactively, `tautic goals draft.taut` shows the open `?holes` of a file, and `tautic search stdlib/Sorting.taut sort` finds definitions and properties.

---

### Check an installation

Run `tautic doctor` to see the Tautic version, running Java version and location, the checked Prelude path and the detected clang. Use `tautic doctor --json` for automation. A missing compiler only fails the command with `--native`. The compiler probe checks `--version`, so use a native build to test linking. An invalid explicit `--stdlib` or `TAUTIC_STDLIB` is reported even when a fallback library exists.

In VS Code, **Tautic: Check Installation** runs the same check with the extension's launcher and displays the result in **Tautic Doctor**.

## 2. Project Workflow (`init`, `tautic.toml`, `build`, `watch`)

### Scaffold a New Project

```bash
tautic init my-verified-app
cd my-verified-app
tautic run -- Alice
tautic test
tautic build
./dist/Main Alice
```

This creates:
- `tautic.toml` — declarative project manifest
- `src/Main.taut` — verified starter module using `MachineInt` (`Int32`) and `requires`/`ensures`
- `.github/workflows/tautic.yml` installs the Tautic version that created the project, runs the checks and scenarios, and archives SARIF and the compiled program as Actions artifacts. Update its source paths if you move the entry point.

The starter proves the single output line `Alice: 5000` in `receiptForAlice`. Without arguments it prints `Total: 5000`.

With no path, `run` and `compile` use the current directory. A directory selects `Main.taut` under the manifest's `src` and checks its dependency closure. Only explicit `false` disables `strict` or `total`, and `--strict` or `--total` can re-enable them. Compilation writes under `out_dir` with base name `Main` unless overridden with `-o`. Explicit files still use CLI verification flags. Use `build` to check all sources and compile `Main.taut`.

### Scenario tests (development CLI)

`tautic test` reads the starter's `src/Main.test.json`. For a single file, `tautic test examples/VerifiedNote.taut --strict --total --json` selects the adjacent `VerifiedNote.test.json`. As with `run`, project mode applies manifest checks and file mode uses CLI flags.

Each case needs a unique `name` and exact `stdout` with LF newlines. Optional `args` and `stdin` are string arrays. Exhausted input returns an empty string. Supply initial virtual paths and contents in `files`, list blocked paths in `denyWrites`, and use `expectFiles` to compare the entire final map. Paths are literal keys. `stderr` and `exitCode` are compared if they are present. Each case starts fresh and never accesses live application files. Failures exit with code 1.

Use `AppTest.simulate` in a property to prove outcomes. The newest file binding comes first and `lookupFile` reads its current value. The CLI independently runs the checked entry point for AppIO, Eff, IO and pure values. Parallel programs are unsupported.

```json
[
  {
    "name": "read back new note",
    "stdin": ["new"],
    "files": {"note.txt": "old"},
    "stdout": "saved: new\n",
    "expectFiles": {"note.txt": "new"}
  },
  {
    "name": "preserve note after denied write",
    "stdin": ["new"],
    "files": {"note.txt": "old"},
    "denyWrites": ["note.txt"],
    "stdout": "unchanged: old\n",
    "expectFiles": {"note.txt": "old"}
  }
]
```

A server is tested with `requests`. Each arrives when the one before has its answer, or when the server waits for more, and the case ends when all have an answer. This is one case of the [sales server](../examples/sales-server/README.md):

```json
{
  "name": "imports sales and adds them up",
  "args": ["sales.csv"],
  "now": 1767225600000,
  "requests": [
    {"path": "/sales", "body": "date,shop,amount\n2026-12-01,Kyoto,1.20\n", "status": 201},
    {"path": "/totals", "response": "{\"total\":\"1.20\",\"shops\":[{\"shop\":\"Kyoto\",\"total\":\"1.20\"}]}"}
  ],
  "stdout": "listening at http://127.0.0.1:8000/totals\n"
}
```

| Field | Meaning |
| --- | --- |
| `requests` | HTTP requests with `path` and optionally `method`, `body` and `port`. The method is `GET`, or `POST` if there is a body. `status` is 200 unless it is given. `response` is the exact body of the answer, and `contains` has texts that must be in it. `headers` are sent with the request. `expectHeaders` has headers of the answer, or null for one that must be missing. |
| `clients` | Connections of other kinds: `port`, the text it `sends`, and the exact text it `receives` |
| `peers` | Other computers to which the program connects: `host`, `port`, `sends`, and all it `receives` |
| `programs` | Other programs: `program`, and optionally `args`, `stdout`, `stderr` and `exitCode`. Without `args`, it answers any arguments. |
| `expectCommands` | The exact commands that ran, such as `[["git", "push"]]` |
| `databases` | [SQLite](DATA_LIBRARY.md#sqlite) databases that exist before the start: the path, and the statements that make it |
| `expectRows` | Queries after the end: `database`, `query`, and the exact `rows` |
| `env`, `now` | Environment variables, and the clock in milliseconds since 1970 |

Random bytes count up from 0 during a case, so tokens and salts are the same in each run. [Private tasks](../examples/private-tasks/src/Main.test.json) signs in this way and sends its cookie with the next requests.

A program with `Sqlite.taut` uses the real SQLite library, which must be installed. Each path stands for a database that is gone after the case. This is one case of [Site watch](../examples/site-watch/README.md), shortened:

```json
{
  "name": "keeps a notice that the receiver refuses",
  "args": ["settings.json", "once"],
  "databases": {"watch.db": "CREATE TABLE alarms (site TEXT PRIMARY KEY, down INTEGER NOT NULL, failures INTEGER NOT NULL); INSERT INTO alarms VALUES ('home', 0, 1)"},
  "stdout": "home: status 500\n",
  "expectRows": [{"database": "watch.db", "query": "SELECT sent FROM notices", "rows": [[0]]}]
}
```

- Bytes in `rows` are written like `"x'00ff'"`, and integers of more than 53 bits as a text.
- A path in `denyWrites` cannot be opened. Databases do not count for `expectFiles`, and `readFile` and `deleteFile` do not see them.
- `ATTACH` works only with `':memory:'`, and `VACUUM INTO` is refused, because they could reach your files.
- `datetime('now')` and `random()` in a statement are not simulated. Pass the time of `currentMillis` as a parameter instead.
- Other functions of C fail with `unavailable`.

Nothing reaches the real network. [Simulating a whole computer](EFFECTS.md#simulating-a-whole-computer) explains the rules and has the same for proofs.

### `tautic.toml` Manifest

```toml
[project]
name = "my-verified-app"
src = "src"
tautic = "0.1.10"
strict = true
total = true

[build]
out_dir = "dist"
```

`tautic` is the oldest version of Tautic that can check the project. An older one stops with `E131` instead of errors about features it does not know. `tautic init` writes the version in use. A package states its own version in the same way.

### Warnings

A warning points at code that is allowed but probably wrong, such as a `case` that no value can reach (`W001`), or a former name such as `Nat` for `BigUInt` (`W002`). An editor offers a Quick Fix that writes the present names in the whole file. `check`, `build`, `verify-project`, `watch`, the editor and the MCP server show warnings about your files, not about imported ones. They do not change the exit code. In JSON they are in `diagnostics` with `"severity": "warning"`, also when `ok` is true.

### Use Packages (`tautic add`, `tautic fetch`)

A package is a Git repository with a `tautic.toml` and `.taut` files, tagged with versions such as `v1.2.0`. There is no central registry.

```bash
tautic add https://github.com/someone/csvkit              # the newest version tag
tautic add https://github.com/someone/csvkit --tag v1.2.0
tautic add ../shapes                                      # a directory on this computer
tautic fetch                                              # download what tautic.lock names, for example in CI
```

`add` writes the dependency to the manifest and downloads it:

```toml
[dependencies]
csvkit = { git = "https://github.com/someone/csvkit", tag = "v1.2.0" }
parser = { git = "https://github.com/someone/parser", rev = "0123456789012345678901234567890123456789" }
shapes = { path = "../shapes" }
```

The name on the left is the one that `import csvkit.Table.*` uses. See [Packages in the language guide](LANGUAGE.md#packages).

- **Exact versions.** `tautic.lock` records the commit and a SHA-256 of the files of each package. Commit it together with the manifest. If a tag moves to another commit or a downloaded file changes, the build stops.
- **Choice of versions.** A build has one version of each package. If several manifests name the same package, Tautic uses the highest version among them, never a newer one that nobody asked for. Versions with different first numbers are incompatible, and before 1.0 so are those with different second numbers. Tautic reports such a conflict. A `path` or `rev` in the project itself settles it.
- **Network.** Only `add` and `fetch` use it. Checking, running and compiling work offline and say when a package is missing. Git must be installed, and private repositories use your Git credentials.
- **Trust.** Nothing in a package runs when it is downloaded, and the kernel checks its proofs with yours. `--strict` rejects axioms in a package as well. A package can still contain a wrong program without a proof, so read what you depend on.

Downloads are stored in `~/.tautic/packages`. Set `TAUTIC_PACKAGES` to use another directory. A downloaded package cannot refer to directories by `path`.

### Verify and Compile a Project (`tautic build`)

```bash
tautic build
```

Verifies every `.taut` file under `src` with your configured `--strict` and `--total` gates. If `src/Main.taut` has a `main`, it then compiles the program to `dist/Main`, choosing the output in the same way as [`tautic compile`](NATIVE_AND_MODEL_CHECKING.md). A project without a `main` is only verified. Set the directory with `out_dir` under `[build]`. Pass `--json` for machine-readable build reports.

Project scans for build, watch, verification and editor search skip nested `target`, `dist`, `.git`, `.bloop`, `.metals`, `.idea` and `node_modules` directories. An explicitly selected root is still scanned, even inside a build directory. Both `build` and `verify-project` fail if they find no source files. This catches incorrect CI paths.

### Format Source Files (`tautic fmt`)

```bash
tautic fmt                  # rewrite every .taut file below the current directory
tautic fmt src/Main.taut    # rewrite one file
tautic fmt --check .        # list files that would change and exit with 1, for CI
tautic fmt --stdin < A.taut # print the formatted source
```

The formatter sets the indentation to two spaces per open bracket, normalizes spaces around punctuation, reduces runs of blank lines to one and removes trailing spaces. It keeps your line breaks, comments and the spacing around operators, and it has no options. It leaves a file untouched and reports `F001` if the result would not contain the same tokens on the same lines. Files with an unclosed string or comment are reported and left as they are.

### Check Ownership (`tautic own`)

`tautic own src` checks that native code can free every run-time value without a garbage collector. See [Ownership](OWNERSHIP.md).

### Proofs That Are Checked Once

`check`, `run`, `compile`, `test` and `own` remember which properties of imported files were proved. The next command with the same imports skips those proofs, which halves its time for most programs. The statements, all definitions and everything in your own file are checked every time.

- A proof is skipped only if Tautic itself and every source that was read before it are the same, in the same order. Any change to an import checks it again.
- `--strict` and `tautic verify-project` always check every proof. Use them in CI and before a release.
- The records are in `~/.tautic/proofs`, or under `TAUTIC_HOME`. They are as trusted as the program itself. You can delete them at any time, and `TAUTIC_PROOFS=off` turns them off.

### Live Watch Mode (`tautic watch`)

```bash
tautic watch src --strict
```

On save, the same JVM rechecks changed files and their dependents, including indirect imports. Watching a single file also tracks imports outside the selected directory and notices when a missing module appears. The summary counts outstanding failures across all watched files, including unchanged ones.

---

## 3. Editor Integration via LSP (`tautic lsp`)

[Set up Zed or VS Code](EDITORS.md) for `.taut` highlighting, diagnostics, hover, completion and document symbols via `tautic lsp`.

Tautic includes a built-in **LSP 3.17** server over stdio (`tautic lsp`) with zero external dependencies:

- **Live Diagnostics** (`textDocument/publishDiagnostics`): instant contract (`E066`/`E069`), overflow, termination (`K020`), soundness, and `?hole` info diagnostics
- **Hover** (`textDocument/hover`): hover over any `def`, `property`, `enum`, or `case class` for its kernel-verified signature, or hover over a `?hole` for the open goal and suggested tactics
- **Document Symbols** (`textDocument/documentSymbol`): full file outline
- **Completion** (`textDocument/completion`): keywords, tactics, and in-scope verified declarations

### Example Editor Configs

**Neovim (`nvim-lspconfig` / `vim.lsp.start`)**:
```lua
vim.api.nvim_create_autocmd("FileType", {
  pattern = "tautic",
  callback = function()
    vim.lsp.start({
      name = "tautic-lsp",
      cmd = { "tautic", "lsp" },
      root_dir = vim.fs.dirname(vim.fs.find({ "tautic.toml", ".git" }, { upward = true })[1]),
    })
  end,
})
```

**Helix (`~/.config/helix/languages.toml`)**:
```toml
[language-server.tautic-lsp]
command = "tautic"
args = ["lsp"]

[[language]]
name = "tautic"
file-types = ["taut"]
language-servers = ["tautic-lsp"]
```

---

## 4. CI/CD Reporters (`--format sarif` & `--format junit`)

### GitHub Code Scanning (SARIF 2.1.0)

```bash
tautic verify-project . --strict --format sarif > tautic.sarif
```

Upload `tautic.sarif` via `github/codeql-action/upload-sarif@v3` to annotate contract violations, integer overflows, and kernel errors directly on Pull Request diffs.

### Test Dashboards (JUnit XML)

```bash
tautic verify-project . --strict --format junit > tautic-junit.xml
```

Compatible with GitHub Actions, GitLab CI, Jenkins, and CircleCI test result reports.

---

## 5. Automatic Specification Docs (`tautic doc`)

Generate clean Markdown documentation of all data types, function signatures, verified properties, and kernel trust status directly from any `.taut` module:

```bash
tautic doc examples/VerifiedMachineInt.taut --out docs/VerifiedMachineInt.md
```

---

## 6. Direct Program Execution (`tautic run`, `String`, & `AppIO`)

Tautic is a runnable general-purpose programming language — not only a verifier. With built-in `String` (`"..."`, `++`, `strLen`, `strSlice`, `strContains`, `bigIntToString`, `parseBigInt`) and zero-axiom `AppIO` (`printLine`, `print`, `readLine`, `readFile`, `writeFile`, `getArgs` with `do { ... }` notation), you can write, verify, and execute real CLI applications directly:

```bash
# Verify contracts & properties and execute `main` live with CLI arguments
./bin/tautic run examples/HelloApp.taut --strict -- Alice
# Output: Hello, Alice! Total = $1320
```

See [examples/HelloApp.taut](https://github.com/tautic-lang/tautic/blob/main/examples/HelloApp.taut), [stdlib/String.taut](https://github.com/tautic-lang/tautic/blob/main/stdlib/String.taut), and [stdlib/AppIO.taut](https://github.com/tautic-lang/tautic/blob/main/stdlib/AppIO.taut).
