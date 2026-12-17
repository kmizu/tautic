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

---

## 2. Project Workflow (`init`, `tautic.toml`, `build`, `watch`)

### Scaffold a New Project

```bash
tautic init my-verified-app
cd my-verified-app
```

This creates:
- `tautic.toml` — declarative project manifest
- `src/Main.taut` — verified starter module using `MachineInt` (`Int32`) and `requires`/`ensures`
- `.github/workflows/tautic.yml` — ready-to-use GitHub Actions workflow with SARIF upload

### `tautic.toml` Manifest

```toml
[project]
name = "my-verified-app"
src = "src"
strict = true
total = true

[extract]
targets = ["scala3", "ts"]
out_dir = "dist"
```

### Verify & Extract Everything (`tautic build`)

```bash
tautic build
```

Verifies every `.taut` file under `src` with your configured `--strict` and `--total` gates and writes extracted production code to `dist/<target>/<Module>.<ext>` (`scala3`, `ts`, `js`, `haskell`, `ocaml`). Pass `--json` for machine-readable build reports.

### Live Watch Mode (`tautic watch`)

```bash
tautic watch src --strict
```

Re-verifies modified `.taut` files automatically on save inside a single warm JVM process.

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

See [examples/HelloApp.taut](https://github.com/kmizu/tautic/blob/main/examples/HelloApp.taut), [stdlib/String.taut](https://github.com/kmizu/tautic/blob/main/stdlib/String.taut), and [stdlib/AppIO.taut](https://github.com/kmizu/tautic/blob/main/stdlib/AppIO.taut).
