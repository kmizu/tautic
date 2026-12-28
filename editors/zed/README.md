# Tautic for Zed

Install JDK 25 once, check that `java -version` works on PATH and restart Zed.
Open a .taut file in a trusted project for highlighting, proof goals on hover,
inlay hints and quick fixes. The extension downloads the [Tautic CLI](https://github.com/tautic-lang/tautic/releases/tag/v0.1.12)
from GitHub once per version and caches it in Zed's extension work directory.
If a required CLI or kernel JAR, Scala library or Prelude file is missing or empty,
restart the language server while online. The extension checks the replacement
before swapping it into the cache.

For offline use, install the CLI ahead of time on PATH or set
`lsp.tautic.binary.path` to its absolute launcher path. No sbt is required.

[Examples](https://github.com/tautic-lang/tautic/tree/main/examples) · [Report issues](https://github.com/tautic-lang/tautic/issues)

## Run a program

Use the gutter next to `def main` or **task: spawn** and select **Tautic: Run Current File** for Windows or Linux/macOS. The task saves the current file, runs `tautic run` and opens an interactive terminal at the project root. Running a program can perform real I/O.

Zed tasks use a CLI on PATH or the CLI downloaded by the language server in Zed's default data directory. For a custom data directory or a custom LSP launcher, add the launcher's bin directory to PATH. Wait for the first download to complete before running.

## Test a program

Choose **Tautic: Test Current File** in **task: spawn** for your platform to run sibling `.test.json` cases against the saved file. This requires a CLI with `tautic test` support. See [scenario tests](https://github.com/tautic-lang/tautic/blob/main/docs/TOOLING.md).
