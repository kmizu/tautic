# Tautic for Zed

Install JDK 25 once, check that `java -version` works on PATH and restart Zed.
Open a .taut file in a trusted project for highlighting, proof goals on hover,
inlay hints and quick fixes. The extension downloads the [Tautic CLI](https://github.com/kmizu/tautic/releases/tag/v0.1.2)
from GitHub once per version and caches it in Zed's extension work directory.

For offline use, install the CLI ahead of time on PATH or set
`lsp.tautic.binary.path` to its absolute launcher path. No sbt is required.

[Examples](https://github.com/kmizu/tautic/tree/main/examples) · [Report issues](https://github.com/kmizu/tautic/issues)
