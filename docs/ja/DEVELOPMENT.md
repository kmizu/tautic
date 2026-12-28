# Tautic 本体の開発

コンパイラ、カーネル、標準ライブラリを変更する人のためのページです。Tautic でプログラムを書く場合は[はじめに](GETTING_STARTED.md)から読んでください。

## ビルドとテスト

リポジトリからビルドするには JDK 25 と sbt が必要です。

```bash
sbt test                             # カーネルを含むすべてのテスト
sbt kernel/test                      # カーネル単体の健全性テスト
sbt "run verify-project . --strict --classical"  # すべての .taut ファイルを検証
verification/verify.sh               # カーネルを Lean 4 のモデルと照合
```

`./bin/tautic`（Windows では `.\bin\tautic.cmd`）で、リポジトリの版をそのまま実行できます。`sbt kernel/package` はカーネルだけの JAR を作ります。

## ディレクトリ構成

sbt の `root` は `kernel` に依存します。`kernel` のコンパイルに必要なのは Scala 標準ライブラリだけなので、構文解析、型推論、コード生成を参照できません。理由は[信頼カーネルのアーキテクチャ](KERNEL.md)で説明しています。表でパスのない名前は `src/main/scala/tautic/` の中のディレクトリです。

| ディレクトリ | 内容 |
| --- | --- |
| `/kernel/`（sbt の `kernel`） | 信頼カーネル。項、環境、正規化、正性、停止性、型検査 |
| `syntax` | 字句解析、構文木、パーサ |
| `elab` | エラボレータ、単一化、パターンマッチのコンパイル |
| `tactic` | タクティクと証明探索 |
| `own` | [所有権の検査](OWNERSHIP.md) |
| `backend` | LLVM と WebAssembly への出力 |
| `extract` | 証明の消去 |
| `lsp` | 言語サーバー |
| `ai`、`ui` | AI エージェント向けの MCP サーバーと証明サーバー、REPL、Tautic Studio |
| `/stdlib/`、`/examples/` | 標準ライブラリと[サンプル](EXAMPLES.md) |
| `/editors/` | VS Code と Zed の拡張 |
| `/plugins/` | [AI エージェント用のプラグイン](AI_AGENT_GUIDE.md) |
| `/web/` | ブラウザ版の Playground と [WebAssembly 用のツール](../../web/README.md) |
| `/docs/` | このサイトと[各言語の訳](../TRANSLATING.md) |

## 測定と計画

- [Go・Rust との速度比較](../../benchmarks/README.ja.md)
- [AI エージェントが Tautic をどれだけ書けるかの測定](../../bench/ai/README.md)
- [`verify` だけで証明できるもの](../../bench/automation/README.md)
- [Lean 4 によるカーネルの検証](KERNEL_VERIFICATION.md)
- [開発ロードマップ](../../ROADMAP.md)と[言語を育てる方針](ROADMAP.md)
