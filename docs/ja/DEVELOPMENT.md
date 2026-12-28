# Tautic 本体の開発

コンパイラ、カーネル、標準ライブラリを変更する人のためのページです。Tautic でプログラムを書く場合は[はじめに](GETTING_STARTED.md)から読んでください。

## ビルドとテスト

リポジトリからビルドするには、[Rust](https://rustup.rs) と C コンパイラ（Windows では clang）が必要です。テストには Python 3.13 を使います。

```bash
cargo build --release --manifest-path rust/Cargo.toml
export PATH="$PWD/rust/target/release:$PATH"

cargo test --release --manifest-path rust/Cargo.toml  # コンパイラの各部分
python3 tests/sources.py                              # 規則やエラーごとのプログラム
tautic verify-project . --strict --classical          # すべての .taut ファイルを検証
verification/verify.sh                                # カーネルを Lean 4 のモデルと照合
```

ほかのテストとその足し方は、[コンパイラの説明](../../rust/README.md)にあります。

## ディレクトリ構成

パスのない名前は `rust/` の中のディレクトリです。`kernel` はほかのどれにも依存しません。理由は[信頼カーネルのアーキテクチャ](KERNEL.md)で説明しています。

| ディレクトリ | 内容 |
| --- | --- |
| `kernel` | 信頼カーネル。項、環境、正規化、正性、停止性、型検査 |
| `syntax` | 字句解析、構文木、パーサ、名前の解決 |
| `elab` | エラボレータ、単一化、タクティク、証明探索、反例探し、モデル検査 |
| `erase` | 証明の消去 |
| `backend` | [所有権の検査](OWNERSHIP.md)と、LLVM と WebAssembly への出力 |
| `runtime` | ネイティブのプログラムの C ランタイム。`tautic run` も使う |
| `cli` | `tautic` コマンド、言語サーバー、AI エージェント向けの MCP サーバーと証明サーバー、REPL、Tautic Studio |
| `web` | ブラウザ版の Playground のコンパイラ |
| `lean` | Lean のモデルと照合するための質問 |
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
