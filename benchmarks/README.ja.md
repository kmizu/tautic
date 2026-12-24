# GoとRustとの速度比較

[English](README.md) · [測定結果](RESULTS.md)

同じ課題のプログラム16本を、Tautic、Go、Rustで書いています。スクリプトがビルドし、全版の出力が一致することを確かめてから、時間と最大メモリを測ります。

```bash
python3 benchmarks/run.py                      # 全プログラムを5回ずつ、約4分
python3 benchmarks/run.py --only fib,sieve --runs 3
python3 benchmarks/run.py --check              # 小さな入力で出力だけを照合
python3 benchmarks/run.py --write              # RESULTS.md と results.json も更新
```

LinuxかmacOSで、Python 3.9、JDK 25、clang 15、Go 1.22、Rust 1.85（いずれもそれ以降）が必要です。階乗のプログラムのために、Cargoが `num-bigint` をダウンロードします。

## 何を比べているか

- **Go** と **Rust** の列は、連結リストや木など、Tautic版と同じアルゴリズムとデータ構造を使います。書き方は各言語の普通の書き方なので、GoとRustは節をその場で書き換えます。
- **Go, usual** と **Rust, usual** の列は、配列、ハッシュマップ、文字列ビルダーなど、その言語で普通に選ぶ方法で同じ課題を解きます。左の列と同じプログラムになる場合は空欄です。

前者は生成したコードの質、後者は今の利用者が感じる差を表します。「usual」の幾何平均では、版が1つしかない課題はその版を使います。

そのほかの条件は次のとおりです。

- 各コンパイラの通常のリリース設定を使います（`tautic compile --backend llvm`、`go build`、`cargo build --release`）。測定するマシンに合わせた調整はしません。
- Tauticの `BigInt` は桁あふれしません。GoとRustは、桁あふれを検査しない64ビット整数を使います。大きな整数が必要な `factorial` だけは、どの言語も多倍長整数です。
- 入力はコマンドラインから渡すので、コンパイラは結果を先に計算できません。
- 各回で言語を順番に実行し、中央値を載せます。
- 時間にはプロセスの起動（1〜2ミリ秒）を含みます。

## Tauticが遅い原因

下の数字は、[RESULTS.md](RESULTS.md) のマシンで1か所だけ変えて測り直した結果（2026-12-24）か、callgrindで数えた命令数です。

| 原因 | プログラム | 根拠 |
|---|---|---|
| 節を1つ作るたびにCライブラリの `malloc` と `free` を呼ぶ | binarytrees、listsort、listpipe、matmul、sieve、queens、treeinsert、interpreter | 実行時部品にスレッドごとの簡単な空きリストを入れると、順に 1.44 → 0.55秒、1.84 → 1.02秒、1.45 → 0.90秒、0.56 → 0.30秒、2.06 → 1.31秒、0.51 → 0.34秒、0.95 → 0.66秒、0.88 → 0.75秒 |
| 木を更新するとき、通り道の節をすべて解放して作り直す | treeinsert、sieve | GoとRustは元の節に書き込む |
| `merge`、`map`、`filter` が結果を作る前に自分を呼ぶので、リストの長さだけスタックが伸びる | listsort、listpipe | 50万要素で98 MB。Goは11 MB |
| 整数の演算ごとに、桁あふれと大きな値を調べる | fib、collatz、mandelbrot | Rustは桁あふれの検査を付けると0.48、0.55、0.31秒、なしで0.30、0.30、0.29秒。Tauticは1.07、1.27、0.77秒 |
| 多倍長整数の1桁が32ビットで、積のたびに領域を取り直す | factorial | 命令の73%が `taut_z_mul` |
| 配列がない | sieve、matmul | 木やリストで代用する。`sieve` では400倍を超える差になる |
| ハッシュマップがなく、文字列の大小も比べられない | wordcount | `StrMap` は先頭から順に探す |
| 文字列の残りを取り出すたびに、複製して文字数を数える | wordcount | 命令の70%が `taut_str_slice` と `taut_str_len` |
| 文字列に足すたびに全体を複製する | strbuild | 命令の86%が `memcpy`。Rustはその場で伸ばす |
| `foldLines` の状態が文字列だけなので、1行ごとに合計を文字列に直して読み直す | linesum | `fgetc` を `getc_unlocked` に変えるだけでも 0.30 → 0.19秒 |
| リストの残りを借用したまま新しいリストを作れず、複製する | queens | GoとRustは残りを共有する |

## 測っていないもの

Tauticには浮動小数点数がないので、その課題はありません。並列処理、サーバー、ビルド時間も対象外です。共有のマシンでは時間のばらつきが大きいため、遅くなったときにCIを失敗させる検査はまだなく、CIは `--check` だけを実行します。

## プログラムを加える

`programs/<name>/` に `<Name>.taut`、`<name>.go`、`<name>.rs` を置きます。普通の解き方が違う場合は `<name>_std.go` と `<name>_std.rs` も加えます。Rustのファイルを `Cargo.toml` に、1行を `run.py` の `PROGRAMS` に足してください。どのプログラムも引数を1つ受け取り、1行を出力します。
