# Zed と VS Code

両方の拡張が `.taut` を認識し、標準入出力で `tautic lsp` を起動します。[1 コマンドのインストーラー](GETTING_STARTED.md)で Tautic を入れるか、JDK 25 を入れて java を PATH に置き、エディタを再起動してください。新版の VSIX は CLI を同梱し、Zed は初回に GitHub から取得してバージョンごとに保存します。設定したランチャー、PATH 上の CLI の順に優先します。旧パッケージには別途 CLI が必要です。リポジトリから使う場合は JDK 25 と sbt を用意し、先にルートで次を実行してください。

```sh
bin/tautic check examples/ScalaStyle.taut
```

Windows の PowerShell では `.\bin\tautic.cmd check examples\ScalaStyle.taut` を使います。初回はビルドに時間がかかります。リポジトリの `bin` を PATH に追加してエディタを再起動するか、以下の設定でランチャーを指定します。

## プログラムの実行

信頼できるプロジェクトで [HelloApp.taut](../../examples/HelloApp.taut) を開きます。VS Code では右上の ▶ または **Tautic: Run Current File** を選びます。Zed では `def main` の左側の実行ボタンか **task: spawn** から、OS に合う **Tautic: Run Current File** を選びます。現在のファイルを保存し、プロジェクトルートのターミナルで `tautic run` を実行します。標準入力を使えます。ファイル書き込みなどの副作用も実際に発生します。

Zed の実行タスクは PATH 上の CLI を優先し、なければ言語サーバーが標準のデータディレクトリに取得した CLI を使います。初回のダウンロードが終わるまで待ってください。保存先や LSP のランチャーを独自に設定した場合は、ランチャーのあるディレクトリを PATH に追加してください。

## 定義へ移動

[ScalaStyle.taut](../../examples/ScalaStyle.taut) の `property magnitude` にある `abs` にカーソルを置き、**定義へ移動** を実行すると、`def abs` の名前の位置に移ります。引数、ローカル変数、インポートした宣言、記号演算子の別名にも移動できます。コメントや文字列の中の名前は対象外です。

**すべての参照を検索** は、編集中のファイルに加えてワークスペース内の閉じた `.taut` ファイルも検索します。`target` や `dist` などの生成先は除外します。プロジェクトをフォルダーとして開いてください。現在のファイルでは同じ宣言への参照を強調表示します。

**シンボルの名前変更** でワークスペース内の関数、プロパティ、引数、ローカル変数の名前を変更できます。新規ファイルは先に保存してください。言語サーバーは編集案をメモリ上で検査し、エディタに返します。演算子の別名や外部ライブラリの宣言は対象外です。ほかの名前と衝突する可能性がある場合は変更を中止します。

## 引数のヒント

関数呼び出しで `(` や `,` を入力すると、宣言に書かれた引数名と型を確認できます。たとえば `pick[BigInt](pick(1z, 2z), ` まで入力すると、外側の呼び出しの第2引数が選ばれます。戻り値の型が省略されていれば、ヒントでも省略します。

呼び出しの途中でも、括弧を仮に閉じて宣言を探します。インポート先の未保存の変更も参照します。ヒントの表示は型検査の成功を意味しません。宣言を一つに絞れないときや、手前に構文エラーがあるときは表示できないことがあります。

## プロジェクト内のシンボルと編集中の import

プロジェクトをフォルダーで開き、VS Code の **ワークスペース内のシンボルへ移動** または Zed の **project symbols** から、関数、定理、列挙子、レコードのフィールドを検索できます。`Shapes.Color.Green` のように名前を絞って探すこともできます。開いているファイルでは編集内容が優先されます。

import 先を編集すると、そのファイルを間接的に使っているものも含めて、開いているファイルの診断、補完、演算子の解釈が更新されます。保存せずに閉じるとディスク上の内容に戻ります。VS Code では外部での `.taut` の変更も監視します。**Run Current File** はディスク上のプログラムを実行するので、先に依存ファイルも保存してください。

依存ファイルにエラーがあるときは、該当する `import` に元のファイル名と行番号が表示されます。VS Code の **問題** パネルでエラーを展開し、関連する場所を選ぶと、間接的に読み込んでいるファイルでも原因の式に移動できます。

## VS Code

1. コマンドパレットで **Extensions: Install from VSIX...** を実行し、`target/tautic.vsix` を選びます。
2. PATH を使わない場合、ユーザー設定の `tautic.executablePath` にランチャーの絶対パスを指定します。例は `C:\dev\tautic\bin\tautic.cmd` です。引数や引用符は付けません。
3. 信頼できるフォルダーで `.taut` を開きます。設定変更後は **Tautic: Restart Language Server** を実行します。

TextMate による色分けと `object`、`def`、`property`、`do`、`infix` のスニペットを収録しています。

## Zed

Windows では Zed を終了し、`target/tautic-zed.zip` 内の `tautic` フォルダーを `%LOCALAPPDATA%\Zed\extensions\installed\` に展開します。`installed\tautic\extension.toml` があることを確認して再起動します。既存の同名拡張があれば先に退避してください。

ソースから使う場合はルートで `python editors/prepare-zed.py` を実行し、**zed: install dev extension** で `editors/zed` を選びます。[ビルド手順](../../editors/README.md)に必要なツールをまとめています。開発版と ZIP 版はどちらか一方を使います。

PATH を使わない場合の Zed ユーザー設定例です。

```json
{ "lsp": { "tautic": { "binary": { "path": "C:\\dev\\tautic\\bin\\tautic.cmd", "arguments": ["lsp"] } } } }
```

Tree-sitter 文法は色分け、括弧対応、インデント用です。演算子の優先順位や証明の検査は Tautic が担当します。[制限モード](https://zed.dev/docs/worktree-trust)では言語サーバーが起動しません。内容を確認したプロジェクトだけを信頼してください。

## 接続の確認

[ScalaStyle.taut](../../examples/ScalaStyle.taut) を開き、アウトラインから `abs` を選び、名前にカーソルを合わせて型を確認します。補完を呼び出し、閉じ括弧を一つ消すと診断が出ます。確認後は元に戻します。色だけが付く場合は、まず端末で上記の検査が通るか確認し、エディタのログで起動パスと信頼設定を確認します。

[Symbols.taut](../../examples/Symbols.taut) では `<+>` と英字名 `plus` が同じ定義を指します。構文情報は `tautic surface examples/Symbols.taut --json` で確認できます。

VS Code の **Format Document**、Zed の **format buffer** で、[`tautic fmt`](TOOLING.md) と同じ整形ができます。このソースからビルドした CLI が必要です。

## InfoView で証明を追う

この機能には InfoView 対応の CLI が必要です。v0.1.1 以前を使っている場合は、このソースからビルドしたランチャーに切り替えてください。VS Code では拡張も更新します。

```tautic
import Prelude.*

property both(P: Prop, Q: Prop, hp: P, hq: Q): Q and P = by {
  split
  exact(hq)
  exact(hp)
}
```

`split` にカーソルを置くと、仮定 `hp : P`、`hq : Q` と目標 `Q and P` を確認できます。タクティクの上では実行前の状態、直後の空白では実行後の状態を表示します。`split` の直後には `Q` と `P` の2件、最初の `exact` の直後には `P` の1件が残ります。

- **VS Code** ではエディタ右上のプレビューアイコン、または **Tautic: Open InfoView** で横に開きます。各ゴールと正規化した目標を展開できます。**Tautic: Pin or Unpin InfoView** で現在の表示を固定し、もう一度実行するとカーソルへの追従を再開します。
- **Zed** ではタクティクまたは `?todo` にホバーします。全ゴール、仮定、候補とその理由を読めます。各行にも残りの件数と先頭の目標を表示するには、[行内ヒント](https://zed.dev/docs/reference/all-settings#inlay-hints)を有効にします。
- **Studio** ではエディタの InfoView にカーソル位置の状態が出ます。候補をクリックするとコピーします。

```json
{ "languages": { "Tautic": { "inlay_hints": { "enabled": true } } } }
```

両エディタで `exact(hq)` を `?todo` に置き換え、その位置でクイックフィックスを開いてください。**Fill hole with …** は、言語サーバーが変更後のファイルをメモリ上で再検査し、選択した穴だけが消えたことを確認した優先候補です。インポート先の未保存の変更も検査に反映します。**Try …** はほかの候補で、適用後にゴールが残ることがあります。

失敗したタクティクでは実行前の状態と診断を表示します。ほかの穴や `sorry` が残っていれば証明は暫定扱いです。構文が壊れているときや、先行する宣言で検査が停止したときは、その先の状態は取得できません。
