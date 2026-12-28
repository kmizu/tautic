# Tautic のリリース

[Release Tautic](https://github.com/tautic-lang/tautic/actions/workflows/release.yml) は GitHub に push したタグを使う。通常版は `vX.Y.Z`、プレリリースは `vX.Y.Z-rc.1` など。バージョン部分はタグから読み取り、CLI 配布物、VSIX、Zed のマニフェストに適用する。

## 公開前に試す

Actions の **Release Tautic → Run workflow** で対象ブランチを選ぶ。手動実行では `0.0.0-preview` を使い、配布物の作成と各 OS の起動試験を行う。結果は実行画面の **distribution** から取得できる。通常の CI と公開ジョブは手動実行ではスキップする。

文書の訳は `python3 scripts/check_translations.py --strict` で確かめる。原文より古い訳があると失敗し、対象の章を表示する。通常の CI では警告だけを出す。

## 公開する

公開するコミットを確認し、未使用のバージョンを選ぶ。次は 0.1.1 の例。

```sh
git tag -a v0.1.1 -m "Tautic 0.1.1"
git push origin v0.1.1
```

タグを push すると、通常の Verify Tautic と配布物のビルドが並行して走る。`tautic-X.Y.Z-<OS>-<CPU>` は、各 OS で Rust 版の処理系をビルドし、標準ライブラリと、その検査済みの形 `stdlib.image` を加えたもの（`release/package.py`）。VSIX は OS と CPU ごとに作り、同じ処理系を含める。

- Windows は ZIP、Ubuntu と macOS（Apple Silicon・Intel）は tar.gz を検査する。
- 各ジョブは SHA-256 を照合し、空白を含むパスに展開する。ほかのコンパイラを PATH から外し、展開先の外から厳密・全域検査、直接実行、`tautic toolchain install`、ネイティブ実行ファイルの生成と実行を試す。
- `docs/install.sh` と `docs/install.ps1` を実行し、最初のプログラムの作成、実行、コンパイルを試す。macOS では Homebrew、Windows では Scoop でも入れてみる。
- 全ジョブの成功後、タグがまだ同じコミットを指していることを確認し、検査した CLI、VSIX、Zed ZIP、`tautic.rb`、`tautic.json`、SHA256SUMS を GitHub Releases に公開する。`release/notes/vX.Y.Z.md` があれば、その内容をリリースノートの先頭に載せる（安全性の修正や互換性のない変更など。タグを付ける前にコミットしておく）。公開ジョブだけが書き込み権限を持つ。

通信障害などの場合は同じ実行の失敗ジョブを再実行する。アップロード中に失敗した場合は GitHub Releases で下書きの有無を先に確認する。既存リリースを上書きする処理はない。コードを修正する場合は新しいタグを使う。

`release/` やインストーラーを変える Pull Request でも、公開以外の同じ試験が走る。

## インストーラーとパッケージマネージャー

- `docs/install.sh` と `docs/install.ps1` は GitHub Pages で配信し、GitHub の最新リリースを入れる。プレリリースは対象外。Java 入りの配布物がない v0.1.8 以前は入れられない。
- Scoop は、リリースの `tautic.json` の URL をそのまま指定できる。
- Homebrew は、公開リポジトリ `tautic-lang/homebrew-tautic` を作り、リリースの `tautic.rb` を `Formula/tautic.rb` に置くと、`brew install tautic-lang/tautic/tautic` で入れられる。版を上げるたびに置き換える。

## VS Code Marketplace

通常版のタグ `vX.Y.Z` では、GitHub Releases への公開後に Marketplace へ自動公開する。プレリリースと Release Tautic の手動実行は対象外。リリースの VSIX をダウンロードし、SHA-256、公開者、拡張名、バージョンを照合する。公開ステップだけが Actions のリポジトリシークレット `VSCE_PAT` を使う。

Marketplace だけ失敗した場合、トークンの有効期限と Marketplace の Manage 権限を確認して失敗ジョブを再実行する。**Publish VS Code extension → Run workflow** で main を選び、既存の通常版タグを指定してもよい。空欄なら GitHub の最新リリースを使う。公開済みの同一バージョンはスキップする。

拡張の変更点は [CHANGELOG.md](../editors/vscode/CHANGELOG.md) の `Unreleased` に書き、タグを付ける前に見出しをバージョン番号へ変える。Marketplace の紹介文は [README.md](../editors/vscode/README.md)、アイコンは `icon.png`（[favicon.svg](../docs/favicon.svg) を 256×256 に変換したもの）を使う。

## Open VSX

Antigravity、Cursor、VSCodium などは Marketplace ではなく [Open VSX](https://open-vsx.org/) から拡張を取得する。同じワークフローが、リポジトリシークレット `OVSX_PAT` があるときだけ同じ VSIX を公開する。シークレットがなければ、何もせずに成功として終わる。

最初に一度だけ、次の準備をする。

1. [open-vsx.org](https://open-vsx.org/) に GitHub アカウントでログインし、Eclipse の Publisher Agreement に同意する。
2. Access Tokens でトークンを作る。
3. リポジトリの **Settings → Secrets and variables → Actions** に、トークンを `OVSX_PAT` という名前で登録する。

名前空間 `kmizu` は、最初の公開のときにワークフローが作る。Open VSX だけ失敗した場合は、Marketplace と同じ手順で再実行できる。
