# <img src="docs/favicon.svg" alt="" width="28" height="28" align="absmiddle" /> Tautic

**書いたプログラムの正しさを、証明できる言語。**

[ドキュメント](https://tautic-lang.github.io/tautic/#ja/home) · [Playground](https://tautic-lang.github.io/tautic/playground/) · [English](README.md)

Tautic は、証明の検査器を備えたプログラミング言語です。コードが守るべき性質を書くと、テストした入力だけでなく、ありうるすべての入力について成り立つかを確かめます。

```scala
import Prelude.*

def withdraw(balance: BigInt, amount: BigInt): BigInt = { balance - amount }

property neverNegative(balance: BigInt, amount: BigInt, funded: 0z <= balance):
  (0z <= withdraw(balance, amount)) === true = verify
```

この性質は誤りです。Tautic は、成り立たない例を示します。

```text
error[E090]: Property refuted by concrete counterexample:
  balance = 0z
  amount = 1z
  evaluates to: false === true
```

`funded: 0z <= balance` を `enough: amount <= balance` に変えると、証明が通ります。

## 特長

- **信頼できる証明**　小さなカーネルが、すべての証明を改めて検査します。標準ライブラリは、任意で使う古典論理のモジュールを除いて、公理を使っていません。
- **そのまま使えるプログラム**　ネイティブ実行ファイルか WebAssembly にコンパイルできます。証明は消去されるので、実行時の負担はありません。
- **揃った道具**　VS Code と Zed の拡張、デバッガー、整形、テスト、ブラウザで動く Playground があります。
- **AI にも使いやすい設計**　MCP サーバーと、Claude Code、Codex、Antigravity 用のプラグインがあります。応答は短く構造化されています。AI が誤った証明を書いても、カーネルが受け付けません。

## インストール

```bash
# macOS / Linux
curl -fsSL https://tautic-lang.github.io/tautic/install.sh | sh

# Windows (PowerShell)
irm https://tautic-lang.github.io/tautic/install.ps1 | iex
```

Java も含まれています。新しいターミナルを開き、最初のプログラムを動かします。

```bash
tautic init hello
cd hello
tautic run
```

## もっと詳しく

- [入門ツアー](https://tautic-lang.github.io/tautic/#ja/TUTORIAL.md)（15 分、8 言語）
- [エディタの設定](https://tautic-lang.github.io/tautic/#ja/EDITORS.md)
- [サンプル](https://tautic-lang.github.io/tautic/#ja/EXAMPLES.md)
- [AI エージェントから使う](https://tautic-lang.github.io/tautic/#ja/AI_AGENT_GUIDE.md)
- [Lean を使っている方へ](https://tautic-lang.github.io/tautic/#ja/MATHEMATICS.md)
- [Tautic 本体の開発](https://tautic-lang.github.io/tautic/#ja/DEVELOPMENT.md)

[MIT ライセンス](LICENSE)
