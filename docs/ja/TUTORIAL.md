# Tautic 入門ツアー：最初の 15 分でわかるプログラムと検証

**Tautic** へようこそ。Tautic は、インデント非依存の Scala 3 ブレース構文で実用的なプログラムを書き、小規模な信頼カーネル（Trusted Kernel）で仕様を形式検証できるプログラミング言語・プログラム検証器です。

型理論や形式手法の事前知識は **不要** です。Scala・TypeScript・Rust・Kotlin・Java などの経験があれば、この 15 分ツアーですぐに検証済みプログラムを動かして体験できます。

このガイドのコードはすべて 1 つの実行可能ファイル `examples/BeginnerTour.taut` にまとまっています。

---

## 0. 最初の検証済みプログラムを動かしてみよう

このツアーではリポジトリのファイルを使います。自分のプログラムを書くだけなら、[1 コマンドのインストーラー](GETTING_STARTED.md)で足ります。

**JDK 25** と **sbt** を入れ、リポジトリの直下で次を実行します。ランチャーは初回だけ Tautic 本体をビルドします。

```bash
# macOS / Linux
./bin/tautic check examples/BeginnerTour.taut --strict
./bin/tautic run examples/BeginnerTour.taut --strict

# Windows (PowerShell)
.\bin\tautic.cmd check examples/BeginnerTour.taut --strict
.\bin\tautic.cmd run examples/BeginnerTour.taut --strict
```

実行すると次の出力が得られます。

```text
Hello, Alice!
Tier=Pro, points=150
PiggyBank saved=380 / goal=500
```

ブラウザ上の Web IDE（**Tautic Studio**）で試したい場合は、次を実行して `http://localhost:8080` を開き、サンプル一覧から **Beginner's Tour** を選んでください。

```bash
sbt "run studio"
```

---

## 1. 値・関数・文字列補間・パイプライン（`|>`）

`.taut` ファイルには通常の関数やデータ型、検証したい性質をそのまま並べて書きます。

```tautic
object BeginnerTour {
  import Prelude.*
  import String.*

  def doubleBigInt(x: BigInt): BigInt = { x * 2z }
  def addTen(x: BigInt): BigInt = { x + 10z }
  def greet(name: String): String = { s"Hello, ${name}!" }

  // チェック時にその場で式を評価して確認できます:
  #eval 5z |> doubleBigInt |> addTen   // => 20z
  #eval greet("Tautic")           // => "Hello, Tautic!"
}
```

入門時のポイント:
- `BigInt` は任意精度の符号付き整数です（`0z`, `42z`, `-10z`）。オーバーフロー禁止の 32/64 ビット整数（`Int32` / `Int64` / `UInt32` / `UInt64`）は [契約・篩型・マシン整数](CONTRACTS.md) を参照してください。
- `s"Hello, ${name}!"` で `String`・`BigInt`・`Bool`・`Int32` を簡潔に埋め込めます。
- `x |> f |> g` は `g(f(x))` と同じパイプライン記法です。
- `#eval` はチェック時にカーネル内蔵の評価器で式を計算します。

---

## 2. データ型（`enum`, `case class`）と網羅的 `match`

代数的データ型（`enum`）と不変レコード（`case class`）で業務ドメインを表現します。

```tautic
enum Tier {
  case Free
  case Pro
}

case class User(name: String, tier: Tier, points: BigInt)

def upgradeUser(u: User): User = {
  u.copy(tier = Tier.Pro, points = u.points + 100z)
}

def tierLabel(t: Tier): String = {
  t match {
    case Tier.Free => "Free"
    case Tier.Pro  => "Pro"
  }
}
```

- `u.copy(tier = Tier.Pro, ...)` で指定フィールドだけを更新した新しい値を生成できます。
- `match` はコンパイラが **網羅性を厳密検査**（`E071` / `K026`）するため、将来のケース追加漏れを防げます。

---

## 3. 最初の性質検証（`= verify`）

単体テストは数個の入力例しか試せませんが、`property` は **あり得るすべての入力** に対して性質が成り立つことを **公理 0** で保証します。

```tautic
property doubleAddTenSpec(x: BigInt):
  (x |> doubleBigInt |> addTen) === (2z * x + 10z) = verify

property upgradeGivesPro(u: User):
  (upgradeUser(u).tier === Tier.Pro) = verify
```

### もし誤った性質を書いたら？

たとえば「すべての整数 `x: BigInt` が `0z` 以下」という誤った性質を書くとどうなるでしょうか。

```tautic
property badClaim(x: BigInt): (x <= 0z) === true = verify
```

Tautic 内蔵の **有界反例探索器（CounterexampleFinder）** が即座に具体的な反例を見つけ、エラー **`E090`** を報告します。

```text
error[E090]: Property refuted by concrete counterexample:
  x = 1z
  evaluates to: false === true
```

さらに **`#refute`** ディレクティブを使えば、「誤った仕様がきちんと反証されること」を `.taut` ファイル内の実行可能テストとして残せます。

```tautic
#refute forall (x: BigInt) -> (x <= 0z) === true
```

---

## 4. `requires` / `ensures` と `@ground` で安全な関数を書く

通常の関数に事前条件（`requires`）と事後条件（`ensures`）を直接付けられます。

```tautic
@ground
def applyDiscount(price: BigInt, discount: BigInt): BigInt
  requires (0z <= price)
  requires (0z <= discount)
  requires (discount <= price)
  ensures  (finalPrice => (0z <= finalPrice) and (finalPrice <= price)) = {
  price - discount
}
```

- 定義時に `ensures` が自動検証され、呼び出し側では `requires` を満たせないとコンパイルエラー（`E066`）になります。
- `@ground` を付けると、記号的な検証時には中身を展開せず `applyDiscount_ensures` だけを自動伝播し、具体的な数値（`1000z`, `250z`）の計算時は `refl` や `tautic run` でそのまま簡約されます。

```tautic
property discountedPriceIsNonNeg(
  price: BigInt,
  discount: BigInt,
  hP: 0z <= price,
  hD0: 0z <= discount,
  hDP: discount <= price
): (0z <= applyDiscount(price, discount, hP, hD0, hDP)) === true = verify

// 使い捨ての具体例チェックは無名 `property:` で名前を省略して書けます:
property: applyDiscount(1000z, 250z, by { refl }, by { refl }, by { refl }) === 750z = by { refl }
```

---

## 5. 20 行で検証済み状態機械を作る（`machine`）

実務のバグの多くは状態遷移（残高マイナス・二重返金・不変条件違反）で起きます。`machine` 構文なら、状態・不変条件・アクションを 1 箇所に書くだけで完全検証できます。

```tautic
machine PiggyBank {
  state {
    saved: BigInt = 0z
    goal: BigInt = 500z
  }

  invariant {
    0z <= saved
    0z <= goal
  }

  action deposit(amount: BigInt) {
    if (0z < amount) {
      state.copy(saved = saved + amount)
    } else {
      state
    }
  }

  action withdraw(amount: BigInt) {
    if ((0z < amount) && (amount <= saved)) {
      state.copy(saved = saved - amount)
    } else {
      state
    }
  }
}
```

これだけでコンパイラが **公理 0** のまま以下を自動合成・検証します。
- `PiggyBank_init` と `PiggyBank_init_valid`（初期状態が不変条件を満たすこと）
- `PiggyBank_deposit_preserves` と `PiggyBank_withdraw_preserves`（各操作が不変条件を保つこと。試しに `amount <= saved` を消すと `E090` で具体的な反例が出ます）
- `PiggyBank_step`、`PiggyBank_run`、および **`PiggyBank_always_valid`**（任意の操作列を実行しても常に不変条件が保たれること）

### 検証済み状態機械をそのままライブ HTTP API として起動する

追加コードゼロで、`PiggyBank` を JSON API ＋ Web ダッシュボードとして起動できます。

```bash
./bin/tautic serve-machine examples/BeginnerTour.taut PiggyBank --port 8080 --strict
```

ブラウザで `http://127.0.0.1:8080` を開くか、`GET /state`、`GET /spec`、`POST /action/deposit`（`{"amount": 250}`）を叩いて試せます。

---

## 6. 検証に詰まったら `?hole` と `tautic synth --write`

途中で手が止まったら `?todo` を置いて自動合成を実行できます。

```tautic
property myCheck(x: BigInt): (x <= x + 1z) === true = by { ?todo }
```

```bash
./bin/tautic synth draft.taut --write --strict
```

候補（`verify`、`verify { induct(...) }` など）を試し、信頼カーネルの再検証を通過したコードだけを安全にファイルへ書き戻します。偽の性質だった場合は `E090` の反例を返します。

---

## 7. 証明オーバーヘッド 0 バイトの本番コード抽出

検証が終わったら、**Scala 3 / TypeScript / JavaScript / Haskell / OCaml** のクリーンなコードへ抽出できます。

```bash
./bin/tautic extract examples/BeginnerTour.taut --target ts --strict
./bin/tautic extract examples/BeginnerTour.taut --target scala3 --strict
```

`Prop` に属する不変条件・`ensures` 証明・`PiggyBank_always_valid` は抽出時に **100% 消去** され、実行時オーバーヘッド 0 バイト・外部依存ゼロの本番コードが出力されます。

---

## 次のステップ

| やりたいこと | おすすめの章 |
| --- | --- |
| 環境構築・Tautic Studio・REPL の詳細を知る | [はじめに](GETTING_STARTED.md) |
| 証明と通常の関数・タクティクの対応関係を理解する | [証明・タクティクと通常コードの関係](PROOFS_FOR_PROGRAMMERS.md) |
| `Int32`/`Int64`・篩型 `{ x: T \| P(x) }`・`assert` を使う | [契約・篩型・マシン整数](CONTRACTS.md) |
| `T + (Console, FileSys)!` で副作用と最小権限を検証する | [加算的代数的エフェクト](EFFECTS.md) |
| 時相論理（LTL）付きの本格 Web アプリを作る | [検証済み Web アプリと時相論理](WEB_APPS.md) |
| `@ground`・`E090`・`verify { ... }`・`synth --write`・RPC を活用する | [AI ネイティブ検証言語設計](AI_NATIVE.md) |
