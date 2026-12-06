# 契約プログラミング（requires / ensures）・篩型・検証済み標準ライブラリ

Tautic は**プログラム検証器**として設計されています。関数と仕様を別々に書き分ける必要はなく、**契約による設計（`requires` / `ensures`）**、**インライン `assert(...)`**、**篩型（`{ x: T | P(x) }` + `refine`）**、および実務向けの検証済み標準ライブラリ（`Int` / `Map`）をすべて**公理 0 のカーネル検証済み項**として扱い、コード抽出時には**0 バイトに完全消去**します。

---

## 1. 事前条件（`requires`）と事後条件（`ensures`）

任意の `def` に事前条件・事後条件を直接記述できます。

```scala
import Prelude.*
import Nat.*
import WellFounded.*

// 事後条件を自動検証（証明スクリプト不要！）
def clamp(x: Nat, cap: Nat): Nat
  ensures (res => Le(res, cap)) = {
  if (x <= cap) { x } else { cap }
}

// 事前条件 + 事後条件
def addBonus(score: Nat, bonus: Nat): Nat
  requires (Le(1, bonus))
  ensures  (res => Lt(score, res)) = {
  score + bonus
}
```

### 裏側の仕組み（公理 0・実行時コスト 0 バイト）
- **事前条件（`requires`）**: カーネル内部では `Prop` 引数として付与されます。呼び出し側（例：`addBonus(score, bonus + 1)`）では、Tautic が公理 0 のソルバ（`prove`）で**事前条件を自動検証**します。満たせない呼び出し（例：`addBonus(10, 0)`）はコンパイル時に **`E066`** で拒否されます。
- **事後条件（`ensures`）**: `<関数名>_ensures` という性質を自動生成し、カーネルで検証します（トップレベルが `if` の場合は自動で分岐条件を注入して検証）。帰納法が必要な複雑な事後条件には `ensures (...) by { ... }` または `ensures (...) using 式` で明示的根拠を付けられます。偽の事後条件は **`E069`** で拒否されます。
- **0 バイト消去**: Scala 3 / TypeScript / JavaScript / Haskell / OCaml へ抽出すると、`requires` 引数も `<関数名>_ensures` も完全に消去され、`addBonus(score, bonus)` は純粋な 2 引数関数になります。

---

## 2. インライン表明（`assert`）

`{ ... }` ブロック内に `assert(条件)` を書くと、その場で性質を検証し、以降の式・`refine(...)`・`requires` 呼び出しの前提として自動的に利用できます。

```scala
def applyDoubleBonus(score: Nat, bonus: Nat): Nat
  requires (Le(1, bonus))
  ensures  (res => Lt(score, res)) = {
  assert(Le(1, bonus + 1))
  addBonus(score, bonus + 1)
}
```

- 省略時は自動検証され、証明できなければ **`E067`** で失敗します。
- 明示的に根拠を与える場合は `assert(P) by { ... }` または `assert(P) using 式` と書けます。
- `assert` は `Prop` に属するため、コード抽出時に**0 バイトに消去**されます。

---

## 3. 篩型（Refinement Types: `{ x: T | P(x) }`）と `refine(...)`

Liquid Haskell / F* 風の篩型をそのまま書けます。

```scala
def makePositive(n: Nat): { x: Nat | Lt(0, x) } = {
  refine(n + 1)
}

def boundedValue(x: Nat, cap: Nat): { y: Nat | Le(y, cap) } = {
  if (x <= cap) {
    refine(x)
  } else {
    refine(cap)
  }
}
```

- `{ x: T | P(x) }` は `Subset[T, (x: T) => P(x)]` へ脱糖されます。
- `refine(v)` は `P(v)` を自動検証します（明示的に根拠を渡す `refine(v, proof)` も利用可能）。満たせなければ **`E068`** で失敗します。
- 篩型を返す `if (cond)` では分岐条件 `cond === true` / `cond === false` が自動でスコープに入ります。
- 抽出時には `Subset` の証明フィールドが完全に消去されます。

---

## 4. 検証済み符号付き整数（`stdlib/Int.taut`）とキーバリューマップ（`stdlib/Map.taut`）

### `stdlib/Int.taut`
一意な正規表現を持つ符号付き整数（`Int.Pos(n)` が `+n`、`Int.NegSucc(n)` が `-(n + 1)` — `-0` の曖昧さなし）を提供し、`intAdd` / `intSub` / `intMul` / `intNeg` / `intAbs` / `intEq` / `intLe` と公理 0 の代数性質（`intAddComm`, `intAddNegSelf`, `intSubSelf`, `intNegNeg`, `intAbsNeg`, `intLeRefl`）を検証済みです。

### `stdlib/Map.taut`
キーバリューマップ `Map[V]`（`mapEmpty`, `mapPut`, `mapGet`, `mapRemove`, `mapContains`, `mapGetOrElse`）と、公理 0 の McCarthy 選択・更新法則（`mapGetPutSame`, `mapGetPutOther`, `mapGetRemoveSame`, `mapGetRemoveOther`）を提供します。

```scala
def setAccount(ledger: Map[Nat], accountId: Nat, balance: Nat): Map[Nat]
  ensures (updated => mapGet[Nat](updated, accountId) === Option.Some[Nat](balance)) = {
  mapPut[Nat](ledger, accountId, balance)
}
```

---

## 検証・抽出コマンド

```bash
sbt "run check examples/VerifiedContracts.taut --strict"
sbt "run extract examples/VerifiedContracts.taut --target scala3 --module ExtractedContracts --strict --total"
```
