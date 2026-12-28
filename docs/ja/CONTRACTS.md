# 契約プログラミング（requires / ensures）・篩型・検証済み標準ライブラリ

Tautic は**プログラム検証器**として設計されています。関数と仕様を別々に書き分ける必要はなく、**契約による設計（`requires` / `ensures`）**、**インライン `assert(...)`**、**篩型（`{ x: T | P(x) }` + `refine`）**、および実務向けの検証済み標準ライブラリ（`Int` / `Map`）をすべて**公理 0 のカーネル検証済み項**として扱い、コード抽出時には**0 バイトに完全消去**します。

---

## 1. 事前条件（`requires`）と事後条件（`ensures`）

任意の `def` に事前条件・事後条件を直接記述できます。

```scala
import Prelude.*
import BigUInt.*
import WellFounded.*

// 事後条件を自動検証（証明スクリプト不要！）
def clamp(x: BigUInt, cap: BigUInt): BigUInt
  ensures (res => Le(res, cap)) = {
  if (x <= cap) { x } else { cap }
}

// 事前条件 + 事後条件
def addBonus(score: BigUInt, bonus: BigUInt): BigUInt
  requires (Le(1, bonus))
  ensures  (res => Lt(score, res)) = {
  score + bonus
}
```

### 裏側の仕組み（公理 0・実行時コスト 0 バイト）
- **事前条件（`requires`）**: カーネル内部では `Prop` 引数として付与されます。呼び出し側（例：`addBonus(score, bonus + 1)`）では、Tautic が公理 0 のソルバ（`prove`）で**事前条件を自動検証**します。満たせない呼び出し（例：`addBonus(10, 0)`）はコンパイル時に **`E066`** で拒否されます。
- **事後条件（`ensures`）**: `<関数名>_ensures` という性質を自動生成し、カーネルで検証します（トップレベルが `if` の場合は自動で分岐条件を注入して検証）。帰納法が必要な複雑な事後条件には `ensures (...) by { ... }` または `ensures (...) using 式` で明示的根拠を付けられます。偽の事後条件は **`E069`** で拒否されます。
- **本体を隠す（`@opaque`）**: `def` の上に `@opaque` と書くと、後の証明は本体を見ず、`ensures` だけを使います。ゴールが短くなり、検査も速くなります。[Quotient.taut](../../stdlib/Quotient.taut) の `quotient` が例です。
- **0 バイト消去**: Scala 3 / TypeScript / JavaScript / Haskell / OCaml へ抽出すると、`requires` 引数も `<関数名>_ensures` も完全に消去され、`addBonus(score, bonus)` は純粋な 2 引数関数になります。

---

## 2. インライン表明（`assert`）

`{ ... }` ブロック内に `assert(条件)` を書くと、その場で性質を検証し、以降の式・`refine(...)`・`requires` 呼び出しの前提として自動的に利用できます。

```scala
def applyDoubleBonus(score: BigUInt, bonus: BigUInt): BigUInt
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
def makePositive(n: BigUInt): { x: BigUInt | Lt(0, x) } = {
  refine(n + 1)
}

def boundedValue(x: BigUInt, cap: BigUInt): { y: BigUInt | Le(y, cap) } = {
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
def setAccount(ledger: Map[BigUInt], accountId: BigUInt, balance: BigUInt): Map[BigUInt]
  ensures (updated => mapGet[BigUInt](updated, accountId) === Option.Some[BigUInt](balance)) = {
  mapPut[BigUInt](ledger, accountId, balance)
}
```

---

## 検証・抽出コマンド

```bash
sbt "run check examples/VerifiedContracts.taut --strict"
sbt "run extract examples/VerifiedContracts.taut --target scala3 --module ExtractedContracts --strict --total"
```

---

## 5. 実世界のマシン整数（`BigInt`, `Int32`, `Int64`, `UInt32`, `UInt64`）

実務のプログラムでは、`Int32` / `Int64` / `UInt32` / `UInt64` といった固定幅整数におけるオーバーフロー、アンダーフロー、ゼロ除算、安全でない縮小キャストが重大なバグの原因になります。

Tautic は **最小カーネルプリミティブ `BigInt` + 公理 0 の `stdlib/MachineInt.taut`** でこれを実用的に検証します。

1. **任意精度整数プリミティブ `BigInt`**: カーネル内で O(1) 評価（`BigInt`）。アンダースコア区切り付きリテラル（`2_147_483_647z`, `-2_147_483_648z`）、単項 `-`、`+`, `-`, `*`, `/`, `%`, `bigIntMod`、比較（`<=`, `<`, `>=`, `>`, `==`, `!=`）をサポートします。
2. **健全な Farkas 証明書検証器（`ZFarkasVerifier`）**: `omega` が `BigInt` の多項式の等式と不等式を証明します。両辺を展開し、仮定やその 2 つの積を線形に組み合わせます。信頼カーネルは、その組み合わせを **公理 0** で厳密に検証します（偽造証明書は `K035` で拒否）。
3. **マシン整数標準ライブラリ（`stdlib/MachineInt.taut`）**:
   - `Int32`（`[-2^31, 2^31 - 1]`）、`Int64`（`[-2^63, 2^63 - 1]`）、`UInt32`（`[0, 2^32 - 1]`）、`UInt64`（`[0, 2^64 - 1]`）
   - オーバーフロー禁止の契約付き演算: `i32Add`, `i32Sub`, `i32Mul`, `i32Div`, `i64Add`, `i64Sub`, `i64Div`, `u32Add`, `u32Sub`, `u64Add`, `u64Sub`（オーバーフローやゼロ除算はコンパイル時に `E066` で拒否）
   - 明示的なオーバーフロー戦略: `i32CheckedAdd`（`Option[Int32]`）、`i32SaturatingAdd`（飽和加算）、`i32WrappingAdd`（2 の補数による厳密なラップアラウンド、公理 0）
   - 安全なビット幅変換: 常に安全な拡幅（`i32ToI64`, `u32ToI64`, `u32ToU64`）と契約/Option 付きの縮小（`i64ToI32`, `i64TryToI32`）

```scala
import Prelude.*
import MachineInt.*

// オーバーフローしないことをコンパイル時に自動証明（公理 0・実行時証明コスト 0 バイト）
def addPrices(priceA: Int32, priceB: Int32): Int32
  requires (0z <= priceA.value)
  requires (priceA.value <= 1_000_000z)
  requires (0z <= priceB.value)
  requires (priceB.value <= 1_000_000z)
  ensures  (total => total.value === priceA.value + priceB.value) = {
  i32Add(priceA, priceB)
}

// 任意の 2 つの Int32 は Int64 に拡幅すれば絶対にオーバーフローせずに加算できる
def sumI32AsI64(a: Int32, b: Int32): Int64
  ensures (total => total.value === a.value + b.value) = {
  i64Add(i32ToI64(a), i32ToI64(b))
}
```

コード抽出時には、`InInt32` / `InInt64` / `InUInt32` / `InUInt64` などの範囲不変条件や `requires` 証明引数、Farkas 証明書はすべて **0 バイトに消去**され、`BigInt` は Scala 3 の `scala.BigInt`、TypeScript/JavaScript の `bigint`、Haskell の `P.Integer`、OCaml の `Stdlib.Int64.t` へそのまま出力されます。

実行可能なショーケースは [examples/VerifiedMachineInt.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedMachineInt.taut) で確認できます。

```bash
sbt "run check examples/VerifiedMachineInt.taut --strict"
sbt "run extract examples/VerifiedMachineInt.taut --target scala3 --module ExtractedMachineInt --strict --total"
```

---

## 6. 実用エルゴノミクスと自動検証（`s"..."`・`.copy(...)`・`auto_cases`・`stdlib/Verify.taut`）

日常的な業務ロジックを通常の Scala と同じ読みやすさで記述しつつ、仕様検証の記述量を最小限に抑えるため、Tautic はカーネルを増やさずに以下の 4 機能を提供しています。

1. **文字列補間（`s"..."`）**:
   - 変数 `$name` や式 `${ledger.totalPaid}` を埋め込め、`$$` でリテラルの `$` を書けます。
   - `String`・`BigInt`・`Bool`・マシン整数（`Int32` / `Int64` / `UInt32` / `UInt64`）を自動変換し、非対応型はコンパイル時に `E074` で拒否します。
2. **レコード部分更新（`record.copy(field = val, ...)`）**:
   - `case class`（多相レコード含む）の変更したいフィールドだけを指定して不変更新でき、存在しないフィールド名は `E073` で拒否します。
3. **ゴール駆動の自動ケース分割（`auto_cases` / `auto_cases(depth)`）**:
   - `intro`・連言分解・レコード展開・入れ子の `if` / `Bool` / `enum` の分岐を自動展開し、等式仮定を保ったまま `omega` / `refl` / `tauto` 等で全分岐を **公理 0** で一括検証します。
4. **ループ・コレクション検証コンビネータ（`stdlib/Verify.taut`）**:
   - `foldLeft`・`ForallList`・`foldInvariant`・`foldInvariantSimple`・`sumBigInt`・`sumBigIntNonNeg`・`forallListMap`・`forallListFilter`・`forallListAppend` をすべて公理 0 で提供します。

```scala
import Prelude.*
import Verify.*

def processEntry(ledger: PayrollLedger, entry: PayEntry): PayrollLedger = {
  if (entry.approved) {
    if (0z < entry.amount) {
      if (entry.amount <= ledger.treasury) {
        ledger.copy(
          treasury = ledger.treasury - entry.amount,
          totalPaid = ledger.totalPaid + entry.amount,
          processedCount = ledger.processedCount + 1z
        )
      } else { ledger.copy(skippedCount = ledger.skippedCount + 1z) }
    } else { ledger.copy(skippedCount = ledger.skippedCount + 1z) }
  } else { ledger.copy(skippedCount = ledger.skippedCount + 1z) }
}

def formatReport(company: String, ledger: PayrollLedger): String = {
  s"[${company}] treasury=${ledger.treasury}, paid=${ledger.totalPaid}, processed=${ledger.processedCount}, skipped=${ledger.skippedCount}"
}

property processEntryPreservesInv(budget: BigInt, ledger: PayrollLedger, entry: PayEntry, hInv: LedgerInv(budget, ledger)):
  LedgerInv(budget, processEntry(ledger, entry)) = by {
  auto_cases
}
```

検証済みバッチ給与台帳のショーケース [examples/VerifiedPayroll.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedPayroll.taut) はそのまま実行できます。

```bash
tautic run examples/VerifiedPayroll.taut --strict
```

---

## 7. 実アプリ向け構文（`|>`・`match` ガード・ペア分解）と `Result` / `StrMap` / `Json`

実務の CLI / バックエンド / Web アプリを自然なスタイルで書けるよう、Tautic は公理 0・総計算（total）のまま次の機能と標準ライブラリを提供しています。

1. **パイプライン演算子（`|>`）**:
   - `x |> f |> g` を左結合で `g(f(x))` へ変換し、データ変換パイプラインを簡潔に書けます。
2. **`match` ガード（`case pat if cond => ...`）**:
   - `String` / `BigInt` および `enum` / `case class` のパターンに `if` 条件を記述でき、非ガードフォールバックが無い場合はコンパイル時に網羅性エラー（`E071`）で検出します。
3. **ペア分割代入（`val (a, b) = expr`）**:
   - `{ ... }` ブロックおよび `do { ... }` ブロック内で `Pair[A, B]` を直接分解できます（`_` も使用可能）。
4. **実務向け標準ライブラリ拡張（公理 0）**:
   - [stdlib/String.taut](https://github.com/kmizu/tautic/blob/main/stdlib/String.taut): `strIndexOf`・`strReplace`・`strTrim`・`strStartsWith`・`strEndsWith`・`strStripPrefix`・`strSplit`・`strSplitOnce`・`htmlEscape`・`jsonEscape`・`strEqRefl`。
   - [stdlib/Result.taut](https://github.com/kmizu/tautic/blob/main/stdlib/Result.taut): `Result[E, A]`（`Ok` / `Err`）と `resMap`・`resFlatMap`・`resFromOption`・`resEnsure`（モナド則検証済み）。
   - [stdlib/StrMap.taut](https://github.com/kmizu/tautic/blob/main/stdlib/StrMap.taut): `String` キーマップと McCarthy 選択・更新則。
   - [stdlib/Json.taut](https://github.com/kmizu/tautic/blob/main/stdlib/Json.taut): 全計算 JSON パーサ `jsonParse`・エンコーダ `jsonEncode`・アクセサ（`jGetStr` / `jGetInt` / `jGetBool`）。
