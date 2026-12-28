# AI プログラマのための検証言語設計（AI ネイティブ機能）

Tautic はもともと、小さな Calculus of Inductive Constructions（CIC）信頼カーネルに支えられた Scala 3 風プログラム検証器として設計されました。公理 0、厳密正性、停止性検査、コンパイル時の完全消去といった健全性の基盤はそのままに、**AI 自身がコード・仕様・検証を書くときに直面する 6 つのボトルネック**を言語設計そのもので解消しています。

1. **ゴール展開によるコンテキスト爆発**: 補助関数を展開すると巨大な `match` / `fix` AST でコンテキストがあふれ、逆に `@opaque` にすると手動で仕様名を渡さない限り性質が使えなくなる問題。
2. **誤った仕様に対する無駄な探索**: オフバイワン等のバグを含んだ偽の性質に対し、通常の検証器はタイムアウトや抽象的なエラーまで探索を続けてしまい、AI に原因が伝わらない問題。
3. **冗長な型引数ボイラープレート**: `Result.Ok[String, BigInt](n)` や `Option.None[BigInt]` のように全分岐へ明示的な `[TypeArg]` を書く必要があり、トークン浪費と構文ノイズを生む問題。
4. **分断された証明語彙**: `by { refl }` / `by { omega }` / `by { auto_cases <;> omega }` / `by { revert(...); induction(...) { ... } }` など手順を細かく事前に予測しなければならない問題。
5. **状態遷移系の反復ボイラープレート**: 業務状態 `case class`・不変条件 `Inv`・各アクションの保存性・`step`・`run`・LTL 安全性 `Always(...)` を毎回手書きする手間。
6. **巨大な型不一致・失敗出力**: 正規化されたゴール全体がそのまま出力され、どこで構文・型が分岐したか／どの `match` が止まっているかが瞬時に分からない問題。

Tautic は小さな信頼カーネルを一切肥大化させず、公理 0 のままこれらを解決します。

---

## 1. `@ground` 関数と `ensures` 契約の自動レジストリ

従来の `@opaque` は記号推論だけでなく具象計算（`refl` / `#eval`）でも定義を閉じてしまいました。**`@ground`** は両立を実現します。

- **具象値（`200z`、`"ok"`、`Option.Some(42z)`）** では NbE が定義本体を $O(1)$ で簡約し、`by { refl }`・`#eval`・`tautic run` がそのまま動作します。
- **記号値（`amount`, `rate`）** では定義本体を **折り畳んだまま** 維持し、呼び出し側のゴール肥大化を防ぎます。
- 同時に、関数定義時の `ensures` 検証に成功すると `contractPostconditions` へ `<defName>_ensures` が自動登録されます。以後の `verify` / `auto_verify` はゴールまたは仮定中の `computeFee(...)` 呼び出しを自動検出し、`computeFee_ensures(...)` をローカル仮定へ注入します。

```tautic
@ground
def computeFee(amount: BigInt, ratePct: BigInt): BigInt
  requires (0z <= amount)
  requires (0z <= ratePct)
  requires (ratePct <= 10z)
  ensures  (fee => (0z <= fee) and (fee <= amount)) = {
  val raw = (amount * ratePct) / 100z
  if (amount <= raw) amount else if (raw < 0z) 0z else raw
}

// 呼び出し側は computeFee を展開せず `ensures` 契約の自動注入だけで検証完了:
property netAmountNonNeg(
  amount: BigInt,
  rate: BigInt,
  hAmt: 0z <= amount,
  hRate0: 0z <= rate,
  hRate10: rate <= 10z
): (0z <= amount - computeFee(amount, rate, hAmt, hRate0, hRate10)) === true = verify

// 具象値に対しては `@ground` が展開され `refl` でそのまま通る:
property concreteFeeSpec: computeFee(1000z, 5z, by { refl }, by { refl }, by { refl }) === 50z = by {
  refl
}
```

---

## 2. 有界反例探索（`E090`）とコンパクト構造差分診断

`auto_verify`、`verify`、`ensures` 検証、および `machine` 不変条件検証は、ゴールが閉じられないとただちに **`CounterexampleFinder.falsify`** を起動します。

ゴールや契約に現れる境界リテラル（`0`, `+/-1`, `c - 1`, `c`, `c + 1`）・文字列候補・深さ 2 までの帰納型値を組合わせ、`Prop` 前提を満たす割り当て上で信頼カーネル NbE を評価します。`False` または `false === true` に簡約された場合、具体的な反例証人とともに **`E090`** を返します。

```text
error[E090]: Property refuted by concrete counterexample:
  state = Counter.Mk(0z, 0z)
  value = 0z
  cap = 0z
  delta = 1z
  evaluates to: false === true
```

CLI に `--format ai` を付けると、診断オブジェクト内の `ai` ペイロードへ以下が出力されます。
- `diff.expectedSubterm` / `diff.foundSubterm`（`E042` における最小差分部分項）
- `stuckOn`（簡約が止まっている `match` スクルティニーや `@ground` / `@opaque` 契約呼び出し）
- `counterexample`（`E090` 反例バインディングと失敗節）
- 優先度付き次手候補 `suggestions`

---

## 3. 双方向コンストラクタ型推論

`if`、`match`、`def`、`property` などの期待型から多相コンストラクタの型引数を逆向きに推論するため、`Ok`、`Err`、`Some`、`None`、`Nil`、`Cons`、`Pair`、`Left`、`Right`、`StepOut` などに `[TypeArg]` を書く必要がありません。

```tautic
def parsePositiveLimit(raw: String): Result[String, BigInt] = {
  parseBigInt(raw) match {
    case Option.None => Err("not an integer")
    case Option.Some(n) =>
      if (0z < n) Ok(n) else Err("must be positive")
  }
}

def optHead(xs: List[BigInt]): Option[BigInt] = {
  xs match {
    case List.Nil => None
    case List.Cons(h, _) => Some(h)
  }
}
```

---

## 4. 統合検証構文 `= verify` と `verify { ... }`

タクティク手順の細かな暗記を不要にするため、統合検証ブロックを備えています。

- **簡潔形式（`= verify`）**: 性質全体の証明を自動で探します。探し方は[下の節](#verify-が試すこと)にあります。
- **宣言的構造ブロック（`verify { ... }`）**: 明示的なヒントの後に全残余サブゴールへ `auto_verify` を自動適用します。
  - `use(spec1, spec2)` — 追加の検証済み性質・規則をローカル仮定へ注入
  - `claim(hName: Prop)` — 中間事実を宣言（ブロックなしなら `auto_verify` で自動検証）
  - `induct(x)` — **スマート帰納法**。`x` に実際に依存する仮定だけを最小限 `revert` し、各分岐でもとの仮定名を維持して導入
  - `split_on(expr)` — 条件式や ADT 値で分岐

```tautic
def countPositive(xs: List[BigInt]): BigInt = {
  xs match {
    case List.Nil => 0z
    case List.Cons(h, t) => if (0z < h) 1z + countPositive(t) else countPositive(t)
  }
}

property countPositiveNonNeg(xs: List[BigInt]): (0z <= countPositive(xs)) === true = verify {
  claim(hZero: (0z <= 0z) === true)
  induct(xs)
}
```

### `verify` が試すこと

`verify` は、まず損のない手をすべて進めます。変数を導入し、仮定を分解し、計算し、`@simp` の規則と仮定の等式で書き換えます。ゴールは、線形算術、多項式の計算、環の法則、合同閉包で閉じます。それでも残ったゴールには、次の順に試します。

1. 条件式や `match` が計算を止めている所で場合分けする。
2. `or` の側を選ぶ。`exists` の値を、等式と仮定から見つける。
3. 同じ関数についての証明済みの性質と仮定を使う。その行より上にある性質と、importしたファイルが公開している性質のうち、公理を使わないものはどれも使える。注釈は要らないので、補題は書くだけで効く。
4. 帰納法を使う。入れ子は2段まで。累積引数のように再帰呼び出しで変わる変数は、帰納法の仮定に含める。

探索は時間ではなく手数で打ち切るので、あるコンピューターで見つかる証明は、どのコンピューターでも見つかります。

補題は発明しません。補助関数についての事実が必要なら、上に性質として書いてください。エラー `T030` には、残った場合が表示されます。

`bench/automation` に、人とAIエージェントが書く性質と、`verify` が出すべき結果があります。

---

## 5. 第一級検証済み状態機械 `machine`

状態不変条件と各遷移の保存性証明を 1 つのブロックとして記述できます。

```tautic
machine Vault {
  state {
    balance: BigInt = 1000z
    reserved: BigInt = 0z
    locked: Bool = false
  }

  invariant {
    0z <= balance
    0z <= reserved
    1000z <= balance + reserved
  }

  action deposit(amount: BigInt) {
    if (!locked && (0z < amount)) {
      state.copy(balance = balance + amount)
    } else {
      state
    }
  }

  action unlock {
    state.copy(locked = false)
  }
}
```

`action` 本体では `state` とすべての状態フィールド（`balance`, `reserved`, `locked`）が自動的にローカル束縛され、コンパイラは **公理 0** のまま以下を一括生成・検証します。
- `case class Vault(...)`、`Vault_init`、`Vault_Inv(state): Prop`
- `Vault_init_valid: Vault_Inv(Vault_init)`
- 各アクションの `Vault_<act>` および保存性仕様 `Vault_<act>_preserves`
- `enum Vault_Action`、`Vault_step(action, state)`、`Vault_step_preserves`
- `Vault_run(actions, state)`、`Vault_run_preserves`、および任意の操作列に対して全到達状態で `Vault_Inv` が成り立つ **LTL 安全性仕様 `Vault_always_valid`**

生成された `_Inv`・`_init_valid`・`_preserves`・`_always_valid` は `Prop` / `property` として検証され、コンパイル時に **完全に消去（実行時オーバーヘッド 0 バイト）** されます。

---

## 6. AI 向け CLI・ライブ状態機械サーバ・`#refute`・NDJSON RPC

### 関連仕様の自動検索（`SpecRetriever`）と `E061` あいまい候補提示

- **`SpecRetriever`**: スコープ内の公理 0 検証済み等式仕様を、ゴールとのシンボル一致度で順位付けします。`verify` は、このような性質の索引を別に持っています。
- **`E061` あいまい候補（`didYouMean`）**: 未定義識別子エラー時にレーベンシュタイン距離で近いシンボル名とシグネチャを `hint` および `aiPayload.didYouMean` に自動付与し、名前思い違いによる往復コストを削減します。

### 実行可能な否定仕様・非空性チェック（`#refute`）

`.taut` ファイル内に `#refute` を書くだけで、「誤った仕様が反証可能であること」や「状態不変条件が矛盾していない（非空である）こと」を検証時に自動チェックできます。

```tautic
#refute forall (x: BigInt) -> (x <= 0z) === true
#refute forall (v: Vault) -> Vault_Inv(v) => False
```

反例が見つからない場合、`#refute` は **`E091`** エラーで停止します。

### CLI コマンド

```bash
# AI 向けコンパクト診断 JSON（最小 AST 差分、停止項、E090 反例、E061 候補を出力）
tautic check examples/AiNativeShowcase.taut --strict --format ai

# ホール自動合成＋検証済みインプレース書き戻し（信頼カーネル再検証に通った場合のみ上書き）
tautic synth draft.taut --write --strict --json

# 任意の検証済み `machine` をゼロ設定でライブ HTTP JSON API ＋ダッシュボードとして起動
tautic serve-machine examples/AiNativeShowcase.taut Vault --port 8080 --strict
```

`tautic serve-machine` は `GET /`（ダッシュボード）、`GET /state`、`GET /spec`、`POST /action/<name>` を提供し、カーネル検証済みの状態遷移関数をそのまま実行します。

### ProofSession RPC 追加メソッド

`tautic serve` の既存メソッド（`loadFile` / `loadSource` / `startProof` / `step` / `batchStep` / `proveGoal` / `suggest`）に加え、次の 6 メソッドを利用できます。

- `falsify`: `{"statement": "..."}` または `{"stateId": 1}` — 偽の仕様に対して即座に `{"refuted": true, "counterexample": ...}` を返します。
- `autoVerify`: `{"stateId": 1}` — 現在の証明状態に `tacticAutoVerify` を適用し、合成された証明項を信頼カーネルで即座に検証します。
- `diagnose`: `{"stateId": 1}` — ゴール形状、`stuckOn`、反例プローブ結果、推奨タクティクを構造化 JSON で返します。
- `eval`: `{"expr": "20z + 22z"}` — ファイルを編集せずにロード済み環境で任意の式を即時評価します。
- `findSpecs`: `{"query": "reverse"}` または `{"stateId": 1}` — クエリまたはゴール関連度で公理 0 の検証済み性質を検索します。
- `synthHoles`: `{"source": "...", "strict": true}` — `?hole` を自動合成し、信頼カーネルで再検証済みの `patchedSource` を返します。

全機能を 1 ファイルで試せるサンプルは [examples/AiNativeShowcase.taut](../../examples/AiNativeShowcase.taut) を参照してください。
