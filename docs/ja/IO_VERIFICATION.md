# IO・副作用を含むプログラムの形式検証

純粋関数に対する証明は書きやすい一方、実務のアプリケーションはユーザー入力の読み取り、出力ストリームへの書き出し、状態更新、外部サービスとの通信といった副作用を伴います。Tautic は、**カーネルに公理を 1 つも追加せず**に実用的な IO プログラムを検証できるよう、**Free モナド（エフェクト木）＋決定論的トレース意味論＋合成可能なホーア論理**の構成を採用しています。

## なぜ不透明な `RealWorld` 公理ではなく Free モナド（エフェクト木）なのか

多くの処理系では `axiom IO : Type => Type` のように IO を不透明なプリミティブとして定義します。しかし不透明な型は証明の中から構造を分解できないため、`bind`・入力・出力の挙動について未検証の公理を追加せざるを得ず、公理のわずかな記述ミスが体系全体の不健全性につながります。

Tautic の `stdlib/IO.taut` はこれとは逆のアプローチを取ります。

1. **プログラムをデータとして表現する（`IO[Result]` / `Eff[Req, Resp, Result]`）**: 副作用付きプログラムを、エフェクト命令と継続（continuation）からなる帰納的構文木（`Pure`, `PrintBigUInt`, `ReadBigUInt`, `GetState`, `PutState`、および汎用 `Eff.Call`）として定義します。
2. **高階構造帰納法により公理 0 個で法則を証明する**: `IO` は厳格に正な高階帰納型（`ReadBigUInt(cont: BigUInt => IO[Result])` 等）であり、`induction` タクティクが継続に対して全称量化された帰納法の仮定（`ih : forall (n: BigUInt) => P(cont(n))`）を自動生成します。これにより `runIOBind`、モナド則 3 種（`ioLeftId`, `ioRightId`, `ioAssoc`）、ホーア論理の合成則をすべて公理 0 個でカーネル検証できます。
3. **決定論的トレース意味論（`runIO`）の上で仕様を証明する**: Tautic 内部では、任意の入力列と初期状態に対する `runIO(prog, inputs, initState)` の入出力トレース仕様やホーア不変条件（`HoareIO`）を証明します。
4. **証明は消去される**: `Prop`、`HoareIO`、性質はコンパイル時にすべて取り除かれ、`IO` の木を作る関数と実行する関数だけが残ります。実際の標準入出力やファイルを使うには、`main` を `AppIO` か [`Eff`](EFFECTS.md) で書きます。`tautic run` と `tautic compile` がそれを OS につなぎます。

---

## 標準ライブラリ: `stdlib/IO.taut`

### 基本データ型

```scala
enum IO[Result: Type]: Type {
  case Pure(value: Result)
  case PrintBigUInt(value: BigUInt, next: IO[Result])
  case ReadBigUInt(cont: BigUInt => IO[Result])
  case GetState(cont: BigUInt => IO[Result])
  case PutState(newState: BigUInt, next: IO[Result])
}

case class IOResult[Result](
  value: Result,
  remainingInputs: List[BigUInt],
  outputs: List[BigUInt],
  finalState: BigUInt
)
```

コンソールや単一状態以外のドメイン固有エフェクト（KV ストア、HTTP リクエスト、ファイル操作、DB クエリ等）向けには、汎用代数的エフェクト木 `Eff` も用意しています。

```scala
enum Eff[Req: Type, Resp: Type, Result: Type]: Type {
  case Done(value: Result)
  case Call(request: Req, cont: Resp => Eff[Req, Resp, Result])
}
```

### モナディックな `do { ... }` 構文

カーネルを変更せずに読みやすい手続き風 IO コードを書けるよう、軽量な `do { ... }` 構文をサポートしています（`do` は文脈依存のため、`do { ... }` 以外では通常の識別子としても使えます）。

```scala
def readAndPrintSum: IO[BigUInt] = {
  do {
    val first <- readBigUInt
    val second <- readBigUInt
    val total = first + second
    printBigUInt(total)
    pure[BigUInt](total)
  }
}
```

`do { ... }` ブロック内で使える文は以下の通りです。
- `val x <- action` — モナディック束縛（`bind(action, x => rest)` へ脱糖）
- `val x = expr` — 純粋なローカル束縛（`{ val x = expr; rest }`）
- `action` — 戻り値を使わない副作用の逐次実行（`bind(action, _ => rest)`）
- 末尾の式 — ブロック全体の戻り値となる `IO[A]` アクション

注意: `if (...) { ... } else { ... }` の分岐内で複数ステップの IO アクションを並べる場合は、通常の純粋ブロックとして途中アクションが捨てられないよう、各分岐の中も `do { ... }` で囲んでください。

### 組み込みの検証済み性質（`stdlib/IO.taut`、公理 0 個）

| 性質・定義 | 内容 |
|---|---|
| `runIOBind` | `runIO(bind(act, cont), inputs, st)` が、`act` を先に実行して得られた `value`・`remainingInputs`・`finalState` を `cont` に渡し、出力ログを連結（`r1.outputs ++ r2.outputs`）した結果と一致すること。 |
| `IOEquiv(p, q)` | 観測同値性: `forall inputs, initState => runIO(p, inputs, initState) === runIO(q, inputs, initState)`。 |
| `ioLeftId`, `ioRightId`, `ioAssoc` | `IOEquiv` に関するモナド則 3 種すべて。 |
| `runIOPrintList` | `printList(xs)` が入力と状態を変えずに `xs` をそのまま出力すること。 |
| `runIOReadN` | `items ++ rest` に対する `readN(length(items))` が `items` を消費して返し、`rest` を残すこと。 |
| `HoareIO(Pre, prog, Post)` | 入力ストリーム・出力ログ・戻り値・状態に対する合成可能なホーア三つ組。 |
| `hoarePure`, `hoarePrintBigUInt`, `hoareGetState`, `hoarePutState`, `hoareConseq`, `hoareBind` | モジュール的に IO 仕様を組み立てるための健全なホーア論理コンビネータ。 |

---

## 実践例（`examples/VerifiedIO.taut`）

### 1. 状態付き IO における残高保存則と上限不変条件

`withdrawSafe` は残高を確認してから出金し、成功時に `1`、拒否時に `0` を出力します。

```scala
def withdrawSafe(amount: BigUInt): IO[Bool] = {
  do {
    val balance <- getState
    if (amount <= balance) {
      do {
        putState(balance - amount)
        printBigUInt(1)
        pure[Bool](true)
      }
    } else {
      do {
        printBigUInt(0)
        pure[Bool](false)
      }
    }
  }
}
```

これに対して、成功時の厳密な残高保存（`finalState + amount === initBalance`）と出力 `1`、および残高不足時の状態非変更と出力 `0` を証明しています。

```scala
property withdrawSafeSuccessSpec(
  amount: BigUInt,
  inputs: List[BigUInt],
  initBalance: BigUInt,
  hEnough: ble(amount, initBalance) === true
):
  (runIO[Bool](withdrawSafe(amount), inputs, initBalance).value === true) and
  (runIO[Bool](withdrawSafe(amount), inputs, initBalance).outputs === [1]) and
  (runIO[Bool](withdrawSafe(amount), inputs, initBalance).finalState + amount === initBalance) = by {
  ...
}
```

また、入力ストリームから入金額を読み取る `depositWithCap(cap)` では、`HoareIO`・`by_cases`・`omega` を使い、「初期残高が `cap` 以下ならば、**どんな入力ストリームが来ても**（空入力を含む）終了時残高が `cap` 以下に保たれる」安全性不変条件を証明しています。

```scala
property depositWithCapPreservesInvariant(cap: BigUInt):
  HoareIO[Bool](
    (inputs: List[BigUInt], bal: BigUInt) => Le(bal, cap),
    depositWithCap(cap),
    (ok: Bool, rem: List[BigUInt], out: List[BigUInt], finalBal: BigUInt) => Le(finalBal, cap)
  ) = by {
  unfold(HoareIO)
  intros(inputs, initBal, hInv)
  cases(inputs) {
    case Nil => {
      unfold(depositWithCap); simp
      by_cases(ble(initBal, cap), cmp) <;> { simp; omega }
    }
    case Cons(amt, rest) => {
      unfold(depositWithCap); simp
      by_cases(ble(initBal + amt, cap), cmp) <;> { simp; omega }
    }
  }
}
```

### 2. IO パイプライン全体のエンドツーエンド検証（入力 -> ソート -> 出力）

`stdlib/IO.taut` と `stdlib/Sorting.taut` を組み合わせ、`readSortAndPrint(count)` は入力ストリームから `count` 個の数値を読み取り、`insertionSort` で整列した結果を出力ストリームに書き出します。

```scala
def readSortAndPrint(count: BigUInt): IO[List[BigUInt]] = {
  do {
    val items <- readN(count)
    val sorted = insertionSort(items)
    printList(sorted)
    pure[List[BigUInt]](sorted)
  }
}
```

性質 `readSortAndPrintOutputIsVerified` は、任意の入力リスト `items`・後続入力 `rest`・初期状態 `initState` に対して、**実際に出力ストリームへ書き出された列 `outputs`** が `IsSortedPermutation(items, outputs)`（昇順かつ要素多重集合の保存）を満たすことを公理 0 個で証明しています。

---

## 検証コマンド

```bash
sbt "run check stdlib/IO.taut --strict"
sbt "run check examples/VerifiedIO.taut --strict"
```
