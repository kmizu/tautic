# 証明の消去

Tautic は、計算に使うデータ（`Type`）と論理的な証拠（`Prop`）を分けています。証明の中身で場合分けできるのは、それが実行時の結果に影響しないときだけで、信頼カーネルがこれを検査します。そのため `tautic compile` は、プログラムの動作を変えずに `Prop` の値をすべて取り除けます。

## 残るものと消えるもの

| Tautic の構成要素 | ソート | コンパイル後 |
|---|---|---|
| `BigUInt`、`BigInt` | `Type` | 任意の大きさの整数として残る |
| `enum List[A]: Type`、`case class Queue[A](...)` | `Type` | データとして残る |
| `def insertionSort`、`def enqueue`、`def vecHead` | `Type` | 関数として残る |
| `enum Eq`、`enum Le`、`enum Acc`、`enum And`、`enum Or`、`enum False` | `Prop` | **消える** |
| `property insertionSortIsSorted`、`property countInsertionSort` | `Prop` | カーネルの検査が済んだあとに**消える** |
| `requires` と `ensures` | `Prop` | **消える**。関数には普通の引数だけが残る |
| `Subset.Mk(value, proof)`（`proof: P(value)`） | `Prop` のフィールドを持つ `Type` | `value` だけが残る |
| 到達不能な添字付き分岐（例: `vecHead` の `Vec.Nil`） | 到達不能 | 実行されない |

たとえば `stdlib/Sorting.taut` の `sortVerified` は、整列したリストと、昇順であり元の要素をすべて保っていることの証明を一緒に返します。

```scala
def sortVerified(items: List[BigUInt]):
  Subset[List[BigUInt], (output: List[BigUInt]) => IsSortedPermutation(items, output)]
```

コンパイルした関数は、リストを整列して返すだけです。証明は計算も保存もされません。

## 検証済みプログラムのコンパイル

```bash
tautic compile examples/BeginnerTour.taut -o build/tour --strict
./build/tour
```

ネイティブの実行ファイルができます。`--backend wasm` を付けると WebAssembly になります。詳しくは[直接コンパイル](NATIVE_AND_MODEL_CHECKING.md)、既存のライブラリの利用は [C の関数の呼び出し](C_FUNCTIONS.md)を参照してください。

- `--strict` は、読み込んだファイルも含めて `sorry` か `axiom` が使われていれば止まります。
- `--total` は、`partial def` があるときも止まります。
- `--json` は、結果をツール向けに出力します。
- [`@noextract`](REFERENCE.md) を付けた定義は、コンパイル結果に含まれません。
