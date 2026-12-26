# 実用データ処理の標準ライブラリ

[売上集計](../../examples/SalesReport.taut) は設定ファイルと CSV を読み、指定日以降の金額を店舗別に合計する。返金には負の金額を使う。列の順序は自由。集計対象外の行も検査する。入力エラーは標準出力に表示する。

`report.conf`
```ini
since=2024-02-29
```

`sales.csv`
```csv
amount,date,shop
999,2024-02-28,old
12.34,2024-02-29,"大阪,北"
-1.05,2024-03-01,"大阪,北"
0.1,2024-03-01,Kyoto
```

```sh
tautic test examples/SalesReport.taut --strict --total
tautic run examples/SalesReport.taut -- report.conf sales.csv
tautic compile examples/SalesReport.taut --strict --total --backend jvm -o sales.jar
java -jar sales.jar report.conf sales.csv
```

```csv
"shop","total"
"大阪,北","11.29"
"Kyoto","0.10"
```

[在庫チェック](../../examples/StockCheck.taut) は標準入力から JSON を 1 行読み、在庫切れの SKU を返す。2 件目の数量がなければ `/items/1/stock` と表示する。

```sh
tautic test examples/StockCheck.taut --strict --total
echo '{"items":[{"sku":"A","stock":0}]}' | tautic run examples/StockCheck.taut
```

## モジュール一覧

必要なモジュールを `import Calendar.*` のように読み込む。

| モジュール | 主な関数 | 仕様 |
|---|---|---|
| [Sequence](../../stdlib/Sequence.taut) | `listTake`, `listDrop`, `listAt`, `listFind`, `listAny`, `listAll`, `listCount`, `listChoose`, `listFlatMap`, `listZip`, `reversed` | 添字は 0 始まり。負の添字は None。zip は短い側で終了する。 |
| [Sequence](../../stdlib/Sequence.taut) | `listTraverse`, `listFoldResult` | 先頭のエラーで停止する。fold は検査した値の中間リストを作らずに集計できる。 |
| [Sequence](../../stdlib/Sequence.taut) | `listFold`、`listSum`、`listSize`、`listRange`、`listLast`、`listTakeWhile`、`listDropWhile`、`listPartition`、`listUnzip`、`listIndexed`、`listIndexWhere`、`listChunks`、`listRuns` | `listRange(first, count)` は `first` から順に数える。`listChunks` は決まった個数ごとに、`listRuns` は隣どうしが異なる所で区切る。 |
| [Ordering](../../stdlib/Ordering.taut) | `listSortBy`、`listSortOn`、`listSortIntegers`、`listFirstBy`、`descending`、`thenBefore` | どの型のリストも整列できる。同じ順位の要素は元の順序を保つ。[整列](#整列)を参照。 |
| [Division](../../stdlib/Division.taut) | `divMod`、`divModSound`、`wholeFromParts` | 切り下げた商と、負にならない余り。割り算の法則を証明に使える。除数が正でなければ None。 |
| [String](../../stdlib/String.taut) | `strSplit`、`strLines`、`strWords`、`strChars`、`strJoin`、`strPadLeft`、`strPadRight`、`strCount`、`strStripPrefix`、`strStripSuffix`、`parseBigInt` | 位置と幅は Unicode コードポイントで数える。`strLines` は LF と CRLF を受け付ける。 |
| [Option](../../stdlib/Option.taut) | `mapOption`、`flatMapOption`、`getOrElse`、`orElse`、`filterOption`、`zipOption`、`isSome`、`isNone` | ないかもしれない値を扱う。 |
| [Array](../../stdlib/Array.taut) | `arrayOf`、`arrayFill`、`arrayGet`、`arraySet`、`arrayUpdate`、`arrayPush`、`arrayPop`、`arrayFold`、`arraySort`、`arraySortIntegers`、`arraySize`、`arrayToList` | 0 から数える位置で要素を扱う。範囲外の位置は、読むと None になり、書いても何も変わらない。 |
| [Dict](../../stdlib/Dict.taut) | `dictEmpty`、`dictGet`、`dictPut`、`dictUpdate`、`dictHas`、`dictRemove`、`dictSize`、`dictToList` | 文字列をキーとする表。キーを加えた順序を保つ。 |
| [IntDict](../../stdlib/IntDict.taut) | `intDictEmpty`、`intDictGet`、`intDictPut`、`intDictUpdate`、`intDictHas`、`intDictRemove`、`intDictSize`、`intDictToList` | `BigInt` をキーとする同じ表。 |
| [Rc](../../stdlib/Rc.taut) | `share`, `Rc` | [所有権の検査](OWNERSHIP.md)で使う、共有する不変の値。それ以外の場面では 1 フィールドのレコード。 |
| [Aggregate](../../stdlib/Aggregate.taut) | `summarize`, `combineSummary`, `sumByKey`, `frequencies`, `distinctStrings`, `groupByKey`, `mapIncrement` | 空の要約は None。グループ内の順序を保持する。文字列マップの検索は線形なので、キーの種類が少ない用途向き。 |
| [Decimal](../../stdlib/Decimal.taut) | `parseDecimal2`, `formatDecimal2`, `decimalAdd`, `decimalSubtract`, `decimalScale` | 符号付き小数を 100 倍した BigInt として保持。小数点の後は 1〜2 桁。整数も可。空白、指数表記、桁超過は拒否し、丸めない。 |
| [Calendar](../../stdlib/Calendar.taut) | `parseDate`, `checkedDate`, `validDate`, `formatDate`, `daysBetween`, `nextDay`, `isoWeekday` | グレゴリオ暦の YYYY-MM-DD、0001〜9999 年。演算と整形には検査済みの日付を使う。月曜は 1。日数差は符号付き。 |
| [Config](../../stdlib/Config.taut) | `parseConfig`, `configRequired`, `configInteger`, `configBool` | 最初の = で分割し前後の空白を除去。空行と # で始まる行を無視。重複キーはエラー。真偽値は true と false のみ。既定の改行上限は 128。 |
| [CsvTable](../../stdlib/CsvTable.taut) | `parseCsv`, `parseCsvBounded`, `renderCsv` | カンマ、二重引用符のエスケープ、引用符内の改行、CR・LF・CRLF、空欄に対応。出力は全セルを引用する。各行に少なくとも 1 セル必要。 |
| [Records](../../stdlib/Records.taut) | `parseRecords`, `recordsFromRows`, `column`, `columnOr`, `requiredColumn` | 列名は完全一致。空の列名、重複、列数の不一致を拒否。引用符内の改行をまたいでもヘッダを 1 件目として数える。 |
| [JsonDecode](../../stdlib/JsonDecode.taut) | `decodeDocument`, `decodeField`, `decodeArray`, `decodeNullable`, `decodeString`, `decodeBool`, `decodeInteger` | 既存の探索上限付き Json パーサーを利用。数値は整数。取得対象のキーの重複を拒否し、欠落と null を区別。エラー箇所は JSON Pointer で表示。 |

### 整列

`before(a)(b)` は、`a` が `b` より前に来るべきかどうかを返します。

```scala
def ranking(players: List[Player]): List[Player] = {
  listSortBy(thenBefore((a: Player) => (b: Player) => b.score < a.score, (a: Player) => (b: Player) => a.age < b.age), players)
}
```

`listSortOn(key, items)` は、1 つの整数を基準に小さい順に並べます。`descending` は順序を逆にします。文字列の大小はまだ比べられません。

次の 2 つの性質は、どの要素の型でも成り立ちます。`listSortByInOrder` は、結果が順序どおりに並ぶことを表します。2 つの要素が互いに相手より前に来ることはない、という条件が必要です。`listSortBySameElements` は、どんな条件で数えても、当てはまる要素の数が整列の前後で変わらないことを表します。

### 配列と辞書

`Array` と `Dict` はリストを使って定義してあり、証明ではこの定義を使います。[LLVM 出力](NATIVE_AND_MODEL_CHECKING.md)では、配列は連続したメモリ、辞書はハッシュ表になり、どちらもその場で書き換えます。古い値をほかから見られないことは、[所有権の検査](OWNERSHIP.md)が保証します。2 つの実装が一致することは、証明ではなく試験で確かめています。

```scala
partial def count(words: List[String], seen: Dict[BigInt]): Dict[BigInt] = {
  words match {
    case [] => seen
    case word :: rest => count(rest, dictUpdate(seen, word, 1z, (n: BigInt) => n + 1))
  }
}
```

- `arrayGet` と `dictGet` は複製を返します。`arrayUpdate` と `dictUpdate` は、複製せずに値を変えます。
- `arraySort(a, (x: A, y: A) => ...)` には、`x` が `y` より前に来るかを返す関数を渡します。順序が同じ要素は、元の順のままです。
- `run`、JAR、C 出力では、1 回の操作に大きさに比例する時間がかかります。
- LLVM 出力では、これらの型の構築子やフィールドを直接使うコードはエラーになります。

## 入力サイズと実行方法

従来の `Csv` は単純な区切り専用。`CsvTable` は文書をメモリに読み込み、既定で 2,048 文字の範囲を 128 回まで走査する。境界上の CRLF は一緒に消費する。`parseCsvBounded(n, s)` は 64 文字単位で上限を指定できる。未処理の文字が残ればエラーを返す。走査上限以内でも計算量や再帰の上限に達することがある。単一店舗 5,000 行のテストでは `tautic run` は評価上限に達し、JVM 版は完走した。大きな入力には JAR を使う。
