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
| [CodePoints](../../stdlib/CodePoints.taut) | `strLess`、`listSortStrings`、`asciiLower`、`asciiUpper`、`strCodes`、`strFromCodes`、`strMapCodes` | 文字列を Unicode コードポイントの順に比べる。大文字と小文字の変換は A〜Z と a〜z だけが対象。 |
| [Encoding](../../stdlib/Encoding.taut) | `utf8Bytes`、`utf8Text`、`hexEncode`、`hexDecode`、`base64Encode`、`base64Decode`、`base64UrlEncode`、`base64UrlDecode`、`percentEncode`、`percentDecode` | バイト列は 0〜255 の整数のリスト。正しくない文字列やバイト列を読むと None になる。 |
| [Hash](../../stdlib/Hash.taut) | `sha256`、`sha256Text`、`hmacSha256`、`pbkdf2Sha256`、`sameDigest`、`crc32` | バイト列の要約値。`sha256Text("abc")` は 16 進数 64 桁を返す。実行時の SHA-256 の計算には Java を、LLVM 出力では C を使う。`tautic run` と JAR の `crc32` は、数キロバイトを超えると遅い。 |
| [Bits](../../stdlib/Bits.taut) | `bitAnd`、`bitOr`、`bitXor`、`shiftLeft`、`shiftRight` | 64 ビットの語の演算。負の引数は 2 の補数とみなし、結果は負にならない。 |
| [Option](../../stdlib/Option.taut) | `mapOption`、`flatMapOption`、`getOrElse`、`orElse`、`filterOption`、`zipOption`、`isSome`、`isNone` | ないかもしれない値を扱う。 |
| [Array](../../stdlib/Array.taut) | `arrayOf`、`arrayFill`、`arrayGet`、`arraySet`、`arrayUpdate`、`arrayPush`、`arrayPop`、`arrayFold`、`arraySort`、`arraySortIntegers`、`arraySize`、`arrayToList` | 0 から数える位置で要素を扱う。範囲外の位置は、読むと None になり、書いても何も変わらない。 |
| [Dict](../../stdlib/Dict.taut) | `dictEmpty`、`dictGet`、`dictPut`、`dictUpdate`、`dictAlter`、`dictTake`、`dictHas`、`dictRemove`、`dictSize`、`dictToList`、`dictFold` | 文字列をキーとする表。キーを加えた順序を保つ。 |
| [IntDict](../../stdlib/IntDict.taut) | `intDictEmpty`、`intDictGet`、`intDictPut`、`intDictUpdate`、`intDictAlter`、`intDictTake`、`intDictHas`、`intDictRemove`、`intDictSize`、`intDictToList`、`intDictFold` | `BigInt` をキーとする同じ表。 |
| [Rc](../../stdlib/Rc.taut) | `share`, `Rc` | [所有権の検査](OWNERSHIP.md)で使う、共有する不変の値。それ以外の場面では 1 フィールドのレコード。 |
| [Aggregate](../../stdlib/Aggregate.taut) | `summarize`, `combineSummary`, `sumByKey`, `frequencies`, `distinctStrings`, `groupByKey`, `mapIncrement` | 空の要約は None。グループ内の順序を保持する。文字列マップの検索は線形なので、キーの種類が少ない用途向き。 |
| [Float](../../stdlib/Float.taut) | `floatOf`、`parseFloat`、`floatText`、`floatFixed`、`floatSqrt`、`floatAbs`、`floatFloor`、`floatCeiling`、`floatTruncate`、`floatIsNaN`、`floatBits` | ほかの言語と同じ 64 ビットの浮動小数点数。[浮動小数点数](#浮動小数点数)を参照。 |
| [Decimal](../../stdlib/Decimal.taut) | `parseDecimal2`, `formatDecimal2`, `decimalAdd`, `decimalSubtract`, `decimalScale` | 符号付き小数を 100 倍した BigInt として保持。小数点の後は 1〜2 桁。整数も可。空白、指数表記、桁超過は拒否し、丸めない。 |
| [Calendar](../../stdlib/Calendar.taut) | `parseDate`, `checkedDate`, `validDate`, `formatDate`, `daysBetween`, `nextDay`, `addDays`, `addMonths`, `dayNumber`, `dateOfDay`, `dayOfYear`, `isoWeekday` | グレゴリオ暦の YYYY-MM-DD、0001〜9999 年。演算と整形には検査済みの日付を使う。月曜は 1。日数差は符号付き。 |
| [Time](../../stdlib/Time.taut) | `utcDateTime`, `dateTimeAt`, `millisOf`, `parseDateTime`, `formatDateTime`, `formatDateTimeAs`, `httpDate`, `parseHttpDate`, `parseDuration`, `formatDuration` | 時刻付きの日付と、時間の長さ。[時刻](#時刻)を参照。 |
| [Config](../../stdlib/Config.taut) | `parseConfig`, `configRequired`, `configInteger`, `configBool` | 最初の = で分割し前後の空白を除去。空行と # で始まる行を無視。重複キーはエラー。真偽値は true と false のみ。 |
| [CsvTable](../../stdlib/CsvTable.taut) | `parseCsv`, `parseCsvBounded`, `renderCsv` | カンマ、二重引用符のエスケープ、引用符内の改行、CR・LF・CRLF、空欄に対応。出力は全セルを引用する。各行に少なくとも 1 セル必要。 |
| [Bytes](../../stdlib/Bytes.taut) | `bytesOf`, `bytesSize`, `bytesGet`, `bytesSlice`, `bytesConcat`, `bytesIndexOf`, `textBytes`, `bytesText` | 通信の内容などを表す、0 から 255 までの数の列。`bytesGet` は範囲外で -1 を返す。 |
| [Http](../../stdlib/Http.taut) | `requestReader`, `responseReader`, `httpFeed`, `httpClosed`, `httpHeader`, `httpKeepAlive`, `requestBytes`, `responseBytes`, `parseUrl`, `webRequest`, `webResponseBytes` | HTTP/1.1 のメッセージ。[HTTP](#http)を参照。 |
| [HttpServer](../../stdlib/HttpServer.taut) | `httpOptions`, `httpStart`, `httpStartTls`, `httpServe`, `httpServeTurns`, `httpInParts`, `httpRound`, `httpStop`, `textAnswer`, `webHandler` | 多数の接続を扱う[サーバー](#http-のサーバーとクライアント) |
| [HttpClient](../../stdlib/HttpClient.taut) | `httpGet`, `httpPost`, `httpSend`, `httpSendAll`, `httpSendEach`, `httpPool`, `httpUse`, `httpPoolClose`, `httpStatus` | サーバーへの[要求](#http-のサーバーとクライアント) |
| [HttpRedirect](../../stdlib/HttpRedirect.taut) | `resolveUrl`, `urlText`, `httpNext` | リダイレクトの行き先と、その後の要求 |
| [Cookies](../../stdlib/Cookies.taut) | `cookieOf`、`setCookie`、`dropCookie`、`isForged` | Cookie と、別のサイトのページから来た要求の判定。[利用者とセッション](#利用者とセッション)を参照。 |
| [Proxy](../../stdlib/Proxy.taut) | `clientAddress` | リバースプロキシの後ろでの、利用者のアドレス。[利用者とセッション](#利用者とセッション)を参照 |
| [Passwords](../../stdlib/Passwords.taut) | `newPassword`、`passwordCheck`、`newWork`、`checkWork`、`workPart`、`newToken` | [パスワード](#利用者とセッション)の保存と照合 |
| [Postgres](../../stdlib/Postgres.taut) | `dbOpen`, `dbConfigOf`, `dbQuery`, `dbRun`, `dbRunMany`, `dbTransaction`, `dbClose` | [PostgreSQL](#postgresql) のクライアント |
| [Sqlite](../../stdlib/Sqlite.taut) | `sqliteOpen`, `sqliteQuery`, `sqliteRun`, `sqliteRunMany`, `sqliteTransaction`, `sqliteClose` | [SQLite](#sqlite) で、ファイルにデータベースを置く |
| [Attempt](../../stdlib/Attempt.taut) | `attempt`, `orStop`, `always`, `stopWith` | 最初のエラーで終わる、入出力の `do` ブロック。[失敗しうる処理を続けて書く](#失敗しうる処理を続けて書く)を参照 |
| [Sql](../../stdlib/Sql.taut) | `SqlValue`, `DbTable`, `DbError`, `sqlField`, `sqlFirst`, `sqlName`, `dbThen`, `dbMap`, `dbFold` | 2 つのデータベースに共通の、値、行、エラー |
| [Records](../../stdlib/Records.taut) | `parseRecords`, `recordsFromRows`, `column`, `columnOr`, `requiredColumn` | 列名は完全一致。空の列名、重複、列数の不一致を拒否。引用符内の改行をまたいでもヘッダを 1 件目として数える。 |
| [Json](../../stdlib/Json.taut) | `jsonParse`、`jsonParseBounded`、`jsonEncode`、`jObj`、`jArr`、`jDecimal`、`jScaled` | JSON を読み書きする。[JSON](#json)を参照。 |
| [JsonDecode](../../stdlib/JsonDecode.taut) | `decodeDocument`, `decodeField`, `decodeFieldOr`, `decodeOnly`, `decodeArray`, `decodeNullable`, `decodeString`, `decodeBool`, `decodeInteger`, `decodeScaled` | JSON を自分の型に変換する。取得対象のキーの重複を拒否し、欠落と null を区別。`decodeFieldOr` は欠けた項目に既定の値を使い、`decodeOnly` は知らない項目を拒否する。エラー箇所は JSON Pointer で表示。 |
| [Regex](../../stdlib/Regex.taut) | `regexChecked`、`regexOf`、`regexWholeOf`、`regexTest`、`regexFind`、`regexFindAll`、`regexReplace`、`regexSplit`、`regexGroup`、`regexNamed`、`regexEscape` | パターンで文字列を検索し、置き換える。[正規表現](#正規表現)を参照。 |

### リスト、文字列、辞書のメソッド

モジュールを読み込むと、その関数を値の後ろにドットで続けて書けます。

```scala
def report(own names: String, own prices: List[BigInt]): String = {
  val shown = names.split(",").zip(prices.clone).map((name, price) => s"${name}: ${price}").join("; ")
  s"${shown}. Total ${prices.sum}, largest ${prices.max.getOrElse(0)}"
}
```

| 型 | 読み込むモジュール | メソッド |
|---|---|---|
| `List` | `Sequence` | `size`、`isEmpty`、`nonEmpty`、`first`、`last`、`get`、`take`、`drop`、`takeWhile`、`dropWhile`、`find`、`indexWhere`、`any`、`all`、`count`、`flatMap`、`filterMap`、`foldLeft`、`foldResult`、`traverse`、`zip`、`unzip`、`indexed`、`partition`、`chunks`。`BigInt` のリストには `sum`、`max`、`min` もある。 |
| `List` | `List` | `map`、`filter`、`reverse`、`append`、`length`。`length` の結果は `BigUInt`。 |
| `List` | `Ordering` | 要素ごとに `BigInt` を返す関数で並べる `sortBy(key)`、比べる関数で並べる `sortWith((a, b) => ...)`、`BigInt` を並べる `sorted` |
| `List` | `String`、`Aggregate` | 文字列をつなぐ `join(separator)`、要素ごとに文字列を返す関数で分ける `groupBy(key)`、同じ関数で重複を除く `distinctBy(key)` |
| `String` | `String` | `split`、`lines`、`words`、`chars`、`endsWith`、`stripPrefix`、`stripSuffix`、`splitOnce`、`count`、`parseBigInt`、`parseExactBigInt`、`padLeft`、`padRight`、`repeat` |
| `Option` | `Option`、`Result` | `map`、`flatMap`、`filter`、`zip`、`getOrElse`、`orElse`、`isSome`、`isNone`、`toResult(error)` |
| `Result` | `Result` | `map`、`flatMap`、`mapErr`、`filterOr(test, error)`、`getOrElse`、`orElse`、`toOption`、`isOk`、`isErr` |
| `Json` | `Json`、`JsonDecode` | `get(key)` と `encode`。値を読むための `field(key, read)`、`fieldOr(key, fallback, read)`、`onlyFields(keys)` |
| `Dict`、`IntDict`、`StrMap` | 型と同じ名前 | `get`、`put`、`remove`、`contains`、`size`、`toList`。`Dict` と `IntDict` には `update`、`alter`、`take`、`foldLeft`、`StrMap` には `getOrElse`、`keys`、`values` もある。 |
| `Array` | `Array` | `get`、`set`、`update`、`push`、`pop`、`foldLeft`、`sortWith`、`size`、`toList` |

`first`、`last`、`get`、`find`、`max`、`min` は `Option` を返します。読み込みを忘れると、必要なモジュールがエラーに表示されます。[所有権の規則](OWNERSHIP.md)は元の関数と同じです。たとえば `xs.take(2)` は `xs` を使い切るので、後でも使うなら `xs.clone.take(2)` と書きます。

`parseBigInt` は、数の前後の空白を無視します。`parseExactBigInt` は `toString` が書く形だけを読むので、`007`、`+7`、空白のある文字列を拒否します。`foldResult` は、最初のエラーで止まる `foldLeft` です。`distinctBy` は、同じキーの要素のうち最初のものを残します。

`do` ブロックでは、前の行の値が得られたときだけ次の行に進みます。途中でエラーになると、最初のエラーが結果になります。

```scala
def readItem(own json: Json): Result[DecodeError, Item] = {
  do {
    val _ <- json.clone.onlyFields(["sku", "stock"])
    sku <- json.clone.field("sku", decodeString)
    stock <- json.fieldOr("stock", 0, decodeInteger).filterOr(n => 0 <= n, DecodeError("/stock", "negative stock"))
    yield Item(sku, stock)
  }
}
```

### 整列

`before(a)(b)` は、`a` が `b` より前に来るべきかどうかを返します。

```scala
def ranking(players: List[Player]): List[Player] = {
  listSortBy(thenBefore((a: Player) => (b: Player) => b.score < a.score, (a: Player) => (b: Player) => a.age < b.age), players)
}
```

`listSortOn(key, items)` は、1 つの整数を基準に小さい順に並べます。`descending` は順序を逆にします。`listSortStrings` は、文字列を `strLess` の順に並べます。

次の 2 つの性質は、どの要素の型でも成り立ちます。`listSortByInOrder` は、結果が順序どおりに並ぶことを表します。2 つの要素が互いに相手より前に来ることはない、という条件が必要です。`listSortBySameElements` は、どんな条件で数えても、当てはまる要素の数が整列の前後で変わらないことを表します。

### JSON

`jsonParse` は、どんな大きさと深さの入力でも読めます。エラーには `Expected ':' after JSON object key at offset 8` のように、コードポイントで数えた位置が付きます。`jsonParseBounded(limit, text)` は、トークンが `limit` 個を超える入力を拒否します。

数値は正確に扱います。`12` は `JInt(12)`、`1.50` は `JDecimal(150, -2)` になり、書き出すと `1.50` に戻ります。`jScaled(2, value)` と `decodeScaled(2, value)` は、`12.5` のような金額を `1250` として読みます。割り切れないときは、丸めずに失敗します。

`"\ud83d"` のような、サロゲートペアの片方だけの文字列はエラーです。文字列の中の改行などの制御文字は、RFC 8259 では禁止されていますが、受け付けます。

### 正規表現

```scala
def date: Regex = { regexChecked("(?<year>\\d{4})-(?<month>\\d\\d)", by { refl }) }

def years(text: String): List[String] = {
  map[RegexMatch, String]((m: RegexMatch) => getOrElse(regexNamed(date, m, "year"), ""), regexFindAll(date, text))
}
```

`regexChecked` は、プログラムの検査中にパターンを読みます。パターンの間違いはコンパイルエラーになります。実行時に決まるパターンは `regexOf` で読みます。エラーには位置が入ります。`regexWholeOf` は、文字列全体と一致するパターンを作ります。

1 回の検索にかかる時間は、どのパターンでも、文字列の長さとパターンの大きさの積に比例します。すべての一致を探す `regexFindAll`、`regexReplace`、`regexSplit` は、一致のたびに検索を 1 回行います。グループの参照（`\1`）と前後の条件（`(?=...)`）は、この性質を壊すのでエラーになります。

- 使える書き方: `.`、`[a-z]`、`[^a-z]`、`\d \w \s` と `\D \W \S`、`* + ? {2} {2,} {2,5}` と `?` を付けた最短一致、`|`、`(...)`、`(?:...)`、`(?<name>...)`、`^ $ \A \z \b \B`、`\n \r \t \f \v`、`\x41`、`\u00e9`、`\x{1F600}`。
- フラグ `(?i)`、`(?m)`、`(?s)` は、パターンの先頭でだけ使えます。
- `\d`、`\w`、`\s`、`\b`、`(?i)` はASCII だけを扱います。`$` は文字列の終わりだけに一致し、`(?m)` を付けると各行の終わりにも一致します。
- 最も左の一致を選びます。同じ位置では先に書いた候補を選ぶので、`a|ab` は `ab` の中の `a` を見つけます。位置はコードポイントで数えます。

### 時刻

時点は、UTC の 1970 年の初めからのミリ秒数で表します。`DateTime` は、それを日付と時刻で表したものです。UTC との差を分で持ち、日本では 540 です。

```scala
def tomorrow(now: BigInt): String = {
  dateTimeAt(540, now + 86400000) match {
    case Option.Some(t) => formatDateTimeAs("%Y/%m/%d %H:%M", t)
    case Option.None => "out of range"
  }
}
```

- `parseDateTime` と `formatDateTime` は、`2026-12-26T09:30:00+09:00` のような RFC 3339 の形式を使います。ミリ秒より細かい桁は捨てます。
- `httpDate` と `parseHttpDate` は、HTTP ヘッダーの形式を使います。
- `parseDuration("1h30m")` はミリ秒数を返し、`formatDuration` はその逆です。単位は `d`、`h`、`m`、`s`、`ms` です。
- `addMonths` は、31 日を短い月の末日に変えます。
- うるう秒と、`Asia/Tokyo` のようなタイムゾーンの名前は扱えません。年は 1 から 9999 までです。

### HTTP

`Http` は、バイト列を要求や応答に変換し、その逆も行います。接続を開く操作は [Net.taut](EFFECTS.md#tcp-の接続) にあります。

リーダーは、接続から届いたバイト列を順に受け取ります。サーバーでは `requestReader(httpLimits)`、クライアントでは `responseReader("GET", httpLimits)` を使います。`httpFeed(reader, bytes)` の結果は次の 3 つです。

- `More(reader)`: メッセージが途中です。続きのバイト列を、新しいリーダーに渡します。
- `Whole(message, rest)`: 1 つのメッセージと、次のメッセージのバイト列です。
- `Rejected(problem)`: 入力が正しくないか、上限を超えています。サーバーは `problem.status` で応答します。

`Content-Length` と `Transfer-Encoding` の両方がある要求のように、サーバーによって読み方が変わるものは拒否します。`requestBytes` と `responseBytes` は本文の大きさを書き加え、ヘッダーに改行があると None を返します。

`webRequest` と `webResponseBytes` は、メッセージを `WebApp` の `handle` 関数につなぎます。HTTP/2、圧縮した本文、`chunked` 以外の転送符号化は扱えません。

### HTTP のサーバーとクライアント

`HttpServer` は、1 つのスレッドで多数の接続を扱います。LLVM 出力、JAR、`tautic run` で動きます。`httpServe` に渡す関数は、プログラムの状態と要求を受け取り、新しい状態と応答を返します。

```scala
def main: AppIO[Unit] = {
  do {
    val started <- httpStart(httpOptions(8000), 0z)
    started match {
      case Result.Ok(server) => httpServe(server, (seen: BigInt) => (call: HttpCall) =>
        pure(textAnswer(seen + 1, 200, "text/plain", s"Visitor ${seen + 1}")))
      case Result.Err(reason) => printError(reason)
    }
  }
}
```

- 関数は、メッセージとクライアントのアドレスを持つ `HttpCall` を受け取ります。中で入出力もできます。関数が終わるまで、ほかのクライアントは待ちます。
- 数ミリ秒より長くかかる処理には、`httpServeTurns` を使います。渡す関数は `HttpTurn` を返します。`Done(answer)` は応答です。`Later(state, next)` を返すと、サーバーはほかのクライアントに応答してから `next` で続きを進めます。`httpInParts(parts, state, work, step, next)` は、計算をこの方法で `step` 1 回分ずつ進めます。その間に状態が変わることがあるので、`next` はその時点の状態を受け取ります。例は[利用者とセッション](#利用者とセッション)にあります。
- `httpOptions` の設定では、同じコンピューターからの接続だけを受け付けます。上限は接続 1000 本、待ち時間 30 秒、本文 10 MB です。`HttpOptions` で変えられます。
- `httpServe` は、プログラムが止められるまで動き続けます。ほかの条件で終わるには、`httpRound` を [`loopIO`](EFFECTS.md) で繰り返し、最後に `httpStop` を呼びます。
- `webHandler` は [`WebApp`](WEB_APPS.md) の `handle` 関数を動かします。`handle` についての証明は、このサーバーでもそのまま成り立ちます。例は [NoteServer](../../examples/NoteServer.taut) です。

`httpStartTls` は、`https` のサーバーを始めます。証明書と秘密鍵は PEM 形式の文字列で渡します。次は、Let's Encrypt のファイルを使う例です。

```scala
def main: AppIO[Unit] = {
  do {
    val certificate <- readFile("fullchain.pem")
    val key <- readFile("privkey.pem")
    val options = httpOptions(443).copy(host = "0.0.0.0")
    val started <- httpStartTls(options, getOrElse(certificate, ""), getOrElse(key, ""), 0z)
    started match {
      case Result.Ok(server) => httpServe(server, (seen: BigInt) => (call: HttpCall) =>
        pure(textAnswer(seen + 1, 200, "text/plain", s"Visitor ${seen + 1}")))
      case Result.Err(reason) => printError(reason)
    }
  }
}
```

- 証明書か鍵が使えなければ、エラーは `invalid` になります。
- サーバーを動かしたまま証明書を替えるには、`httpRound` を `loopIO` で繰り返し、ときどき [`netServeTls`](EFFECTS.md#tls)`(server.listener.clone, certificate, key)` を呼びます。開いている接続は切れません。失敗したときは、前の証明書のまま続けます。
- LLVM 出力、JAR、`tautic run` で使えます。Windows の LLVM 出力が鍵を置く場所は、[副作用の説明](EFFECTS.md)にあります。

`HttpClient` は、サーバーに要求を送ります。

```scala
do {
  val got <- httpGet("http://127.0.0.1:8000/")
  got match {
    case Result.Ok(message) => printLine(s"${httpStatus(message)}: ${getOrElse(bytesText(message.body), "not text")}")
    case Result.Err(reason) => printError(reason)
  }
}
```

404 のような状態コードはエラーではなく、応答として返ります。`https` のアドレスでは [TLS](EFFECTS.md#tls) を使います。証明書がそのホストのものでなければ、エラーは `untrusted` です。独自の認証局を使うサーバーには、その証明書を PEM 形式の文字列で `HttpFetch` の `roots` に入れ、`httpSend` を呼びます。

`httpSendAll` は、複数の要求を同時に送ります。2 番目の引数は、同時に開く接続の上限です。結果は要求と同じ順に並びます。

```scala
do {
  val pages <- httpSendAll([fetchOf("GET", "https://example.com/"), fetchOf("GET", "https://example.org/")], 10)
  printLine(strJoin("\n", map((page: HttpFetched) => page.result match {
    case Result.Ok(message) => s"${httpStatus(message)} after ${page.ended - page.started} ms"
    case Result.Err(reason) => reason
  }, pages)))
}
```

要求の `timeout` は、順番を待つ間ではなく、送り始めた時から数えます。`httpSendEach(fetches, limit, state, step)` は、結果が届くたびに、状態と結果を渡して `step` を呼びます。どの要求の結果かは `index` で分かります。プログラムは 1 つのスレッドで動くので、`step` の実行中、ほかの要求は待ちます。[サイトの監視](../../examples/site-watch/README.ja.md) は、この方法でサイトを確認します。

リダイレクトをたどるのは、たどる回数の上限 `redirects` が 1 以上のときだけです。

```scala
val page = fetchOf("GET", "https://example.com/old").copy(redirects = 5)
```

- `HttpFetched` の `address` は、最後に応答したアドレスです。`timeout` は、すべての要求を合わせた時間の上限です。
- `Authorization`、`Cookie`、`Proxy-Authorization` は、別のサイトには送りません。ホストかポートが違う場合と、`http` と `https` が変わる場合を、別のサイトとみなします。このことはライブラリの中で証明しています。ほかのヘッダーは送るので、`X-Api-Key` のようなヘッダーに鍵を入れた要求では、リダイレクトをたどらないでください。
- 303 の後と、POST に対する 301 と 302 の後は、本文のない GET を送ります。それ以外では、メソッドと本文を保ちます。
- 上限に達したとき、`https` から `http` に移るとき、行き先のアドレスが使えないときは、リダイレクトの応答がそのまま結果になります。

`httpSendAll` と `httpSendEach` は、同じサイトへの次の要求に、開いている接続を使い回します。要求を 1 つずつ続けて送るときは、`HttpPool` を使います。

```scala
def both(own pool: HttpPool): AppIO[HttpPool] = {
  do {
    val first <- httpUse(pool, fetchOf("GET", "https://example.com/login"))
    val second <- httpUse(first.pool, fetchOf("GET", "https://example.com/items"))
    second match {
      case HttpUsed.Mk(open, fetched) => do {
        printLine(fetched.address)
        pure(open)
      }
    }
  }
}
```

最初に `httpPool(limit)` で作り、最後に `httpPoolClose` で閉じます。`limit` は、開いておく接続の上限です。次の要求を送るのと同時にサーバーが接続を閉じた場合、GET、HEAD、PUT、DELETE、OPTIONS、TRACE は新しい接続で送り直します。POST などのほかの要求は、2 回送ることはありません。その場合のエラーは `closed` で、サーバーが処理を済ませている可能性もあります。これをまれにするため、POST などには、2 秒以内に使われ、サーバーが閉じていない接続だけを使います。

### 利用者とセッション

`Passwords` と `Cookies` には、利用者のいるサーバーに必要な関数があります。[利用者ごとの作業リスト](../../examples/private-tasks/README.ja.md) は、登録、セッション、データベースのそろったプログラムの例です。

```scala
def signIn(own name: String, own password: String, own record: Option[String]): AppIO[HttpTurn[Unit]] = {
  val work = checkWork(password, record)
  val parts = workParts(work)
  httpInParts(parts, (), work, (work: PasswordWork) => workPart(work), (state: Unit) => (done: PasswordWork) =>
    if (!workFits(done)) pure(HttpTurn.Done(textAnswer(state, 401, "text/plain", "The name or the password is wrong")))
    else do {
      // sha256Text(token) を、利用者とセッションの期限と一緒に保存する。
      val token <- newToken
      val cookie = setCookie("session", getOrElse(token, ""), 604800, true)
      pure(HttpTurn.Done(HttpAnswer(state, 303, Pair.Mk("Location", "/") :: (cookie match { case Option.Some(c) => [c] case Option.None => [] }), bytesEmpty)))
    })
}
```

- `newPassword(password)` は、パスワードの代わりに保存する文字列を返します。HMAC-SHA-256 の PBKDF2 を、無作為なソルトで 60 万回繰り返します。計算に約 3 分の 1 秒かかるので、アドレスごとに試せる回数を制限してください。
- `passwordCheck(password, record)` には `Option` を渡します。利用者がいないときは `None` を渡してください。同じ時間をかけて false を返すので、応答の時間から利用者の有無は分かりません。
- この 2 つは、計算を一度に済ませます。サーバーでは、ほかの利用者を待たせないように、上の例のように約 5 ミリ秒ずつに分けてください。照合は `checkWork(password, record)` で始め、結果は `workFits` で得ます。新しいパスワードは `newWork(password)` で始め、保存する文字列は `workRecord` で得ます。
- `newToken` は、推測できない 43 文字を返します。保存するのは `sha256Text` の値だけにしてください。データベースが漏れても、セッションは使われません。
- `setCookie(name, value, seconds, secure)` は、`HttpOnly` と `SameSite=Lax` の付いたヘッダーを返します。`https` のサーバーでは `secure` を true にします。Cookie は `cookieOf(call.message.head, "session")` で読み、`dropCookie` で消します。
- `isForged(call.message.head)` は、変更を起こしうる要求を別のサイトのページがブラウザーに送らせたとき、true になります。その場合は 403 を返してください。判定には `Sec-Fetch-Site` と `Origin` のヘッダーを使います。GET の要求は常に通すので、GET では何も変更しないでください。
- リバースプロキシの後ろでは、誰からの要求でも `call.peer` はプロキシのアドレスになります。`Proxy` の `clientAddress(proxies, call.message.head, call.peer)` は、`X-Forwarded-For` から利用者のアドレスを求めます。`proxies` には、手前にある自分のプロキシの数を渡します。このヘッダーは利用者も送れるので、自分のプロキシが加えた分より前の値は無視します。偽の値が結果を変えないことは `forgedEntriesDoNotMatter` で証明しています。プロキシを通らずにサーバーへ届く経路は、ふさいでおいてください。プロキシが `https` を受け持つ場合も、`secure` は true にします。

[Web](../../stdlib/Web.taut) の関数は、属性の値、ページの題名、ボタンのラベルをエスケープします。本文は `safeText`、`safeP`、`safeH1`、`safeLi` がエスケープします。`Html.Text`、`p`、`h1`、`li` はエスケープしません。

### 失敗しうる処理を続けて書く

データベースの文を実行する処理などの型は `AppIO[Result[E, A]]` です。`attempt` の中では、前の行の値が得られたときだけ次の行に進みます。途中でエラーになるとブロックはそこで終わり、最初のエラーが結果になります。

```scala
def rename(own db: SqliteHandle, id: BigInt, own name: String): AppIO[Result[DbError, String]] = {
  attempt(do {
    val changed <- sqliteQuery(db.clone, "UPDATE item SET name = ? WHERE id = ?", [SqlValue.SqlText(name), SqlValue.SqlInt(id)]).orStop
    if (changed.count == 0) stopWith(dbFailure("no such item"))
    else do {
      val all <- sqliteQuery(db, "SELECT id FROM item", []).orStop
      val now <- currentMillis.always
      yield s"${all.count} items at ${now}"
    }
  })
}
```

- `action.orStop` は、失敗しうる処理の値を取り出します。`Result` にも使えるので、`option.toResult(error).orStop` と書くと、値がないときに止まります。
- `action.always` は、`currentMillis` や `printLine` のように `Result` を返さない処理に使います。
- `stopWith(error)` はエラーで、`yield value` は値でブロックを終えます。
- 1 つのブロックの中では、エラーの型を 1 つにそろえます。エラーの型は `result.mapErr(change)` で変えられます。
- エラーになっても、それまでの処理は取り消されません。まとめて成功か失敗にしたい文は、ブロックごと `sqliteTransaction` か `dbTransaction` に渡します。

### PostgreSQL

`Postgres` は、ほかのライブラリを使わずにサーバーと直接通信します。型を使うために `Sql` もインポートします。

```scala
def rename(own db: Database, id: BigInt, own name: String): AppIO[Unit] = {
  do {
    val changed <- dbQuery(db, "UPDATE item SET name = $1 WHERE id = $2 RETURNING name", [SqlValue.SqlText(name), SqlValue.SqlInt(id)])
    changed match {
      case Result.Ok(table) => printLine(s"${table.count} changed")
      case Result.Err(error) => printError(if (error.code == "23505") "This name is taken" else error.message.clone)
    }
  }
}

def main: AppIO[Unit] = {
  do {
    val opened <- dbOpen(dbConfig("user", "password", "shop"))
    opened match {
      case Result.Ok(db) => do {
        rename(db.clone, 7, "Tea")
        dbClose(db)
      }
      case Result.Err(error) => printError(error.message.clone)
    }
  }
}
```

- `$1` や `$2` の位置に引数の値が入ります。値は文とは別に送られるので、外から来た文字列が文を書き換えることはありません。表や列の名前は `sqlName` で囲みます。
- 整数、`float8`、真偽値、`bytea` には、`SqlValue` に専用の構築子があります。`numeric`、`timestamptz`、`jsonb` などのほかの型は、PostgreSQL の書き方のまま `SqlText` になります。`sqlField(table, row, "name")` は、列の名前で値を取り出します。
- `dbTransaction(db, action)` は、`action` が `Ok` を返せばすべての変更を残し、`Err` を返せばすべて取り消します。
- `dbRunMany(db, sql, rows)` は、1 つの文を多数の行に対して、少ない往復で実行します。`dbRun` は、引数のない文をまとめて実行します。
- `error.code` は [SQLSTATE](https://www.postgresql.org/docs/current/errcodes-appendix.html) です。空のときは接続の失敗で、その接続は閉じています。時間切れの後も同じです。
- `dbConfigOf` は、`postgres://user:password@host:5432/shop?sslmode=require` のようなアドレスを読みます。
- アドレスに `sslmode=require` を付けるか、`DbConfig` に `DbTls.SystemTls` を指定すると、接続を [TLS](EFFECTS.md#tls) で暗号化します。証明書がそのホストのものかどうかを必ず確かめるので、ほかのプログラムの `verify-full` と同じ動作です。`DbTls.PrivateTls(pem)` は、PEM 形式の文字列に入れた証明書だけを信頼します。クラウドの事業者が配る証明書などに使います。

TLS を使わないと、通信の途中でデータを読まれるおそれがあります。同じコンピューターか、閉じたネットワークの中だけで使ってください。その場合、パスワードの確認には SCRAM-SHA-256 が必要です。PostgreSQL 14 以降では、これが標準の設定です。パスワードを使うログインには 0.1 秒ほどかかります。推測を難しくするために、ハッシュを何度も計算するからです。結果は全体をメモリに読み込みます。`COPY` と `LISTEN` は扱えません。

### SQLite

`Sqlite` は、サーバーを使わずに、ファイルにデータベースを置きます。[C のライブラリを呼び出す](C_FUNCTIONS.md)ので、SQLite のインストールが必要です。`tautic run` と JAR にはライブラリが、LLVM 出力には `libsqlite3-dev` などの開発用ファイルが要ります。型を使うために `Sql` もインポートします。

```scala
def note(own db: SqliteHandle, own text: String): AppIO[Unit] = {
  do {
    sqliteQuery(db.clone, "INSERT INTO note (text) VALUES (?)", [SqlValue.SqlText(text)])
    val found <- sqliteQuery(db, "SELECT text FROM note ORDER BY id", [])
    printLine(found match {
      case Result.Ok(table) => s"${table.count} notes"
      case Result.Err(error) => error.message.clone
    })
  }
}

def main: AppIO[Unit] = {
  do {
    val opened <- sqliteOpen("notes.db")
    opened match {
      case Result.Ok(db) => do {
        sqliteRun(db.clone, "CREATE TABLE IF NOT EXISTS note (id INTEGER PRIMARY KEY, text TEXT NOT NULL)")
        note(db.clone, "Buy tea")
        sqliteClose(db)
      }
      case Result.Err(error) => printError(error.message.clone)
    }
  }
}
```

- `?` の位置に、引数の値が順に入ります。`?1` は 1 番目の引数です。パスを `":memory:"` にすると、終了時に消えるデータベースになります。
- 型と `sqlField` は [PostgreSQL](#postgresql) と同じです。SQLite には真偽値がないので、`SqlBool` は 0 か 1 として保存し、読むと `SqlInt` になります。整数は 64 ビットで、それより大きい値はエラーになります。
- `sqliteTransaction(db, action)` は、`action` が `Ok` を返せばすべての変更を残し、`Err` を返せばすべて取り消します。`sqliteRunMany(db, sql, rows)` は、1 つの文を多数の行に対して実行し、1 つでも失敗すればすべて取り消します。
- `sqliteQuery` に渡せる文は 1 つです。`sqliteRun` は、引数のない文をまとめて実行します。
- `error.code` は [SQLite の番号](https://www.sqlite.org/rescode.html)です。たとえば `"2067"` は、値の重複を表します。データベースを閉じた後や、ライブラリがないときは空です。
- 外部キーを検査します。SQLite の標準の設定では検査しません。ほかのプログラムが書き込んでいる間は、最大 5 秒待ちます。
- `tautic test` は、専用のデータベースでプログラムを動かし、その行を確かめます。[入出力のテスト](TOOLING.md#入出力のテスト開発版)を参照してください。証明の中では SQL 文を実行できないので、判断はデータベースを使わない関数に分けます。

### 配列と辞書

`Array` と `Dict` はリストを使って定義してあり、証明ではこの定義を使います。[LLVM 出力](NATIVE_AND_MODEL_CHECKING.md)では、配列は連続したメモリ、辞書はハッシュ表になり、どちらもその場で書き換えます。古い値をほかから見られないことは、[所有権の検査](OWNERSHIP.md)が保証します。JAR では、プログラムが古い値を使い続けることもあるので、どちらも木になります。変更のときは小さな部分だけを写し、残りは共有します。`tautic run`、C 出力、WebAssembly はリストのまま動きます。これらの実装が一致することは、証明ではなく試験で確かめています。

```scala
partial def count(words: List[String], seen: Dict[BigInt]): Dict[BigInt] = {
  words match {
    case [] => seen
    case word :: rest => count(rest, dictUpdate(seen, word, 1z, (n: BigInt) => n + 1))
  }
}
```

- `arrayGet` と `dictGet` は複製を返します。LLVM 出力では、要素を読むだけなら複製しません。`arrayUpdate` と `dictUpdate` は、複製せずに値を変えます。
- `dictAlter(d, key, change)` は、キーを加えることも消すこともでき、結果も返します。`change` は古い値か None を受け取り、新しい値か None と、結果の組を返します。`dictTake` は値を取り除いて返します。
- `arrayFold` と `dictFold` は、元の配列や辞書を残したまま、すべての要素をたどります。呼び出しの中に書いた関数なら、LLVM 出力が複製するのは、要素のうち関数が残す部分だけです。
- `arraySort(a, (x: A, y: A) => ...)` には、`x` が `y` より前に来るかを返す関数を渡します。順序が同じ要素は、元の順のままです。
- `tautic run`、C 出力、WebAssembly では、1 回の操作に大きさに比例する時間がかかります。
- [Bytes](../../stdlib/Bytes.taut) も定義はリストですが、LLVM 出力と JAR では連続したメモリに置きます。
- LLVM 出力では、これらの型の構築子やフィールドを直接使うコードはエラーになります。

## 浮動小数点数

`import Float.*` を書くと、型 `Float64`、`1.5` や `2.0e-7` のようなリテラル、演算子 `+ - * / == != < <= > >=` が使えます。

```scala
import Float.*

def distance(x: Float64, y: Float64): Float64 = { floatSqrt(x * x + y * y) }
def half(n: BigInt): Float64 = { floatOf(n) / 2.0 }
```

- 結果は C、Java、Go、Python と同じです。IEEE 754 の binary64 で、最も近い数に丸めます。`0.1 + 0.2` は `0.30000000000000004` です。金額には [Decimal](../../stdlib/Decimal.taut) を使ってください。
- 演算は整数の上の普通の定義なので、証明の中でも計算できます。例: `property p: 0.5 + 0.25 === 0.75 = by { refl }`。LLVM 出力だけは、代わりに CPU の命令を使います。テストで両方を Java と比べています。ほかのバックエンドは定義をそのまま実行するので、ずっと遅くなります。
- `Float64` と `BigInt` は混ぜられません。整数は `floatOf(n)` で変換します。`floatFloor`、`floatCeiling`、`floatTruncate` は、NaN と無限大に None を返します。
- `floatText` は、`parseFloat` で同じ数に戻る最も短い文字列を書きます。`floatFixed(x, 2)` は小数点の後に 2 桁を書きます。
- ほかの言語と同じく、`NaN == NaN` は偽、`0.0 == -0.0` は真です。命題の `===` は値そのものを比べるので、NaN どうしでも成り立ちます。
- `sin`、`exp`、`log` はありません。C のライブラリによって結果が違うので、ネイティブコードの計算結果を定義で約束できないためです。

## 入力サイズと実行方法

従来の `Csv` は単純な区切り専用。`CsvTable`、`Json`、`Config` と、`Web` の問い合わせ文字列とフォームは、メモリに収まるどんな大きさの文字列も読める。`parseCsvBounded(n, s)` は 64 文字ずつ `n` 回まで読み、未処理の文字が残ればエラーを返す。`parseConfigBounded` と `parseQueryStringBounded` は区切りの個数を制限する。

`tautic run` はプログラムを解釈実行し、評価の上限で止まる。単一店舗 5,000 行のテストでは上限に達し、JVM 版は完走した。大きな入力には `--backend llvm` か `--backend jvm` でコンパイルする。
