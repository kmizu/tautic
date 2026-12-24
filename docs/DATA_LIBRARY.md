# Standard library for data processing

[SalesReport](../examples/SalesReport.taut) reads a config file and CSV, then totals sales per shop from the specified date inclusive. Use negative amounts for refunds. Columns may appear in any order. The program validates even excluded rows and prints input errors to stdout.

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

[StockCheck](../examples/StockCheck.taut) reads a single JSON line on stdin and returns out-of-stock SKUs. A missing quantity on the second item produces an error at `/items/1/stock`.

```sh
tautic test examples/StockCheck.taut --strict --total
echo '{"items":[{"sku":"A","stock":0}]}' | tautic run examples/StockCheck.taut
```

## Modules

Import only what you need, for example `import Calendar.*`.

| Module | Selected functions | Behavior |
|---|---|---|
| [Sequence](../stdlib/Sequence.taut) | `listTake`, `listDrop`, `listAt`, `listFind`, `listAny`, `listAll`, `listCount`, `listChoose`, `listFlatMap`, `listZip`, `reversed` | Lists use zero-based indices. Negative indices return None. Zip stops at the shorter input. |
| [Sequence](../stdlib/Sequence.taut) | `listTraverse`, `listFoldResult` | Stop at the first error. Fold combines validation and aggregation without a list of intermediate values. |
| [Rc](../stdlib/Rc.taut) | `share`, `Rc` | A shared immutable value for [ownership checking](OWNERSHIP.md). Everywhere else it is a record with one field. |
| [Aggregate](../stdlib/Aggregate.taut) | `summarize`, `combineSummary`, `sumByKey`, `frequencies`, `distinctStrings`, `groupByKey`, `mapIncrement` | Empty summaries return None. Grouping preserves input order. String maps use linear lookup, best for few distinct keys. |
| [Decimal](../stdlib/Decimal.taut) | `parseDecimal2`, `formatDecimal2`, `decimalAdd`, `decimalSubtract`, `decimalScale` | Signed decimal with 0–2 fractional digits stored in hundredths as BigInt. Rejects whitespace, exponents and excess precision. No rounding. |
| [Calendar](../stdlib/Calendar.taut) | `parseDate`, `checkedDate`, `validDate`, `formatDate`, `daysBetween`, `nextDay`, `isoWeekday` | Gregorian YYYY-MM-DD, years 0001–9999. Use validated dates for arithmetic and formatting. Monday is 1. Day differences are signed. |
| [Config](../stdlib/Config.taut) | `parseConfig`, `configRequired`, `configInteger`, `configBool` | Trim keys and values. Split on the first =. Skip blank lines and whole-line # comments. Duplicate keys fail. Only true and false are booleans. Default limit 128 line breaks. |
| [CsvTable](../stdlib/CsvTable.taut) | `parseCsv`, `parseCsvBounded`, `renderCsv` | Commas, escaped double quotes, quoted line breaks, CR/LF/CRLF and empty cells. Always quotes output. Use at least one field per row. |
| [Records](../stdlib/Records.taut) | `parseRecords`, `recordsFromRows`, `column`, `columnOr`, `requiredColumn` | Exact header names. Empty or duplicate names and uneven row widths fail. Record 1 is the header even when cells span lines. |
| [JsonDecode](../stdlib/JsonDecode.taut) | `decodeDocument`, `decodeField`, `decodeArray`, `decodeNullable`, `decodeString`, `decodeBool`, `decodeInteger` | Uses the existing bounded Json parser with integer numbers. Rejects duplicates for requested keys. Missing fields differ from explicit null. Reports JSON Pointer paths. |

## Input size and execution

Legacy `Csv` handles simple delimiters. `CsvTable` reads a document into memory and scans up to 128 windows of 2,048 characters each by default, consuming a boundary CRLF together. `parseCsvBounded(n, s)` specifies a budget in blocks of 64 characters. Unconsumed input is an error. Evaluation and recursion limits still apply within this budget. In the single-shop 5,000-row test the interpreter reached its evaluation limit and the JVM build completed. Prefer the JAR for larger inputs.
