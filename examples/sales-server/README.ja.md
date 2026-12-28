# 売上サーバー

売上を集計する小さなサーバーです。CSV を取り込んでファイルに保存し、集計を HTTP で JSON として返します。

```bash
tautic compile examples/sales-server -o sales-server
./sales-server sales.csv 8000
```

`sales.csv` がなければ作ります。接続できるのは同じコンピューターのプログラムだけです。

```bash
curl --data-binary @december.csv http://127.0.0.1:8000/sales
curl 'http://127.0.0.1:8000/totals?since=2026-12-01&until=2026-12-31'
```

```json
{"total":"0.70","shops":[{"shop":"Kyoto","total":"1.20"},{"shop":"Osaka","total":"-0.50"}]}
```

取り込む CSV には `date`、`shop`、`amount` の列が必要です。順序は問いません。1 行でも誤りがあれば全体を取り込まず、誤りのある行を返します。`since` と `until` の日は期間に含まれ、どちらも省略できます。

## 証明していること

[Ledger.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Ledger.taut) の `totalsAreComplete` は、どの売上のリストと期間についても次のことを示します。

> 店ごとの合計を足すと、期間内の売上の合計とちょうど一致する。

つまり、リストから答えを作る間に売上が漏れたり二重に数えられたりしません。`tautic check` がこの証明を公理なしで検査します。CSV の読み取り、ファイル、HTTP は証明の対象外です。これらは 2 つのテストで確かめています。`tautic test examples/sales-server` は、[Main.test.json](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.test.json) の要求をシミュレーションの中のサーバーに送ります。Tautic 本体のテストは、実際のサーバーで売上を取り込み、起動し直します。

## ファイル

| ファイル | 役割 |
| --- | --- |
| [Ledger.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Ledger.taut) | 売上、合計、証明 |
| [Import.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Import.taut) | CSV |
| [Api.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Api.taut) | 要求ごとの答え（入出力なし） |
| [Main.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.taut) | ファイル、通信、起動 |

## 制限

- すべての売上をメモリーに置き、集計のたびに全件を読みます。
- 売上はファイルに書いてから応答します。ディスクへの書き込みの完了までは待たないので、停電で最新の売上を失うことがあります。
- ログインの仕組みはありません。ほかのコンピューターから使うときは、前にプロキシを置いてください。
