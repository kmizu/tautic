# キーと値のサーバー

文字列、リスト、表に名前を付けて、メモリとファイルに保存するサーバーです。Redis と同じプロトコルを使うので、Redis のクライアントからそのまま使えます。

```bash
tautic compile examples/key-value-server -o key-value-server
./key-value-server values.log 6379
```

```bash
redis-cli SET greeting hello EX 60
redis-cli RPUSH queue first second
redis-cli LRANGE queue 0 -1
```

[インストーラー](../../docs/ja/GETTING_STARTED.md)で入れた場合、このフォルダーの写しが `~/.tautic/versions/<バージョン>/examples/key-value-server` にあります。`tautic compile` には clang が必要で、`tautic toolchain install` でダウンロードできます。`tautic run examples/key-value-server -- values.log 6379` なら、コンパイラなしでサーバーを起動できます。

サーバーが受け付けるのは、同じコンピューターからの接続だけです。パスワードはありません。

## 命令

| 対象 | 命令 |
| --- | --- |
| 文字列と数 | `GET`、`SET`(`EX`、`PX`、`PXAT`、`NX`、`XX` も可)、`MGET`、`MSET`、`APPEND`、`INCR`、`DECR`、`INCRBY` |
| リスト | `LPUSH`、`RPUSH`、`LPOP`、`RPOP`、`LLEN`、`LRANGE` |
| 表 | `HSET`、`HGET`、`HGETALL` |
| 期限 | `EXPIRE`、`PEXPIREAT`、`TTL`、`PTTL` |
| 全体 | `DEL`、`EXISTS`、`DBSIZE`、`FLUSHALL`、`PING` |

## データの残し方

サーバーは、変更をログに書いてから返事をします。強制終了しても、クライアントが完了の返事を受け取った変更は失われません。また 1 秒ごとに、ログがディスクに届くまで待ちます。コンピューターごと止まった場合に失うのは、最後の 1 秒ほどの変更だけです。

起動すると、ログの命令を順に実行し、同じ結果になる短いログを作って、古いログと一度に置き換えます。異常終了でログの末尾に残った書きかけの命令は無視します。

## ファイル

| ファイル | 役割 |
| --- | --- |
| [Protocol.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Protocol.taut) | 命令を読み、返事を書く |
| [Store.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Store.taut) | 命令、期限、ログの内容。入出力はしない |
| [Main.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.taut) | 接続、ファイル、起動 |

[試験](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/test/scala/tautic/backend/KeyValueSuite.scala)は、本物の接続でプログラムを動かし、強制終了してから起動し直します。

## 制限

- 値とフィールドの名前は UTF-8 だけです。値には任意のバイト列を使えます。
- データはすべてメモリに収まる必要があります。ログが短くなるのは起動したときだけです。
- 整数に上限はありません。Redis では 64 ビットまでです。
