# サイトの監視

Web サイトを定期的に確認し、結果を SQLite に記録して、変化を Webhook に知らせます。

```bash
tautic compile examples/site-watch -o site-watch
./site-watch settings.json watch
```

設定は JSON で書きます。必須なのは `database` と `sites` だけで、サイトごとに名前とアドレスを指定します。

```json
{
  "database": "watch.db",
  "every": "1m",
  "timeout": "10s",
  "failures": 2,
  "together": 10,
  "webhook": "https://chat.example.com/hooks/42",
  "sites": [
    {"name": "home", "url": "https://example.com/", "contains": "Example"},
    {"name": "old page", "url": "https://example.com/old", "status": 404}
  ]
}
```

応答のステータスが `status`（省略すると 200）で、本文に `contains` の文字列があれば正常とみなします。`failures` 回（省略すると 2 回）続けて失敗すると、停止とみなします。`together` 個（省略すると 10 個）までのサイトを同時に確認するので、遅いサイトがほかのサイトを待たせません。停止したときと復旧したときに、Webhook へ次の通知を送ります。

```json
{"site":"home","state":"down","at":"2026-12-27T00:43:38.254Z","detail":"status 500"}
```

環境変数 `SITE_WATCH_SECRET` を設定すると、通知の本文の HMAC-SHA256 を `X-Signature` ヘッダーに付けます。受け取る側は、これで本物の通知かどうかを確かめられます。

`./site-watch settings.json once` は、すべてのサイトを 1 回だけ確認します。cron などから使えます。`report` は直近 24 時間の結果を表示します。

```
home: 99.93% of 1440 checks good, 84 ms on average, now up
```

SQLite のインストールが必要です。コンパイルには、`libsqlite3-dev` などの開発用のファイルも必要です。

## 証明していること

通知を送るかどうかは [Alarm.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Alarm.taut) が決めます。成功と失敗がどのような順で続いても、次のことが成り立ちます。

- `noticesTellTheState`: 直前と同じ通知を繰り返さず、最後の通知は必ず今の状態を表す。
- `failuresAreCounted` と `downNeedsFailures`: 停止の通知を送るのは、`failures` 回以上続けて失敗したときだけ。

`tautic check` がこれらの証明を公理なしで検査します。通信とデータベースは証明の対象外です。`tautic test examples/site-watch` は、[Main.test.json](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.test.json) のケースを、シミュレーションの通信と一時的なデータベースで動かします。もう 1 つのテストでは、本物のサーバーを使います。このテストでは、受け取る側がしばらく通知を拒否し、確認のたびにプログラムを起動し直します。

## 通知を失わない仕組み

確認の結果、サイトの新しい状態、通知を、1 つのトランザクションで保存します。通知は、受け取る側が 200 から 299 のステータスを返すまでデータベースに残り、発生した順に届きます。応答を受け取ってから記録するまでの間にプログラムが止まると、その通知は 2 回届きます。

## ファイル

| ファイル | 役割 |
| --- | --- |
| [Alarm.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Alarm.taut) | 通知を送る条件と証明 |
| [Settings.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Settings.taut) | 設定の読み取りと検査 |
| [Store.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Store.taut) | SQLite |
| [Main.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.taut) | 要求、通知、コマンド |

## 制限

- リダイレクトはたどりません。その応答のステータスは 301 などになります。
- 古い記録は削除しません。
