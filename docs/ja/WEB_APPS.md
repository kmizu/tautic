# 検証済み Web アプリ開発と時相論理（`Web.taut` / `Temporal.taut` / `serve-web`）

Tautic では、**状態を持つ HTTP Web アプリ（HTML UI + JSON API）**を書き、外部依存ゼロの HTTP サーバ（`tautic serve-web`）でそのまま起動しつつ、**全セッションに対する安全性不変条件（$\square P$）、500 エラー不在証明（$\square \text{No5xx}$）、アクセス制御、線形時相論理（LTL: $P \;\mathcal{U}\; Q$, $\lozenge Q$）**を **公理 0・0 バイト証明消去** で形式検証できます。

---

## 1. 状態遷移システムとしての Web アプリ（`WebApp[S]`）

[stdlib/Web.taut](https://github.com/kmizu/tautic/blob/main/stdlib/Web.taut) では、Web アプリを純粋な全関数状態遷移系として定義します。

```scala
case class StepOut[State](state: State, response: HttpResponse)

case class WebApp[State](
  init: State,
  handle: State => HttpRequest => StepOut[State]
)
```

ルーティングは **`String` リテラルによる `match`（`case _` 網羅性検査付き）** で簡潔に記述できます。

```scala
req.path match {
  case "/api/reserve" => doReserve(s)
  case "/api/pay"     => doPay(s)
  case "/api/ship"    => doShip(s)
  case "/api/cancel"  => doCancel(s)
  case "/api/refund"  => doRefund(s)
  case _              => StepOut[ShopState](s, notFound("Route not found"))
}
```

この設計により、同じコードをそのまま 3 用途に使えます。
1. **`tautic serve-web`**: 実 HTTP サーバとして起動（`GET` / `POST` / `PUT` / `DELETE`、HTML / JSON 応答、同期的な状態更新）
2. **`stdlib/Temporal.taut`**: 任意の HTTP リクエスト列 `reqs: List[HttpRequest]` に対する状態トレース `runTrace` と応答列 `runResponses` を公理 0 で検証
3. **5 言語コード抽出**: 時相論理の証明を 0 バイト消去して Scala 3 / TypeScript / JavaScript / Haskell / OCaml へ出力

---

## 2. 線形時相論理（LTL）と全トレース安全性（`stdlib/Temporal.taut`）

[stdlib/Temporal.taut](https://github.com/kmizu/tautic/blob/main/stdlib/Temporal.taut) は公理 0 の LTL 演算子を提供します。

| 演算子 | LTL | 意味 |
| --- | --- | --- |
| `Always[S](P, trace)` | $\square P$ | **安全性（Safety）**: トレース上の**すべての状態**で `P(s)` が成り立つ |
| `Eventually[S](P, trace)` | $\lozenge P$ | **活性（Liveness）**: トレース上の**いずれかの状態**で `P(s)` が成り立つ |
| `Until[S](P, Q, trace)` | $P \;\mathcal{U}\; Q$ | **プロトコル順序**: `Q(s)` が成り立つ**まで**常に `P(s)` が成り立つ |
| `Next[S](P, trace)` | $\bigcirc P$ | **次状態**: 直後の状態で `P(s)` が成り立つ |

さらに、すべての `WebApp[S]` に使える 2 つの帰納的メタ性質を備えています。
- **`safetyAlways`**: 初期状態の正当性 `Inv(app.init)` と 1 ステップ保存性 `Inv(s) => Inv(handle(s, req).state)` を証明するだけで、**任意の長さ・任意のリクエスト列 `reqs` に対して `Always(Inv, runTrace(...))` が自動的に成立**します。
- **`responseSafety`**: 任意のセッション・任意の HTTP リクエストに対して **絶対に 5xx エラーを返さない（`200 <= status <= 499`）** といった応答安全性を全セッション一括で証明できます。

---

## 3. 検証済み Web アプリを実 HTTP サーバで起動する（`tautic serve-web`）

認証付きタスクボードのサンプル [examples/VerifiedWebApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedWebApp.taut) を起動します。

```bash
./bin/tautic serve-web examples/VerifiedWebApp.taut --port 8080 --strict
```

ブラウザで `http://localhost:8080/` を開くか、`curl` で API を叩いて動作を確認できます。

```bash
curl http://localhost:8080/api/state
curl -X POST http://localhost:8080/api/tasks -d "Unauthorized"   # -> 401
curl -X POST http://localhost:8080/api/login                      # -> 200
curl -X POST http://localhost:8080/api/tasks -d "Ship Tautic Web" # -> 201
```

Tautic なしで動くサーバーを作るには、同じ `handle` 関数を [HttpServer](DATA_LIBRARY.md#http-のサーバーとクライアント) で使います。利用者とデータベースのあるサーバーについては、[利用者とセッション](DATA_LIBRARY.md#利用者とセッション)を参照してください。

---

## 4. 実務業務ロジック保証済み Web アプリ集（すべてブラウザでそのまま起動可能！）

以下の業務 Web アプリは HTML フォーム、JSON API、公理なしの業務ロジック証明を備えています。

1. **EC 注文・在庫・決済・返金（[examples/VerifiedEcommerceApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedEcommerceApp.taut)）**
   - 売り越し禁止（`stock + reserved + shipped === 10`）、お金の保存則（`customerWallet + storeRevenue === 10_000`）、未決済出荷禁止・二重返金禁止・5xx 不在を全セッションに対して公理 0 で証明。
   - 起動: `./bin/tautic serve-web examples/VerifiedEcommerceApp.taut --port 8080 --strict`
2. **複式簿記・送金エスクロー（[examples/VerifiedEscrowApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedEscrowApp.taut)）**
   - 貸借一致（`balA + balB + escrow === 100_000`）、1 日送金上限（`<= 50_000`）、二重確定禁止・5xx 不在を全セッションに対して公理 0 で証明。
   - 起動: `./bin/tautic serve-web examples/VerifiedEscrowApp.taut --port 8081 --strict`
3. **チケット・座席予約＆キャンセル返金（[examples/VerifiedBookingApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedBookingApp.taut)）**
   - 座席数と資金の保存、満席時の新規仮予約の拒否、再送時の応答、予約 ID ごとの課金・返金回数を証明。[再送例と配布手順](#予約の再送を試す)
   - 起動: `./bin/tautic serve-web examples/VerifiedBookingApp.taut --port 8082 --strict`
4. **フルスタック・タスク管理＆JSON REST API（[examples/VerifiedTaskTrackerApp.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedTaskTrackerApp.taut)）**
   - URL クエリ絞り込み（`GET /api/tasks?status=open`）、URL デコード付き HTML フォーム投稿（`POST /tasks` ＋ `303 redirectTo("/")`）、`jsonParse` による JSON POST（`POST /api/tasks`）、`match` ガードによる動的パスルーティング（`POST /api/tasks/<id>/complete`）、XSS エスケープ済み HTML（`safeLi` / `htmlEscape`）を備え、`Always` 不変条件（`openCount + doneCount === totalCount <= nextId`）と XSS エスケープを公理 0 で証明。
   - 起動: `./bin/tautic serve-web examples/VerifiedTaskTrackerApp.taut --port 8083 --strict`

## 予約の再送を試す

一回の CLI 起動が一つのセッションです。引数は `操作:予約ID:リクエストID` の順に並べます。予約 1 と 2 を仮予約し、予約 1 の確定を二回送ります。取り消した後に、同じ確定をもう一度送ります。

```powershell
.\bin\tautic.cmd check examples/VerifiedBookingApp.taut --strict --total
$commands = 'hold:1:1','hold:2:2','confirm:1:3','confirm:1:3','cancel:1:4','confirm:1:3','snapshot'
.\bin\tautic.cmd run examples/VerifiedBookingApp.taut --strict -- @commands
.\bin\tautic.cmd compile examples/VerifiedBookingApp.taut --backend native --strict -o target/booking
.\target\booking.exe @commands
.\bin\tautic.cmd compile examples/VerifiedBookingApp.taut --backend jvm --strict -o target/booking.jar
java -jar target/booking.jar @commands
```

各操作の出力は HTTP ステータス、応答本文、現在の集計と今回のイベントの 3 列で、タブ区切りです。最後の `snapshot` は集計、全予約の更新履歴、記録済み応答を含む JSON を 1 行出力します。同じ予約 ID の更新は新しいものが先頭です。ビルドした実行ファイルは単体で、JAR は Java 25 のある環境で起動できます。[コンパイラの準備](NATIVE_AND_MODEL_CHECKING.md)

| 操作 | ステータス | 応答に含む残高 | 現在の残高 | 今回のイベント |
| --- | ---: | ---: | ---: | --- |
| 予約 1 の初回確定 | 201 | 95,000 | 95,000 | `charge` |
| 確定を再送 | 201 | 95,000 | 95,000 | `none` |
| 予約 1 の取消 | 200 | 99,000 | 99,000 | `refund` |
| 古い確定を再送 | 201 | 95,000 | 99,000 | `none` |

Web 版は同じ `bookingStep` を使います。次のコマンドで起動し、[予約フォーム](http://127.0.0.1:8082/) を開くか、別のターミナルから HTTP リクエストを送ります。

```powershell
.\bin\tautic.cmd serve-web examples/VerifiedBookingApp.taut --port 8082 --strict
```

```powershell
curl.exe -i -d 'booking=1&request=1' http://127.0.0.1:8082/api/hold
curl.exe -i -d 'booking=2&request=2' http://127.0.0.1:8082/api/hold
curl.exe -i -d 'booking=1&request=3' http://127.0.0.1:8082/api/confirm
curl.exe -i -d 'booking=1&request=3' http://127.0.0.1:8082/api/confirm
curl.exe -i -d 'booking=1&request=4' http://127.0.0.1:8082/api/cancel
curl.exe -i -d 'booking=1&request=3' http://127.0.0.1:8082/api/confirm
curl.exe http://127.0.0.1:8082/api/state
curl.exe http://127.0.0.1:8082/api/snapshot
```

- `POST /api/hold`、`/api/confirm`、`/api/release`、`/api/cancel` の本文はこの順序で `booking=1&request=3` とします。両 ID は先頭にゼロのない正の十進整数です。本文なしの従来の POST や不正な ID は 400 になり、応答記録を作りません。
- 仮予約を解放または取り消したら、新しい予約には別の予約 ID を使います。正しく読めた要求は、満席などの拒否も含めて初回の結果を記録します。リクエスト ID はセッション全体で一意です。別の操作や別の予約に流用すると 409 になります。
- `GET /api/state` は直前の操作に伴うイベントと現在の集計を返します。繰り返し読み取ってもイベントは発行されません。`GET /api/snapshot` は全履歴を含むローカル検査用です。64 ビットを超える ID を扱うクライアントでは JSON の数値を任意精度で読み取ります。

### 何を検証しているか

| 対象 | 検証内容 |
| --- | --- |
| [予約と再送](../../examples/BookingReplay.taut) | `retryAfter` と `conflictAfter` は初回から任意の有限操作列を挟んだ後の応答、セッション全体の不変性、追加イベントの不在を示します。 |
| [座席と資金](../../examples/BookingAccounting.taut) | `allCommandsPreserveTotals` は全項目の非負性、座席数 50 と資金 100,000 の保存を示します。 |
| [課金と返金](../../examples/BookingPayments.taut) | `paymentsAtMostOnce` は任意の有限操作列と予約 ID について `0 ≤ 返金回数 ≤ 課金回数 ≤ 1` を示します。`stepSettled` は課金 5,000、返金 4,000 と各操作の残高変化を結び付けます。 |
| [HTTP](../../examples/VerifiedBookingApp.taut) | `allHttpStatesValid` と `neverReturns5xx` は純粋なハンドラの全状態の不変条件と応答範囲を示します。ネットワーク障害やホストの例外はモデル外です。 |
| [実行照合](../../src/test/scala/tautic/backend/BookingParitySuite.scala) | `sbt "testOnly tautic.backend.BookingParitySuite"` で 70 操作の応答・イベント・最終履歴を比較します。再送処理を意図的に外した版が証明に失敗することも検査します。 |

対象は単一プロセスでの逐次処理です。外部決済、再起動後の復旧、複数プロセス間の重複排除は対象外です。各予約の最新状態を数え直した結果と集計値の一致は、今後証明する性質です。履歴はすべてメモリに残り、検索時間は履歴長に比例します。
