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
