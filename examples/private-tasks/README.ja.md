# 利用者ごとの作業リスト

利用者がそれぞれ、ほかの人には見えない作業リストを持つ Web サービスです。登録、セッション、フォーム、SQLite のデータベースがあります。ページは JavaScript を使いません。

```bash
tautic compile examples/private-tasks -o private-tasks
./private-tasks tasks.db 8000
```

<http://127.0.0.1:8000/> を開いて登録します。サーバーが受け付けるのは、同じコンピューターからの接続だけです。証明書と秘密鍵の PEM ファイルを渡すと、`https` を使います。

```bash
./private-tasks tasks.db 8443 fullchain.pem privkey.pem
```

証明書を持つリバースプロキシを同じコンピューターで動かし、その後ろで使うときは、`proxy` を付けます。

```bash
./private-tasks tasks.db 8000 proxy
```

プロキシには、ホスト名をそのまま渡し、利用者のアドレスを加える設定が必要です。nginx の例です。

```nginx
location / {
    proxy_pass http://127.0.0.1:8000;
    proxy_set_header Host $http_host;
    proxy_set_header X-Forwarded-For $proxy_add_x_forwarded_for;
}
```

SQLite 3.35 以降のインストールが必要です。コンパイルには、`libsqlite3-dev` などの開発用のファイルも必要です。

## 証明していること

要求が何をしてよいかは、データベースに触れる前に [Rules.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Rules.taut) が決めます。どのような要求でも、次のことが成り立ちます。

- `strangersReachNoTask`: セッションのない要求は、作業を読むことも変えることもできない。
- `usersActForThemselves`: セッションのある要求は、そのセッションの持ち主としてだけ動く。
- `forgedRequestsAreRefused`: 誰がログインしていても、別のサイトのページからは何もできない。

作業を扱う SQL 文は、すべて [Store.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Store.taut) にあります。`ownerIsTheUser` と `statementsStayWithOwner` は、どの文も最初のパラメーターが利用者で、対象をその持ち主の作業に限っていることを示します。

`tautic check` がこれらの証明を公理なしで検査します。SQLite、ブラウザー、Cookie から利用者を求める部分は、証明の対象外です。`tautic test examples/private-tasks` は [Main.test.json](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.test.json) のケースを動かし、2 人の利用者が互いの作業を変えようとする場合も試します。もう 1 つのテストでは、本物の接続を使い、再起動と `https` も確かめます。

## 利用者を守る仕組み

- データベースには、パスワードの代わりに、無作為なソルトを使った PBKDF2 の鍵を保存します。セッションのトークンも、要約値だけを保存します。セッションは、1 週間たつかログアウトすると終わります。
- 1 つのアドレスからのログインと登録は、15 分に合わせて 10 回までです。存在しない名前でも、間違ったパスワードと同じ時間がかかります。プロキシの後ろでは、プロキシが加えたアドレスだけを数えるので、偽のヘッダーを送っても試せる回数は増えません。
- スクリプトは Cookie を読めません。利用者の文字列はエスケープし、`Content-Security-Policy` ヘッダーですべてのスクリプトを禁止します。

## ファイル

| ファイル | 役割 |
| --- | --- |
| [Rules.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Rules.taut) | 誰が何をしてよいかの規則と証明 |
| [Tries.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Tries.taut) | パスワードを試せる回数の制限 |
| [Store.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Store.taut) | SQLite |
| [Pages.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Pages.taut) | HTML |
| [Main.taut](https://github.com/tautic-lang/tautic/blob/0e6dba4891c230465b379fbc32d4699cf4018707/src/Main.taut) | 要求、セッション、起動 |

## 制限

- パスワードの変更と再設定はできません。
- サーバーが使う CPU コアは 1 つです。パスワードは約 5 ミリ秒ずつに分けて確かめ、その合間にほかの利用者に応答します。ただし、3 人を同時に確かめると、1 人ずつ順に確かめるのと同じだけ時間がかかります。
- 試した回数はメモリに置くので、再起動すると 0 に戻ります。
