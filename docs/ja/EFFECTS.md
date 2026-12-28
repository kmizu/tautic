# 副作用の型と権限

`Eff[Console, String]` は、コンソールを使って文字列を返す処理の型。返り値の型から効果行を推論できるので、処理の中では `readLine()` と書ける。

```tautic
import Effect.*

def main: Eff[Console, String] = {
  do {
    name <- readLine()
    if (name == "") yield "empty"
    val message = "Hello " + name
    printLine(message)
    yield message
  }
}
```

[QuickEffects](../../examples/QuickEffects.taut) では、入力が空なら出力が発生しないことも検証している。[構文ガイド](QUICK_SYNTAX.md)には並行処理と可変配列の例もある。

---

## 1. 効果行と従来の加算表記

| 構文 | 展開される型 | 意味 |
| --- | --- | --- |
| `String` | `String` | 純粋計算（副作用なし） |
| `Unit + ()!` | `Eff[Pure, Unit]` | `Eff` 内の純粋計算 |
| `Unit + Console!` | `Eff[Console, Unit]` | `Console`（`printLine`, `print`, `readLine`）のみ許可 |
| `Unit + (Console, FileSys)!` | `Eff[EffAdd[Console, FileSys], Unit]` | `Console` と `FileSys` を許可 |
| `String + (Console, FileSys, Args, Fail)!` | `Eff[EffAdd[Console, ...], String]` | CLI・ファイル・失敗エフェクトを合成 |

---

## 2. 最小権限のコンパイル時保証

各エフェクト操作は `requires (HasEff[Cap](E))` を持ち、エラボレータが自動で証拠を合成します。宣言されていないエフェクトを呼ぶと **コンパイル時に `E066` で拒否** されます。

```scala
import Prelude.*
import Effect.*

// 型によって FileSys や Fail を使わないことが保証される
def logBanner(title: String): Eff[Console, Unit] = {
  printLine[Console]("=== " + title + " ===")
}

// コンパイル時エラー E066: Console に FileSys は含まれない！
// def illegalWrite: Bool + Console! = { writeFile[Console]("secret.txt", "nope") }
```

`HasEff` / `SubRow` の証拠はすべて `Prop` に属するため、5 言語コード抽出時には **0 バイトに完全消去** されます。

---

## 3. エフェクトの持ち上げ（`liftEff`）とハンドラ（`handleFail`）

小さいエフェクト集合の関数を大きいエフェクト行へ合成するには `liftEff`（`SubRow` 証拠は自動合成）、失敗を捕捉して回復するには `handleFail` を使います。

```scala
def readRequired(path: String): String + (FileSys, Fail)! = {
  do {
    val opt <- readFile[EffAdd[FileSys, Fail]](path)
    opt match {
      case Option.Some(content) => pure[EffAdd[FileSys, Fail], String](content)
      case Option.None          => raise[EffAdd[FileSys, Fail], String]("Missing file: " ++ path)
    }
  }
}

def loadWithDefault(path: String, fallback: String): String + (FileSys, Fail)! = {
  handleFail[EffAdd[FileSys, Fail], String](
    readRequired(path),
    (_: String) => pure[EffAdd[FileSys, Fail], String](fallback)
  )
}
```

---

## 4. `MemFS` による公理 0 の形式検証と `tautic run` 実実行

組み込みのインメモリ仮想ファイルシステム（`MemFS`）と純粋インタープリタ `runEffect` により、**ファイル読み書き・標準出力・エラー回復まで含めて公理 0 で形式検証**できます。

```scala
property saveAndLoadRoundTripVerified:
  runEffect[EffAdd[Console, EffAdd[FileSys, Fail]], String](
    saveAndLoadReport("out.txt", "OK-200"),
    emptyWorld
  ).outcome === Either.Right[String, String]("OK-200") = by {
  reflexivity
}
```

同じ検証済みプログラムを、そのまま実環境（実 `stdin`/`stdout`/ファイルシステム/CLI 引数）で直接実行できます。

```bash
./bin/tautic run examples/VerifiedEffects.taut --strict -- Alice
# 出力:
# === Tautic Effects ===
# Hello, Alice!
```

完全なサンプルは [examples/VerifiedEffects.taut](https://github.com/kmizu/tautic/blob/main/examples/VerifiedEffects.taut) を参照してください。

## 5. 失敗を含む契約

`writeChecked` は書き込みに失敗すると `Fail` を発生させます。`effWP` を使うと、ホストから返る全ての応答に対して成功時と失敗時の条件を証明できます。`runEffectWith` は、仮想ファイルの読み書きをパスごとに許可または拒否します。

[状態遷移と副作用を一緒に検証する](VERIFIED_EFFECTS.md)では、予約枠の保存を例に、証明の組み立て方と実行テストの範囲を説明します。

## 6. 進捗を保存して次の実行で再開する

`replaceFile[E](path, text)` には `FileSys` が必要です。保存先と同じディレクトリに一時ファイルを作り、内容を書き終えて閉じてから、保存先と原子的に置き換えます。成功時は `true`、失敗時は `false` を返します。`replaceChecked[E]` はさらに `Fail` を要求し、失敗時に `Replace failed: <path>` を送出します。通常の `writeFile` への切り替えは行いません。

[進捗のサンプル](../../examples/VerifiedCheckpoint.taut)では、初回に `reset` で 0 を保存します。既存の進捗も上書きするので、試すときは専用のパスを使ってください。次からは `reset` を省くと、保存した段階を一つ進めます。8 で停止し、ファイルが読めない場合や 0〜8 の整数として解釈できない場合は書き込みません。

```bash
./bin/tautic compile examples/VerifiedCheckpoint.taut --backend jvm --strict -o target/checkpoint.jar
java -jar target/checkpoint.jar target/demo.stage reset
java -jar target/checkpoint.jar target/demo.stage
```

書き手は一つとし、信頼できる既存のローカルディレクトリを使います。JVM では `ATOMIC_MOVE`、C 版では Windows の `MoveFileExA` または POSIX の `rename` を使います。ファイル自体が入れ替わるため、元のアクセス権やハードリンクの共有関係が引き継がれるとは限りません。電源断後の永続性や同時更新の調停は対象外です。異常終了時は一時ファイルが残ることがあります。

仮想実行では `canWrite` が置換の可否を決めます。`replaceRejected` は拒否時に仮想世界が変化しないことを証明します。独自の `RuntimeHost` で置換を使う場合は `replaceFile` を明示的に設定します。省略すると失敗を返します。

## システムへの要求

次の操作は `Effect.taut` にあります。`AppIO.taut` にも、型引数のない同じ操作があります。

| 操作 | 権限 | 結果 |
|---|---|---|
| `readInput[E]()` | `Console` | `Option[String]`。次の行。入力の終わりでは None。`readLine` は、終わりでも空行でも空文字列を返す |
| `printError[E](text)` | `Console` | 標準エラー出力に1行書く |
| `setExitCode[E](code)` | `Process` | プログラムが正常に終わるときの終了コード。`code` が0から255の範囲になければ `false` を返す |
| `failWith(text)`（`AppIO.taut` だけ） | | 標準エラーに1行を書き、終了コードを1にする。プログラムはその後も続く |
| `getEnv[E](name)` | `Process` | 環境変数。`Option[String]` |
| `currentMillis[E]()` | `Process` | 1970年の始め（UTC）からのミリ秒 |
| `appendFile[E](path, text)` | `FileSys` | ファイルの末尾に書き足す。ファイルとディレクトリーがなければ作る |
| `deleteFile[E](path)` | `FileSys` | ファイルか空のディレクトリーを消す |
| `listFiles[E](path)` | `FileSys` | `Option[List[String]]`。ディレクトリーにある名前を整列したもの |
| `readBytes[E](path)` | `FileSys` | `Option[Bytes]`。ファイルの内容。文字列でなくてもよい |
| `foldFile[E, S](path, state, step)` | `FileSys` | `Option[S]`。どんな大きさのファイルでも、行を順に集計する。[詳細](#大きなファイルの集計) |
| `writeBytes[E](path, bytes)` | `FileSys` | ファイルの内容を置き換える。ファイルとディレクトリーがなければ作る |
| `appendBytes[E](path, bytes)` | `FileSys` | バイト列を加える `appendFile` |
| `moveFile[E](from, to)` | `FileSys` | ファイルの名前を変える。`to` にファイルがあれば、一度に置き換える |
| `syncFile[E](path)` | `FileSys` | ファイルの内容がディスクに届いてから戻る。その後に電源が落ちても内容は消えない |
| `randomBytes[E](count)` | `Process` | `Option[Bytes]`。予測できないバイト列。鍵にも使える。一度に65536バイトまで |

```tautic
import Prelude.*
import AppIO.*

partial def countLines(n: BigInt): AppIO[BigInt] = {
  do {
    val line <- readInput
    line match {
      case Option.None => pure[BigInt](n)
      case Option.Some(_) => countLines(n + 1z)
    }
  }
}

partial def main: AppIO[Unit] = {
  do {
    val n <- countLines(0z)
    if (n == 0z) {
      do {
        printError("no input")
        val _ <- setExitCode(1z)
        pure[Unit](Unit.Mk)
      }
    } else printLine(bigIntToString(n))
  }
}
```

終わる時が決まっていない繰り返しも、`loopIO(state, step)` を使えば `partial def` なしで書けます。`step` は状態を受け取り、続けるなら `Option.Some(次の状態)`、やめるなら `Option.None` を返す処理です。繰り返しは最大でも 2^62 回で終わるので、`--total` の検査に通ります。実際のプログラムがこの回数に届くことはありません。`AppIO` の `loopUntil(state, step)` は、最後の状態も返します。`step` は `LoopStep.Again(次の状態)` か `LoopStep.Done(最後の状態)` を返します。

`tautic run`、LLVM 出力、JAR で動きます。`--backend native`、`c`、`wasm` では、これらを使うプログラムのコンパイルを断ります。証明では、`effWP` があらゆる返答を扱います。`runEffect` には環境変数も時計もディレクトリーもありません。これらを使うプログラムには、[コンピューター全体のシミュレーション](#コンピューター全体のシミュレーション)を使います。

C のライブラリの関数も操作として呼び出せます。[C の関数を呼ぶ](C_FUNCTIONS.md)を参照してください。

### 大きなファイルの集計

`foldFile(path, state, step)` は、ファイルの行を 1 行ずつ順に `step` へ渡します。途中の状態には、辞書、数値、レコードなど、どの型でも使えます。メモリに置くのは、ファイルのうち約 256 KB と最も長い行だけです。

```tautic
import Prelude.*
import List.*
import Dict.*
import AppIO.*

def tally(own seen: Dict[BigInt], own line: String): Option[Dict[BigInt]] = {
  Option.Some(dictUpdate(seen, line, 1z, (n: BigInt) => n + 1))
}
def main: AppIO[Unit] = {
  do {
    val found <- foldFile("words.txt", dictEmpty[BigInt], (seen: Dict[BigInt]) => (line: String) => tally(seen, line))
    printLine(found match {
      case Option.None => "cannot read words.txt"
      case Option.Some(counts) => bigIntToString(dictSize(counts))
    })
  }
}
```

- `step` は、続けるなら次の状態を `Some` で、やめるなら `None` を返します。途中でやめたとき、ファイルを読めないとき、NUL を含まない UTF-8 でないときは、結果も `None` です。
- 行の終わりは LF か CRLF です。最後の行には改行がなくても構いません。
- ファイルは部分ごとに開き直します。処理が終わるまで、ほかのプログラムから書き換えないでください。
- `foldLines` は、状態が `String` のときだけ使える同じ働きの関数です。ファイルを開くのは 1 回だけで、`runEffect` の仮想実行にも対応しています。

## ほかのプログラムの実行

`RunCommand.taut` は、`AppIO` からほかのプログラムを実行します。`Eff` では `RunCommandEffect.taut` を使い、権限 `Execute` が必要です。実行したプログラムは、利用者にできることをすべて行えます。そのため `Execute` を持つ関数は、ほかの権限では制限されません。

```tautic
import Prelude.*
import List.*
import String.*
import Result.*
import Bytes.*
import Command.*
import RunCommand.*
import AppIO.*

def main: AppIO[Unit] = {
  do {
    val version <- runText("git", ["--version"])
    printLine(version match {
      case Result.Ok(text) => strTrim(text)
      case Result.Err(reason) => reason
    })
    val sorted <- runCommand(command("sort", ["-r"]).copy(input = textBytes("a\nb\n"), timeout = 5000))
    sorted match {
      case Result.Ok(done) => printLine(s"exit code ${done.code}, ${bytesSize(done.output)} bytes")
      case Result.Err(reason) => printError(reason)
    }
  }
}
```

`runText(program, args)` は出力を文字列で返し、終了コードが 0 でなければ失敗になります。`runCommand(command)` は、`code`、`output`、`errors` を持つ `CommandResult` を返します。必要な項目は `copy` で変えます。

| フィールド | 意味 |
|---|---|
| `program`、`args` | パス、または `PATH` から探す名前と、その引数 |
| `input` | 標準入力に渡すバイト列。端末からは読みません。 |
| `env` | 設定する変数。`Pair.Mk(name, value)` で書きます。ほかの変数はそのままです。 |
| `directory` | 実行するフォルダー。指定するときは、ほかのパスを絶対パスで書いてください。 |
| `timeout` | ミリ秒単位の制限時間。過ぎるとプログラムを止めますが、そこから起動されたプログラムは止めません。 |

- シェルは使いません。引数の空白、引用符、`*` に特別な意味はないので、利用者の入力が別のコマンドになることはありません。パイプを使うときは、シェルを実行します。`command("sh", ["-c", "ls | wc -l"])`
- 失敗は `not found`、`denied`、`no directory`、`timeout`、`invalid`、`unavailable`、`failed` のどれかです。意味は [Command.taut](../../stdlib/Command.taut) にあります。
- Windows の `.bat` と `.cmd` は `invalid` になります。`cmd.exe` が引数をコマンドとして解釈するためです。
- `tautic run`、LLVM 出力、JAR で使えます。

[ReleaseCheck](../../examples/ReleaseCheck.taut) は、シミュレーションの中でどのコマンドを実行するかを証明したスクリプトです。

## TCP の接続

`Net.taut` に `AppIO` 用の操作があります。`NetEffect.taut` には同じ操作の `Eff` 用があり、権限 `Network` が必要です。プログラムはどちらか一方と、データを扱う `Bytes.taut` をインポートします。

| 操作 | 結果 |
|---|---|
| `netConnect(host, port, timeout)` | `Connection`。`host` は名前か、数字のアドレス |
| `netDial(host, port, secure, roots, timeout)` | すぐに返る `Connection`。接続はシステムが裏で進め、`secure` が真なら TLS も始める。`roots` が空なら、このコンピューターの認証局を信頼する |
| `netDialed(connection)` | `peer` の入った `Connection`。`netReady` の `writing` に入れて、使えると分かってから呼ぶ。その前に呼ぶと、エラー `pending` になる。ほかのエラーなら、接続は閉じている |
| `netListen(host, port)` | `Listener`。`"127.0.0.1"` は同じコンピューターのプログラムだけ、`"0.0.0.0"` は誰からの接続も受け付ける。ポート 0 では空いているポートを選び、番号は `listener.port` に入る |
| `netAccept(listener, timeout)` | 次の `Connection`。`connection.peer` は相手のアドレス |
| `netRead(connection, limit, timeout)` | `Bytes`。届いた分を、最大 `limit` バイトまで返す。相手がすべて送り終えていれば空になる |
| `netWrite(connection, bytes, timeout)` | `Unit`。すべてのバイトをシステムに渡してから返る |
| `netWriteSome(connection, bytes)` | `BigInt`。待たずに送れたバイト数 |
| `netReady(reading, writing, timeout)` | `List[BigInt]`。`connection.socket` と `listener.socket` の 2 つのリストのうち、待たずに使えるもの |
| `netStartTls(connection, host, timeout)` | `Unit`。接続を暗号化してから返る。[TLS](#tls) を参照 |
| `netServeTls(listener, certificate, key)` | `Unit`。この後に受け付ける接続を暗号化する。[TLS](#tls) を参照 |
| `netClose(connection)`、`netStop(listener)` | 結果はない |

`timeout` の単位はミリ秒で、0 なら制限しません。結果はどれも `Result[String, ...]` です。エラーは、どのシステムでも次のどれかの文字列になります。`timeout`、`refused`、`unknown host`、`unreachable`、`in use`、`denied`、`closed`、`invalid`、`untrusted`、`unavailable`、`failed`。意味は [Sockets.taut](../../stdlib/Sockets.taut) にあります。

多数の接続を同時に開くには `netDial` を使います。[HttpClient](DATA_LIBRARY.md#http-のサーバーとクライアント) の `httpSendAll` は、これを使って作られています。

[EchoServer](../../examples/EchoServer.taut) は、`netReady` と `loopIO` を使って多数の接続を同時に扱うサーバーの例です。ネットワークなしで試すには、[シミュレーション](#コンピューター全体のシミュレーション)を使います。

### TLS

`netStartTls` は、`netConnect` で作った接続を暗号化します。その後も `netRead`、`netWrite`、`netWriteSome`、`netReady` を同じように使え、送受信する内容はすべて暗号化されます。

```tautic
do {
  val opened <- netConnect("example.com", 443, 5000)
  opened match {
    case Result.Ok(connection) => do {
      val secured <- netStartTls(connection, "example.com", 5000)
      printLine(secured match {
        case Result.Ok(_) => "The connection is private."
        case Result.Err(reason) => reason
      })
      netClose(connection)
    }
    case Result.Err(reason) => printLine(reason)
  }
}
```

- サーバーの証明書は、`host` のもので、コンピューターが信頼する認証局が発行したものでなければなりません。そうでなければ `untrusted` になります。この検査を止める方法はありません。
- 独自の認証局を使うサーバーには `netStartTlsWith(connection, host, roots, timeout)` を使います。`roots` は PEM 形式の文字列で、ここに含まれる証明書だけを信頼します。
- 失敗したら、接続を閉じてください。
- サーバーが終わりを知らせずに接続が切れたときは、空の `Bytes` ではなく `closed` になります。第三者が接続を切った可能性があるためです。
- 通信の途中から TLS を始めることもできます。データベースやメールサーバーのプロトコルで必要になります。

プログラムはシステムの TLS を使うので、システムを更新すればプログラムも守られます。使うのは TLS 1.2 以降です。

| プログラム | ライブラリ | 信頼する認証局 |
|---|---|---|
| Linux の LLVM 出力 | OpenSSL 3 か 1.1。ほとんどのシステムに入っている。なければ `unavailable` になる | OpenSSL の設定 |
| macOS の LLVM 出力 | Secure Transport。TLS 1.2 まで | システムの設定 |
| Windows の LLVM 出力 | Schannel | システムの設定 |
| JAR と `tautic run` | Java | Java の設定 |

サーバーでは、`netListen` の後に `netServeTls` を一度呼びます。

```tautic
val private <- netServeTls(listener, certificate, key)
```

- `certificate` は PEM 形式の文字列で、サーバーの証明書、認証局までの途中の証明書の順に並べます。Let's Encrypt の `fullchain.pem` がこれにあたります。`key` は `-----BEGIN PRIVATE KEY-----` で始まる、パスワードのない秘密鍵です。内容が誤っているか、証明書と鍵が対になっていなければ、結果は `invalid` です。
- 証明書を更新するときは、もう一度呼びます。開いている接続はそのまま使えます。`invalid` になったときは、前の証明書を使い続けます。
- 遅いクライアントや何も送らないクライアントがいても、ほかのクライアントは待ちません。鍵の取り決めは、`netReady` や `netRead` が最初のバイトを待つ間に進みます。TLS を知らないクライアントでは、最初の `netRead` が失敗します。
- Windows の LLVM 出力は、使っている間だけ、鍵を利用者の鍵の保管場所に置きます。Windows の TLS は別のプロセスで動くためです。鍵はプログラムの終了時に消えますが、強制終了したときは残ります。サーバーの証明書と認証局の間の証明書は、中間証明書の保管場所に加え、そのまま残します。プロファイルのないアカウントでは `unavailable` になります。
- macOS の LLVM 出力は、証明書と鍵を組にするために、Apple の文書にない関数を使います。将来の macOS にこの関数がなければ、`unavailable` になります。

## コンピューター全体のシミュレーション

シミュレーションの中のコンピューターは、ファイル、時計、環境変数、通信を持ちます。サーバーも含めてプログラム全体をその中で実行でき、結果は値になります。`AppIO` のプログラムは `SimulateApp.taut` の `simulateApp(program, world)`、`Eff` のプログラムは `SimulateEffect.taut` の `simulateEffect[E, A](program, world)` で実行します。

```scala
import Prelude.*
import List.*
import String.*
import Option.*
import Result.*
import Bytes.*
import Simulation.*
import SimulateApp.*
import AppIO.*

def note: AppIO[Unit] = {
  do {
    val at <- currentMillis
    val home <- getEnv("HOME")
    val ok <- appendFile("log.txt", s"${at} ${getOrElse(home, "?")}\n")
    if (ok) printLine("saved") else printError("cannot write")
  }
}

// A computer that exists only here. Everything that is not named is empty.
def desk: SimWorld = { simWorld.copy(clock = 1000, env = [Pair.Mk("HOME", "/me")]) }

property noteIsSaved: simFile(simulateApp(note, desk).world, "log.txt") === Option.Some("1000 /me\n") = by { refl }
property refusalIsReported: simulateApp(note, desk.copy(denied = ["log.txt"])).world.stderr === "cannot write\n" = by { refl }
```

`simWorld` から始めて、必要なところだけ `copy` で変えます。

| フィールド | 意味 |
|---|---|
| `args`、`stdin`、`env`、`clock` | プログラムが受け取るもの |
| `files`、`denied` | ファイルとその内容、変更できないファイル |
| `clients` | `simClient(port, text)` は、プログラムが待ち受けるポートに接続する相手 |
| `programs` | `simProgram(name, output, code)` は、決まった結果を返すほかのプログラム。`SimProgram` には、引数と入力から結果を決める関数を渡せます。 |
| `peers` | `simPeer(host, port, text)` は、決まった返事をするほかのコンピューター。`SimPeer` には、受け取ったものから送るものを決める関数を渡せます。 |

結果は、プログラムの終わり方 `end` と、終わった後の `world` です。`world` には `stdout`、`stderr`、`exitCode` とファイルがあります。`simFile(world, path)` で 1 つのファイルを、`world.ran` で実行したコマンドを、`simSent(world.closed)` で接続ごとに送った内容を取り出せます。サーバーは、すべての相手に応答すると `SimEnd.Waits` で終わります。

同じ状態から始めれば、結果はいつも同じです。時計はプログラムが待つときだけ進み、相手は 1 つずつ順に接続し、乱数は 0、1、2 と続きます。応答の途中のプログラムが 1 ミリ秒ずつしか待たない間は、次の相手も接続を待ちます。ただし、1,000 回までです。C の関数と TLS はなく、ファイルの内容はテキストだけです。[SQLite](DATA_LIBRARY.md#sqlite) は、シナリオテストだけで使えます。

`effWP` があらゆるコンピューターについて保証することは、どのシミュレーションでも成り立ちます。これは `simulationKeepsOutcome` で証明しています。シミュレーションは 1 回の実行なので、すべての入力についての証明の代わりにはなりません。[入出力のテスト](TOOLING.md#入出力のテスト開発版)では、同じ規則を JSON ファイルから使えます。

## 7. ファイルを一行ずつ集計する

`foldLines[E](path, seed, step)` には `FileSys` が必要です。`step` は累積値と次の行を受け取る `String => String => Option[String]` 型の純粋関数です。[StreamSum](../../examples/StreamSum.taut) は各行の整数を加算し、最後に一度だけ合計を表示します。

- `Some(value)` を返すと、次の行で `value` が累積値になります。空ファイルでは最初の値 `seed` がそのまま返ります。
- `None` を返すとその場で処理を中止します。ファイルを開けない場合や読み取りに失敗した場合も結果は `None` です。ファイルは実行系が閉じてから継続を呼び出します。
- 入力は NUL を含まない UTF-8 です。LF と CRLF を区切りとし、末尾の区切りの後に空行を追加しません。最終行に改行がなくても処理します。メモリ使用量は最長の行と累積値の大きさに依存します。

仮想実行は `foldText` で行をたどります。`runEffect` と `runEffectWith` では 1 ファイル 128 行を超える入力を読み取り失敗として扱います。任意の行数上限を指定する場合は `simulateBounded` の最後の引数に `BigUInt` を渡します。`effWPBoundedSound` は任意の上限に対する定理です。実ファイルの操作にこの行数制限はありません。

## 8. 二つの書き手が同じ進捗を更新する

`compareReplace[E](path, expected, content)` は `FileSys` を要求し、既存ファイルの内容が `expected` と一致するときだけ `content` を原子的に公開します。結果は `Option[Bool]` です。

| 応答 | 意味 | 呼び出し側の処理 |
| --- | --- | --- |
| `Some(true)` | 保存した | 成功を通知する |
| `Some(false)` | 現在の内容が異なる | 読み直して新しい内容を計算する |
| `None` | ロック・読み取り・保存に失敗した | 失敗を報告する |

[ConcurrentCounter](../../examples/ConcurrentCounter.taut) は単調増加するカウンターを世代番号に使います。書き手が二つで、各自が 1 回だけ更新するので、競合後の再試行も 1 回に限ります。値が元に戻り得るデータには、再利用しない世代番号を含めてください。

全員が同じローカルパスとこの操作を使う前提です。`path.tautic.lock` を共有して、比較から置換まで排他制御します。ロックはハンドルを閉じると解放されます。ロック用ファイルを使用中に削除すると別のファイルをロックできてしまうため、空のまま残します。通常の書き込み、別名のパス、電源断、ネットワークファイルシステムは保証の対象外です。

独自の `RuntimeHost` では `foldLines` と `compareReplace` を指定します。省略時はどちらも `None` を返します。仮想実行の比較には `canRead` と `canWrite` の両方が関わります。競合は別の書き手が更新済みの初期状態で再現できます。

## 9. 非同期入出力と合流

`readBoth[E](left, right)` は `Async` と `FileSys` の両方を要求します。二つのファイルを並行して読み、両方の子が終了してから、指定順のペアまたは `None` を返します。合流を型で検査する `runScope` と中止時の後始末は[非同期入出力と所有権](SCOPED_IO.md)にまとめました。

[行単位の非同期ストリームとタスク群](ASYNC_STREAMS.md)

[副作用を持つ子タスクと関数間の所有権](PARALLEL_EFFECTS.md)

[複数引数の移動と借用、領域外の別名、資源の競合検査](RESOURCE_OWNERSHIP.md)
