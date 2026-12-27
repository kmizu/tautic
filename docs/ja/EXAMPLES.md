# 目的別のサンプル

ここにあるプログラムはすべて、ビルドのたびに公理 0 で検証しています。リポジトリを取得すると、次のように実行できます。

```bash
tautic run examples/BeginnerTour.taut --strict
tautic check examples/VerifiedSort.taut --strict
```

`run` には `main` が必要です。定義と証明だけのファイルには `check` を使います。[Playground](https://kmizu.github.io/tautic/playground/) では、ブラウザでサンプルを開けます。

## 最初の一歩

| サンプル | 内容 |
| --- | --- |
| [BeginnerTour](../../examples/BeginnerTour.taut) | [入門ツアー](TUTORIAL.md)のプログラム |
| [HelloProof](../../examples/HelloProof.taut) | 関数と最初の証明 |
| [ScalaStyle](../../examples/ScalaStyle.taut) | リストと末尾のラムダ（[構文ガイド](QUICK_SYNTAX.md)） |
| [Showcase](../../examples/Showcase.taut) | 言語全体の短い紹介 |
| [Logic](../../examples/Logic.taut)、[Symbols](../../examples/Symbols.taut) | 前置・中置演算子、記号と英字名の使い分け（[演算子の定義](SURFACE_OPERATORS.md)） |

## 証明

| サンプル | 内容 |
| --- | --- |
| [ProofValues](../../examples/ProofValues.taut) | `A and B` と `A or B` の証明の構築と分解 |
| [TacticFreeProofs](../../examples/TacticFreeProofs.taut) | タクティクを使わない短い証明 |
| [TacticGallery](../../examples/TacticGallery.taut) | タクティクごとの例 |
| [PracticalProving](../../examples/PracticalProving.taut)、[AdvancedRecursion](../../examples/AdvancedRecursion.taut) | 長めの証明と整礎再帰 |
| [SafeVec](../../examples/SafeVec.taut) | 長さを型に持ち、`head` が失敗しないベクタ |
| [VerifiedSort](../../examples/VerifiedSort.taut) | 正しさを証明し、ほかの言語へ抽出できるソート |
| [VerifiedContracts](../../examples/VerifiedContracts.taut)、[VerifiedMachineInt](../../examples/VerifiedMachineInt.taut) | 契約と固定幅整数 |
| [BinaryField](../../examples/BinaryField.taut)、[Mathematics](../../examples/Mathematics.taut) | [Lean ユーザーのための数学の証明](MATHEMATICS.md) |

## コマンドラインのプログラムとデータ処理

| サンプル | 内容 |
| --- | --- |
| [HelloApp](../../examples/HelloApp.taut)、[BatteriesIncludedApp](../../examples/BatteriesIncludedApp.taut) | ネイティブ実行ファイルや JAR にできるプログラム |
| [SalesReport](../../examples/SalesReport.taut)、[StockCheck](../../examples/StockCheck.taut) | [標準ライブラリ](DATA_LIBRARY.md)によるデータ処理とシナリオテスト |
| [SqliteNotes](../../examples/SqliteNotes.taut) | [C のライブラリ](C_FUNCTIONS.md) SQLite によるデータベース |
| [NoteServer](../../examples/NoteServer.taut) | ネイティブの実行ファイルになる [HTTP サーバー](DATA_LIBRARY.md#http-のサーバーとクライアント) |
| [SimulatedNote](../../examples/SimulatedNote.taut) | 時計とファイルを使うプログラムを、[シミュレーションの中](EFFECTS.md#コンピューター全体のシミュレーション)で証明 |
| [ReleaseCheck](../../examples/ReleaseCheck.taut) | ほかのプログラムを実行するスクリプト。テストが失敗したときに公開しないことを、シミュレーションの中で証明 |
| [VerifiedNote](../../examples/VerifiedNote.taut) | 書き込みを拒否された場合も扱うファイル保存 |
| [VerifiedQuota](../../examples/VerifiedQuota.taut) | 使用量が上限を超えないことの証明、[モデル検査](NATIVE_AND_MODEL_CHECKING.md)、ファイル出力（[設計と検証範囲](VERIFIED_EFFECTS.md)） |
| [StreamSum](../../examples/StreamSum.taut)、[VerifiedCheckpoint](../../examples/VerifiedCheckpoint.taut) | 1 行ずつの読み取りと、中断した処理の再開 |

## 副作用、並行処理、所有権

| サンプル | 内容 |
| --- | --- |
| [QuickEffects](../../examples/QuickEffects.taut)、[VerifiedEffects](../../examples/VerifiedEffects.taut)、[VerifiedIO](../../examples/VerifiedIO.taut) | [副作用](EFFECTS.md)の推論と宣言、副作用についての証明 |
| [QuickTasks](../../examples/QuickTasks.taut)、[QuickStreams](../../examples/QuickStreams.taut)、[AsyncStreams](../../examples/AsyncStreams.taut) | 並行処理、逐次処理、[非同期ストリーム](ASYNC_STREAMS.md) |
| [QuickOwnership](../../examples/QuickOwnership.taut)、[GenericOwnership](../../examples/GenericOwnership.taut)、[MultiOwnership](../../examples/MultiOwnership.taut) | `own` と `borrow` の引数 |
| [OwnedFiles](../../examples/OwnedFiles.taut)、[CheckedCopies](../../examples/CheckedCopies.taut) | 同じファイルに同時に触れない子タスク（[資源別の検査](RESOURCE_OWNERSHIP.md)、[実行時の検査](CHECKED_TASKS.md)） |
| [ParallelRead](../../examples/ParallelRead.taut)、[ParallelCommit](../../examples/ParallelCommit.taut)、[ParallelEffects](../../examples/ParallelEffects.taut)、[EarlyYield](../../examples/EarlyYield.taut) | 読み書きや早期終了をする子タスク（[並行読み取り](SCOPED_IO.md)、[副作用を持つ子タスク](PARALLEL_EFFECTS.md)） |
| [NestedWorkers](../../examples/NestedWorkers.taut)、[LogPeaks](../../examples/LogPeaks.taut)、[ShardAudit](../../examples/ShardAudit.taut)、[PrivateMemory](../../examples/PrivateMemory.taut) | [入れ子の並行処理](NESTED_OWNERSHIP.md)、[ワーカーの共有](POOLED.md)、[再配分と専用の可変配列](DYNAMIC_MEMORY.md) |
| [ConcurrentCounter](../../examples/ConcurrentCounter.taut)、[ScopeLifecycle](../../examples/ScopeLifecycle.taut) | 2 つのプロセスによるカウンターの更新と、後始末のモデル |

## アプリケーション

| サンプル | 内容 |
| --- | --- |
| [売上サーバー](../../examples/sales-server/README.ja.md) | CSV を取り込み、HTTP で集計を返すプロジェクト。合計に漏れがないことの証明付き |
| [サイトの監視](../../examples/site-watch/README.ja.md) | Web サイトを HTTPS で確認し、SQLite に記録して、署名付きの通知を送るプロジェクト。通知に漏れや重複がないことの証明付き |
| [利用者ごとの作業リスト](../../examples/private-tasks/README.ja.md) | 登録、セッション、SQLite のある Web サービス。利用者が自分の作業だけを扱えることの証明付き |
| [キーと値のサーバー](../../examples/key-value-server/README.ja.md) | Redis のクライアントから使えるサーバー。リスト、表、期限を持ち、強制終了してもデータを失わない |
| [VerifiedWebApp](../../examples/VerifiedWebApp.taut)、[VerifiedTaskTrackerApp](../../examples/VerifiedTaskTrackerApp.taut) | `tautic serve-web` で動く [Web アプリ](WEB_APPS.md) |
| [VerifiedBookingApp](../../examples/VerifiedBookingApp.taut) | 再試行に耐える予約と支払い。[Core](../../examples/BookingCore.taut)、[Replay](../../examples/BookingReplay.taut)、[Accounting](../../examples/BookingAccounting.taut)、[Payments](../../examples/BookingPayments.taut) に分割 |
| [VerifiedEcommerceApp](../../examples/VerifiedEcommerceApp.taut)、[VerifiedEscrowApp](../../examples/VerifiedEscrowApp.taut)、[VerifiedPayroll](../../examples/VerifiedPayroll.taut) | 証明付きの業務ルール |
| [AiNativeShowcase](../../examples/AiNativeShowcase.taut) | [AI エージェント向けの機能](AI_NATIVE.md) |
