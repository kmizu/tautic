# タクティクの操作的意味論

タクティクのスクリプトは、証明項を組み立てるプログラムです。このページでは、その 1 ステップごとの動きを定義します。タクティクの実装を知らなくても、証明を読み、再生し、検査できるようにするためです。

意味論は 2 つの層に分かれます。

- **手**は証明を変えます。1 つの手は、1 つのゴールを項で解きます。項は新しいゴールを開いてもかまいません。
- **機械**は、次の手を決めます。選択、繰り返し、失敗はここにあり、それだけで証明が変わることはありません。

信頼カーネルはこの定義に含まれません。完成した項はカーネルがもう一度検査するので、タクティクに誤りがあっても、偽の命題が証明されることはありません。[信頼カーネルのアーキテクチャ](KERNEL.md)を参照してください。

## 状態

```text
e, A, B  ::=  core terms, which may contain holes
?i[ā]         the hole of goal i, with a term for each variable of Γ
Γ             a context: x : A,  or  x : A := e
G             a goal: ?i : Γ ⊢ A
Δ             the global environment of checked declarations
S  =  ⟨G₀ ; M ; φ⟩
              G₀   the goal to prove
              M    the moves so far, oldest first
              φ    the open goals, in order; the first one is in focus
```

上から順に、ホールを含んでよいコア項、ゴール i のホール（文脈の各変数に渡す項が付く）、文脈、ゴール、検査済みの宣言の環境、状態です。状態は、証明したいゴール `G₀`、これまでの手 `M`（古い順）、開いているゴールの並び `φ` の組で、`φ` の先頭が現在のゴールです。

ゴール `?i : Γ ⊢ A` は、`Γ` の変数を使った型 `A` の項を求めています。ホール `?i[ā]` は、ゴールが解けるまでその項の代わりになります。ゴールは別のゴールのホールを参照できるので、状態は単なる木ではなく、互いに依存しうるゴールの並びです。命題 `A₀` の最初の状態は `⟨?0 : Γ₀ ⊢ A₀ ; ε ; ?0⟩` です。

充填は、ホールを項で置き換え、項の中の文脈の変数にホールの引数を入れます。

```text
?i[ā]{?i := e}  =  e[Γᵢ := ā]          where the goal is  ?i : Γᵢ ⊢ Aᵢ
?j[ā]{?i := e}  =  ?j[ā{?i := e}]      when j ≠ i
```

ほかの場合は、項の部分に順に入ります。そこまでの証明は次のとおりで、`M` のすべての手の項を `?0` に充填したものです。

```text
proof(⟨G₀ ; M ; φ⟩)  =  ?0 with the term of every move in M filled in
```

開いているゴールをどう解いても `G₀` の証明になるとき、状態は**正しい**といいます。まだ分からない解は、型だけが決まった定数 `cᵢ` で表します。

```text
Δ* = Δ, cᵢ : ΠΓᵢ. Aᵢ   for every goal  ?i : Γᵢ ⊢ Aᵢ  in φ, in dependency order
Δ* ; Γ₀ ⊢ proof(S){?i := cᵢ Γᵢ} : A₀
──────────────────────────────────────────────────────────────────────  (Valid)
Δ ⊢ ⟨?0 : Γ₀ ⊢ A₀ ; M ; φ⟩ valid
```

`ΠΓᵢ. Aᵢ` は `Γᵢ` の変数から `Aᵢ` への関数型、`cᵢ Γᵢ` は定数をその変数に適用したものです。定数は依存の順に加えます。値を持つ変数は型の中の `let` になり、引数にはなりません。開いているゴールがなければ、この規則は `proof(S)` が `A₀` の証明だと述べています。

## 手

証明を変える規則は 1 つだけです。

```text
(?i : Γ ⊢ A) ∈ φ        ψ = ?j₁ : Γ₁ ⊢ A₁, …, ?jₙ : Γₙ ⊢ Aₙ
j₁, …, jₙ are new and distinct
the holes that ψ names do not depend on one another in a cycle
Δ, constants for ψ and for the goals of φ except ?i ; Γ ⊢ e : A
───────────────────────────────────────────────────────────────────────  (Move)
Δ ⊢ ⟨G₀ ; M ; φ⟩  ──(?i := e ⊳ ψ)──▶  ⟨G₀ ; M, (?i := e ⊳ ψ) ; φ′⟩

φ′  =  φ{?i := e}  with ψ in the place of ?i
```

前提は上から順に、解くゴールが開いていること、新しいゴールの番号が未使用で互いに異なること、`ψ` が参照するホールの依存に循環がないこと、開いているゴールを定数とみなしたとき `e` が型 `A` を持つことです。`φ′` では、`?i` のあった場所に `ψ` が入ります。

`φ{?i := e}` の代入によって、値がほかのゴールに伝わります。存在命題の証人を与えると、それを参照するゴールも変わります。

## 機械

```text
C  ::=  ⟨K | S | H⟩         running
     |  done S              finished
     |  error               failed

K  ::=  ε  |  k · K         instructions that remain
H  ::=  ε  |  (K, S) :: H   alternatives to return to

t  ::=  a tactic of the source language
k  ::=  t                   run a tactic
     |  on i K              run K on goal i alone
     |  leave i S           the end of on
     |  each I K            run K on every open goal that is not in I
     |  choose [K₁ | … | Kₙ] else K   ordered choice
     |  commit              the choice has succeeded
     |  progress S          fail if nothing changed since S
     |  loop n K            repeat K at most n times
     |  solved              fail if a goal is open
     |  fail
```

構成は、残りの命令 `K`、状態 `S`、戻り先 `H` の 3 つです。戻り先は状態も覚えているので、失敗すると、選択より後の手はすべて取り消されます。

命令は次のとおりです。

| 命令 | 働き |
| --- | --- |
| `t` | タクティクを動かす |
| `on i K` | ゴール i だけを見せて `K` を動かす |
| `leave i S` | `on` の終わり |
| `each I K` | `I` にない開いているゴールのそれぞれで `K` を動かす |
| `choose [K₁ \| … \| Kₙ] else K` | 順序つきの選択 |
| `commit` | 選択が成功した |
| `progress S` | `S` から変化がなければ失敗する |
| `loop n K` | `K` を最大 n 回繰り返す |
| `solved` | 開いているゴールがあれば失敗する |
| `fail` | 失敗する |

```text
⟨ε | S | H⟩                    ⟶  done S
⟨fail · K | S | (K′, S′) :: H⟩ ⟶  ⟨K′ | S′ | H⟩
⟨fail · K | S | ε⟩             ⟶  error

⟨choose [K₁ | K₂ | …] else L · K | S | H⟩
    ⟶  ⟨K₁ · commit · K | S | (choose [K₂ | …] else L · K, S) :: H⟩
⟨choose [] else L · K | S | H⟩ ⟶  ⟨L · K | S | H⟩
⟨commit · K | S | h :: H⟩      ⟶  ⟨K | S | H⟩

⟨on i L · K | S | H⟩           ⟶  ⟨L · leave i S · K | S↾i | H⟩
                                  if i is open in S
                               ⟶  ⟨K | S | H⟩   otherwise
⟨leave i S′ · K | S | H⟩       ⟶  ⟨K | S′ ⊕ᵢ S | H⟩
⟨each I L · K | S | H⟩         ⟶  ⟨on i₁ L · … · on iₙ L · K | S | H⟩
                                  i₁, …, iₙ are open in S and not in I

⟨loop n L · K | S | H⟩         ⟶  ⟨K | S | H⟩
                                  if n = 0 or S has no open goal
                               ⟶  ⟨choose [R] else ε · K | S | H⟩   otherwise
    R = on i L · progress S · loop (n−1) L,  where ?i is in focus in S
⟨progress S′ · K | S | H⟩      ⟶  ⟨fail · K | S | H⟩   if S ≈ S′
                               ⟶  ⟨K | S | H⟩          otherwise
⟨solved · K | S | H⟩           ⟶  ⟨K | S | H⟩          if S has no open goal
                               ⟶  ⟨fail · K | S | H⟩   otherwise
```

`S ≈ S′` は、開いているゴールの数が同じで、現在のゴールの文脈と命題も同じことを表します。`loop` の `?i` は `S` の現在のゴールです。

`on` は、ゴールが 1 つだけの状態で命令を動かします。`leave` はその結果を元の状態に戻します。

```text
S↾i      =  ⟨?i : Γ ⊢ A ; ε ; ?i : Γ ⊢ A⟩
⟨G₀ ; M ; φ⟩ ⊕ᵢ S   =  ⟨G₀ ; M, M_S ; φ′⟩      where S = ⟨?i : Γ ⊢ A ; M_S ; ψ⟩
φ′  =  φ{?i := proof(S)}  with ψ in the place of ?i
```

`on` の中のタクティクから、ほかのゴールは見えません。ただし、`Γ` と `A` にはほかのゴールのホールが現れることがあり、規則 Valid と同じように定数とみなします。解き残したゴールは、元のゴールのあった場所に入るので、ゴールの順番は保たれます。

`first` は、解析表現文法（PEG）と同じ順序つきの選択です。最初に成功した枝で確定し、後で失敗しても次の枝を試しに戻りません。

### コンビネーター

コンビネーターは、それを定義する命令に置き換わります。`?i` は現在の状態 `S` の先頭のゴール、`L` はタクティクの並びです。

```text
{ t₁; …; tₙ }               ⟹  t₁ · … · tₙ
first { L₁ | … | Lₙ }       ⟹  choose [on i L₁ | … | on i Lₙ] else fail
try { L }                   ⟹  choose [on i L] else ε
repeat(n) { L }             ⟹  loop n L
all { L }                   ⟹  each ∅ L
t₁ <;> t₂                   ⟹  t₁ · each (open goals of S except ?i) t₂
cases(e) { case Cₖ => Lₖ }  ⟹  cases(e) · on j₁ (L₁ · solved) · …
have(h: T) { L }            ⟹  have(h: T) · on j (L · solved)
```

`repeat` の回数を書かなければ 32 回です。`<;>` の `each` は、`?i` 以外の元からあったゴールを除きます。`cases` の `?jₖ` は場合 `Cₖ` のゴール、`have` の `?j` は `T` を示すゴールです。

`by_cases` と、場合を書いた `induction` は、`cases` と同じ動きです。書かなかった場合は、開いたゴールとして残ります。

開いているゴールがないとき、`try`、`repeat`、`all` は何もしません。ほかのタクティクは T001 で失敗します。

### 基本のタクティク

ほかのタクティクは、現在のゴールに対する手を計算します。機械から見ると 1 ステップです。

```text
Δ ⊢ S  ──m₁──▶ … ──mₙ──▶  S′      m₁, …, mₙ are the moves that t computes for S
──────────────────────────────────────────────────────────────  (Basic)
⟨t · K | S | H⟩  ⟶  ⟨K | S′ | H⟩

t computes no moves for S
──────────────────────────────────────────────────────────────  (Basic-Fail)
⟨t · K | S | H⟩  ⟶  ⟨fail · K | S | H⟩
```

1 つ目は、`t` が `S` に対して計算した手 `m₁, …, mₙ` を順に適用する規則です。2 つ目は、手を計算できなければ失敗する規則です。

手の見つけ方は、意味論に含めません。`omega`、`simp`、`auto` は必要なだけ探索しますが、証明に対してすることは、返した手だけです。

よく使うタクティクの手は次のとおりです。現在のゴールを `?i : Γ ⊢ A` とし、新しいゴールは 1 から番号を付けます。構成子の型引数は省きます。

```text
refine(e)      ?i := e
exact(e)       ?i := e
apply(f)       ?i := f ā
intro(x)       ?i := (x: A) => ?1            ?1 : Γ, x : A ⊢ B
revert(x)      ?i := ?1 x                    ?1 : Γ ⊢ (x: A) => B
refl           ?i := Eq.Refl(A, a)
exfalso        ?i := match ?1 { }            ?1 : Γ ⊢ False
split          ?i := C(?1, …, ?n)
left, right    ?i := C(?1, …, ?n)
exists(w)      ?i := C(w, ?1)                ?1 : Γ ⊢ P(w)
have(h: T)     ?i := let h: T = ?1; ?2       ?1 : Γ ⊢ T
                                             ?2 : Γ, h : T := ?1 ⊢ A
cases(e)       ?i := match e { case Cₖ(x̄ₖ) => ?k }
                                             ?k : Γ, x̄ₖ ⊢ A for this case
induction(x)   ?i := (fix f(x) => match x {
                       case Cₖ(x̄ₖ) => let ih = f(y); ?k
                     }) x                    y : a recursive argument in x̄ₖ
                                             ?k : Γ, x̄ₖ, ih ⊢ A for this case
```

`refine` は `e` の中の `?` ごとに、`apply` は単一化で決まらなかった引数ごとにゴールを開きます。`split` は構成子が 1 つの型、`left` と `right` は構成子が 2 つの型で使います。`intro` の `A` はゴールの関数型の定義域、`B` は結果の型です。

`induction` のゴールには、再帰関数 `f` は現れず、`ih` も中身なしで現れます。`f` をほかの引数に使うと、再帰が止まらなくなるからです。

`rewrite`、`symmetry`、`trans`、`subst`、`congr` は、等式についての `match` を作ります。`arith`、`omega`、`cc`、`decide` は完成した項を作り、ゴールを開きません。

## 単一化

`apply` と `refine` では引数を省けます。省いた引数は単一化で求めます。意味論が解に求める条件は 1 つで、充填した後に両辺が計算で等しくなることです。型を求めている場所では、左辺が右辺の部分型（より低い宇宙など）でもかまいません。その解を使う手は、ほかの手と同じく規則 Move を満たす必要があります。

解は、次の規則を順に使って探します。

```text
(1)  c(ā) ≟ c(b̄)         try  ā ≟ b̄  without unfolding c,
                         and go on with the values if that fails
(2)  value ≟ value       compare from the outside in, and from left to right
(3)  ?m ≟ e              ?m := e
(4)  ?m(x₁, …, xₙ) ≟ e   ?m := (y₁, …, yₙ) => e[x̄ := ȳ]
                         if x₁, …, xₙ are distinct variables
(5)  ?m(ā) ≟ e           wait, and try again after the rest

In (3) and (4), the solution must not name ?m,
and its variables must be in scope of ?m.
```

- 規則 1 は、同じ名前の適用どうしなら、名前を展開せずに引数を合わせてみる推測です。`?a + ?b ≟ x + y` は `?a := x`、`?b := y` になります。ほかの解がある場合もあります。だめなら値を比べます。
- 規則 2 は、値を外側から内側へ、左から右へ比べます。
- 規則 3 は、`e` が `?m` を含まず、`e` の変数が `?m` から見えるときに使います。
- 規則 3 の `e` に、内側のスコープの未解決の `?k` が現れることがあります。`?k` の型が内側の変数を使っていなければ、`?m` のスコープの新しい未知の項に置き換えます。そのため、その解も内側の変数を使えません。ゴールと、省略した `using` 引数は置き換えません。
- 規則 4 は、引数が互いに異なる変数のときに使い、変数の出現をすべて引数に置き換えます。`?P(n) ≟ (n + 0 === n)` は `?P := (y) => y + 0 === y` になります。変数が `?m` から見えないものなら解は 1 つに決まり、そうでなければ、この置き換え方に決めておきます。
- 規則 5 の式のうち、規則 1 で引数を合わせる途中に出たものは、残りの引数を合わせ終わるまで待ちます。新しい解が増えないのに式が残っていれば、規則 1 の推測を取り消して規則 2 に進みます。それ以外の式は単一化の終わりまで待ち、同じように残っていれば、単一化は失敗します。
- 失敗した単一化は、途中の解を残しません。

## 例

```scala
import Prelude.*
import BigUInt.*

property hasEqual(n: BigUInt): exists (m: BigUInt) => m === n = by {
  apply(Exists.Intro)
  exact(n)
  refl
}
```

この証明の手は次のとおりです。

```text
?0 := Exists.Intro(BigUInt, (m: BigUInt) => m === n, ?witness, ?proof)    opens ?1, ?2
?1 := n
?2 := Eq.Refl(BigUInt, n)
```

最初の手の後、2 つ目のゴールは `?witness === n` です。手 `?1 := n` がこのホールを埋めて、ゴールは `n === n` になります。

次の証明では、`first` が両方のゴールで `exact(a)` を試します。2 つ目では失敗するので、機械は覚えておいた状態に戻り、`exact(b)` が成功します。

```scala
import Prelude.*

property both(A: Prop, B: Prop, a: A, b: B): A and B = by {
  split <;> first { { exact(a) } | { exact(b) } }
}
```

失敗した試みは、手に残りません。

```text
?0 := And(?leftProof, ?rightProof)    opens ?1, ?2
?1 := a
?2 := b
```

## 性質

| 性質 | 内容 | 状況 |
| --- | --- | --- |
| 保存 | 正しい状態から手を 1 つ進めると、正しい状態になる。 | 未証明。ソースのタクティクごとに、状態が正しいことをテストで検査している。 |
| 完了 | 開いているゴールのない正しい状態は、`A₀` の証明を与える。 | 規則 Valid から従う。完成した証明はカーネルも検査する。 |
| 制御の安全性 | Basic 以外の規則は、正しい状態を正しいまま保つ。 | 未証明。`leave` は手を元の状態に戻し、ほかの規則は状態を変えないか、覚えておいた状態に戻る。 |
| 決定性 | 基本のタクティクが関数なら、構成に当てはまる規則は高々 1 つである。 | 規則を見て確かめた。 |
| 再生 | 証明の手から、同じ証明項を作り直せる。 | テストで確認している。 |

テストの対象は、標準ライブラリと例のすべての `by { ... }` の証明です。これらの性質の Lean での証明は、ロードマップのステップ 10 で行う予定です。

## 実装との違い

- 普段の実行では、Move の前提を 1 手ごとには検査しません。タクティクが正しい手を返すものとし、完成した項をカーネルが検査します。前提は `ProofState.play` が検査し、再生はこれを使います。
- 実装では、環境 `Δ` も状態の一部です。`sorry` の公理のように、タクティクが宣言を加えることがあるためです。失敗すると `Δ` も元に戻ります。
- `repeat` は、上限に達するとメッセージを出さずに止まります。
- 手はメモリ上にあります。[AI プロトコル](AI_PROTOCOL.md)は `moves` として返しますが、保存するファイル形式はありません。

| このページの部分 | ソース |
| --- | --- |
| ゴール、Valid、Move、分離、再生 | [`Goal.scala`](https://github.com/tautic-lang/tautic/blob/main/src/main/scala/tautic/tactic/Goal.scala) |
| ホールと充填 | [`Holes.scala`](https://github.com/tautic-lang/tautic/blob/main/src/main/scala/tautic/tactic/Holes.scala) |
| 機械とコンビネーター | [`Machine.scala`](https://github.com/tautic-lang/tautic/blob/main/src/main/scala/tautic/tactic/Machine.scala) |
| 基本のタクティク | [`Tactics.scala`](https://github.com/tautic-lang/tautic/blob/main/src/main/scala/tautic/tactic/Tactics.scala) |
| 単一化 | [`Meta.scala`](https://github.com/tautic-lang/tautic/blob/main/src/main/scala/tautic/elab/Meta.scala) |
| テスト | [`ProofStateSuite.scala`](https://github.com/tautic-lang/tautic/blob/main/src/test/scala/tautic/tactic/ProofStateSuite.scala) |
