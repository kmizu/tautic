import Tautic

open Tautic Tautic.SortK Tautic.Guards Tautic.Arithmetic Tautic.Logic

def sorts : List SortK := [prop, type 0, type 1, type 2, type (limit-1), type limit]

def sortCode : SortK → String
  | prop => "P"
  | type n => toString n

def row (out : IO.FS.Handle) (key : String) (answer : Bool) : IO Unit :=
  out.putStrLn s!"{key} {answer}"

def structural (out : IO.FS.Handle) : IO Unit := do
  for a in sorts do
    out.putStrLn s!"succ {sortCode a} {((succK a).map sortCode).getD "reject"}"
    for b in sorts do
      let key := s!"{sortCode a} {sortCode b}"
      row out s!"leq {key}" (leq a b)
      out.putStrLn s!"pi {key} {sortCode (piSort a b)}"
      row out s!"field {key}" ((succK a).isSome && fieldOK a b)
  for n in [:5] do
    let ctors := (List.range n).map fun i => (i, i%2)
    for m in [:5] do
      let branches := (List.range m).map fun i => (i, i%2)
      let variants := [branches, branches.reverse, branches.map fun p => (p.1, 1-p.2),
        branches.map fun p => (0, p.2)]
      for (j, bs) in variants.zipIdx.map Prod.swap do
        row out s!"match {n} {m} {j}" (coverage ctors bs)
    for f in [:3] do
      let cs := List.replicate n [Field.mk (f == 0) (f == 1)]
      row out s!"elim {n} {f}" (elimOK prop (type 0) cs)
  for masks in [:64] do
    for (t,k) in ([.other false, .other true, .selfApp false, .selfApp true,
        .inst false (.both (.other false) (.both (.selfApp false) (.selfApp false))),
        .inst false (.pi true (.other false)), .inst true (.other false)] : List FieldTy).zipIdx do
      let ft := (List.range 6).foldl (fun x i => FieldTy.pi (masks.testBit i) x) t
      row out s!"positive {masks} {k}" (positive ft)
  for (path,p) in ([.root, .child .root true, .aliasOf (.child .root true), .unrelated,
      .either (.child .root true) (.child .root true), .either (.child .root true) .root,
      .either (.child .root true) .unrelated] : List Path).zipIdx do
    for i in [:2] do
      row out s!"fix {p} {i}" (guarded [path] i)
  for d in [:6] do
    for k in [:6] do
      for i in [:16] do
        let xs := (List.range k).map fun j => Binding.Tree.var (j*10)
        let .var j := Binding.inst xs d (.var i) | throw (IO.userError "non-variable substitution")
        out.putStrLn s!"inst {i} {k} {d} {j}"

def indexed (out : IO.FS.Handle) : IO Unit := do
  for n in [1:9] do
    let values := ((List.range n).map Dependent.Tm.var).reverse
    for i in [:n] do
      let .var k := Dependent.close values i | throw (IO.userError "expected a field")
      out.putStrLn s!"iota {n} {i} {k}"

def primitives (out : IO.FS.Handle) : IO Unit := do
  for (cs,k) in [[],[trueC],[falseC],[trueC,falseC],[falseC,trueC],
                  [trueC, {falseC with fields := 1}], [trueC,falseC,⟨"Extra",0,[]⟩]].zipIdx do
    for s in [prop, type 0, type 1] do
      row out s!"bool {k} {sortCode s}" (boolOK ⟨s,[],[],cs⟩)
  for (cs,k) in [[], [reflC], [⟨"Any",1,[.var 0]⟩], [reflC,⟨"Other",0,[.var 0]⟩]].zipIdx do
    let d := InductiveK.mk prop [.type0,.var 0] [.var 1] cs
    row out s!"eq {k}" (eqOK d)

namespace RawArithmetic
open Kernel

def eqT (a l r : Term) := apps (ind "Eq") [a,l,r]
def leT (l r : Term) := Linear.Test.eqBool (intOp .le [l,r])

def linear (eq : Bool) (w b a : Int) (k : Nat) (second : Bool) : Bool :=
  let x := Term.var 1
  let h := if eq then eqT intTy x (intLit b) else leT x (intLit b)
  let goal := eqT intTy x (intLit a)
  let t := ([leT x (intLit a),goal,pi goal (ind "False"),ind "False"][k]?).getD (ind "False")
  let cert := farkas t [(.var 0,w)] (if second then [(.var 0,-w)] else [])
  let Γ : Linear.Context := fun i => if i == 0 then some h else none
  simple cert && Linear.infer Γ 2 cert == some t

def comparison (factor c : Int) (op : Cmp) (b : Bool) : Bool :=
  let x := Term.var 0
  let a := intOp .neg [intOp .add [intOp .mul [x,intLit factor],intLit 1]]
  let y := intOp .sub [intOp .mul [intLit (-factor),x],intLit c]
  let z := match op with | .le => ZOp.le | .lt => .lt | .eq => .eq
  let t := eqT (ind "Bool") (intOp z [a,y]) (ctor "Bool" (if b then "True" else "False"))
  let cert := farkas t [] []
  simple cert && Linear.infer (fun _ => none) 1 cert == some t

-- From s·x ≤ 0 and t·y ≤ 0 to u·(y·x) ≤ c, with the factors in the other order.
def product (s t w u c : Int) : Bool :=
  let x := Term.var 2
  let y := Term.var 1
  let times (a b : Term) := intOp .mul [a,b]
  let h := apps (ind "And") [leT (times (intLit s) x) (intLit 0),leT (times (intLit t) y) (intLit 0)]
  let goal := leT (times (intLit u) (times y x)) (intLit c)
  let cert := farkas goal [(.var 0,w)] []
  let Γ : Linear.Context := fun i => if i == 0 then some h else none
  simple cert && Linear.infer Γ 2 cert == some goal

end RawArithmetic

def products (out : IO.FS.Handle) : IO Unit := do
  for s in ([-1,2] : List Int) do
    for t in ([-1,2] : List Int) do
      for w in ([-1,0,1] : List Int) do
        for u in ([-4,-2,-1,1,2,4] : List Int) do
          for c in ([-1,0,1] : List Int) do
            let answer := RawArithmetic.product s t w u c
            unless answer == (w == 1 && u == -(s*t) && c ≥ 0) do
              throw (IO.userError s!"Raw product disagreement at {s} {t} {w} {u} {c}")
            row out s!"prod {s} {t} {w} {u} {c}" answer

def linear (out : IO.FS.Handle) : IO Unit := do
  let x : Lin 1 := .term 1 (.const 0)
  for eq in [false,true] do
    for w in ([-2,-1,0,1,2,1000000000000000000000000000000000001] : List Int) do
      for b in ([-2,-1,0,1,2] : List Int) do
        let witness := Witness.mk (sub x (lit 1 b)) eq w
        for a in ([-2,-1,0,1,2] : List Int) do
          let z := lit 1 a
          for (target,k) in [Target.le (sub x z),.eq x z,.ne x z,.absurd].zipIdx do
            for second in [true,false] do
              let aux := if second then [{witness with weight := -w}] else []
              let answer := RawArithmetic.linear eq w b a k second
              unless answer == verify [witness] aux target do
                throw (IO.userError s!"Raw arithmetic disagreement at {eq} {w} {b} {a} {k} {second}")
              row out s!"linear {eq} {w} {b} {a} {k} {second}" answer

def comparisons (out : IO.FS.Handle) : IO Unit := do
  let x : Expr 1 := .atom 0
  for factor in ([-2,-1,1,2,123456789012345678901234567890] : List Int) do
    let a := Expr.neg (.plus (.mulRight x factor) (.literal 1))
    for c in ([-2,-1,0,1,2] : List Int) do
      let b := Expr.minus (.mulLeft (-factor) x) (.literal c)
      for (op,i) in [Cmp.le,.lt,.eq].zipIdx do
        for expected in [false,true] do
          let answer := RawArithmetic.comparison factor c op expected
          unless answer == verify [] [] (classify a b op expected) do
            throw (IO.userError s!"Raw comparison disagreement at {factor} {c} {i} {expected}")
          row out s!"cmp {factor} {c} {i} {expected}" answer

def logical (out : IO.FS.Handle) : IO Unit := do
  let fs : List Formula := [.bot, .atom 0, .atom 1, .arr (.atom 0) .bot]
  for (a,i) in fs.zipIdx do
    for (b,j) in fs.zipIdx do
      let terms : List Proof := [
        .lam a (.var 0), .lam a (.var 1), .lam a (.letE b (.var 0) (.var 0)),
        .lam a (.app (.lam b (.var 0)) (.var 0)),
        .lam a (.absurd (.var 0) b),
        .lam (.conj a b) (.split (.var 0) (.pair (.var 0) (.var 1))),
        .lam (.disj a b) (.cases (.var 0) (.right b (.var 0)) (.left (.var 0) a)),
        .lam (.disj a b) (.cases (.var 0) (.var 0) (.var 0))]
      let targets := [Formula.bot, .arr a b, .arr (.conj a b) (.conj b a),
        .arr (.disj a b) (.disj b a), .arr (.disj a b) a]
      for (p,k) in terms.zipIdx do
        for (t,l) in targets.zipIdx do
          row out s!"logic {i} {j} {k} {l}" (decide (infer [] p = some t))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected output file")
  let out ← IO.FS.Handle.mk file .write
  structural out
  indexed out
  primitives out
  linear out
  comparisons out
  products out
  logical out
  out.putStrLn "end"
  out.flush
