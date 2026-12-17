import Tautic.Correspondence

/- Scala caller syntax. A path is typed by the record(s) bound by a pattern
   and the result of the projection. No free Scala snippets or Lean functions
   can occur in a path. Render the very same projections that we evaluate. -/
namespace Tautic.Control.Caller
open Recursive

structure Closure where
  capturedEnv : List Value
  bodyTerm : Expr

structure Branch where
  constructorName : String
  fieldNames : List String
  capturedEnv : List Value
  bodyTerm : Expr

structure Member where
  name : String
  recursiveArgIndex : Nat
  fixType : Value
  bodyClosure : Closure

structure MatchBranch where
  ctorName : String
  fieldNames : List String
  body : Expr

structure Definition where
  name : String
  recArgIdx : Nat
  ty : Expr
  body : Expr

-- Only the length of IndEntry.params is observable by the caller.
abbrev Registry := String → Option (List String)

inductive Field : Type → Type → Type 1 where
  | captured : Field Closure (List Value)
  | body : Field Closure Expr
  | branchEnv : Field Branch (List Value)
  | branchBody : Field Branch Expr
  | ctor : Field Branch String
  | names : Field Branch (List String)
  | memberBody : Field Member Closure
  | recIndex : Field Member Nat
  | memberName : Field Member String
  | memberType : Field Member Value
  | branchCtor : Field MatchBranch String
  | branchNames : Field MatchBranch (List String)
  | term : Field MatchBranch Expr
  | name : Field Definition String
  | decreasing : Field Definition Nat
  | ty : Field Definition Expr
  | code : Field Definition Expr
  | length {α : Type} : Field (List α) Nat



def Field.read : Field α β → α → β
  | .captured => Closure.capturedEnv
  | .body => Closure.bodyTerm
  | .branchEnv => Branch.capturedEnv
  | .branchBody => Branch.bodyTerm
  | .ctor => Branch.constructorName
  | .names => Branch.fieldNames
  | .memberBody => Member.bodyClosure
  | .recIndex => Member.recursiveArgIndex
  | .memberName => Member.name
  | .memberType => Member.fixType
  | .branchCtor => MatchBranch.ctorName
  | .branchNames => MatchBranch.fieldNames
  | .term => MatchBranch.body
  | .name => Definition.name
  | .decreasing => Definition.recArgIdx
  | .ty => Definition.ty
  | .code => Definition.body
  | .length => List.length

def Field.label : Field α β → String
  | .captured | .branchEnv => "capturedEnv"
  | .body | .branchBody => "bodyTerm"
  | .ctor => "constructorName"
  | .names | .branchNames => "fieldNames"
  | .memberBody => "bodyClosure"
  | .recIndex => "recursiveArgIndex"
  | .memberName | .name => "name"
  | .memberType => "fixType"
  | .branchCtor => "ctorName"
  | .term | .code => "body"
  | .decreasing => "recArgIdx"
  | .ty => "ty"
  | .length => "length"

-- Products below are lexical contexts. first and rest are de Bruijn
-- projections, including for the two sides of a zipped comparison.
inductive Path : Type → Type → Type 1 where
  | here : Path α α
  | first : Path (α × β) α
  | rest : Path β γ → Path (α × β) γ
  | field : Path ρ α → Field α β → Path ρ β
  | one : Path ρ Nat
  | push : Path ρ Stack → Path ρ Value → Path ρ Stack
  | fresh : Path ρ Nat → Path ρ Value
  | plus : Path ρ Nat → Path ρ Nat → Path ρ Nat
  | close : Path ρ (List Value) → Path ρ Expr → Path ρ Closure
  | capture : Path ρ String → Path ρ (List String) → Path ρ (List Value) → Path ρ Expr → Path ρ Branch
  | define : Path ρ String → Path ρ Nat → Path ρ Value → Path ρ Closure → Path ρ Member
  | index : Path ρ (List Member) → Path ρ Nat → Path ρ (Option Member)
  | find : Path ρ (List Branch) → Path Branch String → Path ρ String → Path ρ (Option Branch)
  | params : Path ρ Registry → Path ρ String → Path ρ Nat → Path ρ Nat



def Path.read {ρ α : Type} : Path ρ α → ρ → α
  | .here, r => r
  | .first, r => r.1
  | .rest p, r => p.read r.2
  | .field p f, r => f.read (p.read r)
  | .one, _ => 1
  | .push p x, r => p.read r ++ [.app (x.read r)]
  | .fresh d, r => Recursive.fresh (d.read r)
  | .plus d k, r => d.read r + k.read r
  | .close c b, r => ⟨c.read r, b.read r⟩
  | .capture n fs c b, r => ⟨n.read r,fs.read r,c.read r,b.read r⟩
  | .define n j a b, r => ⟨n.read r,j.read r,a.read r,b.read r⟩
  | .index ds i, r => (ds.read r)[i.read r]?
  | .find bs key name, r => (bs.read r).find? fun b => key.read b == name.read r
  | .params db f alt, r => ((db.read r) (f.read r)).map List.length |>.getD (alt.read r)

-- One lexical name per component, fixed by the enclosing pattern.
def Path.render {ρ α : Type} : Path ρ α → List String → String
  | .here, ns | .first, ns => ns.headD "<missing>"
  | .rest p, ns => p.render ns.tail
  | .field p f, ns => p.render ns ++ "." ++ f.label
  | .one, _ => "1"
  | .push p x, ns => p.render ns ++ " :+ Eliminator.EApp(" ++ x.render ns ++ ")"
  | .fresh d, ns => "Value.VNeutral(NeutralHead.NVar(" ++ d.render ns ++ "), Nil)"
  | .plus d k, ns => d.render ns ++ " + " ++ k.render ns
  | .close c b, ns => "Closure(" ++ c.render ns ++ ", " ++ b.render ns ++ ")"
  | .capture n fs c b, ns =>
    "BranchClosure(" ++ String.intercalate ", " [n.render ns, fs.render ns, c.render ns, b.render ns] ++ ")"
  | .define n j a b, ns =>
    "MutualFixClosure(" ++ String.intercalate ", " [n.render ns, j.render ns, a.render ns, b.render ns] ++ ")"
  | .index ds i, ns => ds.render ns ++ "(" ++ i.render ns ++ ")"
  | .find bs key name, ns =>
    bs.render ns ++ ".find(" ++ key.render ["_"] ++ " == " ++ name.render ns ++ ")"
  | .params db f alt, ns =>
    db.render ns ++ ".get(" ++ f.render ns ++ ").map(_.numParams).getOrElse(" ++ alt.render ns ++ ")"

def closeBody : Path (List Value × Expr) Closure := .close .first (.rest .here)
def branchCapture : Path (MatchBranch × List Value) Branch :=
  .capture (.field .first .branchCtor) (.field .first .branchNames)
    (.rest .here) (.field .first .term)
def memberCapture : Path (Definition × Value × List Value) Member :=
  .define (.field .first .name) (.field .first .decreasing) (.rest .first)
    (.close (.rest (.rest .here)) (.field .first .code))
def parameterCount : Path (Registry × String × List Value) Nat :=
  .params .first (.rest .first) (.field (.rest (.rest .here)) .length)
def choose : Path (List Member × Nat) (Option Member) := .index .first (.rest .here)
def search : Path (List Branch × String) (Option Branch) :=
  .find .first (.field .here .ctor) (.rest .here)
def nextSpine : Path (Stack × Value) Stack := .push .first (.rest .here)
def freshVar : Path Nat Value := .fresh .here

-- A call is indexed by its actual argument record, before destructuring.
structure Enter (ρ : Type) where
  env : Path ρ (List Value)
  body : Path ρ Expr

def Enter.read (a : Enter ρ) (r : ρ) := input (a.env.read r) (a.body.read r)
def Enter.render (a : Enter ρ) (ns : List String) :=
  a.env.render ns ++ ", " ++ a.body.render ns

def closure (p : Path ρ Closure) : Enter ρ :=
  ⟨.field p .captured, .field p .body⟩
def branch (p : Path ρ Branch) : Enter ρ :=
  ⟨.field p .branchEnv, .field p .branchBody⟩
def member (p : Path ρ Member) := closure (.field p .memberBody)

def beta := closure (ρ := Closure) .here
def iota := branch (ρ := Branch) .here
def selected := member (ρ := Member) .here
def recIndex : Path Member Nat := .field .here .recIndex
def blockSize : Path (List Member) Nat := .field .here .length
def arity : Path Branch Nat := .field (.field .here .names) .length

-- The closure passed as self is constant for NFix and indexed for
-- NMutualFix. Keep the choice in the source language as well.
inductive SelfRef where
  | fixed
  | indexed

def selfFix := SelfRef.fixed
def selfGroup := SelfRef.indexed

def SelfRef.index : SelfRef → Nat → Nat
  | .fixed => fun _ => 0
  | .indexed => id

def SelfRef.render : SelfRef → String
  | .fixed => "_ => Value.VNeutral(fixHead, Nil)"
  | .indexed => "i => Value.VNeutral(NeutralHead.NMutualFix(defs, i), Nil)"

def lhs {α : Type} : Path (α × α) α := .first
def rhs {α : Type} : Path (α × α) α := .rest .here

end Tautic.Control.Caller
