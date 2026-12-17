import Tautic.CallerSyntax

namespace Tautic.Control.Caller

/- Check projected spellings against source case-class order. The runtime
   side of lookup is an untyped row, independent of the typed Field.read.
   Box is only used for comparing results. No cast or type test is needed. -/
inductive Box : Type 1 where
  | wrap {α : Type} (x : α)

structure Schema (α : Type) where
  name : String
  columns : List (String × String)
  unpack : α → List Box

def Schema.lookup (s : Schema α) (x : α) (key : String) :=
  ((s.columns.zip (s.unpack x)).find? (fun p => p.1.1 == key)).map Prod.snd

def Schema.declaration (s : Schema α) (multi : Bool := false) :=
  let fields := s.columns.map fun (n,t) => n ++ ": " ++ t
  let text := if multi then "\n  " ++ String.intercalate ",\n  " fields ++ "\n"
              else String.intercalate ", " fields
  "final case class " ++ s.name ++ "(" ++ text ++ ")"

def closed : Schema Closure :=
  ⟨"Closure", [("capturedEnv","List[Value]"),("bodyTerm","Term")],
    fun ⟨e,t⟩ => [.wrap e,.wrap t]⟩

def branchRow : Schema Branch :=
  ⟨"BranchClosure", [("constructorName","String"),("fieldNames","List[String]"),
    ("capturedEnv","List[Value]"),("bodyTerm","Term")],
    fun ⟨n,fs,e,t⟩ => [.wrap n,.wrap fs,.wrap e,.wrap t]⟩

def memberRow : Schema Member :=
  ⟨"MutualFixClosure", [("name","String"),("recursiveArgIndex","Int"),
    ("fixType","Value"),("bodyClosure","Closure")],
    fun ⟨n,i,a,b⟩ => [.wrap n,.wrap i,.wrap a,.wrap b]⟩

def rawBranch : Schema MatchBranch :=
  ⟨"MatchBranch", [("ctorName","String"),("fieldNames","List[String]"),("body","Term")],
    fun ⟨n,fs,b⟩ => [.wrap n,.wrap fs,.wrap b]⟩

def rawMember : Schema Definition :=
  ⟨"MutualFixDef", [("name","String"),("recArgIdx","Int"),("ty","Term"),("body","Term")],
    fun ⟨n,i,a,b⟩ => [.wrap n,.wrap i,.wrap a,.wrap b]⟩

def Field.owner : Field α β → Schema α
  | .captured | .body => closed
  | .branchEnv | .branchBody | .ctor | .names => branchRow
  | .memberBody | .recIndex | .memberName | .memberType => memberRow
  | .branchCtor | .branchNames | .term => rawBranch
  | .name | .decreasing | .ty | .code => rawMember
  | .length => ⟨"List",[("length","Int")],fun xs => [.wrap xs.length]⟩

theorem named_projection (f : Field α β) (x : α) :
    f.owner.lookup x f.label = some (.wrap (f.read x)) := by
  cases f <;> rfl

-- Independent execution of arbitrary composed paths. An existential
-- intermediate ties each source-level label lookup to the next receiver.
def Resolves {ρ α : Type} : Path ρ α → ρ → α → Prop
  | .here,r,y => y = r
  | .first,r,y => y = r.1
  | .rest p,r,y => Resolves p r.2 y
  | .field p f,r,y => ∃ x, Resolves p r x ∧ f.owner.lookup x f.label = some (.wrap y)
  | .one,_,y => y = 1
  | .push p a,r,y => ∃ w x, Resolves p r w ∧ Resolves a r x ∧ y = w ++ [Frame.app x]
  | .fresh d,r,y => ∃ i, Resolves d r i ∧ y = Recursive.fresh i
  | .plus d k,r,y => ∃ i j, Resolves d r i ∧ Resolves k r j ∧ y = i+j
  | .close e t,r,y => ∃ c b, Resolves e r c ∧ Resolves t r b ∧ y = ⟨c,b⟩
  | .capture n fs e t,r,y => ∃ a b c d,
      Resolves n r a ∧ Resolves fs r b ∧ Resolves e r c ∧ Resolves t r d ∧ y = ⟨a,b,c,d⟩
  | .define n j t e,r,y => ∃ a b c d,
      Resolves n r a ∧ Resolves j r b ∧ Resolves t r c ∧ Resolves e r d ∧ y = ⟨a,b,c,d⟩
  | .index ds i,r,y => ∃ ms k, Resolves ds r ms ∧ Resolves i r k ∧ y = ms[k]?
  | .find bs key n,r,y => ∃ xs, ∃ f : Branch → String, ∃ name, Resolves bs r xs ∧
      (∀ b, Resolves key b (f b)) ∧ Resolves n r name ∧ y = xs.find? (fun b => f b == name)
  | .params db f alt,r,y => ∃ map name count, Resolves db r map ∧ Resolves f r name ∧
      Resolves alt r count ∧ y = match map name with | some ps => ps.length | none => count

theorem paths_correct (p : Path ρ α) (r : ρ) (y : α) :
    Resolves p r y ↔ y = p.read r := by
  induction p with
  | rest _ ih => simp only [Resolves, ih, Path.read]
  | field p f ih =>
    simp only [Resolves, ih, exists_eq_left, named_projection, Option.some.injEq, Box.wrap.injEq,
      Path.read, true_and, eq_comm]
    exact ⟨eq_of_heq, heq_of_eq⟩
  | find bs key n i j k =>
    have ext (f : Branch → String) : (∀ b, Resolves key b (f b)) ↔ f = key.read := by
      simp only [j, funext_iff]
    simp only [Resolves, ext, i, k, Path.read]
    simp
  | params db f alt i j k =>
    simp [Resolves, i, j, k, Path.read]
    cases db.read r (f.read r) <;> rfl
  | _ => simp [Resolves, Path.read, *]

theorem selected_body (m : Member) :
    Resolves selected.env m m.bodyClosure.capturedEnv ∧
    Resolves selected.body m m.bodyClosure.bodyTerm := by
  rw [paths_correct, paths_correct]
  exact ⟨rfl,rfl⟩

end Tautic.Control.Caller
