/- Shared control flow. Each input is a pure Boolean observation made by the
   caller. Lean evaluates the rules on Bool. Generate.lean interprets the
   very same terms as parenthesized Scala expressions. -/
namespace Tautic.Policy

class Ops (B : Type) where
  both : B → B → B
  either : B → B → B
  neg : B → B

open Ops
instance : Ops Bool := ⟨and, or, not⟩

variable {B : Type} [Ops B]

def levelOK (negative exhausted : B) := neg (either negative exhausted)

def elimination (sourceProp targetProp singleton : B) :=
  either (either (neg sourceProp) targetProp) singleton

def singletonField (proof forced : B) := either proof forced

def primitiveBool (small closed trueFalse falseTrue : B) :=
  both (both small closed) (either trueFalse falseTrue)

def primitiveEq (prop canonicalParams canonicalIndex onlyRefl : B) :=
  both (both prop canonicalParams) (both canonicalIndex onlyRefl)

def recursiveChild (sameFamily tracked recursiveField : B) :=
  both (both sameFamily tracked) recursiveField

def linearImplication (zeroCoefficients positiveConstant sameCoefficients enoughSlack : B) :=
  either (both zeroCoefficients positiveConstant) (both sameCoefficients enoughSlack)

end Tautic.Policy
