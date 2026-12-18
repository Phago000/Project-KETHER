import Mathlib.ModelTheory.Semantics
import Mathlib.SetTheory.ZFC.VonNeumann

namespace Kether

theorem first_signature (n : ℕ) :
    n < n + 1 :=
  Nat.lt_succ_self n

#print axioms first_signature
#check ZFSet.vonNeumann
#check FirstOrder.Language.BoundedFormula

end Kether
