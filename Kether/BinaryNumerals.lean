/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.ArithmeticTemplates
public import Kether.OneFormula

/-!
# Uniform binary numeral compiler

This file defines a computable compiler from natural numbers to closed object-language
formulas, following the binary expansion of the input from its most significant bit.
It proves the base equations, the two positive recursion equations, syntactic validity
by a purely syntactic strong induction, and naming completeness in every rank model
`V_γ` with `ω ≤ γ`.
-/

@[expose] public section

namespace Kether

universe u

/-- Uniform binary numeral compiler.  The base cases use the existing formulas for
zero and one; every further binary digit appends a doubling step and, for a `1` digit,
a successor step. -/
def binaryFormula (n : ℕ) : Formula :=
  if n = 0 then
    zeroFormula
  else if n = 1 then
    oneFormula
  else
    let φ := binaryFormula (n / 2)
    let ψ := bindStep φ doubleFormula
    if n % 2 = 0 then
      ψ
    else
      bindStep ψ succFormula
termination_by n
decreasing_by
  have hn : 2 ≤ n := by omega
  exact Nat.div_lt_self (by omega) (by decide)

/-- The compiler outputs `zeroFormula` at the base case `0`. -/
theorem binaryFormula_zero : binaryFormula 0 = zeroFormula := by
  simp [binaryFormula]

/-- The compiler outputs `oneFormula` at the base case `1`. -/
theorem binaryFormula_one : binaryFormula 1 = oneFormula := by
  simp [binaryFormula]

/-- Positive even recursion equation. -/
theorem binaryFormula_even (n : ℕ) (hn : 0 < n) :
    binaryFormula (2 * n) =
      bindStep (binaryFormula n) doubleFormula := by
  rw [binaryFormula]
  have h0 : 2 * n ≠ 0 := by omega
  have h1 : 2 * n ≠ 1 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  have hmod : (2 * n) % 2 = 0 := by omega
  simp only [h0, h1, ite_false, hdiv, hmod, ite_true]

/-- Positive odd recursion equation. -/
theorem binaryFormula_odd (n : ℕ) (hn : 0 < n) :
    binaryFormula (2 * n + 1) =
      bindStep
        (bindStep (binaryFormula n) doubleFormula)
        succFormula := by
  rw [binaryFormula]
  have h0 : 2 * n + 1 ≠ 0 := by omega
  have h1 : 2 * n + 1 ≠ 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  simp only [h0, h1, ite_false, hdiv, hmod, ite_false]

/-- Syntactic validity of every compiled numeral.  This is proved by purely syntactic
strong induction, using the validity of the four templates and of `bindStep`. -/
theorem binaryFormula_valid (n : ℕ) : WellScoped 0 (binaryFormula n) = true := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst n
        simpa only [binaryFormula_zero] using zeroFormula_valid
      · by_cases h1 : n = 1
        · subst n
          simpa only [binaryFormula_one] using oneFormula_valid
        · have hn0 : 0 < n := Nat.pos_of_ne_zero h0
          have hhalfpos : 0 < n / 2 := Nat.div_pos (by omega) (by decide)
          have hhalflt : n / 2 < n := Nat.div_lt_self hn0 (by decide)
          have ih' := ih (n / 2) hhalflt
          by_cases he : n % 2 = 0
          · have heq : n = 2 * (n / 2) := by omega
            rw [heq, binaryFormula_even (n / 2) hhalfpos]
            exact bindStep_wellScoped ih' doubleFormula_valid
          · have hmod1 : n % 2 = 1 := by omega
            have heq : n = 2 * (n / 2) + 1 := by omega
            rw [heq, binaryFormula_odd (n / 2) hhalfpos]
            exact bindStep_wellScoped
              (bindStep_wellScoped ih' doubleFormula_valid) succFormula_valid

/-- Uniform naming completeness: the same compiled formula names `n` in every rank
model `V_γ` with `ω ≤ γ`. -/
theorem binaryFormula_names {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    Name γ hγ (binaryFormula n) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst n
        simpa only [binaryFormula_zero] using
          zeroFormula_names_zero (γ := γ) hγ
      · by_cases h1 : n = 1
        · subst n
          simpa only [binaryFormula_one] using
            oneFormula_names_one (γ := γ) hγ
        · have hn0 : 0 < n := Nat.pos_of_ne_zero h0
          have hhalfpos : 0 < n / 2 := Nat.div_pos (by omega) (by decide)
          have hhalflt : n / 2 < n := Nat.div_lt_self hn0 (by decide)
          have ih' : Name γ hγ (binaryFormula (n / 2)) (n / 2) := ih (n / 2) hhalflt
          by_cases he : n % 2 = 0
          · have heq : n = 2 * (n / 2) := by omega
            have h := name_double (γ := γ) (hγ := hγ) ih'
            rw [heq]
            simpa only [binaryFormula_even (n / 2) hhalfpos] using h
          · have hmod1 : n % 2 = 1 := by omega
            have heq : n = 2 * (n / 2) + 1 := by omega
            have h := name_doubleSucc (γ := γ) (hγ := hγ) ih'
            rw [heq]
            simpa only [binaryFormula_odd (n / 2) hhalfpos] using h

/-! ## Axiom audit -/

#print axioms binaryFormula
#print axioms binaryFormula_zero
#print axioms binaryFormula_one
#print axioms binaryFormula_even
#print axioms binaryFormula_odd
#print axioms binaryFormula_valid
#print axioms binaryFormula_names

end Kether
