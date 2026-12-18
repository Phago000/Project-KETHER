/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.BinaryNumerals

/-!
# Exact binding potentials and logarithmic binary lengths

This file defines the binding potential `P(φ) = |φ| + C₀(φ)` and the binary tail
Hamming weight `W(n)`.  It proves the general potential recursion for `bindStep`,
the exact potential increments `58` (successor) and `278` (doubling), the
logarithmic potential and length formulas for `binaryFormula`, the residual
binding costs `24` and `6`, the sharp power-of-two formula, and a uniform budget
for every natural number below a power of two.
-/

@[expose] public section

namespace Kether

/-- Binding potential `P(φ) = |φ| + C₀(φ)`. -/
def bindPotential (φ : Formula) : ℕ := φ.len + bindXCost 0 φ

/-- Binary tail Hamming weight: the number of `1` bits after the most significant
`1` bit.  It depends only on the natural number, not on any formula. -/
def binaryTailWeight (n : ℕ) : ℕ :=
  if n < 2 then
    0
  else
    binaryTailWeight (n / 2) + n % 2
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by decide)

/-! ## General potential calculus -/

/-- General binding-step potential formula. -/
theorem bindPotential_bindStep (φ R : Formula) :
    bindPotential (bindStep φ R) =
      bindPotential φ + 2 + R.len + bindXCost 1 R := by
  unfold bindPotential
  rw [bindStep_len, bindStep_cost]
  omega

/-- Exact successor potential increment. -/
theorem bindPotential_succ (φ : Formula) :
    bindPotential (bindStep φ succFormula) = bindPotential φ + 58 := by
  unfold bindPotential
  rw [bindStep_len, bindStep_cost, succFormula_len, succFormula_bindXCost]

/-- Exact doubling potential increment. -/
theorem bindPotential_double (φ : Formula) :
    bindPotential (bindStep φ doubleFormula) = bindPotential φ + 278 := by
  unfold bindPotential
  rw [bindStep_len, bindStep_cost, doubleFormula_len, doubleFormula_bindXCost]

/-! ## Binary tail weight and the logarithm -/

/-- The tail weight of zero is zero. -/
theorem binaryTailWeight_zero : binaryTailWeight 0 = 0 := by
  simp [binaryTailWeight]

/-- The tail weight of one is zero. -/
theorem binaryTailWeight_one : binaryTailWeight 1 = 0 := by
  simp [binaryTailWeight]

/-- Even recursion for the tail weight. -/
theorem binaryTailWeight_even (n : ℕ) (hn : 0 < n) :
    binaryTailWeight (2 * n) = binaryTailWeight n := by
  have hnot : ¬ 2 * n < 2 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  have hmod : (2 * n) % 2 = 0 := by omega
  conv_lhs => rw [binaryTailWeight]
  simp only [hnot, ite_false, hdiv, hmod, add_zero]

/-- Odd recursion for the tail weight. -/
theorem binaryTailWeight_odd (n : ℕ) (hn : 0 < n) :
    binaryTailWeight (2 * n + 1) = binaryTailWeight n + 1 := by
  have hnot : ¬ 2 * n + 1 < 2 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  conv_lhs => rw [binaryTailWeight]
  simp only [hnot, ite_false, hdiv, hmod]

/-- Self-contained even `Nat.log2` recursion, derived from `Nat.log2_def`. -/
private theorem log2_two_mul_of_pos (n : ℕ) (hn : 0 < n) :
    Nat.log2 (2 * n) = Nat.log2 n + 1 := by
  rw [Nat.log2_def (2 * n)]
  have hge : 2 ≤ 2 * n := by omega
  simp only [hge, ite_true]
  have hdiv : (2 * n) / 2 = n := by omega
  rw [hdiv]

/-- Self-contained odd `Nat.log2` recursion, derived from `Nat.log2_def`. -/
private theorem log2_two_add_one_of_pos (n : ℕ) (hn : 0 < n) :
    Nat.log2 (2 * n + 1) = Nat.log2 n + 1 := by
  rw [Nat.log2_def (2 * n + 1)]
  have hge : 2 ≤ 2 * n + 1 := by omega
  simp only [hge, ite_true]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hdiv]

private theorem binaryTailWeight_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    binaryTailWeight n = binaryTailWeight (n / 2) + n % 2 := by
  conv_lhs => rw [binaryTailWeight]
  simp only [show ¬ n < 2 by omega, ite_false]

/-- The tail Hamming weight never exceeds the binary logarithm. -/
theorem binaryTailWeight_le_log2 (n : ℕ) :
    binaryTailWeight n ≤ Nat.log2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h2 : n < 2
      · have hcases : n = 0 ∨ n = 1 := by omega
        rcases hcases with rfl | rfl
        · rw [binaryTailWeight_zero]
          exact Nat.zero_le _
        · rw [binaryTailWeight_one]
          exact Nat.zero_le _
      · have hle : 2 ≤ n := by omega
        have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (n / 2) hlt
        have hw := binaryTailWeight_eq_of_two_le hle
        have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
          rw [Nat.log2_def n]
          simp only [hle, ite_true]
        have hmod : n % 2 ≤ 1 := by
          have hltmod := Nat.mod_lt n (by decide : 0 < 2)
          omega
        rw [hw, hlog]
        omega

/-! ## Exact potential and length of the binary compiler -/

/-- Exact potential of the binary compiler for every positive input. -/
theorem binaryFormula_potential (n : ℕ) (hn : 0 < n) :
    bindPotential (binaryFormula n) =
      bindPotential oneFormula +
      278 * Nat.log2 n +
      58 * binaryTailWeight n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h1 : n = 1
      · subst n
        have hlog1 : Nat.log2 1 = 0 := by
          rw [Nat.log2_def 1]
          decide
        rw [binaryFormula_one, binaryTailWeight_one, hlog1]
        omega
      · have hn2 : 2 ≤ n := by omega
        have hhalfpos : 0 < n / 2 := Nat.div_pos (by omega) (by decide)
        have hhalflt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have ih' := ih (n / 2) hhalflt hhalfpos
        by_cases he : n % 2 = 0
        · have heq : n = 2 * (n / 2) := by omega
          have hfun : binaryFormula n =
              bindStep (binaryFormula (n / 2)) doubleFormula := by
            calc
              binaryFormula n = binaryFormula (2 * (n / 2)) :=
                congrArg binaryFormula heq
              _ = bindStep (binaryFormula (n / 2)) doubleFormula :=
                binaryFormula_even (n / 2) hhalfpos
          have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
            calc
              Nat.log2 n = Nat.log2 (2 * (n / 2)) := congrArg Nat.log2 heq
              _ = Nat.log2 (n / 2) + 1 :=
                log2_two_mul_of_pos (n / 2) hhalfpos
          have hw : binaryTailWeight n = binaryTailWeight (n / 2) := by
            calc
              binaryTailWeight n = binaryTailWeight (2 * (n / 2)) :=
                congrArg binaryTailWeight heq
              _ = binaryTailWeight (n / 2) :=
                binaryTailWeight_even (n / 2) hhalfpos
          rw [hfun, hlog, hw, bindPotential_double, ih']
          omega
        · have hmod1 : n % 2 = 1 := by omega
          have heq : n = 2 * (n / 2) + 1 := by omega
          have hfun : binaryFormula n =
              bindStep
                (bindStep (binaryFormula (n / 2)) doubleFormula)
                succFormula := by
            calc
              binaryFormula n = binaryFormula (2 * (n / 2) + 1) :=
                congrArg binaryFormula heq
              _ = bindStep
                    (bindStep (binaryFormula (n / 2)) doubleFormula)
                    succFormula :=
                binaryFormula_odd (n / 2) hhalfpos
          have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
            calc
              Nat.log2 n = Nat.log2 (2 * (n / 2) + 1) := congrArg Nat.log2 heq
              _ = Nat.log2 (n / 2) + 1 :=
                log2_two_add_one_of_pos (n / 2) hhalfpos
          have hw : binaryTailWeight n = binaryTailWeight (n / 2) + 1 := by
            calc
              binaryTailWeight n = binaryTailWeight (2 * (n / 2) + 1) :=
                congrArg binaryTailWeight heq
              _ = binaryTailWeight (n / 2) + 1 :=
                binaryTailWeight_odd (n / 2) hhalfpos
          rw [hfun, hlog, hw, bindPotential_succ, bindPotential_double, ih']
          omega

/-- The outermost digit determines the residual binding cost. -/
theorem binaryFormula_bindXCost (n : ℕ) (hn : 2 ≤ n) :
    bindXCost 0 (binaryFormula n) =
      if n % 2 = 0 then 24 else 6 := by
  have hmpos : 0 < n / 2 := Nat.div_pos (by omega) (by decide)
  by_cases he : n % 2 = 0
  · have heq : n = 2 * (n / 2) := by omega
    have hmod : (2 * (n / 2)) % 2 = 0 := by omega
    rw [heq, binaryFormula_even (n / 2) hmpos, bindStep_cost,
      doubleFormula_bindXCost]
    simp only [hmod, ite_true]
  · have heq : n = 2 * (n / 2) + 1 := by omega
    have hmod : (2 * (n / 2) + 1) % 2 ≠ 0 := by omega
    rw [heq, binaryFormula_odd (n / 2) hmpos, bindStep_cost,
      succFormula_bindXCost]
    simp only [hmod, ite_false]

/-- Exact length of the binary compiler in terms of the binding potential. -/
theorem binaryFormula_len_exact (n : ℕ) (hn : 2 ≤ n) :
    (binaryFormula n).len =
      bindPotential oneFormula +
      278 * Nat.log2 n +
      58 * binaryTailWeight n -
      (if n % 2 = 0 then 24 else 6) := by
  have hp := binaryFormula_potential n (by omega)
  have hc := binaryFormula_bindXCost n hn
  unfold bindPotential at hp ⊢
  rw [hc] at hp
  by_cases he : n % 2 = 0
  · simp only [he, ite_true] at hp ⊢
    omega
  · simp only [he, ite_false] at hp ⊢
    omega

/-- Logarithmic length upper bound for every positive input. -/
theorem binaryFormula_len_le (n : ℕ) (hn : 0 < n) :
    (binaryFormula n).len ≤
      bindPotential oneFormula +
      336 * Nat.log2 n := by
  have hp := binaryFormula_potential n hn
  have hw := binaryTailWeight_le_log2 n
  have hlen : (binaryFormula n).len ≤ bindPotential (binaryFormula n) := by
    unfold bindPotential
    omega
  calc
    (binaryFormula n).len ≤ bindPotential (binaryFormula n) := hlen
    _ = bindPotential oneFormula +
        278 * Nat.log2 n + 58 * binaryTailWeight n := hp
    _ ≤ bindPotential oneFormula + 336 * Nat.log2 n := by omega

private theorem binaryTailWeight_two_pow (j : ℕ) : binaryTailWeight (2 ^ j) = 0 := by
  induction j with
  | zero => exact binaryTailWeight_one
  | succ j ih =>
      have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, binaryTailWeight_even _ hpos, ih]

/-- Exact length formula along the powers of two. -/
theorem binaryFormula_len_two_pow (k : ℕ) :
    (binaryFormula (2 ^ (k + 1))).len =
      bindPotential oneFormula + 254 + 278 * k := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hn : 2 ≤ 2 ^ (k + 1) := by
    rw [hpow]
    omega
  have hlog : Nat.log2 (2 ^ (k + 1)) = k + 1 := by
    rw [Nat.log2_two_pow]
  have hw : binaryTailWeight (2 ^ (k + 1)) = 0 :=
    binaryTailWeight_two_pow (k + 1)
  have hmod : (2 ^ (k + 1)) % 2 = 0 := by
    rw [hpow]
    omega
  rw [binaryFormula_len_exact (2 ^ (k + 1)) hn, hlog, hw]
  simp only [hmod, ite_true]
  omega

/-- Uniform length budget for all inputs below `2^(k+1)`, including zero. -/
theorem binaryFormula_len_of_lt_pow (n k : ℕ)
    (hn : n < 2 ^ (k + 1)) :
    (binaryFormula n).len ≤
      max zeroFormula.len
        (bindPotential oneFormula + 336 * k) := by
  by_cases hn0 : n = 0
  · subst n
    rw [binaryFormula_zero, zeroFormula_len]
    exact Nat.le_max_left _ _
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hlog : Nat.log2 n ≤ k := by
      have hlt : Nat.log2 n < k + 1 :=
        (Nat.log2_lt (n := n) (k := k + 1) hn0).mpr hn
      omega
    have hmain := binaryFormula_len_le n hpos
    calc
      (binaryFormula n).len ≤
          bindPotential oneFormula + 336 * Nat.log2 n := hmain
      _ ≤ bindPotential oneFormula + 336 * k := by omega
      _ ≤ max zeroFormula.len
          (bindPotential oneFormula + 336 * k) := Nat.le_max_right _ _

/-- Certified base constant `B = P(oneFormula) = 24`, with zero axiom dependencies. -/
theorem oneFormula_bindPotential : bindPotential oneFormula = 24 := by
  decide

/-! ## Axiom audit -/

#print axioms bindPotential
#print axioms binaryTailWeight
#print axioms bindPotential_bindStep
#print axioms bindPotential_succ
#print axioms bindPotential_double
#print axioms binaryTailWeight_zero
#print axioms binaryTailWeight_one
#print axioms binaryTailWeight_even
#print axioms binaryTailWeight_odd
#print axioms binaryTailWeight_le_log2
#print axioms binaryFormula_potential
#print axioms binaryFormula_bindXCost
#print axioms binaryFormula_len_exact
#print axioms binaryFormula_len_le
#print axioms binaryFormula_len_two_pow
#print axioms binaryFormula_len_of_lt_pow
#print axioms oneFormula_bindPotential

end Kether
