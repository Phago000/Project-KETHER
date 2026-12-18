/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.BinaryCosts
public import Kether.Diagonal

/-!
# Explicit exponential lower bounds for the diagonal function

This file transfers the naming completeness and length bounds for the binary
compiler to the existing diagonal function `D` of `Kether.Diagonal`.  It does not
redefine the candidate set or `D`.  The budget convention of `Candidates` is the
non-strict one `|φ| ≤ L`, so the constants are `254` and `278`.
-/

@[expose] public section

namespace Kether

universe u

/-- Binary naming bridge: every natural whose compiler fits the budget is strictly
below the diagonal value. -/
theorem D_gt_binary_of_len_le {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {n L : ℕ} (hlen : (binaryFormula n).len ≤ L) : n < D γ hγ L :=
  lt_D_of_name (n := L) hlen (binaryFormula_names hγ n)

/-- Logarithmic-budget lower bound for every positive natural. -/
theorem D_gt_binary_log_budget {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    (n : ℕ) (hn : 0 < n) :
    n < D γ hγ (bindPotential oneFormula + 336 * Nat.log2 n) :=
  D_gt_binary_of_len_le hγ (binaryFormula_len_le n hn)

/-- Parametric exponential lower bound along the exact power-of-two sequence,
with the sharp increment `278`. -/
theorem D_gt_two_pow_binary {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (k : ℕ) :
    2 ^ (k + 1) < D γ hγ (bindPotential oneFormula + 254 + 278 * k) :=
  D_gt_binary_of_len_le hγ (le_of_eq (binaryFormula_len_two_pow k))

/-- Exponential lower bound for every budget at least `P(oneFormula) + 254`. -/
theorem D_gt_exp_of_budget {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (L : ℕ)
    (hL : bindPotential oneFormula + 254 ≤ L) :
    2 ^ ((L - (bindPotential oneFormula + 254)) / 278 + 1) < D γ hγ L := by
  set A := bindPotential oneFormula + 254
  let k := (L - A) / 278
  have hLA : A ≤ L := by
    simpa only [A] using hL
  have hmul : 278 * k ≤ L - A :=
    Nat.mul_div_le (L - A) 278
  have hlen : (binaryFormula (2 ^ (k + 1))).len ≤ L := by
    rw [binaryFormula_len_two_pow k]
    calc
      A + 278 * k ≤ A + (L - A) := Nat.add_le_add_left hmul A
      _ = L := Nat.add_sub_of_le hLA
  have hlt : 2 ^ (k + 1) < D γ hγ L :=
    D_gt_binary_of_len_le hγ hlen
  simpa only [k] using hlt

/-! ## Axiom audit -/

#print axioms D_gt_binary_of_len_le
#print axioms D_gt_binary_log_budget
#print axioms D_gt_two_pow_binary
#print axioms D_gt_exp_of_budget

end Kether
