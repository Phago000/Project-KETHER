/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.RelationBuilders
public import Kether.BinaryDiagonal
public import Mathlib.Logic.Function.Iterate

/-!
# Universal dual-mode diagonal growth transfer

This file defines the meta-level finite iteration `iterBindStep` and transfers
growth of represented functions to the diagonal function `D`, in both the
exponential-parameter mode (powers of two) and the finite iterated-binding
mode.  No monotonicity of `f` or of `D` is assumed.
-/

@[expose] public section

namespace Kether

universe u

/-- Prepend `R` to `φ` exactly `k` times at the meta level. -/
def iterBindStep (φ R : Formula) : ℕ → Formula
  | 0 => φ
  | k + 1 => bindStep (iterBindStep φ R k) R

/-! ## Exponential-parameter mode -/

/-- Potential of the binary compiler at powers of two. -/
theorem binaryFormula_potential_two_pow (k : ℕ) :
    bindPotential (binaryFormula (2 ^ k)) = 24 + 278 * k := by
  induction k with
  | zero =>
      rw [pow_zero, binaryFormula_one, oneFormula_bindPotential]
  | succ k ih =>
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, binaryFormula_even (2 ^ k) hpos, bindPotential_double, ih]
      omega

/-- Exact length after one binding step applied to `Bin(2^k)`. -/
theorem bindStep_binary_two_pow_len (R : Formula) (k : ℕ) :
    (bindStep (binaryFormula (2 ^ k)) R).len =
      26 + R.len + 278 * k := by
  rw [bindStep_len]
  have hP := binaryFormula_potential_two_pow k
  unfold bindPotential at hP
  omega

/-- Exponential-parameter diagonal lower bound from a uniform step-growth law. -/
theorem D_gt_of_step_two_pow
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    {R : Formula}
    {f : ℕ → ℕ}
    (hstep : ∀ {φ : Formula} {n : ℕ}, Name γ hγ φ n →
      Name γ hγ (bindStep φ R) (f n))
    (k : ℕ) :
    f (2 ^ k) <
      D γ hγ (26 + R.len + 278 * k) := by
  have hname : Name γ hγ (bindStep (binaryFormula (2 ^ k)) R) (f (2 ^ k)) :=
    hstep (binaryFormula_names hγ (2 ^ k))
  have hlen := bindStep_binary_two_pow_len R k
  exact lt_D_of_name (n := 26 + R.len + 278 * k) (le_of_eq hlen) hname

/-- Exponential-parameter diagonal lower bound for any sufficiently large budget. -/
theorem D_gt_of_step_budget
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    {R : Formula}
    {f : ℕ → ℕ}
    (hstep : ∀ {φ : Formula} {n : ℕ}, Name γ hγ φ n →
      Name γ hγ (bindStep φ R) (f n))
    (L : ℕ)
    (hL : 26 + R.len ≤ L) :
    f (2 ^ ((L - (26 + R.len)) / 278)) <
      D γ hγ L := by
  set A := 26 + R.len
  let k := (L - A) / 278
  have hLA : A ≤ L := by
    simpa only [A] using hL
  have hmul : 278 * k ≤ L - A := Nat.mul_div_le (L - A) 278
  have hlen : (bindStep (binaryFormula (2 ^ k)) R).len ≤ L := by
    rw [bindStep_binary_two_pow_len R k]
    change A + 278 * k ≤ L
    calc
      A + 278 * k ≤ A + (L - A) := Nat.add_le_add_left hmul A
      _ = L := Nat.add_sub_of_le hLA
  have hname : Name γ hγ (bindStep (binaryFormula (2 ^ k)) R) (f (2 ^ k)) :=
    hstep (binaryFormula_names hγ (2 ^ k))
  have hlt : f (2 ^ k) < D γ hγ L := lt_D_of_name hlen hname
  simpa only [k] using hlt

/-- Logarithmic-budget diagonal lower bound from a uniform step-growth law. -/
theorem D_gt_of_step_log_budget
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    {R : Formula}
    {f : ℕ → ℕ}
    (hstep : ∀ {φ : Formula} {n : ℕ}, Name γ hγ φ n →
      Name γ hγ (bindStep φ R) (f n))
    (n : ℕ)
    (hn : 0 < n) :
    f n <
      D γ hγ (26 + R.len + 336 * Nat.log2 n) := by
  have hP := binaryFormula_potential n hn
  rw [oneFormula_bindPotential] at hP
  have hW := binaryTailWeight_le_log2 n
  have hPle : bindPotential (binaryFormula n) ≤ 24 + 336 * Nat.log2 n := by
    omega
  have hlen : (bindStep (binaryFormula n) R).len ≤
      26 + R.len + 336 * Nat.log2 n := by
    rw [bindStep_len]
    unfold bindPotential at hPle
    omega
  have hname : Name γ hγ (bindStep (binaryFormula n) R) (f n) :=
    hstep (binaryFormula_names hγ n)
  exact lt_D_of_name hlen hname

/-! ## Iterated-binding mode -/

/-- Iterated binding preserves naming, with the function iterated in the same
direction. -/
theorem iterBindStep_names
    {γ : Ordinal.{u}}
    {hγ : Ordinal.omega0 ≤ γ}
    {φ R : Formula}
    {f : ℕ → ℕ}
    {n : ℕ}
    (hφ : Name γ hγ φ n)
    (hstep : ∀ {ψ : Formula} {m : ℕ},
      Name γ hγ ψ m →
      Name γ hγ (bindStep ψ R) (f m))
    (k : ℕ) :
    Name γ hγ
      (iterBindStep φ R k)
      ((f^[k]) n) := by
  induction k with
  | zero =>
      simpa only [iterBindStep, Function.iterate_zero_apply] using hφ
  | succ k ih =>
      have h := hstep ih
      simpa only [iterBindStep, Function.iterate_succ_apply'] using h

/-- Exact potential of the meta-level iterated binding. -/
theorem bindPotential_iterBindStep
    (φ R : Formula)
    (k : ℕ) :
    bindPotential (iterBindStep φ R k) =
      bindPotential φ +
      k * (2 + R.len + bindXCost 1 R) := by
  induction k with
  | zero =>
      simp [iterBindStep]
  | succ k ih =>
      rw [show iterBindStep φ R (k + 1) = bindStep (iterBindStep φ R k) R from rfl]
      rw [bindPotential_bindStep, ih, Nat.succ_mul]
      omega

/-- Diagonal lower bound for meta-level iterated binding starting at `1`. -/
theorem D_gt_of_step_iter
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    {R : Formula}
    {f : ℕ → ℕ}
    (hstep : ∀ {φ : Formula} {n : ℕ}, Name γ hγ φ n →
      Name γ hγ (bindStep φ R) (f n))
    (k : ℕ) :
    (f^[k]) 1 <
      D γ hγ
        (24 + k * (2 + R.len + bindXCost 1 R)) := by
  have hname : Name γ hγ (iterBindStep oneFormula R k) ((f^[k]) 1) :=
    iterBindStep_names (γ := γ) (hγ := hγ) (oneFormula_names_one hγ) hstep k
  have hP := bindPotential_iterBindStep oneFormula R k
  rw [oneFormula_bindPotential] at hP
  have hlen : (iterBindStep oneFormula R k).len ≤
      24 + k * (2 + R.len + bindXCost 1 R) := by
    have hle : (iterBindStep oneFormula R k).len ≤
        bindPotential (iterBindStep oneFormula R k) := by
      unfold bindPotential
      omega
    omega
  exact lt_D_of_name hlen hname

/-- Budget version of iterated-binding growth transfer, with no external
positivity assumption on the step cost. -/
theorem D_gt_of_step_iter_budget
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    {R : Formula}
    {f : ℕ → ℕ}
    (hstep : ∀ {φ : Formula} {n : ℕ}, Name γ hγ φ n →
      Name γ hγ (bindStep φ R) (f n))
    (L : ℕ)
    (hL : 24 ≤ L) :
    (f^[((L - 24) /
      (2 + R.len + bindXCost 1 R))]) 1 <
      D γ hγ L := by
  set Δ := 2 + R.len + bindXCost 1 R
  let k := (L - 24) / Δ
  have hk : k * Δ ≤ L - 24 := Nat.div_mul_le_self (L - 24) Δ
  have h24 : 24 + (L - 24) = L := Nat.add_sub_of_le hL
  have hname : Name γ hγ (iterBindStep oneFormula R k) ((f^[k]) 1) :=
    iterBindStep_names (γ := γ) (hγ := hγ) (oneFormula_names_one hγ) hstep k
  have hP := bindPotential_iterBindStep oneFormula R k
  rw [oneFormula_bindPotential] at hP
  change bindPotential (iterBindStep oneFormula R k) = 24 + k * Δ at hP
  have hlen : (iterBindStep oneFormula R k).len ≤ L := by
    have hle : (iterBindStep oneFormula R k).len ≤
        bindPotential (iterBindStep oneFormula R k) := by
      unfold bindPotential
      omega
    have hbudget : 24 + k * Δ ≤ L := by
      calc
        24 + k * Δ ≤ 24 + (L - 24) := Nat.add_le_add_left hk 24
        _ = L := h24
    omega
  have hlt : (f^[k]) 1 < D γ hγ L := lt_D_of_name hlen hname
  simpa only [k] using hlt

/-! ## Wrappers for actual relation builders -/

/-- Exponential-parameter lower bound for any represented function. -/
theorem D_gt_of_rel_two_pow
    {R : RelBuilder}
    {hws : RelWellScoped R}
    {f : ℕ → ℕ}
    (hrep : RelRepresents.{u} R hws f)
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    (k : ℕ) :
    f (2 ^ k) <
      D γ hγ
        (26 + (toDepth1 R).len + 278 * k) := by
  have hstep : ∀ {φ : Formula} {n : ℕ}, Name γ hγ φ n →
      Name γ hγ (bindStep φ (toDepth1 R)) (f n) :=
    fun hφ => name_of_relRepresents (hws := hws) (γ := γ) (hγ := hγ) hrep hφ
  exact D_gt_of_step_two_pow (γ := γ) hγ hstep k

/-- Budget version of exponential-parameter lower bound for a represented
function. -/
theorem D_gt_of_rel_budget
    {R : RelBuilder}
    {hws : RelWellScoped R}
    {f : ℕ → ℕ}
    (hrep : RelRepresents.{u} R hws f)
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    (L : ℕ)
    (hL : 26 + (toDepth1 R).len ≤ L) :
    f (2 ^ ((L - (26 + (toDepth1 R).len)) / 278)) <
      D γ hγ L := by
  have hstep : ∀ {φ : Formula} {n : ℕ}, Name γ hγ φ n →
      Name γ hγ (bindStep φ (toDepth1 R)) (f n) :=
    fun hφ => name_of_relRepresents (hws := hws) (γ := γ) (hγ := hγ) hrep hφ
  exact D_gt_of_step_budget (γ := γ) hγ hstep L hL

/-- Budget version of iterated-binding lower bound for a represented function. -/
theorem D_gt_of_rel_iter_budget
    {R : RelBuilder}
    {hws : RelWellScoped R}
    {f : ℕ → ℕ}
    (hrep : RelRepresents.{u} R hws f)
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    (L : ℕ)
    (hL : 24 ≤ L) :
    (f^[((L - 24) /
      (2 + (toDepth1 R).len +
        bindXCost 1 (toDepth1 R)))]) 1 <
      D γ hγ L := by
  have hstep : ∀ {φ : Formula} {n : ℕ}, Name γ hγ φ n →
      Name γ hγ (bindStep φ (toDepth1 R)) (f n) :=
    fun hφ => name_of_relRepresents (hws := hws) (γ := γ) (hγ := hγ) hrep hφ
  exact D_gt_of_step_iter_budget (γ := γ) hγ hstep L hL

/-! ## Axiom audit -/

#print axioms iterBindStep
#print axioms binaryFormula_potential_two_pow
#print axioms bindStep_binary_two_pow_len
#print axioms D_gt_of_step_two_pow
#print axioms D_gt_of_step_budget
#print axioms D_gt_of_step_log_budget
#print axioms iterBindStep_names
#print axioms bindPotential_iterBindStep
#print axioms D_gt_of_step_iter
#print axioms D_gt_of_step_iter_budget
#print axioms D_gt_of_rel_two_pow
#print axioms D_gt_of_rel_budget
#print axioms D_gt_of_rel_iter_budget

end Kether
