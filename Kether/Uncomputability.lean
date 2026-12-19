/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.ComputableRepresent
public import Kether.GrowthTransfer

/-!
# Ultimate dominance over computable functions and uncomputability of `D`

This file records the elementary logarithm budget, the parameter-free dominance
theorem for arbitrary uniformly represented functions, the Level I+ landmark
statements for primitive-recursive and computable functions, and the resulting
uncomputability of the diagonal function `D`.
-/

@[expose] public section

namespace Kether

universe u

/-! ## Elementary logarithm budget -/

/-- For every additive constant `C` there is a positive threshold `L₀` from
which `C + 336 * log₂ L ≤ L`. -/
theorem exists_log_budget_bound (C : ℕ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → C + 336 * Nat.log2 L ≤ L := by
  have hpow : ∀ m : ℕ, 14 ≤ m → 336 * m ≤ 2 ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have h336 : 336 ≤ 2 ^ (m - 1) := by
          have h13 : 336 ≤ 2 ^ 13 := by decide
          exact h13.trans (Nat.pow_le_pow_right (by decide) (by omega))
        have hmpos : 0 < m := by omega
        have hrec : 336 * (m + 1) = 336 * m + 336 := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [hrec]
        calc
          336 * m + 336 ≤ 2 ^ (m - 1) + 336 := Nat.add_le_add_right ih 336
          _ ≤ 2 ^ (m - 1) + 2 ^ (m - 1) := Nat.add_le_add_left h336 _
          _ = 2 ^ (m - 1 + 1) := by
            rw [Nat.pow_succ]
            omega
          _ = 2 ^ (m + 1 - 1) := by
            congr 1
            omega
  let L₀ : ℕ := max (2 * C) (2 ^ 14)
  refine ⟨L₀, ?_, ?_⟩
  · have : 1 ≤ 2 ^ 14 := by decide
    exact this.trans (Nat.le_max_right _ _)
  · intro L hL
    have hLE : 2 * C ≤ L := (Nat.le_max_left _ _).trans hL
    have h14pow : 2 ^ 14 ≤ L := (Nat.le_max_right _ _).trans hL
    have hLne : L ≠ 0 := by omega
    have hlog14 : 14 ≤ Nat.log2 L := (Nat.le_log2 hLne).mpr h14pow
    have hlogpow : 2 ^ Nat.log2 L ≤ L :=
      (Nat.le_log2 (k := Nat.log2 L) hLne).mp le_rfl
    have hbound : 336 * Nat.log2 L ≤ 2 ^ (Nat.log2 L - 1) := hpow _ hlog14
    have hdouble : 2 * (336 * Nat.log2 L) ≤ L := by
      calc
        2 * (336 * Nat.log2 L) ≤ 2 * 2 ^ (Nat.log2 L - 1) :=
          Nat.mul_le_mul_left 2 hbound
        _ = 2 ^ (Nat.log2 L - 1 + 1) := by
          rw [Nat.pow_succ]
          omega
        _ = 2 ^ Nat.log2 L := by
          congr 1
          have : 0 < Nat.log2 L := by omega
          omega
        _ ≤ L := hlogpow
    have hC : C ≤ L / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      omega
    have hlogbudget : 336 * Nat.log2 L ≤ L / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      omega
    have hsum : L / 2 + L / 2 ≤ L := by
      have hmod := Nat.div_add_mod L 2
      omega
    omega

/-! ## Parameter-free dominance over represented functions -/

/-- Every uniformly represented function is eventually strictly dominated by
`D_γ`, with no monotonicity hypothesis and without invoking `D_mono`. -/
theorem D_eventually_dominates_rel
    {R : RelBuilder} {hws : RelWellScoped R} {f : ℕ → ℕ}
    (hrep : RelRepresents.{u} R hws f)
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → f L < D.{u} γ hγ L := by
  let C : ℕ := 26 + (toDepth1 R).len
  obtain ⟨L₀, hL₀pos, hbudget⟩ := exists_log_budget_bound C
  refine ⟨L₀, hL₀pos, ?_⟩
  intro L hL
  have hLpos : 0 < L := lt_of_lt_of_le hL₀pos hL
  let φ : Formula := bindStep (binaryFormula L) (toDepth1 R)
  have hφname : Name γ hγ φ (f L) :=
    name_of_relRepresents (hws := hws) (γ := γ) (hγ := hγ) hrep
      (binaryFormula_names hγ L)
  have hlen : φ.len ≤ L := by
    have hb := hbudget L hL
    have hlenEq : φ.len =
        (binaryFormula L).len + bindXCost 0 (binaryFormula L) +
          (toDepth1 R).len + 2 := bindStep_len _ _
    have hpot := binaryFormula_potential L hLpos
    have hw := binaryTailWeight_le_log2 L
    have hpot' : (binaryFormula L).len + bindXCost 0 (binaryFormula L) =
        24 + 278 * Nat.log2 L + 58 * binaryTailWeight L := by
      have hfold : (binaryFormula L).len + bindXCost 0 (binaryFormula L) =
          bindPotential (binaryFormula L) := rfl
      rw [hfold, hpot, oneFormula_bindPotential]
    have hC : C = 26 + (toDepth1 R).len := rfl
    omega
  exact lt_D_of_name (n := L) hlen hφname

/-! ## Level I+ landmark theorems -/

/-- Every unary primitive-recursive function is eventually strictly dominated
by `D_γ` in every limit model `V_γ` (`ω ≤ γ`). -/
theorem D_eventually_dominates_primrec
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    (f : ℕ → ℕ) (hf : Nat.Primrec f) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → f L < D.{u} γ hγ L := by
  rcases primrec_representable (f := f) hf with ⟨R, hws, hrep⟩
  exact D_eventually_dominates_rel (hws := hws) (hrep := hrep) hγ

/-- Every computable function is eventually strictly dominated by `D_γ` in
every limit model `V_γ` (`ω ≤ γ`). -/
theorem D_eventually_dominates_computable
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    (f : ℕ → ℕ) (hf : Computable f) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → f L < D.{u} γ hγ L := by
  rcases computable_representable.{u} (f := f) hf with ⟨R, hws, hrep⟩
  exact D_eventually_dominates_rel (hws := hws) (hrep := hrep) hγ

/-- `D_γ` is not primitive recursive in any limit model. -/
theorem D_not_primrec
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) :
    ¬ Nat.Primrec (D.{u} γ hγ) := by
  intro hD
  obtain ⟨L₀, hL₀pos, hdom⟩ :=
    D_eventually_dominates_primrec (γ := γ) hγ (D.{u} γ hγ) hD
  exact (lt_irrefl _) (hdom L₀ le_rfl)

/-- `D_γ` is not computable in any limit model. -/
theorem D_not_computable
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) :
    ¬ Computable (D.{u} γ hγ) := by
  intro hD
  obtain ⟨L₀, hL₀pos, hdom⟩ :=
    D_eventually_dominates_computable (γ := γ) hγ (D.{u} γ hγ) hD
  exact (lt_irrefl _) (hdom L₀ le_rfl)

/-- Unconditional `V_ω` form: `D_ω` is not computable. -/
theorem D_omega_not_computable :
    ¬ Computable (D.{0} Ordinal.omega0.{0} le_rfl) :=
  D_not_computable (γ := Ordinal.omega0.{0}) le_rfl

/-! ## Axiom audit -/

#print axioms exists_log_budget_bound
#print axioms D_eventually_dominates_rel
#print axioms D_eventually_dominates_primrec
#print axioms D_eventually_dominates_computable
#print axioms D_not_primrec
#print axioms D_not_computable
#print axioms D_omega_not_computable

end Kether
