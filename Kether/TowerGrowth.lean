/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.ObjectIteration
public import Kether.GrowthTransfer

/-!
# Object-language exponential, power tower and super-exponential diagonal bounds

This file defines the object-language exponentiation builder `exp2At`, the
natural-number power tower `tower2`, and the object-language tower builder
`tower2At`.  Using the compositional costs of `iterOneAt` and the uniform
representation theorem, it transfers their growth to diagonal lower bounds,
including iterated tower budgets and concrete small-input regressions.
-/

@[expose] public section

namespace Kether

universe u

/-! ## Definitions and measured constants -/

/-- Object-language exponentiation `n ↦ 2^n`, obtained by iterating doubling
from the fixed initial value `1`. -/
def exp2At : RelBuilder := iterOneAt doubleAt

/-- The natural-number power tower of twos: `tower2 0 = 1`,
`tower2 (n+1) = 2 ^ tower2 n`. -/
def tower2 : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.pow 2 (tower2 n)

/-- Object-language tower builder, obtained by iterating `exp2At` from `1`. -/
def tower2At : RelBuilder := iterOneAt exp2At

/-- Measured depth-one symbol length of `exp2At`. -/
def L_exp : ℕ := 1865

/-- Measured depth-one binding cost of `exp2At`. -/
def B_exp : ℕ := 16

/-- Measured depth-one symbol length of `tower2At`. -/
def L_tow : ℕ := 3480

/-- Measured depth-one binding cost of `tower2At`. -/
def B_tow : ℕ := 16

private theorem encodeVar_b_z_length :
    (encodeVar (.b .z)).length = 2 := by
  rfl

private theorem encodeVar_b_s_length (i : Index) :
    (encodeVar (.b (.s i))).length =
      (encodeVar (.b i)).length + 1 := by
  rfl

private theorem liftVar_bound_eq (i : Index) :
    liftVar (.b i) = .b (.s i) := by
  rfl

private theorem bindXVarCost_bound' (d : ℕ) (i : Index) :
    bindXVarCost d (.b i) = 0 := rfl

/-! ## Elementary tower laws -/

/-- `tower2` at zero. -/
theorem tower2_zero : tower2 0 = 1 := rfl

/-- `tower2` at a successor. -/
theorem tower2_succ (n : ℕ) : tower2 (n + 1) = 2 ^ tower2 n := rfl

/-- Small values of the power tower. -/
theorem tower2_small :
    tower2 0 = 1 ∧ tower2 1 = 2 ∧ tower2 2 = 4 ∧
      tower2 3 = 16 ∧ tower2 4 = 65536 := by
  decide

/-- Iterating `m ↦ 2^m` from `1` yields `tower2`. -/
theorem iterate_two_pow_one (n : ℕ) :
    ((fun m : ℕ => 2 ^ m)^[n]) 1 = tower2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl

/-- Iterating doubling from `1` yields `2^n`. -/
private theorem iterate_double_one (n : ℕ) :
    ((fun m : ℕ => 2 * m)^[n]) 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_comm]

/-! ## Representation and exact costs -/

/-- `exp2At` is uniformly well-scoped. -/
theorem exp2At_relWellScoped : RelWellScoped exp2At :=
  iterOneAt_relWellScoped doubleAt_relWellScoped

/-- `exp2At` represents `n ↦ 2^n` at arbitrary depth and in every `V_γ`, `ω ≤ γ`. -/
theorem exp2At_represents :
    RelRepresents.{u} exp2At exp2At_relWellScoped (fun n => 2 ^ n) := by
  intro γ hγ d i o hi ho a env n hin
  have h := iterOneAt_represents (hws := doubleAt_relWellScoped) doubleAt_represents
    (γ := γ) hγ (d := d) (i := i) (o := o) hi ho a env n hin
  simpa only [exp2At, iterate_double_one] using h

/-- Exact length of the actual inner argument `exp2At (b 1) (b 0)` of `tower2At`. -/
theorem exp2At_bound_len :
    (exp2At (.b (.s .z)) (.b .z)).len = 1888 := by
  simp only [exp2At, iterOneAt_len, doubleAt_bound_len, encodeVar_b_z_length,
    encodeVar_b_s_length, liftVar_bound_eq, Function.iterate_succ_apply',
    Function.iterate_zero_apply]

/-- The actual inner argument `exp2At (b 1) (b 0)` incurs no binding cost at any depth. -/
theorem exp2At_bound_bindXCost (d : ℕ) :
    bindXCost d (exp2At (.b (.s .z)) (.b .z)) = 0 := by
  simp only [exp2At, iterOneAt_bindXCost, doubleAt_bound_bindXCost,
    bindXVarCost_bound']

/-- Depth-one length of `exp2At`, cross-checked against `L_exp`. -/
theorem toDepth1_exp2At_len :
    (toDepth1 exp2At).len = L_exp := by
  simp only [exp2At, toDepth1_iterOneAt_len, doubleAt_bound_len, L_exp]

/-- Depth-one binding cost of `exp2At`, cross-checked against `B_exp`. -/
theorem toDepth1_exp2At_bindXCost :
    bindXCost 1 (toDepth1 exp2At) = B_exp := by
  simp only [exp2At, toDepth1_iterOneAt_bindXCost, doubleAt_bound_bindXCost,
    B_exp]

/-- `tower2At` is uniformly well-scoped. -/
theorem tower2At_relWellScoped : RelWellScoped tower2At :=
  iterOneAt_relWellScoped exp2At_relWellScoped

/-- `tower2At` represents the power tower `tower2`. -/
theorem tower2At_represents :
    RelRepresents.{u} tower2At tower2At_relWellScoped tower2 := by
  intro γ hγ d i o hi ho a env n hin
  have h := iterOneAt_represents (hws := exp2At_relWellScoped) exp2At_represents
    (γ := γ) hγ (d := d) (i := i) (o := o) hi ho a env n hin
  simpa only [tower2At, iterate_two_pow_one] using h

/-- Depth-one length of `tower2At`, cross-checked against `L_tow`. -/
theorem toDepth1_tower2At_len :
    (toDepth1 tower2At).len = L_tow := by
  simp only [tower2At, toDepth1_iterOneAt_len, exp2At_bound_len, L_tow]

/-- Depth-one binding cost of `tower2At`, cross-checked against `B_tow`. -/
theorem toDepth1_tower2At_bindXCost :
    bindXCost 1 (toDepth1 tower2At) = B_tow := by
  simp only [tower2At, toDepth1_iterOneAt_bindXCost, exp2At_bound_bindXCost,
    B_tow]

/-! ## Diagonal lower bounds -/

/-- Double-exponential lower bound at the exact exponent budget. -/
theorem D_gt_two_pow_two_pow
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (k : ℕ) :
    2 ^ (2 ^ k) < D γ hγ (26 + L_exp + 278 * k) := by
  have h := D_gt_of_rel_two_pow (hws := exp2At_relWellScoped) exp2At_represents hγ k
  simpa only [toDepth1_exp2At_len, L_exp] using h

/-- Double-exponential lower bound for any budget at least `26 + L_exp`. -/
theorem D_gt_two_pow_budget
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (L : ℕ)
    (hL : 26 + L_exp ≤ L) :
    2 ^ (2 ^ ((L - (26 + L_exp)) / 278)) < D γ hγ L := by
  have h := D_gt_of_rel_budget (hws := exp2At_relWellScoped) exp2At_represents hγ L (by
    simpa only [toDepth1_exp2At_len, L_exp] using hL)
  simpa only [toDepth1_exp2At_len, L_exp] using h

/-- Iterated-exponential (tower) lower bound from the iterated-binding budget. -/
theorem D_gt_tower2_iter_budget
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (L : ℕ)
    (hL : 24 ≤ L) :
    tower2 ((L - 24) / (2 + L_exp + B_exp)) < D γ hγ L := by
  have h := D_gt_of_rel_iter_budget (hws := exp2At_relWellScoped)
    exp2At_represents hγ L hL
  simpa only [toDepth1_exp2At_len, toDepth1_exp2At_bindXCost,
    L_exp, B_exp, iterate_two_pow_one] using h

/-- Power-tower lower bound at the exact exponent budget. -/
theorem D_gt_tower2_two_pow
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (k : ℕ) :
    tower2 (2 ^ k) < D γ hγ (26 + L_tow + 278 * k) := by
  have h := D_gt_of_rel_two_pow (hws := tower2At_relWellScoped) tower2At_represents hγ k
  simpa only [toDepth1_tower2At_len, L_tow] using h

/-- Power-tower lower bound for any budget at least `26 + L_tow`. -/
theorem D_gt_tower2_budget
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (L : ℕ)
    (hL : 26 + L_tow ≤ L) :
    tower2 (2 ^ ((L - (26 + L_tow)) / 278)) < D γ hγ L := by
  have h := D_gt_of_rel_budget (hws := tower2At_relWellScoped) tower2At_represents hγ L (by
    simpa only [toDepth1_tower2At_len, L_tow] using hL)
  simpa only [toDepth1_tower2At_len, L_tow] using h

/-- Pentation (iteration of the power tower) lower bound from the iterated-binding budget. -/
theorem D_gt_pentation_budget
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (L : ℕ)
    (hL : 24 ≤ L) :
    (tower2^[((L - 24) / (2 + L_tow + B_tow))]) 1 < D γ hγ L := by
  have h := D_gt_of_rel_iter_budget (hws := tower2At_relWellScoped)
    tower2At_represents hγ L hL
  simpa only [toDepth1_tower2At_len, toDepth1_tower2At_bindXCost,
    L_tow, B_tow] using h

/-! ## Directed small-input regressions -/

/-- In `V_ω`, `exp2At` maps `0` to `1`. -/
theorem vOmega_exp2At_zero_true :
    Eval rankMem (toDepth1 exp2At)
      (toDepth1_valid exp2At_relWellScoped)
      ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩
      (pushEnv
        ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
        Fin.elim0) := by
  refine (eval_toDepth1_iff
    (hws := exp2At_relWellScoped)
    (hrep := exp2At_represents) le_rfl 0 _).mpr ?_
  rfl

/-- In `V_ω`, `exp2At` maps `3` to `8`. -/
theorem vOmega_exp2At_three_true :
    Eval rankMem (toDepth1 exp2At)
      (toDepth1_valid exp2At_relWellScoped)
      ⟨vnNat.{0} 8, vnNat_mem_vonNeumann_of_omega0_le le_rfl 8⟩
      (pushEnv
        ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
        Fin.elim0) := by
  refine (eval_toDepth1_iff
    (hws := exp2At_relWellScoped)
    (hrep := exp2At_represents) le_rfl 3 _).mpr ?_
  rw [show (2 : ℕ) ^ 3 = 8 by decide]

/-- In `V_ω`, `tower2At` maps `3` to `tower2 3 = 16`. -/
theorem vOmega_tower2At_three_true :
    Eval rankMem (toDepth1 tower2At)
      (toDepth1_valid tower2At_relWellScoped)
      ⟨vnNat.{0} 16, vnNat_mem_vonNeumann_of_omega0_le le_rfl 16⟩
      (pushEnv
        ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
        Fin.elim0) := by
  refine (eval_toDepth1_iff
    (hws := tower2At_relWellScoped)
    (hrep := tower2At_represents) le_rfl 3 _).mpr ?_
  have h3 : tower2 3 = 16 := by decide
  rw [h3]

/-! ## Axiom audit -/

#print axioms exp2At
#print axioms tower2
#print axioms tower2At
#print axioms L_exp
#print axioms B_exp
#print axioms L_tow
#print axioms B_tow
#print axioms tower2_zero
#print axioms tower2_succ
#print axioms tower2_small
#print axioms iterate_two_pow_one
#print axioms exp2At_relWellScoped
#print axioms exp2At_represents
#print axioms exp2At_bound_len
#print axioms exp2At_bound_bindXCost
#print axioms toDepth1_exp2At_len
#print axioms toDepth1_exp2At_bindXCost
#print axioms tower2At_relWellScoped
#print axioms tower2At_represents
#print axioms toDepth1_tower2At_len
#print axioms toDepth1_tower2At_bindXCost
#print axioms D_gt_two_pow_two_pow
#print axioms D_gt_two_pow_budget
#print axioms D_gt_tower2_iter_budget
#print axioms D_gt_tower2_two_pow
#print axioms D_gt_tower2_budget
#print axioms D_gt_pentation_budget
#print axioms vOmega_exp2At_zero_true
#print axioms vOmega_exp2At_three_true
#print axioms vOmega_tower2At_three_true

end Kether
