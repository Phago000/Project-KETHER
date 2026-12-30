/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.KnuthUp
public import Kether.Comparison.Garden.FormulaCore
public import Kether.ObjectIteration
public import Kether.ArithmeticOps

/-!
# Milestone M1: Object-language formula naming `hyper10`

Constructs the closed formula `hyper10Formula : Formula` naming
`Kether.Garden.hyper10 = knuthUp 10 10 10` in every rank model `V_δ` with
`ω ≤ δ`, together with an affine length-cost bound proving
`hyper10Formula.len < 25000` without ever evaluating `knuthUp 10 10 10`.
-/

set_option linter.style.longLine false
@[expose] public section

namespace Kether.Garden

open Kether

/-! ## Section 1: Small numeral templates (`smallNatAt`) -/

/-- Object-language formula asserting that `v` equals the von Neumann natural `k`. -/
def smallNatAt : ℕ → Var → Formula
  | 0 => fun v => zeroAt v
  | k + 1 => fun v => .q (.c (smallNatAt k (.b .z)) (succAt (.b .z) (liftVar v)))

/-- `smallNatAt k` preserves arbitrary-depth well-scopedness. -/
theorem smallNatAt_wellScoped (k : ℕ) {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (smallNatAt k v) = true := by
  induction k generalizing d v with
  | zero => exact zeroAt_wellScoped hv
  | succ k ih =>
      simp only [smallNatAt]
      exact ws_q (ws_c (ih (ws_b0 d)) (succAt_wellScoped (ws_b0 d) (liftVar_wellScoped hv)))

private theorem insert_self_eq_vnNat_succ (k : ℕ) :
    insert (vnNat.{0} k) (vnNat.{0} k) = vnNat.{0} (k + 1) := by
  rw [vnNat_succ]
  apply ZFSet.ext
  intro z
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_union, ZFSet.mem_singleton]
  exact or_comm

/-- Rank-model semantics of `smallNatAt k` at arbitrary depth and height `δ ≥ ω`. -/
theorem eval_smallNatAt_rankMem_iff {δ : Ordinal.{0}} (hδ : Ordinal.omega0 ≤ δ)
    (k : ℕ) {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScoped d (smallNatAt k v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (smallNatAt k v) h A env ↔ (EvalVar v hv A env).val = vnNat.{0} k := by
  induction k generalizing d v with
  | zero =>
      rw [vnNat_zero]
      exact eval_zeroAt_any hv A env
  | succ k ih =>
      have hEq : h = smallNatAt_wellScoped (k + 1) hv := Subsingleton.elim _ _
      rw [hEq]
      simp only [smallNatAt, Eval]
      constructor
      · rintro ⟨y, hy, hs⟩
        have hyval : y.val = vnNat.{0} k := by
          have := (ih (ws_b0 d) (pushEnv y env)).mp hy
          simpa only [evalVar_b0_eq] using this
        have hsval := (eval_succAt_any (ws_b0 d) (liftVar_wellScoped hv)
          A (pushEnv y env)).mp hs
        rw [evalVar_liftVar_eq hv, evalVar_b0_eq, hyval, insert_self_eq_vnNat_succ] at hsval
        exact hsval
      · intro hval
        let y : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hδ k⟩
        refine ⟨y, ?_, ?_⟩
        · exact (ih (ws_b0 d) (pushEnv y env)).mpr (by rw [evalVar_b0_eq])
        · apply (eval_succAt_any (ws_b0 d) (liftVar_wellScoped hv)
            A (pushEnv y env)).mpr
          rw [evalVar_liftVar_eq hv, evalVar_b0_eq, hval, insert_self_eq_vnNat_succ]

/-- Exact length of `smallNatAt k (.b .z)` (independent of ambient depth). -/
theorem smallNatAt_b0_len (k : ℕ) :
    (smallNatAt k (.b .z)).len = 58 * k + 10 := by
  induction k with
  | zero =>
      simp only [smallNatAt, zeroAt_len]
      have : (encodeVar (liftVar (.b .z))).length = 3 := rfl
      omega
  | succ k ih =>
      simp only [smallNatAt, formula_len_q, formula_len_c, succAt_len, ih]
      have h1 : (encodeVar (liftVar (.b .z))).length = 3 := rfl
      have h2 : (encodeVar (liftVar (liftVar (.b .z)))).length = 4 := rfl
      omega

/-- Affine length bound for `smallNatAt k v` at arbitrary depth `d`. -/
theorem smallNatAt_len_le (k : ℕ) {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    (smallNatAt k v).len ≤ 65 * k + 15 + 2 * d := by
  cases k with
  | zero =>
      have := zeroAt_len_le hv
      simp only [smallNatAt]
      omega
  | succ k =>
      simp only [smallNatAt, formula_len_q, formula_len_c, succAt_len, smallNatAt_b0_len]
      have h1 : (encodeVar (liftVar (.b .z))).length = 3 := rfl
      have h2 := encodeVar_liftVar_of_ws (liftVar_wellScoped hv)
      omega

/-! ## Section 2: Constant-base multiplication relation (`mul10Rel`) -/

/-- Object-language relation representing `out = 10 * inp = knuthUp 0 10 inp`. -/
def mul10Rel : RelBuilder :=
  fun inp out => .q (.c (smallNatAt 10 (.b .z)) (mulAt (.b .z) (liftVar inp) (liftVar out)))

/-- `mul10Rel` is uniformly well-scoped. -/
theorem mul10Rel_relWellScoped : RelWellScoped mul10Rel := by
  intro d inp out hi ho
  exact ws_q (ws_c (smallNatAt_wellScoped 10 (ws_b0 d))
    (mulAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hi) (liftVar_wellScoped ho)))

/-- `mul10Rel` represents `knuthUp 0 10` in every rank model `V_δ` with `ω ≤ δ`. -/
theorem mul10Rel_represents :
    RelRepresents.{0} mul10Rel mul10Rel_relWellScoped (knuthUp 0 10) := by
  intro δ hδ d inp out hi ho A env n hin
  simp only [mul10Rel, Eval]
  constructor
  · rintro ⟨y, hy, hmul⟩
    have hyval : y.val = vnNat.{0} 10 := by
      have := (eval_smallNatAt_rankMem_iff hδ 10 (ws_b0 d) A (pushEnv y env)).mp hy
      simpa only [evalVar_b0_eq] using this
    have hmul' := (eval_mulAt_any hδ (ws_b0 d) (liftVar_wellScoped hi) (liftVar_wellScoped ho)
      A (pushEnv y env) 10 n (by simpa only [evalVar_b0_eq] using hyval)
      (by simpa only [evalVar_liftVar_eq hi] using hin)).mp hmul
    rw [evalVar_liftVar_eq ho] at hmul'
    simpa only [knuthUp_zero] using hmul'
  · intro hout
    let y : RankModel δ := ⟨vnNat.{0} 10, vnNat_mem_vonNeumann_of_omega0_le hδ 10⟩
    refine ⟨y, ?_, ?_⟩
    · apply (eval_smallNatAt_rankMem_iff hδ 10 (ws_b0 d) A (pushEnv y env)).mpr
      rw [evalVar_b0_eq]
    · apply (eval_mulAt_any hδ (ws_b0 d) (liftVar_wellScoped hi) (liftVar_wellScoped ho)
        A (pushEnv y env) 10 n (by rw [evalVar_b0_eq])
        (by simpa only [evalVar_liftVar_eq hi] using hin)).mpr
      rw [evalVar_liftVar_eq ho]
      simpa only [knuthUp_zero] using hout

/-- Affine length bound for `mul10Rel` at arbitrary depth `d`. -/
theorem mul10Rel_len_le {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true) :
    (mul10Rel inp out).len ≤ 5000 + 130 * d := by
  simp only [mul10Rel, formula_len_q, formula_len_c, smallNatAt_b0_len]
  have hmul := mulAt_len_le (ws_b0 d) (liftVar_wellScoped hi) (liftVar_wellScoped ho)
  omega

/-- Concrete depth-2 length bound for `mul10Rel (.b (.s .z)) (.b .z)`. -/
theorem mul10Rel_bound_len_le :
    (mul10Rel (.b (.s .z)) (.b .z)).len ≤ 5200 := by
  simp only [mul10Rel, formula_len_q, formula_len_c, smallNatAt_b0_len]
  have hmul := mulAt_len_le (d := 3) (ws_b0 2) (liftVar_wellScoped (ws_b1 0))
    (liftVar_wellScoped (ws_b0 1))
  omega

/-! ## Section 3: Iterated up-arrow relation (`knuthUp10Rel`) -/

/-- Object-language relation representing `out = knuthUp k 10 inp`. -/
def knuthUp10Rel : ℕ → RelBuilder
  | 0 => mul10Rel
  | k + 1 => iterOneAt (knuthUp10Rel k)

/-- `knuthUp10Rel k` is uniformly well-scoped for every arrow level `k`. -/
theorem knuthUp10Rel_relWellScoped (k : ℕ) : RelWellScoped (knuthUp10Rel k) := by
  induction k with
  | zero => exact mul10Rel_relWellScoped
  | succ k ih => exact iterOneAt_relWellScoped ih

/-- `knuthUp10Rel k` represents `knuthUp k 10` in every rank model `V_δ` with `ω ≤ δ`. -/
theorem knuthUp10Rel_represents (k : ℕ) :
    RelRepresents.{0} (knuthUp10Rel k) (knuthUp10Rel_relWellScoped k) (knuthUp k 10) := by
  induction k with
  | zero => exact mul10Rel_represents
  | succ k ih =>
      exact iterOneAt_represents (hws := knuthUp10Rel_relWellScoped k) ih

/-- Depth-2 length bound for `knuthUp10Rel k (.b (.s .z)) (.b .z)`. -/
theorem knuthUp10Rel_bound_len_le (k : ℕ) :
    (knuthUp10Rel k (.b (.s .z)) (.b .z)).len ≤ 5500 + 1650 * k := by
  induction k with
  | zero =>
      have := mul10Rel_bound_len_le
      simp only [knuthUp10Rel]
      omega
  | succ k ih =>
      simp only [knuthUp10Rel, iterOneAt_len]
      have h1 : (encodeVar (liftVar^[3] (.b (.s .z)))).length = 6 := rfl
      have h2 : (encodeVar (liftVar^[6] (.b (.s .z)))).length = 9 := rfl
      have h3 : (encodeVar (liftVar^[6] (.b .z))).length = 8 := rfl
      omega

/-- Affine length bound for `knuthUp10Rel k` at arbitrary depth `d`. -/
theorem knuthUp10Rel_len_le (k : ℕ) {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true) :
    (knuthUp10Rel k inp out).len ≤ 5500 + 1650 * k + 130 * d := by
  cases k with
  | zero =>
      have := mul10Rel_len_le hi ho
      change (mul10Rel inp out).len ≤ _
      omega
  | succ k =>
      have hiter := iterOneAt_len_le (R := knuthUp10Rel k) hi ho
      have hbd := knuthUp10Rel_bound_len_le k
      change (iterOneAt (knuthUp10Rel k) inp out).len ≤ 5500 + 1650 * (k + 1) + 130 * d
      calc
        (iterOneAt (knuthUp10Rel k) inp out).len
            ≤ (knuthUp10Rel k (.b (.s .z)) (.b .z)).len + 1600 + 11 * d := hiter
        _ ≤ (5500 + 1650 * k) + 1600 + 11 * d :=
            Nat.add_le_add_right (Nat.add_le_add_right hbd 1600) (11 * d)
        _ ≤ 5500 + 1650 * (k + 1) + 130 * d := by
            rw [Nat.mul_succ]
            omega

/-! ## Section 4: `hyper10At` and the closed formula `hyper10Formula` -/

/-- Object-language formula asserting `v = hyper10 = knuthUp 10 10 10`. -/
def hyper10At (v : Var) : Formula :=
  .q (.c (smallNatAt 10 (.b .z)) (knuthUp10Rel 10 (.b .z) (liftVar v)))

/-- Closed Stage 1 formula naming `hyper10` in every rank model `V_δ` with `ω ≤ δ`. -/
def hyper10Formula : Formula := hyper10At .x

/-- `hyper10At` preserves arbitrary-depth well-scopedness. -/
theorem hyper10At_wellScoped {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    WellScoped d (hyper10At v) = true :=
  ws_q (ws_c (smallNatAt_wellScoped 10 (ws_b0 d))
    (knuthUp10Rel_relWellScoped 10 (ws_b0 d) (liftVar_wellScoped hv)))

/-- Rank-model semantics of `hyper10At` at arbitrary depth and height `δ ≥ ω`. -/
theorem eval_hyper10At_rankMem_iff {δ : Ordinal.{0}} (hδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScoped d (hyper10At v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (hyper10At v) h A env ↔ (EvalVar v hv A env).val = vnNat.{0} hyper10 := by
  have hEq : h = hyper10At_wellScoped hv := Subsingleton.elim _ _
  rw [hEq]
  simp only [hyper10At, Eval]
  constructor
  · rintro ⟨y, hy, hrel⟩
    have hyval : y.val = vnNat.{0} 10 := by
      have := (eval_smallNatAt_rankMem_iff hδ 10 (ws_b0 d) A (pushEnv y env)).mp hy
      simpa only [evalVar_b0_eq] using this
    have hres := (knuthUp10Rel_represents 10 hδ (ws_b0 d) (liftVar_wellScoped hv)
      A (pushEnv y env) 10 (by simpa only [evalVar_b0_eq] using hyval)).mp hrel
    rw [evalVar_liftVar_eq hv] at hres
    simpa only [hyper10] using hres
  · intro hout
    let y : RankModel δ := ⟨vnNat.{0} 10, vnNat_mem_vonNeumann_of_omega0_le hδ 10⟩
    refine ⟨y, ?_, ?_⟩
    · apply (eval_smallNatAt_rankMem_iff hδ 10 (ws_b0 d) A (pushEnv y env)).mpr
      rw [evalVar_b0_eq]
    · apply (knuthUp10Rel_represents 10 hδ (ws_b0 d) (liftVar_wellScoped hv)
        A (pushEnv y env) 10 (by rw [evalVar_b0_eq])).mpr
      rw [evalVar_liftVar_eq hv]
      simpa only [hyper10] using hout

/-- Affine length bound for `hyper10At v` at arbitrary depth `d`. -/
theorem hyper10At_len_le {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (hyper10At v).len ≤ 24000 + 150 * d := by
  simp only [hyper10At, formula_len_q, formula_len_c, smallNatAt_b0_len]
  have hrel := knuthUp10Rel_len_le 10 (ws_b0 d) (liftVar_wellScoped hv)
  omega

/-- `hyper10Formula` is well-scoped at binding depth `0`. -/
theorem hyper10Formula_wellScoped : WellScoped 0 hyper10Formula = true :=
  hyper10At_wellScoped (ws_x 0)

/-- `hyper10Formula` names `hyper10` in every rank model `V_δ` with `ω ≤ δ`. -/
theorem hyper10Formula_names {δ : Ordinal.{0}} (hδ : Ordinal.omega0 ≤ δ) :
    Kether.Name δ hδ hyper10Formula hyper10 :=
  ⟨hyper10Formula_wellScoped, fun a =>
    eval_hyper10At_rankMem_iff hδ (ws_x 0) a Fin.elim0⟩

/-- Explicit symbol-length upper bound for `hyper10Formula`. -/
theorem hyper10Formula_len_lt : hyper10Formula.len < 25000 := by
  have h := hyper10At_len_le (d := 0) (v := .x) (ws_x 0)
  change (hyper10At .x).len < 25000
  omega

end Kether.Garden
