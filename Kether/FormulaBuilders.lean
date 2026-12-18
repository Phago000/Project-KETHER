/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Binding

/-!
# Logical formula builders and the successor template

This file defines the classical connectives and universal quantifier as
macros over the nine-character object language, and proves the semantics of
the successor relation `x = y ∪ {y}` together with its exact symbol costs.
-/

@[expose] public section

namespace Kether

universe u

/-- Classical disjunction `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)`. -/
def orF (φ ψ : Formula) : Formula := .n (.c (.n φ) (.n ψ))

/-- Classical implication `φ → ψ := ¬ (φ ∧ ¬ ψ)`. -/
def impF (φ ψ : Formula) : Formula := .n (.c φ (.n ψ))

/-- Classical biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iffF (φ ψ : Formula) : Formula := .c (impF φ ψ) (impF ψ φ)

/-- Universal quantifier `∀ y, φ := ¬ ∃ y, ¬ φ`. -/
def allF (φ : Formula) : Formula := .n (.q (.n φ))

/-- Shift an outer parameter variable under one newly entered binder. -/
def liftVar : Var → Var
  | .x => .x
  | .b i => .b (.s i)

/-- Parameterized successor formula `out = inp ∪ {inp}`. -/
def succAt (inp out : Var) : Formula :=
  allF (iffF (.m (.b .z) (liftVar out))
    (orF (.m (.b .z) (liftVar inp)) (.e (.b .z) (liftVar inp))))

/-- Depth-1 successor template `R_S(y, x)` expressing `x = y ∪ {y}`. -/
def succFormula : Formula :=
  succAt (.b .z) .x

theorem orF_wellScoped {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (orF φ ψ) = true := by
  simp [orF, WellScoped, hφ, hψ]

theorem impF_wellScoped {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (impF φ ψ) = true := by
  simp [impF, WellScoped, hφ, hψ]

theorem iffF_wellScoped {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (iffF φ ψ) = true := by
  simp [iffF, WellScoped, impF_wellScoped hφ hψ, impF_wellScoped hψ hφ]

theorem allF_wellScoped {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true) :
    WellScoped d (allF φ) = true := by
  simpa [allF, WellScoped] using hφ

theorem liftVar_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScopedVar (d + 1) (liftVar v) = true := by
  cases v with
  | x => simp [liftVar, WellScopedVar]
  | b i =>
      have hi : Index.toNat i < d := by
        simpa only [WellScopedVar, decide_eq_true_eq] using hv
      simp only [liftVar, WellScopedVar, decide_eq_true_eq]
      exact Nat.succ_lt_succ hi

theorem succAt_wellScoped {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true) :
    WellScoped d (succAt inp out) = true := by
  apply allF_wellScoped
  apply iffF_wellScoped
  · simp only [WellScoped, Bool.and_eq_true]
    exact ⟨by simp [WellScopedVar, Index.toNat], liftVar_wellScoped ho⟩
  · apply orF_wellScoped
    · simp only [WellScoped, Bool.and_eq_true]
      exact ⟨by simp [WellScopedVar, Index.toNat], liftVar_wellScoped hi⟩
    · simp only [WellScoped, Bool.and_eq_true]
      exact ⟨by simp [WellScopedVar, Index.toNat], liftVar_wellScoped hi⟩

theorem succFormula_valid :
    WellScoped 1 succFormula = true := by
  simpa only [succFormula] using
    succAt_wellScoped (d := 1) (inp := .b .z) (out := .x) (by decide) (by decide)

theorem eval_orF_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    (a : M) (env : Fin d → M) :
    Eval E (orF φ ψ) (orF_wellScoped hφ hψ) a env ↔
      Eval E φ hφ a env ∨ Eval E ψ hψ a env := by
  classical
  simp only [orF, Eval]
  tauto

theorem eval_impF_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    (a : M) (env : Fin d → M) :
    Eval E (impF φ ψ) (impF_wellScoped hφ hψ) a env ↔
      (Eval E φ hφ a env → Eval E ψ hψ a env) := by
  classical
  simp only [impF, Eval]
  tauto

theorem eval_iffF_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    (a : M) (env : Fin d → M) :
    Eval E (iffF φ ψ) (iffF_wellScoped hφ hψ) a env ↔
      (Eval E φ hφ a env ↔ Eval E ψ hψ a env) := by
  classical
  simp only [iffF, Eval, impF]
  tauto

theorem eval_allF_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ : Formula} (hφ : WellScoped (d + 1) φ = true)
    (a : M) (env : Fin d → M) :
    Eval E (allF φ) (allF_wellScoped hφ) a env ↔
      ∀ y : M, Eval E φ hφ a (pushEnv y env) := by
  classical
  simp only [allF, Eval, not_exists, not_not]

theorem evalVar_liftVar {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (a y : M) (env : Fin d → M) :
    EvalVar (liftVar v) (liftVar_wellScoped hv) a (pushEnv y env) =
      EvalVar v hv a env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i =>
      simp only [liftVar, EvalVar, Index.toNat]
      rfl

private theorem evalVar_liftVar_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {hv' : WellScopedVar (d + 1) (liftVar v) = true}
    (a y : M) (env : Fin d → M) :
    EvalVar (liftVar v) hv' a (pushEnv y env) = EvalVar v hv a env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i =>
      simp only [liftVar, EvalVar, Index.toNat]
      rfl

private theorem evalVar_x_any {M : Type u} {d : ℕ} (a : M) (env : Fin d → M)
    {hv : WellScopedVar d .x = true} :
    EvalVar .x hv a env = a := rfl

private theorem evalVar_bound_zero {M : Type u} {d : ℕ} (a y : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv a (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

theorem eval_succAt_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {inp out : Var} (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    (a : M) (env : Fin d → M) :
    Eval E (succAt inp out) (succAt_wellScoped hi ho) a env ↔
      ∀ z : M, E z (EvalVar out ho a env) ↔
        E z (EvalVar inp hi a env) ∨ z = EvalVar inp hi a env := by
  classical
  simp only [succAt]
  rw [eval_allF_iff (hφ := by
    simpa only [succAt, allF, WellScoped] using succAt_wellScoped (d := d) hi ho)]
  apply forall_congr'
  intro z
  simp only [iffF, impF, orF, Eval]
  rw [evalVar_liftVar_any (v := out) ho (a := a) (y := z) (env := env)]
  rw [evalVar_liftVar_any (v := inp) hi (a := a) (y := z) (env := env)]
  simp only [evalVar_bound_zero]
  tauto

/-! ## The successor template -/

private theorem eq_union_singleton_of_rank_forall {γ : Ordinal.{u}}
    (y a : RankModel γ)
    (h : ∀ z : RankModel γ, z.val ∈ a.val ↔ z.val ∈ y.val ∨ z.val = y.val) :
    a.val = y.val ∪ {y.val} := by
  apply ZFSet.ext
  intro t
  constructor
  · intro ht
    have htV : t ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem a.property ht
    have hz := (h ⟨t, htV⟩).mp ht
    simpa only [ZFSet.mem_union, ZFSet.mem_singleton] using hz
  · intro ht
    simp only [ZFSet.mem_union, ZFSet.mem_singleton] at ht
    rcases ht with ht | rfl
    · have htV : t ∈ ZFSet.vonNeumann γ :=
        (ZFSet.isTransitive_vonNeumann γ).subset_of_mem y.property ht
      exact (h ⟨t, htV⟩).mpr (Or.inl ht)
    · exact (h y).mpr (Or.inr rfl)

theorem eval_succFormula_rankMem_iff {γ : Ordinal.{u}} (y a : RankModel γ) :
    Eval rankMem succFormula succFormula_valid a (pushEnv y Fin.elim0) ↔
      a.val = y.val ∪ {y.val} := by
  have hbase := eval_succAt_iff (E := rankMem) (d := 1) (inp := .b .z) (out := .x)
    (by decide) (by decide) a (pushEnv y Fin.elim0)
  have h : Eval rankMem succFormula succFormula_valid a (pushEnv y Fin.elim0) ↔
      ∀ z : RankModel γ, rankMem z a ↔ rankMem z y ∨ z = y := by
    simpa only [succFormula, evalVar_x_any, evalVar_bound_zero] using hbase
  rw [h]
  constructor
  · intro hz
    apply eq_union_singleton_of_rank_forall y a
    intro z
    have hzz := hz z
    constructor
    · intro hx
      rcases hzz.mp hx with hy | hy
      · exact Or.inl hy
      · exact Or.inr (congrArg Subtype.val hy)
    · rintro (hy | hy)
      · exact hzz.mpr (Or.inl hy)
      · exact hzz.mpr (Or.inr (Subtype.ext hy))
  · intro ha z
    simp only [rankMem]
    rw [ha]
    simp only [ZFSet.mem_union, ZFSet.mem_singleton]
    constructor
    · rintro (hz | heq)
      · exact Or.inl hz
      · exact Or.inr (Subtype.ext heq)
    · rintro (hz | hz)
      · exact Or.inl hz
      · exact Or.inr (congrArg Subtype.val hz)

theorem eval_succFormula_vnNat_iff {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    (n : ℕ) (a : RankModel γ) :
    Eval rankMem succFormula succFormula_valid a
      (pushEnv ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le hγ n⟩ Fin.elim0) ↔
      a.val = vnNat.{u} (n + 1) := by
  simpa only [vnNat_succ] using
    eval_succFormula_rankMem_iff
      (y := ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le hγ n⟩) a

theorem name_succ {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ}
    {φ : Formula} {n : ℕ} (hφ : Name γ hγ φ n) :
    Name γ hγ (bindStep φ succFormula) (n + 1) :=
  name_bindStep hφ succFormula_valid (fun a => eval_succFormula_vnNat_iff hγ n a)

theorem zero_succ_names_one {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) :
    Name γ hγ (bindStep zeroFormula succFormula) 1 := by
  simpa using name_succ (zeroFormula_names_zero hγ)

theorem zero_succ_succ_names_two {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) :
    Name γ hγ (bindStep (bindStep zeroFormula succFormula) succFormula) 2 := by
  simpa using name_succ (zero_succ_names_one hγ)

theorem succFormula_len :
    succFormula.len = 50 := by
  decide

theorem succFormula_bindXCost :
    bindXCost 1 succFormula = 6 := by
  decide

theorem vOmega_succ_zero_one_true :
    Eval rankMem succFormula succFormula_valid
      ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩
      (pushEnv ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩ Fin.elim0) := by
  exact (eval_succFormula_vnNat_iff le_rfl 0
    ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩).mpr rfl

theorem vOmega_succ_one_two_true :
    Eval rankMem succFormula succFormula_valid
      ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩
      (pushEnv ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩ Fin.elim0) := by
  exact (eval_succFormula_vnNat_iff le_rfl 1
    ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩).mpr rfl

theorem vOmega_succ_one_one_false :
    ¬ Eval rankMem succFormula succFormula_valid
      ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩
      (pushEnv ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩ Fin.elim0) := by
  intro h
  have heq := (eval_succFormula_vnNat_iff le_rfl 1
    ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩).mp h
  have h12 : (1 : ℕ) = 2 := vnNat_injective heq
  omega

/-! ## Axiom audit -/

#print axioms orF
#print axioms impF
#print axioms iffF
#print axioms allF
#print axioms liftVar
#print axioms succAt
#print axioms succFormula
#print axioms orF_wellScoped
#print axioms impF_wellScoped
#print axioms iffF_wellScoped
#print axioms allF_wellScoped
#print axioms liftVar_wellScoped
#print axioms succAt_wellScoped
#print axioms succFormula_valid
#print axioms eval_orF_iff
#print axioms eval_impF_iff
#print axioms eval_iffF_iff
#print axioms eval_allF_iff
#print axioms evalVar_liftVar
#print axioms eval_succAt_iff
#print axioms eval_succFormula_rankMem_iff
#print axioms eval_succFormula_vnNat_iff
#print axioms name_succ
#print axioms zero_succ_names_one
#print axioms zero_succ_succ_names_two
#print axioms succFormula_len
#print axioms succFormula_bindXCost
#print axioms vOmega_succ_zero_one_true
#print axioms vOmega_succ_one_two_true
#print axioms vOmega_succ_one_one_false

end Kether
