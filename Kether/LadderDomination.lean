/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.LadderLocate

/-!
# Finite-ladder iteration and uniform domination

This file internalizes finite iterations of the generalized diagonal step
`dStepAt`, defines the finite ladder range and its maximum `ladderMaxAt`, and
proves the two uniform `+ω` domination theorems of Work Order II.4.
-/

@[expose] public section

namespace Kether

universe u

/-! ## The double finite maximum -/

/-- The maximum of all ladder iterates with both parameters bounded by `n`. -/
noncomputable def ladderMax (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun m =>
    (Finset.range (n + 1)).sup fun k =>
      let hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
        hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
      (D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n

theorem le_ladderMax {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (n : ℕ)
    {m k : ℕ} (hm : m ≤ n) (hk : k ≤ n) :
    let hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
      hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
    (D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n ≤ ladderMax γ hγ n := by
  intro hγm
  unfold ladderMax
  have hinner : (D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n ≤
      (Finset.range (n + 1)).sup fun k =>
        let hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
          hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
        (D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n :=
    Finset.le_sup (f := fun k =>
      let hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
        hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
      (D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine hinner.trans ?_
  exact Finset.le_sup (s := Finset.range (n + 1)) (b := m) (f := fun m =>
    (Finset.range (n + 1)).sup fun k =>
      let hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
        hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
      (D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

theorem exists_eq_ladderMax {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    ∃ m ≤ n, ∃ k ≤ n,
      let hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
        hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
      ((D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n) = ladderMax γ hγ n := by
  classical
  have hne : (Finset.range (n + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨m, hm_mem, hsupm⟩ := Finset.exists_mem_eq_sup
    (Finset.range (n + 1)) hne (fun m =>
      (Finset.range (n + 1)).sup fun k =>
        let hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
          hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
        (D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n)
  obtain ⟨k, hk_mem, hsupk⟩ := Finset.exists_mem_eq_sup
    (Finset.range (n + 1)) hne (fun k =>
      let hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
        hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
      (D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n)
  refine ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem),
    k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem), ?_⟩
  dsimp only
  unfold ladderMax
  rw [hsupm, hsupk]

/-! ## Local syntax helpers -/

private theorem c_ws {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hφ, hψ⟩

private theorem m_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hu, hv⟩

private theorem e_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.e u v) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hu, hv⟩

private theorem q_ws {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true) :
    WellScoped d (.q φ) = true := hφ

private theorem var_zero_ws (d : ℕ) : WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem liftBy_wellScoped {d n : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScopedVar (d + n) (liftBy n v) = true := by
  induction n with
  | zero => simpa [liftBy] using hv
  | succ n ih =>
      simpa [liftBy, Nat.add_assoc] using liftVar_wellScoped ih

private theorem exN_wellScoped' {d n : ℕ} {φ : Formula}
    (h : WellScoped (d + n) φ = true) :
    WellScoped d (exN n φ) = true := by
  induction n generalizing d with
  | zero => simpa [exN] using h
  | succ n ih =>
      have h' : WellScoped ((d + 1) + n) φ = true := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simpa [exN, WellScoped] using ih (d := d + 1) h'

private theorem allN_wellScoped' {d n : ℕ} {φ : Formula}
    (h : WellScoped (d + n) φ = true) :
    WellScoped d (allN n φ) = true := by
  induction n generalizing d with
  | zero => simpa [allN] using h
  | succ n ih =>
      have h' : WellScoped ((d + 1) + n) φ = true := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simpa [allN] using allF_wellScoped (ih (d := d + 1) h')

/-! ## Evaluation helpers for pushed environments -/

private theorem pushEnv_fin_succ' {M : Type u} {d : ℕ} (y : M) (env : Fin d → M)
    (i : ℕ) (hi : i + 1 < d + 1) :
    pushEnv y env ⟨i + 1, hi⟩ = env ⟨i, Nat.lt_of_succ_lt_succ hi⟩ := by
  simp only [pushEnv]
  exact Fin.cases_succ' hi

private theorem evalVar_bound_zero' {M : Type u} {d : ℕ} (A y : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 1) (.b .z) = true) :
    EvalVar (.b .z) hv A (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem boundSucc_wellScoped_inv {d : ℕ} {i : Index}
    (hv : WellScopedVar (d + 1) (.b (.s i)) = true) :
    WellScopedVar d (.b i) = true := by
  have h : Index.toNat i + 1 < d + 1 := by
    simpa [WellScopedVar, Index.toNat, decide_eq_true_eq] using hv
  simp only [WellScopedVar, decide_eq_true_eq]
  omega

private theorem evalVar_bound_succ' {M : Type u} {d : ℕ} (A y : M) (env : Fin d → M)
    (i : Index) (hv : WellScopedVar (d + 1) (.b (.s i)) = true) :
    EvalVar (.b (.s i)) hv A (pushEnv y env) =
      EvalVar (.b i) (boundSucc_wellScoped_inv hv) A env := by
  simp only [EvalVar, Index.toNat]
  have hi : Index.toNat i + 1 < d + 1 := by
    simpa [WellScopedVar, Index.toNat, decide_eq_true_eq] using hv
  exact pushEnv_fin_succ' y env (Index.toNat i) hi

private theorem liftVar_wellScoped_inv {d : ℕ} {v : Var}
    (hv' : WellScopedVar (d + 1) (liftVar v) = true) :
    WellScopedVar d v = true := by
  cases v with
  | x => simp [WellScopedVar]
  | b i =>
      have h : Index.toNat i + 1 < d + 1 := by
        simpa [liftVar, WellScopedVar, Index.toNat] using hv'
      simp only [WellScopedVar, decide_eq_true_eq]
      omega

private theorem liftVar_eval_lower {M : Type u} {d : ℕ} {v : Var}
    (hv' : WellScopedVar (d + 1) (liftVar v) = true)
    (A y : M) (env : Fin d → M) :
    EvalVar (liftVar v) hv' A (pushEnv y env) =
      EvalVar v (liftVar_wellScoped_inv hv') A env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i =>
      simp only [liftVar, EvalVar, Index.toNat]
      rfl

private theorem eval_natPairAt_any {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    {h : WellScoped d (natPairAt a b o) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem (natPairAt a b o) h A env ↔
      (EvalVar o ho A env).val = vnNat.{u} (Nat.pair m n) := by
  have he : (natPairAt_relWellScoped2 ha hb ho : WellScoped d (natPairAt a b o) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact natPairAt_represents2 (γ := γ) hγ (d := d) (i₁ := a) (i₂ := b) (o := o)
    ha hb ho A env m n hm hn

private theorem vnNat_one_eq_empty_singleton :
    vnNat.{u} 1 = ({∅} : ZFSet.{u}) := by
  rw [vnNat_succ, vnNat_zero]
  apply ZFSet.ext
  intro z
  simp

private theorem eval_wsPairAt_rankMem_iff {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    {hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)}
    {n : ℕ} {d c pd : Var} (hd : WellScopedVar n d = true)
    (hc : WellScopedVar n c = true) (hpd : WellScopedVar n pd = true)
    {h : WellScoped n (wsPairAt R_ws d c pd) = true}
    (A : RankModel γ) (env : Fin n → RankModel γ) :
    Eval rankMem (wsPairAt R_ws d c pd) h A env ↔
      ∃ m k : ℕ,
        (EvalVar d hd A env).val = vnNat.{u} m ∧
        (EvalVar c hc A env).val = vnNat.{u} k ∧
        (EvalVar pd hpd A env).val = vnNat.{u} (Nat.pair m k) ∧
        wellScopedCode m k = 1 := by
  classical
  have hproof : h = wsPairAt_wellScoped hws hd hc hpd := Subsingleton.elim _ _
  rw [hproof]
  unfold wsPairAt
  simp only [Eval]
  constructor
  · rintro ⟨hfd, hfc, hpair, y, hy1, hyR⟩
    obtain ⟨m, hm⟩ := (eval_isFiniteOrdAt_rankMem_iff hd A env).mp hfd
    obtain ⟨k, hk⟩ := (eval_isFiniteOrdAt_rankMem_iff hc A env).mp hfc
    have hpdval : (EvalVar pd hpd A env).val = vnNat.{u} (Nat.pair m k) :=
      (eval_natPairAt_any hγ hd hc hpd A env m k hm hk).mp hpair
    have hyv0 : y.val = ({∅} : ZFSet.{u}) := by
      have h1 := (eval_oneAt_rankMem_iff (d := n + 1) (v := .b .z) (var_zero_ws n)
        (oneAt_wellScoped (var_zero_ws n)) A (pushEnv y env)).mp hy1
      simpa only [evalVar_bound_zero'] using h1
    have hyv1 : y.val = vnNat.{u} 1 := by
      rw [vnNat_one_eq_empty_singleton]
      exact hyv0
    have hR := (hrep (γ := γ) hγ (d := n + 1) (i := liftVar pd) (o := .b .z)
      (liftVar_wellScoped hpd) (var_zero_ws n) A (pushEnv y env)
      (Nat.pair m k) (by simpa only [liftVar_eval_lower] using hpdval)).mp hyR
    have hR' : y.val = vnNat.{u} (wellScopedCode m k) := by
      simpa only [evalVar_bound_zero', Nat.unpaired, Nat.unpair_pair] using hR
    exact ⟨m, k, hm, hk, hpdval, (vnNat_injective (hyv1.symm.trans hR')).symm⟩
  · rintro ⟨m, k, hm, hk, hpdval, hcode⟩
    let y : RankModel γ := ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le hγ 1⟩
    have hyv : y.val = ({∅} : ZFSet.{u}) := vnNat_one_eq_empty_singleton
    have hy1 : Eval rankMem (oneAt (.b .z))
        (oneAt_wellScoped (var_zero_ws n)) A (pushEnv y env) := by
      apply (eval_oneAt_rankMem_iff (d := n + 1) (v := .b .z) (var_zero_ws n)
        (oneAt_wellScoped (var_zero_ws n)) A (pushEnv y env)).mpr
      simpa only [evalVar_bound_zero'] using hyv
    have hyR : Eval rankMem (R_ws (liftVar pd) (.b .z))
        (hws (liftVar_wellScoped hpd) (var_zero_ws n)) A (pushEnv y env) := by
      apply (hrep (γ := γ) hγ (d := n + 1) (i := liftVar pd) (o := .b .z)
        (liftVar_wellScoped hpd) (var_zero_ws n) A (pushEnv y env)
        (Nat.pair m k) (by simpa only [liftVar_eval_lower] using hpdval)).mpr
      have hb : (EvalVar (.b .z) (var_zero_ws n) A (pushEnv y env)).val = y.val := by
        rw [evalVar_bound_zero']
      rw [hb]
      have hy1v : y.val = vnNat.{u} 1 := rfl
      rw [hy1v, show Nat.unpaired wellScopedCode (Nat.pair m k) = wellScopedCode m k by
        simp [Nat.unpaired], hcode]
    refine ⟨?_, ?_, ?_, y, hy1, hyR⟩
    · exact (eval_isFiniteOrdAt_rankMem_iff hd A env).mpr ⟨m, hm⟩
    · exact (eval_isFiniteOrdAt_rankMem_iff hc A env).mpr ⟨k, hk⟩
    · exact (eval_natPairAt_any hγ hd hc hpd A env m k hm hk).mpr hpdval

private theorem evalVar_varAt1_two {M : Type u} {d : ℕ} (A inner outer : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 2) (varAt 1) = true} :
    EvalVar (varAt 1) hv A (pushEnv inner (pushEnv outer env)) = outer := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact (pushEnv_fin_succ' inner (pushEnv outer env) 0 (by omega)).trans
    (evalVar_bound_zero' A outer env (var_zero_ws d))

private theorem evalVar_varAt0_two {M : Type u} {d : ℕ} (A inner outer : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 2) (varAt 0) = true} :
    EvalVar (varAt 0) hv A (pushEnv inner (pushEnv outer env)) = inner := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact evalVar_bound_zero' A inner (pushEnv outer env) (var_zero_ws d)

private theorem evalVar_liftBy_two {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (A inner outer : M) (env : Fin d → M)
    {hv' : WellScopedVar (d + 2) (liftBy 2 v) = true} :
    EvalVar (liftBy 2 v) hv' A (pushEnv inner (pushEnv outer env)) = EvalVar v hv A env := by
  simp only [liftBy, liftVar_eval_lower]

private theorem evalVar_varAt0_four {M : Type u} {d : ℕ} (A a b c d0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 4) (varAt 0) = true} :
    EvalVar (varAt 0) hv A (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 env)))) = a := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact evalVar_bound_zero' A a (pushEnv b (pushEnv c (pushEnv d0 env))) (var_zero_ws _)

private theorem evalVar_varAt1_four {M : Type u} {d : ℕ} (A a b c d0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 4) (varAt 1) = true} :
    EvalVar (varAt 1) hv A (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 env)))) = b := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact (pushEnv_fin_succ' a (pushEnv b (pushEnv c (pushEnv d0 env))) 0 (by omega)).trans
    (evalVar_bound_zero' A b (pushEnv c (pushEnv d0 env)) (var_zero_ws _))

private theorem evalVar_varAt2_four {M : Type u} {d : ℕ} (A a b c d0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 4) (varAt 2) = true} :
    EvalVar (varAt 2) hv A (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 env)))) = c := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact (pushEnv_fin_succ' a (pushEnv b (pushEnv c (pushEnv d0 env))) 1 (by omega)).trans
    ((pushEnv_fin_succ' b (pushEnv c (pushEnv d0 env)) 0 (by omega)).trans
      (evalVar_bound_zero' A c (pushEnv d0 env) (var_zero_ws _)))

private theorem evalVar_varAt3_four {M : Type u} {d : ℕ} (A a b c d0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 4) (varAt 3) = true} :
    EvalVar (varAt 3) hv A (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 env)))) = d0 := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact (pushEnv_fin_succ' a (pushEnv b (pushEnv c (pushEnv d0 env))) 2 (by omega)).trans
    ((pushEnv_fin_succ' b (pushEnv c (pushEnv d0 env)) 1 (by omega)).trans
      ((pushEnv_fin_succ' c (pushEnv d0 env) 0 (by omega)).trans
        (evalVar_bound_zero' A d0 env (var_zero_ws _))))

private theorem evalVar_liftBy_four {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (A a b c d0 : M) (env : Fin d → M)
    {hv' : WellScopedVar (d + 4) (liftBy 4 v) = true} :
    EvalVar (liftBy 4 v) hv' A (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 env)))) =
      EvalVar v hv A env := by
  simp only [liftBy, liftVar_eval_lower]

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

private theorem eval_succAt_rankMem_iff_union {γ : Ordinal.{u}} {d : ℕ}
    {inp out : Var} (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    (a : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (succAt inp out) (succAt_wellScoped hi ho) a env ↔
      (EvalVar out ho a env).val =
        (EvalVar inp hi a env).val ∪ {(EvalVar inp hi a env).val} := by
  have hbase := eval_succAt_iff (E := rankMem) (d := d) hi ho a env
  have h : Eval rankMem (succAt inp out) (succAt_wellScoped hi ho) a env ↔
      ∀ z : RankModel γ,
        rankMem z (EvalVar out ho a env) ↔
          rankMem z (EvalVar inp hi a env) ∨ z = EvalVar inp hi a env := by
    simpa only using hbase
  rw [h]
  constructor
  · intro hz
    apply eq_union_singleton_of_rank_forall (EvalVar inp hi a env) (EvalVar out ho a env)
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

private theorem evalVar_liftBy_three {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (A a inner outer : M) (env : Fin d → M)
    {hv' : WellScopedVar (d + 3) (liftBy 3 v) = true} :
    EvalVar (liftBy 3 v) hv' A (pushEnv a (pushEnv inner (pushEnv outer env))) =
      EvalVar v hv A env := by
  simp only [liftBy, liftVar_eval_lower]


private theorem evalVar_bound_zero_any {M : Type u} {d : ℕ} (A y : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv A (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem evalVar_bound_one_any {M : Type u} {d : ℕ} (A x y : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 2) (.b (.s .z)) = true} :
    EvalVar (.b (.s .z)) hv A (pushEnv y (pushEnv x env)) = x := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y (pushEnv x env) (Fin.succ (0 : Fin (d + 1))) = x
  rw [pushEnv_succ, pushEnv_zero]

private theorem evalVar_proof_irrel {M : Type u} {d : ℕ} {v : Var}
    (hv hv' : WellScopedVar d v = true) (A : M) (env : Fin d → M) :
    EvalVar v hv A env = EvalVar v hv' A env := by
  cases v with
  | x => rfl
  | b i => simp only [EvalVar]

private theorem eval_allF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ : Formula} {h : WellScoped d (allF φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allF φ) h a env ↔
      ∀ y : M, Eval E φ (by simpa only [allF, WellScoped] using h) a (pushEnv y env) := by
  have hφ : WellScoped (d + 1) φ = true := by
    simpa only [allF, WellScoped] using h
  have he : (allF_wellScoped hφ : WellScoped d (allF φ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  simpa only [allF, WellScoped] using eval_allF_iff (E := E) (hφ := hφ) a env

private theorem eval_impF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (impF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (impF φ ψ) h a env ↔
      (Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [impF, WellScoped, Bool.and_eq_true] using h
        exact hb.1) a env →
       Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [impF, WellScoped, Bool.and_eq_true] using h
        exact hb.2) a env) := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    simpa only [impF, WellScoped, Bool.and_eq_true] using h
  have he : (impF_wellScoped hb.1 hb.2 : WellScoped d (impF φ ψ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_impF_iff (E := E) (hφ := hb.1) (hψ := hb.2) a env

private theorem eval_orF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (orF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (orF φ ψ) h a env ↔
      Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [orF, WellScoped, Bool.and_eq_true] using h
        exact hb.1) a env ∨
      Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [orF, WellScoped, Bool.and_eq_true] using h
        exact hb.2) a env := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    simpa only [orF, WellScoped, Bool.and_eq_true] using h
  have he : (orF_wellScoped hb.1 hb.2 : WellScoped d (orF φ ψ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_orF_iff (E := E) (hφ := hb.1) (hψ := hb.2) a env

private theorem eval_iffF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (iffF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (iffF φ ψ) h a env ↔
      (Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          have h' := h
          simp only [iffF, impF, WellScoped, Bool.and_eq_true] at h'
          exact ⟨h'.1.1, h'.1.2⟩
        exact hb.1) a env ↔
       Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          have h' := h
          simp only [iffF, impF, WellScoped, Bool.and_eq_true] at h'
          exact ⟨h'.1.1, h'.1.2⟩
        exact hb.2) a env) := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    have h' := h
    simp only [iffF, impF, WellScoped, Bool.and_eq_true] at h'
    exact ⟨h'.1.1, h'.1.2⟩
  have he : (iffF_wellScoped hb.1 hb.2 : WellScoped d (iffF φ ψ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_iffF_iff (E := E) (hφ := hb.1) (hψ := hb.2) a env

private theorem evalVar_varAt0_three {M : Type u} {d : ℕ} (A a b c : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 3) (varAt 0) = true} :
    EvalVar (varAt 0) hv A (pushEnv a (pushEnv b (pushEnv c env))) = a := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  change pushEnv a (pushEnv b (pushEnv c env)) (0 : Fin (d + 3)) = a
  rw [pushEnv_zero]

private theorem evalVar_varAt1_three {M : Type u} {d : ℕ} (A a b c : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 3) (varAt 1) = true} :
    EvalVar (varAt 1) hv A (pushEnv a (pushEnv b (pushEnv c env))) = b := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  change pushEnv a (pushEnv b (pushEnv c env)) (Fin.succ (0 : Fin (d + 2))) = b
  rw [pushEnv_succ, pushEnv_zero]

private theorem evalVar_varAt2_three {M : Type u} {d : ℕ} (A a b c : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 3) (varAt 2) = true} :
    EvalVar (varAt 2) hv A (pushEnv a (pushEnv b (pushEnv c env))) = c := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  change pushEnv a (pushEnv b (pushEnv c env)) (Fin.succ (1 : Fin (d + 2))) = c
  rw [pushEnv_succ]
  change pushEnv b (pushEnv c env) (Fin.succ (0 : Fin (d + 1))) = c
  rw [pushEnv_succ, pushEnv_zero]


private theorem eval_hasPairAt_rankMem_iff' {γ : Ordinal.{u}} {d : ℕ}
    {pd e T : Var} (hpd : WellScopedVar d pd = true)
    (he : WellScopedVar d e = true) (hT : WellScopedVar d T = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (hasPairAt pd e T) (hasPairAt_wellScoped hpd he hT) A env ↔
      ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val ∈
        (EvalVar T hT A env).val := by
  classical
  unfold hasPairAt
  simp only [Eval]
  constructor
  · rintro ⟨y, hk, hm⟩
    have hk2 : Eval rankMem (kpairAt (.b .z) (liftVar pd) (liftVar e))
        (kpairAt_wellScoped (var_zero_ws d) (liftVar_wellScoped hpd)
          (liftVar_wellScoped he)) A (pushEnv y env) := hk
    have hpair := (eval_kpairAt_rankMem_iff (hp := var_zero_ws d)
      (ha := liftVar_wellScoped hpd) (hb := liftVar_wellScoped he)
      (x := A) (env := pushEnv y env)).mp hk2
    rw [evalVar_liftVar (v := pd) hpd A y env,
      evalVar_liftVar (v := e) he A y env, evalVar_bound_zero'] at hpair
    have hpair' : y.val = ZFSet.pair (EvalVar pd hpd A env).val
        (EvalVar e he A env).val := isKuratowskiPair_iff.mp hpair
    change y.val ∈ (EvalVar (liftVar T) (liftVar_wellScoped hT) A
      (pushEnv y env)).val at hm
    rw [evalVar_liftVar (v := T) hT A y env] at hm
    rwa [hpair'] at hm
  · intro hmem
    have hV : (EvalVar T hT A env).val ∈ ZFSet.vonNeumann γ :=
      (EvalVar T hT A env).property
    have hmemV : ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val ∈
        ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hV hmem
    let y : RankModel γ :=
      ⟨ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val, hmemV⟩
    refine ⟨y, ?_, ?_⟩
    · have hk2 : Eval rankMem (kpairAt (.b .z) (liftVar pd) (liftVar e))
          (kpairAt_wellScoped (var_zero_ws d) (liftVar_wellScoped hpd)
            (liftVar_wellScoped he)) A (pushEnv y env) := by
        apply (eval_kpairAt_rankMem_iff (hp := var_zero_ws d)
          (ha := liftVar_wellScoped hpd) (hb := liftVar_wellScoped he)
          (x := A) (env := pushEnv y env)).mpr
        rw [evalVar_liftVar (v := pd) hpd A y env,
          evalVar_liftVar (v := e) he A y env, evalVar_bound_zero']
        exact isKuratowskiPair_iff.mpr rfl
      exact hk2
    · change y.val ∈ (EvalVar (liftVar T) (liftVar_wellScoped hT) A
        (pushEnv y env)).val
      rw [evalVar_liftVar (v := T) hT A y env]
      exact hmem

private theorem evalVar_varAt0_five {M : Type u} {d : ℕ} (A a b c d0 e0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 5) (varAt 0) = true} :
    EvalVar (varAt 0) hv A
      (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env))))) = a := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  change pushEnv a (pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env)))) (0 : Fin (d + 5)) = a
  rw [pushEnv_zero]

private theorem evalVar_varAt1_five {M : Type u} {d : ℕ} (A a b c d0 e0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 5) (varAt 1) = true} :
    EvalVar (varAt 1) hv A
      (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env))))) = b := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  change pushEnv a (pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env))))
    (Fin.succ (0 : Fin (d + 4))) = b
  rw [pushEnv_succ, pushEnv_zero]

private theorem evalVar_varAt2_five {M : Type u} {d : ℕ} (A a b c d0 e0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 5) (varAt 2) = true} :
    EvalVar (varAt 2) hv A
      (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env))))) = c := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  change pushEnv a (pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env))))
    (Fin.succ (1 : Fin (d + 4))) = c
  rw [pushEnv_succ]
  change pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env))) (Fin.succ (0 : Fin (d + 3))) = c
  rw [pushEnv_succ, pushEnv_zero]

private theorem evalVar_varAt3_five {M : Type u} {d : ℕ} (A a b c d0 e0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 5) (varAt 3) = true} :
    EvalVar (varAt 3) hv A
      (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env))))) = d0 := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  change pushEnv a (pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env))))
    (Fin.succ (2 : Fin (d + 4))) = d0
  rw [pushEnv_succ]
  change pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env))) (Fin.succ (1 : Fin (d + 3))) = d0
  rw [pushEnv_succ]
  change pushEnv c (pushEnv d0 (pushEnv e0 env)) (Fin.succ (0 : Fin (d + 2))) = d0
  rw [pushEnv_succ, pushEnv_zero]

private theorem evalVar_liftBy_five {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (A a b c d0 e0 : M) (env : Fin d → M)
    {hv' : WellScopedVar (d + 5) (liftBy 5 v) = true} :
    EvalVar (liftBy 5 v) hv' A
      (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 (pushEnv e0 env))))) =
        EvalVar v hv A env := by
  simp only [liftBy, liftVar_eval_lower]

/-! ## Internal finite iteration graphs -/

/-- The base value of an iteration graph: the pair at key `0` is `N`. -/
def iterDZeroAt (N G : Var) : Formula :=
  .q (.c (zeroAt (.b .z)) (hasPairAt (.b .z) (liftVar N) (liftVar G)))

theorem iterDZeroAt_wellScoped {d : ℕ} {N G : Var}
    (hN : WellScopedVar d N = true) (hG : WellScopedVar d G = true) :
    WellScoped d (iterDZeroAt N G) = true := by
  unfold iterDZeroAt
  apply q_ws
  apply c_ws
  · exact zeroAt_wellScoped (var_zero_ws d)
  · exact hasPairAt_wellScoped (var_zero_ws d)
      (liftVar_wellScoped hN) (liftVar_wellScoped hG)

/-- The graph of the first `K + 1` values of the iteration of the generalized
diagonal step at `M = V_β`, starting at `N`. -/
def iterDGraphAt (R_len R_ws : RelBuilder) (M N K G : Var) : Formula :=
  .c (isFiniteOrdAt K)
    (.q (.c (succAt (liftVar K) (.b .z))
      (.c (funcGraphAt (liftVar G) (.b .z))
        (.c (iterDZeroAt (liftVar N) (liftVar G))
          (allN 4
            (impF (.m (varAt 3) (liftBy 5 K))
              (impF (succAt (varAt 3) (varAt 2))
                (impF (hasPairAt (varAt 3) (varAt 1) (liftBy 5 G))
                  (impF (hasPairAt (varAt 2) (varAt 0) (liftBy 5 G))
                    (dStepAt R_len R_ws (liftBy 5 M) (varAt 1) (varAt 0)))))))))))

theorem iterDGraphAt_wellScoped {d : ℕ} {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    {M N K G : Var} (hM : WellScopedVar d M = true)
    (hN : WellScopedVar d N = true) (hK : WellScopedVar d K = true)
    (hG : WellScopedVar d G = true) :
    WellScoped d (iterDGraphAt R_len R_ws M N K G) = true := by
  unfold iterDGraphAt
  apply c_ws
  · exact isFiniteOrdAt_wellScoped hK
  · apply q_ws
    apply c_ws
    · exact succAt_wellScoped (liftVar_wellScoped hK) (var_zero_ws d)
    · apply c_ws
      · exact funcGraphAt_wellScoped (liftVar_wellScoped hG) (var_zero_ws d)
      · apply c_ws
        · exact iterDZeroAt_wellScoped (liftVar_wellScoped hN) (liftVar_wellScoped hG)
        · apply allN_wellScoped'
          apply impF_wellScoped
          · exact m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 5) hK)
          · apply impF_wellScoped
            · exact succAt_wellScoped (varAt_wellScoped (by omega))
                (varAt_wellScoped (by omega))
            · apply impF_wellScoped
              · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                  (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 5) hG)
              · apply impF_wellScoped
                · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                    (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 5) hG)
                · exact dStepAt_wellScoped hlen hws (liftBy_wellScoped (n := 5) hM)
                    (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))

/-- The value at index `K` of the internal iteration graph. -/
def iterDAt (R_len R_ws : RelBuilder) (M N K Out : Var) : Formula :=
  .q (.c (iterDGraphAt R_len R_ws (liftVar M) (liftVar N) (liftVar K) (.b .z))
    (hasPairAt (liftVar K) (liftVar Out) (.b .z)))

theorem iterDAt_wellScoped {d : ℕ} {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    {M N K Out : Var} (hM : WellScopedVar d M = true)
    (hN : WellScopedVar d N = true) (hK : WellScopedVar d K = true)
    (hOut : WellScopedVar d Out = true) :
    WellScoped d (iterDAt R_len R_ws M N K Out) = true := by
  unfold iterDAt
  apply q_ws
  apply c_ws
  · exact iterDGraphAt_wellScoped hlen hws (liftVar_wellScoped hM)
      (liftVar_wellScoped hN) (liftVar_wellScoped hK) (var_zero_ws d)
  · exact hasPairAt_wellScoped (liftVar_wellScoped hK)
      (liftVar_wellScoped hOut) (var_zero_ws d)

/-- `V` is one of the finitely many ladder iterates with parameters `m,k ≤ N`. -/
def inLadderRangeAt (R_len R_ws : RelBuilder) (N V : Var) : Formula :=
  exN 4
    (.c (isFiniteOrdAt (varAt 3))
      (.c (isFiniteOrdAt (varAt 2))
        (.c (isGammaPlusAt (varAt 3) (varAt 1))
          (.c (isVonNeumannAt (varAt 1) (varAt 0))
            (.c (iterDAt R_len R_ws (varAt 0) (liftBy 4 N) (varAt 2) (liftBy 4 V))
              (.c (orF (.m (varAt 3) (liftBy 4 N)) (.e (varAt 3) (liftBy 4 N)))
                (orF (.m (varAt 2) (liftBy 4 N)) (.e (varAt 2) (liftBy 4 N)))))))))

theorem inLadderRangeAt_wellScoped {d : ℕ} {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    {N V : Var} (hN : WellScopedVar d N = true) (hV : WellScopedVar d V = true) :
    WellScoped d (inLadderRangeAt R_len R_ws N V) = true := by
  unfold inLadderRangeAt
  apply exN_wellScoped'
  apply c_ws
  · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
  · apply c_ws
    · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
    · apply c_ws
      · exact isGammaPlusAt_wellScoped (varAt_wellScoped (by omega))
          (varAt_wellScoped (by omega))
      · apply c_ws
        · exact isVonNeumannAt_wellScoped (varAt_wellScoped (by omega))
            (varAt_wellScoped (by omega))
        · apply c_ws
          · exact iterDAt_wellScoped hlen hws (varAt_wellScoped (by omega))
              (liftBy_wellScoped (n := 4) hN) (varAt_wellScoped (by omega))
              (liftBy_wellScoped (n := 4) hV)
          · apply c_ws
            · exact orF_wellScoped
                (m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 4) hN))
                (e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 4) hN))
            · exact orF_wellScoped
                (m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 4) hN))
                (e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 4) hN))

/-- The relation builder computing the maximum of the finite ladder range. -/
def ladderMaxAt (R_len R_ws : RelBuilder) : RelBuilder :=
  fun N Out =>
    .c (inLadderRangeAt R_len R_ws N Out)
      (allF (impF (inLadderRangeAt R_len R_ws (liftVar N) (.b .z))
        (orF (.m (.b .z) (liftVar Out)) (.e (.b .z) (liftVar Out)))))

theorem ladderMaxAt_relWellScoped {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws) :
    RelWellScoped (ladderMaxAt R_len R_ws) := by
  intro d N Out hN hOut
  unfold ladderMaxAt
  apply c_ws
  · exact inLadderRangeAt_wellScoped hlen hws hN hOut
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact inLadderRangeAt_wellScoped hlen hws (liftVar_wellScoped hN)
        (var_zero_ws d)
    · exact orF_wellScoped
        (m_ws (var_zero_ws d) (liftVar_wellScoped hOut))
        (e_ws (var_zero_ws d) (liftVar_wellScoped hOut))

/-! ## Rank-model semantics of the internal iteration graph -/

private theorem eval_iterDZeroAt_rankMem_iff {δ : Ordinal.{u}} {d : ℕ}
    {N G : Var} (hN : WellScopedVar d N = true) (hG : WellScopedVar d G = true)
    (hδω : Ordinal.omega0 ≤ δ) (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (iterDZeroAt N G) (iterDZeroAt_wellScoped hN hG) A env ↔
      ZFSet.pair (vnNat.{u} 0) (EvalVar N hN A env).val ∈ (EvalVar G hG A env).val := by
  classical
  unfold iterDZeroAt
  simp only [Eval]
  constructor
  · rintro ⟨key, hz, hp⟩
    have hkey : key.val = vnNat.{u} 0 := by
      have h := (eval_zeroAt_rankMem_iff (d := d + 1) (v := .b .z)
        (var_zero_ws d) A (pushEnv key env)).mp hz
      rw [evalVar_bound_zero'] at h
      rw [vnNat_zero]
      exact h
    have hp' := (eval_hasPairAt_rankMem_iff' (d := d + 1)
      (pd := .b .z) (e := liftVar N) (T := liftVar G)
      (var_zero_ws d) (liftVar_wellScoped hN) (liftVar_wellScoped hG)
      A (pushEnv key env)).mp hp
    rw [evalVar_bound_zero', evalVar_liftVar (v := N) hN A key env,
      evalVar_liftVar (v := G) hG A key env, hkey] at hp'
    exact hp'
  · intro hp
    have hzeroV : vnNat.{u} 0 ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hδω 0
    let key : RankModel δ := ⟨vnNat.{u} 0, hzeroV⟩
    refine ⟨key, ?_, ?_⟩
    · apply (eval_zeroAt_rankMem_iff (d := d + 1) (v := .b .z)
        (var_zero_ws d) A (pushEnv key env)).mpr
      rw [evalVar_bound_zero']
      exact vnNat_zero
    · apply (eval_hasPairAt_rankMem_iff' (d := d + 1)
        (pd := .b .z) (e := liftVar N) (T := liftVar G)
        (var_zero_ws d) (liftVar_wellScoped hN) (liftVar_wellScoped hG)
        A (pushEnv key env)).mpr
      rw [evalVar_bound_zero', evalVar_liftVar (v := N) hN A key env,
        evalVar_liftVar (v := G) hG A key env]
      simpa only [key] using hp

private theorem mem_vonNeumann_snd_of_pair_mem'' {δ : Ordinal.{u}} {k v : ZFSet.{u}}
    (hpairV : ZFSet.pair k v ∈ ZFSet.vonNeumann δ) :
    v ∈ ZFSet.vonNeumann δ := by
  have hsetV : ({k, v} : ZFSet.{u}) ∈ ZFSet.vonNeumann δ := by
    apply (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpairV
    rw [ZFSet.pair]
    exact ZFSet.mem_pair.mpr (Or.inr rfl)
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hsetV
    (ZFSet.mem_pair.mpr (Or.inr rfl))

private theorem graphMaps_of_pair_mem {F : ZFSet.{u}} {a b : ZFSet.{u}}
    (h : ZFSet.pair a b ∈ F) : GraphMaps F a b :=
  ⟨ZFSet.pair a b, h, isKuratowskiPair_iff.mpr rfl⟩

private theorem pair_mem_of_graphMaps {F : ZFSet.{u}} {a b : ZFSet.{u}}
    (h : GraphMaps F a b) : ZFSet.pair a b ∈ F := by
  rcases h with ⟨p, hp, hk⟩
  rwa [isKuratowskiPair_iff.mp hk] at hp

private theorem eval_iterDGraphAt_rankMem_iff_forward {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ6 : β + 6 ≤ δ)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {d : ℕ} {M N K G : Var} (hM : WellScopedVar d M = true)
    (hN : WellScopedVar d N = true) (hK : WellScopedVar d K = true)
    (hG : WellScopedVar d G = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    {n k : ℕ} (hNv : (EvalVar N hN A env).val = vnNat.{u} n)
    (hKv : (EvalVar K hK A env).val = vnNat.{u} k)
    (hEval : Eval rankMem (iterDGraphAt R_len R_ws M N K G)
        (iterDGraphAt_wellScoped hlen hws hM hN hK hG) A env) :
      (EvalVar G hG A env).val =
        natSeqGraph.{u} (fun j => (D.{u} β hβ)^[j] n) (k + 1) := by
  classical
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ6
  unfold iterDGraphAt at hEval
  simp only [Eval] at hEval
  rcases hEval with ⟨hFin, k1, hsuccK, hfuncE, hzeroE, hstepE⟩
  have hk1val : k1.val = vnNat.{u} (k + 1) := by
    have hs := (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 1)
      (inp := liftVar K) (out := .b .z) (liftVar_wellScoped hK)
      (var_zero_ws d) A (pushEnv k1 env)).mp hsuccK
    rw [evalVar_liftVar (v := K) hK A k1 env, evalVar_bound_zero', hKv] at hs
    exact hs.trans (vnNat_succ k).symm
  have hfunc := (eval_funcGraphAt_rankMem_iff (γ := δ) (d := d + 1)
    (F := liftVar G) (D := .b .z) (liftVar_wellScoped hG) (var_zero_ws d)
    A (pushEnv k1 env)).mp hfuncE
  rw [evalVar_liftVar (v := G) hG A k1 env, evalVar_bound_zero', hk1val] at hfunc
  have hbase : GraphMaps (EvalVar G hG A env).val (vnNat.{u} 0) (vnNat.{u} n) := by
    have hz := (eval_iterDZeroAt_rankMem_iff (δ := δ) (d := d + 1)
      (N := liftVar N) (G := liftVar G) (liftVar_wellScoped hN)
      (liftVar_wellScoped hG) hδω A (pushEnv k1 env)).mp hzeroE
    rw [evalVar_liftVar (v := N) hN A k1 env,
      evalVar_liftVar (v := G) hG A k1 env, hNv] at hz
    exact graphMaps_of_pair_mem hz
  have hstepLaw : ∀ i < k, ∀ x y : ZFSet.{u},
      GraphMaps (EvalVar G hG A env).val (vnNat.{u} i) x →
      GraphMaps (EvalVar G hG A env).val (vnNat.{u} (i + 1)) y →
      ∀ q : ℕ, x = vnNat.{u} q → y = vnNat.{u} (D.{u} β hβ q) := by
    intro i hi x y hxmap hymap q hxq
    have hiV : vnNat.{u} i ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hδω i
    have hi1V : vnNat.{u} (i + 1) ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hδω (i + 1)
    have hxV : x ∈ ZFSet.vonNeumann δ :=
      mem_vonNeumann_snd_of_pair_mem'' (by
        apply (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (EvalVar G hG A env).property
        exact pair_mem_of_graphMaps hxmap)
    have hyV : y ∈ ZFSet.vonNeumann δ :=
      mem_vonNeumann_snd_of_pair_mem'' (by
        apply (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (EvalVar G hG A env).property
        exact pair_mem_of_graphMaps hymap)
    let ir : RankModel δ := ⟨vnNat.{u} i, hiV⟩
    let i1r : RankModel δ := ⟨vnNat.{u} (i + 1), hi1V⟩
    let xr : RankModel δ := ⟨x, hxV⟩
    let yr : RankModel δ := ⟨y, hyV⟩
    let E1 : Fin (d + 1) → RankModel δ := pushEnv k1 env
    let E5 : Fin (d + 5) → RankModel δ :=
      pushEnv yr (pushEnv xr (pushEnv i1r (pushEnv ir E1)))
    have a1 := (eval_allF_iff_any (E := rankMem) A E1).mp hstepE ir
    have a2 := (eval_allF_iff_any (E := rankMem) A (pushEnv ir E1)).mp a1 i1r
    have a3 := (eval_allF_iff_any (E := rankMem) A
      (pushEnv i1r (pushEnv ir E1))).mp a2 xr
    have a4 := (eval_allF_iff_any (E := rankMem) A
      (pushEnv xr (pushEnv i1r (pushEnv ir E1)))).mp a3 yr
    have a5 := (eval_impF_iff_any (E := rankMem) A E5).mp a4
    have a6 := a5 (by
      simp only [Eval]
      change (EvalVar (varAt 3) (varAt_wellScoped (d := d + 5) (by omega)) A E5).val ∈
        (EvalVar (liftBy 5 K) (liftBy_wellScoped (n := 5) hK) A E5).val
      rw [evalVar_varAt3_five A yr xr i1r ir k1 env,
        evalVar_liftBy_five hK A yr xr i1r ir k1 env, hKv]
      exact (vnNat_mem_iff i k).mpr hi)
    have a7 := (eval_impF_iff_any (E := rankMem) A E5).mp a6
    have a8 := a7 (by
      apply (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 5)
        (inp := varAt 3) (out := varAt 2)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) A E5).mpr
      rw [evalVar_varAt3_five A yr xr i1r ir k1 env,
        evalVar_varAt2_five A yr xr i1r ir k1 env]
      exact vnNat_succ i)
    have a9 := (eval_impF_iff_any (E := rankMem) A E5).mp a8
    have a10 := a9 (by
      apply (eval_hasPairAt_rankMem_iff' (d := d + 5)
        (pd := varAt 3) (e := varAt 1) (T := liftBy 5 G)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 5) hG) A E5).mpr
      rw [evalVar_varAt3_five A yr xr i1r ir k1 env,
        evalVar_varAt1_five A yr xr i1r ir k1 env,
        evalVar_liftBy_five hG A yr xr i1r ir k1 env]
      simpa only [ir, xr] using pair_mem_of_graphMaps hxmap)
    have a11 := (eval_impF_iff_any (E := rankMem) A E5).mp a10
    have a12 := a11 (by
      apply (eval_hasPairAt_rankMem_iff' (d := d + 5)
        (pd := varAt 2) (e := varAt 0) (T := liftBy 5 G)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 5) hG) A E5).mpr
      rw [evalVar_varAt2_five A yr xr i1r ir k1 env,
        evalVar_varAt0_five A yr xr i1r ir k1 env,
        evalVar_liftBy_five hG A yr xr i1r ir k1 env]
      simpa only [i1r, yr] using pair_mem_of_graphMaps hymap)
    have hMβ' : (EvalVar (liftBy 5 M) (liftBy_wellScoped (n := 5) hM) A E5).val =
        ZFSet.vonNeumann β := by
      rw [evalVar_liftBy_five hM A yr xr i1r ir k1 env]
      exact hMβ
    have hNv' : (EvalVar (varAt 1) (varAt_wellScoped (d := d + 5) (by omega)) A E5).val =
        vnNat.{u} q := by
      rw [evalVar_varAt1_five A yr xr i1r ir k1 env]
      exact hxq
    have hout := (eval_dStepAt_iff (β := β) (δ := δ) hβ hδ6 hlen hws
      hrep_len hrep_ws (d := d + 5) (M := liftBy 5 M) (N := varAt 1)
      (Out := varAt 0) (liftBy_wellScoped (n := 5) hM)
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) A E5
      hMβ' (n := q) hNv').mp a12
    rw [evalVar_varAt0_five A yr xr i1r ir k1 env] at hout
    exact hout
  have hiter := graphMaps_iter_unique (F := (EvalVar G hG A env).val)
    (n := k) (c₀ := n) (f := fun t => D.{u} β hβ t) hfunc hbase hstepLaw
  apply ZFSet.ext
  intro p
  constructor
  · intro hp
    rcases hfunc.1 p hp with ⟨a, b, ha, hk⟩
    rcases mem_vnNat_iff.mp ha with ⟨i, hi, hival⟩
    have hmap : GraphMaps (EvalVar G hG A env).val (vnNat.{u} i) b := by
      refine ⟨p, hp, ?_⟩
      simpa only [hival] using hk
    have hb := hiter i (Nat.lt_succ_iff.mp hi) b hmap
    rw [mem_natSeqGraph_iff]
    refine ⟨i, hi, ?_⟩
    have hpv : p = ZFSet.pair a b := isKuratowskiPair_iff.mp hk
    rw [hpv, hival, hb]
  · intro hp
    rcases mem_natSeqGraph_iff.mp hp with ⟨i, hi, hpv⟩
    have haD : vnNat.{u} i ∈ vnNat.{u} (k + 1) :=
      mem_vnNat_iff.mpr ⟨i, hi, rfl⟩
    rcases hfunc.2 (vnNat.{u} i) haD with ⟨b, hmap, huniq⟩
    have hb := hiter i (Nat.lt_succ_iff.mp hi) b hmap
    have hmem := pair_mem_of_graphMaps hmap
    rw [hb] at hmem
    rw [hpv]
    exact hmem
theorem eval_iterDGraphAt_rankMem_iff {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ6 : β + 6 ≤ δ)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {d : ℕ} {M N K G : Var} (hM : WellScopedVar d M = true)
    (hN : WellScopedVar d N = true) (hK : WellScopedVar d K = true)
    (hG : WellScopedVar d G = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    {n k : ℕ} (hNv : (EvalVar N hN A env).val = vnNat.{u} n)
    (hKv : (EvalVar K hK A env).val = vnNat.{u} k) :
    Eval rankMem (iterDGraphAt R_len R_ws M N K G)
        (iterDGraphAt_wellScoped hlen hws hM hN hK hG) A env ↔
      (EvalVar G hG A env).val =
        natSeqGraph.{u} (fun j => (D.{u} β hβ)^[j] n) (k + 1) := by
  classical
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ6
  constructor
  · intro hE
    exact eval_iterDGraphAt_rankMem_iff_forward hβ hδ6 hlen hws hrep_len hrep_ws
      hM hN hK hG A env hMβ hNv hKv hE
  · intro hGval
    unfold iterDGraphAt
    simp only [Eval]
    let f : ℕ → ℕ := fun j => (D.{u} β hβ)^[j] n
    have hFin : Eval rankMem (isFiniteOrdAt K) (isFiniteOrdAt_wellScoped hK) A env :=
      (eval_isFiniteOrdAt_rankMem_iff hK A env).mpr ⟨k, hKv⟩
    have hk1V : vnNat.{u} (k + 1) ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hδω (k + 1)
    let k1 : RankModel δ := ⟨vnNat.{u} (k + 1), hk1V⟩
    have hk1val : k1.val = vnNat.{u} (k + 1) := rfl
    have hsuccK : Eval rankMem (succAt (liftVar K) (.b .z))
        (succAt_wellScoped (liftVar_wellScoped hK) (var_zero_ws d)) A
        (pushEnv k1 env) := by
      apply (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 1)
        (inp := liftVar K) (out := .b .z) (liftVar_wellScoped hK)
        (var_zero_ws d) A (pushEnv k1 env)).mpr
      rw [evalVar_liftVar (v := K) hK A k1 env, evalVar_bound_zero', hKv]
      exact vnNat_succ k
    have hfuncE : Eval rankMem (funcGraphAt (liftVar G) (.b .z))
        (funcGraphAt_wellScoped (liftVar_wellScoped hG) (var_zero_ws d)) A
        (pushEnv k1 env) := by
      apply (eval_funcGraphAt_rankMem_iff (γ := δ) (d := d + 1)
        (F := liftVar G) (D := .b .z) (liftVar_wellScoped hG) (var_zero_ws d)
        A (pushEnv k1 env)).mpr
      rw [evalVar_liftVar (v := G) hG A k1 env, evalVar_bound_zero', hk1val, hGval]
      exact isFuncGraph_natSeqGraph f (k + 1)
    have hzeroE : Eval rankMem (iterDZeroAt (liftVar N) (liftVar G))
        (iterDZeroAt_wellScoped (liftVar_wellScoped hN) (liftVar_wellScoped hG)) A
        (pushEnv k1 env) := by
      apply (eval_iterDZeroAt_rankMem_iff (δ := δ) (d := d + 1)
        (N := liftVar N) (G := liftVar G) (liftVar_wellScoped hN)
        (liftVar_wellScoped hG) hδω A (pushEnv k1 env)).mpr
      rw [evalVar_liftVar (v := N) hN A k1 env,
        evalVar_liftVar (v := G) hG A k1 env, hNv, hGval]
      exact mem_natSeqGraph_iff.mpr ⟨0, Nat.zero_lt_succ k, by simp⟩
    have hstepE : Eval rankMem
        (allN 4
          (impF (.m (varAt 3) (liftBy 5 K))
            (impF (succAt (varAt 3) (varAt 2))
              (impF (hasPairAt (varAt 3) (varAt 1) (liftBy 5 G))
                (impF (hasPairAt (varAt 2) (varAt 0) (liftBy 5 G))
                  (dStepAt R_len R_ws (liftBy 5 M) (varAt 1) (varAt 0)))))))
        (by
          apply allN_wellScoped'
          apply impF_wellScoped
          · exact m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 5) hK)
          · apply impF_wellScoped
            · exact succAt_wellScoped (varAt_wellScoped (by omega))
                (varAt_wellScoped (by omega))
            · apply impF_wellScoped
              · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                  (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 5) hG)
              · apply impF_wellScoped
                · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                    (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 5) hG)
                · exact dStepAt_wellScoped hlen hws (liftBy_wellScoped (n := 5) hM)
                    (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)))
        A (pushEnv k1 env) := by
      apply (eval_allF_iff_any (E := rankMem) A (pushEnv k1 env)).mpr
      intro ir
      apply (eval_allF_iff_any (E := rankMem) A (pushEnv ir (pushEnv k1 env))).mpr
      intro i1r
      apply (eval_allF_iff_any (E := rankMem) A
        (pushEnv i1r (pushEnv ir (pushEnv k1 env)))).mpr
      intro ur
      apply (eval_allF_iff_any (E := rankMem) A
        (pushEnv ur (pushEnv i1r (pushEnv ir (pushEnv k1 env))))).mpr
      intro vr
      let E5 : Fin (d + 5) → RankModel δ :=
        pushEnv vr (pushEnv ur (pushEnv i1r (pushEnv ir (pushEnv k1 env))))
      apply (eval_impF_iff_any (E := rankMem) A E5).mpr
      intro hdom
      apply (eval_impF_iff_any (E := rankMem) A E5).mpr
      intro hsucc1
      apply (eval_impF_iff_any (E := rankMem) A E5).mpr
      intro hp1
      apply (eval_impF_iff_any (E := rankMem) A E5).mpr
      intro hp2
      have hdom' := hdom
      simp only [Eval] at hdom'
      change (EvalVar (varAt 3) (varAt_wellScoped (d := d + 5) (by omega)) A E5).val ∈
        (EvalVar (liftBy 5 K) (liftBy_wellScoped (n := 5) hK) A E5).val at hdom'
      rw [evalVar_varAt3_five A vr ur i1r ir k1 env,
        evalVar_liftBy_five hK A vr ur i1r ir k1 env, hKv] at hdom'
      rcases mem_vnNat_iff.mp hdom' with ⟨i, hi, hival⟩
      have hsucc' := (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 5)
        (inp := varAt 3) (out := varAt 2)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) A E5).mp hsucc1
      rw [evalVar_varAt3_five A vr ur i1r ir k1 env,
        evalVar_varAt2_five A vr ur i1r ir k1 env, hival] at hsucc'
      have hi1val : i1r.val = vnNat.{u} (i + 1) := by
        rw [hsucc', ← vnNat_succ i]
      have hp1' := (eval_hasPairAt_rankMem_iff' (d := d + 5)
        (pd := varAt 3) (e := varAt 1) (T := liftBy 5 G)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 5) hG) A E5).mp hp1
      rw [evalVar_varAt3_five A vr ur i1r ir k1 env,
        evalVar_varAt1_five A vr ur i1r ir k1 env,
        evalVar_liftBy_five hG A vr ur i1r ir k1 env, hival, hGval] at hp1'
      rcases mem_natSeqGraph_iff.mp hp1' with ⟨a, ha, hpa⟩
      have hai : a = i := vnNat_injective (ZFSet.pair_inj.mp hpa).1.symm
      have hur : ur.val = vnNat.{u} (f i) := by
        have h := (ZFSet.pair_inj.mp hpa).2
        rw [hai] at h
        simpa only [f] using h
      have hp2' := (eval_hasPairAt_rankMem_iff' (d := d + 5)
        (pd := varAt 2) (e := varAt 0) (T := liftBy 5 G)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 5) hG) A E5).mp hp2
      rw [evalVar_varAt2_five A vr ur i1r ir k1 env,
        evalVar_varAt0_five A vr ur i1r ir k1 env,
        evalVar_liftBy_five hG A vr ur i1r ir k1 env, hi1val, hGval] at hp2'
      rcases mem_natSeqGraph_iff.mp hp2' with ⟨b, hb, hpb⟩
      have hbi : b = i + 1 := vnNat_injective (ZFSet.pair_inj.mp hpb).1.symm
      have hvr : vr.val = vnNat.{u} (f (i + 1)) := by
        have h := (ZFSet.pair_inj.mp hpb).2
        rw [hbi] at h
        simpa only [f] using h
      have hMβ' : (EvalVar (liftBy 5 M) (liftBy_wellScoped (n := 5) hM) A E5).val =
          ZFSet.vonNeumann β := by
        rw [evalVar_liftBy_five hM A vr ur i1r ir k1 env]
        exact hMβ
      have hNv' : (EvalVar (varAt 1) (varAt_wellScoped (d := d + 5) (by omega)) A E5).val =
          vnNat.{u} (f i) := by
        rw [evalVar_varAt1_five A vr ur i1r ir k1 env]
        exact hur
      apply (eval_dStepAt_iff (β := β) (δ := δ) hβ hδ6 hlen hws
        hrep_len hrep_ws (d := d + 5) (M := liftBy 5 M) (N := varAt 1)
        (Out := varAt 0) (liftBy_wellScoped (n := 5) hM)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) A E5
        hMβ' (n := f i) hNv').mpr
      rw [evalVar_varAt0_five A vr ur i1r ir k1 env, hvr]
      congr 1
      simp only [f]
      rw [Function.iterate_succ_apply']
    exact ⟨hFin, k1, hsuccK, hfuncE, hzeroE, hstepE⟩
theorem eval_iterDAt_iff {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ6 : β + 6 ≤ δ)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {d : ℕ} {M N K Out : Var} (hM : WellScopedVar d M = true)
    (hN : WellScopedVar d N = true) (hK : WellScopedVar d K = true)
    (hOut : WellScopedVar d Out = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    {n k : ℕ} (hNv : (EvalVar N hN A env).val = vnNat.{u} n)
    (hKv : (EvalVar K hK A env).val = vnNat.{u} k) :
    Eval rankMem (iterDAt R_len R_ws M N K Out)
        (iterDAt_wellScoped hlen hws hM hN hK hOut) A env ↔
      (EvalVar Out hOut A env).val =
        vnNat.{u} ((D.{u} β hβ)^[k] n) := by
  classical
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ6
  unfold iterDAt
  simp only [Eval]
  constructor
  · rintro ⟨G, hG, hp⟩
    have hGval := (eval_iterDGraphAt_rankMem_iff (β := β) (δ := δ) hβ hδ6
      hlen hws hrep_len hrep_ws (d := d + 1) (M := liftVar M) (N := liftVar N)
      (K := liftVar K) (G := .b .z) (liftVar_wellScoped hM)
      (liftVar_wellScoped hN) (liftVar_wellScoped hK) (var_zero_ws d)
      A (pushEnv G env)
      (by rw [evalVar_liftVar (v := M) hM A G env]; exact hMβ)
      (n := n) (by rw [evalVar_liftVar (v := N) hN A G env]; exact hNv)
      (k := k) (by rw [evalVar_liftVar (v := K) hK A G env]; exact hKv)).mp hG
    rw [evalVar_bound_zero'] at hGval
    have hp' := (eval_hasPairAt_rankMem_iff' (d := d + 1)
      (pd := liftVar K) (e := liftVar Out) (T := .b .z)
      (liftVar_wellScoped hK) (liftVar_wellScoped hOut) (var_zero_ws d)
      A (pushEnv G env)).mp hp
    rw [evalVar_liftVar (v := K) hK A G env,
      evalVar_liftVar (v := Out) hOut A G env, evalVar_bound_zero',
      hKv, hGval] at hp'
    rcases mem_natSeqGraph_iff.mp hp' with ⟨i, hi, hpair⟩
    have hik : i = k := vnNat_injective (ZFSet.pair_inj.mp hpair).1.symm
    subst hik
    exact (ZFSet.pair_inj.mp hpair).2
  · intro hOutv
    let f : ℕ → ℕ := fun j => (D.{u} β hβ)^[j] n
    have hGmem : natSeqGraph.{u} f (k + 1) ∈ ZFSet.vonNeumann δ :=
      natSeqGraph_mem_vonNeumann hδω f (k + 1)
    let Gr : RankModel δ := ⟨natSeqGraph.{u} f (k + 1), hGmem⟩
    refine ⟨Gr, ?_, ?_⟩
    · apply (eval_iterDGraphAt_rankMem_iff (β := β) (δ := δ) hβ hδ6
        hlen hws hrep_len hrep_ws (d := d + 1) (M := liftVar M) (N := liftVar N)
        (K := liftVar K) (G := .b .z) (liftVar_wellScoped hM)
        (liftVar_wellScoped hN) (liftVar_wellScoped hK) (var_zero_ws d)
        A (pushEnv Gr env)
        (by rw [evalVar_liftVar (v := M) hM A Gr env]; exact hMβ)
        (n := n) (by rw [evalVar_liftVar (v := N) hN A Gr env]; exact hNv)
        (k := k) (by rw [evalVar_liftVar (v := K) hK A Gr env]; exact hKv)).mpr
      rw [evalVar_bound_zero']
    · apply (eval_hasPairAt_rankMem_iff' (d := d + 1)
        (pd := liftVar K) (e := liftVar Out) (T := .b .z)
        (liftVar_wellScoped hK) (liftVar_wellScoped hOut) (var_zero_ws d)
        A (pushEnv Gr env)).mpr
      rw [evalVar_liftVar (v := K) hK A Gr env,
        evalVar_liftVar (v := Out) hOut A Gr env, evalVar_bound_zero', hKv, hOutv]
      refine mem_natSeqGraph_iff.mpr ⟨k, Nat.lt_succ_self k, ?_⟩
      simp only [f]

private theorem eval_inLadderRangeAt_iff_forward {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {n : ℕ}
    (hδ : γ + (n : Ordinal.{u}) + 6 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {d : ℕ} {N V : Var} (hN : WellScopedVar d N = true)
    (hV : WellScopedVar d V = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hNv : (EvalVar N hN A env).val = vnNat.{u} n)
    (hEval : Eval rankMem (inLadderRangeAt R_len R_ws N V)
        (inLadderRangeAt_wellScoped hlen hws hN hV) A env) :
      let hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
      ∃ m ≤ n, ∃ k ≤ n,
        (EvalVar V hV A env).val =
          vnNat.{u} ((D.{u} (γ + (m : Ordinal.{u}))
            (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))))^[k] n) := by
  classical
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hγδ : γ < δ := by
    have hlt : γ < γ + (n : Ordinal.{u}) + 6 := by
      rw [add_assoc]
      exact lt_add_of_pos_right γ (by
        have hnat : (0 : ℕ) < n + 6 := by omega
        have hcast : ((n + 6 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) + 6 := by
          simp [Nat.cast_add]
        rw [← hcast]
        exact Nat.cast_lt.mpr hnat)
    exact hlt.trans_le hδ
  have hδω0 : Ordinal.omega0 ≤ δ := hγ.trans (le_of_lt hγδ)
  unfold inLadderRangeAt at hEval
  simp only [exN, Eval] at hEval
  rcases hEval with ⟨mR, kR, AR, VmR, hfinm, hfink, hgam, hvn, hiter, hle1, hle2⟩
  let E4 : Fin (d + 4) → RankModel δ :=
    pushEnv VmR (pushEnv AR (pushEnv kR (pushEnv mR env)))
  have hmFin := (eval_isFiniteOrdAt_rankMem_iff (d := d + 4)
    (v := varAt 3) (varAt_wellScoped (by omega)) A E4).mp hfinm
  have hkFin := (eval_isFiniteOrdAt_rankMem_iff (d := d + 4)
    (v := varAt 2) (varAt_wellScoped (by omega)) A E4).mp hfink
  rw [evalVar_varAt3_four A VmR AR kR mR env] at hmFin
  rw [evalVar_varAt2_four A VmR AR kR mR env] at hkFin
  rcases hmFin with ⟨m, hmv⟩
  rcases hkFin with ⟨k, hkv⟩
  have hle1' := (eval_orF_iff (E := rankMem)
    (hφ := m_ws (varAt_wellScoped (d := d + 4) (by omega))
      (liftBy_wellScoped (n := 4) hN))
    (hψ := e_ws (varAt_wellScoped (by omega))
      (liftBy_wellScoped (n := 4) hN)) A E4).mp hle1
  have hmn : m ≤ n := by
    rcases hle1' with hmem | heq
    · have h := hmem
      simp only [Eval] at h
      change (EvalVar (varAt 3) (varAt_wellScoped (d := d + 4) (by omega)) A E4).val ∈
        (EvalVar (liftBy 4 N) (liftBy_wellScoped (n := 4) hN) A E4).val at h
      rw [evalVar_varAt3_four A VmR AR kR mR env,
        evalVar_liftBy_four hN A VmR AR kR mR env, hmv, hNv] at h
      rcases mem_vnNat_iff.mp h with ⟨j, hj, hjv⟩
      have hmj : m = j := vnNat_injective hjv
      subst hmj
      exact le_of_lt hj
    · have h := heq
      simp only [Eval] at h
      change EvalVar (varAt 3) (varAt_wellScoped (d := d + 4) (by omega)) A E4 =
        EvalVar (liftBy 4 N) (liftBy_wellScoped (n := 4) hN) A E4 at h
      rw [evalVar_varAt3_four A VmR AR kR mR env,
        evalVar_liftBy_four hN A VmR AR kR mR env] at h
      exact le_of_eq (vnNat_injective (by
        have hv : mR.val = (EvalVar N hN A env).val :=
          congrArg (fun x : RankModel δ => x.val) h
        rw [hmv, hNv] at hv
        exact hv))
  have hle2' := (eval_orF_iff (E := rankMem)
    (hφ := m_ws (varAt_wellScoped (d := d + 4) (by omega))
      (liftBy_wellScoped (n := 4) hN))
    (hψ := e_ws (varAt_wellScoped (by omega))
      (liftBy_wellScoped (n := 4) hN)) A E4).mp hle2
  have hkn : k ≤ n := by
    rcases hle2' with hmem | heq
    · have h := hmem
      simp only [Eval] at h
      change (EvalVar (varAt 2) (varAt_wellScoped (d := d + 4) (by omega)) A E4).val ∈
        (EvalVar (liftBy 4 N) (liftBy_wellScoped (n := 4) hN) A E4).val at h
      rw [evalVar_varAt2_four A VmR AR kR mR env,
        evalVar_liftBy_four hN A VmR AR kR mR env, hkv, hNv] at h
      rcases mem_vnNat_iff.mp h with ⟨j, hj, hjv⟩
      have hkj : k = j := vnNat_injective hjv
      subst hkj
      exact le_of_lt hj
    · have h := heq
      simp only [Eval] at h
      change EvalVar (varAt 2) (varAt_wellScoped (d := d + 4) (by omega)) A E4 =
        EvalVar (liftBy 4 N) (liftBy_wellScoped (n := 4) hN) A E4 at h
      rw [evalVar_varAt2_four A VmR AR kR mR env,
        evalVar_liftBy_four hN A VmR AR kR mR env] at h
      exact le_of_eq (vnNat_injective (by
        have hv : kR.val = (EvalVar N hN A env).val :=
          congrArg (fun x : RankModel δ => x.val) h
        rw [hkv, hNv] at hv
        exact hv))
  have hδ4m : γ + (m : Ordinal.{u}) + 4 ≤ δ := by
    have h1 : γ + (m : Ordinal.{u}) ≤ γ + (n : Ordinal.{u}) :=
      add_le_add (le_rfl : γ ≤ γ) (Nat.cast_le.mpr hmn)
    have h2 : (4 : Ordinal.{u}) ≤ 6 := Nat.cast_le.mpr (by decide)
    exact (add_le_add h1 h2).trans hδ
  have hδ6m : γ + (m : Ordinal.{u}) + 6 ≤ δ := by
    have h1 : γ + (m : Ordinal.{u}) ≤ γ + (n : Ordinal.{u}) :=
      add_le_add (le_rfl : γ ≤ γ) (Nat.cast_le.mpr hmn)
    exact (add_le_add h1 (le_rfl : (6 : Ordinal.{u}) ≤ 6)).trans hδ
  have hgamv := (eval_isGammaPlusAt_rankMem_iff (γ := γ) (δ := δ) hlim
    (m := m) hδ4m hδω (d := d + 4) (M := varAt 3) (Avar := varAt 1)
    (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) A E4
    (by rw [evalVar_varAt3_four A VmR AR kR mR env]; exact hmv)).mp hgam
  have hAeqVar : (EvalVar (varAt 1) (varAt_wellScoped (d := d + 4) (by omega)) A E4).val =
      (γ + (m : Ordinal.{u})).toZFSet := hgamv
  have hAeq : AR.val = (γ + (m : Ordinal.{u})).toZFSet := by
    have h := hgamv
    rw [evalVar_varAt1_four A VmR AR kR mR env] at h
    exact h
  have hvnv := (eval_isVonNeumannAt_rankMem_iff (α := γ + (m : Ordinal.{u}))
    (δ := δ) (by simpa only [add_assoc] using hδ4m) (d := d + 4)
    (A := varAt 1) (M := varAt 0) (varAt_wellScoped (by omega))
    (varAt_wellScoped (by omega)) A E4 hAeqVar).mp hvn
  have hvnVar : (EvalVar (varAt 0) (varAt_wellScoped (d := d + 4) (by omega)) A E4).val =
      ZFSet.vonNeumann (γ + (m : Ordinal.{u})) := hvnv
  rw [evalVar_varAt0_four A VmR AR kR mR env] at hvnv
  have hiterV := (eval_iterDAt_iff (β := γ + (m : Ordinal.{u}))
    (δ := δ) (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u}))))
    (by simpa only [add_assoc] using hδ6m) hlen hws hrep_len hrep_ws
    (d := d + 4) (M := varAt 0) (N := liftBy 4 N) (K := varAt 2)
    (Out := liftBy 4 V) (varAt_wellScoped (by omega))
    (liftBy_wellScoped (n := 4) hN) (varAt_wellScoped (by omega))
    (liftBy_wellScoped (n := 4) hV) A E4
    hvnVar
    (n := n) (by rw [evalVar_liftBy_four hN A VmR AR kR mR env]; exact hNv)
    (k := k) (by rw [evalVar_varAt2_four A VmR AR kR mR env]; exact hkv)).mp hiter
  rw [evalVar_liftBy_four hV A VmR AR kR mR env] at hiterV
  refine ⟨m, hmn, k, hkn, ?_⟩
  exact hiterV
theorem eval_inLadderRangeAt_iff {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {n : ℕ}
    (hδ : γ + (n : Ordinal.{u}) + 6 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {d : ℕ} {N V : Var} (hN : WellScopedVar d N = true)
    (hV : WellScopedVar d V = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hNv : (EvalVar N hN A env).val = vnNat.{u} n) :
    Eval rankMem (inLadderRangeAt R_len R_ws N V)
        (inLadderRangeAt_wellScoped hlen hws hN hV) A env ↔
      let hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
      ∃ m ≤ n, ∃ k ≤ n,
        (EvalVar V hV A env).val =
          vnNat.{u} ((D.{u} (γ + (m : Ordinal.{u}))
            (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))))^[k] n) := by
  classical
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hγδ : γ < δ := by
    have hlt : γ < γ + (n : Ordinal.{u}) + 6 := by
      rw [add_assoc]
      exact lt_add_of_pos_right γ (by
        have hnat : (0 : ℕ) < n + 6 := by omega
        have hcast : ((n + 6 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) + 6 := by
          simp [Nat.cast_add]
        rw [← hcast]
        exact Nat.cast_lt.mpr hnat)
    exact hlt.trans_le hδ
  have hδω0 : Ordinal.omega0 ≤ δ := hγ.trans (le_of_lt hγδ)
  constructor
  · intro hE
    exact eval_inLadderRangeAt_iff_forward hlim hδ hδω hlen hws hrep_len hrep_ws hN hV A env hNv hE
  · intro hrange
    unfold inLadderRangeAt
    simp only [exN, Eval]
    rcases hrange with ⟨m, hmn, k, hkn, hval⟩
    have hδ4m : γ + (m : Ordinal.{u}) + 4 ≤ δ := by
      have h1 : γ + (m : Ordinal.{u}) ≤ γ + (n : Ordinal.{u}) :=
        add_le_add (le_rfl : γ ≤ γ) (Nat.cast_le.mpr hmn)
      have h2 : (4 : Ordinal.{u}) ≤ 6 := Nat.cast_le.mpr (by decide)
      exact (add_le_add h1 h2).trans hδ
    have hδ6m : γ + (m : Ordinal.{u}) + 6 ≤ δ := by
      have h1 : γ + (m : Ordinal.{u}) ≤ γ + (n : Ordinal.{u}) :=
        add_le_add (le_rfl : γ ≤ γ) (Nat.cast_le.mpr hmn)
      exact (add_le_add h1 (le_rfl : (6 : Ordinal.{u}) ≤ 6)).trans hδ
    have hAless : γ + (m : Ordinal.{u}) < δ :=
      (ordinal_lt_add_four (γ + (m : Ordinal.{u}))).trans_le hδ4m
    let mR : RankModel δ := ⟨vnNat.{u} m, vnNat_mem_vonNeumann_of_omega0_le hδω0 m⟩
    let kR : RankModel δ := ⟨vnNat.{u} k, vnNat_mem_vonNeumann_of_omega0_le hδω0 k⟩
    let AR : RankModel δ :=
      ⟨(γ + (m : Ordinal.{u})).toZFSet, by
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact hAless⟩
    let VmR : RankModel δ :=
      ⟨ZFSet.vonNeumann (γ + (m : Ordinal.{u})), by
        rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
        exact hAless⟩
    let E4 : Fin (d + 4) → RankModel δ :=
      pushEnv VmR (pushEnv AR (pushEnv kR (pushEnv mR env)))
    refine ⟨mR, kR, AR, VmR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply (eval_isFiniteOrdAt_rankMem_iff (d := d + 4)
        (v := varAt 3) (varAt_wellScoped (by omega)) A E4).mpr
      refine ⟨m, ?_⟩
      rw [evalVar_varAt3_four A VmR AR kR mR env]
    · apply (eval_isFiniteOrdAt_rankMem_iff (d := d + 4)
        (v := varAt 2) (varAt_wellScoped (by omega)) A E4).mpr
      refine ⟨k, ?_⟩
      rw [evalVar_varAt2_four A VmR AR kR mR env]
    · apply (eval_isGammaPlusAt_rankMem_iff (γ := γ) (δ := δ) hlim (m := m)
        hδ4m hδω (d := d + 4) (M := varAt 3) (Avar := varAt 1)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) A E4 ?_).mpr
      · rw [evalVar_varAt1_four A VmR AR kR mR env]
      · rw [evalVar_varAt3_four A VmR AR kR mR env]
    · apply (eval_isVonNeumannAt_rankMem_iff (α := γ + (m : Ordinal.{u}))
        (δ := δ) (by simpa only [add_assoc] using hδ4m) (d := d + 4)
        (A := varAt 1) (M := varAt 0) (varAt_wellScoped (by omega))
        (varAt_wellScoped (by omega)) A E4 ?_).mpr
      · rw [evalVar_varAt0_four A VmR AR kR mR env]
      · rw [evalVar_varAt1_four A VmR AR kR mR env]
    · apply (eval_iterDAt_iff (β := γ + (m : Ordinal.{u})) (δ := δ)
        (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u}))))
        (by simpa only [add_assoc] using hδ6m) hlen hws hrep_len hrep_ws
        (d := d + 4) (M := varAt 0) (N := liftBy 4 N) (K := varAt 2)
        (Out := liftBy 4 V) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 4) hN) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 4) hV) A E4 ?_ ?_ ?_).mpr
      · rw [evalVar_liftBy_four hV A VmR AR kR mR env]
        exact hval
      · rw [evalVar_varAt0_four A VmR AR kR mR env]
      · rw [evalVar_liftBy_four hN A VmR AR kR mR env]
        exact hNv
      · rw [evalVar_varAt2_four A VmR AR kR mR env]
    · apply (eval_orF_iff (E := rankMem)
        (hφ := m_ws (varAt_wellScoped (d := d + 4) (by omega))
          (liftBy_wellScoped (n := 4) hN))
        (hψ := e_ws (varAt_wellScoped (by omega))
          (liftBy_wellScoped (n := 4) hN)) A E4).mpr
      rcases lt_or_eq_of_le hmn with hlt | rfl
      · left
        simp only [Eval]
        change (EvalVar (varAt 3) (varAt_wellScoped (d := d + 4) (by omega)) A E4).val ∈
          (EvalVar (liftBy 4 N) (liftBy_wellScoped (n := 4) hN) A E4).val
        rw [evalVar_varAt3_four A VmR AR kR mR env,
          evalVar_liftBy_four hN A VmR AR kR mR env, hNv]
        exact (vnNat_mem_iff m n).mpr hlt
      · right
        simp only [Eval]
        change EvalVar (varAt 3) (varAt_wellScoped (d := d + 4) (by omega)) A E4 =
          EvalVar (liftBy 4 N) (liftBy_wellScoped (n := 4) hN) A E4
        apply Subtype.ext
        rw [evalVar_varAt3_four A VmR AR kR mR env,
          evalVar_liftBy_four hN A VmR AR kR mR env, hNv]
    · apply (eval_orF_iff (E := rankMem)
        (hφ := m_ws (varAt_wellScoped (d := d + 4) (by omega))
          (liftBy_wellScoped (n := 4) hN))
        (hψ := e_ws (varAt_wellScoped (by omega))
          (liftBy_wellScoped (n := 4) hN)) A E4).mpr
      rcases lt_or_eq_of_le hkn with hlt | rfl
      · left
        simp only [Eval]
        change (EvalVar (varAt 2) (varAt_wellScoped (d := d + 4) (by omega)) A E4).val ∈
          (EvalVar (liftBy 4 N) (liftBy_wellScoped (n := 4) hN) A E4).val
        rw [evalVar_varAt2_four A VmR AR kR mR env,
          evalVar_liftBy_four hN A VmR AR kR mR env, hNv]
        exact (vnNat_mem_iff k n).mpr hlt
      · right
        simp only [Eval]
        change EvalVar (varAt 2) (varAt_wellScoped (d := d + 4) (by omega)) A E4 =
          EvalVar (liftBy 4 N) (liftBy_wellScoped (n := 4) hN) A E4
        apply Subtype.ext
        rw [evalVar_varAt2_four A VmR AR kR mR env,
          evalVar_liftBy_four hN A VmR AR kR mR env, hNv]

theorem eval_ladderMaxAt_iff {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {n : ℕ}
    (hδ : γ + (n : Ordinal.{u}) + 6 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {d : ℕ} {N Out : Var} (hN : WellScopedVar d N = true)
    (hOut : WellScopedVar d Out = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hNv : (EvalVar N hN A env).val = vnNat.{u} n) :
    Eval rankMem (ladderMaxAt R_len R_ws N Out)
        (ladderMaxAt_relWellScoped hlen hws hN hOut) A env ↔
      let hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
      (EvalVar Out hOut A env).val = vnNat.{u} (ladderMax γ hγ n) := by
  classical
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hγδ : γ < δ := by
    have hlt : γ < γ + (n : Ordinal.{u}) + 6 := by
      rw [add_assoc]
      exact lt_add_of_pos_right γ (by
        have hnat : (0 : ℕ) < n + 6 := by omega
        have hcast : ((n + 6 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) + 6 := by
          simp [Nat.cast_add]
        rw [← hcast]
        exact Nat.cast_lt.mpr hnat)
    exact hlt.trans_le hδ
  have hδω0 : Ordinal.omega0 ≤ δ := hγ.trans (le_of_lt hγδ)
  unfold ladderMaxAt
  simp only [Eval]
  constructor
  · rintro ⟨hmemE, hupperE⟩
    have hrange := (eval_inLadderRangeAt_iff hlim hδ hδω hlen hws
      hrep_len hrep_ws hN hOut A env hNv).mp hmemE
    dsimp only at hrange
    rcases hrange with ⟨m, hmn, k, hkn, hOutv⟩
    let q : ℕ := ((D.{u} (γ + (m : Ordinal.{u}))
      (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))))^[k] n)
    have hq : (EvalVar Out hOut A env).val = vnNat.{u} q := hOutv
    have hqle : q ≤ ladderMax γ hγ n := le_ladderMax hγ n hmn hkn
    obtain ⟨m0, hm0, k0, hk0, hstar⟩ := exists_eq_ladderMax hγ n
    dsimp only at hstar
    let a0 : RankModel δ :=
      ⟨vnNat.{u} (ladderMax γ hγ n),
        vnNat_mem_vonNeumann_of_omega0_le hδω0 (ladderMax γ hγ n)⟩
    have hrangeA : Eval rankMem
        (inLadderRangeAt R_len R_ws (liftVar N) (.b .z))
        (inLadderRangeAt_wellScoped hlen hws (liftVar_wellScoped hN) (var_zero_ws d))
        A (pushEnv a0 env) := by
      apply (eval_inLadderRangeAt_iff hlim hδ hδω hlen hws hrep_len hrep_ws
        (liftVar_wellScoped hN) (var_zero_ws d) A (pushEnv a0 env) ?_).mpr
      · dsimp only
        refine ⟨m0, hm0, k0, hk0, ?_⟩
        rw [evalVar_bound_zero']
        change vnNat.{u} (ladderMax γ hγ n) = vnNat.{u}
          (((D.{u} (γ + (m0 : Ordinal.{u}))
            (hγ.trans (le_self_add (a := γ) (b := (m0 : Ordinal.{u})))))^[k0] n))
        exact congrArg (fun t => vnNat.{u} t) hstar.symm
      · rw [evalVar_liftVar (v := N) hN A a0 env]
        exact hNv
    have hupperBody := (eval_allF_iff_any (E := rankMem) A env).mp hupperE a0
    have hupperImp := (eval_impF_iff_any (E := rankMem) A
      (pushEnv a0 env)).mp hupperBody
    have hupper := hupperImp hrangeA
    have hupper' := (eval_orF_iff (E := rankMem)
      (hφ := m_ws (var_zero_ws d) (liftVar_wellScoped hOut))
      (hψ := e_ws (var_zero_ws d) (liftVar_wellScoped hOut)) A
      (pushEnv a0 env)).mp hupper
    have hleMax : ladderMax γ hγ n ≤ q := by
      rcases hupper' with hmem | heq
      · have h := hmem
        simp only [Eval] at h
        change (EvalVar (.b .z) (var_zero_ws d) A (pushEnv a0 env)).val ∈
          (EvalVar (liftVar Out) (liftVar_wellScoped hOut) A (pushEnv a0 env)).val at h
        rw [evalVar_bound_zero', evalVar_liftVar (v := Out) hOut A a0 env, hq] at h
        exact le_of_lt ((vnNat_mem_iff (ladderMax γ hγ n) q).mp h)
      · have h := heq
        simp only [Eval] at h
        change EvalVar (.b .z) (var_zero_ws d) A (pushEnv a0 env) =
          EvalVar (liftVar Out) (liftVar_wellScoped hOut) A (pushEnv a0 env) at h
        rw [evalVar_bound_zero', evalVar_liftVar (v := Out) hOut A a0 env] at h
        have hv : vnNat.{u} (ladderMax γ hγ n) = (EvalVar Out hOut A env).val :=
          congrArg Subtype.val h
        rw [hq] at hv
        exact le_of_eq (vnNat_injective hv)
    have hqeq : q = ladderMax γ hγ n := le_antisymm hqle hleMax
    rw [hq, hqeq]
  · intro hOutMax
    constructor
    · apply (eval_inLadderRangeAt_iff hlim hδ hδω hlen hws hrep_len hrep_ws
        hN hOut A env hNv).mpr
      dsimp only
      obtain ⟨m0, hm0, k0, hk0, hstar⟩ := exists_eq_ladderMax hγ n
      dsimp only at hstar
      refine ⟨m0, hm0, k0, hk0, ?_⟩
      rw [hOutMax]
      exact (congrArg (fun t => vnNat.{u} t) hstar).symm
    · apply (eval_allF_iff_any (E := rankMem) A env).mpr
      intro a
      apply (eval_impF_iff_any (E := rankMem) A (pushEnv a env)).mpr
      intro hRangeA
      have hrange := (eval_inLadderRangeAt_iff hlim hδ hδω hlen hws
        hrep_len hrep_ws (liftVar_wellScoped hN) (var_zero_ws d) A
        (pushEnv a env) (by
          rw [evalVar_liftVar (v := N) hN A a env]
          exact hNv)).mp hRangeA
      dsimp only at hrange
      rcases hrange with ⟨m, hmn, k, hkn, hval⟩
      have haVal : a.val = vnNat.{u}
          (((D.{u} (γ + (m : Ordinal.{u}))
            (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))))^[k] n)) := by
        have h := hval
        rw [evalVar_bound_zero'] at h
        exact h
      have hle : ((D.{u} (γ + (m : Ordinal.{u}))
          (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))))^[k] n) ≤
          ladderMax γ hγ n := le_ladderMax hγ n hmn hkn
      apply (eval_orF_iff (E := rankMem)
        (hφ := m_ws (var_zero_ws d) (liftVar_wellScoped hOut))
        (hψ := e_ws (var_zero_ws d) (liftVar_wellScoped hOut)) A
        (pushEnv a env)).mpr
      rcases lt_or_eq_of_le hle with hlt | heq
      · left
        simp only [Eval]
        change a.val ∈ (EvalVar (liftVar Out) (liftVar_wellScoped hOut) A
          (pushEnv a env)).val
        rw [evalVar_liftVar (v := Out) hOut A a env, hOutMax, haVal]
        exact (vnNat_mem_iff _ _).mpr hlt
      · right
        simp only [Eval]
        change EvalVar (.b .z) (var_zero_ws d) A (pushEnv a env) =
          EvalVar (liftVar Out) (liftVar_wellScoped hOut) A (pushEnv a env)
        apply Subtype.ext
        rw [evalVar_bound_zero', evalVar_liftVar (v := Out) hOut A a env,
          hOutMax, haVal]
        exact congrArg (fun t => vnNat.{u} t) heq

theorem omega0_le_of_limit_shift {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {n : ℕ}
    (hδ : γ + (n : Ordinal.{u}) + 6 ≤ δ) : Ordinal.omega0 ≤ δ := by
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hle : γ ≤ γ + (n : Ordinal.{u}) + 6 :=
    (le_self_add (a := γ) (b := (n : Ordinal.{u}))).trans
      (le_self_add (a := γ + (n : Ordinal.{u})) (b := (6 : Ordinal.{u})))
  exact hγ.trans (hle.trans hδ)

theorem eval_toDepth1_ladderMaxAt_iff {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) (n : ℕ)
    (hδ : γ + (n : Ordinal.{u}) + 6 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    (a : RankModel δ) :
    Eval rankMem (toDepth1 (ladderMaxAt R_len R_ws))
        (toDepth1_valid (ladderMaxAt_relWellScoped hlen hws)) a
        (pushEnv
          ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_limit_shift hlim hδ) n⟩ Fin.elim0) ↔
      a.val = vnNat.{u} (ladderMax γ (Ordinal.omega0_le_of_isSuccLimit hlim) n) := by
  let yn : RankModel δ :=
    ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le
      (omega0_le_of_limit_shift hlim hδ) n⟩
  have hin : (EvalVar (.b .z) (d := 1) (by decide) a (pushEnv yn Fin.elim0)).val =
      vnNat.{u} n := by
    change (pushEnv yn Fin.elim0 0).val = vnNat.{u} n
    rw [pushEnv_zero]
  have h := eval_ladderMaxAt_iff (γ := γ) (δ := δ) hlim hδ hδω hlen hws
    hrep_len hrep_ws (d := 1) (N := .b .z) (Out := .x)
    (by decide) (by decide) a (pushEnv yn Fin.elim0) (n := n) hin
  simpa only [toDepth1, EvalVar, yn] using h

theorem name_bindStep_ladderMaxAt {γ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    {δ : Ordinal.{u}} {n : ℕ} (hδ : γ + (n : Ordinal.{u}) + 6 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {φ : Formula}
    (hφ : Name δ (omega0_le_of_limit_shift hlim hδ) φ n) :
    Name δ (omega0_le_of_limit_shift hlim hδ)
      (bindStep φ (toDepth1 (ladderMaxAt R_len R_ws)))
      (ladderMax γ (Ordinal.omega0_le_of_isSuccLimit hlim) n) := by
  refine name_bindStep (R := toDepth1 (ladderMaxAt R_len R_ws))
    (k := n) (m := ladderMax γ (Ordinal.omega0_le_of_isSuccLimit hlim) n) hφ
    (toDepth1_valid (ladderMaxAt_relWellScoped hlen hws)) ?_
  intro a
  exact eval_toDepth1_ladderMaxAt_iff hlim n hδ hδω hlen hws hrep_len hrep_ws a

theorem eval_iterDGraphAt_value_eq {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ6 : β + 6 ≤ δ)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {d : ℕ} {M N K G : Var} (hM : WellScopedVar d M = true)
    (hN : WellScopedVar d N = true) (hK : WellScopedVar d K = true)
    (hG : WellScopedVar d G = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    {n k : ℕ} (hNv : (EvalVar N hN A env).val = vnNat.{u} n)
    (hKv : (EvalVar K hK A env).val = vnNat.{u} k)
    (hEval : Eval rankMem (iterDGraphAt R_len R_ws M N K G)
      (iterDGraphAt_wellScoped hlen hws hM hN hK hG) A env) :
    (EvalVar G hG A env).val =
      natSeqGraph.{u} (fun j => (D.{u} β hβ)^[j] n) (k + 1) :=
  (eval_iterDGraphAt_rankMem_iff hβ hδ6 hlen hws hrep_len hrep_ws hM hN hK hG
    A env hMβ hNv hKv).mp hEval

/-! ## Uniform ladder iteration domination -/

theorem uniform_ladder_iteration_domination :
    ∃ C : ℕ,
      ∀ {γ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ),
        let hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
        let hγω : Ordinal.omega0 ≤ γ + Ordinal.omega0 :=
          hγ.trans (le_self_add (a := γ) (b := Ordinal.omega0))
        ∀ n : ℕ, C ≤ n →
          ladderMax.{u} γ hγ n < D.{u} (γ + Ordinal.omega0) hγω n := by
  obtain ⟨R_len, hlen, hrep_len⟩ := lenCode_representable.{u}
  obtain ⟨R_ws, hws, hrep_ws⟩ := wellScopedCode_representable.{u}
  let R_lad : Formula := toDepth1 (ladderMaxAt R_len R_ws)
  let C₀ : ℕ := 26 + R_lad.len
  obtain ⟨C, hCpos, hbudget⟩ := exists_log_budget_bound C₀
  refine ⟨C, ?_⟩
  intro γ hlim
  dsimp only
  intro n hn
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hγω : Ordinal.omega0 ≤ γ + Ordinal.omega0 :=
    hγ.trans (le_self_add (a := γ) (b := Ordinal.omega0))
  have hn6 : (n : Ordinal.{u}) + 6 ≤ Ordinal.omega0 := by
    have hlt : ((n + 6 : ℕ) : Ordinal.{u}) < Ordinal.omega0 :=
      Ordinal.natCast_lt_omega0 (n + 6)
    have hcast : ((n + 6 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) + 6 := by
      simp [Nat.cast_add]
    exact (hcast ▸ hlt).le
  have hδ : γ + (n : Ordinal.{u}) + 6 ≤ γ + Ordinal.omega0 := by
    rw [add_assoc]
    exact add_le_add (le_rfl : γ ≤ γ) hn6
  have hδω : γ + Ordinal.omega0 ≤ γ + Ordinal.omega0 := le_rfl
  have hnpos : 0 < n := lt_of_lt_of_le hCpos hn
  let φ : Formula := bindStep (binaryFormula n) R_lad
  have hφname : Name (γ + Ordinal.omega0) hγω φ
      (ladderMax.{u} γ hγ n) :=
    name_bindStep_ladderMaxAt (γ := γ) (δ := γ + Ordinal.omega0) hlim hδ hδω
      hlen hws hrep_len hrep_ws (n := n)
      (φ := binaryFormula n) (binaryFormula_names hγω n)
  have hlen' : φ.len ≤ n := by
    have hb := hbudget n hn
    have hlenEq : φ.len =
        (binaryFormula n).len + bindXCost 0 (binaryFormula n) + R_lad.len + 2 :=
      bindStep_len _ _
    have hpot := binaryFormula_potential n hnpos
    have hw := binaryTailWeight_le_log2 n
    have hpot' : (binaryFormula n).len + bindXCost 0 (binaryFormula n) =
        24 + 278 * Nat.log2 n + 58 * binaryTailWeight n := by
      have hfold : (binaryFormula n).len + bindXCost 0 (binaryFormula n) =
          bindPotential (binaryFormula n) := rfl
      rw [hfold, hpot, oneFormula_bindPotential]
    have hC₀ : C₀ = 26 + R_lad.len := rfl
    omega
  exact lt_D_of_name (n := n) hlen' hφname

theorem uniform_ladder_iteration_domination_forall :
    ∃ C : ℕ,
      ∀ {γ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ),
        let hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
        let hγω : Ordinal.omega0 ≤ γ + Ordinal.omega0 :=
          hγ.trans (le_self_add (a := γ) (b := Ordinal.omega0))
        ∀ n : ℕ, C ≤ n →
          ∀ m ≤ n, ∀ k ≤ n,
            let hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
              hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
            (D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n <
              D.{u} (γ + Ordinal.omega0) hγω n := by
  obtain ⟨C, hC⟩ := uniform_ladder_iteration_domination.{u}
  refine ⟨C, ?_⟩
  intro γ hlim
  dsimp only
  intro n hn m hm k hk
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hle : let hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
      hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
      (D.{u} (γ + (m : Ordinal.{u})) hγm)^[k] n ≤ ladderMax.{u} γ hγ n :=
    le_ladderMax hγ n hm hk
  exact lt_of_le_of_lt hle (hC hlim n hn)

private theorem iterD_le_two {β : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    {n : ℕ} (hn : n ≤ 2) (k : ℕ) :
    (D.{u} β hβ)^[k] n ≤ 2 := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hlt : (D.{u} β hβ)^[k] n < 3 := by omega
      rw [D_eq_one_of_lt_three β hβ hlt]
      decide

private theorem iterD_le_one {β : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    {n : ℕ} (hn : n ≤ 1) (k : ℕ) :
    (D.{u} β hβ)^[k] n ≤ 1 := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hlt : (D.{u} β hβ)^[k] n < 3 := by omega
      rw [D_eq_one_of_lt_three β hβ hlt]

theorem ladderMax_zero (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) :
    ladderMax γ hγ 0 = 0 := by
  apply le_antisymm
  · unfold ladderMax
    apply Finset.sup_le
    intro m hm
    apply Finset.sup_le
    intro k hk
    dsimp only
    have hm0 : m = 0 := by have := Finset.mem_range.mp hm; omega
    have hk0 : k = 0 := by have := Finset.mem_range.mp hk; omega
    subst hm0
    subst hk0
    simp only [Function.iterate_zero_apply, Nat.zero_le]
  · exact Nat.zero_le _

theorem ladderMax_one (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) :
    ladderMax γ hγ 1 = 1 := by
  apply le_antisymm
  · unfold ladderMax
    apply Finset.sup_le
    intro m hm
    apply Finset.sup_le
    intro k hk
    dsimp only
    have hk1 : k ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact iterD_le_one (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u}))))
      (n := 1) (by decide) k
  · have h := le_ladderMax hγ 1 (m := 0) (k := 0) (by decide) (by decide)
    simpa using h

theorem ladderMax_two (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) :
    ladderMax γ hγ 2 = 2 := by
  apply le_antisymm
  · unfold ladderMax
    apply Finset.sup_le
    intro m hm
    apply Finset.sup_le
    intro k hk
    dsimp only
    have hk2 : k ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact iterD_le_two (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u}))))
      (n := 2) le_rfl k
  · have h := le_ladderMax hγ 2 (m := 0) (k := 0) (by decide) (by decide)
    simpa using h

private theorem ladderMax_eq_self_of_le_two {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ) {n : ℕ} (hn : n ≤ 2) :
    ladderMax γ hγ n = n := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact ladderMax_zero γ hγ
  · exact ladderMax_one γ hγ
  · exact ladderMax_two γ hγ

private theorem gamma_add_nat_add_six_le_add_omega (γ : Ordinal.{u}) (n : ℕ) :
    γ + (n : Ordinal.{u}) + 6 ≤ γ + Ordinal.omega0 := by
  rw [add_assoc]
  apply add_le_add (le_rfl : γ ≤ γ)
  have hnat : (n : Ordinal.{u}) + 6 ≤ Ordinal.omega0 := by
    have hcast : ((n + 6 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) + 6 := by
      simp [Nat.cast_add]
    rw [← hcast]
    exact le_of_lt (Ordinal.natCast_lt_omega0 (n + 6))
  exact hnat

theorem eval_ladderMaxAt_alias_self_of_small {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {n : ℕ} (hn : n ≤ 2)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {A : RankModel (γ + (n : Ordinal.{u}) + 6)} (hA : A.val = vnNat.{u} n) :
    Eval rankMem (ladderMaxAt R_len R_ws .x .x)
        (ladderMaxAt_relWellScoped hlen hws (d := 0) (by decide) (by decide))
        A Fin.elim0 := by
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hδω : γ + (n : Ordinal.{u}) + 6 ≤ γ + Ordinal.omega0 :=
    gamma_add_nat_add_six_le_add_omega γ n
  have hNv : (EvalVar (.x) (d := 0) (by decide) A Fin.elim0).val = vnNat.{u} n := hA
  have h := (eval_ladderMaxAt_iff (γ := γ) (δ := γ + (n : Ordinal.{u}) + 6) hlim
    (n := n) (by rfl) hδω hlen hws hrep_len hrep_ws (d := 0) (N := .x)
    (Out := .x) (by decide) (by decide) A Fin.elim0 hNv)
  apply h.mpr
  dsimp only
  rw [ladderMax_eq_self_of_le_two hγ hn]
  exact hA

theorem eval_ladderMaxAt_alias_self_at_omega {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {n : ℕ} (hn : n ≤ 2)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {A : RankModel (γ + Ordinal.omega0)} (hA : A.val = vnNat.{u} n) :
    Eval rankMem (ladderMaxAt R_len R_ws .x .x)
        (ladderMaxAt_relWellScoped hlen hws (d := 0) (by decide) (by decide))
        A Fin.elim0 := by
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hNv : (EvalVar (.x) (d := 0) (by decide) A Fin.elim0).val = vnNat.{u} n := hA
  have h := (eval_ladderMaxAt_iff (γ := γ) (δ := γ + Ordinal.omega0) hlim
    (n := n) (gamma_add_nat_add_six_le_add_omega γ n) le_rfl hlen hws hrep_len hrep_ws
    (d := 0) (N := .x) (Out := .x) (by decide) (by decide) A Fin.elim0 hNv)
  apply h.mpr
  dsimp only
  rw [ladderMax_eq_self_of_le_two hγ hn]
  exact hA

/-! ## Axiom audit -/

#print axioms ladderMax
#print axioms le_ladderMax
#print axioms exists_eq_ladderMax
#print axioms iterDZeroAt
#print axioms iterDZeroAt_wellScoped
#print axioms iterDGraphAt
#print axioms iterDGraphAt_wellScoped
#print axioms iterDAt
#print axioms iterDAt_wellScoped
#print axioms inLadderRangeAt
#print axioms inLadderRangeAt_wellScoped
#print axioms ladderMaxAt
#print axioms ladderMaxAt_relWellScoped
#print axioms eval_iterDGraphAt_rankMem_iff
#print axioms eval_iterDAt_iff
#print axioms eval_inLadderRangeAt_iff
#print axioms eval_ladderMaxAt_iff
#print axioms omega0_le_of_limit_shift
#print axioms eval_toDepth1_ladderMaxAt_iff
#print axioms name_bindStep_ladderMaxAt
#print axioms eval_iterDGraphAt_value_eq
#print axioms uniform_ladder_iteration_domination
#print axioms uniform_ladder_iteration_domination_forall
#print axioms ladderMax_zero
#print axioms ladderMax_one
#print axioms ladderMax_two
#print axioms eval_ladderMaxAt_alias_self_of_small
#print axioms eval_ladderMaxAt_alias_self_at_omega

end Kether
