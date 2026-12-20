/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.JumpDomination

/-!
# Parameter-free location of finite ladder addresses and generalized step semantics

This file lifts the rank-location machinery from limit addresses to arbitrary
finite successors `γ + m`.  It defines the canonical graph `gammaPlusGraph`,
proves its rank bounds and exact formula semantics, and generalizes the
JumpDomination semantic closure theorems from a limit `β` to every ordinal
`ω ≤ β`.  The single-step relation `dStepAt` is defined here and is reused by
the iteration layer in `LadderDomination`.
-/

@[expose] public section

open FirstOrder

namespace Kether

universe u

/-! ## Semantic layer: the finite-shift graph -/

/-- Every pair in `gammaPlusGraph γ m` has rank at most `γ + m + 2`. -/
theorem gammaPlusPair_rank_lt {γ : Ordinal.{u}} {m : ℕ} {i : ℕ} (hi : i ≤ m) :
    ZFSet.rank
        (ZFSet.pair (vnNat.{u} i) ((γ + (i : Ordinal.{u})).toZFSet)) <
      γ + (m : Ordinal.{u}) + 3 := by
  have hp := rank_pair_le_add_two (vnNat.{u} i) ((γ + (i : Ordinal.{u})).toZFSet)
  rw [rank_vnNat, Ordinal.rank_toZFSet] at hp
  have him : (i : Ordinal.{u}) ≤ (m : Ordinal.{u}) := Nat.cast_le.mpr hi
  have hii : (i : Ordinal.{u}) ≤ γ + (i : Ordinal.{u}) := by
    simp
  have hmax : max (i : Ordinal.{u}) (γ + (i : Ordinal.{u})) = γ + (i : Ordinal.{u}) :=
    max_eq_right hii
  rw [hmax] at hp
  have hle : γ + (i : Ordinal.{u}) + 2 ≤ γ + (m : Ordinal.{u}) + 2 := by
    exact add_le_add (add_le_add (le_rfl : γ ≤ γ) him) (le_rfl : (2 : Ordinal.{u}) ≤ 2)
  have hlt : γ + (m : Ordinal.{u}) + 2 < γ + (m : Ordinal.{u}) + 3 := by
    apply (add_lt_add_iff_left (γ + (m : Ordinal.{u}))).mpr
    exact (Nat.cast_lt.mpr (by decide : (2 : ℕ) < (3 : ℕ)))
  exact hp.trans_lt (hle.trans_lt hlt)

/-- The canonical finite graph of `i ↦ γ + i` for `i ≤ m`. -/
noncomputable def gammaPlusGraph (γ : Ordinal.{u}) (m : ℕ) : ZFSet.{u} :=
  ZFSet.sep
    (fun p => ∃ i ≤ m, p = ZFSet.pair (vnNat.{u} i) (γ + (i : Ordinal.{u})).toZFSet)
    (ZFSet.vonNeumann (γ + (m : Ordinal.{u}) + 3))

/-- Membership in `gammaPlusGraph`. -/
theorem mem_gammaPlusGraph_iff {γ : Ordinal.{u}} {m : ℕ} {p : ZFSet.{u}} :
    p ∈ gammaPlusGraph γ m ↔
      ∃ i ≤ m, p = ZFSet.pair (vnNat.{u} i) (γ + (i : Ordinal.{u})).toZFSet := by
  rw [gammaPlusGraph, ZFSet.mem_sep]
  constructor
  · intro h
    exact h.2
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, ⟨i, hi, rfl⟩⟩
    rw [ZFSet.mem_vonNeumann]
    exact gammaPlusPair_rank_lt hi

/-- The rank of `gammaPlusGraph γ m` is at most `γ + m + 3`. -/
theorem gammaPlusGraph_rank_le (γ : Ordinal.{u}) (m : ℕ) :
    (gammaPlusGraph γ m).rank ≤ γ + (m : Ordinal.{u}) + 3 := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  rcases mem_gammaPlusGraph_iff.mp hp with ⟨i, hi, rfl⟩
  exact gammaPlusPair_rank_lt hi

/-- Every `gammaPlusGraph γ m` belongs to `V_{γ+m+4}`. -/
theorem gammaPlusGraph_mem_vonNeumann (γ : Ordinal.{u}) (m : ℕ) :
    gammaPlusGraph γ m ∈ ZFSet.vonNeumann (γ + (m : Ordinal.{u}) + 4) := by
  rw [ZFSet.mem_vonNeumann]
  have hlt : γ + (m : Ordinal.{u}) + 3 < γ + (m : Ordinal.{u}) + 4 := by
    apply (add_lt_add_iff_left (γ + (m : Ordinal.{u}))).mpr
    exact (Nat.cast_lt.mpr (by decide : (3 : ℕ) < (4 : ℕ)))
  exact (gammaPlusGraph_rank_le γ m).trans_lt hlt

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

private theorem n_ws {d : ℕ} {φ : Formula} (h : WellScoped d φ = true) :
    WellScoped d (.n φ) = true := h

private theorem q_ws {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true) :
    WellScoped d (.q φ) = true := hφ

private theorem var_zero_ws (d : ℕ) : WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem var_one_ws (d : ℕ) : WellScopedVar (d + 2) (.b (.s .z)) = true := by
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

/-! ## Object-language graph formula for `γ + i` -/

/-- Domain cleanliness: every pair in `G` is a pair of a finite ordinal in the
domain `m + 1` and an ordinal value. -/
def isGammaPlusCleanAt (M G : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar G))
    (exN 2
      (.c (kpairAt (varAt 2) (varAt 1) (varAt 0))
        (.c (orF (.m (varAt 1) (liftBy 3 M)) (.e (varAt 1) (liftBy 3 M)))
          (isOrdAt (varAt 0))))))

theorem isGammaPlusCleanAt_wellScoped {d : ℕ} {M G : Var}
    (hM : WellScopedVar d M = true) (hG : WellScopedVar d G = true) :
    WellScoped d (isGammaPlusCleanAt M G) = true := by
  unfold isGammaPlusCleanAt
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws (var_zero_ws d) (liftVar_wellScoped hG)
  · apply exN_wellScoped'
    apply c_ws
    · exact kpairAt_wellScoped (varAt_wellScoped (by omega))
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
    · apply c_ws
      · exact orF_wellScoped
          (m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 3) hM))
          (e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 3) hM))
      · exact isOrdAt_wellScoped (varAt_wellScoped (by omega))

/-- Total existence and single-valuedness on the domain `m + 1`. -/
def isGammaPlusFuncAt (M G : Var) : Formula :=
  allF (impF (orF (.m (.b .z) (liftVar M)) (.e (.b .z) (liftVar M)))
    (exN 1 (.c (hasPairAt (varAt 1) (varAt 0) (liftBy 2 G))
      (allF (impF (hasPairAt (varAt 2) (varAt 0) (liftBy 3 G))
        (.e (varAt 0) (varAt 1)))))))

theorem isGammaPlusFuncAt_wellScoped {d : ℕ} {M G : Var}
    (hM : WellScopedVar d M = true) (hG : WellScopedVar d G = true) :
    WellScoped d (isGammaPlusFuncAt M G) = true := by
  unfold isGammaPlusFuncAt
  apply allF_wellScoped
  apply impF_wellScoped
  · exact orF_wellScoped
      (m_ws (var_zero_ws d) (liftVar_wellScoped hM))
      (e_ws (var_zero_ws d) (liftVar_wellScoped hM))
  · apply exN_wellScoped'
    apply c_ws
    · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
        (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hG)
    · apply allF_wellScoped
      apply impF_wellScoped
      · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
          (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 3) hG)
      · exact e_ws (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))

/-- Base value: the value at `0` is the greatest limit ordinal. -/
def isGammaPlusZeroAt (G : Var) : Formula :=
  .q (.c (zeroAt (.b .z))
    (.q (.c (isMaxLimitOrdAt (.b .z))
      (hasPairAt (.b (.s .z)) (.b .z) (liftBy 2 G)))))

theorem isGammaPlusZeroAt_wellScoped {d : ℕ} {G : Var}
    (hG : WellScopedVar d G = true) :
    WellScoped d (isGammaPlusZeroAt G) = true := by
  unfold isGammaPlusZeroAt
  apply q_ws
  apply c_ws
  · exact zeroAt_wellScoped (var_zero_ws d)
  · apply q_ws
    apply c_ws
    · exact isMaxLimitOrdAt_wellScoped (var_zero_ws (d + 1))
    · exact hasPairAt_wellScoped (var_one_ws d) (var_zero_ws (d + 1))
        (liftBy_wellScoped (n := 2) hG)

/-- Successor clause: for every `i ∈ m`, its successor pair advances the value
by ordinal successor. -/
def isGammaPlusSuccAt (M G : Var) : Formula :=
  allN 4
    (impF (.m (varAt 3) (liftBy 4 M))
      (impF (succAt (varAt 3) (varAt 2))
        (impF (hasPairAt (varAt 3) (varAt 1) (liftBy 4 G))
          (impF (hasPairAt (varAt 2) (varAt 0) (liftBy 4 G))
            (succAt (varAt 1) (varAt 0))))))

theorem isGammaPlusSuccAt_wellScoped {d : ℕ} {M G : Var}
    (hM : WellScopedVar d M = true) (hG : WellScopedVar d G = true) :
    WellScoped d (isGammaPlusSuccAt M G) = true := by
  unfold isGammaPlusSuccAt
  apply allN_wellScoped'
  apply impF_wellScoped
  · exact m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 4) hM)
  · apply impF_wellScoped
    · exact succAt_wellScoped (varAt_wellScoped (by omega))
        (varAt_wellScoped (by omega))
    · apply impF_wellScoped
      · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
          (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 4) hG)
      · apply impF_wellScoped
        · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
            (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 4) hG)
        · exact succAt_wellScoped (varAt_wellScoped (by omega))
            (varAt_wellScoped (by omega))

/-- The full finite-shift graph predicate with explicit domain `succ m`. -/
def isGammaPlusGraphAt (M G : Var) : Formula :=
  .c (isFiniteOrdAt M)
    (.q (.c (succAt (liftVar M) (.b .z))
      (.c (isGammaPlusCleanAt (liftVar M) (liftVar G))
        (.c (isGammaPlusFuncAt (liftVar M) (liftVar G))
          (.c (isGammaPlusZeroAt (liftVar G))
            (isGammaPlusSuccAt (liftVar M) (liftVar G)))))))

theorem isGammaPlusGraphAt_wellScoped {d : ℕ} {M G : Var}
    (hM : WellScopedVar d M = true) (hG : WellScopedVar d G = true) :
    WellScoped d (isGammaPlusGraphAt M G) = true := by
  unfold isGammaPlusGraphAt
  apply c_ws
  · exact isFiniteOrdAt_wellScoped hM
  · apply q_ws
    apply c_ws
    · exact succAt_wellScoped (liftVar_wellScoped hM) (var_zero_ws d)
    · apply c_ws
      · exact isGammaPlusCleanAt_wellScoped (liftVar_wellScoped hM)
          (liftVar_wellScoped hG)
      · apply c_ws
        · exact isGammaPlusFuncAt_wellScoped (liftVar_wellScoped hM)
            (liftVar_wellScoped hG)
        · apply c_ws
          · exact isGammaPlusZeroAt_wellScoped (liftVar_wellScoped hG)
          · exact isGammaPlusSuccAt_wellScoped (liftVar_wellScoped hM)
              (liftVar_wellScoped hG)

/-- `A` is the ordinal `γ + m`, where `m = M` and `γ` is the greatest limit
ordinal in the ambient model. -/
def isGammaPlusAt (M A : Var) : Formula :=
  .q (.c (isGammaPlusGraphAt (liftVar M) (.b .z))
    (hasPairAt (liftVar M) (liftVar A) (.b .z)))

theorem isGammaPlusAt_wellScoped {d : ℕ} {M A : Var}
    (hM : WellScopedVar d M = true) (hA : WellScopedVar d A = true) :
    WellScoped d (isGammaPlusAt M A) = true := by
  unfold isGammaPlusAt
  apply q_ws
  apply c_ws
  · exact isGammaPlusGraphAt_wellScoped (liftVar_wellScoped hM) (var_zero_ws d)
  · exact hasPairAt_wellScoped (liftVar_wellScoped hM) (liftVar_wellScoped hA)
      (var_zero_ws d)

/-- `V` is the rank level `V_{γ+m}`. -/
def isVGammaPlusAt (M V : Var) : Formula :=
  .q (.c (isGammaPlusAt (liftVar M) (.b .z))
    (isVonNeumannAt (.b .z) (liftVar V)))

theorem isVGammaPlusAt_wellScoped {d : ℕ} {M V : Var}
    (hM : WellScopedVar d M = true) (hV : WellScopedVar d V = true) :
    WellScoped d (isVGammaPlusAt M V) = true := by
  unfold isVGammaPlusAt
  apply q_ws
  apply c_ws
  · exact isGammaPlusAt_wellScoped (liftVar_wellScoped hM) (var_zero_ws d)
  · exact isVonNeumannAt_wellScoped (var_zero_ws d) (liftVar_wellScoped hV)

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

/-! ## Generalized semantic closure for arbitrary base ordinals -/

theorem eval_namesInAt_beta_iff {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ6 : β + 6 ≤ δ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M C K : Var} (hM : WellScopedVar n M = true)
    (hC : WellScopedVar n C = true) (hK : WellScopedVar n K = true)
    (Amodel : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM Amodel env).val = ZFSet.vonNeumann β)
    {c k : ℕ} (hCv : (EvalVar C hC Amodel env).val = vnNat.{u} c)
    (hKv : (EvalVar K hK Amodel env).val = vnNat.{u} k) :
    Eval rankMem (namesInAt R_ws M C K) (namesInAt_wellScoped hws hM hC hK) Amodel env ↔
      ∃ φ : Formula, codeFormula φ = c ∧
        Name β (hβ) φ k := by
  classical
  have hβ0 : Ordinal.omega0 ≤ β := hβ
  have hδω' : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ0 hδ6
  have hβ0δ : β ≤ δ :=
    (le_self_add (a := β) (b := (6 : Ordinal.{u}))).trans hδ6
  have hsub : ZFSet.vonNeumann β ⊆ ZFSet.vonNeumann δ :=
    ZFSet.vonNeumann_subset_of_le hβ0δ
  have hPws : WellScoped (n + 3) (.m (.b .z) (liftBy 3 M)) = true :=
    m_ws (var_zero_ws (n + 2)) (liftBy_wellScoped (n := 3) hM)
  have hQws : WellScoped (n + 3)
      (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z)) = true :=
    satZeroAt_wellScoped hws (liftBy_wellScoped (n := 3) hM)
      (liftBy_wellScoped (n := 3) hC) (var_zero_ws (n + 2))
  have hEws : WellScoped (n + 3) (.e (.b .z) (liftBy 3 K)) = true :=
    e_ws (var_zero_ws (n + 2)) (liftBy_wellScoped (n := 3) hK)
  have hQRws : WellScoped (n + 3)
      (iffF (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z))
        (.e (.b .z) (liftBy 3 K))) = true :=
    iffF_wellScoped hQws hEws
  have hbodyws : WellScoped (n + 3)
      (impF (.m (.b .z) (liftBy 3 M))
        (iffF (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z))
          (.e (.b .z) (liftBy 3 K)))) = true :=
    impF_wellScoped hPws hQRws
  unfold namesInAt
  simp only [exN, Eval]
  constructor
  · rintro ⟨d0, pd0, hzero, hpair, hKmem, hall⟩
    have hdval : d0.val = vnNat.{u} 0 := by
      have h := (eval_zeroAt_rankMem_iff (γ := δ) (d := n + 2) (v := varAt 1)
        (varAt_wellScoped (by omega)) Amodel
        (pushEnv pd0 (pushEnv d0 env))).mp hzero
      rw [evalVar_varAt1_two Amodel pd0 d0 env] at h
      rw [vnNat_zero]
      exact h
    have hwp := (eval_wsPairAt_rankMem_iff (γ := δ) (hγ := hδω') hws (hrep := hrep)
      (varAt_wellScoped (d := n + 2) (k := 1) (by omega))
      (liftBy_wellScoped (n := 2) hC)
      (varAt_wellScoped (d := n + 2) (k := 0) (by omega))
      Amodel (pushEnv pd0 (pushEnv d0 env))).mp hpair
    rcases hwp with ⟨m0, k0, hdm, hCk, hpd, hcode⟩
    rw [evalVar_varAt1_two Amodel pd0 d0 env] at hdm
    rw [evalVar_liftBy_two hC Amodel pd0 d0 env] at hCk
    rw [evalVar_varAt0_two Amodel pd0 d0 env] at hpd
    have hm0 : m0 = 0 := vnNat_injective (hdm.symm.trans hdval)
    have hk0 : k0 = c := vnNat_injective (hCk.symm.trans hCv)
    have hcode0 : wellScopedCode 0 c = 1 := by
      simpa [hm0, hk0] using hcode
    obtain ⟨φ, hφcode, hφws⟩ := (wellScopedCode_eq_one_iff 0 c).mp hcode0
    refine ⟨φ, hφcode, ?_⟩
    refine ⟨hφws, ?_⟩
    intro a
    let aδ : RankModel δ := ⟨a.val, hsub a.property⟩
    have hallAll : ∀ x : RankModel δ,
        Eval rankMem
          (impF (.m (.b .z) (liftBy 3 M))
            (iffF (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z))
              (.e (.b .z) (liftBy 3 K)))) hbodyws Amodel
          (pushEnv x (pushEnv pd0 (pushEnv d0 env))) := by
      rw [eval_allF_iff (E := rankMem) (hφ := hbodyws)] at hall
      exact hall
    have hbody := hallAll aδ
    rw [eval_impF_iff (E := rankMem) (hφ := hPws) (hψ := hQRws)] at hbody
    have hPmem : Eval rankMem (.m (.b .z) (liftBy 3 M)) hPws Amodel
        (pushEnv aδ (pushEnv pd0 (pushEnv d0 env))) := by
      change aδ.val ∈ (EvalVar (liftBy 3 M) (liftBy_wellScoped (n := 3) hM) Amodel
        (pushEnv aδ (pushEnv pd0 (pushEnv d0 env)))).val
      rw [evalVar_liftBy_three hM Amodel aδ pd0 d0 env, hMβ]
      exact a.property
    have hQ := hbody hPmem
    rw [eval_iffF_iff (E := rankMem) (hφ := hQws) (hψ := hEws)] at hQ
    have hsatiff : Eval rankMem
        (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z)) hQws Amodel
        (pushEnv aδ (pushEnv pd0 (pushEnv d0 env))) ↔
          Eval rankMem φ hφws a Fin.elim0 := by
      apply eval_satZeroAt_iff (β := β) (δ := δ) hβ0 hδ6 hws hrep
        (M := liftBy 3 M) (C := liftBy 3 C) (Avar := .b .z)
        (liftBy_wellScoped (n := 3) hM) (liftBy_wellScoped (n := 3) hC)
        (var_zero_ws (n + 2)) Amodel (pushEnv aδ (pushEnv pd0 (pushEnv d0 env)))
      · rw [evalVar_liftBy_three hM Amodel aδ pd0 d0 env]; exact hMβ
      · rw [evalVar_liftBy_three hC Amodel aδ pd0 d0 env, hCv, hφcode]
      · rw [evalVar_bound_zero']
    have hEvalEq : Eval rankMem (.e (.b .z) (liftBy 3 K)) hEws Amodel
        (pushEnv aδ (pushEnv pd0 (pushEnv d0 env))) ↔ a.val = vnNat.{u} k := by
      change (EvalVar (.b .z) (var_zero_ws (n + 2)) Amodel
          (pushEnv aδ (pushEnv pd0 (pushEnv d0 env)))) =
        (EvalVar (liftBy 3 K) (liftBy_wellScoped (n := 3) hK) Amodel
          (pushEnv aδ (pushEnv pd0 (pushEnv d0 env)))) ↔ a.val = vnNat.{u} k
      rw [evalVar_bound_zero', evalVar_liftBy_three hK Amodel aδ pd0 d0 env]
      constructor
      · intro h
        exact (congrArg Subtype.val h).trans hKv
      · intro h
        apply Subtype.ext
        rw [hKv]
        exact h
    constructor
    · intro hφe
      exact hEvalEq.mp (hQ.mp (hsatiff.mpr hφe))
    · intro heq
      exact hsatiff.mp (hQ.mpr (hEvalEq.mpr heq))
  · rintro ⟨φ, hφcode, hName⟩
    rcases hName with ⟨hφws, hφeval⟩
    let d0 : RankModel δ :=
      ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le hδω' 0⟩
    let pd0 : RankModel δ :=
      ⟨vnNat.{u} (Nat.pair 0 c), vnNat_mem_vonNeumann_of_omega0_le hδω' (Nat.pair 0 c)⟩
    refine ⟨d0, pd0, ?_, ?_, ?_, ?_⟩
    · apply (eval_zeroAt_rankMem_iff (γ := δ) (d := n + 2) (v := varAt 1)
        (varAt_wellScoped (by omega)) Amodel
        (pushEnv pd0 (pushEnv d0 env))).mpr
      rw [evalVar_varAt1_two Amodel pd0 d0 env]
      exact vnNat_zero
    · apply (eval_wsPairAt_rankMem_iff (γ := δ) (hγ := hδω') hws (hrep := hrep)
        (varAt_wellScoped (d := n + 2) (k := 1) (by omega))
        (liftBy_wellScoped (n := 2) hC)
        (varAt_wellScoped (d := n + 2) (k := 0) (by omega))
        Amodel (pushEnv pd0 (pushEnv d0 env))).mpr
      refine ⟨0, c, ?_, ?_, ?_, ?_⟩
      · rw [evalVar_varAt1_two Amodel pd0 d0 env]
      · rw [evalVar_liftBy_two hC Amodel pd0 d0 env]
        exact hCv
      · rw [evalVar_varAt0_two Amodel pd0 d0 env]
      · rw [← hφcode, wellScopedCode_codeFormula]
        simp [hφws]
    · change rankMem
        (EvalVar (liftBy 2 K) (liftBy_wellScoped (n := 2) hK) Amodel
          (pushEnv pd0 (pushEnv d0 env)))
        (EvalVar (liftBy 2 M) (liftBy_wellScoped (n := 2) hM) Amodel
          (pushEnv pd0 (pushEnv d0 env)))
      rw [evalVar_liftBy_two hK Amodel pd0 d0 env,
        evalVar_liftBy_two hM Amodel pd0 d0 env]
      change (EvalVar K hK Amodel env).val ∈ (EvalVar M hM Amodel env).val
      rw [hKv, hMβ]
      exact vnNat_mem_vonNeumann_of_omega0_le hβ0 k
    · rw [eval_allF_iff (E := rankMem) (hφ := hbodyws)]
      intro a
      rw [eval_impF_iff (E := rankMem) (hφ := hPws) (hψ := hQRws)]
      intro haP
      have haV : a.val ∈ ZFSet.vonNeumann β := by
        have h := haP
        change a.val ∈ (EvalVar (liftBy 3 M) (liftBy_wellScoped (n := 3) hM) Amodel
          (pushEnv a (pushEnv pd0 (pushEnv d0 env)))).val at h
        rw [evalVar_liftBy_three hM Amodel a pd0 d0 env, hMβ] at h
        exact h
      let aβ : RankModel β := ⟨a.val, haV⟩
      rw [eval_iffF_iff (E := rankMem) (hφ := hQws) (hψ := hEws)]
      have hsatiff : Eval rankMem
          (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z)) hQws Amodel
          (pushEnv a (pushEnv pd0 (pushEnv d0 env))) ↔
            Eval rankMem φ hφws aβ Fin.elim0 := by
        apply eval_satZeroAt_iff (β := β) (δ := δ) hβ0 hδ6 hws hrep
          (M := liftBy 3 M) (C := liftBy 3 C) (Avar := .b .z)
          (liftBy_wellScoped (n := 3) hM) (liftBy_wellScoped (n := 3) hC)
          (var_zero_ws (n + 2)) Amodel (pushEnv a (pushEnv pd0 (pushEnv d0 env)))
        · rw [evalVar_liftBy_three hM Amodel a pd0 d0 env]; exact hMβ
        · rw [evalVar_liftBy_three hC Amodel a pd0 d0 env, hCv, hφcode]
        · rw [evalVar_bound_zero']
      have hEvalEq : Eval rankMem (.e (.b .z) (liftBy 3 K)) hEws Amodel
          (pushEnv a (pushEnv pd0 (pushEnv d0 env))) ↔ a.val = vnNat.{u} k := by
        change (EvalVar (.b .z) (var_zero_ws (n + 2)) Amodel
            (pushEnv a (pushEnv pd0 (pushEnv d0 env)))) =
          (EvalVar (liftBy 3 K) (liftBy_wellScoped (n := 3) hK) Amodel
            (pushEnv a (pushEnv pd0 (pushEnv d0 env)))) ↔ a.val = vnNat.{u} k
        rw [evalVar_bound_zero', evalVar_liftBy_three hK Amodel a pd0 d0 env]
        constructor
        · intro h
          exact (congrArg Subtype.val h).trans hKv
        · intro h
          apply Subtype.ext
          rw [hKv]
          exact h
      constructor
      · intro hQ
        exact hEvalEq.mpr ((hφeval aβ).mp (hsatiff.mp hQ))
      · intro hE
        exact hsatiff.mpr ((hφeval aβ).mpr (hEvalEq.mp hE))

theorem eval_inPaddedCandAt_beta_iff {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ6 : β + 6 ≤ δ)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M N K : Var} (hM : WellScopedVar n M = true)
    (hN : WellScopedVar n N = true) (hK : WellScopedVar n K = true)
    (Amodel : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM Amodel env).val = ZFSet.vonNeumann β)
    {b k : ℕ} (hNv : (EvalVar N hN Amodel env).val = vnNat.{u} b)
    (hKv : (EvalVar K hK Amodel env).val = vnNat.{u} k) :
    Eval rankMem (inPaddedCandAt R_len R_ws M N K)
        (inPaddedCandAt_wellScoped hlen hws hM hN hK) Amodel env ↔
      k ∈ paddedCandidates β (hβ) b := by
  classical
  have hβ0 : Ordinal.omega0 ≤ β := hβ
  have hδω' : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ0 hδ6
  have hEx : WellScoped n
      (exN 2
        (.c (isFiniteOrdAt (varAt 1))
          (.c (R_len (varAt 1) (varAt 0))
            (.c (orF (.m (varAt 0) (liftBy 2 N)) (.e (varAt 0) (liftBy 2 N)))
              (namesInAt R_ws (liftBy 2 M) (varAt 1) (liftBy 2 K)))))) = true := by
    apply exN_wellScoped'
    apply c_ws
    · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
    · apply c_ws
      · exact hlen (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
      · apply c_ws
        · apply orF_wellScoped
          · exact m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
          · exact e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
        · exact namesInAt_wellScoped hws (liftBy_wellScoped (n := 2) hM)
            (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hK)
  unfold inPaddedCandAt
  simp only [Eval]
  constructor
  · rintro ⟨_hKfin, hrest⟩
    rw [eval_orF_iff (E := rankMem) (hφ := zeroAt_wellScoped hK) (hψ := hEx)] at hrest
    rcases hrest with hzero | hex
    · have hz := (eval_zeroAt_rankMem_iff hK Amodel env).mp hzero
      rw [hKv] at hz
      have hk0 : k = 0 := vnNat_injective (hz.trans vnNat_zero.symm)
      rw [mem_paddedCandidates_iff]
      exact Or.inl hk0
    · simp only [exN, Eval] at hex
      rcases hex with ⟨cc, ll, hfin, hlenE, hleE, hnamesE⟩
      have hcc : ∃ c0 : ℕ, cc.val = vnNat.{u} c0 := by
        have h := (eval_isFiniteOrdAt_rankMem_iff (d := n + 2) (v := varAt 1)
          (varAt_wellScoped (by omega)) Amodel (pushEnv ll (pushEnv cc env))).mp hfin
        rwa [evalVar_varAt1_two Amodel ll cc env] at h
      obtain ⟨c0, hc0⟩ := hcc
      have hlenVal : ll.val = vnNat.{u} (lenCode c0) := by
        have h := (hrep_len (γ := δ) hδω' (d := n + 2) (i := varAt 1) (o := varAt 0)
          (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
          Amodel (pushEnv ll (pushEnv cc env)) c0 ?_).mp hlenE
        · rwa [evalVar_varAt0_two Amodel ll cc env] at h
        · rwa [evalVar_varAt1_two Amodel ll cc env]
      have hleVal : lenCode c0 ≤ b := by
        have hm : WellScoped (n + 2) (.m (varAt 0) (liftBy 2 N)) = true :=
          m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
        have he : WellScoped (n + 2) (.e (varAt 0) (liftBy 2 N)) = true :=
          e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
        have h := hleE
        rw [eval_orF_iff (E := rankMem) (hφ := hm) (hψ := he)] at h
        rcases h with hmem | heq
        · have h' := hmem
          change (EvalVar (varAt 0) (varAt_wellScoped (d := n + 2) (k := 0) (by omega)) Amodel
              (pushEnv ll (pushEnv cc env))).val ∈
            (EvalVar (liftBy 2 N) (liftBy_wellScoped (n := 2) hN) Amodel
              (pushEnv ll (pushEnv cc env))).val at h'
          rw [evalVar_varAt0_two Amodel ll cc env, evalVar_liftBy_two hN Amodel ll cc env,
            hlenVal, hNv] at h'
          exact le_of_lt ((vnNat_mem_iff (lenCode c0) b).mp h')
        · have h' := heq
          change (EvalVar (varAt 0) (varAt_wellScoped (d := n + 2) (k := 0) (by omega)) Amodel
              (pushEnv ll (pushEnv cc env))) =
            (EvalVar (liftBy 2 N) (liftBy_wellScoped (n := 2) hN) Amodel
              (pushEnv ll (pushEnv cc env))) at h'
          rw [evalVar_varAt0_two Amodel ll cc env,
            evalVar_liftBy_two hN Amodel ll cc env] at h'
          have hval : vnNat.{u} (lenCode c0) = vnNat.{u} b := by
            have hv := congrArg Subtype.val h'
            rw [hlenVal, hNv] at hv
            exact hv
          exact le_of_eq (vnNat_injective hval)
      obtain ⟨φ, hφcode, hφname⟩ : ∃ φ : Formula, codeFormula φ = c0 ∧ Name β hβ0 φ k := by
        have hM2 : (EvalVar (liftBy 2 M) (liftBy_wellScoped (n := 2) hM) Amodel
            (pushEnv ll (pushEnv cc env))).val = ZFSet.vonNeumann β := by
          rw [evalVar_liftBy_two hM Amodel ll cc env]; exact hMβ
        have hC2 : (EvalVar (varAt 1) (varAt_wellScoped (d := n + 2) (k := 1) (by omega)) Amodel
            (pushEnv ll (pushEnv cc env))).val = vnNat.{u} c0 := by
          rw [evalVar_varAt1_two Amodel ll cc env]; exact hc0
        have hK2 : (EvalVar (liftBy 2 K) (liftBy_wellScoped (n := 2) hK) Amodel
            (pushEnv ll (pushEnv cc env))).val = vnNat.{u} k := by
          rw [evalVar_liftBy_two hK Amodel ll cc env]; exact hKv
        exact (eval_namesInAt_beta_iff (β := β) (δ := δ) hβ hδ6 hws hrep_ws
          (liftBy_wellScoped (n := 2) hM) (varAt_wellScoped (by omega))
          (liftBy_wellScoped (n := 2) hK) Amodel (pushEnv ll (pushEnv cc env))
          hM2 hC2 hK2).mp hnamesE
      rw [mem_paddedCandidates_iff, mem_candidates_iff]
      refine Or.inr ⟨φ, ?_, hφname⟩
      rw [← lenCode_codeFormula φ, hφcode]
      exact hleVal
  · intro hk
    refine ⟨?_, ?_⟩
    · exact (eval_isFiniteOrdAt_rankMem_iff hK Amodel env).mpr ⟨k, hKv⟩
    · rw [eval_orF_iff (E := rankMem) (hφ := zeroAt_wellScoped hK) (hψ := hEx)]
      rw [mem_paddedCandidates_iff] at hk
      rcases hk with hk0 | hkC
      · left
        apply (eval_zeroAt_rankMem_iff hK Amodel env).mpr
        rw [hKv, hk0]
        exact vnNat_zero
      · right
        rw [mem_candidates_iff] at hkC
        rcases hkC with ⟨φ, hφlen, hφname⟩
        simp only [exN, Eval]
        let cc : RankModel δ :=
          ⟨vnNat.{u} (codeFormula φ), vnNat_mem_vonNeumann_of_omega0_le hδω' _⟩
        let ll : RankModel δ :=
          ⟨vnNat.{u} φ.len, vnNat_mem_vonNeumann_of_omega0_le hδω' _⟩
        refine ⟨cc, ll, ?_, ?_, ?_, ?_⟩
        · apply (eval_isFiniteOrdAt_rankMem_iff (d := n + 2) (v := varAt 1)
            (varAt_wellScoped (by omega)) Amodel
            (pushEnv ll (pushEnv cc env))).mpr
          exact ⟨codeFormula φ, by rw [evalVar_varAt1_two Amodel ll cc env]⟩
        · apply (hrep_len (γ := δ) hδω' (d := n + 2) (i := varAt 1) (o := varAt 0)
            (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) Amodel
            (pushEnv ll (pushEnv cc env)) (codeFormula φ) ?_).mpr
          · rw [evalVar_varAt0_two Amodel ll cc env, lenCode_codeFormula]
          · rw [evalVar_varAt1_two Amodel ll cc env]
        · have hm : WellScoped (n + 2) (.m (varAt 0) (liftBy 2 N)) = true :=
            m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
          have he : WellScoped (n + 2) (.e (varAt 0) (liftBy 2 N)) = true :=
            e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
          rw [eval_orF_iff (E := rankMem) (hφ := hm) (hψ := he)]
          rcases lt_or_eq_of_le hφlen with hlt | heq
          · left
            change (EvalVar (varAt 0)
                (varAt_wellScoped (d := n + 2) (k := 0) (by omega)) Amodel
                (pushEnv ll (pushEnv cc env))).val ∈
              (EvalVar (liftBy 2 N) (liftBy_wellScoped (n := 2) hN) Amodel
                (pushEnv ll (pushEnv cc env))).val
            rw [evalVar_varAt0_two Amodel ll cc env,
              evalVar_liftBy_two hN Amodel ll cc env, hNv]
            exact (vnNat_mem_iff φ.len b).mpr hlt
          · right
            change (EvalVar (varAt 0)
                (varAt_wellScoped (d := n + 2) (k := 0) (by omega)) Amodel
                (pushEnv ll (pushEnv cc env))) =
              (EvalVar (liftBy 2 N) (liftBy_wellScoped (n := 2) hN) Amodel
                (pushEnv ll (pushEnv cc env)))
            apply Subtype.ext
            rw [evalVar_varAt0_two Amodel ll cc env,
              evalVar_liftBy_two hN Amodel ll cc env, hNv]
            change vnNat.{u} φ.len = vnNat.{u} b
            rw [heq]
        · refine (eval_namesInAt_beta_iff (β := β) (δ := δ) (c := codeFormula φ) (k := k)
            hβ hδ6 hws hrep_ws
            (liftBy_wellScoped (n := 2) hM) (varAt_wellScoped (by omega))
            (liftBy_wellScoped (n := 2) hK) Amodel
            (pushEnv ll (pushEnv cc env)) ?_ ?_ ?_).mpr ?_
          · rw [evalVar_liftBy_two hM Amodel ll cc env]; exact hMβ
          · rw [evalVar_varAt1_two Amodel ll cc env]
          · rw [evalVar_liftBy_two hK Amodel ll cc env]; exact hKv
          · exact ⟨φ, rfl, hφname⟩

theorem eval_isMaxPaddedAt_beta_iff {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ6 : β + 6 ≤ δ)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M N Max : Var} (hM : WellScopedVar n M = true)
    (hN : WellScopedVar n N = true) (hMax : WellScopedVar n Max = true)
    (Amodel : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM Amodel env).val = ZFSet.vonNeumann β)
    {b mx : ℕ} (hNv : (EvalVar N hN Amodel env).val = vnNat.{u} b)
    (hMaxv : (EvalVar Max hMax Amodel env).val = vnNat.{u} mx) :
    Eval rankMem (isMaxPaddedAt R_len R_ws M N Max)
        (isMaxPaddedAt_wellScoped hlen hws hM hN hMax) Amodel env ↔
      mx = (paddedCandidates β (hβ) b).max'
        (Finset.insert_nonempty 0 _) := by
  classical
  have hβ0 : Ordinal.omega0 ≤ β := hβ
  have hδω' : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ0 hδ6
  have hInPws : WellScoped (n + 1)
      (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z)) = true :=
    inPaddedCandAt_wellScoped hlen hws (liftVar_wellScoped hM)
      (liftVar_wellScoped hN) (var_zero_ws n)
  have hOrws : WellScoped (n + 1)
      (orF (.m (.b .z) (liftVar Max)) (.e (.b .z) (liftVar Max))) = true :=
    orF_wellScoped (m_ws (var_zero_ws n) (liftVar_wellScoped hMax))
      (e_ws (var_zero_ws n) (liftVar_wellScoped hMax))
  have hbodyws : WellScoped (n + 1)
      (impF (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z))
        (orF (.m (.b .z) (liftVar Max)) (.e (.b .z) (liftVar Max)))) = true :=
    impF_wellScoped hInPws hOrws
  have hInP : ∀ a : RankModel δ,
      Eval rankMem (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z))
        hInPws Amodel (pushEnv a env) ↔
        ∃ k : ℕ, a.val = vnNat.{u} k ∧ k ∈ paddedCandidates β hβ0 b := by
    intro a
    constructor
    · intro h
      have h' := h
      unfold inPaddedCandAt at h'
      simp only [Eval] at h'
      have hfin := h'.1
      rw [eval_isFiniteOrdAt_rankMem_iff (d := n + 1) (v := .b .z) (var_zero_ws n)
        Amodel (pushEnv a env)] at hfin
      rw [evalVar_bound_zero'] at hfin
      obtain ⟨k, hk⟩ := hfin
      refine ⟨k, hk, ?_⟩
      apply (eval_inPaddedCandAt_beta_iff (β := β) (δ := δ) hβ hδ6 hlen hws
        hrep_len hrep_ws (liftVar_wellScoped hM) (liftVar_wellScoped hN) (var_zero_ws n)
        Amodel (pushEnv a env) ?_ ?_ ?_).mp h
      · rw [liftVar_eval_lower]; exact hMβ
      · rw [liftVar_eval_lower]; exact hNv
      · rw [evalVar_bound_zero']; exact hk
    · rintro ⟨k, hk, hmem⟩
      apply (eval_inPaddedCandAt_beta_iff (β := β) (δ := δ) hβ hδ6 hlen hws
        hrep_len hrep_ws (liftVar_wellScoped hM) (liftVar_wellScoped hN) (var_zero_ws n)
        Amodel (pushEnv a env) ?_ ?_ ?_).mpr hmem
      · rw [liftVar_eval_lower]; exact hMβ
      · rw [liftVar_eval_lower]; exact hNv
      · rw [evalVar_bound_zero']; exact hk
  have hOr : ∀ a : RankModel δ,
      Eval rankMem (orF (.m (.b .z) (liftVar Max)) (.e (.b .z) (liftVar Max)))
        hOrws Amodel (pushEnv a env) ↔
        a.val ∈ (EvalVar Max hMax Amodel env).val ∨
          a.val = (EvalVar Max hMax Amodel env).val := by
    intro a
    rw [eval_orF_iff (E := rankMem) (hφ := m_ws (var_zero_ws n) (liftVar_wellScoped hMax))
      (hψ := e_ws (var_zero_ws n) (liftVar_wellScoped hMax))]
    constructor
    · rintro (h | h)
      · left
        have h' := h
        change (EvalVar (.b .z) (var_zero_ws n) Amodel (pushEnv a env)).val ∈
          (EvalVar (liftVar Max) (liftVar_wellScoped hMax) Amodel (pushEnv a env)).val at h'
        rwa [evalVar_bound_zero', liftVar_eval_lower] at h'
      · right
        have h' := h
        change (EvalVar (.b .z) (var_zero_ws n) Amodel (pushEnv a env)) =
          (EvalVar (liftVar Max) (liftVar_wellScoped hMax) Amodel (pushEnv a env)) at h'
        rw [evalVar_bound_zero', liftVar_eval_lower] at h'
        exact congrArg Subtype.val h'
    · rintro (h | h)
      · left
        change (EvalVar (.b .z) (var_zero_ws n) Amodel (pushEnv a env)).val ∈
          (EvalVar (liftVar Max) (liftVar_wellScoped hMax) Amodel (pushEnv a env)).val
        rw [evalVar_bound_zero', liftVar_eval_lower]
        exact h
      · right
        change (EvalVar (.b .z) (var_zero_ws n) Amodel (pushEnv a env)) =
          (EvalVar (liftVar Max) (liftVar_wellScoped hMax) Amodel (pushEnv a env))
        rw [evalVar_bound_zero', liftVar_eval_lower]
        apply Subtype.ext
        exact h
  have hall_iff : (∀ a : RankModel δ,
      Eval rankMem
        (impF (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z))
          (orF (.m (.b .z) (liftVar Max)) (.e (.b .z) (liftVar Max)))) hbodyws Amodel
        (pushEnv a env)) ↔
      ∀ k ∈ paddedCandidates β hβ0 b, k ≤ mx := by
    constructor
    · intro h k hk
      let a : RankModel δ := ⟨vnNat.{u} k, vnNat_mem_vonNeumann_of_omega0_le hδω' k⟩
      have hImp := h a
      rw [eval_impF_iff (E := rankMem) (hφ := hInPws) (hψ := hOrws)] at hImp
      have hIn : Eval rankMem (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z))
          hInPws Amodel (pushEnv a env) := by
        rw [hInP a]
        exact ⟨k, rfl, hk⟩
      have hOr' := (hOr a).mp (hImp hIn)
      rw [hMaxv] at hOr'
      rcases hOr' with hmem | heq
      · have hlt' : k < mx := by
          apply (vnNat_mem_iff k mx).mp
          simpa [a] using hmem
        omega
      · have hkeq : k = mx := by
          apply vnNat_injective
          simpa [a] using heq
        omega
    · intro h a
      rw [eval_impF_iff (E := rankMem) (hφ := hInPws) (hψ := hOrws)]
      intro hIn
      obtain ⟨k, hkval, hk⟩ := (hInP a).mp hIn
      have hle : k ≤ mx := h k hk
      rw [hOr a, hMaxv]
      rcases lt_or_eq_of_le hle with hlt | heq
      · left
        rw [hkval]
        exact (vnNat_mem_iff k mx).mpr hlt
      · right
        rw [hkval, heq]
  unfold isMaxPaddedAt
  simp only [Eval]
  rw [eval_inPaddedCandAt_beta_iff (β := β) (δ := δ) hβ hδ6 hlen hws
    hrep_len hrep_ws hM hN hMax Amodel env hMβ hNv hMaxv]
  rw [eval_allF_iff (E := rankMem) (hφ := hbodyws)]
  rw [hall_iff]
  constructor
  · rintro ⟨hmxmem, hub⟩
    apply le_antisymm
    · exact Finset.le_max' (paddedCandidates β hβ0 b) mx hmxmem
    · exact Finset.max'_le (paddedCandidates β hβ0 b) (Finset.insert_nonempty 0 _) mx hub
  · intro hmx
    constructor
    · rw [hmx]
      exact Finset.max'_mem (paddedCandidates β hβ0 b) (Finset.insert_nonempty 0 _)
    · intro k hk
      rw [hmx]
      exact Finset.le_max' (paddedCandidates β hβ0 b) k hk

/-! ## The generalized single-step diagonal relation -/

/-- `dStepAt R_len R_ws M N Out` computes `Out = D_β(N)` from the internal
rank level `M = V_β`. -/
def dStepAt (R_len R_ws : RelBuilder) (M N Out : Var) : Formula :=
  .q (.c (isMaxPaddedAt R_len R_ws (liftVar M) (liftVar N) (.b .z))
    (succAt (.b .z) (liftVar Out)))

theorem dStepAt_wellScoped {d : ℕ} {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    {M N Out : Var} (hM : WellScopedVar d M = true)
    (hN : WellScopedVar d N = true) (hOut : WellScopedVar d Out = true) :
    WellScoped d (dStepAt R_len R_ws M N Out) = true := by
  unfold dStepAt
  apply q_ws
  apply c_ws
  · exact isMaxPaddedAt_wellScoped hlen hws (liftVar_wellScoped hM)
      (liftVar_wellScoped hN) (var_zero_ws d)
  · exact succAt_wellScoped (var_zero_ws d) (liftVar_wellScoped hOut)

/-- Exact rank-model semantics of one generalized diagonal step, for every
base ordinal `ω ≤ β` and every rank height `δ ≥ β + 6`. -/
theorem eval_dStepAt_iff {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ6 : β + 6 ≤ δ)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {d : ℕ} {M N Out : Var} (hM : WellScopedVar d M = true)
    (hN : WellScopedVar d N = true) (hOut : WellScopedVar d Out = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    {n : ℕ} (hNv : (EvalVar N hN A env).val = vnNat.{u} n) :
    Eval rankMem (dStepAt R_len R_ws M N Out)
        (dStepAt_wellScoped hlen hws hM hN hOut) A env ↔
      (EvalVar Out hOut A env).val = vnNat.{u} (D.{u} β hβ n) := by
  classical
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ6
  unfold dStepAt
  simp only [Eval]
  constructor
  · rintro ⟨Max, hMaxP, hSucc⟩
    have hM' : (EvalVar (liftVar M) (liftVar_wellScoped hM) A (pushEnv Max env)).val =
        ZFSet.vonNeumann β := by
      rw [evalVar_liftVar (v := M) hM A Max env]; exact hMβ
    have hN' : (EvalVar (liftVar N) (liftVar_wellScoped hN) A (pushEnv Max env)).val =
        vnNat.{u} n := by
      rw [evalVar_liftVar (v := N) hN A Max env]; exact hNv
    have hMaxfin : ∃ mx : ℕ, Max.val = vnNat.{u} mx := by
      have h := hMaxP
      unfold isMaxPaddedAt at h
      simp only [Eval] at h
      have hIn := h.1
      unfold inPaddedCandAt at hIn
      simp only [Eval] at hIn
      have hFin := hIn.1
      rw [eval_isFiniteOrdAt_rankMem_iff (d := d + 1) (v := .b .z)
        (var_zero_ws d) A (pushEnv Max env)] at hFin
      rw [evalVar_bound_zero'] at hFin
      exact hFin
    obtain ⟨mx, hmx⟩ := hMaxfin
    have hMaxv' : (EvalVar (.b .z) (var_zero_ws d) A (pushEnv Max env)).val =
        vnNat.{u} mx := by
      rw [evalVar_bound_zero']; exact hmx
    have hMaxmax : mx = (paddedCandidates β hβ n).max'
        (Finset.insert_nonempty 0 _) := by
      exact (eval_isMaxPaddedAt_beta_iff (β := β) (δ := δ) hβ hδ6 hlen hws
        hrep_len hrep_ws (liftVar_wellScoped hM) (liftVar_wellScoped hN)
        (var_zero_ws d) A (pushEnv Max env) hM' hN' hMaxv').mp hMaxP
    have hOutSucc := (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 1)
      (inp := .b .z) (out := liftVar Out) (var_zero_ws d)
      (liftVar_wellScoped hOut) A (pushEnv Max env)).mp hSucc
    rw [evalVar_bound_zero', evalVar_liftVar (v := Out) hOut A Max env, hmx] at hOutSucc
    have hD : D.{u} β hβ n = mx + 1 := by
      unfold D
      rw [← hMaxmax]
      omega
    rw [← vnNat_succ mx, ← hD] at hOutSucc
    exact hOutSucc
  · intro hOutD
    let mx : ℕ := (paddedCandidates β hβ n).max' (Finset.insert_nonempty 0 _)
    have hD : D.{u} β hβ n = mx + 1 := by
      unfold D
      dsimp only [mx]
      omega
    let Max : RankModel δ :=
      ⟨vnNat.{u} mx, vnNat_mem_vonNeumann_of_omega0_le hδω mx⟩
    refine ⟨Max, ?_, ?_⟩
    · have hM' : (EvalVar (liftVar M) (liftVar_wellScoped hM) A (pushEnv Max env)).val =
          ZFSet.vonNeumann β := by
        rw [evalVar_liftVar (v := M) hM A Max env]; exact hMβ
      have hN' : (EvalVar (liftVar N) (liftVar_wellScoped hN) A (pushEnv Max env)).val =
          vnNat.{u} n := by
        rw [evalVar_liftVar (v := N) hN A Max env]; exact hNv
      have hMaxv' : (EvalVar (.b .z) (var_zero_ws d) A (pushEnv Max env)).val =
          vnNat.{u} mx := by
        rw [evalVar_bound_zero']
      exact (eval_isMaxPaddedAt_beta_iff (β := β) (δ := δ) hβ hδ6 hlen hws
        hrep_len hrep_ws (liftVar_wellScoped hM) (liftVar_wellScoped hN)
        (var_zero_ws d) A (pushEnv Max env) hM' hN' hMaxv').mpr rfl
    · refine (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 1)
        (inp := .b .z) (out := liftVar Out) (var_zero_ws d)
        (liftVar_wellScoped hOut) A (pushEnv Max env)).mpr ?_
      rw [evalVar_bound_zero', evalVar_liftVar (v := Out) hOut A Max env]
      change (EvalVar Out hOut A env).val = vnNat.{u} mx ∪ {vnNat.{u} mx}
      rw [hOutD, hD]
      exact vnNat_succ mx

/-! ## Rank-model semantics of the finite-shift graph formula -/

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

private theorem mem_vonNeumann_fst_of_pair_mem' {δ : Ordinal.{u}} {k v : ZFSet.{u}}
    (hpairV : ZFSet.pair k v ∈ ZFSet.vonNeumann δ) :
    k ∈ ZFSet.vonNeumann δ := by
  have hsetV : ({k, v} : ZFSet.{u}) ∈ ZFSet.vonNeumann δ := by
    apply (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpairV
    rw [ZFSet.pair]
    exact ZFSet.mem_pair.mpr (Or.inr rfl)
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hsetV
    (ZFSet.mem_pair.mpr (Or.inl rfl))

private theorem mem_vonNeumann_snd_of_pair_mem' {δ : Ordinal.{u}} {k v : ZFSet.{u}}
    (hpairV : ZFSet.pair k v ∈ ZFSet.vonNeumann δ) :
    v ∈ ZFSet.vonNeumann δ := by
  have hsetV : ({k, v} : ZFSet.{u}) ∈ ZFSet.vonNeumann δ := by
    apply (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpairV
    rw [ZFSet.pair]
    exact ZFSet.mem_pair.mpr (Or.inr rfl)
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hsetV
    (ZFSet.mem_pair.mpr (Or.inr rfl))

private theorem eval_isGammaPlusCleanAt_rankMem_iff' {δ : Ordinal.{u}} {d : ℕ}
    {M G : Var} (hM : WellScopedVar d M = true) (hG : WellScopedVar d G = true)
    {h : WellScoped d (isGammaPlusCleanAt M G) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) {m : ℕ}
    (hMv : (EvalVar M hM A env).val = vnNat.{u} m) :
    Eval rankMem (isGammaPlusCleanAt M G) h A env ↔
      ∀ p : ZFSet.{u}, p ∈ (EvalVar G hG A env).val →
        ∃ i ≤ m, ∃ α : Ordinal.{u},
          p = ZFSet.pair (vnNat.{u} i) α.toZFSet := by
  classical
  have hproof : h = isGammaPlusCleanAt_wellScoped hM hG := Subsingleton.elim _ _
  rw [hproof]
  unfold isGammaPlusCleanAt
  constructor
  · intro hE p hp
    have hpV : p ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar G hG A env).property hp
    let pr : RankModel δ := ⟨p, hpV⟩
    have h0 := (eval_allF_iff_any (E := rankMem) A env).mp hE pr
    have h1 := (eval_impF_iff_any (E := rankMem) A (pushEnv pr env)).mp h0
    have h2 := h1 (by
      simp only [Eval]
      rw [evalVar_liftVar (v := G) hG A pr env]
      exact hp)
    simp only [exN, Eval] at h2
    rcases h2 with ⟨k, v, hkp, hrest⟩
    rcases hrest with ⟨hor, hord⟩
    let E3 : Fin (d + 3) → RankModel δ :=
      pushEnv v (pushEnv k (pushEnv pr env))
    have hkp2 : Eval rankMem (kpairAt (varAt 2) (varAt 1) (varAt 0))
        (kpairAt_wellScoped (varAt_wellScoped (d := d + 3) (by omega))
          (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))) A E3 := hkp
    have hkp' := (eval_kpairAt_rankMem_iff (hp := varAt_wellScoped (by omega))
      (ha := varAt_wellScoped (by omega)) (hb := varAt_wellScoped (by omega))
      (x := A) (env := E3)).mp hkp2
    have hk2 : EvalVar (varAt 2) (varAt_wellScoped (d := d + 3) (by omega)) A E3 = pr :=
      evalVar_varAt2_three A v k pr env
    have hk1 : EvalVar (varAt 1) (varAt_wellScoped (d := d + 3) (by omega)) A E3 = k :=
      evalVar_varAt1_three A v k pr env
    have hk0 : EvalVar (varAt 0) (varAt_wellScoped (d := d + 3) (by omega)) A E3 = v :=
      evalVar_varAt0_three A v k pr env
    simp only [hk2, hk1, hk0] at hkp'
    have hpv : p = ZFSet.pair k.val v.val := by
      simpa only [pr] using isKuratowskiPair_iff.mp hkp'
    have hord2 : Eval rankMem (isOrdAt (varAt 0))
        (isOrdAt_wellScoped (varAt_wellScoped (d := d + 3) (by omega))) A E3 := hord
    have hord' := (eval_isOrdAt_rankMem_iff (d := d + 3) (v := varAt 0)
      (varAt_wellScoped (by omega)) A E3).mp hord2
    simp only [hk0] at hord'
    rcases isOrdSet_iff_exists_toZFSet.mp hord' with ⟨α, hα⟩
    have hOr2 : Eval rankMem
        (orF (.m (varAt 1) (liftBy 3 M)) (.e (varAt 1) (liftBy 3 M)))
        (orF_wellScoped (m_ws (varAt_wellScoped (d := d + 3) (by omega))
            (liftBy_wellScoped (n := 3) hM))
          (e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 3) hM))) A E3 := hor
    have hor' := (eval_orF_iff (E := rankMem)
      (hφ := m_ws (varAt_wellScoped (d := d + 3) (by omega))
        (liftBy_wellScoped (n := 3) hM))
      (hψ := e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 3) hM))
      A E3).mp hOr2
    rcases hor' with hmem | heq
    · have hmem' := hmem
      simp only [Eval] at hmem'
      change (EvalVar (varAt 1) (varAt_wellScoped (d := d + 3) (by omega)) A E3).val ∈
        (EvalVar (liftBy 3 M) (liftBy_wellScoped (n := 3) hM) A E3).val at hmem'
      rw [hk1, evalVar_liftBy_three (v := M) hM A v k pr env, hMv] at hmem'
      rcases (mem_vnNat_iff.mp hmem') with ⟨i, hi, hki⟩
      refine ⟨i, le_of_lt hi, α, ?_⟩
      rw [hpv, hα, hki]
    · have heq' := heq
      simp only [Eval] at heq'
      change EvalVar (varAt 1) (varAt_wellScoped (d := d + 3) (by omega)) A E3 =
        EvalVar (liftBy 3 M) (liftBy_wellScoped (n := 3) hM) A E3 at heq'
      rw [hk1, evalVar_liftBy_three (v := M) hM A v k pr env] at heq'
      have hkeq : k.val = vnNat.{u} m := (congrArg Subtype.val heq').trans hMv
      refine ⟨m, le_rfl, α, ?_⟩
      rw [hpv, hα, hkeq]
  · intro hclean
    apply (eval_allF_iff_any (E := rankMem) A env).mpr
    intro pr
    apply (eval_impF_iff_any (E := rankMem) A (pushEnv pr env)).mpr
    intro hp
    have hpval : pr.val ∈ (EvalVar G hG A env).val := by
      have h := hp
      simp only [Eval] at h
      change pr.val ∈ (EvalVar (liftVar G) (liftVar_wellScoped hG) A
        (pushEnv pr env)).val at h
      rw [evalVar_liftVar (v := G) hG A pr env] at h
      exact h
    rcases hclean pr.val hpval with ⟨i, hi, α, hpv⟩
    have hprV : pr.val ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar G hG A env).property hpval
    have hpairV : ZFSet.pair (vnNat.{u} i) α.toZFSet ∈ ZFSet.vonNeumann δ := by
      rwa [← hpv]
    let kr : RankModel δ :=
      ⟨vnNat.{u} i, mem_vonNeumann_fst_of_pair_mem' hpairV⟩
    let vr : RankModel δ :=
      ⟨α.toZFSet, mem_vonNeumann_snd_of_pair_mem' hpairV⟩
    let E3 : Fin (d + 3) → RankModel δ :=
      pushEnv vr (pushEnv kr (pushEnv pr env))
    simp only [exN, Eval]
    refine ⟨kr, ?_⟩
    refine ⟨vr, ?_⟩
    constructor
    · apply (eval_kpairAt_rankMem_iff (p := varAt 2) (a := varAt 1) (b := varAt 0)
        (hp := varAt_wellScoped (d := d + 3) (by omega))
        (ha := varAt_wellScoped (by omega)) (hb := varAt_wellScoped (by omega))
        (x := A) (env := E3)).mpr
      rw [evalVar_varAt2_three A vr kr pr env, evalVar_varAt1_three A vr kr pr env,
        evalVar_varAt0_three A vr kr pr env]
      exact isKuratowskiPair_iff.mpr hpv
    · constructor
      · apply (eval_orF_iff (E := rankMem)
          (hφ := m_ws (varAt_wellScoped (d := d + 3) (by omega))
            (liftBy_wellScoped (n := 3) hM))
          (hψ := e_ws (varAt_wellScoped (by omega))
            (liftBy_wellScoped (n := 3) hM)) A E3).mpr
        rcases lt_or_eq_of_le hi with hlt | rfl
        · left
          simp only [Eval]
          change (EvalVar (varAt 1) (varAt_wellScoped (d := d + 3) (by omega)) A E3).val ∈
            (EvalVar (liftBy 3 M) (liftBy_wellScoped (n := 3) hM) A E3).val
          rw [evalVar_varAt1_three A vr kr pr env,
            evalVar_liftBy_three (v := M) hM A vr kr pr env, hMv]
          exact (vnNat_mem_iff i m).mpr hlt
        · right
          simp only [Eval]
          change EvalVar (varAt 1) (varAt_wellScoped (d := d + 3) (by omega)) A E3 =
            EvalVar (liftBy 3 M) (liftBy_wellScoped (n := 3) hM) A E3
          rw [evalVar_varAt1_three A vr kr pr env,
            evalVar_liftBy_three (v := M) hM A vr kr pr env]
          apply Subtype.ext
          exact hMv.symm
      · apply (eval_isOrdAt_rankMem_iff (d := d + 3) (v := varAt 0)
          (varAt_wellScoped (by omega)) A E3).mpr
        rw [evalVar_varAt0_three A vr kr pr env]
        exact ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp
          (ZFSet.isOrdinal_toZFSet α)

private theorem eval_isGammaPlusFuncAt_rankMem_iff' {δ : Ordinal.{u}} {d : ℕ}
    {M G : Var} (hM : WellScopedVar d M = true) (hG : WellScopedVar d G = true)
    {h : WellScoped d (isGammaPlusFuncAt M G) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) {m : ℕ}
    (hMv : (EvalVar M hM A env).val = vnNat.{u} m) :
    Eval rankMem (isGammaPlusFuncAt M G) h A env ↔
      ∀ i ≤ m, ∃ v : ZFSet.{u},
        ZFSet.pair (vnNat.{u} i) v ∈ (EvalVar G hG A env).val ∧
        ∀ v' : ZFSet.{u},
          ZFSet.pair (vnNat.{u} i) v' ∈ (EvalVar G hG A env).val → v' = v := by
  classical
  have hproof : h = isGammaPlusFuncAt_wellScoped hM hG := Subsingleton.elim _ _
  rw [hproof]
  unfold isGammaPlusFuncAt
  have hmδ : (m : Ordinal.{u}) < δ := by
    have hmem : vnNat.{u} m ∈ ZFSet.vonNeumann δ := by
      rw [← hMv]; exact (EvalVar M hM A env).property
    simpa only [ZFSet.mem_vonNeumann, rank_vnNat] using hmem
  constructor
  · intro hE i hi
    have hiδ : (i : Ordinal.{u}) < δ := (Nat.cast_le.mpr hi).trans_lt hmδ
    have hiV : vnNat.{u} i ∈ ZFSet.vonNeumann δ := by
      rw [ZFSet.mem_vonNeumann, rank_vnNat]; exact hiδ
    let ir : RankModel δ := ⟨vnNat.{u} i, hiV⟩
    have h0 := (eval_allF_iff_any (E := rankMem) A env).mp hE ir
    have h1 := (eval_impF_iff_any (E := rankMem) A (pushEnv ir env)).mp h0
    have hdom : Eval rankMem
        (orF (.m (.b .z) (liftVar M)) (.e (.b .z) (liftVar M)))
        (orF_wellScoped (m_ws (var_zero_ws d) (liftVar_wellScoped hM))
          (e_ws (var_zero_ws d) (liftVar_wellScoped hM))) A (pushEnv ir env) := by
      apply (eval_orF_iff_any (E := rankMem) A (pushEnv ir env)).mpr
      rcases lt_or_eq_of_le hi with hlt | rfl
      · left
        simp only [Eval]
        change ir.val ∈ (EvalVar (liftVar M) (liftVar_wellScoped hM) A
          (pushEnv ir env)).val
        rw [evalVar_liftVar (v := M) hM A ir env, hMv]
        exact (vnNat_mem_iff i m).mpr hlt
      · right
        simp only [Eval]
        change ir = EvalVar (liftVar M) (liftVar_wellScoped hM) A (pushEnv ir env)
        rw [evalVar_liftVar (v := M) hM A ir env]
        apply Subtype.ext
        exact hMv.symm
    have h2 := h1 hdom
    simp only [exN, Eval] at h2
    rcases h2 with ⟨v, hp, huniq⟩
    have hp2 : Eval rankMem (hasPairAt (varAt 1) (varAt 0) (liftBy 2 G))
        (hasPairAt_wellScoped (varAt_wellScoped (d := d + 2) (by omega))
          (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hG))
        A (pushEnv v (pushEnv ir env)) := hp
    have hp' := (eval_hasPairAt_rankMem_iff' (d := d + 2)
      (pd := varAt 1) (e := varAt 0) (T := liftBy 2 G)
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
      (liftBy_wellScoped (n := 2) hG) A (pushEnv v (pushEnv ir env))).mp hp2
    rw [evalVar_varAt1_two A v ir env, evalVar_varAt0_two A v ir env,
      evalVar_liftBy_two hG A v ir env] at hp'
    refine ⟨v.val, ?_, ?_⟩
    · simpa only [ir] using hp'
    · intro v' hv'
      have hv'V : v' ∈ ZFSet.vonNeumann δ := by
        have hGv : (EvalVar G hG A env).val ∈ ZFSet.vonNeumann δ :=
          (EvalVar G hG A env).property
        exact mem_vonNeumann_snd_of_pair_mem'
          ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem hGv hv')
      let v'r : RankModel δ := ⟨v', hv'V⟩
      have huniq' := (eval_allF_iff_any (E := rankMem) A
        (pushEnv v (pushEnv ir env))).mp huniq v'r
      have huniq'' := (eval_impF_iff_any (E := rankMem) A
        (pushEnv v'r (pushEnv v (pushEnv ir env)))).mp huniq'
      have hpair' : Eval rankMem (hasPairAt (varAt 2) (varAt 0) (liftBy 3 G))
          (hasPairAt_wellScoped (varAt_wellScoped (d := d + 3) (by omega))
            (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 3) hG))
          A (pushEnv v'r (pushEnv v (pushEnv ir env))) := by
        apply (eval_hasPairAt_rankMem_iff' (d := d + 3)
          (pd := varAt 2) (e := varAt 0) (T := liftBy 3 G)
          (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
          (liftBy_wellScoped (n := 3) hG) A
          (pushEnv v'r (pushEnv v (pushEnv ir env)))).mpr
        rw [evalVar_varAt2_three A v'r v ir env, evalVar_varAt0_three A v'r v ir env,
          evalVar_liftBy_three (v := G) hG A v'r v ir env]
        exact hv'
      have heq := huniq'' hpair'
      have heq' := heq
      simp only [Eval] at heq'
      change EvalVar (varAt 0) (varAt_wellScoped (d := d + 3) (by omega)) A
          (pushEnv v'r (pushEnv v (pushEnv ir env))) =
        EvalVar (varAt 1) (varAt_wellScoped (d := d + 3) (by omega)) A
          (pushEnv v'r (pushEnv v (pushEnv ir env))) at heq'
      rw [evalVar_varAt0_three A v'r v ir env,
        evalVar_varAt1_three A v'r v ir env] at heq'
      exact congrArg Subtype.val heq'
  · intro hfun
    apply (eval_allF_iff_any (E := rankMem) A env).mpr
    intro ar
    apply (eval_impF_iff_any (E := rankMem) A (pushEnv ar env)).mpr
    intro hdom
    have hdom' := (eval_orF_iff_any (E := rankMem) A (pushEnv ar env)).mp hdom
    have hcases : ∃ i ≤ m, ar.val = vnNat.{u} i := by
      rcases hdom' with hmem | heq
      · have hmem' := hmem
        simp only [Eval] at hmem'
        change ar.val ∈ (EvalVar (liftVar M) (liftVar_wellScoped hM) A
          (pushEnv ar env)).val at hmem'
        rw [evalVar_liftVar (v := M) hM A ar env, hMv] at hmem'
        rcases (mem_vnNat_iff.mp hmem') with ⟨i, hi, hival⟩
        exact ⟨i, le_of_lt hi, hival⟩
      · have heq' := heq
        simp only [Eval] at heq'
        change ar = EvalVar (liftVar M) (liftVar_wellScoped hM) A
          (pushEnv ar env) at heq'
        rw [evalVar_liftVar (v := M) hM A ar env] at heq'
        exact ⟨m, le_rfl, (congrArg Subtype.val heq').trans hMv⟩
    rcases hcases with ⟨i, hi, harval⟩
    rcases hfun i hi with ⟨v, hp, huniq⟩
    have hvV : v ∈ ZFSet.vonNeumann δ := by
      apply mem_vonNeumann_snd_of_pair_mem'
      exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        (EvalVar G hG A env).property hp
    let vr : RankModel δ := ⟨v, hvV⟩
    let ir : RankModel δ := ar
    have hirval : ar.val = vnNat.{u} i := harval
    simp only [exN, Eval]
    refine ⟨vr, ?_⟩
    constructor
    · apply (eval_hasPairAt_rankMem_iff' (d := d + 2)
        (pd := varAt 1) (e := varAt 0) (T := liftBy 2 G)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 2) hG) A (pushEnv vr (pushEnv ir env))).mpr
      rw [evalVar_varAt1_two A vr ir env, evalVar_varAt0_two A vr ir env,
        evalVar_liftBy_two hG A vr ir env]
      simpa only [vr, ir, hirval] using hp
    · apply (eval_allF_iff_any (E := rankMem) A
        (pushEnv vr (pushEnv ir env))).mpr
      intro br
      apply (eval_impF_iff_any (E := rankMem) A
        (pushEnv br (pushEnv vr (pushEnv ir env)))).mpr
      intro hbp
      have hbp' := (eval_hasPairAt_rankMem_iff' (d := d + 3)
        (pd := varAt 2) (e := varAt 0) (T := liftBy 3 G)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 3) hG) A
        (pushEnv br (pushEnv vr (pushEnv ir env)))).mp hbp
      rw [evalVar_varAt2_three A br vr ir env, evalVar_varAt0_three A br vr ir env,
        evalVar_liftBy_three (v := G) hG A br vr ir env] at hbp'
      have hbp'' : ZFSet.pair (vnNat.{u} i) br.val ∈
          (EvalVar G hG A env).val := by
        simpa only [ir, hirval] using hbp'
      have hbval : br.val = v := by
        apply huniq br.val
        exact hbp''
      simp only [Eval]
      change EvalVar (varAt 0) (varAt_wellScoped (d := d + 3) (by omega)) A
          (pushEnv br (pushEnv vr (pushEnv ir env))) =
        EvalVar (varAt 1) (varAt_wellScoped (d := d + 3) (by omega)) A
          (pushEnv br (pushEnv vr (pushEnv ir env)))
      rw [evalVar_varAt0_three A br vr ir env,
        evalVar_varAt1_three A br vr ir env]
      apply Subtype.ext
      exact hbval

private theorem eval_isGammaPlusZeroAt_rankMem_iff' {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) (hγδ : γ < δ)
    (hδω : δ ≤ γ + Ordinal.omega0) {d : ℕ} {G : Var}
    (hG : WellScopedVar d G = true) (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isGammaPlusZeroAt G) (isGammaPlusZeroAt_wellScoped hG) A env ↔
      ZFSet.pair (vnNat.{u} 0) γ.toZFSet ∈ (EvalVar G hG A env).val := by
  classical
  unfold isGammaPlusZeroAt
  simp only [Eval]
  constructor
  · rintro ⟨key, hzero, gamma0, hmax, hpair⟩
    have hkeyval : key.val = vnNat.{u} 0 := by
      have h := (eval_zeroAt_rankMem_iff (d := d + 1) (v := .b .z)
        (var_zero_ws d) A (pushEnv key env)).mp hzero
      rw [evalVar_bound_zero'] at h
      rw [vnNat_zero]
      exact h
    have hmaxval : gamma0.val = γ.toZFSet := by
      have h := (eval_isMaxLimitOrdAt_rankMem_iff hlim hγδ hδω
        (d := d + 2) (v := .b .z) (var_zero_ws (d + 1)) A
        (pushEnv gamma0 (pushEnv key env))).mp hmax
      rw [evalVar_bound_zero'] at h
      exact h
    have hp := (eval_hasPairAt_rankMem_iff' (d := d + 2)
      (pd := varAt 1) (e := varAt 0) (T := liftBy 2 G)
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
      (liftBy_wellScoped (n := 2) hG) A
      (pushEnv gamma0 (pushEnv key env))).mp hpair
    rw [evalVar_varAt1_two A gamma0 key env,
      evalVar_varAt0_two A gamma0 key env, evalVar_liftBy_two hG A gamma0 key env] at hp
    rw [hkeyval, hmaxval] at hp
    exact hp
  · intro hp
    have hδω0 : Ordinal.omega0 ≤ δ :=
      (Ordinal.omega0_le_of_isSuccLimit hlim).trans (le_of_lt hγδ)
    have hzeroV : vnNat.{u} 0 ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hδω0 0
    have hγV : γ.toZFSet ∈ ZFSet.vonNeumann δ := by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact hγδ
    let key : RankModel δ := ⟨vnNat.{u} 0, hzeroV⟩
    let gamma0 : RankModel δ := ⟨γ.toZFSet, hγV⟩
    refine ⟨key, ?_, gamma0, ?_, ?_⟩
    · apply (eval_zeroAt_rankMem_iff (d := d + 1) (v := .b .z)
        (var_zero_ws d) A (pushEnv key env)).mpr
      rw [evalVar_bound_zero']
      exact vnNat_zero
    · apply (eval_isMaxLimitOrdAt_rankMem_iff hlim hγδ hδω
        (d := d + 2) (v := .b .z) (var_zero_ws (d + 1)) A
        (pushEnv gamma0 (pushEnv key env))).mpr
      rw [evalVar_bound_zero']
    · apply (eval_hasPairAt_rankMem_iff' (d := d + 2)
        (pd := varAt 1) (e := varAt 0) (T := liftBy 2 G)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 2) hG) A
        (pushEnv gamma0 (pushEnv key env))).mpr
      rw [evalVar_varAt1_two A gamma0 key env,
        evalVar_varAt0_two A gamma0 key env, evalVar_liftBy_two hG A gamma0 key env]
      simpa only [key, gamma0] using hp

private theorem eval_isGammaPlusSuccAt_rankMem_iff' {δ : Ordinal.{u}} {d : ℕ}
    {M G : Var} (hM : WellScopedVar d M = true) (hG : WellScopedVar d G = true)
    {h : WellScoped d (isGammaPlusSuccAt M G) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) {m : ℕ}
    (hMv : (EvalVar M hM A env).val = vnNat.{u} m) :
    Eval rankMem (isGammaPlusSuccAt M G) h A env ↔
      ∀ i < m, ∀ u v : ZFSet.{u},
        ZFSet.pair (vnNat.{u} i) u ∈ (EvalVar G hG A env).val →
        ZFSet.pair (vnNat.{u} (i + 1)) v ∈ (EvalVar G hG A env).val →
        v = u ∪ {u} := by
  classical
  have hproof : h = isGammaPlusSuccAt_wellScoped hM hG := Subsingleton.elim _ _
  rw [hproof]
  unfold isGammaPlusSuccAt
  have hmδ : (m : Ordinal.{u}) < δ := by
    have hmem : vnNat.{u} m ∈ ZFSet.vonNeumann δ := by
      rw [← hMv]; exact (EvalVar M hM A env).property
    simpa only [ZFSet.mem_vonNeumann, rank_vnNat] using hmem
  have hvnat (k : ℕ) (hk : k < m + 1) : vnNat.{u} k ∈ ZFSet.vonNeumann δ := by
    rw [ZFSet.mem_vonNeumann, rank_vnNat]
    have hm1 : ((m + 1 : ℕ) : Ordinal.{u}) ≤ δ :=
      Order.succ_le_of_lt hmδ
    exact (Nat.cast_lt.mpr hk).trans_le hm1
  constructor
  · intro hE i hi u v hpu hpv
    let ir : RankModel δ := ⟨vnNat.{u} i, hvnat i (Nat.lt_succ_of_lt hi)⟩
    let i1r : RankModel δ := ⟨vnNat.{u} (i + 1), hvnat (i + 1) (Nat.succ_lt_succ hi)⟩
    have huV : u ∈ ZFSet.vonNeumann δ := by
      apply mem_vonNeumann_snd_of_pair_mem'
      exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        (EvalVar G hG A env).property hpu
    have hvV : v ∈ ZFSet.vonNeumann δ := by
      apply mem_vonNeumann_snd_of_pair_mem'
      exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        (EvalVar G hG A env).property hpv
    let ur : RankModel δ := ⟨u, huV⟩
    let vr : RankModel δ := ⟨v, hvV⟩
    let E4 : Fin (d + 4) → RankModel δ :=
      pushEnv vr (pushEnv ur (pushEnv i1r (pushEnv ir env)))
    have h1 := (eval_allF_iff_any (E := rankMem) A env).mp hE ir
    have h2 := (eval_allF_iff_any (E := rankMem) A (pushEnv ir env)).mp h1 i1r
    have h3 := (eval_allF_iff_any (E := rankMem) A
      (pushEnv i1r (pushEnv ir env))).mp h2 ur
    have h4 := (eval_allF_iff_any (E := rankMem) A
      (pushEnv ur (pushEnv i1r (pushEnv ir env)))).mp h3 vr
    have h5 := (eval_impF_iff_any (E := rankMem) A E4).mp h4
    have h6 := h5 (by
      simp only [Eval]
      change (EvalVar (varAt 3) (varAt_wellScoped (d := d + 4) (by omega)) A E4).val ∈
        (EvalVar (liftBy 4 M) (liftBy_wellScoped (n := 4) hM) A E4).val
      rw [evalVar_varAt3_four A vr ur i1r ir env,
        evalVar_liftBy_four hM A vr ur i1r ir env, hMv]
      exact (vnNat_mem_iff i m).mpr hi)
    have h6a := (eval_impF_iff_any (E := rankMem) A E4).mp h6
    have h7 := h6a (by
      apply (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 4)
        (inp := varAt 3) (out := varAt 2)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) A E4).mpr
      rw [evalVar_varAt3_four A vr ur i1r ir env,
        evalVar_varAt2_four A vr ur i1r ir env]
      exact vnNat_succ i)
    have h7a := (eval_impF_iff_any (E := rankMem) A E4).mp h7
    have h8 := h7a (by
      apply (eval_hasPairAt_rankMem_iff' (d := d + 4)
        (pd := varAt 3) (e := varAt 1) (T := liftBy 4 G)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 4) hG) A E4).mpr
      rw [evalVar_varAt3_four A vr ur i1r ir env,
        evalVar_varAt1_four A vr ur i1r ir env,
        evalVar_liftBy_four hG A vr ur i1r ir env]
      exact hpu)
    have h8a := (eval_impF_iff_any (E := rankMem) A E4).mp h8
    have h9 := h8a (by
      apply (eval_hasPairAt_rankMem_iff' (d := d + 4)
        (pd := varAt 2) (e := varAt 0) (T := liftBy 4 G)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 4) hG) A E4).mpr
      rw [evalVar_varAt2_four A vr ur i1r ir env,
        evalVar_varAt0_four A vr ur i1r ir env,
        evalVar_liftBy_four hG A vr ur i1r ir env]
      exact hpv)
    have hres := (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 4)
      (inp := varAt 1) (out := varAt 0)
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) A E4).mp h9
    rw [evalVar_varAt1_four A vr ur i1r ir env,
      evalVar_varAt0_four A vr ur i1r ir env] at hres
    exact hres
  · intro hstep
    apply (eval_allF_iff_any (E := rankMem) A env).mpr
    intro ir
    apply (eval_allF_iff_any (E := rankMem) A (pushEnv ir env)).mpr
    intro i1r
    apply (eval_allF_iff_any (E := rankMem) A
      (pushEnv i1r (pushEnv ir env))).mpr
    intro ur
    apply (eval_allF_iff_any (E := rankMem) A
      (pushEnv ur (pushEnv i1r (pushEnv ir env)))).mpr
    intro vr
    let E4 : Fin (d + 4) → RankModel δ :=
      pushEnv vr (pushEnv ur (pushEnv i1r (pushEnv ir env)))
    apply (eval_impF_iff_any (E := rankMem) A E4).mpr
    intro hdom
    apply (eval_impF_iff_any (E := rankMem) A E4).mpr
    intro hsucc1
    apply (eval_impF_iff_any (E := rankMem) A E4).mpr
    intro hp1
    apply (eval_impF_iff_any (E := rankMem) A E4).mpr
    intro hp2
    have hdom' := hdom
    simp only [Eval] at hdom'
    change (EvalVar (varAt 3) (varAt_wellScoped (d := d + 4) (by omega)) A E4).val ∈
      (EvalVar (liftBy 4 M) (liftBy_wellScoped (n := 4) hM) A E4).val at hdom'
    rw [evalVar_varAt3_four A vr ur i1r ir env,
      evalVar_liftBy_four hM A vr ur i1r ir env, hMv] at hdom'
    rcases (mem_vnNat_iff.mp hdom') with ⟨i, hi, hival⟩
    have hsucc' := (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 4)
      (inp := varAt 3) (out := varAt 2)
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) A E4).mp hsucc1
    rw [evalVar_varAt3_four A vr ur i1r ir env,
      evalVar_varAt2_four A vr ur i1r ir env, hival] at hsucc'
    have hi1val : i1r.val = vnNat.{u} (i + 1) := by
      rw [hsucc', ← vnNat_succ i]
    have hp1' := (eval_hasPairAt_rankMem_iff' (d := d + 4)
      (pd := varAt 3) (e := varAt 1) (T := liftBy 4 G)
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
      (liftBy_wellScoped (n := 4) hG) A E4).mp hp1
    rw [evalVar_varAt3_four A vr ur i1r ir env,
      evalVar_varAt1_four A vr ur i1r ir env,
      evalVar_liftBy_four hG A vr ur i1r ir env, hival] at hp1'
    have hp2' := (eval_hasPairAt_rankMem_iff' (d := d + 4)
      (pd := varAt 2) (e := varAt 0) (T := liftBy 4 G)
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
      (liftBy_wellScoped (n := 4) hG) A E4).mp hp2
    rw [evalVar_varAt2_four A vr ur i1r ir env,
      evalVar_varAt0_four A vr ur i1r ir env,
      evalVar_liftBy_four hG A vr ur i1r ir env, hi1val] at hp2'
    have hval := hstep i hi ur.val vr.val hp1' hp2'
    apply (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 4)
      (inp := varAt 1) (out := varAt 0)
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) A E4).mpr
    rw [evalVar_varAt1_four A vr ur i1r ir env,
      evalVar_varAt0_four A vr ur i1r ir env]
    exact hval

private theorem eval_isGammaPlusGraphAt_rankMem_iff_core {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {m : ℕ}
    (hδ4 : γ + (m : Ordinal.{u}) + 4 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0) {d : ℕ} {M G : Var}
    (hM : WellScopedVar d M = true) (hG : WellScopedVar d G = true)
    {h : WellScoped d (isGammaPlusGraphAt M G) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hMv : (EvalVar M hM A env).val = vnNat.{u} m) :
    Eval rankMem (isGammaPlusGraphAt M G) h A env ↔
      (EvalVar G hG A env).val = gammaPlusGraph γ m := by
  classical
  have hproof : h = isGammaPlusGraphAt_wellScoped hM hG := Subsingleton.elim _ _
  rw [hproof]; unfold isGammaPlusGraphAt; simp only [Eval]
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hγδ : γ < δ := by
    have hlt : γ < γ + (m : Ordinal.{u}) + 4 := by
      rw [add_assoc]
      have hpos : (0 : Ordinal.{u}) < (m : Ordinal.{u}) + 4 := by
        have hnat : (0 : ℕ) < m + 4 := by omega
        have hcast : ((m + 4 : ℕ) : Ordinal.{u}) = (m : Ordinal.{u}) + 4 := by
          simp [Nat.cast_add]
        rw [← hcast]
        exact Nat.cast_lt.mpr hnat
      exact lt_add_of_pos_right γ hpos
    exact hlt.trans_le hδ4
  constructor
  · rintro ⟨hFin, m1, hsuccM, hcleanE, hfuncE, hzeroE, hsuccE⟩
    have hm1val : m1.val = vnNat.{u} (m + 1) := by
      have hs := (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 1)
        (inp := liftVar M) (out := .b .z) (liftVar_wellScoped hM)
        (var_zero_ws d) A (pushEnv m1 env)).mp hsuccM
      rw [evalVar_liftVar (v := M) hM A m1 env,
        evalVar_bound_zero', hMv] at hs
      exact hs.trans (vnNat_succ m).symm
    have hclean := (eval_isGammaPlusCleanAt_rankMem_iff' (h :=
      isGammaPlusCleanAt_wellScoped (liftVar_wellScoped hM) (liftVar_wellScoped hG))
      (liftVar_wellScoped hM) (liftVar_wellScoped hG) A (pushEnv m1 env)
      (by simpa only [liftVar_eval_lower] using hMv)).mp hcleanE
    have hfunc := (eval_isGammaPlusFuncAt_rankMem_iff' (h :=
      isGammaPlusFuncAt_wellScoped (liftVar_wellScoped hM) (liftVar_wellScoped hG))
      (liftVar_wellScoped hM) (liftVar_wellScoped hG) A (pushEnv m1 env)
      (by simpa only [liftVar_eval_lower] using hMv)).mp hfuncE
    have hzero := (eval_isGammaPlusZeroAt_rankMem_iff' (γ := γ) (δ := δ)
      hlim hγδ hδω (liftVar_wellScoped hG) A (pushEnv m1 env)).mp hzeroE
    have hsucc := (eval_isGammaPlusSuccAt_rankMem_iff' (h :=
      isGammaPlusSuccAt_wellScoped (liftVar_wellScoped hM) (liftVar_wellScoped hG))
      (liftVar_wellScoped hM) (liftVar_wellScoped hG) A (pushEnv m1 env)
      (by simpa only [liftVar_eval_lower] using hMv)).mp hsuccE
    have hclean' : ∀ p : ZFSet.{u}, p ∈ (EvalVar G hG A env).val →
        ∃ i ≤ m, ∃ α : Ordinal.{u},
          p = ZFSet.pair (vnNat.{u} i) α.toZFSet := by
      simpa only [evalVar_liftVar (v := G) hG A m1 env] using hclean
    have hfunc' : ∀ i ≤ m, ∃ v : ZFSet.{u},
        ZFSet.pair (vnNat.{u} i) v ∈ (EvalVar G hG A env).val ∧
        ∀ v' : ZFSet.{u},
          ZFSet.pair (vnNat.{u} i) v' ∈ (EvalVar G hG A env).val → v' = v := by
      simpa only [evalVar_liftVar (v := G) hG A m1 env] using hfunc
    have hzero' : ZFSet.pair (vnNat.{u} 0) γ.toZFSet ∈ (EvalVar G hG A env).val := by
      simpa only [evalVar_liftVar (v := G) hG A m1 env] using hzero
    have hsucc' : ∀ i < m, ∀ u v : ZFSet.{u},
        ZFSet.pair (vnNat.{u} i) u ∈ (EvalVar G hG A env).val →
        ZFSet.pair (vnNat.{u} (i + 1)) v ∈ (EvalVar G hG A env).val →
        v = u ∪ {u} := by
      simpa only [evalVar_liftVar (v := G) hG A m1 env] using hsucc
    have hvalpair : ∀ i ≤ m,
        ZFSet.pair (vnNat.{u} i) ((γ + (i : Ordinal.{u})).toZFSet) ∈
          (EvalVar G hG A env).val := by
      intro i
      induction i with
      | zero =>
          intro _
          simpa only [Nat.cast_zero, add_zero] using hzero'
      | succ i ih =>
          intro hi
          have him : i < m := Nat.lt_of_succ_le hi
          have hprev := ih (le_of_lt him)
          rcases hfunc' (i + 1) hi with ⟨v, hvpair, hvuniq⟩
          have hstep := hsucc' i him ((γ + (i : Ordinal.{u})).toZFSet) v hprev hvpair
          have hvval : v = (γ + ((i + 1 : ℕ) : Ordinal.{u})).toZFSet := by
            rw [hstep, Nat.cast_add_one, ← add_assoc, Ordinal.toZFSet_add_one]
            rw [ZFSet.insert_eq]
            apply ZFSet.ext
            intro z
            simp only [ZFSet.mem_union, ZFSet.mem_singleton]
            tauto
          rw [hvval] at hvpair
          exact hvpair
    apply ZFSet.ext; intro p
    constructor
    · intro hp
      rcases hclean' p hp with ⟨i, hi, α, hpv⟩
      rcases hfunc' i hi with ⟨v, hvpair, hvuniq⟩
      have hv0 : v = (γ + (i : Ordinal.{u})).toZFSet := (hvuniq _ (hvalpair i hi)).symm
      have hαv : α.toZFSet = v := by
        apply hvuniq α.toZFSet
        simpa only [hpv] using hp
      have hαeq : α = γ + (i : Ordinal.{u}) :=
        Ordinal.toZFSet_injective (hαv.trans hv0)
      rw [mem_gammaPlusGraph_iff]
      exact ⟨i, hi, by rw [hpv, hαeq]⟩
    · intro hp
      rcases mem_gammaPlusGraph_iff.mp hp with ⟨i, hi, hpv⟩
      rw [hpv]
      exact hvalpair i hi
  · intro hGval
    have hm1δ : ((m + 1 : ℕ) : Ordinal.{u}) < δ := by
      have hfin : ((m + 1 : ℕ) : Ordinal.{u}) < Ordinal.omega0 :=
        Ordinal.natCast_lt_omega0 (m + 1)
      exact (hfin.trans_le hγ).trans hγδ
    have hm1V : vnNat.{u} (m + 1) ∈ ZFSet.vonNeumann δ := by
      rw [ZFSet.mem_vonNeumann, rank_vnNat]
      exact hm1δ
    let m1 : RankModel δ := ⟨vnNat.{u} (m + 1), hm1V⟩
    have hFin : Eval rankMem (isFiniteOrdAt M) (isFiniteOrdAt_wellScoped hM) A env :=
      (eval_isFiniteOrdAt_rankMem_iff hM A env).mpr ⟨m, hMv⟩
    have hsuccM : Eval rankMem (succAt (liftVar M) (.b .z))
        (succAt_wellScoped (liftVar_wellScoped hM) (var_zero_ws d)) A
        (pushEnv m1 env) := by
      apply (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 1)
        (inp := liftVar M) (out := .b .z) (liftVar_wellScoped hM)
        (var_zero_ws d) A (pushEnv m1 env)).mpr
      rw [evalVar_liftVar (v := M) hM A m1 env, evalVar_bound_zero', hMv]
      exact vnNat_succ m
    have hcleanProp : ∀ p : ZFSet.{u}, p ∈ (EvalVar G hG A env).val →
        ∃ i ≤ m, ∃ α : Ordinal.{u},
          p = ZFSet.pair (vnNat.{u} i) α.toZFSet := by
      intro p hp
      rcases mem_gammaPlusGraph_iff.mp (by rwa [hGval] at hp) with ⟨i, hi, hpv⟩
      exact ⟨i, hi, γ + (i : Ordinal.{u}), hpv⟩
    have hfuncProp : ∀ i ≤ m, ∃ v : ZFSet.{u},
        ZFSet.pair (vnNat.{u} i) v ∈ (EvalVar G hG A env).val ∧
        ∀ v' : ZFSet.{u},
          ZFSet.pair (vnNat.{u} i) v' ∈ (EvalVar G hG A env).val → v' = v := by
      intro i hi
      refine ⟨(γ + (i : Ordinal.{u})).toZFSet, ?_, ?_⟩
      · rw [hGval]
        exact mem_gammaPlusGraph_iff.mpr ⟨i, hi, rfl⟩
      · intro v' hv'
        rw [hGval] at hv'
        rcases mem_gammaPlusGraph_iff.mp hv' with ⟨j, hj, hpairj⟩
        have hij : i = j := vnNat_injective (ZFSet.pair_inj.mp hpairj).1
        subst hij
        exact (ZFSet.pair_inj.mp hpairj).2
    have hzeroProp : ZFSet.pair (vnNat.{u} 0) γ.toZFSet ∈
        (EvalVar G hG A env).val := by
      rw [hGval]
      exact mem_gammaPlusGraph_iff.mpr ⟨0, Nat.zero_le m, by simp⟩
    have hsuccProp : ∀ i < m, ∀ u v : ZFSet.{u},
        ZFSet.pair (vnNat.{u} i) u ∈ (EvalVar G hG A env).val →
        ZFSet.pair (vnNat.{u} (i + 1)) v ∈ (EvalVar G hG A env).val →
        v = u ∪ {u} := by
      intro i hi u v hpu hpv
      rw [hGval] at hpu hpv
      rcases mem_gammaPlusGraph_iff.mp hpu with ⟨a, ha, hpua⟩
      rcases mem_gammaPlusGraph_iff.mp hpv with ⟨b, hb, hpvb⟩
      have hai : a = i := vnNat_injective (ZFSet.pair_inj.mp hpua).1.symm
      have hbi : b = i + 1 := vnNat_injective (ZFSet.pair_inj.mp hpvb).1.symm
      have hu : u = (γ + (i : Ordinal.{u})).toZFSet := by
        have h := (ZFSet.pair_inj.mp hpua).2
        rwa [hai] at h
      have hv : v = (γ + ((i + 1 : ℕ) : Ordinal.{u})).toZFSet := by
        have h := (ZFSet.pair_inj.mp hpvb).2
        rwa [hbi] at h
      rw [hu, hv, Nat.cast_add_one, ← add_assoc, Ordinal.toZFSet_add_one]
      rw [ZFSet.insert_eq]
      apply ZFSet.ext
      intro z
      simp only [ZFSet.mem_union, ZFSet.mem_singleton]
      tauto
    have hcleanE : Eval rankMem (isGammaPlusCleanAt (liftVar M) (liftVar G))
        (isGammaPlusCleanAt_wellScoped (liftVar_wellScoped hM) (liftVar_wellScoped hG))
        A (pushEnv m1 env) := by
      apply (eval_isGammaPlusCleanAt_rankMem_iff' (h :=
        isGammaPlusCleanAt_wellScoped (liftVar_wellScoped hM) (liftVar_wellScoped hG))
        (liftVar_wellScoped hM) (liftVar_wellScoped hG) A (pushEnv m1 env)
        (by simpa only [liftVar_eval_lower] using hMv)).mpr
      simpa only [evalVar_liftVar (v := G) hG A m1 env] using hcleanProp
    have hfuncE : Eval rankMem (isGammaPlusFuncAt (liftVar M) (liftVar G))
        (isGammaPlusFuncAt_wellScoped (liftVar_wellScoped hM) (liftVar_wellScoped hG))
        A (pushEnv m1 env) := by
      apply (eval_isGammaPlusFuncAt_rankMem_iff' (h :=
        isGammaPlusFuncAt_wellScoped (liftVar_wellScoped hM) (liftVar_wellScoped hG))
        (liftVar_wellScoped hM) (liftVar_wellScoped hG) A (pushEnv m1 env)
        (by simpa only [liftVar_eval_lower] using hMv)).mpr
      simpa only [evalVar_liftVar (v := G) hG A m1 env] using hfuncProp
    have hzeroE : Eval rankMem (isGammaPlusZeroAt (liftVar G))
        (isGammaPlusZeroAt_wellScoped (liftVar_wellScoped hG)) A
        (pushEnv m1 env) := by
      apply (eval_isGammaPlusZeroAt_rankMem_iff' (γ := γ) (δ := δ)
        hlim hγδ hδω (liftVar_wellScoped hG) A (pushEnv m1 env)).mpr
      simpa only [evalVar_liftVar (v := G) hG A m1 env] using hzeroProp
    have hsuccE : Eval rankMem (isGammaPlusSuccAt (liftVar M) (liftVar G))
        (isGammaPlusSuccAt_wellScoped (liftVar_wellScoped hM) (liftVar_wellScoped hG))
        A (pushEnv m1 env) := by
      apply (eval_isGammaPlusSuccAt_rankMem_iff' (h :=
        isGammaPlusSuccAt_wellScoped (liftVar_wellScoped hM) (liftVar_wellScoped hG))
        (liftVar_wellScoped hM) (liftVar_wellScoped hG) A (pushEnv m1 env)
        (by simpa only [liftVar_eval_lower] using hMv)).mpr
      simpa only [evalVar_liftVar (v := G) hG A m1 env] using hsuccProp
    exact ⟨hFin, m1, hsuccM, hcleanE, hfuncE, hzeroE, hsuccE⟩

/-- Exact rank-model semantics of the finite-shift graph formula. -/
theorem eval_isGammaPlusGraphAt_rankMem_iff {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {m : ℕ}
    (hδ4 : γ + (m : Ordinal.{u}) + 4 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0) {d : ℕ} {M G : Var}
    (hM : WellScopedVar d M = true) (hG : WellScopedVar d G = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hMv : (EvalVar M hM A env).val = vnNat.{u} m) :
    Eval rankMem (isGammaPlusGraphAt M G) (isGammaPlusGraphAt_wellScoped hM hG) A env ↔
      (EvalVar G hG A env).val = gammaPlusGraph γ m :=
  eval_isGammaPlusGraphAt_rankMem_iff_core hlim hδ4 hδω hM hG
    (h := isGammaPlusGraphAt_wellScoped hM hG) A env hMv

/-- Exact rank-model semantics of the finite-shift ordinal predicate. -/
theorem eval_isGammaPlusAt_rankMem_iff {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {m : ℕ}
    (hδ4 : γ + (m : Ordinal.{u}) + 4 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0) {d : ℕ} {M Avar : Var}
    (hM : WellScopedVar d M = true) (hA : WellScopedVar d Avar = true)
    (Amodel : RankModel δ) (env : Fin d → RankModel δ)
    (hMv : (EvalVar M hM Amodel env).val = vnNat.{u} m) :
    Eval rankMem (isGammaPlusAt M Avar) (isGammaPlusAt_wellScoped hM hA) Amodel env ↔
      (EvalVar Avar hA Amodel env).val = (γ + (m : Ordinal.{u})).toZFSet := by
  classical
  unfold isGammaPlusAt
  constructor
  · intro hE
    have hE' := hE
    simp only [Eval] at hE'
    rcases hE' with ⟨G, hGraph, hPair⟩
    let E1 : Fin (d + 1) → RankModel δ := pushEnv G env
    have hMlift : (EvalVar (liftVar M) (liftVar_wellScoped hM) Amodel E1).val =
        vnNat.{u} m := by
      rw [evalVar_liftVar (v := M) hM Amodel G env]
      exact hMv
    have hGraph' := (eval_isGammaPlusGraphAt_rankMem_iff_core hlim hδ4 hδω
      (liftVar_wellScoped hM) (var_zero_ws d)
      (h := isGammaPlusGraphAt_wellScoped (liftVar_wellScoped hM) (var_zero_ws d))
      Amodel E1 hMlift).mp hGraph
    have hGraphVal : G.val = gammaPlusGraph γ m := by
      simpa only [E1, evalVar_bound_zero'] using hGraph'
    have hp := (eval_hasPairAt_rankMem_iff' (d := d + 1)
      (pd := liftVar M) (e := liftVar Avar) (T := .b .z)
      (liftVar_wellScoped hM) (liftVar_wellScoped hA) (var_zero_ws d)
      Amodel E1).mp hPair
    rw [evalVar_liftVar (v := M) hM Amodel G env,
      evalVar_liftVar (v := Avar) hA Amodel G env, evalVar_bound_zero',
      hMv, hGraphVal] at hp
    rcases mem_gammaPlusGraph_iff.mp hp with ⟨i, hi, hpair⟩
    have him : m = i := vnNat_injective (ZFSet.pair_inj.mp hpair).1
    have hval := (ZFSet.pair_inj.mp hpair).2
    rw [← him] at hval
    exact hval
  · intro hAeq
    have hGmem : gammaPlusGraph γ m ∈ ZFSet.vonNeumann δ :=
      ZFSet.vonNeumann_subset_of_le hδ4 (gammaPlusGraph_mem_vonNeumann γ m)
    let Gr : RankModel δ := ⟨gammaPlusGraph γ m, hGmem⟩
    refine ⟨Gr, ?_, ?_⟩
    · have hMlift : (EvalVar (liftVar M) (liftVar_wellScoped hM) Amodel
          (pushEnv Gr env)).val = vnNat.{u} m := by
        rw [evalVar_liftVar (v := M) hM Amodel Gr env]
        exact hMv
      apply (eval_isGammaPlusGraphAt_rankMem_iff_core hlim hδ4 hδω
        (liftVar_wellScoped hM) (var_zero_ws d)
        (h := isGammaPlusGraphAt_wellScoped (liftVar_wellScoped hM) (var_zero_ws d))
        Amodel (pushEnv Gr env) hMlift).mpr
      have hb : EvalVar (.b .z) (var_zero_ws d) (d := d + 1) Amodel (pushEnv Gr env) = Gr :=
        evalVar_bound_zero' (M := RankModel δ) (d := d) Amodel Gr env (hv := var_zero_ws d)
      simpa only [Gr] using congrArg Subtype.val hb
    · apply (eval_hasPairAt_rankMem_iff' (d := d + 1)
        (pd := liftVar M) (e := liftVar Avar) (T := .b .z)
        (liftVar_wellScoped hM) (liftVar_wellScoped hA) (var_zero_ws d)
        Amodel (pushEnv Gr env)).mpr
      rw [evalVar_liftVar (v := M) hM Amodel Gr env,
        evalVar_liftVar (v := Avar) hA Amodel Gr env, evalVar_bound_zero',
        hMv, hAeq]
      exact mem_gammaPlusGraph_iff.mpr ⟨m, le_rfl, rfl⟩

/-- Exact rank-model semantics of the parameter-free rank-level predicate for
finite shifts of a limit ordinal. -/
theorem eval_isVGammaPlusAt_rankMem_iff {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {m : ℕ}
    (hδ4 : γ + (m : Ordinal.{u}) + 4 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0) {d : ℕ} {M V : Var}
    (hM : WellScopedVar d M = true) (hV : WellScopedVar d V = true)
    (Amodel : RankModel δ) (env : Fin d → RankModel δ)
    (hMv : (EvalVar M hM Amodel env).val = vnNat.{u} m) :
    Eval rankMem (isVGammaPlusAt M V) (isVGammaPlusAt_wellScoped hM hV) Amodel env ↔
      (EvalVar V hV Amodel env).val = ZFSet.vonNeumann (γ + (m : Ordinal.{u})) := by
  classical
  unfold isVGammaPlusAt
  constructor
  · intro hE
    have hE' := hE
    simp only [Eval] at hE'
    rcases hE' with ⟨Avar, hA, hVn⟩
    let E1 : Fin (d + 1) → RankModel δ := pushEnv Avar env
    have hMlift : (EvalVar (liftVar M) (liftVar_wellScoped hM) Amodel E1).val =
        vnNat.{u} m := by
      rw [evalVar_liftVar (v := M) hM Amodel Avar env]
      exact hMv
    have hAval := (eval_isGammaPlusAt_rankMem_iff hlim hδ4 hδω
      (liftVar_wellScoped hM) (var_zero_ws d) Amodel E1 hMlift).mp hA
    have hAeq : (EvalVar (.b .z) (var_zero_ws d) Amodel E1).val =
        (γ + (m : Ordinal.{u})).toZFSet := by
      exact hAval
    have hδ4' : (γ + (m : Ordinal.{u})) + 4 ≤ δ := by
      simpa only [add_assoc] using hδ4
    have hVval := (eval_isVonNeumannAt_rankMem_iff hδ4'
      (var_zero_ws d) (liftVar_wellScoped hV) Amodel E1 hAeq).mp hVn
    simpa only [E1, evalVar_liftVar (v := V) hV Amodel Avar env] using hVval
  · intro hVeq
    have hAδ : (γ + (m : Ordinal.{u})) + 4 ≤ δ := by
      simpa only [add_assoc] using hδ4
    have hAless : γ + (m : Ordinal.{u}) < δ :=
      (ordinal_lt_add_four (γ + (m : Ordinal.{u}))).trans_le hAδ
    have hAin : (γ + (m : Ordinal.{u})).toZFSet ∈ ZFSet.vonNeumann δ := by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact hAless
    let Ar : RankModel δ := ⟨(γ + (m : Ordinal.{u})).toZFSet, hAin⟩
    refine ⟨Ar, ?_, ?_⟩
    · have hMlift : (EvalVar (liftVar M) (liftVar_wellScoped hM) Amodel
          (pushEnv Ar env)).val = vnNat.{u} m := by
        rw [evalVar_liftVar (v := M) hM Amodel Ar env]
        exact hMv
      apply (eval_isGammaPlusAt_rankMem_iff hlim hδ4 hδω
        (liftVar_wellScoped hM) (var_zero_ws d) Amodel (pushEnv Ar env)
        hMlift).mpr
      have hb : EvalVar (.b .z) (var_zero_ws d) (d := d + 1) Amodel (pushEnv Ar env) = Ar :=
        evalVar_bound_zero' (M := RankModel δ) (d := d) Amodel Ar env (hv := var_zero_ws d)
      simpa only [Ar] using congrArg Subtype.val hb
    · have hb : EvalVar (.b .z) (var_zero_ws d) (d := d + 1) Amodel (pushEnv Ar env) = Ar :=
        evalVar_bound_zero' (M := RankModel δ) (d := d) Amodel Ar env (hv := var_zero_ws d)
      have hAeq : (EvalVar (.b .z) (var_zero_ws d) (d := d + 1) Amodel
          (pushEnv Ar env)).val = (γ + (m : Ordinal.{u})).toZFSet := by
        simpa only [Ar] using congrArg Subtype.val hb
      apply (eval_isVonNeumannAt_rankMem_iff hAδ (var_zero_ws d)
        (liftVar_wellScoped hV) Amodel (pushEnv Ar env) hAeq).mpr
      simpa only [evalVar_liftVar (v := V) hV Amodel Ar env] using hVeq

/-! ## Stage 1 directed regressions -/

theorem omega0_le_of_gamma_shift {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {m : ℕ}
    (hδ4 : γ + (m : Ordinal.{u}) + 4 ≤ δ) : Ordinal.omega0 ≤ δ := by
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hγδ : γ ≤ γ + (m : Ordinal.{u}) + 4 :=
    (le_self_add (a := γ) (b := (m : Ordinal.{u}))).trans
      (le_self_add (a := γ + (m : Ordinal.{u})) (b := (4 : Ordinal.{u})))
  exact hγ.trans (hγδ.trans hδ4)

theorem eval_isGammaPlusAt_locate_shift {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {m : ℕ} (_hm : m ≤ 2)
    (hδ4 : γ + (m : Ordinal.{u}) + 4 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0) {mR : RankModel δ}
    (hmR : mR.val = vnNat.{u} m) (a : RankModel δ) :
    Eval rankMem (isGammaPlusAt (.b .z) .x)
        (isGammaPlusAt_wellScoped (d := 1) (by decide) (by decide)) a
        (pushEnv mR Fin.elim0) ↔
      a.val = (γ + (m : Ordinal.{u})).toZFSet := by
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hMv : (EvalVar (.b .z) (d := 1) (by decide) a (pushEnv mR Fin.elim0)).val =
      vnNat.{u} m := by
    change mR.val = vnNat.{u} m
    exact hmR
  have h := eval_isGammaPlusAt_rankMem_iff (γ := γ) (δ := δ) hlim (m := m)
    hδ4 hδω (d := 1) (M := .b .z) (Avar := .x) (by decide) (by decide)
    a (pushEnv mR Fin.elim0) hMv
  simpa only [EvalVar] using h

theorem eval_isVGammaPlusAt_locate_shift {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) {m : ℕ} (_hm : m ≤ 2)
    (hδ4 : γ + (m : Ordinal.{u}) + 4 ≤ δ)
    (hδω : δ ≤ γ + Ordinal.omega0) {mR : RankModel δ}
    (hmR : mR.val = vnNat.{u} m) (a : RankModel δ) :
    Eval rankMem (isVGammaPlusAt (.b .z) .x)
        (isVGammaPlusAt_wellScoped (d := 1) (by decide) (by decide)) a
        (pushEnv mR Fin.elim0) ↔
      a.val = ZFSet.vonNeumann (γ + (m : Ordinal.{u})) := by
  have hMv : (EvalVar (.b .z) (d := 1) (by decide) a (pushEnv mR Fin.elim0)).val =
      vnNat.{u} m := by
    change mR.val = vnNat.{u} m
    exact hmR
  have h := eval_isVGammaPlusAt_rankMem_iff (γ := γ) (δ := δ) hlim (m := m)
    hδ4 hδω (d := 1) (M := .b .z) (V := .x) (by decide) (by decide)
    a (pushEnv mR Fin.elim0) hMv
  simpa only [EvalVar] using h

theorem vOmega_isGammaPlusAt_locate {δ : Ordinal.{u}} {m : ℕ} (hm : m ≤ 2)
    (hδ4 : Ordinal.omega0.{u} + (m : Ordinal.{u}) + 4 ≤ δ)
    (hδω : δ ≤ Ordinal.omega0.{u} + Ordinal.omega0.{u})
    (a : RankModel δ) :
    Eval rankMem (isGammaPlusAt (.b .z) .x)
        (isGammaPlusAt_wellScoped (d := 1) (by decide) (by decide)) a
        (pushEnv (⟨vnNat.{u} m, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_gamma_shift Ordinal.isSuccLimit_omega0 hδ4) m⟩)
          Fin.elim0) ↔
      a.val = (Ordinal.omega0.{u} + (m : Ordinal.{u})).toZFSet := by
  apply eval_isGammaPlusAt_locate_shift Ordinal.isSuccLimit_omega0 hm hδ4 hδω
  rfl

theorem vOmegaMulTwo_isGammaPlusAt_locate {δ : Ordinal.{u}} {m : ℕ} (hm : m ≤ 2)
    (hδ4 : Ordinal.omega0.{u} * 2 + (m : Ordinal.{u}) + 4 ≤ δ)
    (hδω : δ ≤ Ordinal.omega0.{u} * 2 + Ordinal.omega0.{u})
    (a : RankModel δ) :
    Eval rankMem (isGammaPlusAt (.b .z) .x)
        (isGammaPlusAt_wellScoped (d := 1) (by decide) (by decide)) a
        (pushEnv (⟨vnNat.{u} m, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_gamma_shift isSuccLimit_omega0_mul_two hδ4) m⟩)
          Fin.elim0) ↔
      a.val = (Ordinal.omega0.{u} * 2 + (m : Ordinal.{u})).toZFSet := by
  apply eval_isGammaPlusAt_locate_shift isSuccLimit_omega0_mul_two hm hδ4 hδω
  rfl

theorem vOmega_isVGammaPlusAt_locate {δ : Ordinal.{u}} {m : ℕ} (hm : m ≤ 2)
    (hδ4 : Ordinal.omega0.{u} + (m : Ordinal.{u}) + 4 ≤ δ)
    (hδω : δ ≤ Ordinal.omega0.{u} + Ordinal.omega0.{u})
    (a : RankModel δ) :
    Eval rankMem (isVGammaPlusAt (.b .z) .x)
        (isVGammaPlusAt_wellScoped (d := 1) (by decide) (by decide)) a
        (pushEnv (⟨vnNat.{u} m, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_gamma_shift Ordinal.isSuccLimit_omega0 hδ4) m⟩)
          Fin.elim0) ↔
      a.val = ZFSet.vonNeumann (Ordinal.omega0.{u} + (m : Ordinal.{u})) := by
  apply eval_isVGammaPlusAt_locate_shift Ordinal.isSuccLimit_omega0 hm hδ4 hδω
  rfl

theorem vOmegaMulTwo_isVGammaPlusAt_locate {δ : Ordinal.{u}} {m : ℕ} (hm : m ≤ 2)
    (hδ4 : Ordinal.omega0.{u} * 2 + (m : Ordinal.{u}) + 4 ≤ δ)
    (hδω : δ ≤ Ordinal.omega0.{u} * 2 + Ordinal.omega0.{u})
    (a : RankModel δ) :
    Eval rankMem (isVGammaPlusAt (.b .z) .x)
        (isVGammaPlusAt_wellScoped (d := 1) (by decide) (by decide)) a
        (pushEnv (⟨vnNat.{u} m, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_gamma_shift isSuccLimit_omega0_mul_two hδ4) m⟩)
          Fin.elim0) ↔
      a.val = ZFSet.vonNeumann (Ordinal.omega0.{u} * 2 + (m : Ordinal.{u})) := by
  apply eval_isVGammaPlusAt_locate_shift isSuccLimit_omega0_mul_two hm hδ4 hδω
  rfl


theorem vOmegaSucc_add_six_dStepAt_zero_one {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    Eval rankMem (dStepAt R_len R_ws (varAt 1) (varAt 0) .x)
        (dStepAt_wellScoped hlen hws (d := 2)
          (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
          (by decide))
        (⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_add_le (le_self_add (a := Ordinal.omega0.{u})
            (b := (1 : Ordinal.{u})) : Ordinal.omega0.{u} ≤
              Ordinal.omega0.{u} + 1) le_rfl) 1⟩ : RankModel
                (Ordinal.omega0.{u} + 1 + 6))
        (pushEnv
          (⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (le_self_add (a := Ordinal.omega0.{u})
              (b := (1 : Ordinal.{u})) : Ordinal.omega0.{u} ≤
                Ordinal.omega0.{u} + 1) le_rfl) 0⟩ : RankModel
                  (Ordinal.omega0.{u} + 1 + 6))
          (pushEnv
            (⟨ZFSet.vonNeumann (Ordinal.omega0.{u} + 1),
              vonNeumann_mem_of_lt (ordinal_lt_add_six _)⟩ : RankModel
                (Ordinal.omega0.{u} + 1 + 6))
            Fin.elim0)) := by
  let β : Ordinal.{u} := Ordinal.omega0.{u} + 1
  let δ : Ordinal.{u} := β + 6
  let M : RankModel δ :=
    ⟨ZFSet.vonNeumann β, vonNeumann_mem_of_lt (ordinal_lt_add_six β)⟩
  let N : RankModel δ :=
    ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
      (omega0_le_of_add_le (le_self_add (a := Ordinal.omega0.{u})
        (b := (1 : Ordinal.{u})) : Ordinal.omega0.{u} ≤ β) le_rfl) 0⟩
  let A0 : RankModel δ :=
    ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
      (omega0_le_of_add_le (le_self_add (a := Ordinal.omega0.{u})
        (b := (1 : Ordinal.{u})) : Ordinal.omega0.{u} ≤ β) le_rfl) 1⟩
  have hβ : Ordinal.omega0.{u} ≤ β := le_self_add
  have hNv : (EvalVar (varAt 0) (varAt_wellScoped (d := 2) (by omega)) A0
      (pushEnv N (pushEnv M Fin.elim0))).val = vnNat.{u} 0 := by
    change N.val = vnNat.{u} 0
    rfl
  have hMβ : (EvalVar (varAt 1) (varAt_wellScoped (d := 2) (by omega)) A0
      (pushEnv N (pushEnv M Fin.elim0))).val = ZFSet.vonNeumann β := by
    change M.val = ZFSet.vonNeumann β
    rfl
  have h := (eval_dStepAt_iff (β := β) (δ := δ) hβ (le_rfl : β + 6 ≤ δ)
    hlen hws hrep_len hrep_ws (d := 2) (M := varAt 1) (N := varAt 0)
    (Out := .x) (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
    (by decide) A0 (pushEnv N (pushEnv M Fin.elim0)) hMβ hNv)
  refine h.mpr ?_
  change (vnNat.{u} 1) = vnNat.{u} (D.{u} β hβ 0)
  rw [D_eq_one_of_lt_three β hβ (by decide : (0 : ℕ) < 3)]

theorem vOmegaSix_dStepAt_alias_x_x_false {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    ¬ Eval rankMem (dStepAt R_len R_ws (varAt 0) .x .x)
        (dStepAt_wellScoped hlen hws (d := 1)
          (varAt_wellScoped (by omega)) (by decide) (by decide))
        (⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
          (le_self_add (a := Ordinal.omega0.{u}) (b := (6 : Ordinal.{u}))) 0⟩ :
            RankModel (Ordinal.omega0.{u} + 6))
        (pushEnv
          (⟨ZFSet.vonNeumann Ordinal.omega0.{u},
            vonNeumann_mem_of_lt (ordinal_lt_add_six Ordinal.omega0.{u})⟩ :
            RankModel (Ordinal.omega0.{u} + 6))
          Fin.elim0) := by
  intro h
  have hMv : (EvalVar (varAt 0) (d := 1) (varAt_wellScoped (by omega))
      (⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
        (le_self_add (a := Ordinal.omega0.{u}) (b := (6 : Ordinal.{u}))) 0⟩ :
          RankModel (Ordinal.omega0.{u} + 6))
      (pushEnv (⟨ZFSet.vonNeumann Ordinal.omega0.{u},
        vonNeumann_mem_of_lt (ordinal_lt_add_six Ordinal.omega0.{u})⟩ :
          RankModel (Ordinal.omega0.{u} + 6)) Fin.elim0)).val =
      ZFSet.vonNeumann Ordinal.omega0.{u} := by
    change ZFSet.vonNeumann Ordinal.omega0.{u} = ZFSet.vonNeumann Ordinal.omega0.{u}
    rfl
  have hNv : (EvalVar .x (d := 1) (by decide)
      (⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
        (le_self_add (a := Ordinal.omega0.{u}) (b := (6 : Ordinal.{u}))) 0⟩ :
          RankModel (Ordinal.omega0.{u} + 6))
      (pushEnv (⟨ZFSet.vonNeumann Ordinal.omega0.{u},
        vonNeumann_mem_of_lt (ordinal_lt_add_six Ordinal.omega0.{u})⟩ :
          RankModel (Ordinal.omega0.{u} + 6)) Fin.elim0)).val = vnNat.{u} 0 := rfl
  have h' := (eval_dStepAt_iff (β := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 6)
    (Ordinal.omega0_le_of_isSuccLimit Ordinal.isSuccLimit_omega0)
    (by rfl : Ordinal.omega0.{u} + 6 ≤ Ordinal.omega0.{u} + 6)
    hlen hws hrep_len hrep_ws (d := 1) (M := varAt 0) (N := .x) (Out := .x)
    (varAt_wellScoped (by omega)) (by decide) (by decide)
    (⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
      (le_self_add (a := Ordinal.omega0.{u}) (b := (6 : Ordinal.{u}))) 0⟩ :
        RankModel (Ordinal.omega0.{u} + 6))
    (pushEnv (⟨ZFSet.vonNeumann Ordinal.omega0.{u},
      vonNeumann_mem_of_lt (ordinal_lt_add_six Ordinal.omega0.{u})⟩ :
        RankModel (Ordinal.omega0.{u} + 6)) Fin.elim0) hMv hNv).mp h
  rw [D_eq_one_of_lt_three Ordinal.omega0.{u}
    (Ordinal.omega0_le_of_isSuccLimit Ordinal.isSuccLimit_omega0)
    (by decide : (0 : ℕ) < 3)] at h'
  exact Nat.zero_ne_one (vnNat_injective h')

theorem zero_lt_omega0_add_one_add_four :
    (0 : Ordinal.{u}) <
      Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}) + 4 := by
  have h0 : (0 : Ordinal.{u}) < Ordinal.omega0.{u} := by
    exact Ordinal.natCast_lt_omega0 (0 : ℕ)
  exact h0.trans_le
    ((le_self_add (a := Ordinal.omega0.{u}) (b := ((1 : ℕ) : Ordinal.{u}))).trans
      (le_self_add (a := Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}))
        (b := ((4 : ℕ) : Ordinal.{u}))))

theorem empty_mem_vonNeumann_omega_add_one_add_four :
    (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann
      (Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}) + 4) := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
  exact zero_lt_omega0_add_one_add_four

theorem vOmega_fake_gammaPlusGraph_false :
    ¬ Eval rankMem (isGammaPlusGraphAt (varAt 0) .x)
        (isGammaPlusGraphAt_wellScoped (d := 1) (by decide) (by decide))
        (⟨∅, empty_mem_vonNeumann_omega_add_one_add_four⟩ :
            RankModel (Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}) + 4))
        (pushEnv
          (⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_gamma_shift (m := 1) Ordinal.isSuccLimit_omega0
              (le_rfl : Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}) + 4 ≤
                Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}) + 4)) 1⟩ :
            RankModel (Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}) + 4))
          Fin.elim0) := by
  intro h
  let Δ : Ordinal.{u} := Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}) + 4
  let A : RankModel Δ :=
    ⟨∅, empty_mem_vonNeumann_omega_add_one_add_four⟩
  let mR : RankModel Δ :=
    ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
      (omega0_le_of_gamma_shift (m := 1) Ordinal.isSuccLimit_omega0
        (le_rfl : Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}) + 4 ≤
          Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}) + 4)) 1⟩
  have hmR : mR.val = vnNat.{u} 1 := rfl
  have hMv : (EvalVar (varAt 0) (d := 1) (by decide) A (pushEnv mR Fin.elim0)).val =
      vnNat.{u} 1 := by
    change mR.val = vnNat.{u} 1
    exact hmR
  have hδω : Ordinal.omega0.{u} + ((1 : ℕ) : Ordinal.{u}) + 4 ≤
      Ordinal.omega0.{u} + Ordinal.omega0.{u} := by
    rw [add_assoc]
    apply add_le_add (le_rfl : Ordinal.omega0.{u} ≤ Ordinal.omega0.{u})
    have hlt : ((1 : ℕ) : Ordinal.{u}) + 4 < Ordinal.omega0.{u} := by
      have hcast : ((5 : ℕ) : Ordinal.{u}) = ((1 : ℕ) : Ordinal.{u}) + 4 := by
        rw [show ((1 : ℕ) : Ordinal.{u}) + 4 =
            ((1 : ℕ) : Ordinal.{u}) + ((4 : ℕ) : Ordinal.{u}) by rfl]
        rw [← Nat.cast_add]
      rw [← hcast]
      exact Ordinal.natCast_lt_omega0 (5 : ℕ)
    exact le_of_lt hlt
  have hv := (eval_isGammaPlusGraphAt_rankMem_iff (γ := Ordinal.omega0.{u})
    (δ := Δ) Ordinal.isSuccLimit_omega0 (m := 1) (by rfl) hδω (d := 1)
    (M := varAt 0) (G := .x) (by decide) (by decide) A (pushEnv mR Fin.elim0) hMv).mp h
  have hvA : A.val = gammaPlusGraph Ordinal.omega0.{u} 1 := by
    simpa only [EvalVar] using hv
  have hmem : ZFSet.pair (vnNat.{u} 0) (Ordinal.omega0.{u}).toZFSet ∈ A.val := by
    rw [hvA]
    exact mem_gammaPlusGraph_iff.mpr ⟨0, Nat.zero_le 1, by simp⟩
  rw [show A.val = ∅ from rfl] at hmem
  exact ZFSet.notMem_empty _ hmem

theorem vOmega_does_not_contain_gammaPlusSucc :
    ¬ ∃ M : RankModel Ordinal.omega0.{u},
      M.val = ZFSet.vonNeumann (Ordinal.omega0.{u} + 1) := by
  rintro ⟨M, hM⟩
  have hlt : ZFSet.rank (ZFSet.vonNeumann (Ordinal.omega0.{u} + 1)) <
      Ordinal.omega0.{u} := by
    rw [← hM]
    exact ZFSet.mem_vonNeumann.mp M.property
  rw [ZFSet.rank_vonNeumann] at hlt
  exact not_lt_of_ge (le_self_add (a := Ordinal.omega0.{u})
    (b := (1 : Ordinal.{u}))) hlt


/-! ## Axiom audit -/

#print axioms gammaPlusPair_rank_lt
#print axioms gammaPlusGraph
#print axioms mem_gammaPlusGraph_iff
#print axioms gammaPlusGraph_rank_le
#print axioms gammaPlusGraph_mem_vonNeumann
#print axioms isGammaPlusCleanAt
#print axioms isGammaPlusCleanAt_wellScoped
#print axioms isGammaPlusFuncAt
#print axioms isGammaPlusFuncAt_wellScoped
#print axioms isGammaPlusZeroAt
#print axioms isGammaPlusZeroAt_wellScoped
#print axioms isGammaPlusSuccAt
#print axioms isGammaPlusSuccAt_wellScoped
#print axioms isGammaPlusGraphAt
#print axioms isGammaPlusGraphAt_wellScoped
#print axioms isGammaPlusAt
#print axioms isGammaPlusAt_wellScoped
#print axioms isVGammaPlusAt
#print axioms isVGammaPlusAt_wellScoped
#print axioms eval_namesInAt_beta_iff
#print axioms eval_inPaddedCandAt_beta_iff
#print axioms eval_isMaxPaddedAt_beta_iff
#print axioms dStepAt
#print axioms dStepAt_wellScoped
#print axioms eval_dStepAt_iff
#print axioms eval_isGammaPlusGraphAt_rankMem_iff
#print axioms eval_isGammaPlusAt_rankMem_iff
#print axioms eval_isVGammaPlusAt_rankMem_iff
#print axioms omega0_le_of_gamma_shift
#print axioms eval_isGammaPlusAt_locate_shift
#print axioms eval_isVGammaPlusAt_locate_shift
#print axioms vOmega_isGammaPlusAt_locate
#print axioms vOmegaMulTwo_isGammaPlusAt_locate
#print axioms vOmega_isVGammaPlusAt_locate
#print axioms vOmegaMulTwo_isVGammaPlusAt_locate
#print axioms vOmegaSucc_add_six_dStepAt_zero_one
#print axioms vOmegaSix_dStepAt_alias_x_x_false
#print axioms zero_lt_omega0_add_one_add_four
#print axioms empty_mem_vonNeumann_omega_add_one_add_four
#print axioms vOmega_fake_gammaPlusGraph_false
#print axioms vOmega_does_not_contain_gammaPlusSucc

end Kether
