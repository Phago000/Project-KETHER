/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.RankLocate
public import Kether.FiniteReflection

/-!
# Omega separation at the least reflection ordinal

This file develops the finite reflection sentence whose truth at `V_{λ + ω}`
characterizes `TI λ`, and derives separation of the least reflection level.
-/

@[expose] public section

namespace Kether

universe u

open FirstOrder

/-! ## A. Ordinal reduction and rank-environment lifting -/

theorem add_omega0_eq_of_lt_omega0 {α : Ordinal.{u}}
    (hα : α < Ordinal.omega0) : α + Ordinal.omega0 = Ordinal.omega0 := by
  rcases Ordinal.lt_omega0.mp hα with ⟨n, rfl⟩
  exact Ordinal.natCast_add_omega0 n

theorem exists_maxLimit_add_omega0 {α : Ordinal.{u}}
    (hα : Ordinal.omega0 ≤ α) :
    ∃ lam : Ordinal.{u}, Order.IsSuccLimit lam ∧ lam ≤ α ∧
      α + Ordinal.omega0 = lam + Ordinal.omega0 := by
  let q : Ordinal.{u} := α / Ordinal.omega0
  let r : Ordinal.{u} := α % Ordinal.omega0
  let lam : Ordinal.{u} := Ordinal.omega0 * q
  have hdiv : lam + r = α := Ordinal.div_add_mod α Ordinal.omega0
  have hr : r < Ordinal.omega0 := Ordinal.mod_lt α Ordinal.omega0_ne_zero
  have hq : 0 < q := by
    by_contra h
    have hq0 : q = 0 := le_antisymm (le_of_not_gt h) (by simp)
    have hrα : r = α := by simpa [lam, q, hq0] using hdiv
    exact (not_lt_of_ge (hrα ▸ hα)) hr
  refine ⟨lam, Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hq, ?_, ?_⟩
  · rw [← hdiv]
    exact le_add_of_nonneg_right (by simp)
  · calc
      α + Ordinal.omega0 = (lam + r) + Ordinal.omega0 := by rw [hdiv]
      _ = lam + (r + Ordinal.omega0) := add_assoc _ _ _
      _ = lam + Ordinal.omega0 := by rw [add_omega0_eq_of_lt_omega0 hr]

def liftRankEnv {η δ : Ordinal.{u}} (hηδ : η ≤ δ) {n : ℕ}
    (env : Fin n → RankModel η) : Fin n → RankModel δ :=
  fun i => ⟨(env i).val, ZFSet.vonNeumann_subset_of_le hηδ (env i).property⟩

private theorem snoc_fin0_0 {α : Type*} (x : α) :
    (Fin.snoc (α := fun _ => α) (Fin.elim0 : Fin 0 → α) x) 0 = x := by
  rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]

private theorem snoc_fin1_0 {α : Type*} (e : Fin 1 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := rfl

private theorem snoc_fin1_1 {α : Type*} (e : Fin 1 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = x := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]

private theorem snoc_fin2_0 {α : Type*} (e : Fin 2 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := rfl

private theorem snoc_fin2_1 {α : Type*} (e : Fin 2 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = e 1 := by
  rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin2_2 {α : Type*} (e : Fin 2 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 2 = x := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]

private theorem snoc_fin3_0 {α : Type*} (e : Fin 3 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := rfl

private theorem snoc_fin3_1 {α : Type*} (e : Fin 3 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = e 1 := by
  rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin3_2 {α : Type*} (e : Fin 3 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 2 = e 2 := by
  rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin3_3 {α : Type*} (e : Fin 3 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 3 = x := by
  rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]

private theorem snoc_fin4_0 {α : Type*} (e : Fin 4 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := rfl

private theorem snoc_fin4_1 {α : Type*} (e : Fin 4 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = e 1 := by
  rw [show (1 : Fin 5) = (1 : Fin 4).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin4_2 {α : Type*} (e : Fin 4 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 2 = e 2 := by
  rw [show (2 : Fin 5) = (2 : Fin 4).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin4_3 {α : Type*} (e : Fin 4 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 3 = e 3 := by
  rw [show (3 : Fin 5) = (3 : Fin 4).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin4_4 {α : Type*} (e : Fin 4 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 4 = x := by
  rw [show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]

private theorem snoc_fin5_0 {α : Type*} (e : Fin 5 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := rfl

private theorem snoc_fin5_1 {α : Type*} (e : Fin 5 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = e 1 := by
  rw [show (1 : Fin 6) = (1 : Fin 5).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin5_2 {α : Type*} (e : Fin 5 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 2 = e 2 := by
  rw [show (2 : Fin 6) = (2 : Fin 5).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin5_3 {α : Type*} (e : Fin 5 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 3 = e 3 := by
  rw [show (3 : Fin 6) = (3 : Fin 5).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin5_4 {α : Type*} (e : Fin 5 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 4 = e 4 := by
  rw [show (4 : Fin 6) = (4 : Fin 5).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin5_5 {α : Type*} (e : Fin 5 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 5 = x := by
  rw [show (5 : Fin 6) = Fin.last 5 from rfl, Fin.snoc_last]

/-! ## B. Translation from reflection formulas to open formulas -/

def isTopPrevF (v : Var) : Formula :=
  allF (allF (impF (.m (.b .z) (.b (.s .z)))
    (.m (.b .z) (liftVar (liftVar v)))))

private theorem m_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp [WellScoped, hu, hv]

theorem isTopPrevF_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (isTopPrevF v) = true := by
  simp only [isTopPrevF]
  apply allF_wellScoped
  apply allF_wellScoped
  apply impF_wellScoped
  · apply m_ws
    · simp [WellScopedVar, Index.toNat]
    · simp [WellScopedVar, Index.toNat]
  · apply m_ws
    · simp [WellScopedVar, Index.toNat]
    · exact liftVar_wellScoped (liftVar_wellScoped hv)

private theorem evalVar_lift2 {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (a : M)
    (env : Fin d → M) (y x : M) :
    EvalVar (liftVar (liftVar v))
      (liftVar_wellScoped (liftVar_wellScoped hv)) a (pushEnv y (pushEnv x env)) =
      EvalVar v hv a env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i => simp [liftVar, EvalVar, pushEnv, Index.toNat]

private theorem topPrev_val_iff {β : Ordinal.{u}} (x : RankModel (β + 1)) :
    (∀ y y1 : RankModel (β + 1), y1.val ∈ y.val → y1.val ∈ x.val) ↔
      x.val = ZFSet.vonNeumann β := by
  constructor
  · intro h
    apply ZFSet.ext
    intro w
    constructor
    · intro hw
      have hxP : x.val ∈ ZFSet.powerset (ZFSet.vonNeumann β) := by
        simpa [ZFSet.vonNeumann_add_one] using x.property
      exact (ZFSet.mem_powerset.mp hxP) hw
    · intro hw
      have hV : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann (β + 1) := by
        rw [ZFSet.vonNeumann_mem_vonNeumann_iff]
        exact lt_add_one β
      have hwV : w ∈ ZFSet.vonNeumann (β + 1) :=
        ZFSet.vonNeumann_subset_of_le (le_of_lt (lt_add_one β)) hw
      exact h ⟨ZFSet.vonNeumann β, hV⟩ ⟨w, hwV⟩ hw
  · intro hx y y1 hy
    have hyP : y.val ∈ ZFSet.powerset (ZFSet.vonNeumann β) := by
      simpa [ZFSet.vonNeumann_add_one] using y.property
    have hySub : y.val ⊆ ZFSet.vonNeumann β := ZFSet.mem_powerset.mp hyP
    have h1 : y1.val ∈ ZFSet.vonNeumann β := hySub hy
    rw [hx]
    exact h1

theorem eval_isTopPrevF_iff {β : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    (A : RankModel (β + 1)) (env : Fin d → RankModel (β + 1)) :
    Eval rankMem (isTopPrevF v) (isTopPrevF_wellScoped hv) A env ↔
      (EvalVar v hv A env).val = ZFSet.vonNeumann β := by
  simp only [isTopPrevF, allF, impF, Eval, rankMem]
  classical
  push Not
  cases v with
  | x =>
      simp only [EvalVar, liftVar, pushEnv, Index.toNat]
      exact topPrev_val_iff A
  | b i =>
      simp only [EvalVar, liftVar, pushEnv, Index.toNat]
      exact topPrev_val_iff (env ⟨i.toNat, by simpa [WellScopedVar] using of_decide_eq_true hv⟩)

def translateRel : {d : ℕ} → ReflFormula d → Formula
  | _, .eq i j => .e (.b (finToIndex i)) (.b (finToIndex j))
  | _, .mem i j => .m (.b (finToIndex i)) (.b (finToIndex j))
  | _, .predR i => .m (.b (finToIndex i)) .x
  | _, .neg φ => .n (translateRel φ)
  | _, .conj φ ψ => .c (translateRel φ) (translateRel ψ)
  | d, .ex φ =>
      .q (.c (.m (.b .z) (.b (ofNatIdx (d + 1)))) (translateRel φ))

theorem wellScoped_translateRel {d : ℕ} (φ : ReflFormula d) :
    WellScoped (d + 1) (translateRel φ) = true := by
  induction φ with
  | eq i j =>
      have hi := i.isLt
      have hj := j.isLt
      simp [translateRel, WellScoped, WellScopedVar, finToIndex]
  | mem i j =>
      have hi := i.isLt
      have hj := j.isLt
      simp [translateRel, WellScoped, WellScopedVar, finToIndex]
  | predR i =>
      have hi := i.isLt
      simp [translateRel, WellScoped, WellScopedVar, finToIndex]
  | neg φ ih => simpa [translateRel, WellScoped] using ih
  | conj φ ψ ihφ ihψ => simp [translateRel, WellScoped, ihφ, ihψ]
  | ex φ ih =>
      simp only [translateRel, WellScoped, WellScopedVar, toNat_ofNatIdx, Index.toNat,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨rfl, by omega⟩, ih⟩

def appendTop {M : Type*} {d : ℕ} (env : Fin d → M) (m : M) : Fin (d + 1) → M :=
  Fin.lastCases m (reverseEnv env)

private theorem evalVar_appendTop_finToIndex {M : Type u} {d : ℕ} (i : Fin d)
    (a m : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 1) (.b (finToIndex i)) = true) :
    EvalVar (.b (finToIndex i)) hv a (appendTop env m) = env i := by
  simp only [EvalVar, finToIndex, Index.toNat_ofNat, appendTop]
  change Fin.lastCases m (reverseEnv env) ((Fin.rev i).castSucc) = env i
  rw [Fin.lastCases_castSucc, reverseEnv, Fin.rev_rev]

private theorem evalVar_appendTop_last {M : Type u} {d : ℕ}
    (a m : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 1) (.b (ofNatIdx d)) = true) :
    EvalVar (.b (ofNatIdx d)) hv a (appendTop env m) = m := by
  simp only [EvalVar, appendTop, toNat_ofNatIdx]
  change Fin.lastCases m (reverseEnv env) (Fin.last d) = m
  rw [Fin.lastCases_last]

private theorem appendTop_eq_reverseEnv_pushEnv {M : Type u} {d : ℕ}
    (env : Fin d → M) (m : M) :
    appendTop env m = reverseEnv (pushEnv m env) := by
  have h : appendTop env m = Fin.snoc (reverseEnv env) m := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [appendTop, Fin.snoc_last]
    · intro j
      simp [appendTop, Fin.snoc_castSucc]
  rw [h, ← reverseEnv_pushEnv (env := env) m]

private theorem snoc_pushEnv {M : Type u} {d : ℕ}
    (env : Fin d → M) (m y : M) (i : Fin (d + 1)) :
    Fin.snoc (α := fun _ => M) (pushEnv m env) y (Fin.succ i) =
      Fin.snoc (α := fun _ => M) env y i := by
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · intro k
    have hs : (k.castSucc : Fin (d + 1)).succ = k.succ.castSucc := rfl
    rw [hs, Fin.snoc_castSucc, Fin.snoc_castSucc, pushEnv_succ]

private theorem pushEnv_appendTop {M : Type u} {d : ℕ}
    (env : Fin d → M) (m y : M) :
    pushEnv y (appendTop env m) = appendTop (Fin.snoc env y) m := by
  rw [appendTop_eq_reverseEnv_pushEnv, appendTop_eq_reverseEnv_pushEnv,
    pushEnv_reverseEnv]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [pushEnv]
  · intro j
    simpa [pushEnv] using snoc_pushEnv env m y j

private theorem liftRankEnv_snoc {η δ : Ordinal.{u}} (hηδ : η ≤ δ)
    {n : ℕ} (env : Fin n → RankModel η) (y : RankModel η) :
    liftRankEnv hηδ (Fin.snoc (α := fun _ => RankModel η) env y) =
      Fin.snoc (α := fun _ => RankModel δ) (liftRankEnv hηδ env)
        ⟨y.val, ZFSet.vonNeumann_subset_of_le hηδ y.property⟩ := by
  let g : RankModel η → RankModel δ := fun z =>
    ⟨z.val, ZFSet.vonNeumann_subset_of_le hηδ z.property⟩
  change g ∘ Fin.snoc (α := fun _ => RankModel η) env y =
    Fin.snoc (α := fun _ => RankModel δ) (liftRankEnv hηδ env) (g y)
  rw [Fin.comp_snoc]
  rfl

private theorem eval_translateRel_aux {γ : Ordinal.{u}} {r : ℕ} {P : ZFSet.{u}}
    (_hP : P ⊆ ZFSet.vonNeumann γ)
    (δ : Ordinal.{u}) (hδ : γ + (r : Ordinal.{u}) ≤ δ)
    (A : RankModel δ) (hA : A.val = P)
    (M : RankModel δ) (hM : M.val = ZFSet.vonNeumann (γ + (r : Ordinal.{u})))
    {d : ℕ} (φ : ReflFormula d)
    (env : Fin d → RankModel (γ + (r : Ordinal.{u}))) :
    Eval rankMem (translateRel φ) (wellScoped_translateRel φ) A
        (appendTop (liftRankEnv hδ env) M) ↔
      ReflEval (γ + (r : Ordinal.{u})) P φ env := by
  induction φ with
  | eq i j =>
      simp only [translateRel, Eval, ReflEval, evalVar_appendTop_finToIndex]
      exact ⟨fun h => congrArg (fun z : RankModel δ => z.val) h,
        fun h => Subtype.ext h⟩
  | mem i j =>
      simp only [translateRel, Eval, ReflEval, evalVar_appendTop_finToIndex]
      rfl
  | predR i =>
      simp only [translateRel, Eval, ReflEval, evalVar_appendTop_finToIndex]
      change (liftRankEnv hδ env i).val ∈ A.val ↔ (env i).val ∈ P
      rw [hA]
      rfl
  | neg φ ih =>
      simp only [translateRel, Eval, ReflEval]
      exact not_congr (ih env)
  | conj φ ψ ihφ ihψ =>
      simp only [translateRel, Eval, ReflEval]
      exact and_congr (ihφ env) (ihψ env)
  | ex φ ih =>
      rename_i n
      simp only [translateRel, Eval, ReflEval]
      constructor
      · rintro ⟨y, hguard, hEval⟩
        have hright : EvalVar (.b (ofNatIdx (n + 1)))
            (by simp [WellScopedVar, toNat_ofNatIdx]) A
            (pushEnv y (appendTop (liftRankEnv hδ env) M)) = M := by
          change EvalVar (.b ((ofNatIdx n).s))
            (by simp [WellScopedVar, Index.toNat, toNat_ofNatIdx]) A
            (pushEnv y (appendTop (liftRankEnv hδ env) M)) = M
          rw [evalVar_bound_under_push]
          exact evalVar_appendTop_last A M (liftRankEnv hδ env)
            (by simp [WellScopedVar, toNat_ofNatIdx])
        have hyval : y.val ∈ ZFSet.vonNeumann (γ + (r : Ordinal.{u})) := by
          have hyLeft := hguard
          simp only [rankMem, evalVar_bound_zero] at hyLeft
          rw [hright] at hyLeft
          simpa [hM] using hyLeft
        let y0 : RankModel (γ + (r : Ordinal.{u})) := ⟨y.val, hyval⟩
        refine ⟨y0, ?_⟩
        have hLift := liftRankEnv_snoc hδ env y0
        have hEn := pushEnv_appendTop (env := liftRankEnv hδ env) (m := M) (y := y)
        have hyeq : (⟨y0.val,
            ZFSet.vonNeumann_subset_of_le hδ y0.property⟩ : RankModel δ) = y :=
          Subtype.ext rfl
        have hEy : liftRankEnv hδ (Fin.snoc env y0) =
            Fin.snoc (α := fun _ => RankModel δ) (liftRankEnv hδ env) y := by
          simpa [hyeq] using hLift
        rw [← ih (Fin.snoc env y0)]
        rw [hEy, ← pushEnv_appendTop (env := liftRankEnv hδ env) (m := M) (y := y)]
        exact hEval
      · rintro ⟨y0, hEval⟩
        let yy : RankModel δ :=
          ⟨y0.val, ZFSet.vonNeumann_subset_of_le hδ y0.property⟩
        refine ⟨yy, ?_, ?_⟩
        · have hright : EvalVar (.b (ofNatIdx (n + 1)))
              (by simp [WellScopedVar, toNat_ofNatIdx]) A
              (pushEnv yy (appendTop (liftRankEnv hδ env) M)) = M := by
            change EvalVar (.b ((ofNatIdx n).s))
              (by simp [WellScopedVar, Index.toNat, toNat_ofNatIdx]) A
              (pushEnv yy (appendTop (liftRankEnv hδ env) M)) = M
            rw [evalVar_bound_under_push]
            exact evalVar_appendTop_last A M (liftRankEnv hδ env)
              (by simp [WellScopedVar, toNat_ofNatIdx])
          simp only [rankMem, evalVar_bound_zero]
          rw [hright]
          simpa [hM] using y0.property
        · have hLift := liftRankEnv_snoc hδ env y0
          have hEy : liftRankEnv hδ (Fin.snoc env y0) =
              Fin.snoc (α := fun _ => RankModel δ) (liftRankEnv hδ env) yy := by
            simpa [yy] using hLift
          rw [pushEnv_appendTop (env := liftRankEnv hδ env) (m := M) (y := yy)]
          rw [← hEy]
          exact (ih (Fin.snoc env y0)).mpr hEval

theorem subset_mem_vonNeumann_succ {γ : Ordinal.{u}} {r : ℕ} {P : ZFSet.{u}}
    (hP : P ⊆ ZFSet.vonNeumann γ) :
    P ∈ ZFSet.vonNeumann (γ + ((r + 1 : ℕ) : Ordinal.{u})) := by
  let β : Ordinal.{u} := γ + (r : Ordinal.{u})
  have hγβ : γ ≤ β := by
    dsimp [β]
    exact le_add_of_nonneg_right (by simp)
  have hβδ : β + 1 = γ + ((r + 1 : ℕ) : Ordinal.{u}) := by
    dsimp [β]
    rw [Nat.cast_add, Nat.cast_one, add_assoc]
  rw [← hβδ, ZFSet.vonNeumann_add_one]
  exact ZFSet.mem_powerset.mpr
    (fun x hx => ZFSet.vonNeumann_subset_of_le hγβ (hP hx))

theorem eval_translateRel_iff {γ : Ordinal.{u}} {r : ℕ}
    {P : ZFSet.{u}} (hP : P ⊆ ZFSet.vonNeumann γ)
    {d : ℕ} (φ : ReflFormula d)
    (env : Fin d → RankModel (γ + (r : Ordinal.{u}))) :
    let δ : Ordinal.{u} := γ + ((r + 1 : ℕ) : Ordinal.{u})
    let hlt : γ + (r : Ordinal.{u}) < δ := by
      dsimp [δ]
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact lt_add_one _
    let hPδ : P ∈ ZFSet.vonNeumann δ := subset_mem_vonNeumann_succ (r := r) hP
    let aP : RankModel δ := ⟨P, hPδ⟩
    let M : RankModel δ :=
      ⟨ZFSet.vonNeumann (γ + (r : Ordinal.{u})), ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hlt⟩
    Eval rankMem (translateRel φ) (wellScoped_translateRel φ) aP
      (appendTop (liftRankEnv hlt.le env) M) ↔
      ReflEval (γ + (r : Ordinal.{u})) P φ env := by
  dsimp only
  have hδle : γ + (r : Ordinal.{u}) ≤ γ + ((r + 1 : ℕ) : Ordinal.{u}) := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact (lt_add_one _).le
  have hlt : γ + (r : Ordinal.{u}) < γ + ((r + 1 : ℕ) : Ordinal.{u}) := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact lt_add_one _
  exact eval_translateRel_aux hP _ hδle
    ⟨P, subset_mem_vonNeumann_succ (r := r) hP⟩ rfl
    ⟨ZFSet.vonNeumann (γ + (r : Ordinal.{u})),
      ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hlt⟩ rfl φ env

def shiftToOpenFormula (σ : ReflSentence) : Formula :=
  .q (.c (isTopPrevF (.b .z)) (translateRel σ))

theorem shiftToOpenFormula_wellScoped (σ : ReflSentence) :
    WellScoped 0 (shiftToOpenFormula σ) = true := by
  unfold shiftToOpenFormula
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨isTopPrevF_wellScoped (by simp [WellScopedVar, Index.toNat]),
    by simpa using wellScoped_translateRel σ⟩

theorem eval_shiftToOpenFormula_iff {γ : Ordinal.{u}} {r : ℕ}
    {P : ZFSet.{u}} (hP : P ⊆ ZFSet.vonNeumann γ)
    (hPδ : P ∈ ZFSet.vonNeumann (γ + (r : Ordinal.{u}) + 1))
    (σ : ReflSentence) :
    Eval rankMem (shiftToOpenFormula σ) (shiftToOpenFormula_wellScoped σ)
        ⟨P, hPδ⟩ Fin.elim0 ↔
      ReflSat (γ + (r : Ordinal.{u})) P σ := by
  unfold shiftToOpenFormula
  simp only [Eval]
  let δ : Ordinal.{u} := γ + (r : Ordinal.{u}) + 1
  have hlt : γ + (r : Ordinal.{u}) < δ := lt_add_one _
  have henv : ∀ y : RankModel δ,
      pushEnv y (Fin.elim0 : Fin 0 → RankModel δ) =
        appendTop (liftRankEnv hlt.le (Fin.elim0 :
          Fin 0 → RankModel (γ + (r : Ordinal.{u})))) y := by
    intro y
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change y = Fin.lastCases y (reverseEnv (liftRankEnv hlt.le
      (Fin.elim0 : Fin 0 → RankModel (γ + (r : Ordinal.{u}))))) (Fin.last 0)
    rw [Fin.lastCases_last]
  constructor
  · rintro ⟨y, hz, hEval⟩
    have hyval : y.val = ZFSet.vonNeumann (γ + (r : Ordinal.{u})) := by
      have h := (eval_isTopPrevF_iff (β := γ + (r : Ordinal.{u})) (d := 1)
        (v := .b .z) (by simp [WellScopedVar, Index.toNat])
        ⟨P, hPδ⟩ (pushEnv y Fin.elim0)).mp hz
      have hvar : (EvalVar (.b .z) (by simp [WellScopedVar, Index.toNat])
          ⟨P, hPδ⟩ (pushEnv y (Fin.elim0 :
            Fin 0 → RankModel (γ + (r : Ordinal.{u}) + 1)))).val = y.val := by
        simp [EvalVar, Index.toNat, pushEnv]
      rw [hvar] at h
      exact h
    have hEval' : Eval rankMem (translateRel σ) (wellScoped_translateRel σ)
        ⟨P, hPδ⟩
        (appendTop (liftRankEnv hlt.le (Fin.elim0 :
          Fin 0 → RankModel (γ + (r : Ordinal.{u})))) y) := by
      simpa [henv y] using hEval
    have hres := (eval_translateRel_aux hP δ hlt.le ⟨P, hPδ⟩ rfl y hyval σ
      (Fin.elim0 : Fin 0 → RankModel (γ + (r : Ordinal.{u})))).mp hEval'
    simpa [ReflSat] using hres
  · intro hs
    let z : RankModel δ :=
      ⟨ZFSet.vonNeumann (γ + (r : Ordinal.{u})),
        ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hlt⟩
    refine ⟨z, ?_, ?_⟩
    · have hz := (eval_isTopPrevF_iff (β := γ + (r : Ordinal.{u})) (d := 1)
        (v := .b .z) (by simp [WellScopedVar, Index.toNat])
        ⟨P, hPδ⟩ (pushEnv z Fin.elim0)).mpr ?_
      · exact hz
      · have hvar : (EvalVar (.b .z) (by simp [WellScopedVar, Index.toNat])
            ⟨P, hPδ⟩ (pushEnv z (Fin.elim0 : Fin 0 →
              RankModel (γ + (r : Ordinal.{u}) + 1)))).val = z.val := by
          simp [EvalVar, Index.toNat, pushEnv]
        rw [hvar]
    · rw [henv z]
      exact (eval_translateRel_aux hP δ hlt.le ⟨P, hPδ⟩ rfl z rfl σ
        (Fin.elim0 : Fin 0 → RankModel (γ + (r : Ordinal.{u})))).mpr
        (by simpa [ReflSat] using hs)

/-! ## C. Relativization to the last bound variable -/

def relativizeRF : {n : ℕ} → Fin n → ReflFormula n → ReflFormula n
  | _, _, .eq i j => .eq i j
  | _, _, .mem i j => .mem i j
  | _, _, .predR i => .predR i
  | _, b, .neg φ => .neg (relativizeRF b φ)
  | _, b, .conj φ ψ => .conj (relativizeRF b φ) (relativizeRF b ψ)
  | _, b, .ex φ =>
      .ex (.conj (.mem (Fin.last _) b.castSucc) (relativizeRF b.castSucc φ))

def relativizeToLast {n : ℕ} (φ : ReflFormula n) : ReflFormula (n + 1) :=
  relativizeRF (Fin.last n) (φ.reindex Fin.castSucc)

private theorem isRFree_relativizeRF {n : ℕ} (b : Fin n) {φ : ReflFormula n}
    (h : φ.IsRFree = true) : (relativizeRF b φ).IsRFree = true := by
  induction φ with
  | eq i j => rfl
  | mem i j => rfl
  | predR i => exact h
  | neg φ ih => simpa [relativizeRF, ReflFormula.IsRFree] using ih b h
  | conj φ ψ ihφ ihψ =>
      have hb : φ.IsRFree = true ∧ ψ.IsRFree = true := by
        simpa [ReflFormula.IsRFree, Bool.and_eq_true] using h
      simp [relativizeRF, ReflFormula.IsRFree, ihφ b hb.1, ihψ b hb.2]
  | ex φ ih =>
      simpa [relativizeRF, ReflFormula.IsRFree] using ih b.castSucc h

theorem isRFree_relativizeToLast {n : ℕ} {φ : ReflFormula n}
    (h : φ.IsRFree = true) : (relativizeToLast φ).IsRFree = true := by
  unfold relativizeToLast
  exact isRFree_relativizeRF _ (isRFree_reindex _ _ h)

private theorem fin_last_ne_castSucc {n : ℕ} (b : Fin n) :
    Fin.last n ≠ b.castSucc := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_last, Fin.val_castSucc] at hv
  omega

private theorem castSucc_injective_ne {n : ℕ} {a b : Fin n}
    (h : a ≠ b) : a.castSucc ≠ b.castSucc := by
  intro hh
  apply h
  apply Fin.ext
  have hv : (a.castSucc : Fin (n + 1)).val = b.castSucc.val :=
    congrArg (fun z : Fin (n + 1) => z.val) hh
  simpa using hv

private theorem eval_relativizeRF_reindex_iff {η δ : Ordinal.{u}} (hηδ : η < δ)
    (R : ZFSet.{u}) {m n : ℕ} (f : Fin m → Fin n) (φ : ReflFormula m)
    (b : Fin n) (havoid : ∀ i, f i ≠ b)
    (envδ : Fin n → RankModel δ) (envη : Fin m → RankModel η)
    (hfloor : (envδ b).val = ZFSet.vonNeumann η)
    (hlift : ∀ i, (envδ (f i)).val = (envη i).val) :
    ReflEval δ R (relativizeRF b (φ.reindex f)) envδ ↔
      ReflEval η R φ envη := by
  induction φ generalizing n b envδ with
  | eq i j =>
      simp only [ReflFormula.reindex, relativizeRF, ReflEval]
      exact ⟨fun h => by rw [← hlift i, ← hlift j]; exact h,
        fun h => by rw [hlift i, hlift j]; exact h⟩
  | mem i j =>
      simp only [ReflFormula.reindex, relativizeRF, ReflEval]
      rw [hlift i, hlift j]
  | predR i =>
      simp only [ReflFormula.reindex, relativizeRF, ReflEval]
      rw [hlift i]
  | neg φ ih =>
      simp only [ReflFormula.reindex, relativizeRF, ReflEval]
      exact not_congr (ih f b havoid envδ envη hfloor hlift)
  | conj φ ψ ihφ ihψ =>
      simp only [ReflFormula.reindex, relativizeRF, ReflEval]
      exact and_congr
        (ihφ f b havoid envδ envη hfloor hlift)
        (ihψ f b havoid envδ envη hfloor hlift)
  | ex ψ ih =>
      rename_i m
      simp only [ReflFormula.reindex, relativizeRF, ReflEval]
      constructor
      · rintro ⟨y, hg, hbody⟩
        -- hg is guard y.val in envδ b; hbody is relativized body
        have hyη : y.val ∈ ZFSet.vonNeumann η := by
          have hb : y.val ∈ (envδ b).val := by simpa [Fin.snoc_castSucc] using hg
          simpa [hfloor] using hb
        let yη : RankModel η := ⟨y.val, hyη⟩
        refine ⟨yη, ?_⟩
        have hfloor' : ((Fin.snoc (α := fun _ => RankModel δ) envδ y) (b.castSucc)).val =
            ZFSet.vonNeumann η := by simpa using hfloor
        have havoid' : ∀ i : Fin (m + 1), liftFin f i ≠ b.castSucc := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [liftFin] using fin_last_ne_castSucc b
          · intro j
            simp only [liftFin_castSucc]
            exact castSucc_injective_ne (havoid j)
        have hlift' : ∀ i : Fin (m + 1),
            ((Fin.snoc (α := fun _ => RankModel δ) envδ y) (liftFin f i)).val =
              (Fin.snoc (α := fun _ => RankModel η) envη yη i).val := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · rw [liftFin_last, @Fin.snoc_last n (fun _ => RankModel δ) y envδ,
              @Fin.snoc_last m (fun _ => RankModel η) yη envη]
          · intro j
            simp only [liftFin_castSucc, Fin.snoc_castSucc]
            exact hlift j
        exact (ih (liftFin f) b.castSucc havoid' (Fin.snoc (α := fun _ => RankModel δ) envδ y)
          (Fin.snoc (α := fun _ => RankModel η) envη yη) hfloor' hlift').mp hbody
      · rintro ⟨yη, hbody⟩
        let y : RankModel δ :=
          ⟨yη.val, ZFSet.vonNeumann_subset_of_le hηδ.le yη.property⟩
        refine ⟨y, ?_, ?_⟩
        · have hb : y.val ∈ (envδ b).val := by
            rw [hfloor]
            exact yη.property
          simpa [Fin.snoc_castSucc] using hb
        · have hfloor' : ((Fin.snoc (α := fun _ => RankModel δ) envδ y) (b.castSucc)).val =
              ZFSet.vonNeumann η := by simpa using hfloor
          have havoid' : ∀ i : Fin (m + 1), liftFin f i ≠ b.castSucc := by
            intro i
            refine Fin.lastCases ?_ ?_ i
            · simpa [liftFin] using fin_last_ne_castSucc b
            · intro j
              simp only [liftFin_castSucc]
              exact castSucc_injective_ne (havoid j)
          have hlift' : ∀ i : Fin (m + 1),
              ((Fin.snoc (α := fun _ => RankModel δ) envδ y) (liftFin f i)).val =
                (Fin.snoc (α := fun _ => RankModel η) envη yη i).val := by
            intro i
            refine Fin.lastCases ?_ ?_ i
            · rw [liftFin_last, @Fin.snoc_last n (fun _ => RankModel δ) y envδ,
                @Fin.snoc_last m (fun _ => RankModel η) yη envη]
            · intro j
              simp only [liftFin_castSucc, Fin.snoc_castSucc]
              exact hlift j
          exact (ih (liftFin f) b.castSucc havoid' (Fin.snoc (α := fun _ => RankModel δ) envδ y)
            (Fin.snoc (α := fun _ => RankModel η) envη yη) hfloor' hlift').mpr hbody

theorem eval_relativizeToLast_iff {η δ : Ordinal.{u}} (hηδ : η < δ)
    (R : ZFSet.{u}) {n : ℕ} (φ : ReflFormula n)
    (env : Fin n → RankModel η) (A : RankModel δ)
    (hA : A.val = ZFSet.vonNeumann η) :
    ReflEval δ R (relativizeToLast φ)
        (Fin.snoc (α := fun _ => RankModel δ) (liftRankEnv hηδ.le env) A) ↔
      ReflEval η R φ env := by
  unfold relativizeToLast
  have havoid : ∀ i : Fin n, Fin.castSucc i ≠ Fin.last n := by
    intro i h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    omega
  have hfloor : (Fin.snoc (α := fun _ => RankModel δ)
      (liftRankEnv hηδ.le env) A (Fin.last n)).val = ZFSet.vonNeumann η := by
    rw [@Fin.snoc_last n (fun _ => RankModel δ) A (liftRankEnv hηδ.le env)]
    exact hA
  have hlift : ∀ i : Fin n,
      (Fin.snoc (α := fun _ => RankModel δ) (liftRankEnv hηδ.le env) A
        (Fin.castSucc i)).val = (env i).val := by
    intro i
    rw [Fin.snoc_castSucc]
    rfl
  exact eval_relativizeRF_reindex_iff hηδ R Fin.castSucc φ (Fin.last n)
    havoid (Fin.snoc (α := fun _ => RankModel δ) (liftRankEnv hηδ.le env) A)
    env hfloor hlift

def TruncatedSat (R_ws : RelBuilder) (hws : RelWellScoped R_ws)
    (γ : Ordinal.{u}) (n : ℕ) (P : ZFSet.{u}) (c : ℕ) : Prop :=
  ∃ (hM : ZFSet.vonNeumann (γ + (n : Ordinal.{u})) ∈
        ZFSet.vonNeumann (γ + ((n + 6 : ℕ) : Ordinal.{u})))
    (hC : vnNat.{u} c ∈ ZFSet.vonNeumann (γ + ((n + 6 : ℕ) : Ordinal.{u})))
    (hP : P ∈ ZFSet.vonNeumann (γ + ((n + 6 : ℕ) : Ordinal.{u}))),
    ReflEval (γ + ((n + 6 : ℕ) : Ordinal.{u})) ∅ (satZeroRF R_ws hws)
      ![⟨ZFSet.vonNeumann (γ + (n : Ordinal.{u})), hM⟩,
        ⟨vnNat.{u} c, hC⟩, ⟨P, hP⟩]

theorem truncatedSat_iff_relativizeToLast {R_ws : RelBuilder}
    {hws : RelWellScoped R_ws} {γ : Ordinal.{u}} {n : ℕ} {P : ZFSet.{u}}
    {c : ℕ} {δ : Ordinal.{u}}
    (hδ : γ + ((n + 6 : ℕ) : Ordinal.{u}) < δ)
    (hω : Ordinal.omega0 ≤ γ)
    (hPδ : P ∈ ZFSet.vonNeumann (γ + ((n + 6 : ℕ) : Ordinal.{u})))
    (M C Pv A : RankModel δ)
    (hM : M.val = ZFSet.vonNeumann (γ + (n : Ordinal.{u})))
    (hC : C.val = vnNat.{u} c)
    (hPv : Pv.val = P)
    (hA : A.val = ZFSet.vonNeumann (γ + ((n + 6 : ℕ) : Ordinal.{u}))) :
    ReflEval δ ∅ (relativizeToLast (satZeroRF R_ws hws)) ![M, C, Pv, A] ↔
      TruncatedSat R_ws hws γ n P c := by
  let η : Ordinal.{u} := γ + ((n + 6 : ℕ) : Ordinal.{u})
  let Mη : RankModel η :=
    ⟨ZFSet.vonNeumann (γ + (n : Ordinal.{u})),
      ZFSet.vonNeumann_mem_vonNeumann_iff.mpr (by
        dsimp [η]
        exact add_lt_add_right (Nat.cast_lt.mpr (by omega : n < n + 6)) γ)⟩
  have hωη : Ordinal.omega0 ≤ η := by
    dsimp [η]
    exact le_trans hω (le_add_of_nonneg_right (by simp))
  let Cη : RankModel η :=
    ⟨vnNat.{u} c, by
      dsimp [η]
      rw [ZFSet.mem_vonNeumann, rank_vnNat]
      exact lt_of_lt_of_le (Ordinal.natCast_lt_omega0 c) hωη⟩
  let Pη : RankModel η := ⟨P, hPδ⟩
  let envη : Fin 3 → RankModel η := ![Mη, Cη, Pη]
  have hvec : (Fin.snoc (α := fun _ => RankModel δ)
      (liftRankEnv hδ.le envη) A) = ![M, C, Pv, A] := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · rw [@Fin.snoc_last 3 (fun _ => RankModel δ) A (liftRankEnv hδ.le envη)]
      rfl
    · intro j
      rw [Fin.snoc_castSucc]
      refine Fin.cases ?_ ?_ j
      · exact Subtype.ext hM.symm
      · intro k
        refine Fin.cases ?_ ?_ k
        · exact Subtype.ext hC.symm
        · intro l
          refine Fin.cases ?_ ?_ l
          · exact Subtype.ext hPv.symm
          · intro m
            exact Fin.elim0 m
  have hmain := eval_relativizeToLast_iff hδ ∅ (satZeroRF R_ws hws) envη A hA
  rw [hvec] at hmain
  constructor
  · intro h
    exact ⟨Mη.property, Cη.property, hPδ, by
      simpa [envη, Mη, Cη, Pη] using hmain.mp h⟩
  · rintro ⟨hM', hC', hP', he⟩
    apply hmain.mpr
    simpa [envη, Mη, Cη, Pη] using he

/-! ## D. Finite powerset iterations and their RankLocate wrappers -/

private theorem finCases_reverseEnv_0 {α : Type*} (a : α) :
    Fin.cases (motive := fun _ => α) a
      (reverseEnv (Fin.elim0 : Fin 0 → α)) = ![a] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    exact Fin.elim0 j

private theorem finCases_reverseEnv_1 {α : Type*} (a b : α) :
    Fin.cases (motive := fun _ => α) a
      (reverseEnv (![b] : Fin 1 → α)) = ![a, b] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k
      exact Fin.elim0 k

private theorem eval_ofFormula_zero_vec {γ : Ordinal.{u}} {R : ZFSet.{u}}
    (φ : Formula) (h : WellScoped 0 φ = true) (a : RankModel γ) :
    ReflEval γ R (ofFormula 0 φ h) ![a] ↔ Eval rankMem φ h a Fin.elim0 := by
  rw [← finCases_reverseEnv_0 a]
  exact eval_ofFormula_iff φ h a Fin.elim0

private theorem eval_ofFormula_one_vec {γ : Ordinal.{u}} {R : ZFSet.{u}}
    (φ : Formula) (h : WellScoped 1 φ = true) (a b : RankModel γ) :
    ReflEval γ R (ofFormula 1 φ h) ![a, b] ↔ Eval rankMem φ h a ![b] := by
  rw [← finCases_reverseEnv_1 a b]
  exact eval_ofFormula_iff φ h a ![b]

def isLimitOrdRF : ReflFormula 1 :=
  ofFormula 0 (isLimitOrdAt .x)
    (isLimitOrdAt_wellScoped (d := 0) (v := .x) (by simp [WellScopedVar]))

def isMaxLimitOrdRF : ReflFormula 1 :=
  ofFormula 0 (isMaxLimitOrdAt .x)
    (isMaxLimitOrdAt_wellScoped (d := 0) (v := .x) (by simp [WellScopedVar]))

def isVonNeumannRF : ReflFormula 2 :=
  ofFormula 1 (isVonNeumannAt .x (.b .z))
    (isVonNeumannAt_wellScoped (d := 1) (A := .x) (M := .b .z)
      (by simp [WellScopedVar])
      (by simp [WellScopedVar, Index.toNat]))

def isPowersetRF : ReflFormula 2 :=
  ofFormula 1 (isPowersetAt .x (.b .z))
    (isPowersetAt_wellScoped (d := 1) (v := .x) (p := .b .z)
      (by simp [WellScopedVar])
      (by simp [WellScopedVar, Index.toNat]))

theorem eval_isLimitOrdRF_iff (δ : Ordinal.{u}) (R : ZFSet.{u}) (c : RankModel δ) :
    ReflEval δ R isLimitOrdRF ![c] ↔
      IsOrdSet c.val ∧ Order.IsSuccLimit c.val.rank := by
  rw [isLimitOrdRF, eval_ofFormula_zero_vec]
  simpa [EvalVar] using
    (eval_isLimitOrdAt_rankMem_iff (δ := δ) (d := 0) (v := .x)
      (by simp [WellScopedVar]) c Fin.elim0)

theorem eval_isMaxLimitOrdRF_iff {γ δ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    (hγδ : γ < δ) (hδ : δ ≤ γ + Ordinal.omega0)
    (R : ZFSet.{u}) (c : RankModel δ) :
    ReflEval δ R isMaxLimitOrdRF ![c] ↔ c.val = γ.toZFSet := by
  rw [isMaxLimitOrdRF, eval_ofFormula_zero_vec]
  simpa [EvalVar] using
    (eval_isMaxLimitOrdAt_rankMem_iff (γ := γ) (δ := δ) hlim hγδ hδ
      (d := 0) (v := .x) (by simp [WellScopedVar]) c Fin.elim0)

theorem eval_isVonNeumannRF_iff {α δ : Ordinal.{u}} (hαδ : α + 4 ≤ δ)
    (R : ZFSet.{u}) (A M : RankModel δ) (hA : A.val = α.toZFSet) :
    ReflEval δ R isVonNeumannRF ![A, M] ↔ M.val = ZFSet.vonNeumann α := by
  rw [isVonNeumannRF, eval_ofFormula_one_vec]
  simpa [EvalVar] using
    (eval_isVonNeumannAt_rankMem_iff (α := α) (δ := δ) hαδ
      (d := 1) (A := .x) (M := .b .z)
      (by simp [WellScopedVar]) (by simp [WellScopedVar, Index.toNat])
      A ![M] hA)

theorem eval_isPowersetRF_iff {δ : Ordinal.{u}} (R : ZFSet.{u})
    (V P : RankModel δ) :
    ReflEval δ R isPowersetRF ![V, P] ↔ P.val = V.val.powerset := by
  rw [isPowersetRF, eval_ofFormula_one_vec]
  simpa [EvalVar] using
    (eval_isPowersetAt_rankMem_iff (δ := δ) (d := 1) (v := .x) (p := .b .z)
      (by simp [WellScopedVar]) (by simp [WellScopedVar, Index.toNat])
      V ![P])

private theorem mem_vonNeumann_of_mem {γ : Ordinal.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann γ) (hy : y ∈ x) : y ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann] at hx ⊢
  exact lt_trans (ZFSet.rank_lt_of_mem hy) hx

def isInterRF : ReflFormula 3 :=
  .all (.iff (.mem 3 0) (.conj (.mem 3 1) (.mem 3 2)))

theorem eval_isInterRF_iff {β δ : Ordinal.{u}} (R : ZFSet.{u})
    (out Rv Vb : RankModel δ) (hV : Vb.val = ZFSet.vonNeumann β) :
    ReflEval δ R isInterRF ![out, Rv, Vb] ↔
      out.val = truncPred Rv.val β := by
  simp only [isInterRF, ReflEval, ReflFormula.all, ReflFormula.iff,
    ReflFormula.imp]
  classical
  push Not
  simp only [snoc_fin3_0, snoc_fin3_1, snoc_fin3_2, snoc_fin3_3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    constructor
    · intro hxout
      have hxδ : x ∈ ZFSet.vonNeumann δ :=
        mem_vonNeumann_of_mem out.property hxout
      have hh := h ⟨x, hxδ⟩
      have hh1 := hh.1
      rw [hV] at hh1
      exact (mem_truncPred).mpr ⟨(hh1 hxout).2, (hh1 hxout).1⟩
    · intro hxt
      rw [mem_truncPred] at hxt
      have hxδ : x ∈ ZFSet.vonNeumann δ :=
        mem_vonNeumann_of_mem Rv.property hxt.2
      exact (h ⟨x, hxδ⟩).2 ⟨hxt.2, by rw [hV]; exact hxt.1⟩
  · intro h x
    constructor
    · intro hx
      have hxt : x.val ∈ truncPred Rv.val β := by rw [← h]; exact hx
      rw [mem_truncPred] at hxt
      exact ⟨hxt.2, by rw [hV]; exact hxt.1⟩
    · rintro ⟨hxR, hxV⟩
      have hxt : x.val ∈ truncPred Rv.val β := by
        rw [mem_truncPred]
        exact ⟨by rwa [hV] at hxV, hxR⟩
      rw [h]
      exact hxt

def powersetN : ℕ → ReflFormula 2
  | 0 => .eq 0 1
  | k + 1 =>
      .ex (.conj ((powersetN k).reindex ![0, 2])
        (isPowersetRF.reindex ![2, 1]))

private theorem eval_powerset_reindex_left {γ : Ordinal.{u}} (R : ZFSet.{u})
    (φ : ReflFormula 2) (base out y : RankModel γ) :
    ReflEval γ R (φ.reindex ![0, 2]) (Fin.snoc ![base, out] y) ↔
      ReflEval γ R φ ![base, y] := by
  rw [eval_reindex]
  have hfun : (fun i : Fin 2 =>
      (Fin.snoc (α := fun _ => RankModel γ) ![base, out] y)
        ((![0, 2] : Fin 2 → Fin 3) i)) = ![base, y] := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp [snoc_fin2_2]
      · intro k
        exact Fin.elim0 k
  rw [hfun]

private theorem eval_powerset_reindex_right {γ : Ordinal.{u}} (R : ZFSet.{u})
    (base out y : RankModel γ) :
    ReflEval γ R (isPowersetRF.reindex ![2, 1]) (Fin.snoc ![base, out] y) ↔
      ReflEval γ R isPowersetRF ![y, out] := by
  rw [eval_reindex]
  have hfun : (fun i : Fin 2 =>
      (Fin.snoc (α := fun _ => RankModel γ) ![base, out] y)
        ((![2, 1] : Fin 2 → Fin 3) i)) = ![y, out] := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [snoc_fin2_2]
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp [snoc_fin2_1]
      · intro k
        exact Fin.elim0 k
  rw [hfun]

theorem eval_powersetN_iff {ξ δ : Ordinal.{u}} {k : ℕ}
    (hξk : ξ + (k : Ordinal.{u}) < δ) (R : ZFSet.{u})
    (base out : RankModel δ)
    (hbase : base.val = ZFSet.vonNeumann ξ) :
    ReflEval δ R (powersetN k) ![base, out] ↔
      out.val = ZFSet.vonNeumann (ξ + (k : Ordinal.{u})) := by
  induction k generalizing ξ out with
  | zero =>
      simp only [powersetN, ReflEval, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro h
        simpa [hbase] using h.symm
      · intro h
        simpa [hbase] using h.symm
  | succ k ih =>
      simp only [powersetN, ReflEval]
      constructor
      · rintro ⟨y, hleft, hright⟩
        rw [eval_powerset_reindex_left] at hleft
        rw [eval_powerset_reindex_right, eval_isPowersetRF_iff] at hright
        have hξk' : ξ + (k : Ordinal.{u}) < δ := by
          rw [Nat.cast_add, Nat.cast_one] at hξk
          exact lt_trans (by rw [← add_assoc]; exact lt_add_one _) hξk
        have hy : y.val = ZFSet.vonNeumann (ξ + (k : Ordinal.{u})) :=
          (ih (out := y) hξk' hbase).mp hleft
        have hp : out.val = y.val.powerset := hright
        rw [hp, hy, ← ZFSet.vonNeumann_add_one]
        simp only [Nat.cast_add, Nat.cast_one, add_assoc]
      · intro hout
        have hξk' : ξ + (k : Ordinal.{u}) < δ := by
          rw [Nat.cast_add, Nat.cast_one] at hξk
          exact lt_trans (by rw [← add_assoc]; exact lt_add_one _) hξk
        have hmem : ZFSet.vonNeumann (ξ + (k : Ordinal.{u})) ∈
            ZFSet.vonNeumann δ :=
          ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hξk'
        let y : RankModel δ := ⟨ZFSet.vonNeumann (ξ + (k : Ordinal.{u})), hmem⟩
        refine ⟨y, ?_, ?_⟩
        · rw [eval_powerset_reindex_left]
          exact (ih (out := y) hξk' hbase).mpr rfl
        · rw [eval_powerset_reindex_right, eval_isPowersetRF_iff]
          rw [hout]
          dsimp [y]
          rw [← ZFSet.vonNeumann_add_one]
          simp only [Nat.cast_add, Nat.cast_one, add_assoc]

def powerset6RF : ReflFormula 2 := powersetN 6

def succRF : ReflFormula 2 :=
  .all (.iff (.mem 2 1) (.disj (.mem 2 0) (.eq 2 0)))

theorem eval_succRF_iff (δ : Ordinal.{u}) (R : ZFSet.{u})
    (x y : RankModel δ) :
    ReflEval δ R succRF ![x, y] ↔
      y.val = insert x.val x.val := by
  simp only [succRF, ReflEval, ReflFormula.all, ReflFormula.iff,
    ReflFormula.imp, ReflFormula.disj]
  classical
  push Not
  simp only [snoc_fin2_0, snoc_fin2_1, snoc_fin2_2,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz
      have hzδ := mem_vonNeumann_of_mem y.property hz
      have hh := (h ⟨z, hzδ⟩).1 hz
      by_cases hzx : z ∈ x.val
      · exact Or.inr hzx
      · exact Or.inl (hh hzx)
    · intro hz
      rcases hz with rfl | hzx
      · exact (h ⟨x.val, x.property⟩).2 (fun _ => rfl)
      · have hzδ := mem_vonNeumann_of_mem x.property hzx
        exact (h ⟨z, hzδ⟩).2 (fun hnot => (hnot hzx).elim)
  · intro h z
    constructor
    · intro hz hnot
      rw [h] at hz
      rw [ZFSet.mem_insert_iff] at hz
      exact hz.resolve_right hnot
    · intro hfn
      rw [h]
      rw [ZFSet.mem_insert_iff]
      by_cases hzx : z.val ∈ x.val
      · exact Or.inr hzx
      · exact Or.inl (hfn hzx)

private theorem eval_reindex_three_vec {γ : Ordinal.{u}} (R : ZFSet.{u}) {n : ℕ}
    (φ : ReflFormula 3) (f : Fin 3 → Fin n) (env : Fin n → RankModel γ) :
    ReflEval γ R (φ.reindex f) env ↔
      ReflEval γ R φ ![env (f 0), env (f 1), env (f 2)] := by
  rw [eval_reindex]
  have hfun : (fun i : Fin 3 => env (f i)) =
      ![env (f 0), env (f 1), env (f 2)] := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        refine Fin.cases ?_ ?_ k
        · rfl
        · intro l
          exact Fin.elim0 l
  rw [hfun]

def graphMapsRF : ReflFormula 3 :=
  .ex (.conj (.mem 3 0) (kpairRF.reindex ![3, 1, 2]))

theorem eval_graphMapsRF_iff (δ : Ordinal.{u}) (R : ZFSet.{u})
    (G k v : RankModel δ) :
    ReflEval δ R graphMapsRF ![G, k, v] ↔
      ZFSet.pair k.val v.val ∈ G.val := by
  simp only [graphMapsRF, ReflEval]
  constructor
  · rintro ⟨w, hw, hpair⟩
    simp only [snoc_fin3_3, snoc_fin3_0, Matrix.cons_val_zero] at hw
    have h' := (eval_reindex_three_vec R kpairRF ![3, 1, 2]
      (Fin.snoc (α := fun _ => RankModel δ) ![G, k, v] w)).mp hpair
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, snoc_fin3_1, snoc_fin3_2, snoc_fin3_3] at h'
    have hp := (eval_kpairRF_iff δ R w k v).mp h'
    rw [hp] at hw
    exact hw
  · intro hp
    have hmem : ZFSet.pair k.val v.val ∈ ZFSet.vonNeumann δ :=
      mem_vonNeumann_of_mem G.property hp
    let w : RankModel δ := ⟨ZFSet.pair k.val v.val, hmem⟩
    refine ⟨w, hp, ?_⟩
    have h' : ReflEval δ R kpairRF ![w, k, v] :=
      (eval_kpairRF_iff δ R w k v).mpr rfl
    exact (eval_reindex_three_vec R kpairRF ![3, 1, 2]
      (Fin.snoc (α := fun _ => RankModel δ) ![G, k, v] w)).mpr (by
        change ReflEval δ R kpairRF ![w, k, v]
        exact h')

def isLimitBaseRF : ReflFormula 1 :=
  .all (.imp (.mem 1 0) (.ex (.conj (.mem 2 0) (.mem 1 2))))

theorem eval_isLimitBaseRF_iff {γ δ : Ordinal.{u}} (hγδ : γ < δ)
    (hpos : 0 < γ) (R : ZFSet.{u}) (B : RankModel δ)
    (hB : B.val = ZFSet.vonNeumann γ) :
    ReflEval δ R isLimitBaseRF ![B] ↔ Order.IsSuccLimit γ := by
  simp only [isLimitBaseRF, ReflEval, ReflFormula.all, ReflFormula.imp]
  classical
  push Not
  simp only [snoc_fin2_0, snoc_fin2_1, snoc_fin2_2, snoc_fin1_0, snoc_fin1_1,
    Matrix.cons_val_zero]
  rw [hB]
  constructor
  · intro h
    rw [Ordinal.isSuccLimit_iff]
    constructor
    · exact ne_of_gt hpos
    · intro β hβ
      rw [CovBy] at hβ
      have hβγ := hβ.1
      have hβV : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann γ :=
        ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hβγ
      let x : RankModel δ := ⟨ZFSet.vonNeumann β,
        ZFSet.vonNeumann_subset_of_le hγδ.le hβV⟩
      rcases h x hβV with ⟨y, hyV, hyx⟩
      have hyrank : y.val.rank < γ := by
        simpa [ZFSet.mem_vonNeumann] using hyV
      have hxyrank := ZFSet.rank_lt_of_mem hyx
      have hxrank : x.val.rank = β := ZFSet.rank_vonNeumann β
      rw [hxrank] at hxyrank
      exact (hβ.2 hxyrank hyrank).elim
  · intro hlim x hx
    have hxrank : x.val.rank < γ := by simpa [ZFSet.mem_vonNeumann] using hx
    have hslt : Order.succ x.val.rank < γ := hlim.succ_lt hxrank
    have hsingV : ({x.val} : ZFSet.{u}) ∈ ZFSet.vonNeumann γ := by
      rw [ZFSet.mem_vonNeumann, ZFSet.rank_singleton]
      exact hslt
    let y : RankModel δ := ⟨{x.val},
      ZFSet.vonNeumann_subset_of_le hγδ.le hsingV⟩
    refine ⟨y, hsingV, ?_⟩
    simp [y]

def isPredSetRF : ReflFormula 1 :=
  .all (.iff (.mem 1 0) (.predR 1))

theorem eval_isPredSetRF_iff {γ δ : Ordinal.{u}} (hγδ : γ < δ)
    {R : ZFSet.{u}} (hR : R ⊆ ZFSet.vonNeumann γ) (X : RankModel δ) :
    ReflEval δ R isPredSetRF ![X] ↔ X.val = R := by
  simp only [isPredSetRF, ReflEval, ReflFormula.all, ReflFormula.iff,
    ReflFormula.imp]
  classical
  push Not
  simp only [snoc_fin1_0, snoc_fin1_1, Matrix.cons_val_zero]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzδ := mem_vonNeumann_of_mem X.property hz
      exact (h ⟨z, hzδ⟩).1 hz
    · intro hzR
      have hzδ : z ∈ ZFSet.vonNeumann δ :=
        ZFSet.vonNeumann_subset_of_le hγδ.le (hR hzR)
      exact (h ⟨z, hzδ⟩).2 hzR
  · intro hx z
    constructor
    · intro hz
      rw [← hx]
      exact hz
    · intro hz
      rw [hx]
      exact hz

private theorem satZeroRF_isRFree_omega (R_ws : RelBuilder) (hws : RelWellScoped R_ws) :
    (satZeroRF R_ws hws).IsRFree = true := by
  unfold satZeroRF
  exact isRFree_ofFormula _

def truncSatReflSentence (R_ws : RelBuilder) (hws : RelWellScoped R_ws)
    (n c : ℕ) : ReflSentence :=
  .conj
    (.ex (.conj (isLevelDownRF (n + 5)) (.conj hasOmegaInBaseRF isLimitBaseRF)))
    (.ex (.conj (isLevelDownRF 5)
      (.ex (.conj ((natConstRF c).reindex ![1])
        (.ex (.conj (isPredSetRF.reindex ![2])
          ((satZeroRF R_ws hws).reindex ![0, 1, 2])))))))

private theorem eval_satZeroRF_rfree {R_ws : RelBuilder} {hws : RelWellScoped R_ws}
    {δ : Ordinal.{u}} (R S : ZFSet.{u}) (M C A : RankModel δ) :
    ReflEval δ R (satZeroRF R_ws hws) ![M, C, A] ↔
      ReflEval δ S (satZeroRF R_ws hws) ![M, C, A] :=
  eval_rfree (satZeroRF R_ws hws) (satZeroRF_isRFree_omega R_ws hws) ![M, C, A]

private theorem snoc_vec0 {α : Type*} (x : α) :
    (Fin.snoc (α := fun _ => α) (Fin.elim0 : Fin 0 → α) x) = ![x] := by
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  exact snoc_fin0_0 x

private theorem snoc_vec1 {α : Type*} (a b : α) :
    (Fin.snoc (α := fun _ => α) (![a] : Fin 1 → α) b) = ![a, b] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin1_1]
    · intro k
      exact Fin.elim0 k

private theorem snoc_vec2 {α : Type*} (a b c : α) :
    (Fin.snoc (α := fun _ => α) (![a, b] : Fin 2 → α) c) = ![a, b, c] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin2_1]
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp [snoc_fin2_2]
      · intro l
        exact Fin.elim0 l

private theorem snoc_vec3 {α : Type*} (a b c d : α) :
    (Fin.snoc (α := fun _ => α) (![a, b, c] : Fin 3 → α) d) =
      ![a, b, c, d] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin3_1]
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp [snoc_fin3_2]
      · intro l
        refine Fin.cases ?_ ?_ l
        · simp [snoc_fin3_3]
        · intro m
          exact Fin.elim0 m

private theorem truncSatReflSentence_left {R_ws : RelBuilder} {hws : RelWellScoped R_ws}
    {γ : Ordinal.{u}} {n c : ℕ} {R : ZFSet.{u}}
    (hsat : ReflSat (γ + ((n + 6 : ℕ) : Ordinal.{u})) R
      (truncSatReflSentence R_ws hws n c)) :
    ∃ B : RankModel (γ + ((n + 6 : ℕ) : Ordinal.{u})),
      B.val = ZFSet.vonNeumann γ ∧ Ordinal.omega0 < γ ∧ Order.IsSuccLimit γ := by
  have hs := hsat
  simp only [truncSatReflSentence, ReflSat, ReflEval] at hs
  rcases hs with ⟨hleft, _⟩
  simp only [snoc_vec0] at hleft
  rcases hleft with ⟨B, hdown, homega, hlimit⟩
  have hdown' := (eval_isLevelDownRF_iff γ (n + 6) (n + 5) (by omega) R B).mp hdown
  have hBval : B.val = ZFSet.vonNeumann γ := by
    simpa [show n + 6 - 1 - (n + 5) = 0 by omega] using hdown'
  have hγδ : γ < γ + ((n + 6 : ℕ) : Ordinal.{u}) := by
    have hp : (0 : Ordinal.{u}) < ((n + 6 : ℕ) : Ordinal.{u}) := by
      exact_mod_cast (by omega : (0 : ℕ) < n + 6)
    exact lt_add_of_pos_right γ hp
  have hω : Ordinal.omega0 < γ :=
    (eval_hasOmegaInBaseRF_iff hγδ R B hBval).mp homega
  have hpos : 0 < γ := lt_trans Ordinal.omega0_pos hω
  have hlim : Order.IsSuccLimit γ :=
    (eval_isLimitBaseRF_iff hγδ hpos R B hBval).mp hlimit
  exact ⟨B, hBval, hω, hlim⟩

private theorem eval_reindex_one_vec {γ : Ordinal.{u}} (R : ZFSet.{u}) {n : ℕ}
    (φ : ReflFormula 1) (f : Fin 1 → Fin n) (env : Fin n → RankModel γ) :
    ReflEval γ R (φ.reindex f) env ↔ ReflEval γ R φ ![env (f 0)] := by
  rw [eval_reindex]
  have hfun : (fun i : Fin 1 => env (f i)) = ![env (f 0)] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  rw [hfun]

private theorem omega_le_add_nat_of_le {γ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ γ)
    (n : ℕ) : Ordinal.omega0 ≤ γ + (n : Ordinal.{u}) :=
  le_trans hω (le_add_of_nonneg_right (by simp))

private theorem truncSatReflSentence_right {R_ws : RelBuilder} {hws : RelWellScoped R_ws}
    {γ : Ordinal.{u}} {n c : ℕ} {R : ZFSet.{u}}
    (hω : Ordinal.omega0 ≤ γ) (hR : R ⊆ ZFSet.vonNeumann γ)
    (hsat : ReflSat (γ + ((n + 6 : ℕ) : Ordinal.{u})) R
      (truncSatReflSentence R_ws hws n c)) :
    TruncatedSat R_ws hws γ n R c := by
  have hs := hsat
  simp only [truncSatReflSentence, ReflSat, ReflEval] at hs
  rcases hs with ⟨_, hright⟩
  rcases hright with ⟨x0, hx0, hx1rest⟩
  rcases hx1rest with ⟨x1, hx1, hx2rest⟩
  rcases hx2rest with ⟨x2, hx2, hEval⟩
  simp only [snoc_vec0, snoc_vec1, snoc_vec2] at hx0 hx1 hx2 hEval
  have hx0' := (eval_isLevelDownRF_iff γ (n + 6) 5 (by omega) R x0).mp hx0
  have hx0val : x0.val = ZFSet.vonNeumann (γ + (n : Ordinal.{u})) := by
    simpa [show n + 6 - 1 - 5 = n by omega] using hx0'
  have hx1' := (eval_reindex_one_vec R (natConstRF c) ![1] ![x0, x1]).mp hx1
  have hx1val : x1.val = vnNat.{u} c := by
    have h := hx1'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    simpa [EvalVar] using (eval_natConstRF_iff (omega_le_add_nat_of_le hω (n + 6)) R c x1).mp h
  have hγδ : γ < γ + ((n + 6 : ℕ) : Ordinal.{u}) := by
    have hp : (0 : Ordinal.{u}) < ((n + 6 : ℕ) : Ordinal.{u}) := by
      exact_mod_cast (by omega : (0 : ℕ) < n + 6)
    exact lt_add_of_pos_right γ hp
  have hx2' := (eval_reindex_one_vec R isPredSetRF ![2] ![x0, x1, x2]).mp hx2
  have hx2val : x2.val = R := by
    have h := hx2'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at h
    simpa using (eval_isPredSetRF_iff hγδ hR x2).mp h
  have hEval' := (eval_reindex_three_vec R (satZeroRF R_ws hws) ![0, 1, 2]
    ![x0, x1, x2]).mp hEval
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at hEval'
  have hEval0 : ReflEval (γ + ((n + 6 : ℕ) : Ordinal.{u})) ∅
      (satZeroRF R_ws hws) ![x0, x1, x2] :=
    (eval_satZeroRF_rfree R ∅ x0 x1 x2).mp hEval'
  have hMmem : ZFSet.vonNeumann (γ + (n : Ordinal.{u})) ∈
      ZFSet.vonNeumann (γ + ((n + 6 : ℕ) : Ordinal.{u})) := by
    simpa [hx0val] using x0.property
  have hCmem : vnNat.{u} c ∈
      ZFSet.vonNeumann (γ + ((n + 6 : ℕ) : Ordinal.{u})) := by
    simpa [hx1val] using x1.property
  have hPmem : R ∈ ZFSet.vonNeumann (γ + ((n + 6 : ℕ) : Ordinal.{u})) := by
    simpa [hx2val] using x2.property
  refine ⟨hMmem, hCmem, hPmem, ?_⟩
  have hx0eq : x0 = ⟨ZFSet.vonNeumann (γ + (n : Ordinal.{u})), hMmem⟩ :=
    Subtype.ext hx0val
  have hx1eq : x1 = ⟨vnNat.{u} c, hCmem⟩ := Subtype.ext hx1val
  have hx2eq : x2 = ⟨R, hPmem⟩ := Subtype.ext hx2val
  simpa [hx0eq, hx1eq, hx2eq] using hEval0

theorem TI.truncatedSat_reflect {κ : Ordinal.{u}} (hκ : TI κ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    {n : ℕ} (hn : 1 ≤ n) {R : ZFSet.{u}} (hR : R ⊆ ZFSet.vonNeumann κ)
    (c : ℕ) (hSat : TruncatedSat R_ws hws κ n R c) :
    ∃ β < κ, Order.IsSuccLimit β ∧ Ordinal.omega0 < β ∧
      TruncatedSat R_ws hws β n (truncPred R β) c := by
  let δ : Ordinal.{u} := κ + ((n + 6 : ℕ) : Ordinal.{u})
  have hκδ : κ < δ := by
    dsimp [δ]
    have hp : (0 : Ordinal.{u}) < ((n + 6 : ℕ) : Ordinal.{u}) := by
      exact_mod_cast (by omega : (0 : ℕ) < n + 6)
    exact lt_add_of_pos_right κ hp
  have hωκ : Ordinal.omega0 < κ := omega0_lt_of_TI hκ
  have hωδ : Ordinal.omega0 ≤ δ :=
    le_trans hωκ.le (le_of_lt hκδ)
  have hVκδ : ZFSet.vonNeumann κ ∈ ZFSet.vonNeumann δ :=
    ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hκδ
  let B : RankModel δ := ⟨ZFSet.vonNeumann κ, hVκδ⟩
  rcases hSat with ⟨hM, hC, hP, hEval⟩
  let M0 : RankModel δ := ⟨ZFSet.vonNeumann (κ + (n : Ordinal.{u})), hM⟩
  let C0 : RankModel δ := ⟨vnNat.{u} c, hC⟩
  let P0 : RankModel δ := ⟨R, hP⟩
  have hEval0 : ReflEval δ ∅ (satZeroRF R_ws hws) ![M0, C0, P0] := by
    simpa [M0, C0, P0] using hEval
  have hsatκ : ReflSat δ R (truncSatReflSentence R_ws hws n c) := by
    simp only [truncSatReflSentence, ReflSat, ReflEval]
    constructor
    · refine ⟨B, ?_, ?_, ?_⟩
      · simp only [snoc_vec0]
        simpa [B] using (eval_isLevelDownRF_iff κ (n + 6) (n + 5) (by omega) R B).mpr (by
          simp [B])
      · simp only [snoc_vec0]
        exact (eval_hasOmegaInBaseRF_iff hκδ R B rfl).mpr hωκ
      · simp only [snoc_vec0]
        exact (eval_isLimitBaseRF_iff hκδ (lt_trans Ordinal.omega0_pos hωκ) R B rfl).mpr
          hκ.isSuccLimit
    · refine ⟨M0, ?_, C0, ?_, P0, ?_, ?_⟩
      · simp only [snoc_vec0]
        simpa [M0] using (eval_isLevelDownRF_iff κ (n + 6) 5 (by omega) R M0).mpr (by
          simp [M0])
      · simp only [snoc_vec0, snoc_vec1]
        exact (eval_reindex_one_vec R (natConstRF c) ![1] ![M0, C0]).mpr (by
          simpa using (eval_natConstRF_iff hωδ R c C0).mpr (by rfl))
      · simp only [snoc_vec0, snoc_vec1, snoc_vec2]
        exact (eval_reindex_one_vec R isPredSetRF ![2] ![M0, C0, P0]).mpr (by
          simpa using (eval_isPredSetRF_iff hκδ hR P0).mpr (by rfl))
      · simp only [snoc_vec0, snoc_vec1, snoc_vec2]
        exact (eval_reindex_three_vec R (satZeroRF R_ws hws) ![0, 1, 2]
          ![M0, C0, P0]).mpr (by
            simpa using (eval_satZeroRF_rfree R ∅ M0 C0 P0).mpr hEval0)
  rcases hκ (n + 6) (by omega) R hR (truncSatReflSentence R_ws hws n c) hsatκ with
    ⟨β, hβκ, hβsat⟩
  rcases truncSatReflSentence_left hβsat with ⟨Bβ, hBβ, hωβ, hlimβ⟩
  have hβR : truncPred R β ⊆ ZFSet.vonNeumann β :=
    truncPred_subset_vonNeumann R β
  have hSatβ : TruncatedSat R_ws hws β n (truncPred R β) c :=
    truncSatReflSentence_right hωβ.le hβR hβsat
  exact ⟨β, hβκ, hlimβ, hωβ, hSatβ⟩

def isPowersetIterRF : ReflFormula 3 :=
  .ex (.conj
    (.all (.all (.all (.imp (graphMapsRF.reindex ![3, 4, 5])
      (.imp (graphMapsRF.reindex ![3, 4, 6]) (.eq 5 6))))))
    (.conj
      (.ex (.conj (isEmptyRF.reindex ![4]) (graphMapsRF.reindex ![3, 4, 0])))
      (.conj
        (.all (.imp (.mem 4 1)
          (.all (.imp (succRF.reindex ![4, 5])
            (.all (.imp (graphMapsRF.reindex ![3, 4, 6])
              (.ex (.conj (graphMapsRF.reindex ![3, 5, 7])
                (isPowersetRF.reindex ![6, 7])))))))))
        (graphMapsRF.reindex ![3, 1, 2]))))

private noncomputable def powersetChainGraph (β : Ordinal.{u}) : ℕ → ZFSet.{u}
  | n => ZFSet.sep
      (fun z => ∃ i : ℕ, i ≤ n ∧
        z = ZFSet.pair (vnNat.{u} i)
          (ZFSet.vonNeumann (β + (i : Ordinal.{u}))))
      (ZFSet.vonNeumann (β + (n : Ordinal.{u}) + 3))

private theorem mem_powersetChainGraph_iff {β : Ordinal.{u}} {z : ZFSet.{u}} {n : ℕ} :
    z ∈ powersetChainGraph β n ↔
      z ∈ ZFSet.vonNeumann (β + (n : Ordinal.{u}) + 3) ∧
        ∃ i : ℕ, i ≤ n ∧
          z = ZFSet.pair (vnNat.{u} i)
            (ZFSet.vonNeumann (β + (i : Ordinal.{u}))) := by
  simp only [powersetChainGraph, ZFSet.mem_sep]

private theorem rank_pair_le_add_two_omega (x y : ZFSet.{u}) :
    ZFSet.rank (ZFSet.pair x y) ≤ max (ZFSet.rank x) (ZFSet.rank y) + 2 := by
  rw [ZFSet.rank_le_iff]
  intro z hz
  have hz' : z = {x} ∨ z = {x, y} := by
    simpa only [ZFSet.pair, ZFSet.mem_pair] using hz
  have hlt : max (ZFSet.rank x) (ZFSet.rank y) + 1 <
      max (ZFSet.rank x) (ZFSet.rank y) + 2 := add_lt_add_right one_lt_two _
  have hx : ZFSet.rank x + 1 < max (ZFSet.rank x) (ZFSet.rank y) + 2 :=
    (add_le_add_left (le_max_left _ _) 1).trans_lt hlt
  have hy : ZFSet.rank y + 1 < max (ZFSet.rank x) (ZFSet.rank y) + 2 :=
    (add_le_add_left (le_max_right _ _) 1).trans_lt hlt
  rcases hz' with rfl | rfl
  · rw [ZFSet.rank_singleton, Order.succ_eq_add_one]
    exact hx
  · rw [ZFSet.rank_pair, Order.succ_eq_add_one, Order.succ_eq_add_one]
    exact max_lt hx hy

private theorem pair_mem_powersetChainGraph {β : Ordinal.{u}} {i n : ℕ} (hin : i ≤ n) :
    ZFSet.pair (vnNat.{u} i) (ZFSet.vonNeumann (β + (i : Ordinal.{u}))) ∈
      powersetChainGraph β n := by
  rw [mem_powersetChainGraph_iff]
  refine ⟨?_, i, hin, rfl⟩
  rw [ZFSet.mem_vonNeumann]
  have hr := rank_pair_le_add_two_omega (vnNat.{u} i)
    (ZFSet.vonNeumann (β + (i : Ordinal.{u})))
  rw [rank_vnNat, ZFSet.rank_vonNeumann] at hr
  have hmax : max (i : Ordinal.{u}) (β + (i : Ordinal.{u})) =
      β + (i : Ordinal.{u}) := by
    apply max_eq_right
    exact le_add_left (le_refl (i : Ordinal.{u}))
  rw [hmax] at hr
  have hle : β + (i : Ordinal.{u}) ≤ β + (n : Ordinal.{u}) := by
    have hiO : (i : Ordinal.{u}) ≤ (n : Ordinal.{u}) := by exact_mod_cast hin
    exact add_le_add_right hiO β
  have hlt : β + (n : Ordinal.{u}) + 2 < β + (n : Ordinal.{u}) + 3 := by
    apply add_lt_add_right
    exact_mod_cast (by omega : 2 < 3)
  exact lt_of_le_of_lt (hr.trans (add_le_add_left hle 2)) hlt

private theorem powersetChainGraph_mem_vonNeumann {β δ : Ordinal.{u}} {n : ℕ}
    (hδ : β + ((n + 4 : ℕ) : Ordinal.{u}) ≤ δ) :
    powersetChainGraph β n ∈ ZFSet.vonNeumann δ := by
  have hsub : powersetChainGraph β n ⊆
      ZFSet.vonNeumann (β + (n : Ordinal.{u}) + 3) := by
    intro z hz
    exact (mem_powersetChainGraph_iff.mp hz).1
  have hmem : powersetChainGraph β n ∈
      ZFSet.vonNeumann (β + (n : Ordinal.{u}) + 3 + 1) :=
    subset_vonNeumann_iff_mem_add_one.mp hsub
  have hle : β + (n : Ordinal.{u}) + 3 + 1 ≤ δ := by
    have h4 : (3 : Ordinal.{u}) + 1 = 4 := rfl
    have hδ' : β + (n : Ordinal.{u}) + 4 ≤ δ := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hδ
    calc
      β + (n : Ordinal.{u}) + 3 + 1 = β + (n : Ordinal.{u}) + 4 := by
        rw [add_assoc, h4]
      _ ≤ δ := hδ'
  exact ZFSet.vonNeumann_subset_of_le hle hmem

private theorem eval_graphMaps_chain_iff {β δ : Ordinal.{u}} {n : ℕ}
    (_hδ : β + ((n + 4 : ℕ) : Ordinal.{u}) ≤ δ) (R : ZFSet.{u})
    (G : RankModel δ) (hG : G.val = powersetChainGraph β n)
    (i x : RankModel δ) :
    ReflEval δ R graphMapsRF ![G, i, x] ↔
      ∃ k : ℕ, k ≤ n ∧ i.val = vnNat.{u} k ∧
        x.val = ZFSet.vonNeumann (β + (k : Ordinal.{u})) := by
  rw [eval_graphMapsRF_iff]
  constructor
  · intro hp
    rw [hG] at hp
    rcases (mem_powersetChainGraph_iff.mp hp).2 with ⟨k, hk, heq⟩
    have hinj := ZFSet.pair_inj.mp heq
    exact ⟨k, hk, hinj.1, hinj.2⟩
  · rintro ⟨k, hk, hik, hxk⟩
    rw [hG, hik, hxk]
    exact pair_mem_powersetChainGraph hk

private theorem mem_vnNat_iff_omega {m : ℕ} {z : ZFSet.{u}} :
    z ∈ vnNat.{u} m ↔ ∃ j < m, z = vnNat.{u} j := by
  constructor
  · intro hz
    rw [vnNat, Ordinal.mem_toZFSet_iff] at hz
    rcases hz with ⟨a, ha, rfl⟩
    have haω : a < Ordinal.omega0.{u} :=
      ha.trans (Ordinal.natCast_lt_omega0 m)
    rcases Ordinal.lt_omega0.1 haω with ⟨j, rfl⟩
    refine ⟨j, ?_, rfl⟩
    exact_mod_cast ha
  · rintro ⟨j, hj, rfl⟩
    rw [vnNat_mem_iff]
    exact hj

private theorem insert_vnNat_self (k : ℕ) :
    insert (vnNat.{u} k) (vnNat.{u} k) = vnNat.{u} (k + 1) := by
  rw [vnNat_succ]
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_union, ZFSet.mem_singleton]
  tauto

private theorem snoc_vec4 {α : Type*} (a b c d e : α) :
    (Fin.snoc (α := fun _ => α) (![a, b, c, d] : Fin 4 → α) e) =
      ![a, b, c, d, e] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin4_1]
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp [snoc_fin4_2]
      · intro l
        refine Fin.cases ?_ ?_ l
        · simp [snoc_fin4_3]
        · intro m
          refine Fin.cases ?_ ?_ m
          · simp [snoc_fin4_4]
          · intro q
            exact Fin.elim0 q

private theorem snoc_fin6_0 {α : Type*} (e : Fin 6 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := by
  rw [show (0 : Fin 7) = (0 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin6_1 {α : Type*} (e : Fin 6 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = e 1 := by
  rw [show (1 : Fin 7) = (1 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin6_2 {α : Type*} (e : Fin 6 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 2 = e 2 := by
  rw [show (2 : Fin 7) = (2 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin6_3 {α : Type*} (e : Fin 6 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 3 = e 3 := by
  rw [show (3 : Fin 7) = (3 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin6_4 {α : Type*} (e : Fin 6 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 4 = e 4 := by
  rw [show (4 : Fin 7) = (4 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin6_5 {α : Type*} (e : Fin 6 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 5 = e 5 := by
  rw [show (5 : Fin 7) = (5 : Fin 6).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin6_6 {α : Type*} (e : Fin 6 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 6 = x := by
  rw [show (6 : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last]
private theorem snoc_fin7_0 {α : Type*} (e : Fin 7 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := by
  rw [show (0 : Fin 8) = (0 : Fin 7).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin7_1 {α : Type*} (e : Fin 7 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = e 1 := by
  rw [show (1 : Fin 8) = (1 : Fin 7).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin7_2 {α : Type*} (e : Fin 7 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 2 = e 2 := by
  rw [show (2 : Fin 8) = (2 : Fin 7).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin7_3 {α : Type*} (e : Fin 7 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 3 = e 3 := by
  rw [show (3 : Fin 8) = (3 : Fin 7).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin7_4 {α : Type*} (e : Fin 7 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 4 = e 4 := by
  rw [show (4 : Fin 8) = (4 : Fin 7).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin7_5 {α : Type*} (e : Fin 7 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 5 = e 5 := by
  rw [show (5 : Fin 8) = (5 : Fin 7).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin7_6 {α : Type*} (e : Fin 7 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 6 = e 6 := by
  rw [show (6 : Fin 8) = (6 : Fin 7).castSucc from rfl, Fin.snoc_castSucc]
private theorem snoc_fin7_7 {α : Type*} (e : Fin 7 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 7 = x := by
  rw [show (7 : Fin 8) = Fin.last 7 from rfl, Fin.snoc_last]
private theorem snoc_vec5 {α : Type*} (a b c d e f : α) :
    (Fin.snoc (α := fun _ => α) (![a, b, c, d, e] : Fin 5 → α) f) = ![a, b, c, d, e, f] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin5_1]
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp [snoc_fin5_2]
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp [snoc_fin5_3]
        · intro j
          refine Fin.cases ?_ ?_ j
          · simp [snoc_fin5_4]
          · intro j
            refine Fin.cases ?_ ?_ j
            · simp [snoc_fin5_5]
            · intro k
              exact Fin.elim0 k
private theorem snoc_vec6 {α : Type*} (a b c d e f g : α) :
    (Fin.snoc (α := fun _ => α) (![a, b, c, d, e, f] : Fin 6 → α) g) = ![a, b, c, d, e, f, g] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin6_1]
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp [snoc_fin6_2]
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp [snoc_fin6_3]
        · intro j
          refine Fin.cases ?_ ?_ j
          · simp [snoc_fin6_4]
          · intro j
            refine Fin.cases ?_ ?_ j
            · simp [snoc_fin6_5]
            · intro j
              refine Fin.cases ?_ ?_ j
              · simp [snoc_fin6_6]
              · intro k
                exact Fin.elim0 k
private theorem snoc_vec7 {α : Type*} (a b c d e f g h : α) :
    (Fin.snoc (α := fun _ => α) (![a, b, c, d, e, f, g] : Fin 7 → α) h) =
      ![a, b, c, d, e, f, g, h] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin7_1]
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp [snoc_fin7_2]
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp [snoc_fin7_3]
        · intro j
          refine Fin.cases ?_ ?_ j
          · simp [snoc_fin7_4]
          · intro j
            refine Fin.cases ?_ ?_ j
            · simp [snoc_fin7_5]
            · intro j
              refine Fin.cases ?_ ?_ j
              · simp [snoc_fin7_6]
              · intro j
                refine Fin.cases ?_ ?_ j
                · simp [snoc_fin7_7]
                · intro k
                  exact Fin.elim0 k

private theorem eval_reindex_two_vec {γ : Ordinal.{u}} (R : ZFSet.{u}) {n : ℕ}
    (φ : ReflFormula 2) (f : Fin 2 → Fin n) (env : Fin n → RankModel γ) :
    ReflEval γ R (φ.reindex f) env ↔
      ReflEval γ R φ ![env (f 0), env (f 1)] := by
  rw [eval_reindex]
  have hfun : (fun i : Fin 2 => env (f i)) = ![env (f 0), env (f 1)] := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        exact Fin.elim0 k
  rw [hfun]

private theorem eval_isPowersetIterRF_unfold {δ : Ordinal.{u}} (R : ZFSet.{u})
    (base N out : RankModel δ) :
    ReflEval δ R isPowersetIterRF ![base, N, out] ↔
      ∃ G : RankModel δ,
        (∀ (i x y : RankModel δ),
          ZFSet.pair i.val x.val ∈ G.val → ZFSet.pair i.val y.val ∈ G.val → x.val = y.val) ∧
        (∃ z : RankModel δ, z.val = ∅ ∧
          ZFSet.pair z.val base.val ∈ G.val) ∧
        (∀ (i : RankModel δ), i.val ∈ N.val → ∀ (j : RankModel δ),
          j.val = insert i.val i.val → ∀ (x : RankModel δ),
            ZFSet.pair i.val x.val ∈ G.val →
              ∃ y : RankModel δ, ZFSet.pair j.val y.val ∈ G.val ∧
                y.val = x.val.powerset) ∧
        ZFSet.pair N.val out.val ∈ G.val := by
  simp only [isPowersetIterRF, ReflEval, ReflFormula.all, ReflFormula.imp]
  classical
  push Not
  simp only [eval_reindex_three_vec, eval_reindex_two_vec, eval_reindex_one_vec,
    eval_graphMapsRF_iff, eval_isPowersetRF_iff, eval_succRF_iff,
    eval_isEmptyRF_iff, snoc_vec3, snoc_vec4, snoc_vec5, snoc_vec6, snoc_vec7,
    Matrix.cons_val]

theorem eval_isPowersetIterRF_iff {β δ : Ordinal.{u}} {n : ℕ}
    (hδ : β + ((n + 4 : ℕ) : Ordinal.{u}) ≤ δ) (R : ZFSet.{u})
    (base N out : RankModel δ) (hbase : base.val = ZFSet.vonNeumann β)
    (hN : N.val = vnNat.{u} n) :
    ReflEval δ R isPowersetIterRF ![base, N, out] ↔
      out.val = ZFSet.vonNeumann (β + (n : Ordinal.{u})) := by
  rw [eval_isPowersetIterRF_unfold]
  constructor
  · rintro ⟨G, huniq, hstart, hstep, hend⟩
    have hchain : ∀ k ≤ n, ∃ x : RankModel δ,
        x.val = ZFSet.vonNeumann (β + (k : Ordinal.{u})) ∧
          ZFSet.pair (vnNat.{u} k) x.val ∈ G.val := by
      intro k hk
      induction k with
      | zero =>
          rcases hstart with ⟨z, hz, hpair⟩
          refine ⟨base, ?_, ?_⟩
          · simpa using hbase
          · rw [vnNat_zero]
            simpa [hz] using hpair
      | succ k ih =>
          have hklt : k < n := by omega
          rcases ih (by omega : k ≤ n) with ⟨x, hxval, hxgraph⟩
          have hkn : vnNat.{u} k ∈ N.val := by
            rw [hN]
            exact (mem_vnNat_iff_omega).mpr ⟨k, hklt, rfl⟩
          have hiV : vnNat.{u} k ∈ ZFSet.vonNeumann δ :=
            mem_vonNeumann_of_mem N.property hkn
          have hk1le : k + 1 ≤ n := by omega
          have hk1ord : ((k + 1 : ℕ) : Ordinal.{u}) ≤ (n : Ordinal.{u}) := by
            exact_mod_cast hk1le
          have hnlt : (n : Ordinal.{u}) < β + ((n + 4 : ℕ) : Ordinal.{u}) := by
            have h4lt : (n : Ordinal.{u}) < ((n + 4 : ℕ) : Ordinal.{u}) := by
              exact_mod_cast (by omega : n < n + 4)
            have hle4 : ((n + 4 : ℕ) : Ordinal.{u}) ≤
                β + ((n + 4 : ℕ) : Ordinal.{u}) :=
              le_add_left (le_refl ((n + 4 : ℕ) : Ordinal.{u}))
            exact lt_of_lt_of_le h4lt hle4
          have hjV : vnNat.{u} (k + 1) ∈ ZFSet.vonNeumann δ := by
            rw [vnNat_mem_vonNeumann_iff]
            exact lt_of_lt_of_le (lt_of_le_of_lt hk1ord hnlt) hδ
          let i : RankModel δ := ⟨vnNat.{u} k, hiV⟩
          let j : RankModel δ := ⟨vnNat.{u} (k + 1), hjV⟩
          have hji : j.val = insert i.val i.val := by
            dsimp [i, j]
            exact (insert_vnNat_self k).symm
          rcases hstep i hkn j hji x hxgraph with ⟨y, hygraph, hyp⟩
          refine ⟨y, ?_, hygraph⟩
          rw [hyp, hxval, ← ZFSet.vonNeumann_add_one]
          congr 1
          simp only [Nat.cast_add, Nat.cast_one, add_assoc]
    rcases hchain n le_rfl with ⟨x, hxval, hxgraph⟩
    have hxgraph' : ZFSet.pair N.val x.val ∈ G.val := by
      simpa [hN] using hxgraph
    have houtx := huniq N out x hend hxgraph'
    rw [houtx, hxval]
  · intro hout
    have hGV : powersetChainGraph β n ∈ ZFSet.vonNeumann δ :=
      powersetChainGraph_mem_vonNeumann hδ
    let G : RankModel δ := ⟨powersetChainGraph β n, hGV⟩
    refine ⟨G, ?_, ?_, ?_, ?_⟩
    · intro i x y hx hy
      have hx' := (eval_graphMaps_chain_iff hδ R G rfl i x).mp
        ((eval_graphMapsRF_iff δ R G i x).mpr hx)
      have hy' := (eval_graphMaps_chain_iff hδ R G rfl i y).mp
        ((eval_graphMapsRF_iff δ R G i y).mpr hy)
      rcases hx' with ⟨k, hk, hik, hxk⟩
      rcases hy' with ⟨l, hl, hil, hyl⟩
      have hkl : k = l := vnNat_injective (by rw [← hik, ← hil])
      rw [hxk, hyl, hkl]
    · have h0lt : (0 : Ordinal.{u}) < δ := by
        have hp : (0 : Ordinal.{u}) < β + ((n + 4 : ℕ) : Ordinal.{u}) := by
          exact lt_of_lt_of_le (by exact_mod_cast (by omega : (0 : ℕ) < n + 4))
            (le_add_of_nonneg_left (by simp))
        exact lt_of_lt_of_le hp hδ
      have h0V : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann δ := by
        rw [← vnNat_zero]
        exact (vnNat_mem_vonNeumann_iff 0 δ).mpr (by simpa using h0lt)
      let z : RankModel δ := ⟨∅, h0V⟩
      refine ⟨z, rfl, ?_⟩
      dsimp [G, z]
      have hp := pair_mem_powersetChainGraph (β := β) (i := 0) (n := n) (Nat.zero_le n)
      simpa [vnNat_zero, hbase] using hp
    · intro i hi j hj x hx
      have hx' := (eval_graphMaps_chain_iff hδ R G rfl i x).mp
        ((eval_graphMapsRF_iff δ R G i x).mpr hx)
      rcases hx' with ⟨k, hk, hik, hxk⟩
      have hikN : vnNat.{u} k ∈ N.val := by simpa [hik] using hi
      rw [hN] at hikN
      have hklt : k < n := (vnNat_mem_iff k n).mp hikN
      have hk1n : k + 1 ≤ n := by omega
      have hV : ZFSet.vonNeumann (β + ((k + 1 : ℕ) : Ordinal.{u})) ∈
          ZFSet.vonNeumann δ := by
        rw [ZFSet.mem_vonNeumann]
        refine lt_of_lt_of_le ?_ hδ
        rw [ZFSet.rank_vonNeumann]
        apply add_lt_add_right
        exact_mod_cast (by omega : k + 1 < n + 4)
      let y : RankModel δ := ⟨ZFSet.vonNeumann (β + ((k + 1 : ℕ) : Ordinal.{u})), hV⟩
      refine ⟨y, ?_, ?_⟩
      · have hgr : ZFSet.pair (vnNat.{u} (k + 1)) y.val ∈ G.val := by
          dsimp [G, y]
          exact pair_mem_powersetChainGraph hk1n
        rw [hj, hik, insert_vnNat_self k]
        exact hgr
      · dsimp [y]
        rw [hxk]
        rw [← ZFSet.vonNeumann_add_one]
        congr 1
        simp only [Nat.cast_add, Nat.cast_one, add_assoc]
    · dsimp [G]
      rw [hN, hout]
      exact pair_mem_powersetChainGraph (β := β) (i := n) (n := n) le_rfl

def hasTruncSatAtRF (R_ws : RelBuilder) (hws : RelWellScoped R_ws) : ReflFormula 4 :=
  .ex (.ex (.conj (isPowersetIterRF.reindex ![0, 1, 4])
    (.conj (powerset6RF.reindex ![4, 5])
      ((relativizeToLast (satZeroRF R_ws hws)).reindex ![4, 2, 3, 5]))))

private theorem eval_reindex_four_vec {γ : Ordinal.{u}} (R : ZFSet.{u}) {n : ℕ}
    (φ : ReflFormula 4) (f : Fin 4 → Fin n) (env : Fin n → RankModel γ) :
    ReflEval γ R (φ.reindex f) env ↔
      ReflEval γ R φ ![env (f 0), env (f 1), env (f 2), env (f 3)] := by
  rw [eval_reindex]
  have hfun : (fun i : Fin 4 => env (f i)) =
      ![env (f 0), env (f 1), env (f 2), env (f 3)] := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        refine Fin.cases ?_ ?_ k
        · rfl
        · intro l
          refine Fin.cases ?_ ?_ l
          · rfl
          · intro m
            exact Fin.elim0 m
  rw [hfun]

theorem eval_hasTruncSatAtRF_iff {β δ : Ordinal.{u}} {n c : ℕ}
    {R_ws : RelBuilder} {hws : RelWellScoped R_ws} {P : ZFSet.{u}}
    (hω : Ordinal.omega0 ≤ β)
    (hβn6 : β + ((n + 6 : ℕ) : Ordinal.{u}) < δ)
    (Vbase N C Rv : RankModel δ)
    (hVbase : Vbase.val = ZFSet.vonNeumann β)
    (hN : N.val = vnNat.{u} n) (hC : C.val = vnNat.{u} c)
    (hRv : Rv.val = P)
    (hP1 : P ∈ ZFSet.vonNeumann (β + 1)) :
    ReflEval δ ∅ (hasTruncSatAtRF R_ws hws) ![Vbase, N, C, Rv] ↔
      TruncatedSat R_ws hws β n P c := by
  have hR : P ⊆ ZFSet.vonNeumann β := by
    have h := hP1
    rw [ZFSet.vonNeumann_add_one] at h
    exact ZFSet.mem_powerset.mp h
  have hPδ : P ∈ ZFSet.vonNeumann (β + ((n + 6 : ℕ) : Ordinal.{u})) :=
    subset_mem_vonNeumann_succ (r := n + 5) hR
  have hδ34 : β + ((n + 4 : ℕ) : Ordinal.{u}) ≤ δ := by
    apply le_of_lt
    apply lt_of_le_of_lt _ hβn6
    apply add_le_add_right
    exact_mod_cast (by omega : n + 4 ≤ n + 6)
  have hξ6 : β + (n : Ordinal.{u}) + 6 < δ := by
    simpa [Nat.cast_add, add_assoc] using hβn6
  simp only [hasTruncSatAtRF, ReflEval, snoc_vec4, snoc_vec5]
  constructor
  · rintro ⟨M, A, h1, h2, h3⟩
    have h1' := (eval_reindex_three_vec (∅ : ZFSet.{u}) isPowersetIterRF ![0, 1, 4]
      ![Vbase, N, C, Rv, M, A]).mp h1
    simp only [Matrix.cons_val] at h1'
    have hMval : M.val = ZFSet.vonNeumann (β + (n : Ordinal.{u})) :=
      (eval_isPowersetIterRF_iff hδ34 ∅ Vbase N M hVbase hN).mp h1'
    have h2' := (eval_reindex_two_vec (∅ : ZFSet.{u}) powerset6RF ![4, 5]
      ![Vbase, N, C, Rv, M, A]).mp h2
    simp only [Matrix.cons_val] at h2'
    have hAval : A.val = ZFSet.vonNeumann (β + ((n + 6 : ℕ) : Ordinal.{u})) := by
      have hA := (eval_powersetN_iff hξ6 ∅ M A hMval).mp h2'
      simpa [Nat.cast_add, add_assoc] using hA
    have h3' := (eval_reindex_four_vec (∅ : ZFSet.{u})
      (relativizeToLast (satZeroRF R_ws hws)) ![4, 2, 3, 5]
      ![Vbase, N, C, Rv, M, A]).mp h3
    simp only [Matrix.cons_val] at h3'
    exact (truncatedSat_iff_relativizeToLast hβn6 hω hPδ M C Rv A
      hMval hC hRv hAval).mp h3'
  · intro hts
    have hts' := hts
    rcases hts with ⟨hMmem, hCmem, hPmem, hEval⟩
    have hMmemδ : ZFSet.vonNeumann (β + (n : Ordinal.{u})) ∈ ZFSet.vonNeumann δ :=
      ZFSet.vonNeumann_subset_of_le hβn6.le hMmem
    let M : RankModel δ := ⟨ZFSet.vonNeumann (β + (n : Ordinal.{u})), hMmemδ⟩
    have hA_mem : ZFSet.vonNeumann (β + ((n + 6 : ℕ) : Ordinal.{u})) ∈
        ZFSet.vonNeumann δ := ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hβn6
    let A : RankModel δ :=
      ⟨ZFSet.vonNeumann (β + ((n + 6 : ℕ) : Ordinal.{u})), hA_mem⟩
    have hMval : M.val = ZFSet.vonNeumann (β + (n : Ordinal.{u})) := rfl
    have hAval : A.val = ZFSet.vonNeumann (β + ((n + 6 : ℕ) : Ordinal.{u})) := rfl
    have h3 : ReflEval δ ∅ (relativizeToLast (satZeroRF R_ws hws)) ![M, C, Rv, A] :=
      (truncatedSat_iff_relativizeToLast hβn6 hω hPδ M C Rv A
        hMval hC hRv hAval).mpr hts'
    have h1 : ReflEval δ ∅ isPowersetIterRF ![Vbase, N, M] :=
      (eval_isPowersetIterRF_iff hδ34 ∅ Vbase N M hVbase hN).mpr hMval
    have h2 : ReflEval δ ∅ powerset6RF ![M, A] := by
      apply (eval_powersetN_iff hξ6 ∅ M A hMval).mpr
      simpa [Nat.cast_add, add_assoc] using hAval
    refine ⟨M, A, ?_, ?_, ?_⟩
    · exact (eval_reindex_three_vec (∅ : ZFSet.{u}) isPowersetIterRF ![0, 1, 4]
        ![Vbase, N, C, Rv, M, A]).mpr (by simpa using h1)
    · exact (eval_reindex_two_vec (∅ : ZFSet.{u}) powerset6RF ![4, 5]
        ![Vbase, N, C, Rv, M, A]).mpr (by simpa using h2)
    · exact (eval_reindex_four_vec (∅ : ZFSet.{u})
        (relativizeToLast (satZeroRF R_ws hws)) ![4, 2, 3, 5]
        ![Vbase, N, C, Rv, M, A]).mpr (by simpa using h3)

def betaReflectClauseRF (R_ws : RelBuilder) (hws : RelWellScoped R_ws) : ReflFormula 4 :=
  .ex (.conj (.mem 4 0)
    (.conj (isLimitOrdRF.reindex ![4])
      (.ex (.conj (isVonNeumannRF.reindex ![4, 5])
        (.conj (hasOmegaInBaseRF.reindex ![5])
          (.ex (.conj (isInterRF.reindex ![6, 2, 5])
            ((hasTruncSatAtRF R_ws hws).reindex ![5, 1, 3, 6]))))))))

private theorem isSuccLimit_add_nat_lt {lam : Ordinal.{u}} (hlim : Order.IsSuccLimit lam)
    {β : Ordinal.{u}} (hβ : β < lam) (k : ℕ) : β + (k : Ordinal.{u}) < lam := by
  induction k with
  | zero => simpa using hβ
  | succ k ih =>
      have hs : Order.succ (β + (k : Ordinal.{u})) < lam := hlim.succ_lt ih
      simpa [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_assoc] using hs

private theorem eval_betaReflectClauseRF_iff {lamo : Ordinal.{u}}
    (hlim : Order.IsSuccLimit lamo)
    {R_ws : RelBuilder} {hws : RelWellScoped R_ws} {n c : ℕ} {P : ZFSet.{u}}
    (Lam N Rv C : RankModel (lamo + Ordinal.omega0))
    (hLam : Lam.val = lamo.toZFSet) (hN : N.val = vnNat.{u} n)
    (hRv : Rv.val = P) (hC : C.val = vnNat.{u} c)
    (_hP : P ⊆ ZFSet.vonNeumann lamo) :
    ReflEval (lamo + Ordinal.omega0) ∅ (betaReflectClauseRF R_ws hws)
        ![Lam, N, Rv, C] ↔
      ∃ β < lamo, Order.IsSuccLimit β ∧ Ordinal.omega0 < β ∧
        TruncatedSat R_ws hws β n (truncPred P β) c := by
  let δ := lamo + Ordinal.omega0
  have hlamδ : lamo < δ := lt_add_of_pos_right lamo Ordinal.omega0_pos
  have hlamle : lamo ≤ δ := le_of_lt hlamδ
  simp only [betaReflectClauseRF, ReflEval, snoc_vec4, snoc_vec5, snoc_vec6]
  simp only [Matrix.cons_val, eval_reindex_one_vec, eval_reindex_two_vec, eval_reindex_three_vec,
    eval_reindex_four_vec]
  constructor
  · rintro ⟨b, hbLam, hbLim, Vb, hbVN, hbOm, Rb, hbInter, hbTrunc⟩
    have hbLimE := (eval_isLimitOrdRF_iff δ ∅ b).mp hbLim
    rcases isOrdSet_iff_exists_toZFSet.mp hbLimE.1 with ⟨β, hβval⟩
    have hβrank : β = b.val.rank := by rw [hβval, Ordinal.rank_toZFSet]
    have hβlim : Order.IsSuccLimit β := by rw [hβrank]; exact hbLimE.2
    have hβlt : β < lamo := by
      apply Ordinal.toZFSet_mem_toZFSet_iff.mp
      simpa [hLam, hβval] using hbLam
    have hβδ : β < δ := lt_of_lt_of_le hβlt hlamle
    have hβ4δ : β + 4 ≤ δ := by
      have h := isSuccLimit_add_nat_lt hlim hβlt 4
      exact le_of_lt (lt_of_lt_of_le h hlamle)
    have hVbval : Vb.val = ZFSet.vonNeumann β :=
      (eval_isVonNeumannRF_iff hβ4δ ∅ b Vb hβval).mp hbVN
    have hβω : Ordinal.omega0 < β :=
      (eval_hasOmegaInBaseRF_iff hβδ ∅ Vb hVbval).mp hbOm
    have hRbval : Rb.val = truncPred P β := by
      have hi := (eval_isInterRF_iff ∅ Rb Rv Vb hVbval).mp hbInter
      simpa [hRv] using hi
    have hβ6δ : β + ((n + 6 : ℕ) : Ordinal.{u}) < δ :=
      lt_of_lt_of_le (isSuccLimit_add_nat_lt hlim hβlt (n + 6)) hlamle
    have hP1 : truncPred P β ∈ ZFSet.vonNeumann (β + 1) :=
      subset_vonNeumann_iff_mem_add_one.mp (truncPred_subset_vonNeumann P β)
    have hTS := (eval_hasTruncSatAtRF_iff hβω.le hβ6δ Vb N C Rb hVbval hN hC hRbval hP1).mp hbTrunc
    exact ⟨β, hβlt, hβlim, hβω, hTS⟩
  · rintro ⟨β, hβlt, hβlim, hβω, hTS⟩
    have hβδ : β < δ := lt_of_lt_of_le hβlt hlamle
    have hβ4δ : β + 4 ≤ δ := by
      exact le_of_lt (lt_of_lt_of_le (isSuccLimit_add_nat_lt hlim hβlt 4) hlamle)
    have hβ6δ : β + ((n + 6 : ℕ) : Ordinal.{u}) < δ :=
      lt_of_lt_of_le (isSuccLimit_add_nat_lt hlim hβlt (n + 6)) hlamle
    have hβ1δ : β + 1 < δ := by
      have h := hlim.succ_lt hβlt
      rw [Order.succ_eq_add_one] at h
      exact lt_of_lt_of_le h hlamle
    let b : RankModel δ := ⟨β.toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact hβδ⟩
    let Vb : RankModel δ := ⟨ZFSet.vonNeumann β,
      ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hβδ⟩
    let Rb : RankModel δ := ⟨truncPred P β,
      ZFSet.vonNeumann_subset_of_le (le_of_lt hβ1δ)
        (subset_vonNeumann_iff_mem_add_one.mp (truncPred_subset_vonNeumann P β))⟩
    have hVbval : Vb.val = ZFSet.vonNeumann β := rfl
    have hRbval : Rb.val = truncPred P β := rfl
    have hP1 : truncPred P β ∈ ZFSet.vonNeumann (β + 1) :=
      subset_vonNeumann_iff_mem_add_one.mp (truncPred_subset_vonNeumann P β)
    refine ⟨b, ?_, ?_, Vb, ?_, ?_, Rb, ?_, ?_⟩
    · rw [hLam]
      apply Ordinal.toZFSet_mem_toZFSet_iff.mpr
      exact hβlt
    · exact (eval_isLimitOrdRF_iff δ ∅ b).mpr
        ⟨isOrdSet_iff_exists_toZFSet.mpr ⟨β, rfl⟩, by simpa [b] using hβlim⟩
    · exact (eval_isVonNeumannRF_iff hβ4δ ∅ b Vb rfl).mpr hVbval
    · exact (eval_hasOmegaInBaseRF_iff hβδ ∅ Vb hVbval).mpr hβω
    · exact (eval_isInterRF_iff ∅ Rb Rv Vb hVbval).mpr (by rw [hRv])
    · exact (eval_hasTruncSatAtRF_iff hβω.le hβ6δ Vb N C Rb hVbval hN hC hRbval hP1).mpr hTS

def innerReflectRF (R_ws : RelBuilder) (hws : RelWellScoped R_ws) : ReflFormula 6 :=
  .imp ((hasTruncSatAtRF R_ws hws).reindex ![1, 3, 5, 4])
    ((betaReflectClauseRF R_ws hws).reindex ![0, 3, 4, 5])

def sepReflSentence (R_ws : RelBuilder) (hws : RelWellScoped R_ws) : ReflSentence :=
  .ex (.conj (isMaxLimitOrdRF.reindex ![0])
    (.ex (.conj (isVonNeumannRF.reindex ![0, 1])
      (.conj (hasOmegaInBaseRF.reindex ![1])
        (.ex (.conj (isPowersetRF.reindex ![1, 2])
          (.all (.imp (.conj (isNatRF.reindex ![3]) (.neg (isEmptyRF.reindex ![3])))
            (.all (.imp (.mem 4 2)
              (.all (.imp (isNatRF.reindex ![5]) (innerReflectRF R_ws hws)))))))))))))

private theorem isRFree_hasTruncSatAtRF (R_ws : RelBuilder) (hws : RelWellScoped R_ws) :
    (hasTruncSatAtRF R_ws hws).IsRFree = true := by
  have hIter : isPowersetIterRF.IsRFree = true := by rfl
  have hP6 : powerset6RF.IsRFree = true := by rfl
  have hRel : (relativizeToLast (satZeroRF R_ws hws)).IsRFree = true :=
    isRFree_relativizeToLast (satZeroRF_isRFree_omega R_ws hws)
  have r1 : (ReflFormula.reindex ((![0, 1, 4] : Fin 3 → Fin 6))
      isPowersetIterRF).IsRFree = true := isRFree_reindex _ _ hIter
  have r2 : (ReflFormula.reindex ((![4, 5] : Fin 2 → Fin 6))
      powerset6RF).IsRFree = true := isRFree_reindex _ _ hP6
  have r3 : (ReflFormula.reindex ((![4, 2, 3, 5] : Fin 4 → Fin 6))
      (relativizeToLast (satZeroRF R_ws hws))).IsRFree = true :=
    isRFree_reindex _ _ hRel
  dsimp only [hasTruncSatAtRF, ReflFormula.IsRFree]
  rw [r1, r2, r3]
  rfl

private theorem isRFree_betaReflectClauseRF (R_ws : RelBuilder) (hws : RelWellScoped R_ws) :
    (betaReflectClauseRF R_ws hws).IsRFree = true := by
  have hLim : isLimitOrdRF.IsRFree = true := by rfl
  have hVN : isVonNeumannRF.IsRFree = true := by rfl
  have hOm : hasOmegaInBaseRF.IsRFree = true := by rfl
  have hInter : isInterRF.IsRFree = true := by rfl
  have hHas := isRFree_hasTruncSatAtRF R_ws hws
  have r1 : (ReflFormula.reindex ((![4] : Fin 1 → Fin 5))
      isLimitOrdRF).IsRFree = true := isRFree_reindex _ _ hLim
  have r2 : (ReflFormula.reindex ((![4, 5] : Fin 2 → Fin 6))
      isVonNeumannRF).IsRFree = true := isRFree_reindex _ _ hVN
  have r3 : (ReflFormula.reindex ((![5] : Fin 1 → Fin 6))
      hasOmegaInBaseRF).IsRFree = true := isRFree_reindex _ _ hOm
  have r4 : (ReflFormula.reindex ((![6, 2, 5] : Fin 3 → Fin 7))
      isInterRF).IsRFree = true := isRFree_reindex _ _ hInter
  have r5 : (ReflFormula.reindex ((![5, 1, 3, 6] : Fin 4 → Fin 7))
      (hasTruncSatAtRF R_ws hws)).IsRFree = true := isRFree_reindex _ _ hHas
  dsimp only [betaReflectClauseRF, ReflFormula.IsRFree]
  rw [r1, r2, r3, r4, r5]
  rfl

theorem isRFree_sepReflSentence (R_ws : RelBuilder) (hws : RelWellScoped R_ws) :
    (sepReflSentence R_ws hws).IsRFree = true := by
  have hMax : isMaxLimitOrdRF.IsRFree = true := by rfl
  have hVN : isVonNeumannRF.IsRFree = true := by rfl
  have hOm : hasOmegaInBaseRF.IsRFree = true := by rfl
  have hPow : isPowersetRF.IsRFree = true := by rfl
  have hNat : isNatRF.IsRFree = true := by rfl
  have hEmp : isEmptyRF.IsRFree = true := by rfl
  have hHas := isRFree_hasTruncSatAtRF R_ws hws
  have hBeta := isRFree_betaReflectClauseRF R_ws hws
  have h1 : (ReflFormula.reindex ((![0] : Fin 1 → Fin 1))
      isMaxLimitOrdRF).IsRFree = true := isRFree_reindex _ _ hMax
  have h2 : (ReflFormula.reindex ((![0, 1] : Fin 2 → Fin 2))
      isVonNeumannRF).IsRFree = true := isRFree_reindex _ _ hVN
  have h3 : (ReflFormula.reindex ((![1] : Fin 1 → Fin 2))
      hasOmegaInBaseRF).IsRFree = true := isRFree_reindex _ _ hOm
  have h4 : (ReflFormula.reindex ((![1, 2] : Fin 2 → Fin 3))
      isPowersetRF).IsRFree = true := isRFree_reindex _ _ hPow
  have h5 : (ReflFormula.reindex ((![3] : Fin 1 → Fin 4))
      isNatRF).IsRFree = true := isRFree_reindex _ _ hNat
  have h6 : (ReflFormula.reindex ((![3] : Fin 1 → Fin 4))
      isEmptyRF).IsRFree = true := isRFree_reindex _ _ hEmp
  have h7 : (ReflFormula.reindex ((![5] : Fin 1 → Fin 6))
      isNatRF).IsRFree = true := isRFree_reindex _ _ hNat
  have h8 : (ReflFormula.reindex ((![1, 3, 5, 4] : Fin 4 → Fin 6))
      (hasTruncSatAtRF R_ws hws)).IsRFree = true := isRFree_reindex _ _ hHas
  have h9 : (ReflFormula.reindex ((![0, 3, 4, 5] : Fin 4 → Fin 6))
      (betaReflectClauseRF R_ws hws)).IsRFree = true := isRFree_reindex _ _ hBeta
  dsimp only [sepReflSentence, innerReflectRF, ReflFormula.IsRFree,
    ReflFormula.all, ReflFormula.imp]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rfl

private theorem refl_isLimitOrdRF_of_isMaxLimitOrdRF {δ : Ordinal.{u}}
    {R : ZFSet.{u}} {x : RankModel δ}
    (h : ReflEval δ R isMaxLimitOrdRF ![x]) :
    ReflEval δ R isLimitOrdRF ![x] := by
  dsimp only [isMaxLimitOrdRF, isMaxLimitOrdAt] at h
  exact h.1

theorem not_eval_isMaxLimitOrdRF_omega0 :
    ∀ x : RankModel (Ordinal.omega0.{u}),
      ¬ ReflEval (Ordinal.omega0.{u}) ∅ isMaxLimitOrdRF ![x] := by
  intro x h
  have hlim := (eval_isLimitOrdRF_iff Ordinal.omega0.{u} ∅ x).mp
    (refl_isLimitOrdRF_of_isMaxLimitOrdRF h)
  have hrank : x.val.rank < Ordinal.omega0.{u} := by
    simpa [ZFSet.mem_vonNeumann] using x.property
  exact (not_le_of_gt hrank) (Ordinal.omega0_le_of_isSuccLimit hlim.2)

private def castRankModel {α β : Ordinal.{u}} (h : α = β)
    (x : RankModel α) : RankModel β :=
  ⟨x.val, by rw [← h]; exact x.property⟩

private theorem eval_zero_castRankModel {α β : Ordinal.{u}} (h : α = β)
    (φ : Formula) (hφ : WellScoped 0 φ = true) (a : RankModel α) :
    Eval (@rankMem β) φ hφ (castRankModel h a) Fin.elim0 ↔
      Eval (@rankMem α) φ hφ a Fin.elim0 := by
  subst h
  have hc : castRankModel rfl a = a := Subtype.ext rfl
  rw [hc]

private theorem eval_innerReflectRF_iff {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) (hω : Ordinal.omega0 ≤ γ)
    {R_ws : RelBuilder} {hws : RelWellScoped R_ws} {n c : ℕ}
    (Lam V P N Y C : RankModel (γ + Ordinal.omega0))
    (hLam : Lam.val = γ.toZFSet)
    (hV : V.val = ZFSet.vonNeumann γ)
    (hN : N.val = vnNat.{u} n) (hY : Y.val ⊆ ZFSet.vonNeumann γ)
    (hC : C.val = vnNat.{u} c) :
    ReflEval (γ + Ordinal.omega0) ∅ (innerReflectRF R_ws hws)
        ![Lam, V, P, N, Y, C] ↔
      (TruncatedSat R_ws hws γ n Y.val c →
        ∃ β < γ, Order.IsSuccLimit β ∧ Ordinal.omega0 < β ∧
          TruncatedSat R_ws hws β n (truncPred Y.val β) c) := by
  let δ : Ordinal.{u} := γ + Ordinal.omega0
  have hβn6 : γ + ((n + 6 : ℕ) : Ordinal.{u}) < δ := by
    dsimp [δ]
    exact add_lt_add_right (Ordinal.natCast_lt_omega0 (n + 6)) γ
  have hY1 : Y.val ∈ ZFSet.vonNeumann (γ + 1) :=
    subset_vonNeumann_iff_mem_add_one.mp hY
  dsimp only [innerReflectRF]
  rw [eval_imp]
  have hA := eval_reindex_four_vec (∅ : ZFSet.{u}) (hasTruncSatAtRF R_ws hws)
    (![1, 3, 5, 4] : Fin 4 → Fin 6)
    (![Lam, V, P, N, Y, C] : Fin 6 → RankModel (γ + Ordinal.omega0))
  have hB := eval_reindex_four_vec (∅ : ZFSet.{u}) (betaReflectClauseRF R_ws hws)
    (![0, 3, 4, 5] : Fin 4 → Fin 6)
    (![Lam, V, P, N, Y, C] : Fin 6 → RankModel (γ + Ordinal.omega0))
  rw [hA, hB]
  simp only [Matrix.cons_val]
  rw [eval_hasTruncSatAtRF_iff (β := γ) (δ := γ + Ordinal.omega0)
      (n := n) (c := c) (R_ws := R_ws) (hws := hws) (P := Y.val)
      hω hβn6 V N C Y hV hN hC rfl hY1]
  rw [eval_betaReflectClauseRF_iff (lamo := γ) hlim (R_ws := R_ws) (hws := hws)
      (n := n) (c := c) (P := Y.val) Lam N Y C hLam hN rfl hC hY]

private theorem eval_sepReflSentence_forward {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ)
    {R_ws : RelBuilder} {hws : RelWellScoped R_ws}
    (h : ReflSat (γ + Ordinal.omega0) ∅ (sepReflSentence R_ws hws)) :
    Ordinal.omega0 < γ ∧
      ∀ (n : ℕ), 0 < n → ∀ (c : ℕ) (Y : RankModel (γ + Ordinal.omega0)),
        Y.val ⊆ ZFSet.vonNeumann γ →
        TruncatedSat R_ws hws γ n Y.val c →
          ∃ β < γ, Order.IsSuccLimit β ∧ Ordinal.omega0 < β ∧
            TruncatedSat R_ws hws β n (truncPred Y.val β) c := by
  simp only [sepReflSentence, ReflSat, ReflEval, eval_all, eval_imp,
    snoc_vec0, snoc_vec1, snoc_vec2, snoc_vec3, snoc_vec4, snoc_vec5,
    eval_reindex_one_vec, eval_reindex_two_vec, Matrix.cons_val] at h
  rcases h with ⟨Lam, hMax, V, hVN, hOmega, P, hPowerset, hAll⟩
  have hγδ : γ < γ + Ordinal.omega0 := lt_add_of_pos_right γ Ordinal.omega0_pos
  have hγ4δ : γ + 4 ≤ γ + Ordinal.omega0 := by
    apply add_le_add_right
    exact le_of_lt (Ordinal.natCast_lt_omega0 4)
  have hLam : Lam.val = γ.toZFSet :=
    (eval_isMaxLimitOrdRF_iff hlim hγδ le_rfl ∅ Lam).mp hMax
  have hV : V.val = ZFSet.vonNeumann γ :=
    (eval_isVonNeumannRF_iff hγ4δ ∅ Lam V hLam).mp hVN
  have hOm : Ordinal.omega0 < γ :=
    (eval_hasOmegaInBaseRF_iff hγδ ∅ V hV).mp hOmega
  have hPow : P.val = V.val.powerset :=
    (eval_isPowersetRF_iff ∅ V P).mp hPowerset
  refine ⟨hOm, ?_⟩
  intro n hn c Y hYsub hTS
  have hωδ : Ordinal.omega0 ≤ γ + Ordinal.omega0 :=
    le_trans hOm.le (le_add_of_nonneg_right (by simp))
  let N : RankModel (γ + Ordinal.omega0) :=
    ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le hωδ n⟩
  let C : RankModel (γ + Ordinal.omega0) :=
    ⟨vnNat.{u} c, vnNat_mem_vonNeumann_of_omega0_le hωδ c⟩
  have hNnat : ReflEval (γ + Ordinal.omega0) ∅ isNatRF ![N] :=
    (eval_isNatRF_iff (γ + Ordinal.omega0) ∅ N).mpr ⟨n, rfl⟩
  have hNnon : ¬ ReflEval (γ + Ordinal.omega0) ∅ isEmptyRF ![N] := by
    intro h
    have h0 : vnNat.{u} n = vnNat.{u} 0 := by
      simpa [N, vnNat_zero] using (eval_isEmptyRF_iff (γ + Ordinal.omega0) ∅ N).mp h
    have hn0 : n = 0 := by simpa using vnNat_injective h0
    omega
  have hYmem : Y.val ∈ P.val := by
    rw [hPow, hV, ZFSet.mem_powerset]
    exact hYsub
  have hCnat : ReflEval (γ + Ordinal.omega0) ∅ isNatRF ![C] :=
    (eval_isNatRF_iff (γ + Ordinal.omega0) ∅ C).mpr ⟨c, rfl⟩
  have hInner := hAll N ⟨hNnat, hNnon⟩ Y hYmem C hCnat
  exact (eval_innerReflectRF_iff hlim hOm.le Lam V P N Y C hLam hV rfl hYsub rfl).mp
    hInner hTS

private theorem eval_sepReflSentence_backward {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ)
    {R_ws : RelBuilder} {hws : RelWellScoped R_ws}
    (h : Ordinal.omega0 < γ ∧
      ∀ (n : ℕ), 0 < n → ∀ (c : ℕ) (Y : RankModel (γ + Ordinal.omega0)),
        Y.val ⊆ ZFSet.vonNeumann γ →
        TruncatedSat R_ws hws γ n Y.val c →
          ∃ β < γ, Order.IsSuccLimit β ∧ Ordinal.omega0 < β ∧
            TruncatedSat R_ws hws β n (truncPred Y.val β) c) :
    ReflSat (γ + Ordinal.omega0) ∅ (sepReflSentence R_ws hws) := by
  rcases h with ⟨hOm, hReflect⟩
  simp only [sepReflSentence, ReflSat, ReflEval, eval_all, eval_imp,
    snoc_vec0, snoc_vec1, snoc_vec2, snoc_vec3, snoc_vec4, snoc_vec5,
    eval_reindex_one_vec, eval_reindex_two_vec, Matrix.cons_val]
  have hγδ : γ < γ + Ordinal.omega0 := lt_add_of_pos_right γ Ordinal.omega0_pos
  have hγ4δ : γ + 4 ≤ γ + Ordinal.omega0 := by
    apply add_le_add_right
    exact le_of_lt (Ordinal.natCast_lt_omega0 4)
  have hγ1δ : γ + 1 < γ + Ordinal.omega0 := by
    apply add_lt_add_right
    simp
  let Lam : RankModel (γ + Ordinal.omega0) :=
    ⟨γ.toZFSet, by simp [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]⟩
  let V : RankModel (γ + Ordinal.omega0) :=
    ⟨ZFSet.vonNeumann γ, ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hγδ⟩
  let P : RankModel (γ + Ordinal.omega0) :=
    ⟨ZFSet.vonNeumann (γ + 1), ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hγ1δ⟩
  refine ⟨Lam, ?_, V, ?_, ?_, P, ?_, ?_⟩
  · exact (eval_isMaxLimitOrdRF_iff hlim hγδ le_rfl ∅ Lam).mpr rfl
  · exact (eval_isVonNeumannRF_iff hγ4δ ∅ Lam V rfl).mpr rfl
  · exact (eval_hasOmegaInBaseRF_iff hγδ ∅ V rfl).mpr hOm
  · exact (eval_isPowersetRF_iff ∅ V P).mpr
      (by dsimp [P, V]; exact ZFSet.vonNeumann_add_one γ)
  · intro N hNguard Y hYmem C hCnat
    rcases (eval_isNatRF_iff (γ + Ordinal.omega0) ∅ N).mp hNguard.1 with ⟨n, hNval⟩
    have hn : 0 < n := by
      by_contra hnot
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
      subst n
      apply hNguard.2
      exact (eval_isEmptyRF_iff (γ + Ordinal.omega0) ∅ N).mpr
        (by simpa [vnNat_zero] using hNval)
    rcases (eval_isNatRF_iff (γ + Ordinal.omega0) ∅ C).mp hCnat with ⟨c, hCval⟩
    have hYsub : Y.val ⊆ ZFSet.vonNeumann γ := by
      have hmem : Y.val ∈ ZFSet.vonNeumann (γ + 1) := by simpa [P] using hYmem
      rw [ZFSet.vonNeumann_add_one] at hmem
      exact ZFSet.mem_powerset.mp hmem
    apply (eval_innerReflectRF_iff hlim hOm.le Lam V P N Y C rfl rfl hNval hYsub hCval).mpr
    intro hTS
    exact hReflect n hn c Y hYsub hTS

theorem eval_sepReflSentence_at_limit_iff {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ)
    {R_ws : RelBuilder} {hws : RelWellScoped R_ws} :
    ReflSat (γ + Ordinal.omega0) ∅ (sepReflSentence R_ws hws) ↔
      Ordinal.omega0 < γ ∧
        ∀ (n : ℕ), 0 < n → ∀ (c : ℕ) (Y : RankModel (γ + Ordinal.omega0)),
          Y.val ⊆ ZFSet.vonNeumann γ →
          TruncatedSat R_ws hws γ n Y.val c →
            ∃ β < γ, Order.IsSuccLimit β ∧ Ordinal.omega0 < β ∧
              TruncatedSat R_ws hws β n (truncPred Y.val β) c := by
  constructor
  · exact eval_sepReflSentence_forward hlim
  · exact eval_sepReflSentence_backward hlim

private theorem truncatedSat_of_reflSat_shift {lam : Ordinal.{u}} {r : ℕ}
    {R_ws : RelBuilder} {hws : RelWellScoped R_ws}
    {hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)}
    {R : ZFSet.{u}} {σ : ReflSentence}
    (hω : Ordinal.omega0 ≤ lam) (hR : R ⊆ ZFSet.vonNeumann lam)
    (hσ : ReflSat (lam + (r : Ordinal.{u})) R σ) :
    TruncatedSat R_ws hws lam (r + 1) R (codeFormula (shiftToOpenFormula σ)) := by
  let n : ℕ := r + 1
  let δ : Ordinal.{u} := lam + ((n + 6 : ℕ) : Ordinal.{u})
  have hR1 : R ∈ ZFSet.vonNeumann (lam + 1) :=
    subset_vonNeumann_iff_mem_add_one.mp hR
  have hle : lam + 1 ≤ lam + (n : Ordinal.{u}) := by
    apply add_le_add_right
    have : (1 : ℕ) ≤ n := by dsimp [n]; omega
    exact_mod_cast this
  have hRn : R ∈ ZFSet.vonNeumann (lam + (n : Ordinal.{u})) :=
    ZFSet.vonNeumann_subset_of_le hle hR1
  have hPδ : R ∈ ZFSet.vonNeumann (lam + (r : Ordinal.{u}) + 1) := by
    simpa [n, Nat.cast_add, Nat.cast_one, add_assoc] using hRn
  let aOld : RankModel (lam + (r : Ordinal.{u}) + 1) := ⟨R, hPδ⟩
  have hEvalOld : Eval rankMem (shiftToOpenFormula σ)
      (shiftToOpenFormula_wellScoped σ) aOld Fin.elim0 := by
    have h := (eval_shiftToOpenFormula_iff (γ := lam) (r := r) (P := R)
      hR hPδ σ).mpr hσ
    exact h
  have hcastn : (n : Ordinal.{u}) = (r : Ordinal.{u}) + 1 := by
    dsimp [n]
    rw [Nat.cast_add, Nat.cast_one]
  have hcastβ : lam + (n : Ordinal.{u}) = lam + (r : Ordinal.{u}) + 1 := by
    rw [hcastn, add_assoc]
  let a : RankModel (lam + (n : Ordinal.{u})) := castRankModel hcastβ.symm aOld
  have hEvalShift : Eval rankMem (shiftToOpenFormula σ)
      (shiftToOpenFormula_wellScoped σ) a Fin.elim0 :=
    (eval_zero_castRankModel hcastβ.symm (shiftToOpenFormula σ)
      (shiftToOpenFormula_wellScoped σ) aOld).mpr hEvalOld
  have hnlt : (n : Ordinal.{u}) < ((n + 6 : ℕ) : Ordinal.{u}) := by
    exact_mod_cast (by omega : n < n + 6)
  have hMmem : ZFSet.vonNeumann (lam + (n : Ordinal.{u})) ∈ ZFSet.vonNeumann δ := by
    apply ZFSet.vonNeumann_mem_vonNeumann_iff.mpr
    dsimp [δ]
    exact add_lt_add_right hnlt lam
  have hCmem : vnNat.{u} (codeFormula (shiftToOpenFormula σ)) ∈
      ZFSet.vonNeumann δ :=
    vnNat_mem_vonNeumann_of_omega0_le (by
      dsimp [δ]; exact omega_le_add_nat_of_le hω (n + 6)) _
  have hPmem : R ∈ ZFSet.vonNeumann δ := by
    have h := subset_mem_vonNeumann_succ (γ := lam) (r := n + 5) hR
    simpa [δ, show n + 5 + 1 = n + 6 by omega] using h
  have hβω : Ordinal.omega0 ≤ lam + (n : Ordinal.{u}) :=
    omega_le_add_nat_of_le hω n
  have hβ6 : (lam + (n : Ordinal.{u})) + 6 ≤ δ := by
    simp only [δ, n, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc]
    exact le_rfl
  let M : RankModel δ :=
    ⟨ZFSet.vonNeumann (lam + (n : Ordinal.{u})), hMmem⟩
  let C : RankModel δ :=
    ⟨vnNat.{u} (codeFormula (shiftToOpenFormula σ)), hCmem⟩
  let A : RankModel δ := ⟨R, hPmem⟩
  have hSat : ReflEval δ ∅ (satZeroRF R_ws hws) ![M, C, A] :=
    (eval_satZeroRF_iff (β := lam + (n : Ordinal.{u})) (δ := δ)
      hβω hβ6 hws hrep ∅ M C A rfl
      (φ := shiftToOpenFormula σ) (shiftToOpenFormula_wellScoped σ) a rfl rfl).mpr
      hEvalShift
  exact ⟨hMmem, hCmem, hPmem, hSat⟩

private theorem reflSat_of_truncatedSat_shift {lam : Ordinal.{u}} {r : ℕ}
    {R_ws : RelBuilder} {hws : RelWellScoped R_ws}
    {hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)}
    {P : ZFSet.{u}} {σ : ReflSentence}
    (hω : Ordinal.omega0 ≤ lam) (hP : P ⊆ ZFSet.vonNeumann lam)
    (hTS : TruncatedSat R_ws hws lam (r + 1) P
      (codeFormula (shiftToOpenFormula σ))) :
    ReflSat (lam + (r : Ordinal.{u})) P σ := by
  let n : ℕ := r + 1
  let δ : Ordinal.{u} := lam + ((n + 6 : ℕ) : Ordinal.{u})
  rcases hTS with ⟨hMmem, hCmem, hPmem, hEval⟩
  have hP1 : P ∈ ZFSet.vonNeumann (lam + 1) :=
    subset_vonNeumann_iff_mem_add_one.mp hP
  have hle : lam + 1 ≤ lam + (n : Ordinal.{u}) := by
    apply add_le_add_right
    have : (1 : ℕ) ≤ n := by dsimp [n]; omega
    exact_mod_cast this
  have hPn : P ∈ ZFSet.vonNeumann (lam + (n : Ordinal.{u})) :=
    ZFSet.vonNeumann_subset_of_le hle hP1
  let a : RankModel (lam + (n : Ordinal.{u})) := ⟨P, hPn⟩
  let M : RankModel δ :=
    ⟨ZFSet.vonNeumann (lam + (n : Ordinal.{u})), hMmem⟩
  let C : RankModel δ :=
    ⟨vnNat.{u} (codeFormula (shiftToOpenFormula σ)), hCmem⟩
  let A : RankModel δ := ⟨P, hPmem⟩
  have hEval' : ReflEval δ ∅ (satZeroRF R_ws hws) ![M, C, A] := by
    simpa [M, C, A, δ, n, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc] using hEval
  have hβω : Ordinal.omega0 ≤ lam + (n : Ordinal.{u}) :=
    omega_le_add_nat_of_le hω n
  have hβ6 : (lam + (n : Ordinal.{u})) + 6 ≤ δ := by
    simp only [δ, n, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc]
    exact le_rfl
  have hEvalA : Eval rankMem (shiftToOpenFormula σ)
      (shiftToOpenFormula_wellScoped σ) a Fin.elim0 :=
    (eval_satZeroRF_iff (β := lam + (n : Ordinal.{u})) (δ := δ)
      hβω hβ6 hws hrep ∅ M C A rfl
      (φ := shiftToOpenFormula σ) (shiftToOpenFormula_wellScoped σ) a rfl rfl).mp
      hEval'
  have hPshift : P ∈ ZFSet.vonNeumann (lam + (r : Ordinal.{u}) + 1) := by
    simpa [n, Nat.cast_add, Nat.cast_one, add_assoc] using hPn
  have hcastn : (n : Ordinal.{u}) = (r : Ordinal.{u}) + 1 := by
    dsimp [n]
    rw [Nat.cast_add, Nat.cast_one]
  have hcastβ : lam + (n : Ordinal.{u}) = lam + (r : Ordinal.{u}) + 1 := by
    rw [hcastn, add_assoc]
  have hEvalLeft : Eval rankMem (shiftToOpenFormula σ)
      (shiftToOpenFormula_wellScoped σ) (castRankModel hcastβ a) Fin.elim0 :=
    (eval_zero_castRankModel hcastβ (shiftToOpenFormula σ)
      (shiftToOpenFormula_wellScoped σ) a).mpr hEvalA
  have hEvalShift : Eval rankMem (shiftToOpenFormula σ)
      (shiftToOpenFormula_wellScoped σ) ⟨P, hPshift⟩ Fin.elim0 := by
    simpa [castRankModel, a] using hEvalLeft
  exact (eval_shiftToOpenFormula_iff (γ := lam) (r := r) (P := P)
    hP hPshift σ).mp hEvalShift

private theorem not_reflSat_sepReflSentence_omega0 {R_ws : RelBuilder}
    {hws : RelWellScoped R_ws} :
    ¬ ReflSat (Ordinal.omega0.{u}) ∅ (sepReflSentence R_ws hws) := by
  intro h
  simp only [sepReflSentence, ReflSat, ReflEval, eval_all, eval_imp,
    snoc_vec0, snoc_vec1, snoc_vec2, snoc_vec3, snoc_vec4, snoc_vec5,
    eval_reindex_one_vec, eval_reindex_two_vec, Matrix.cons_val] at h
  rcases h with ⟨Lam, hMax, _⟩
  exact not_eval_isMaxLimitOrdRF_omega0 Lam hMax

theorem TI_imp_sepSentence {κ : Ordinal.{u}} (hκ : TI κ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws) :
    ReflSat (κ + Ordinal.omega0) ∅ (sepReflSentence R_ws hws) := by
  apply (eval_sepReflSentence_at_limit_iff (γ := κ) hκ.isSuccLimit).mpr
  refine ⟨omega0_lt_of_TI hκ, ?_⟩
  intro n hn c Y hYsub hTS
  exact TI.truncatedSat_reflect hκ hws hn hYsub c hTS

private theorem TI_of_sepReflects {R_ws : RelBuilder}
    {hws : RelWellScoped R_ws}
    {hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)}
    {lam : Ordinal.{u}} (hω : Ordinal.omega0 ≤ lam)
    (hReflect : ∀ (n : ℕ), 0 < n →
      ∀ (c : ℕ) (Y : RankModel (lam + Ordinal.omega0)),
        Y.val ⊆ ZFSet.vonNeumann lam →
        TruncatedSat R_ws hws lam n Y.val c →
          ∃ β < lam, Order.IsSuccLimit β ∧ Ordinal.omega0 < β ∧
            TruncatedSat R_ws hws β n (truncPred Y.val β) c) : TI lam := by
  intro r hr R hR σ hσ
  let c : ℕ := codeFormula (shiftToOpenFormula σ)
  have hTS : TruncatedSat R_ws hws lam (r + 1) R c :=
    truncatedSat_of_reflSat_shift (hrep := hrep) hω hR hσ
  have hR1 : R ∈ ZFSet.vonNeumann (lam + 1) :=
    subset_vonNeumann_iff_mem_add_one.mp hR
  have h1ω : lam + 1 ≤ lam + Ordinal.omega0 := by
    have h1 : (1 : Ordinal.{u}) < Ordinal.omega0 := by
      simp
    exact (add_lt_add_right h1 lam).le
  let Rw : RankModel (lam + Ordinal.omega0) :=
    ⟨R, ZFSet.vonNeumann_subset_of_le h1ω hR1⟩
  rcases hReflect (r + 1) (by omega) c Rw hR hTS with
    ⟨β, hβlt, _hβlim, hβω, hTSβ⟩
  refine ⟨β, hβlt, ?_⟩
  exact reflSat_of_truncatedSat_shift (hrep := hrep) hβω.le
    (truncPred_subset_vonNeumann R β) hTSβ

theorem sepSentence_imp_maxLimit_TI {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {γ : Ordinal.{u}}
    (hSat : ReflSat (γ + Ordinal.omega0) ∅ (sepReflSentence R_ws hws)) :
    ∃ lam : Ordinal.{u}, Order.IsSuccLimit lam ∧ lam ≤ γ ∧
      γ + Ordinal.omega0 = lam + Ordinal.omega0 ∧ TI lam := by
  by_cases hωγ : Ordinal.omega0 ≤ γ
  · rcases exists_maxLimit_add_omega0 hωγ with ⟨lam, hlamLim, hlamLe, hEq⟩
    have hSatLam : ReflSat (lam + Ordinal.omega0) ∅
        (sepReflSentence R_ws hws) := by
      rw [hEq] at hSat
      exact hSat
    rcases (eval_sepReflSentence_at_limit_iff hlamLim).mp hSatLam with
      ⟨hωlam, hReflect⟩
    refine ⟨lam, hlamLim, hlamLe, hEq, ?_⟩
    exact TI_of_sepReflects (hrep := hrep) hωlam.le hReflect
  · have hγlt : γ < Ordinal.omega0 := lt_of_not_ge hωγ
    have hEq : γ + Ordinal.omega0 = Ordinal.omega0 :=
      add_omega0_eq_of_lt_omega0 hγlt
    have hSatω : ReflSat (Ordinal.omega0) ∅ (sepReflSentence R_ws hws) := by
      rw [hEq] at hSat
      exact hSat
    exact (not_reflSat_sepReflSentence_omega0 hSatω).elim

theorem sepSentence_iff {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    (γ : Ordinal.{u}) :
    ReflSat (γ + Ordinal.omega0) ∅ (sepReflSentence R_ws hws) ↔
      ∃ lam : Ordinal.{u}, Order.IsSuccLimit lam ∧ lam ≤ γ ∧
        γ + Ordinal.omega0 = lam + Ordinal.omega0 ∧ TI lam := by
  constructor
  · exact sepSentence_imp_maxLimit_TI hws hrep
  · rintro ⟨lam, _hlim, _hle, hEq, hTI⟩
    rw [hEq]
    exact TI_imp_sepSentence hTI hws

theorem sepSentence_true_at_leastTI (h : ∃ κ : Ordinal.{u}, TI κ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws) :
    ReflSat (leastTI h + Ordinal.omega0) ∅ (sepReflSentence R_ws hws) :=
  TI_imp_sepSentence (leastTI_TI h) hws

theorem sepSentence_false_below_leastTI (h : ∃ κ : Ordinal.{u}, TI κ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {α : Ordinal.{u}} (hα : α < leastTI h) :
    ¬ ReflSat (α + Ordinal.omega0) ∅ (sepReflSentence R_ws hws) := by
  intro hs
  rcases (sepSentence_iff hws hrep α).mp hs with ⟨lam, _hlim, hle, _hEq, hTI⟩
  exact (not_TI_of_lt_leastTI h (lt_of_le_of_lt hle hα)) hTI

theorem omegaSeparation (h : ∃ κ : Ordinal.{u}, TI κ)
    {α : Ordinal.{u}} (hα : α < leastTI h) :
    letI : LSet.Structure (RankModel (α + Ordinal.omega0)) := relStruct rankMem
    letI : LSet.Structure (RankModel (leastTI h + Ordinal.omega0)) := relStruct rankMem
    ¬ FirstOrder.Language.ElementarilyEquivalent LSet
        (RankModel (α + Ordinal.omega0))
        (RankModel (leastTI h + Ordinal.omega0)) := by
  intro hEq
  rcases wellScopedCode_representable.{u} with ⟨R_ws, hws, hrep⟩
  have hnot := sepSentence_false_below_leastTI h hws hrep hα
  have hyes := sepSentence_true_at_leastTI h hws
  have hiff := (elementaryEquiv_iff_rfree (α + Ordinal.omega0)
    (leastTI h + Ordinal.omega0)).mp hEq (sepReflSentence R_ws hws)
    (isRFree_sepReflSentence R_ws hws)
  exact hnot (hiff.mpr hyes)

theorem sepSentence_false_at_zero {R_ws : RelBuilder}
    {hws : RelWellScoped R_ws} :
    ¬ ReflSat (0 + Ordinal.omega0) ∅ (sepReflSentence R_ws hws) := by
  rw [add_omega0_eq_of_lt_omega0 Ordinal.omega0_pos]
  exact not_reflSat_sepReflSentence_omega0

theorem sepSentence_false_at_omega0 {R_ws : RelBuilder}
    {hws : RelWellScoped R_ws} :
    ¬ ReflSat (Ordinal.omega0.{u} + Ordinal.omega0.{u}) ∅
      (sepReflSentence R_ws hws) := by
  intro h
  have hsem := (eval_sepReflSentence_at_limit_iff (γ := Ordinal.omega0.{u})
    Ordinal.isSuccLimit_omega0).mp h
  exact (lt_irrefl _) hsem.1

theorem vOmegaAddTwo_isLimitBaseRF_false :
    ∀ B : RankModel (Ordinal.omega0.{0} + 2),
      B.val = ZFSet.vonNeumann (Ordinal.omega0.{0} + 1) →
        ¬ ReflEval (Ordinal.omega0.{0} + 2) ∅ isLimitBaseRF ![B] := by
  intro B hB h
  have hγδ : Ordinal.omega0.{0} + 1 < Ordinal.omega0.{0} + 2 := by simp
  have hpos : 0 < Ordinal.omega0.{0} + 1 := by
    exact lt_of_lt_of_le Ordinal.omega0_pos
      (le_add_of_nonneg_right (by simp))
  have hlim := (eval_isLimitBaseRF_iff hγδ hpos ∅ B hB).mp h
  exact (Order.not_isSuccPrelimit_succ Ordinal.omega0.{0})
    (by simpa [Order.succ_eq_add_one] using hlim.isSuccPrelimit)

/-! ## Public declaration audit -/

#print axioms add_omega0_eq_of_lt_omega0
#print axioms exists_maxLimit_add_omega0
#print axioms liftRankEnv
#print axioms isTopPrevF
#print axioms isTopPrevF_wellScoped
#print axioms eval_isTopPrevF_iff
#print axioms translateRel
#print axioms wellScoped_translateRel
#print axioms appendTop
#print axioms subset_mem_vonNeumann_succ
#print axioms eval_translateRel_iff
#print axioms shiftToOpenFormula
#print axioms shiftToOpenFormula_wellScoped
#print axioms eval_shiftToOpenFormula_iff
#print axioms relativizeRF
#print axioms relativizeToLast
#print axioms isRFree_relativizeToLast
#print axioms eval_relativizeToLast_iff
#print axioms TruncatedSat
#print axioms truncatedSat_iff_relativizeToLast
#print axioms isLimitOrdRF
#print axioms isMaxLimitOrdRF
#print axioms isVonNeumannRF
#print axioms isPowersetRF
#print axioms eval_isLimitOrdRF_iff
#print axioms eval_isMaxLimitOrdRF_iff
#print axioms eval_isVonNeumannRF_iff
#print axioms eval_isPowersetRF_iff
#print axioms isInterRF
#print axioms eval_isInterRF_iff
#print axioms powersetN
#print axioms eval_powersetN_iff
#print axioms powerset6RF
#print axioms succRF
#print axioms eval_succRF_iff
#print axioms graphMapsRF
#print axioms eval_graphMapsRF_iff
#print axioms isLimitBaseRF
#print axioms eval_isLimitBaseRF_iff
#print axioms isPredSetRF
#print axioms eval_isPredSetRF_iff
#print axioms truncSatReflSentence
#print axioms TI.truncatedSat_reflect
#print axioms isPowersetIterRF
#print axioms eval_isPowersetIterRF_iff
#print axioms hasTruncSatAtRF
#print axioms eval_hasTruncSatAtRF_iff
#print axioms betaReflectClauseRF
#print axioms innerReflectRF
#print axioms sepReflSentence
#print axioms isRFree_sepReflSentence
#print axioms not_eval_isMaxLimitOrdRF_omega0
#print axioms eval_sepReflSentence_at_limit_iff
#print axioms TI_imp_sepSentence
#print axioms sepSentence_imp_maxLimit_TI
#print axioms sepSentence_iff
#print axioms sepSentence_true_at_leastTI
#print axioms sepSentence_false_below_leastTI
#print axioms omegaSeparation
#print axioms sepSentence_false_at_zero
#print axioms sepSentence_false_at_omega0
#print axioms vOmegaAddTwo_isLimitBaseRF_false

end Kether
