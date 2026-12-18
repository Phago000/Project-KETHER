/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.OrderedPairs
public import Kether.Matching
public import Mathlib.Logic.Function.Iterate

/-!
# Finite function graphs

This file defines functional graphs over `ZFSet`, canonical finite sequence
graphs `natSeqGraph g m`, their object-language translations `graphMapsAt` and
`funcGraphAt`, and proves rank, model-bridge, uniqueness, and iteration theorems.
-/

@[expose] public section

namespace Kether

universe u

/-- `F` maps `a` to `b`, i.e. the ordered pair `⟨a,b⟩` is an element of `F`. -/
def GraphMaps (F a b : ZFSet.{u}) : Prop :=
  ∃ p : ZFSet.{u},
    p ∈ F ∧ IsKuratowskiPair p a b

/-- A functional graph: every element is a pair whose first coordinate lies in the
domain `D`, and every `a ∈ D` has a unique value in `F`. -/
def IsFuncGraph (F D : ZFSet.{u}) : Prop :=
  (∀ p : ZFSet.{u}, p ∈ F →
    ∃ a b : ZFSet.{u},
      a ∈ D ∧ IsKuratowskiPair p a b) ∧
  (∀ a : ZFSet.{u}, a ∈ D →
    ∃ b : ZFSet.{u},
      GraphMaps F a b ∧
      ∀ b' : ZFSet.{u},
        GraphMaps F a b' → b' = b)

/-- Canonical finite graph of the first `m` values of a sequence `g`, with domain
`{0,…,m-1}`. -/
noncomputable def natSeqGraph (g : ℕ → ℕ) : ℕ → ZFSet.{u}
  | 0 => ∅
  | k + 1 =>
      insert
        (ZFSet.pair
          (vnNat.{u} k)
          (vnNat.{u} (g k)))
        (natSeqGraph g k)

/-- Object-language graph-membership relation `F(a) = b`. -/
def graphMapsAt (F a b : Var) : Formula :=
  .q
    (.c
      (.m (.b .z) (liftVar F))
      (kpairAt
        (.b .z)
        (liftVar a)
        (liftVar b)))

/-- Object-language functional-graph predicate for `(F,D)`. -/
def funcGraphAt (F D : Var) : Formula :=
  let v₀ : Var := .b .z
  let v₁ : Var := .b (.s .z)
  let v₂ : Var := .b (.s (.s .z))
  let F₁ := liftVar F
  let F₂ := liftVar F₁
  let F₃ := liftVar F₂
  let D₁ := liftVar D
  let D₃ := liftVar (liftVar D₁)
  let entry : Formula :=
    .c (.m v₁ D₃) (kpairAt v₂ v₁ v₀)
  let legal : Formula :=
    allF (impF (.m v₀ F₁) (.q (.q entry)))
  let uniqueValue : Formula :=
    allF
      (impF
        (graphMapsAt F₃ v₂ v₀)
        (.e v₀ v₁))
  let hasValue : Formula :=
    .q
      (.c
        (graphMapsAt F₂ v₁ v₀)
        uniqueValue)
  .c legal
    (allF (impF (.m v₀ D₁) hasValue))

private theorem atom_m_wellScoped {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp [WellScoped, hu, hv]

private theorem atom_e_wellScoped {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.e u v) = true := by
  simp [WellScoped, hu, hv]

private theorem var_zero_wellScoped (d : ℕ) :
    WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem var_one_wellScoped (d : ℕ) :
    WellScopedVar (d + 2) (.b (.s .z)) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem var_two_wellScoped (d : ℕ) :
    WellScopedVar (d + 3) (.b (.s (.s .z))) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem q_wellScoped {d : ℕ} {φ : Formula}
    (h : WellScoped (d + 1) φ = true) : WellScoped d (.q φ) = true := by
  simpa only [WellScoped] using h

private theorem c_wellScoped {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp [WellScoped, hφ, hψ]

private theorem evalVar_bound_zero {M : Type u} {d : ℕ} (x y : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv x (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem evalVar_bound_one {M : Type u} {d : ℕ} (x z₂ z₁ : M)
    (env : Fin d → M)
    {hv : WellScopedVar (d + 2) (.b (.s .z)) = true} :
    EvalVar (.b (.s .z)) hv x (pushEnv z₂ (pushEnv z₁ env)) = z₁ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv z₂ (pushEnv z₁ env) (1 : Fin (d + 2)) = z₁
  rw [show pushEnv z₂ (pushEnv z₁ env) (1 : Fin (d + 2)) =
      (pushEnv z₁ env) 0 from by
    simpa using pushEnv_succ z₂ (pushEnv z₁ env) (0 : Fin (d + 1))]
  rw [pushEnv_zero]

private theorem evalVar_bound_two {M : Type u} {d : ℕ} (x z₃ z₂ z₁ : M)
    (env : Fin d → M)
    {hv : WellScopedVar (d + 3) (.b (.s (.s .z))) = true} :
    EvalVar (.b (.s (.s .z))) hv x (pushEnv z₃ (pushEnv z₂ (pushEnv z₁ env))) = z₁ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv z₃ (pushEnv z₂ (pushEnv z₁ env)) (2 : Fin (d + 3)) = z₁
  rw [show pushEnv z₃ (pushEnv z₂ (pushEnv z₁ env)) (2 : Fin (d + 3)) =
      (pushEnv z₂ (pushEnv z₁ env)) 1 from by
    simpa using pushEnv_succ z₃ (pushEnv z₂ (pushEnv z₁ env)) (1 : Fin (d + 2))]
  rw [show pushEnv z₂ (pushEnv z₁ env) (1 : Fin (d + 2)) =
      (pushEnv z₁ env) 0 from by
    simpa using pushEnv_succ z₂ (pushEnv z₁ env) (0 : Fin (d + 1))]
  rw [pushEnv_zero]

/-- Membership in the canonical finite sequence graph. -/
theorem mem_natSeqGraph_iff
    {g : ℕ → ℕ}
    {m : ℕ}
    {p : ZFSet.{u}} :
    p ∈ natSeqGraph.{u} g m ↔
      ∃ i < m,
        p = ZFSet.pair
          (vnNat.{u} i)
          (vnNat.{u} (g i)) := by
  induction m with
  | zero =>
      simp only [natSeqGraph]
      constructor
      · intro hp
        exact (ZFSet.notMem_empty p hp).elim
      · rintro ⟨i, hi, _⟩
        omega
  | succ m ih =>
      simp only [natSeqGraph, ZFSet.mem_insert_iff, ih]
      constructor
      · rintro (hp | ⟨i, hi, hp⟩)
        · exact ⟨m, by omega, hp⟩
        · exact ⟨i, by omega, hp⟩
      · rintro ⟨i, hi, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr ⟨i, hlt, hp⟩
        · exact Or.inl hp

/-- Graph-membership relation on the canonical graph. -/
theorem graphMaps_natSeqGraph_iff
    {g : ℕ → ℕ}
    {m : ℕ}
    {a b : ZFSet.{u}} :
    GraphMaps (natSeqGraph.{u} g m) a b ↔
      ∃ i < m,
        a = vnNat.{u} i ∧
        b = vnNat.{u} (g i) := by
  constructor
  · rintro ⟨p, hp, hk⟩
    rcases (mem_natSeqGraph_iff.mp hp) with ⟨i, hi, rfl⟩
    have hpair := ZFSet.pair_inj.mp (isKuratowskiPair_iff.mp hk)
    exact ⟨i, hi, hpair.1.symm, hpair.2.symm⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    refine ⟨ZFSet.pair (vnNat.{u} i) (vnNat.{u} (g i)), ?_, ?_⟩
    · exact mem_natSeqGraph_iff.mpr ⟨i, hi, rfl⟩
    · rw [isKuratowskiPair_iff]

/-- Every `g : ℕ → ℕ` yields a functional graph on `vnNat m`. -/
theorem isFuncGraph_natSeqGraph
    (g : ℕ → ℕ)
    (m : ℕ) :
    IsFuncGraph
      (natSeqGraph.{u} g m)
      (vnNat.{u} m) := by
  constructor
  · intro p hp
    rcases (mem_natSeqGraph_iff.mp hp) with ⟨i, hi, rfl⟩
    refine ⟨vnNat.{u} i, vnNat.{u} (g i), ?_, ?_⟩
    · exact mem_vnNat_iff.mpr ⟨i, hi, rfl⟩
    · rw [isKuratowskiPair_iff]
  · intro a ha
    rcases (mem_vnNat_iff.mp ha) with ⟨i, hi, rfl⟩
    refine ⟨vnNat.{u} (g i), ?_, ?_⟩
    · exact (graphMaps_natSeqGraph_iff (g := g) (m := m)).mpr
        ⟨i, hi, rfl, rfl⟩
    · intro b' hb'
      rcases (graphMaps_natSeqGraph_iff (g := g) (m := m)).mp hb' with
        ⟨j, hj, hij, hbj⟩
      have hji : j = i := vnNat_injective hij.symm
      subst hji
      exact hbj

/-- Every canonical finite sequence graph has finite rank, uniformly in `g`. -/
theorem rank_natSeqGraph_lt_omega0
    (g : ℕ → ℕ)
    (m : ℕ) :
    ZFSet.rank (natSeqGraph.{u} g m) <
      Ordinal.omega0.{u} := by
  induction m with
  | zero =>
      simp only [natSeqGraph, ZFSet.rank_empty]
      exact Ordinal.natCast_lt_omega0 0
  | succ m ih =>
      simp only [natSeqGraph]
      apply rank_insert_lt_omega0
      · apply rank_pair_lt_omega0
        · rw [rank_vnNat]
          exact Ordinal.natCast_lt_omega0 m
        · rw [rank_vnNat]
          exact Ordinal.natCast_lt_omega0 (g m)
      · exact ih

/-- Every canonical finite sequence graph belongs to `V_γ` whenever `ω ≤ γ`. -/
theorem natSeqGraph_mem_vonNeumann
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    (g : ℕ → ℕ)
    (m : ℕ) :
    natSeqGraph.{u} g m ∈
      ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann]
  exact (rank_natSeqGraph_lt_omega0 g m).trans_le hγ

/-- Values of a functional graph are unique. -/
theorem graphMaps_unique
    {F D a b₁ b₂ : ZFSet.{u}}
    (hF : IsFuncGraph F D)
    (ha : a ∈ D)
    (h₁ : GraphMaps F a b₁)
    (h₂ : GraphMaps F a b₂) :
    b₁ = b₂ := by
  rcases hF.2 a ha with ⟨b, _, huniq⟩
  exact (huniq b₁ h₁).trans (huniq b₂ h₂).symm

/-- Every domain element of a functional graph has a value. -/
theorem exists_graphMaps
    {F D a : ZFSet.{u}}
    (hF : IsFuncGraph F D)
    (ha : a ∈ D) :
    ∃ b : ZFSet.{u}, GraphMaps F a b := by
  rcases hF.2 a ha with ⟨b, hb, _⟩
  exact ⟨b, hb⟩

/-- Inductive uniqueness of iterated values in an arbitrary functional graph:
iterates are forced to be natural numbers by the base value and the step law,
without assuming values are natural numbers in advance. -/
theorem graphMaps_iter_unique
    {F : ZFSet.{u}}
    {n c₀ : ℕ}
    {f : ℕ → ℕ}
    (hF : IsFuncGraph F (vnNat.{u} (n + 1)))
    (h0 : GraphMaps F
      (vnNat.{u} 0)
      (vnNat.{u} c₀))
    (hstep :
      ∀ i < n,
      ∀ x y : ZFSet.{u},
        GraphMaps F (vnNat.{u} i) x →
        GraphMaps F (vnNat.{u} (i + 1)) y →
        ∀ k : ℕ,
          x = vnNat.{u} k →
          y = vnNat.{u} (f k)) :
    ∀ i ≤ n,
    ∀ v : ZFSet.{u},
      GraphMaps F (vnNat.{u} i) v →
      v = vnNat.{u} ((f^[i]) c₀) := by
  intro i
  induction i with
  | zero =>
      intro _hi v hv
      have hmem0 : vnNat.{u} 0 ∈ vnNat.{u} (n + 1) :=
        mem_vnNat_iff.mpr ⟨0, by omega, rfl⟩
      have hv0 : v = vnNat.{u} c₀ := graphMaps_unique hF hmem0 hv h0
      simpa only [Function.iterate_zero_apply] using hv0
  | succ i ih =>
      intro hi v hv
      have hilt : i < n := by omega
      have hile : i ≤ n := by omega
      have hmem : vnNat.{u} i ∈ vnNat.{u} (n + 1) :=
        mem_vnNat_iff.mpr ⟨i, by omega, rfl⟩
      rcases exists_graphMaps hF hmem with ⟨x, hx⟩
      have hxval : x = vnNat.{u} ((f^[i]) c₀) := ih hile x hx
      have hvval : v = vnNat.{u} (f ((f^[i]) c₀)) :=
        hstep i hilt x v hx hv ((f^[i]) c₀) hxval
      simpa only [Function.iterate_succ_apply'] using hvval

/-- The object-language graph-membership constructor is well-scoped at arbitrary
depth. -/
theorem graphMapsAt_wellScoped {d : ℕ} {F a b : Var}
    (hF : WellScopedVar d F = true)
    (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (graphMapsAt F a b) = true := by
  simp only [graphMapsAt]
  apply q_wellScoped
  apply c_wellScoped
  · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hF)
  · exact kpairAt_wellScoped (var_zero_wellScoped d)
      (liftVar_wellScoped ha) (liftVar_wellScoped hb)

/-- The object-language functional-graph predicate is well-scoped at arbitrary depth. -/
theorem funcGraphAt_wellScoped {d : ℕ} {F D : Var}
    (hF : WellScopedVar d F = true) (hD : WellScopedVar d D = true) :
    WellScoped d (funcGraphAt F D) = true := by
  simp only [funcGraphAt]
  apply c_wellScoped
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hF)
    · apply q_wellScoped
      apply q_wellScoped
      apply c_wellScoped
      · exact atom_m_wellScoped (var_one_wellScoped (d + 1))
          (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hD)))
      · exact kpairAt_wellScoped (var_two_wellScoped d)
          (var_one_wellScoped (d + 1)) (var_zero_wellScoped (d + 2))
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hD)
    · apply q_wellScoped
      apply c_wellScoped
      · exact graphMapsAt_wellScoped
          (liftVar_wellScoped (liftVar_wellScoped hF))
          (var_one_wellScoped d) (var_zero_wellScoped (d + 1))
      · apply allF_wellScoped
        apply impF_wellScoped
        · exact graphMapsAt_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF)))
            (var_two_wellScoped d) (var_zero_wellScoped (d + 2))
        · exact atom_e_wellScoped (var_zero_wellScoped (d + 2))
            (var_one_wellScoped (d + 1))

/-- Generic semantics of `graphMapsAt` over an arbitrary binary relation. -/
theorem eval_graphMapsAt_iff
    {M : Type u} (E : M → M → Prop) {d : ℕ}
    {F a b : Var}
    (hF : WellScopedVar d F = true)
    (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (x : M) (env : Fin d → M) :
    Eval E (graphMapsAt F a b) (graphMapsAt_wellScoped hF ha hb) x env ↔
      ∃ p : M, E p (EvalVar F hF x env) ∧
        ∃ s t : M,
          (∀ z : M, E z s ↔ z = EvalVar a ha x env) ∧
          (∀ z : M, E z t ↔
            z = EvalVar a ha x env ∨ z = EvalVar b hb x env) ∧
          (∀ z : M, E z p ↔ z = s ∨ z = t) := by
  classical
  simp only [graphMapsAt, Eval]
  have hz (p : M) :
      EvalVar (.b .z) (d := d + 1) (var_zero_wellScoped d) x
        (pushEnv p env) = p :=
    evalVar_bound_zero (M := M) (d := d) (x := x) (y := p) (env := env)
      (hv := var_zero_wellScoped d)
  have hFp (p : M) :
      EvalVar (liftVar F) (d := d + 1) (liftVar_wellScoped hF) x
        (pushEnv p env) = EvalVar F hF x env :=
    evalVar_liftVar hF x p env
  constructor
  · rintro ⟨p, hp, hk⟩
    rw [hz p, hFp p] at hp
    have hK := (eval_kpairAt_iff (E := E) (d := d + 1)
      (p := .b .z) (a := liftVar a) (b := liftVar b)
      (var_zero_wellScoped d) (liftVar_wellScoped ha) (liftVar_wellScoped hb)
      x (pushEnv p env)).mp hk
    refine ⟨p, hp, ?_⟩
    simpa only [hz p, evalVar_liftVar ha x p env, evalVar_liftVar hb x p env]
      using hK
  · rintro ⟨p, hp, hK⟩
    refine ⟨p, ?_, ?_⟩
    · simpa only [hz p, hFp p] using hp
    · apply (eval_kpairAt_iff (E := E) (d := d + 1)
        (p := .b .z) (a := liftVar a) (b := liftVar b)
        (var_zero_wellScoped d) (liftVar_wellScoped ha) (liftVar_wellScoped hb)
        x (pushEnv p env)).mpr
      simpa only [hz p, evalVar_liftVar ha x p env, evalVar_liftVar hb x p env]
        using hK

private theorem eval_kpairAt_lifted_iff
    {M : Type u} (E : M → M → Prop) {d : ℕ}
    {a b : Var}
    (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (p x : M) (env : Fin d → M) :
    Eval E
      (kpairAt (.b .z) (liftVar a) (liftVar b))
      (kpairAt_wellScoped (var_zero_wellScoped d)
        (liftVar_wellScoped ha) (liftVar_wellScoped hb))
      x (pushEnv p env) ↔
    ∃ s t : M,
      (∀ z : M, E z s ↔ z = EvalVar a ha x env) ∧
      (∀ z : M, E z t ↔ z = EvalVar a ha x env ∨ z = EvalVar b hb x env) ∧
      (∀ z : M, E z p ↔ z = s ∨ z = t) := by
  have hz : EvalVar (.b .z) (d := d + 1) (var_zero_wellScoped d) x
      (pushEnv p env) = p :=
    evalVar_bound_zero (M := M) (d := d) (x := x) (y := p) (env := env)
      (hv := var_zero_wellScoped d)
  rw [eval_kpairAt_iff (E := E) (d := d + 1)
    (p := .b .z) (a := liftVar a) (b := liftVar b)
    (var_zero_wellScoped d) (liftVar_wellScoped ha) (liftVar_wellScoped hb)
    x (pushEnv p env)]
  simp only [hz, evalVar_liftVar ha x p env, evalVar_liftVar hb x p env]

private theorem eval_graphMapsAt_lift2_iff
    {M : Type u} (E : M → M → Prop) {d : ℕ} {F : Var}
    (hF : WellScopedVar d F = true)
    (a b x : M) (env : Fin d → M) :
    Eval E
      (graphMapsAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z))
      (graphMapsAt_wellScoped
        (liftVar_wellScoped (liftVar_wellScoped hF))
        (var_one_wellScoped d) (var_zero_wellScoped (d + 1)))
      x (pushEnv b (pushEnv a env)) ↔
    ∃ p : M, E p (EvalVar F hF x env) ∧
      ∃ s t : M,
        (∀ z : M, E z s ↔ z = a) ∧
        (∀ z : M, E z t ↔ z = a ∨ z = b) ∧
        (∀ z : M, E z p ↔ z = s ∨ z = t) := by
  rw [eval_graphMapsAt_iff (E := E) (d := d + 2)
    (hF := liftVar_wellScoped (liftVar_wellScoped hF))
    (ha := var_one_wellScoped d) (hb := var_zero_wellScoped (d + 1))
    x (pushEnv b (pushEnv a env))]
  have hF2 : EvalVar (liftVar (liftVar F)) (d := d + 2)
      (liftVar_wellScoped (liftVar_wellScoped hF)) x
      (pushEnv b (pushEnv a env)) = EvalVar F hF x env := by
    rw [evalVar_liftVar (d := d + 1) (v := liftVar F)
      (liftVar_wellScoped hF) x b (pushEnv a env)]
    rw [evalVar_liftVar (v := F) hF x a env]
  have hA : EvalVar (.b (.s .z)) (d := d + 2) (var_one_wellScoped d) x
      (pushEnv b (pushEnv a env)) = a :=
    evalVar_bound_one (M := M) (d := d) (x := x) (z₂ := b) (z₁ := a)
      (env := env) (hv := var_one_wellScoped d)
  have hB : EvalVar (.b .z) (d := d + 2) (var_zero_wellScoped (d + 1)) x
      (pushEnv b (pushEnv a env)) = b :=
    evalVar_bound_zero (M := M) (d := d + 1) (x := x) (y := b)
      (env := pushEnv a env) (hv := var_zero_wellScoped (d + 1))
  simp only [hF2, hA, hB]

private theorem eval_graphMapsAt_lift3_iff
    {M : Type u} (E : M → M → Prop) {d : ℕ} {F : Var}
    (hF : WellScopedVar d F = true)
    (a b c x : M) (env : Fin d → M) :
    Eval E
      (graphMapsAt (liftVar (liftVar (liftVar F)))
        (.b (.s (.s .z))) (.b .z))
      (graphMapsAt_wellScoped
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF)))
        (var_two_wellScoped d) (var_zero_wellScoped (d + 2)))
      x (pushEnv c (pushEnv b (pushEnv a env))) ↔
    ∃ p : M, E p (EvalVar F hF x env) ∧
      ∃ s t : M,
        (∀ z : M, E z s ↔ z = a) ∧
        (∀ z : M, E z t ↔ z = a ∨ z = c) ∧
        (∀ z : M, E z p ↔ z = s ∨ z = t) := by
  rw [eval_graphMapsAt_iff (E := E) (d := d + 3)
    (hF := liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF)))
    (ha := var_two_wellScoped d) (hb := var_zero_wellScoped (d + 2))
    x (pushEnv c (pushEnv b (pushEnv a env)))]
  have hF3 : EvalVar (liftVar (liftVar (liftVar F))) (d := d + 3)
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF))) x
      (pushEnv c (pushEnv b (pushEnv a env))) = EvalVar F hF x env := by
    rw [evalVar_liftVar (d := d + 2) (v := liftVar (liftVar F))
      (liftVar_wellScoped (liftVar_wellScoped hF)) x c (pushEnv b (pushEnv a env))]
    rw [evalVar_liftVar (d := d + 1) (v := liftVar F)
      (liftVar_wellScoped hF) x b (pushEnv a env)]
    rw [evalVar_liftVar (v := F) hF x a env]
  have hA : EvalVar (.b (.s (.s .z))) (d := d + 3) (var_two_wellScoped d) x
      (pushEnv c (pushEnv b (pushEnv a env))) = a :=
    evalVar_bound_two (M := M) (d := d) (x := x) (z₃ := c) (z₂ := b) (z₁ := a)
      (env := env) (hv := var_two_wellScoped d)
  have hB : EvalVar (.b .z) (d := d + 3) (var_zero_wellScoped (d + 2)) x
      (pushEnv c (pushEnv b (pushEnv a env))) = c :=
    evalVar_bound_zero (M := M) (d := d + 2) (x := x) (y := c)
      (env := pushEnv b (pushEnv a env)) (hv := var_zero_wellScoped (d + 2))
  simp only [hF3, hA, hB]

private theorem eval_legal_general
    {M : Type u} (E : M → M → Prop) {d : ℕ} {F D : Var}
    (hF : WellScopedVar d F = true) (hD : WellScopedVar d D = true)
    (x : M) (env : Fin d → M) :
    let K : M → M → M → Prop := fun p a b =>
      ∃ s t : M,
        (∀ z : M, E z s ↔ z = a) ∧
        (∀ z : M, E z t ↔ z = a ∨ z = b) ∧
        (∀ z : M, E z p ↔ z = s ∨ z = t)
    let legalBody : Formula :=
      impF (.m (.b .z) (liftVar F))
        (.q (.q (.c
          (.m (.b (.s .z)) (liftVar (liftVar (liftVar D))))
          (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z)))))
    ∀ (hbody : WellScoped (d + 1) legalBody = true),
      Eval E (allF legalBody) (allF_wellScoped hbody) x env ↔
        ∀ p : M, E p (EvalVar F hF x env) →
          ∃ a b : M, E a (EvalVar D hD x env) ∧ K p a b := by
  intro K legalBody hbody
  rw [eval_allF_iff (hφ := hbody)]
  apply forall_congr'
  intro p
  let hA : WellScoped (d + 1) (.m (.b .z) (liftVar F)) = true :=
    atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hF)
  let hEntryM : WellScoped (d + 3)
      (.m (.b (.s .z)) (liftVar (liftVar (liftVar D)))) = true :=
    atom_m_wellScoped (var_one_wellScoped (d + 1))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hD)))
  let hEntryK : WellScoped (d + 3)
      (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z)) = true :=
    kpairAt_wellScoped (var_two_wellScoped d)
      (var_one_wellScoped (d + 1)) (var_zero_wellScoped (d + 2))
  let hEntry : WellScoped (d + 3)
      (.c (.m (.b (.s .z)) (liftVar (liftVar (liftVar D))))
        (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))) = true :=
    c_wellScoped hEntryM hEntryK
  let hB : WellScoped (d + 1)
      (.q (.q (.c (.m (.b (.s .z)) (liftVar (liftVar (liftVar D))))
        (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))))) = true :=
    q_wellScoped (q_wellScoped hEntry)
  change Eval E
      (impF (.m (.b .z) (liftVar F))
        (.q (.q (.c (.m (.b (.s .z)) (liftVar (liftVar (liftVar D))))
          (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))))))
      (impF_wellScoped hA hB) x (pushEnv p env) ↔
    (E p (EvalVar F hF x env) →
      ∃ a b : M, E a (EvalVar D hD x env) ∧ K p a b)
  rw [eval_impF_iff (hφ := hA) (hψ := hB)]
  have hAiff : Eval E (.m (.b .z) (liftVar F)) hA x (pushEnv p env) ↔
      E p (EvalVar F hF x env) := by
    have hz : EvalVar (.b .z) (d := d + 1) (var_zero_wellScoped d) x
        (pushEnv p env) = p :=
      evalVar_bound_zero (M := M) (d := d) (x := x) (y := p) (env := env)
        (hv := var_zero_wellScoped d)
    simp only [Eval, hz, evalVar_liftVar hF x p env]
  rw [hAiff]
  have hq : Eval E
      (.q (.q (.c (.m (.b (.s .z)) (liftVar (liftVar (liftVar D))))
        (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))))) hB
      x (pushEnv p env) ↔
      ∃ a b : M, E a (EvalVar D hD x env) ∧ K p a b := by
    simp only [Eval]
    have hb0 (a b : M) :
        EvalVar (.b .z) (d := d + 3) (var_zero_wellScoped (d + 2)) x
          (pushEnv b (pushEnv a (pushEnv p env))) = b :=
      evalVar_bound_zero (M := M) (d := d + 2) (x := x) (y := b)
        (env := pushEnv a (pushEnv p env)) (hv := var_zero_wellScoped (d + 2))
    have hb1 (a b : M) :
        EvalVar (.b (.s .z)) (d := d + 3) (var_one_wellScoped (d + 1)) x
          (pushEnv b (pushEnv a (pushEnv p env))) = a :=
      evalVar_bound_one (M := M) (d := d + 1) (x := x) (z₂ := b) (z₁ := a)
        (env := pushEnv p env) (hv := var_one_wellScoped (d + 1))
    have hb2 (a b : M) :
        EvalVar (.b (.s (.s .z))) (d := d + 3) (var_two_wellScoped d) x
          (pushEnv b (pushEnv a (pushEnv p env))) = p :=
      evalVar_bound_two (M := M) (d := d) (x := x) (z₃ := b) (z₂ := a) (z₁ := p)
        (env := env) (hv := var_two_wellScoped d)
    have hDlift (a b : M) :
        EvalVar (liftVar (liftVar (liftVar D))) (d := d + 3)
          (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hD)))
          x (pushEnv b (pushEnv a (pushEnv p env))) = EvalVar D hD x env := by
      rw [evalVar_liftVar (d := d + 2)
        (v := liftVar (liftVar D))
        (liftVar_wellScoped (liftVar_wellScoped hD)) x b (pushEnv a (pushEnv p env))]
      rw [evalVar_liftVar (d := d + 1) (v := liftVar D)
        (liftVar_wellScoped hD) x a (pushEnv p env)]
      rw [evalVar_liftVar (v := D) hD x p env]
    constructor
    · rintro ⟨a, b, hm, hk⟩
      have haD : E a (EvalVar D hD x env) := by
        simpa only [hb1 a b, hDlift a b] using hm
      have hK := (eval_kpairAt_iff (E := E) (d := d + 3)
        (p := .b (.s (.s .z))) (a := .b (.s .z)) (b := .b .z)
        (var_two_wellScoped d) (var_one_wellScoped (d + 1))
        (var_zero_wellScoped (d + 2)) x
        (pushEnv b (pushEnv a (pushEnv p env)))).mp hk
      refine ⟨a, b, haD, ?_⟩
      simpa only [hb2 a b, hb1 a b, hb0 a b] using hK
    · rintro ⟨a, b, haD, hK⟩
      refine ⟨a, b, ?_, ?_⟩
      · simpa only [hb1 a b, hDlift a b] using haD
      · apply (eval_kpairAt_iff (E := E) (d := d + 3)
          (p := .b (.s (.s .z))) (a := .b (.s .z)) (b := .b .z)
          (var_two_wellScoped d) (var_one_wellScoped (d + 1))
          (var_zero_wellScoped (d + 2)) x
          (pushEnv b (pushEnv a (pushEnv p env)))).mpr
        simpa only [hb2 a b, hb1 a b, hb0 a b] using hK
  rw [hq]

private theorem eval_total_general
    {M : Type u} (E : M → M → Prop) {d : ℕ} {F D : Var}
    (hF : WellScopedVar d F = true) (hD : WellScopedVar d D = true)
    (x : M) (env : Fin d → M) :
    let K : M → M → M → Prop := fun p a b =>
      ∃ s t : M,
        (∀ z : M, E z s ↔ z = a) ∧
        (∀ z : M, E z t ↔ z = a ∨ z = b) ∧
        (∀ z : M, E z p ↔ z = s ∨ z = t)
    let Maps : M → M → M → Prop := fun F0 a b =>
      ∃ p : M, E p F0 ∧ K p a b
    let uniqueBody : Formula :=
      impF
        (graphMapsAt (liftVar (liftVar (liftVar F)))
          (.b (.s (.s .z))) (.b .z))
        (.e (.b .z) (.b (.s .z)))
    let uniqueValue : Formula := allF uniqueBody
    let hasValue : Formula :=
      .q
        (.c
          (graphMapsAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z))
          uniqueValue)
    let totalBody : Formula :=
      impF (.m (.b .z) (liftVar D)) hasValue
    ∀ (hbody : WellScoped (d + 1) totalBody = true),
      Eval E (allF totalBody) (allF_wellScoped hbody) x env ↔
        ∀ a : M, E a (EvalVar D hD x env) →
          ∃ b : M, Maps (EvalVar F hF x env) a b ∧
            ∀ b' : M,
              Maps (EvalVar F hF x env) a b' → b' = b := by
  intro K Maps uniqueBody uniqueValue hasValue totalBody hbody
  rw [eval_allF_iff (hφ := hbody)]
  apply forall_congr'
  intro a
  let hA : WellScoped (d + 1) (.m (.b .z) (liftVar D)) = true :=
    atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hD)
  let hGraph2 : WellScoped (d + 2)
      (graphMapsAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z)) = true :=
    graphMapsAt_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped hF))
      (var_one_wellScoped d) (var_zero_wellScoped (d + 1))
  let hGraph3 : WellScoped (d + 3)
      (graphMapsAt (liftVar (liftVar (liftVar F)))
        (.b (.s (.s .z))) (.b .z)) = true :=
    graphMapsAt_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF)))
      (var_two_wellScoped d) (var_zero_wellScoped (d + 2))
  let hEq : WellScoped (d + 3)
      (.e (.b .z) (.b (.s .z))) = true :=
    atom_e_wellScoped (var_zero_wellScoped (d + 2))
      (var_one_wellScoped (d + 1))
  let hUniqueBody : WellScoped (d + 3) uniqueBody = true :=
    impF_wellScoped hGraph3 hEq
  let hUnique : WellScoped (d + 2) uniqueValue = true :=
    allF_wellScoped hUniqueBody
  let hHasValue : WellScoped (d + 1) hasValue = true :=
    q_wellScoped (c_wellScoped hGraph2 hUnique)
  change Eval E
      (impF (.m (.b .z) (liftVar D))
        (.q (.c
          (graphMapsAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z))
          (allF (impF
            (graphMapsAt (liftVar (liftVar (liftVar F)))
              (.b (.s (.s .z))) (.b .z))
            (.e (.b .z) (.b (.s .z))))))))
      (impF_wellScoped hA hHasValue) x (pushEnv a env) ↔
    (E a (EvalVar D hD x env) →
      ∃ b : M, Maps (EvalVar F hF x env) a b ∧
        ∀ b' : M, Maps (EvalVar F hF x env) a b' → b' = b)
  rw [eval_impF_iff (hφ := hA) (hψ := hHasValue)]
  have hAiff : Eval E (.m (.b .z) (liftVar D)) hA x (pushEnv a env) ↔
      E a (EvalVar D hD x env) := by
    have hz : EvalVar (.b .z) (d := d + 1) (var_zero_wellScoped d) x
        (pushEnv a env) = a :=
      evalVar_bound_zero (M := M) (d := d) (x := x) (y := a) (env := env)
        (hv := var_zero_wellScoped d)
    simp only [Eval, hz, evalVar_liftVar hD x a env]
  rw [hAiff]
  have hHasValue_iff : Eval E
      (.q (.c
        (graphMapsAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z))
        (allF (impF
          (graphMapsAt (liftVar (liftVar (liftVar F)))
            (.b (.s (.s .z))) (.b .z))
          (.e (.b .z) (.b (.s .z)))))))
      hHasValue x (pushEnv a env) ↔
      ∃ b : M, Maps (EvalVar F hF x env) a b ∧
        ∀ b' : M, Maps (EvalVar F hF x env) a b' → b' = b := by
    simp only [Eval]
    have hZero (b b' : M) :
        EvalVar (.b .z) (d := d + 3) (var_zero_wellScoped (d + 2)) x
          (pushEnv b' (pushEnv b (pushEnv a env))) = b' :=
      evalVar_bound_zero (M := M) (d := d + 2) (x := x) (y := b')
        (env := pushEnv b (pushEnv a env)) (hv := var_zero_wellScoped (d + 2))
    have hOne (b b' : M) :
        EvalVar (.b (.s .z)) (d := d + 3) (var_one_wellScoped (d + 1)) x
          (pushEnv b' (pushEnv b (pushEnv a env))) = b :=
      evalVar_bound_one (M := M) (d := d + 1) (x := x) (z₂ := b') (z₁ := b)
        (env := pushEnv a env) (hv := var_one_wellScoped (d + 1))
    have hUniqueVal (b : M) :
        Eval E
          (allF (impF
            (graphMapsAt (liftVar (liftVar (liftVar F)))
              (.b (.s (.s .z))) (.b .z))
            (.e (.b .z) (.b (.s .z)))))
          hUnique x (pushEnv b (pushEnv a env)) ↔
        ∀ b' : M, Maps (EvalVar F hF x env) a b' → b' = b := by
      rw [eval_allF_iff (hφ := hUniqueBody)]
      apply forall_congr'
      intro b'
      change Eval E
          (impF
            (graphMapsAt (liftVar (liftVar (liftVar F)))
              (.b (.s (.s .z))) (.b .z))
            (.e (.b .z) (.b (.s .z))))
          (impF_wellScoped hGraph3 hEq) x
          (pushEnv b' (pushEnv b (pushEnv a env))) ↔
        (Maps (EvalVar F hF x env) a b' → b' = b)
      rw [eval_impF_iff (hφ := hGraph3) (hψ := hEq)]
      have hG' : Eval E
          (graphMapsAt (liftVar (liftVar (liftVar F)))
            (.b (.s (.s .z))) (.b .z)) hGraph3 x
          (pushEnv b' (pushEnv b (pushEnv a env))) ↔
          Maps (EvalVar F hF x env) a b' :=
        eval_graphMapsAt_lift3_iff (E := E) (d := d) (F := F) hF a b b' x env
      rw [hG']
      have hEqEval : Eval E (.e (.b .z) (.b (.s .z))) hEq x
          (pushEnv b' (pushEnv b (pushEnv a env))) ↔ b' = b := by
        simp only [Eval, hZero b b', hOne b b']
      rw [hEqEval]
    constructor
    · rintro ⟨b, hG, hU⟩
      refine ⟨b, ?_, ?_⟩
      · exact (eval_graphMapsAt_lift2_iff (E := E) (d := d) (F := F) hF
          a b x env).mp hG
      · exact (hUniqueVal b).mp hU
    · rintro ⟨b, hM, hUniq⟩
      refine ⟨b, ?_, ?_⟩
      · exact (eval_graphMapsAt_lift2_iff (E := E) (d := d) (F := F) hF
          a b x env).mpr hM
      · exact (hUniqueVal b).mpr hUniq
  rw [hHasValue_iff]

/-- Generic semantics of `funcGraphAt` over an arbitrary binary relation. -/
theorem eval_funcGraphAt_iff
    {M : Type u} (E : M → M → Prop) {d : ℕ}
    {F D : Var}
    (hF : WellScopedVar d F = true)
    (hD : WellScopedVar d D = true)
    (x : M) (env : Fin d → M) :
    Eval E (funcGraphAt F D) (funcGraphAt_wellScoped hF hD) x env ↔
      let K : M → M → M → Prop := fun p a b =>
        ∃ s t : M,
          (∀ z : M, E z s ↔ z = a) ∧
          (∀ z : M, E z t ↔ z = a ∨ z = b) ∧
          (∀ z : M, E z p ↔ z = s ∨ z = t)
      let Maps : M → M → M → Prop := fun F0 a b =>
        ∃ p : M, E p F0 ∧ K p a b
      (∀ p : M, E p (EvalVar F hF x env) →
        ∃ a b : M, E a (EvalVar D hD x env) ∧ K p a b) ∧
      (∀ a : M, E a (EvalVar D hD x env) →
        ∃ b : M,
          Maps (EvalVar F hF x env) a b ∧
          ∀ b' : M,
            Maps (EvalVar F hF x env) a b' → b' = b) := by
  classical
  let K : M → M → M → Prop := fun p a b =>
    ∃ s t : M,
      (∀ z : M, E z s ↔ z = a) ∧
      (∀ z : M, E z t ↔ z = a ∨ z = b) ∧
      (∀ z : M, E z p ↔ z = s ∨ z = t)
  let Maps : M → M → M → Prop := fun F0 a b =>
    ∃ p : M, E p F0 ∧ K p a b
  let legalBody : Formula :=
    impF (.m (.b .z) (liftVar F))
      (.q (.q (.c
        (.m (.b (.s .z)) (liftVar (liftVar (liftVar D))))
        (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z)))))
  let totalBody : Formula :=
    impF (.m (.b .z) (liftVar D))
      (.q (.c
        (graphMapsAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z))
        (allF (impF
          (graphMapsAt (liftVar (liftVar (liftVar F)))
            (.b (.s (.s .z))) (.b .z))
          (.e (.b .z) (.b (.s .z)))))))
  let hAleg : WellScoped (d + 1) (.m (.b .z) (liftVar F)) = true :=
    atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hF)
  let hEntryM : WellScoped (d + 3)
      (.m (.b (.s .z)) (liftVar (liftVar (liftVar D)))) = true :=
    atom_m_wellScoped (var_one_wellScoped (d + 1))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hD)))
  let hEntryK : WellScoped (d + 3)
      (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z)) = true :=
    kpairAt_wellScoped (var_two_wellScoped d)
      (var_one_wellScoped (d + 1)) (var_zero_wellScoped (d + 2))
  let hEntry : WellScoped (d + 3)
      (.c (.m (.b (.s .z)) (liftVar (liftVar (liftVar D))))
        (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))) = true :=
    c_wellScoped hEntryM hEntryK
  let hBleg : WellScoped (d + 1)
      (.q (.q (.c (.m (.b (.s .z)) (liftVar (liftVar (liftVar D))))
        (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))))) = true :=
    q_wellScoped (q_wellScoped hEntry)
  let hLegalBody : WellScoped (d + 1) legalBody = true :=
    impF_wellScoped hAleg hBleg
  let hTotalA : WellScoped (d + 1) (.m (.b .z) (liftVar D)) = true :=
    atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hD)
  let hGraph2 : WellScoped (d + 2)
      (graphMapsAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z)) = true :=
    graphMapsAt_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped hF))
      (var_one_wellScoped d) (var_zero_wellScoped (d + 1))
  let hGraph3 : WellScoped (d + 3)
      (graphMapsAt (liftVar (liftVar (liftVar F)))
        (.b (.s (.s .z))) (.b .z)) = true :=
    graphMapsAt_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF)))
      (var_two_wellScoped d) (var_zero_wellScoped (d + 2))
  let hEq : WellScoped (d + 3)
      (.e (.b .z) (.b (.s .z))) = true :=
    atom_e_wellScoped (var_zero_wellScoped (d + 2))
      (var_one_wellScoped (d + 1))
  let hUniqueBody : WellScoped (d + 3)
      (impF
        (graphMapsAt (liftVar (liftVar (liftVar F)))
          (.b (.s (.s .z))) (.b .z))
        (.e (.b .z) (.b (.s .z)))) = true :=
    impF_wellScoped hGraph3 hEq
  let hUnique : WellScoped (d + 2)
      (allF (impF
        (graphMapsAt (liftVar (liftVar (liftVar F)))
          (.b (.s (.s .z))) (.b .z))
        (.e (.b .z) (.b (.s .z))))) = true :=
    allF_wellScoped hUniqueBody
  let hHasValue : WellScoped (d + 1)
      (.q (.c
        (graphMapsAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z))
        (allF (impF
          (graphMapsAt (liftVar (liftVar (liftVar F)))
            (.b (.s (.s .z))) (.b .z))
          (.e (.b .z) (.b (.s .z))))))) = true :=
    q_wellScoped (c_wellScoped hGraph2 hUnique)
  let hTotalBody : WellScoped (d + 1) totalBody = true :=
    impF_wellScoped hTotalA hHasValue
  have hL := (eval_legal_general (E := E) (d := d) (F := F) (D := D)
    hF hD x env) hLegalBody
  have hT := (eval_total_general (E := E) (d := d) (F := F) (D := D)
    hF hD x env) hTotalBody
  change (Eval E (allF legalBody) (allF_wellScoped hLegalBody) x env ∧
      Eval E (allF totalBody) (allF_wellScoped hTotalBody) x env) ↔ _
  rw [hL, hT]

private theorem kpair_rankModel_iff {γ : Ordinal.{u}} {p a b : RankModel γ} :
    (∃ s t : RankModel γ,
        (∀ z : RankModel γ, z.val ∈ s.val ↔ z = a) ∧
        (∀ z : RankModel γ, z.val ∈ t.val ↔ z = a ∨ z = b) ∧
        (∀ z : RankModel γ, z.val ∈ p.val ↔ z = s ∨ z = t)) ↔
      IsKuratowskiPair p.val a.val b.val := by
  constructor
  · rintro ⟨s, t, hA, hB, hP⟩
    have hs_single : IsSingleton s.val a.val := by
      intro u
      constructor
      · intro hu
        have huV : u ∈ ZFSet.vonNeumann γ :=
          (ZFSet.isTransitive_vonNeumann γ).subset_of_mem s.property hu
        exact congrArg Subtype.val ((hA ⟨u, huV⟩).mp hu)
      · intro hu
        rw [hu]
        exact (hA a).mpr rfl
    have ht_pair : IsPairSet t.val a.val b.val := by
      intro u
      constructor
      · intro hu
        have huV : u ∈ ZFSet.vonNeumann γ :=
          (ZFSet.isTransitive_vonNeumann γ).subset_of_mem t.property hu
        rcases (hB ⟨u, huV⟩).mp hu with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      · rintro (hu | hu)
        · rw [hu]
          exact (hB a).mpr (Or.inl rfl)
        · rw [hu]
          exact (hB b).mpr (Or.inr rfl)
    have hp_pair : IsPairSet p.val s.val t.val := by
      intro u
      constructor
      · intro hu
        have huV : u ∈ ZFSet.vonNeumann γ :=
          (ZFSet.isTransitive_vonNeumann γ).subset_of_mem p.property hu
        rcases (hP ⟨u, huV⟩).mp hu with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      · rintro (hu | hu)
        · rw [hu]
          exact (hP s).mpr (Or.inl rfl)
        · rw [hu]
          exact (hP t).mpr (Or.inr rfl)
    exact ⟨s.val, t.val, hs_single, ht_pair, hp_pair⟩
  · rintro ⟨S, T, hS, hT, hP⟩
    have hSp : S ∈ p.val := (hP S).mpr (Or.inl rfl)
    have hTp : T ∈ p.val := (hP T).mpr (Or.inr rfl)
    have hSV : S ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem p.property hSp
    have hTV : T ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem p.property hTp
    let s : RankModel γ := ⟨S, hSV⟩
    let t : RankModel γ := ⟨T, hTV⟩
    refine ⟨s, t, ?_, ?_, ?_⟩
    · intro z
      constructor
      · intro hz
        exact Subtype.ext ((hS z.val).mp hz)
      · intro hz
        exact (hS z.val).mpr (congrArg Subtype.val hz)
    · intro z
      constructor
      · intro hz
        rcases (hT z.val).mp hz with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · rintro (hz | hz)
        · exact (hT z.val).mpr (Or.inl (congrArg Subtype.val hz))
        · exact (hT z.val).mpr (Or.inr (congrArg Subtype.val hz))
    · intro z
      constructor
      · intro hz
        rcases (hP z.val).mp hz with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · rintro (hz | hz)
        · exact (hP z.val).mpr (Or.inl (congrArg Subtype.val hz))
        · exact (hP z.val).mpr (Or.inr (congrArg Subtype.val hz))

/-- Values (and arguments) of graph maps built from a member of `V_γ` are
themselves members of `V_γ`. -/
private theorem graphMaps_mem_vonNeumann
    {γ : Ordinal.{u}}
    {F a b : ZFSet.{u}}
    (hF : F ∈ ZFSet.vonNeumann γ)
    (hmap : GraphMaps F a b) :
    a ∈ ZFSet.vonNeumann γ ∧ b ∈ ZFSet.vonNeumann γ := by
  rcases hmap with ⟨p, hpF, hk⟩
  have hEq : p = ZFSet.pair a b := isKuratowskiPair_iff.mp hk
  have hpV : p ∈ ZFSet.vonNeumann γ :=
    (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hF hpF
  have hpa : ({a} : ZFSet.{u}) ∈ p := by
    rw [hEq, ZFSet.pair]
    exact (ZFSet.mem_pair).mpr (Or.inl rfl)
  have hpaV : ({a} : ZFSet.{u}) ∈ ZFSet.vonNeumann γ :=
    (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hpV hpa
  have haV : a ∈ ZFSet.vonNeumann γ :=
    (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hpaV
      ((ZFSet.mem_singleton).mpr rfl)
  have hpb : ({a, b} : ZFSet.{u}) ∈ p := by
    rw [hEq, ZFSet.pair]
    exact (ZFSet.mem_pair).mpr (Or.inr rfl)
  have hpbV : ({a, b} : ZFSet.{u}) ∈ ZFSet.vonNeumann γ :=
    (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hpV hpb
  have hbV : b ∈ ZFSet.vonNeumann γ :=
    (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hpbV
      ((ZFSet.mem_pair).mpr (Or.inr rfl))
  exact ⟨haV, hbV⟩

/-- Rank-model semantics of `graphMapsAt` for an arbitrary ordinal height `γ`. -/
theorem eval_graphMapsAt_rankMem_iff
    {γ : Ordinal.{u}}
    {d : ℕ}
    {F a b : Var}
    (hF : WellScopedVar d F = true)
    (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (x : RankModel γ)
    (env : Fin d → RankModel γ) :
    Eval rankMem
      (graphMapsAt F a b)
      (graphMapsAt_wellScoped hF ha hb)
      x env ↔
    GraphMaps
      (EvalVar F hF x env).val
      (EvalVar a ha x env).val
      (EvalVar b hb x env).val := by
  rw [eval_graphMapsAt_iff (E := rankMem) hF ha hb x env]
  constructor
  · rintro ⟨p, hp, hK⟩
    refine ⟨p.val, hp, ?_⟩
    exact (kpair_rankModel_iff (p := p)
      (a := EvalVar a ha x env) (b := EvalVar b hb x env)).mp hK
  · rintro ⟨p, hp, hk⟩
    let pv : RankModel γ :=
      ⟨p, (ZFSet.isTransitive_vonNeumann γ).subset_of_mem
        (EvalVar F hF x env).property hp⟩
    refine ⟨pv, hp, ?_⟩
    exact (kpair_rankModel_iff (p := pv)
      (a := EvalVar a ha x env) (b := EvalVar b hb x env)).mpr hk

/-- Rank-model semantics of `funcGraphAt` for an arbitrary ordinal height `γ`
(with no `ω ≤ γ` or limit assumption). -/
theorem eval_funcGraphAt_rankMem_iff
    {γ : Ordinal.{u}}
    {d : ℕ}
    {F D : Var}
    (hF : WellScopedVar d F = true)
    (hD : WellScopedVar d D = true)
    (x : RankModel γ)
    (env : Fin d → RankModel γ) :
    Eval rankMem
      (funcGraphAt F D)
      (funcGraphAt_wellScoped hF hD)
      x env ↔
    IsFuncGraph
      (EvalVar F hF x env).val
      (EvalVar D hD x env).val := by
  rw [eval_funcGraphAt_iff (E := rankMem) hF hD x env]
  dsimp only
  set Fv : RankModel γ := EvalVar F hF x env
  set Dv : RankModel γ := EvalVar D hD x env
  constructor
  · intro hL
    constructor
    · intro p hpF
      have hpV : p ∈ ZFSet.vonNeumann γ :=
        (ZFSet.isTransitive_vonNeumann γ).subset_of_mem Fv.property hpF
      let pv : RankModel γ := ⟨p, hpV⟩
      rcases hL.1 pv hpF with ⟨a, b, haD, hK⟩
      exact ⟨a.val, b.val, haD,
        (kpair_rankModel_iff (p := pv) (a := a) (b := b)).mp hK⟩
    · intro a haD
      have haV : a ∈ ZFSet.vonNeumann γ :=
        (ZFSet.isTransitive_vonNeumann γ).subset_of_mem Dv.property haD
      let av : RankModel γ := ⟨a, haV⟩
      rcases hL.2 av haD with ⟨b, hM, hUniq⟩
      have hmap : GraphMaps Fv.val av.val b.val := by
        rcases hM with ⟨p, hpF, hK⟩
        exact ⟨p.val, hpF,
          (kpair_rankModel_iff (p := p) (a := av) (b := b)).mp hK⟩
      refine ⟨b.val, hmap, ?_⟩
      intro b' hmap'
      have hb'V : b' ∈ ZFSet.vonNeumann γ :=
        (graphMaps_mem_vonNeumann Fv.property hmap').2
      let bv : RankModel γ := ⟨b', hb'V⟩
      have hMmaps : ∃ p : RankModel γ, rankMem p Fv ∧
          ∃ s t : RankModel γ,
            (∀ z : RankModel γ, rankMem z s ↔ z = av) ∧
            (∀ z : RankModel γ, rankMem z t ↔ z = av ∨ z = bv) ∧
            (∀ z : RankModel γ, rankMem z p ↔ z = s ∨ z = t) := by
        rcases hmap' with ⟨p, hpF, hk⟩
        have hpV : p ∈ ZFSet.vonNeumann γ :=
          (ZFSet.isTransitive_vonNeumann γ).subset_of_mem Fv.property hpF
        let pv : RankModel γ := ⟨p, hpV⟩
        refine ⟨pv, hpF, ?_⟩
        exact (kpair_rankModel_iff (p := pv) (a := av) (b := bv)).mpr hk
      have hbv : bv = b := hUniq bv hMmaps
      exact congrArg Subtype.val hbv
  · intro hG
    constructor
    · intro p hpF
      rcases hG.1 p.val hpF with ⟨aZ, bZ, haD, hk⟩
      have haV : aZ ∈ ZFSet.vonNeumann γ :=
        (graphMaps_mem_vonNeumann Fv.property ⟨p.val, hpF, hk⟩).1
      have hbV : bZ ∈ ZFSet.vonNeumann γ :=
        (graphMaps_mem_vonNeumann Fv.property ⟨p.val, hpF, hk⟩).2
      let aR : RankModel γ := ⟨aZ, haV⟩
      let bR : RankModel γ := ⟨bZ, hbV⟩
      exact ⟨aR, bR, haD,
        (kpair_rankModel_iff (p := p) (a := aR) (b := bR)).mpr hk⟩
    · intro a haD
      have haV : a.val ∈ ZFSet.vonNeumann γ :=
        (ZFSet.isTransitive_vonNeumann γ).subset_of_mem Dv.property haD
      let aR : RankModel γ := ⟨a.val, haV⟩
      rcases hG.2 a.val haD with ⟨bZ, hmap, huniq⟩
      have hbV : bZ ∈ ZFSet.vonNeumann γ :=
        (graphMaps_mem_vonNeumann Fv.property hmap).2
      let bR : RankModel γ := ⟨bZ, hbV⟩
      refine ⟨bR, ?_, ?_⟩
      · rcases hmap with ⟨p, hpF, hk⟩
        have hpV : p ∈ ZFSet.vonNeumann γ :=
          (ZFSet.isTransitive_vonNeumann γ).subset_of_mem Fv.property hpF
        let pv : RankModel γ := ⟨p, hpV⟩
        refine ⟨pv, hpF, ?_⟩
        exact (kpair_rankModel_iff (p := pv) (a := aR) (b := bR)).mpr hk
      · intro b' hMb'
        rcases hMb' with ⟨p, hpF, hK⟩
        have hk := (kpair_rankModel_iff (p := p) (a := aR) (b := b')).mp hK
        have hmap' : GraphMaps Fv.val a.val b'.val := ⟨p.val, hpF, hk⟩
        exact Subtype.ext (huniq b'.val hmap')

/-- The empty graph on the empty domain is a functional graph. -/
theorem isFuncGraph_empty_zero :
    IsFuncGraph
      (∅ : ZFSet.{0})
      (vnNat.{0} 0) := by
  constructor
  · intro p hp
    exact (ZFSet.notMem_empty p hp).elim
  · intro a ha
    have ha' : a ∈ (∅ : ZFSet.{0}) := by simpa only [vnNat_zero] using ha
    exact (ZFSet.notMem_empty a ha').elim

/-- The graph `{⟨0,0⟩,⟨0,1⟩}` is not functional on `vnNat 1`. -/
theorem not_isFuncGraph_multivalued :
    ¬ IsFuncGraph
      ({ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0),
        ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 1)} : ZFSet.{0})
      (vnNat.{0} 1) := by
  intro hF
  have h0D : vnNat.{0} 0 ∈ vnNat.{0} 1 :=
    mem_vnNat_iff.mpr ⟨0, by decide, rfl⟩
  rcases hF.2 (vnNat.{0} 0) h0D with ⟨b, _, huniq⟩
  have hmap0 : GraphMaps
      ({ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0),
        ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 1)} : ZFSet.{0})
      (vnNat.{0} 0) (vnNat.{0} 0) := by
    refine ⟨ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0), ?_, ?_⟩
    · exact (ZFSet.mem_pair).mpr (Or.inl rfl)
    · rw [isKuratowskiPair_iff]
  have hmap1 : GraphMaps
      ({ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0),
        ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 1)} : ZFSet.{0})
      (vnNat.{0} 0) (vnNat.{0} 1) := by
    refine ⟨ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 1), ?_, ?_⟩
    · exact (ZFSet.mem_pair).mpr (Or.inr rfl)
    · rw [isKuratowskiPair_iff]
  have h01 : vnNat.{0} 0 = vnNat.{0} 1 :=
    (huniq (vnNat.{0} 0) hmap0).trans (huniq (vnNat.{0} 1) hmap1).symm
  exact Nat.zero_ne_one (vnNat_injective h01)

/-- The graph `{⟨0,0⟩}` is incomplete on `vnNat 2`: input `1` has no value. -/
theorem not_isFuncGraph_incomplete :
    ¬ IsFuncGraph
      ({ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0)} : ZFSet.{0})
      (vnNat.{0} 2) := by
  intro hF
  have h1D : vnNat.{0} 1 ∈ vnNat.{0} 2 :=
    mem_vnNat_iff.mpr ⟨1, by decide, rfl⟩
  rcases hF.2 (vnNat.{0} 1) h1D with ⟨b, hb, _⟩
  rcases hb with ⟨p, hp, hk⟩
  rw [ZFSet.mem_singleton] at hp
  subst hp
  have hpair := ZFSet.pair_inj.mp (isKuratowskiPair_iff.mp hk)
  exact Nat.zero_ne_one (vnNat_injective hpair.1)

/-- The graph `{⟨0,0⟩,⟨1,0⟩}` has a pair whose first coordinate is outside `vnNat 1`. -/
theorem not_isFuncGraph_out_of_domain :
    ¬ IsFuncGraph
      ({ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0),
        ZFSet.pair (vnNat.{0} 1) (vnNat.{0} 0)} : ZFSet.{0})
      (vnNat.{0} 1) := by
  intro hF
  have hmem : ZFSet.pair (vnNat.{0} 1) (vnNat.{0} 0) ∈
      ({ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0),
        ZFSet.pair (vnNat.{0} 1) (vnNat.{0} 0)} : ZFSet.{0}) :=
    (ZFSet.mem_pair).mpr (Or.inr rfl)
  rcases hF.1 _ hmem with ⟨a, b, haD, hk⟩
  rcases mem_vnNat_iff.mp haD with ⟨j, hj, ha⟩
  have hpair := ZFSet.pair_inj.mp (isKuratowskiPair_iff.mp hk)
  have h1j : (1 : ℕ) = j := vnNat_injective (hpair.1.trans ha)
  omega

/-- The graph `{⟨0,0⟩,∅}` is invalid because the empty set is not a Kuratowski pair. -/
theorem not_isFuncGraph_nonpair_junk :
    ¬ IsFuncGraph
      ({ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0), (∅ : ZFSet.{0})} : ZFSet.{0})
      (vnNat.{0} 1) := by
  intro hF
  have hmem : (∅ : ZFSet.{0}) ∈
      ({ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0), (∅ : ZFSet.{0})} : ZFSet.{0}) :=
    (ZFSet.mem_pair).mpr (Or.inr rfl)
  rcases hF.1 _ hmem with ⟨a, b, _, hk⟩
  have heq : (∅ : ZFSet.{0}) = ZFSet.pair a b := isKuratowskiPair_iff.mp hk
  have hmem2 : ({a} : ZFSet.{0}) ∈ ZFSet.pair a b := by
    rw [ZFSet.pair]
    exact (ZFSet.mem_pair).mpr (Or.inl rfl)
  rw [← heq] at hmem2
  exact ZFSet.notMem_empty ({a} : ZFSet.{0}) hmem2

/-- In `V_ω`, the canonical graph `{⟨0,0⟩,⟨1,2⟩}` is a functional graph on
`vnNat 2`; it has a diagonal pair and a value outside the domain. -/
theorem vOmega_funcGraph_double_two_true :
    Eval rankMem
      (funcGraphAt .x (.b .z))
      (funcGraphAt_wellScoped (by decide) (by decide))
      ⟨natSeqGraph.{0} (fun i => 2 * i) 2,
        natSeqGraph_mem_vonNeumann le_rfl (fun i => 2 * i) 2⟩
      (pushEnv
        ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩
        Fin.elim0) := by
  let x0 : RankModel Ordinal.omega0.{0} :=
    ⟨natSeqGraph.{0} (fun i => 2 * i) 2,
      natSeqGraph_mem_vonNeumann le_rfl (fun i => 2 * i) 2⟩
  let d0 : RankModel Ordinal.omega0.{0} :=
    ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩
  let env : Fin 1 → RankModel Ordinal.omega0.{0} := pushEnv d0 Fin.elim0
  change Eval rankMem
    (funcGraphAt .x (.b .z))
    (funcGraphAt_wellScoped (by decide) (by decide)) x0 env
  rw [eval_funcGraphAt_rankMem_iff (hF := by decide) (hD := by decide)]
  change IsFuncGraph
    (natSeqGraph.{0} (fun i => 2 * i) 2)
    (vnNat.{0} 2)
  exact isFuncGraph_natSeqGraph (fun i => 2 * i) 2

/-! ## Axiom audit -/

#print axioms GraphMaps
#print axioms IsFuncGraph
#print axioms natSeqGraph
#print axioms graphMapsAt
#print axioms funcGraphAt
#print axioms mem_natSeqGraph_iff
#print axioms graphMaps_natSeqGraph_iff
#print axioms isFuncGraph_natSeqGraph
#print axioms rank_natSeqGraph_lt_omega0
#print axioms natSeqGraph_mem_vonNeumann
#print axioms graphMaps_unique
#print axioms exists_graphMaps
#print axioms graphMaps_iter_unique
#print axioms graphMapsAt_wellScoped
#print axioms funcGraphAt_wellScoped
#print axioms eval_graphMapsAt_iff
#print axioms eval_funcGraphAt_iff
#print axioms eval_graphMapsAt_rankMem_iff
#print axioms eval_funcGraphAt_rankMem_iff
#print axioms isFuncGraph_empty_zero
#print axioms not_isFuncGraph_multivalued
#print axioms not_isFuncGraph_incomplete
#print axioms not_isFuncGraph_out_of_domain
#print axioms not_isFuncGraph_nonpair_junk
#print axioms vOmega_funcGraph_double_two_true

end Kether
