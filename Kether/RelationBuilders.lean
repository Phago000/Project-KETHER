/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.ArithmeticTemplates

/-!
# Uniform relation builders

This file defines relation builders `Var → Var → Formula` and their uniform
well-scopedness and representation predicates, together with the depth-one
adapter, relational composition, and their semantic closure theorems.
-/

@[expose] public section

namespace Kether

universe u

/-- A uniform binary relation constructor, with input variable first and output
variable second. -/
abbrev RelBuilder := Var → Var → Formula

/-- Uniform syntactic validity of a relation builder at arbitrary binding depth. -/
def RelWellScoped (R : RelBuilder) : Prop :=
  ∀ {d : ℕ} {i o : Var},
    WellScopedVar d i = true →
    WellScopedVar d o = true →
    WellScoped d (R i o) = true

/-- Uniform semantic representation of a natural function by a relation builder,
for arbitrary binding depth, arbitrary variable arguments, arbitrary external value,
and every rank model `V_γ` with `ω ≤ γ`. -/
def RelRepresents (R : RelBuilder) (hws : RelWellScoped R) (f : ℕ → ℕ) : Prop :=
  ∀ {γ : Ordinal.{u}} (_ : Ordinal.omega0 ≤ γ) {d : ℕ} {i o : Var}
    (hi : WellScopedVar d i = true) (ho : WellScopedVar d o = true)
    (a : RankModel γ) (env : Fin d → RankModel γ) (n : ℕ),
    (EvalVar i hi a env).val = vnNat.{u} n →
    (Eval rankMem (R i o) (hws hi ho) a env ↔
      (EvalVar o ho a env).val = vnNat.{u} (f n))

/-- Evaluate a relation builder at depth one with input `y = b z` and output `x`. -/
def toDepth1 (R : RelBuilder) : Formula :=
  R (.b .z) .x

/-- Relational composition: `∃ z, R₁(i,z) ∧ R₂(z,o)`, i.e. first `R₁`, then `R₂`. -/
def compRel (R₁ R₂ : RelBuilder) : RelBuilder :=
  fun i o =>
    .q
      (.c
        (R₁ (liftVar i) (.b .z))
        (R₂ (.b .z) (liftVar o)))

/-- The depth-one adapter is syntactically valid. -/
theorem toDepth1_valid
    {R : RelBuilder}
    (hws : RelWellScoped R) :
    WellScoped 1 (toDepth1 R) = true := by
  simpa only [toDepth1] using
    hws (d := 1) (i := .b .z) (o := .x) (by decide) (by decide)

/-- The depth-one adapter has uniform representation semantics. -/
theorem eval_toDepth1_iff
    {R : RelBuilder}
    {hws : RelWellScoped R}
    {f : ℕ → ℕ}
    (hrep : RelRepresents.{u} R hws f)
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    (n : ℕ)
    (a : RankModel γ) :
    Eval rankMem (toDepth1 R)
      (toDepth1_valid hws) a
      (pushEnv
        ⟨vnNat.{u} n,
          vnNat_mem_vonNeumann_of_omega0_le hγ n⟩
        Fin.elim0) ↔
      a.val = vnNat.{u} (f n) := by
  let yn : RankModel γ :=
    ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le hγ n⟩
  have hin : (EvalVar (.b .z) (d := 1) (by decide) a (pushEnv yn Fin.elim0)).val =
      vnNat.{u} n := by
    change (pushEnv yn Fin.elim0 0).val = vnNat.{u} n
    rw [pushEnv_zero]
  have h := hrep (γ := γ) hγ (d := 1) (i := .b .z) (o := .x)
    (by decide) (by decide) a (pushEnv yn Fin.elim0) n hin
  simpa only [toDepth1, EvalVar] using h

/-- Every represented function lifts through a binding step. -/
theorem name_of_relRepresents
    {R : RelBuilder}
    {hws : RelWellScoped R}
    {f : ℕ → ℕ}
    (hrep : RelRepresents.{u} R hws f)
    {γ : Ordinal.{u}}
    {hγ : Ordinal.omega0 ≤ γ}
    {φ : Formula}
    {n : ℕ}
    (hφ : Name γ hγ φ n) :
    Name γ hγ
      (bindStep φ (toDepth1 R))
      (f n) :=
  name_bindStep hφ (toDepth1_valid hws)
    (fun a => eval_toDepth1_iff (hws := hws) hrep hγ n a)

/-- The successor template is a uniformly well-scoped relation builder. -/
theorem succAt_relWellScoped :
    RelWellScoped succAt := by
  intro d i o hi ho
  exact succAt_wellScoped hi ho

private theorem evalVar_bound_zero {M : Type u} {d : ℕ} (a y : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv a (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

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

/-- The successor template represents `n ↦ n+1` uniformly in all parameters. -/
theorem succAt_represents :
    RelRepresents.{u}
      succAt
      succAt_relWellScoped
      (fun n => n + 1) := by
  intro γ hγ d i o hi ho a env n hin
  rw [eval_succAt_rankMem_iff_union (γ := γ) (d := d) (inp := i) (out := o) hi ho a env]
  rw [hin, vnNat_succ]

/-- The doubling template is a uniformly well-scoped relation builder. -/
theorem doubleAt_relWellScoped :
    RelWellScoped doubleAt := by
  intro d i o hi ho
  exact doubleAt_wellScoped hi ho

private theorem eval_matchingAt_lift_rankMem_iff {γ : Ordinal.{u}} {d : ℕ}
    {i o : Var} (hi : WellScopedVar d i = true) (ho : WellScopedVar d o = true)
    (vM : RankModel γ) (a : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem
      (matchingAt (.b .z) (liftVar i) (liftVar o))
      (matchingAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped hi) (liftVar_wellScoped ho))
      a (pushEnv vM env) ↔
      IsMatching vM.val (EvalVar i hi a env).val (EvalVar o ho a env).val := by
  have h := eval_matchingAt_rankMem_iff (γ := γ) (d := d + 1)
    (vM := .b .z) (y := liftVar i) (out := liftVar o)
    (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hi) (liftVar_wellScoped ho)
    a (pushEnv vM env)
  rw [h]
  simp only [evalVar_liftVar hi a vM env, evalVar_liftVar ho a vM env]
  have hz : (EvalVar (.b .z) (d := d + 1)
      (by simp [WellScopedVar, Index.toNat]) a (pushEnv vM env)) = vM := by
    exact evalVar_bound_zero (M := RankModel γ) (d := d) (a := a) (y := vM) (env := env)
      (hv := by simp [WellScopedVar, Index.toNat])
  rw [hz]

/-- The doubling template represents `n ↦ 2*n` uniformly in all parameters. -/
theorem doubleAt_represents :
    RelRepresents.{u}
      doubleAt
      doubleAt_relWellScoped
      (fun n => 2 * n) := by
  intro γ hγ d i o hi ho a env n hin
  let yi : RankModel γ := EvalVar i hi a env
  let yo : RankModel γ := EvalVar o ho a env
  change Eval rankMem (doubleAt i o) (doubleAt_wellScoped hi ho) a env ↔
    yo.val = vnNat.{u} (2 * n)
  rw [eval_doubleAt_iff (E := rankMem) (d := d) (y := i) (out := o) hi ho a env]
  rw [eval_ordinalAt_rankMem_iff (hu := ho) (a := a) (env := env)]
  constructor
  · rintro ⟨hord, vM, hm⟩
    have hm₁ : IsMatching vM.val yi.val yo.val :=
      (eval_matchingAt_lift_rankMem_iff (γ := γ) (d := d) hi ho vM a env).mp hm
    have hm₂ : IsMatching vM.val (vnNat.{u} n) yo.val := by
      simpa [yi, hin] using hm₁
    exact (exists_isMatching_iff_of_isOrdinal (γ := γ) hγ n yo).mp ⟨hord, ⟨vM, hm₂⟩⟩
  · intro hout
    rcases (exists_isMatching_iff_of_isOrdinal (γ := γ) hγ n yo).mpr hout with
      ⟨hord, M, hM⟩
    refine ⟨hord, M, ?_⟩
    apply (eval_matchingAt_lift_rankMem_iff (γ := γ) (d := d) hi ho M a env).mpr
    simpa [yi, hin] using hM

/-- Relational composition preserves uniform well-scopedness. -/
theorem compRel_relWellScoped
    {R₁ R₂ : RelBuilder}
    (h₁ : RelWellScoped R₁)
    (h₂ : RelWellScoped R₂) :
    RelWellScoped (compRel R₁ R₂) := by
  intro d i o hi ho
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  simp only [compRel, WellScoped, Bool.and_eq_true]
  exact ⟨h₁ (liftVar_wellScoped hi) hb, h₂ hb (liftVar_wellScoped ho)⟩

/-- Relational composition represents function composition in the order
`n ↦ g (f n)`. -/
theorem compRel_represents
    {R₁ R₂ : RelBuilder}
    {h₁ : RelWellScoped R₁}
    {h₂ : RelWellScoped R₂}
    {f g : ℕ → ℕ}
    (hr₁ : RelRepresents.{u} R₁ h₁ f)
    (hr₂ : RelRepresents.{u} R₂ h₂ g) :
    RelRepresents.{u}
      (compRel R₁ R₂)
      (compRel_relWellScoped h₁ h₂)
      (fun n => g (f n)) := by
  intro γ hγ d i o hi ho a env n hin
  let yi : RankModel γ := EvalVar i hi a env
  let yo : RankModel γ := EvalVar o ho a env
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hR1 (z : RankModel γ) :
      Eval rankMem (R₁ (liftVar i) (.b .z))
        (h₁ (liftVar_wellScoped hi) hb) a (pushEnv z env) ↔
        z.val = vnNat.{u} (f n) := by
    have hbz : EvalVar (.b .z) (d := d + 1) hb a (pushEnv z env) = z :=
      evalVar_bound_zero (M := RankModel γ) (d := d) (a := a) (y := z) (env := env)
        (hv := hb)
    have h := hr₁ (γ := γ) hγ (d := d + 1) (i := liftVar i) (o := .b .z)
      (liftVar_wellScoped hi) hb a (pushEnv z env) n (by
        simpa [yi, evalVar_liftVar hi a z env] using hin)
    simpa [hbz, evalVar_liftVar hi a z env] using h
  have hR2 (z : RankModel γ) (hz : z.val = vnNat.{u} (f n)) :
      Eval rankMem (R₂ (.b .z) (liftVar o))
        (h₂ hb (liftVar_wellScoped ho)) a (pushEnv z env) ↔
        yo.val = vnNat.{u} (g (f n)) := by
    have hbz : EvalVar (.b .z) (d := d + 1) hb a (pushEnv z env) = z :=
      evalVar_bound_zero (M := RankModel γ) (d := d) (a := a) (y := z) (env := env)
        (hv := hb)
    have h := hr₂ (γ := γ) hγ (d := d + 1) (i := .b .z) (o := liftVar o)
      hb (liftVar_wellScoped ho) a (pushEnv z env) (f n) (by simpa [hbz] using hz)
    simpa [hbz, evalVar_liftVar ho a z env, yo] using h
  change Eval rankMem (compRel R₁ R₂ i o)
      (compRel_relWellScoped h₁ h₂ hi ho) a env ↔
      yo.val = vnNat.{u} (g (f n))
  simp only [compRel, Eval]
  constructor
  · rintro ⟨z, hz1, hz2⟩
    have hz : z.val = vnNat.{u} (f n) := (hR1 z).mp hz1
    exact (hR2 z hz).mp hz2
  · intro hout
    let z0 : RankModel γ :=
      ⟨vnNat.{u} (f n), vnNat_mem_vonNeumann_of_omega0_le hγ (f n)⟩
    refine ⟨z0, (hR1 z0).mpr rfl, (hR2 z0 rfl).mpr hout⟩

/-! ## Axiom audit -/

#print axioms RelBuilder
#print axioms RelWellScoped
#print axioms RelRepresents
#print axioms toDepth1
#print axioms compRel
#print axioms toDepth1_valid
#print axioms eval_toDepth1_iff
#print axioms name_of_relRepresents
#print axioms succAt_relWellScoped
#print axioms succAt_represents
#print axioms doubleAt_relWellScoped
#print axioms doubleAt_represents
#print axioms compRel_relWellScoped
#print axioms compRel_represents

end Kether
