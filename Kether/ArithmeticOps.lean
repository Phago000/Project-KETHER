/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.BinaryRelations

/-!
# Object-language addition and multiplication builders

This file builds the ternary relations `addAt a b out` (for `out = a + b`) and
`mulAt a b out` (for `out = a * b`) as finite-graph recursions.  Both use a
bounded step quantifier over `i ∈ b`; the domain is `b + 1`, and no value is
assumed to be a natural in advance.  The constant-zero relation and the
successor template from the previous levels are reused unchanged.
-/

@[expose] public section

namespace Kether

universe u

/-! ## Addition: `out = a + b` by iterating successor from `a` -/

/-- Base clause for addition: the graph maps `0` to the first input `a`. -/
def addBase (a : Var) : Formula :=
  .q (.c (zeroAt (.b .z))
    (graphMapsAt (.b (.s (.s .z))) (.b .z)
      (liftVar (liftVar (liftVar a)))))

/-- Step clause for addition: every graph edge `i ↦ x` extends to `i+1 ↦ x+1`. -/
def addStep (b : Var) : Formula :=
  let cond : Formula := .m (.b .z) (liftVar (liftVar (liftVar b)))
  let succPred : Formula := succAt (.b (.s .z)) (.b .z)
  let antecedent : Formula :=
    .c
      (graphMapsAt (.b (.s (.s (.s (.s (.s .z))))))
        (.b (.s (.s (.s .z)))) (.b (.s .z)))
      (graphMapsAt (.b (.s (.s (.s (.s (.s .z))))))
        (.b (.s (.s .z))) (.b .z))
  allF (impF cond (allF (impF succPred (allF (allF (impF antecedent succPred))))))

/-- Object-language addition builder: `addAt a b out` means `out = a + b`,
using a functional graph on `D = b + 1` whose initial value is `a` and whose
step is successor. -/
def addAt (a b out : Var) : Formula :=
  let b₂ : Var := liftVar (liftVar b)
  let out₂ : Var := liftVar (liftVar out)
  let F : Var := .b (.s .z)
  let D : Var := .b .z
  .q (.q
    (.c (succAt b₂ D)
      (.c (funcGraphAt F D)
        (.c (addBase a)
          (.c (addStep b)
            (graphMapsAt F b₂ out₂))))))

/-- Base clause for multiplication: the graph maps `0` to `0`. -/
def mulBase : Formula :=
  .q (.c (zeroAt (.b .z))
    (graphMapsAt (.b (.s (.s .z))) (.b .z) (.b .z)))

/-- Step clause for multiplication: every graph edge `i ↦ x` extends to
`i+1 ↦ x + a`, using the object-language addition builder. -/
def mulStep (a b : Var) : Formula :=
  let cond : Formula := .m (.b .z) (liftVar (liftVar (liftVar b)))
  let succPred : Formula := succAt (.b (.s .z)) (.b .z)
  let antecedent : Formula :=
    .c
      (graphMapsAt (.b (.s (.s (.s (.s (.s .z))))))
        (.b (.s (.s (.s .z)))) (.b (.s .z)))
      (graphMapsAt (.b (.s (.s (.s (.s (.s .z))))))
        (.b (.s (.s .z))) (.b .z))
  let sum : Formula :=
    addAt
      (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a))))))
      (.b (.s .z)) (.b .z)
  allF (impF cond (allF (impF succPred (allF (allF (impF antecedent sum))))))

/-- Object-language multiplication builder: `mulAt a b out` means
`out = a * b`, using a functional graph on `D = b + 1` starting at `0` with
step `x ↦ x + a`. -/
def mulAt (a b out : Var) : Formula :=
  let b₂ : Var := liftVar (liftVar b)
  let out₂ : Var := liftVar (liftVar out)
  let F : Var := .b (.s .z)
  let D : Var := .b .z
  .q (.q
    (.c (succAt b₂ D)
      (.c (funcGraphAt F D)
        (.c mulBase
          (.c (mulStep a b)
            (graphMapsAt F b₂ out₂))))))

/-! ## Local well-scopedness helpers -/

private theorem m_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp [WellScoped, hu, hv]

private theorem c_ws {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp [WellScoped, hφ, hψ]

private theorem addBase_wellScoped {d : ℕ} {a : Var}
    (ha : WellScopedVar d a = true) :
    WellScoped (d + 2) (addBase a) = true := by
  have hb0 : WellScopedVar (d + 3) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hF : WellScopedVar (d + 3) (.b (.s (.s .z))) = true := by
    simp [WellScopedVar, Index.toNat]
  have ha3 : WellScopedVar (d + 3)
      (liftVar (liftVar (liftVar a))) = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha))
  apply allF_wellScoped
  apply c_ws
  · exact zeroAt_wellScoped hb0
  · exact graphMapsAt_wellScoped hF hb0 ha3

private theorem addStep_wellScoped {d : ℕ} {b : Var}
    (hb : WellScopedVar d b = true) :
    WellScoped (d + 2) (addStep b) = true := by
  have hb3 : WellScopedVar (d + 3)
      (liftVar (liftVar (liftVar b))) = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb))
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws (by simp [WellScopedVar, Index.toNat]) hb3
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
    · apply allF_wellScoped
      apply allF_wellScoped
      apply impF_wellScoped
      · apply c_ws
        · exact graphMapsAt_wellScoped
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
        · exact graphMapsAt_wellScoped
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
      · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])

private theorem mulBase_wellScoped (d : ℕ) :
    WellScoped (d + 2) mulBase = true := by
  have hb0 : WellScopedVar (d + 3) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hF : WellScopedVar (d + 3) (.b (.s (.s .z))) = true := by
    simp [WellScopedVar, Index.toNat]
  apply allF_wellScoped
  apply c_ws
  · exact zeroAt_wellScoped hb0
  · exact graphMapsAt_wellScoped hF hb0 hb0

private theorem addAt_relWellScoped2_aux :
    RelWellScoped2 addAt := by
  intro d a b out ha hb ho
  have hb2 : WellScopedVar (d + 2) (liftVar (liftVar b)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hb)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hF2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hD2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  simp only [addAt, WellScoped, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact succAt_wellScoped hb2 hD2
  · exact funcGraphAt_wellScoped hF2 hD2
  · exact addBase_wellScoped (d := d) ha
  · exact addStep_wellScoped (d := d) hb
  · exact graphMapsAt_wellScoped hF2 hb2 ho2

/-- `addAt` is uniformly well-scoped. -/
theorem addAt_relWellScoped2 : RelWellScoped2 addAt :=
  addAt_relWellScoped2_aux

private theorem mulStep_wellScoped {d : ℕ} {a b : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true) :
    WellScoped (d + 2) (mulStep a b) = true := by
  have hb3 : WellScopedVar (d + 3)
      (liftVar (liftVar (liftVar b))) = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb))
  have ha6 : WellScopedVar (d + 6)
      (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a)))))) = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))))
  have hb6 : WellScopedVar (d + 6) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hb0 : WellScopedVar (d + 6) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hAdd : WellScoped (d + 6)
      (addAt
        (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a))))))
        (.b (.s .z)) (.b .z)) = true :=
    addAt_relWellScoped2 ha6 hb6 hb0
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws (by simp [WellScopedVar, Index.toNat]) hb3
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
    · apply allF_wellScoped
      apply allF_wellScoped
      apply impF_wellScoped
      · apply c_ws
        · exact graphMapsAt_wellScoped
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
        · exact graphMapsAt_wellScoped
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
      · exact hAdd

/-- `mulAt` is uniformly well-scoped. -/
theorem mulAt_relWellScoped2 : RelWellScoped2 mulAt := by
  intro d a b out ha hb ho
  have hb2 : WellScopedVar (d + 2) (liftVar (liftVar b)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hb)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hF2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hD2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  simp only [mulAt, WellScoped, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact succAt_wellScoped hb2 hD2
  · exact funcGraphAt_wellScoped hF2 hD2
  · exact mulBase_wellScoped d
  · exact mulStep_wellScoped (d := d) ha hb
  · exact graphMapsAt_wellScoped hF2 hb2 ho2

/-! ## Evaluation helpers for lifted parameters and universal implications -/

/-- Lifting an outer variable under two binders preserves its value. -/
theorem evalVar_lift2_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {hv' : WellScopedVar (d + 2) (liftVar (liftVar v)) = true}
    (a x y : M) (env : Fin d → M) :
    EvalVar (liftVar (liftVar v)) hv' a (pushEnv y (pushEnv x env)) =
      EvalVar v hv a env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i => simp [liftVar, EvalVar, pushEnv, Index.toNat]

/-- Lifting an outer variable under three binders preserves its value. -/
theorem evalVar_lift3_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {hv' : WellScopedVar (d + 3) (liftVar (liftVar (liftVar v))) = true}
    (a x y z : M) (env : Fin d → M) :
    EvalVar (liftVar (liftVar (liftVar v))) hv' a
      (pushEnv z (pushEnv y (pushEnv x env))) = EvalVar v hv a env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i => simp [liftVar, EvalVar, pushEnv, Index.toNat]

/-- Lifting an outer variable under six binders preserves its value. -/
theorem evalVar_lift6_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {hv' : WellScopedVar (d + 6)
      (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar v)))))) = true}
    (a z6 z5 z4 z3 z2 z1 : M) (env : Fin d → M) :
    EvalVar (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar v)))))) hv' a
      (pushEnv z6 (pushEnv z5 (pushEnv z4 (pushEnv z3 (pushEnv z2 (pushEnv z1 env)))))) =
      EvalVar v hv a env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i => simp [liftVar, EvalVar, pushEnv, Index.toNat]

/-- Arbitrary-proof unfolding of `allF`. -/
private theorem eval_allF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ : Formula} {h : WellScoped d (allF φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allF φ) h a env ↔ ∀ y : M, Eval E φ h a (pushEnv y env) := by
  have hφ : WellScoped (d + 1) φ = true := by
    simpa only [allF, WellScoped] using h
  have he : (allF_wellScoped hφ : WellScoped d (allF φ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  simpa only [allF, WellScoped] using eval_allF_iff (E := E) (hφ := hφ) a env

/-- Arbitrary-proof unfolding of `impF`. -/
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

/-- Forward step-law extraction for `addAt`: the step clause of the addition
graph forces every graph edge to follow successor. -/
private theorem addStep_sound_aux
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {b : Var} (hb : WellScopedVar d b = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (n : ℕ)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n)
    {F D : RankModel γ}
    {hws : WellScoped (d + 2) (addStep b) = true}
    (h4 : Eval rankMem (addStep b) hws A (pushEnv D (pushEnv F env))) :
    ∀ i' < n, ∀ x y : ZFSet.{u},
      GraphMaps F.val (vnNat.{u} i') x →
      GraphMaps F.val (vnNat.{u} (i' + 1)) y →
      ∀ k : ℕ, x = vnNat.{u} k → y = vnNat.{u} (k + 1) := by
  intro i' hi' x y hxmap hymap k hxval
  have hxV : x ∈ ZFSet.vonNeumann γ :=
    (graphMaps_mem_vonNeumann_pub F.property hxmap).2
  have hyV : y ∈ ZFSet.vonNeumann γ :=
    (graphMaps_mem_vonNeumann_pub F.property hymap).2
  let iv : RankModel γ :=
    ⟨vnNat.{u} i', vnNat_mem_vonNeumann_of_omega0_le hγ i'⟩
  let i'v : RankModel γ :=
    ⟨vnNat.{u} (i' + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (i' + 1)⟩
  let xv : RankModel γ := ⟨x, hxV⟩
  let yv : RankModel γ := ⟨y, hyV⟩
  have hivmem : iv.val ∈ (EvalVar b hb A env).val := by
    rw [hn]
    exact (vnNat_mem_iff i' n).mpr hi'
  have h4a := (eval_allF_iff_any (E := rankMem) (d := d + 2)
    (a := A) (env := pushEnv D (pushEnv F env))).mp h4
  have h4b0 := (eval_impF_iff_any (E := rankMem) (d := d + 3)
    (a := A) (env := pushEnv iv (pushEnv D (pushEnv F env)))).mp (h4a iv)
  have hmws : WellScoped (d + 3)
      (.m (.b .z) (liftVar (liftVar (liftVar b)))) = true :=
    m_ws (by simp [WellScopedVar, Index.toNat])
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb)))
  have hpre : Eval rankMem
      (.m (.b .z) (liftVar (liftVar (liftVar b))))
      hmws A (pushEnv iv (pushEnv D (pushEnv F env))) := by
    simp only [Eval]
    change iv.val ∈ (EvalVar (liftVar (liftVar (liftVar b)))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb))) A
        (pushEnv iv (pushEnv D (pushEnv F env)))).val
    rw [evalVar_lift3_any (hv := hb)]
    exact hivmem
  have h4b := h4b0 hpre
  have h4c := (eval_allF_iff_any (E := rankMem) (d := d + 3)
    (a := A) (env := pushEnv iv (pushEnv D (pushEnv F env)))).mp h4b
  have h4d := (eval_impF_iff_any (E := rankMem) (d := d + 4)
    (a := A) (env := pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).mp
      (h4c i'v)
  have hiv4 : EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv (pushEnv D (pushEnv F env))
  have hi'v4 : EvalVar (.b .z) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) = i'v :=
    evalVar_bound_zero A i'v (pushEnv iv (pushEnv D (pushEnv F env)))
  have hin4 : (EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).val = vnNat i' := by
    rw [hiv4]
  have hsuccws : WellScoped (d + 4) (succAt (.b (.s .z)) (.b .z)) = true :=
    succAt_wellScoped (d := d + 4) (inp := .b (.s .z)) (out := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
  have hsucc : Eval rankMem (succAt (.b (.s .z)) (.b .z))
      hsuccws A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) := by
    refine (eval_succAt_of_input_any (γ := γ) hγ (d := d + 4)
      (inp := .b (.s .z)) (out := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) i' hin4).mpr ?_
    rw [hi'v4]
  have h4e := h4d hsucc
  have h4f := (eval_allF_iff_any (E := rankMem) (d := d + 4)
    (a := A) (env := pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).mp h4e
  have h4g := (eval_allF_iff_any (E := rankMem) (d := d + 5)
    (a := A) (env := pushEnv xv (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))))).mp
      (h4f xv)
  have h4h := (eval_impF_iff_any (E := rankMem) (d := d + 6)
    (a := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env))))))).mp
      (h4g yv)
  have hy6 : EvalVar (.b .z) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = yv :=
    evalVar_bound_zero A yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env)))))
  have hx6 : EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = xv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env))))
  have hi'6 : EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = i'v := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A i'v (pushEnv iv (pushEnv D (pushEnv F env)))
  have hi6 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv (pushEnv D (pushEnv F env))
  have hF6 : EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = F := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A F env
  have hcon := h4h
  have hs := hcon (by
    simp only [Eval]
    constructor
    · refine (eval_graphMapsAt_rankMem_iff_any (d := d + 6)
        (F := .b (.s (.s (.s (.s (.s .z))))))
        (a := .b (.s (.s (.s .z)))) (b := .b (.s .z))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env))))))).mpr ?_
      simpa only [hF6, hi6, hx6] using hxmap
    · refine (eval_graphMapsAt_rankMem_iff_any (d := d + 6)
        (F := .b (.s (.s (.s (.s (.s .z))))))
        (a := .b (.s (.s .z))) (b := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env))))))).mpr ?_
      simpa only [hF6, hi'6, hy6] using hymap)
  have hxk : (EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env))))))).val = vnNat k := by
    rw [hx6]; exact hxval
  have hyk := (eval_succAt_of_input_any (γ := γ) hγ (d := d + 6)
    (inp := .b (.s .z)) (out := .b .z)
    (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat])
    A (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env)))))) k hxk).mp hs
  simpa only [hy6] using hyk

/-- The `Nat.rec` recurrence with step `k ↦ k + 1` from `m` is addition. -/
private theorem natRec_succ_add (m n : ℕ) :
    Nat.rec m (fun _ k => k + 1) n = m + n := by
  induction n with
  | zero => simp [Nat.rec_zero]
  | succ n ih =>
      simp [ih, Nat.add_assoc]

/-- Backward step-law construction for `addAt`: the canonical sequence graph
`j ↦ m + j` on `n + 1` satisfies the addition step clause. -/
private theorem addStep_complete_aux
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {b : Var} (hb : WellScopedVar d b = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    let g : ℕ → ℕ := fun j => m + j
    let F : RankModel γ :=
      ⟨natSeqGraph.{u} g (n + 1), natSeqGraph_mem_vonNeumann hγ g (n + 1)⟩
    let D : RankModel γ :=
      ⟨vnNat.{u} (n + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (n + 1)⟩
    Eval rankMem (addStep b) (addStep_wellScoped (d := d) hb) A
      (pushEnv D (pushEnv F env)) := by
  let g : ℕ → ℕ := fun j => m + j
  let F : RankModel γ :=
    ⟨natSeqGraph.{u} g (n + 1), natSeqGraph_mem_vonNeumann hγ g (n + 1)⟩
  let D : RankModel γ :=
    ⟨vnNat.{u} (n + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (n + 1)⟩
  apply (eval_allF_iff_any (E := rankMem) (d := d + 2)
    (a := A) (env := pushEnv D (pushEnv F env))).mpr
  intro iv
  apply (eval_impF_iff_any (E := rankMem) (d := d + 3)
    (a := A) (env := pushEnv iv (pushEnv D (pushEnv F env)))).mpr
  intro hpre
  have hivmem : iv.val ∈ (EvalVar b hb A env).val := by
    have h := hpre
    simp only [Eval] at h
    change iv.val ∈ (EvalVar (liftVar (liftVar (liftVar b)))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb)))
      A (pushEnv iv (pushEnv D (pushEnv F env)))).val at h
    rw [evalVar_lift3_any (hv := hb)] at h
    simpa only using h
  have hiv_exists : ∃ j, j < n ∧ iv.val = vnNat.{u} j := by
    have hmem : iv.val ∈ vnNat.{u} n := by
      rw [← hn]
      exact hivmem
    exact mem_vnNat_iff.mp hmem
  rcases hiv_exists with ⟨j, hj, hivval⟩
  apply (eval_allF_iff_any (E := rankMem) (d := d + 3)
    (a := A) (env := pushEnv iv (pushEnv D (pushEnv F env)))).mpr
  intro i'v
  apply (eval_impF_iff_any (E := rankMem) (d := d + 4)
    (a := A) (env := pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).mpr
  intro hsucc
  have hiv4 : EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv (pushEnv D (pushEnv F env))
  have hi'v4 : EvalVar (.b .z) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) = i'v :=
    evalVar_bound_zero A i'v (pushEnv iv (pushEnv D (pushEnv F env)))
  have hin4 : (EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).val = vnNat j := by
    rw [hiv4]
    exact hivval
  have hi'vval : i'v.val = vnNat.{u} (j + 1) := by
    have h := (eval_succAt_of_input_any (γ := γ) hγ (d := d + 4)
      (inp := .b (.s .z)) (out := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) j hin4).mp hsucc
    simpa only [hi'v4] using h
  apply (eval_allF_iff_any (E := rankMem) (d := d + 4)
    (a := A) (env := pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).mpr
  intro xv
  apply (eval_allF_iff_any (E := rankMem) (d := d + 5)
    (a := A) (env := pushEnv xv (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))))).mpr
  intro yv
  apply (eval_impF_iff_any (E := rankMem) (d := d + 6)
    (a := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env))))))).mpr
  intro hante
  have hante' := hante
  simp only [Eval] at hante'
  rcases hante' with ⟨hgm1, hgm2⟩
  have hy6 : EvalVar (.b .z) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = yv :=
    evalVar_bound_zero A yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env)))))
  have hx6 : EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = xv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env))))
  have hi'6 : EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = i'v := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A i'v (pushEnv iv (pushEnv D (pushEnv F env)))
  have hi6 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv (pushEnv D (pushEnv F env))
  have hF6 : EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = F := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A F env
  have hG1 : GraphMaps F.val iv.val xv.val := by
    have h := (eval_graphMapsAt_rankMem_iff_any (d := d + 6)
      (F := .b (.s (.s (.s (.s (.s .z))))))
      (a := .b (.s (.s (.s .z)))) (b := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
        (pushEnv D (pushEnv F env))))))).mp hgm1
    simpa only [hF6, hi6, hx6] using h
  have hG2 : GraphMaps F.val i'v.val yv.val := by
    have h := (eval_graphMapsAt_rankMem_iff_any (d := d + 6)
      (F := .b (.s (.s (.s (.s (.s .z))))))
      (a := .b (.s (.s .z))) (b := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
        (pushEnv D (pushEnv F env))))))).mp hgm2
    simpa only [hF6, hi'6, hy6] using h
  have hG1' : GraphMaps (natSeqGraph.{u} g (n + 1)) iv.val xv.val := by
    simpa only [F] using hG1
  have hG2' : GraphMaps (natSeqGraph.{u} g (n + 1)) i'v.val yv.val := by
    simpa only [F] using hG2
  rcases (graphMaps_natSeqGraph_iff (g := g) (m := n + 1)).mp hG1' with
    ⟨i0, hi0, hiv0, hx0⟩
  rcases (graphMaps_natSeqGraph_iff (g := g) (m := n + 1)).mp hG2' with
    ⟨i1, hi1, hi'v0, hy0⟩
  have hi0j : i0 = j := vnNat_injective (hiv0.symm.trans hivval)
  have hi1j : i1 = j + 1 := vnNat_injective (hi'v0.symm.trans hi'vval)
  rw [hi0j] at hx0
  rw [hi1j] at hy0
  have hin6 : (EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env))))))).val = vnNat (g j) := by
    rw [hx6]
    exact hx0
  refine (eval_succAt_of_input_any (γ := γ) hγ (d := d + 6)
    (inp := .b (.s .z)) (out := .b .z)
    (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat])
    A (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env)))))) (g j) hin6).mpr ?_
  rw [hy6]
  rw [hy0]
  congr 1

/-- Soundness of `addAt`: every graph satisfying the addition clauses computes
`m + n`, without assuming intermediate values are natural numbers. -/
private theorem addAt_sound_aux
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem (addAt a b o) (addAt_relWellScoped2 ha hb ho) A env →
      (EvalVar o ho A env).val = vnNat.{u} (m + n) := by
  intro h
  simp only [addAt, Eval] at h
  rcases h with ⟨F, D, h1, h2, h3, h4, h5⟩
  have hb0_2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hb1_2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have h_in2 : (EvalVar (liftVar (liftVar b))
      (liftVar_wellScoped (liftVar_wellScoped hb)) A
        (pushEnv D (pushEnv F env))).val = vnNat.{u} n := by
    rw [evalVar_lift2_any (hv := hb)]
    exact hn
  have hD2 : EvalVar (.b .z) (d := d + 2) hb0_2 A
      (pushEnv D (pushEnv F env)) = D :=
    evalVar_bound_zero A D (pushEnv F env)
  have hF2 : EvalVar (.b (.s .z)) (d := d + 2) hb1_2 A
      (pushEnv D (pushEnv F env)) = F := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A F env
  have hDval : D.val = vnNat.{u} (n + 1) := by
    have h' := (eval_succAt_of_input_any (γ := γ) hγ (d := d + 2)
      (inp := liftVar (liftVar b)) (out := .b .z)
      (liftVar_wellScoped (liftVar_wellScoped hb)) hb0_2
      A (pushEnv D (pushEnv F env)) n h_in2).mp h1
    simpa only [hD2] using h'
  have hFG : IsFuncGraph F.val D.val := by
    have h' := (eval_funcGraphAt_rankMem_iff_any (d := d + 2)
      (F := .b (.s .z)) (D := .b .z) hb1_2 hb0_2
      (x := A) (env := pushEnv D (pushEnv F env))).mp h2
    simpa only [hF2, hD2] using h'
  -- Base clause.
  have hbase := h3
  simp only [addBase, Eval] at hbase
  rcases hbase with ⟨z0, hz0, hzmap⟩
  have hz0v : z0.val = vnNat.{u} 0 := by
    have h' := (eval_zeroAt_rankMem_iff_any (d := d + 3) (v := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (a := A) (env := pushEnv z0 (pushEnv D (pushEnv F env)))).mp hz0
    simpa only [evalVar_bound_zero, vnNat_zero] using h'
  have hF3 : EvalVar (.b (.s (.s .z))) (d := d + 3)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv z0 (pushEnv D (pushEnv F env))) = F := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A F env
  have ha3val : (EvalVar (liftVar (liftVar (liftVar a)))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha))) A
        (pushEnv z0 (pushEnv D (pushEnv F env)))).val = vnNat.{u} m := by
    rw [evalVar_lift3_any (hv := ha)]
    exact hm
  have hmap0 : GraphMaps F.val (vnNat.{u} 0) (vnNat.{u} m) := by
    have h' := (eval_graphMapsAt_rankMem_iff_any (d := d + 3)
      (F := .b (.s (.s .z))) (a := .b .z)
      (b := liftVar (liftVar (liftVar a)))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))
      (x := A) (env := pushEnv z0 (pushEnv D (pushEnv F env)))).mp hzmap
    simpa only [hF3, evalVar_bound_zero, hz0v, ha3val] using h'
  -- Step clause.
  have hstep : ∀ i' < n, ∀ x y : ZFSet.{u},
      GraphMaps F.val (vnNat.{u} i') x →
      GraphMaps F.val (vnNat.{u} (i' + 1)) y →
      ∀ k : ℕ, x = vnNat.{u} k → y = vnNat.{u} (k + 1) :=
    addStep_sound_aux (γ := γ) hγ (d := d) (b := b) hb A env n hn h4
  -- Final graph value.
  have hout2 : EvalVar (liftVar (liftVar o))
      (liftVar_wellScoped (liftVar_wellScoped ho)) A
        (pushEnv D (pushEnv F env)) = EvalVar o ho A env := by
    rw [evalVar_lift2_any (hv := ho)]
  have hmapN : GraphMaps F.val (vnNat.{u} n) (EvalVar o ho A env).val := by
    have h' := (eval_graphMapsAt_rankMem_iff_any (d := d + 2)
      (F := .b (.s .z)) (a := liftVar (liftVar b)) (b := liftVar (liftVar o))
      hb1_2 (liftVar_wellScoped (liftVar_wellScoped hb))
      (liftVar_wellScoped (liftVar_wellScoped ho))
      (x := A) (env := pushEnv D (pushEnv F env))).mp h5
    simpa only [hF2, h_in2, hout2, hn] using h'
  have hfinal := graphMaps_prec_unique (F := F.val) (n := n) (c₀ := m)
    (fun _ k => k + 1) (by simpa only [hDval] using hFG) hmap0 hstep
    n le_rfl (EvalVar o ho A env).val hmapN
  simpa only [natRec_succ_add] using hfinal

/-- Completeness of `addAt`: the canonical sequence graph `j ↦ m + j` on
`n + 1` witnesses the object-language addition formula. -/
private theorem addAt_complete_aux
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n)
    (hout : (EvalVar o ho A env).val = vnNat.{u} (m + n)) :
    Eval rankMem (addAt a b o) (addAt_relWellScoped2 ha hb ho) A env := by
  simp only [addAt, Eval]
  let g : ℕ → ℕ := fun j => m + j
  let F : RankModel γ :=
    ⟨natSeqGraph.{u} g (n + 1), natSeqGraph_mem_vonNeumann hγ g (n + 1)⟩
  let D : RankModel γ :=
    ⟨vnNat.{u} (n + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (n + 1)⟩
  have hb0_2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hb1_2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have h_in2 : (EvalVar (liftVar (liftVar b))
      (liftVar_wellScoped (liftVar_wellScoped hb)) A
        (pushEnv D (pushEnv F env))).val = vnNat.{u} n := by
    rw [evalVar_lift2_any (hv := hb)]
    exact hn
  have hD2 : EvalVar (.b .z) (d := d + 2) hb0_2 A
      (pushEnv D (pushEnv F env)) = D :=
    evalVar_bound_zero A D (pushEnv F env)
  have hF2 : EvalVar (.b (.s .z)) (d := d + 2) hb1_2 A
      (pushEnv D (pushEnv F env)) = F := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A F env
  have hFG : IsFuncGraph F.val D.val := by
    simpa only [F, D, g] using isFuncGraph_natSeqGraph (g := g) (m := n + 1)
  refine ⟨F, D, ?_, ?_, ?_, ?_, ?_⟩
  · refine (eval_succAt_of_input_any (γ := γ) hγ (d := d + 2)
      (inp := liftVar (liftVar b)) (out := .b .z)
      (liftVar_wellScoped (liftVar_wellScoped hb)) hb0_2
      A (pushEnv D (pushEnv F env)) n h_in2).mpr ?_
    rw [hD2]
  · refine (eval_funcGraphAt_rankMem_iff_any (d := d + 2)
      (F := .b (.s .z)) (D := .b .z) hb1_2 hb0_2
      (x := A) (env := pushEnv D (pushEnv F env))).mpr ?_
    simpa only [hF2, hD2] using hFG
  · let z0 : RankModel γ :=
      ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le hγ 0⟩
    have hF3 : EvalVar (.b (.s (.s .z))) (d := d + 3)
        (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv z0 (pushEnv D (pushEnv F env))) = F := by
      rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
      rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
      exact evalVar_bound_zero A F env
    have ha3val : (EvalVar (liftVar (liftVar (liftVar a)))
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha))) A
          (pushEnv z0 (pushEnv D (pushEnv F env)))).val = vnNat.{u} m := by
      rw [evalVar_lift3_any (hv := ha)]
      exact hm
    refine ⟨z0, ?_, ?_⟩
    · refine (eval_zeroAt_rankMem_iff_any (d := d + 3) (v := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (a := A) (env := pushEnv z0 (pushEnv D (pushEnv F env)))).mpr ?_
      rw [evalVar_bound_zero]
      simp only [z0, vnNat_zero]
    · refine (eval_graphMapsAt_rankMem_iff_any (d := d + 3)
        (F := .b (.s (.s .z))) (a := .b .z)
        (b := liftVar (liftVar (liftVar a)))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))
        (x := A) (env := pushEnv z0 (pushEnv D (pushEnv F env)))).mpr ?_
      rw [hF3, evalVar_bound_zero, ha3val]
      have hg0 : GraphMaps (natSeqGraph.{u} g (n + 1)) (vnNat.{u} 0) (vnNat.{u} m) := by
        refine (graphMaps_natSeqGraph_iff (g := g) (m := n + 1)).mpr
          ⟨0, Nat.succ_pos n, rfl, ?_⟩
        simp only [g, Nat.add_zero]
      simpa only [F, g] using hg0
  · exact addStep_complete_aux (γ := γ) hγ (d := d) hb A env m n hn
  · have hout2 : EvalVar (liftVar (liftVar o))
        (liftVar_wellScoped (liftVar_wellScoped ho)) A
          (pushEnv D (pushEnv F env)) = EvalVar o ho A env := by
      rw [evalVar_lift2_any (hv := ho)]
    have hmapN : GraphMaps F.val (vnNat.{u} n) (EvalVar o ho A env).val := by
      refine (graphMaps_natSeqGraph_iff (g := g) (m := n + 1)).mpr
        ⟨n, Nat.lt_succ_self n, rfl, ?_⟩
      simp only [g]
      exact hout
    refine (eval_graphMapsAt_rankMem_iff_any (d := d + 2)
      (F := .b (.s .z)) (a := liftVar (liftVar b)) (b := liftVar (liftVar o))
      hb1_2 (liftVar_wellScoped (liftVar_wellScoped hb))
      (liftVar_wellScoped (liftVar_wellScoped ho))
      (x := A) (env := pushEnv D (pushEnv F env))).mpr ?_
    simpa only [hF2, h_in2, hout2, hn, F] using hmapN

/-- `addAt` represents natural-number addition uniformly in all parameters. -/
theorem addAt_represents2 :
    RelRepresents2.{u} addAt addAt_relWellScoped2 (· + ·) := by
  intro γ hγ d a b o ha hb ho A env m n hm hn
  constructor
  · exact addAt_sound_aux (γ := γ) hγ ha hb ho A env m n hm hn
  · exact addAt_complete_aux (γ := γ) hγ ha hb ho A env m n hm hn

/-- The `Nat.rec` recurrence with step `k ↦ m + k` from `0` is multiplication
by `m`. -/
private theorem natRec_add_mul (m n : ℕ) :
    Nat.rec 0 (fun _ k => m + k) n = m * n := by
  induction n with
  | zero => simp [Nat.rec_zero]
  | succ n ih =>
      simp [ih, Nat.mul_succ, Nat.add_comm]

/-- Forward step-law extraction for `mulAt`: the step clause forces every
graph edge to add the first input. -/
private theorem mulStep_sound_aux
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n)
    {F D : RankModel γ}
    {hws : WellScoped (d + 2) (mulStep a b) = true}
    (h4 : Eval rankMem (mulStep a b) hws A (pushEnv D (pushEnv F env))) :
    ∀ i' < n, ∀ x y : ZFSet.{u},
      GraphMaps F.val (vnNat.{u} i') x →
      GraphMaps F.val (vnNat.{u} (i' + 1)) y →
      ∀ k : ℕ, x = vnNat.{u} k → y = vnNat.{u} (m + k) := by
  intro i' hi' x y hxmap hymap k hxval
  have hxV : x ∈ ZFSet.vonNeumann γ :=
    (graphMaps_mem_vonNeumann_pub F.property hxmap).2
  have hyV : y ∈ ZFSet.vonNeumann γ :=
    (graphMaps_mem_vonNeumann_pub F.property hymap).2
  let iv : RankModel γ :=
    ⟨vnNat.{u} i', vnNat_mem_vonNeumann_of_omega0_le hγ i'⟩
  let i'v : RankModel γ :=
    ⟨vnNat.{u} (i' + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (i' + 1)⟩
  let xv : RankModel γ := ⟨x, hxV⟩
  let yv : RankModel γ := ⟨y, hyV⟩
  have hivmem : iv.val ∈ (EvalVar b hb A env).val := by
    rw [hn]
    exact (vnNat_mem_iff i' n).mpr hi'
  have h4a := (eval_allF_iff_any (E := rankMem) (d := d + 2)
    (a := A) (env := pushEnv D (pushEnv F env))).mp h4
  have h4b0 := (eval_impF_iff_any (E := rankMem) (d := d + 3)
    (a := A) (env := pushEnv iv (pushEnv D (pushEnv F env)))).mp (h4a iv)
  have hmws : WellScoped (d + 3)
      (.m (.b .z) (liftVar (liftVar (liftVar b)))) = true :=
    m_ws (by simp [WellScopedVar, Index.toNat])
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb)))
  have hpre : Eval rankMem
      (.m (.b .z) (liftVar (liftVar (liftVar b))))
      hmws A (pushEnv iv (pushEnv D (pushEnv F env))) := by
    simp only [Eval]
    change iv.val ∈ (EvalVar (liftVar (liftVar (liftVar b)))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb))) A
        (pushEnv iv (pushEnv D (pushEnv F env)))).val
    rw [evalVar_lift3_any (hv := hb)]
    exact hivmem
  have h4b := h4b0 hpre
  have h4c := (eval_allF_iff_any (E := rankMem) (d := d + 3)
    (a := A) (env := pushEnv iv (pushEnv D (pushEnv F env)))).mp h4b
  have h4d := (eval_impF_iff_any (E := rankMem) (d := d + 4)
    (a := A) (env := pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).mp
      (h4c i'v)
  have hiv4 : EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv (pushEnv D (pushEnv F env))
  have hi'v4 : EvalVar (.b .z) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) = i'v :=
    evalVar_bound_zero A i'v (pushEnv iv (pushEnv D (pushEnv F env)))
  have hin4 : (EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).val = vnNat i' := by
    rw [hiv4]
  have hsuccws : WellScoped (d + 4) (succAt (.b (.s .z)) (.b .z)) = true :=
    succAt_wellScoped (d := d + 4) (inp := .b (.s .z)) (out := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
  have hsucc : Eval rankMem (succAt (.b (.s .z)) (.b .z))
      hsuccws A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) := by
    refine (eval_succAt_of_input_any (γ := γ) hγ (d := d + 4)
      (inp := .b (.s .z)) (out := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) i' hin4).mpr ?_
    rw [hi'v4]
  have h4e := h4d hsucc
  have h4f := (eval_allF_iff_any (E := rankMem) (d := d + 4)
    (a := A) (env := pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).mp h4e
  have h4g := (eval_allF_iff_any (E := rankMem) (d := d + 5)
    (a := A) (env := pushEnv xv (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))))).mp
      (h4f xv)
  have h4h := (eval_impF_iff_any (E := rankMem) (d := d + 6)
    (a := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env))))))).mp
      (h4g yv)
  have hy6 : EvalVar (.b .z) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = yv :=
    evalVar_bound_zero A yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env)))))
  have hx6 : EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = xv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env))))
  have hi'6 : EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = i'v := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A i'v (pushEnv iv (pushEnv D (pushEnv F env)))
  have hi6 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv (pushEnv D (pushEnv F env))
  have hF6 : EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = F := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A F env
  have hs := h4h (by
    simp only [Eval]
    constructor
    · refine (eval_graphMapsAt_rankMem_iff_any (d := d + 6)
        (F := .b (.s (.s (.s (.s (.s .z))))))
        (a := .b (.s (.s (.s .z)))) (b := .b (.s .z))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env))))))).mpr ?_
      simpa only [hF6, hi6, hx6] using hxmap
    · refine (eval_graphMapsAt_rankMem_iff_any (d := d + 6)
        (F := .b (.s (.s (.s (.s (.s .z))))))
        (a := .b (.s (.s .z))) (b := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env))))))).mpr ?_
      simpa only [hF6, hi'6, hy6] using hymap)
  have hm6 : (EvalVar (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a))))))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))))) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env))))))).val = vnNat.{u} m := by
    rw [evalVar_lift6_any (hv := ha)]
    exact hm
  have hk6 : (EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env))))))).val = vnNat.{u} k := by
    rw [hx6]
    exact hxval
  have hyk := (addAt_represents2 (γ := γ) hγ (d := d + 6)
    (i₁ := liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a))))))
    (i₂ := .b (.s .z)) (o := .b .z)
    (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha))))))
    (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat])
    A (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env)))))) m k hm6 hk6).mp hs
  simpa only [hy6] using hyk

/-- Backward step-law construction for `mulAt`: the canonical sequence graph
`j ↦ m * j` on `n + 1` satisfies the multiplication step clause. -/
private theorem mulStep_complete_aux
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b : Var} (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    let g : ℕ → ℕ := fun j => m * j
    let F : RankModel γ :=
      ⟨natSeqGraph.{u} g (n + 1), natSeqGraph_mem_vonNeumann hγ g (n + 1)⟩
    let D : RankModel γ :=
      ⟨vnNat.{u} (n + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (n + 1)⟩
    Eval rankMem (mulStep a b) (mulStep_wellScoped (d := d) ha hb) A
      (pushEnv D (pushEnv F env)) := by
  let g : ℕ → ℕ := fun j => m * j
  let F : RankModel γ :=
    ⟨natSeqGraph.{u} g (n + 1), natSeqGraph_mem_vonNeumann hγ g (n + 1)⟩
  let D : RankModel γ :=
    ⟨vnNat.{u} (n + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (n + 1)⟩
  apply (eval_allF_iff_any (E := rankMem) (d := d + 2)
    (a := A) (env := pushEnv D (pushEnv F env))).mpr
  intro iv
  apply (eval_impF_iff_any (E := rankMem) (d := d + 3)
    (a := A) (env := pushEnv iv (pushEnv D (pushEnv F env)))).mpr
  intro hpre
  have hivmem : iv.val ∈ (EvalVar b hb A env).val := by
    have h := hpre
    simp only [Eval] at h
    change iv.val ∈ (EvalVar (liftVar (liftVar (liftVar b)))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hb)))
      A (pushEnv iv (pushEnv D (pushEnv F env)))).val at h
    rw [evalVar_lift3_any (hv := hb)] at h
    simpa only using h
  have hiv_exists : ∃ j, j < n ∧ iv.val = vnNat.{u} j := by
    have hmem : iv.val ∈ vnNat.{u} n := by
      rw [← hn]
      exact hivmem
    exact mem_vnNat_iff.mp hmem
  rcases hiv_exists with ⟨j, hj, hivval⟩
  apply (eval_allF_iff_any (E := rankMem) (d := d + 3)
    (a := A) (env := pushEnv iv (pushEnv D (pushEnv F env)))).mpr
  intro i'v
  apply (eval_impF_iff_any (E := rankMem) (d := d + 4)
    (a := A) (env := pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).mpr
  intro hsucc
  have hiv4 : EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv (pushEnv D (pushEnv F env))
  have hi'v4 : EvalVar (.b .z) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) = i'v :=
    evalVar_bound_zero A i'v (pushEnv iv (pushEnv D (pushEnv F env)))
  have hin4 : (EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).val = vnNat j := by
    rw [hiv4]
    exact hivval
  have hi'vval : i'v.val = vnNat.{u} (j + 1) := by
    have h := (eval_succAt_of_input_any (γ := γ) hγ (d := d + 4)
      (inp := .b (.s .z)) (out := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))) j hin4).mp hsucc
    simpa only [hi'v4] using h
  apply (eval_allF_iff_any (E := rankMem) (d := d + 4)
    (a := A) (env := pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env))))).mpr
  intro xv
  apply (eval_allF_iff_any (E := rankMem) (d := d + 5)
    (a := A) (env := pushEnv xv (pushEnv i'v (pushEnv iv (pushEnv D (pushEnv F env)))))).mpr
  intro yv
  apply (eval_impF_iff_any (E := rankMem) (d := d + 6)
    (a := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env))))))).mpr
  intro hante
  have hante' := hante
  simp only [Eval] at hante'
  rcases hante' with ⟨hgm1, hgm2⟩
  have hy6 : EvalVar (.b .z) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = yv :=
    evalVar_bound_zero A yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env)))))
  have hx6 : EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = xv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env))))
  have hi'6 : EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = i'v := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A i'v (pushEnv iv (pushEnv D (pushEnv F env)))
  have hi6 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv (pushEnv D (pushEnv F env))
  have hF6 : EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env)))))) = F := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A F env
  have hG1 : GraphMaps F.val iv.val xv.val := by
    have h := (eval_graphMapsAt_rankMem_iff_any (d := d + 6)
      (F := .b (.s (.s (.s (.s (.s .z))))))
      (a := .b (.s (.s (.s .z)))) (b := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
        (pushEnv D (pushEnv F env))))))).mp hgm1
    simpa only [hF6, hi6, hx6] using h
  have hG2 : GraphMaps F.val i'v.val yv.val := by
    have h := (eval_graphMapsAt_rankMem_iff_any (d := d + 6)
      (F := .b (.s (.s (.s (.s (.s .z))))))
      (a := .b (.s (.s .z))) (b := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
        (pushEnv D (pushEnv F env))))))).mp hgm2
    simpa only [hF6, hi'6, hy6] using h
  have hG1' : GraphMaps (natSeqGraph.{u} g (n + 1)) iv.val xv.val := by
    simpa only [F] using hG1
  have hG2' : GraphMaps (natSeqGraph.{u} g (n + 1)) i'v.val yv.val := by
    simpa only [F] using hG2
  rcases (graphMaps_natSeqGraph_iff (g := g) (m := n + 1)).mp hG1' with
    ⟨i0, hi0, hiv0, hx0⟩
  rcases (graphMaps_natSeqGraph_iff (g := g) (m := n + 1)).mp hG2' with
    ⟨i1, hi1, hi'v0, hy0⟩
  have hi0j : i0 = j := vnNat_injective (hiv0.symm.trans hivval)
  have hi1j : i1 = j + 1 := vnNat_injective (hi'v0.symm.trans hi'vval)
  rw [hi0j] at hx0
  rw [hi1j] at hy0
  have hxv : (EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env))))))).val = vnNat (g j) := by
    rw [hx6]
    exact hx0
  have ha6val : (EvalVar (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a))))))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))))) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
          (pushEnv D (pushEnv F env))))))).val = vnNat.{u} m := by
    rw [evalVar_lift6_any (hv := ha)]
    exact hm
  refine (addAt_represents2 (γ := γ) hγ (d := d + 6)
    (i₁ := liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a))))))
    (i₂ := .b (.s .z)) (o := .b .z)
    (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha))))))
    (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat])
    A (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv
      (pushEnv D (pushEnv F env)))))) m (g j) ha6val hxv).mpr ?_
  rw [hy6, hy0]
  congr 1
  simp only [g, Nat.mul_succ, Nat.add_comm]

/-- Soundness of `mulAt`: every graph satisfying the multiplication clauses
computes `m * n`. -/
private theorem mulAt_sound_aux
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem (mulAt a b o) (mulAt_relWellScoped2 ha hb ho) A env →
      (EvalVar o ho A env).val = vnNat.{u} (m * n) := by
  intro h
  simp only [mulAt, Eval] at h
  rcases h with ⟨F, D, h1, h2, h3, h4, h5⟩
  have hb0_2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hb1_2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have h_in2 : (EvalVar (liftVar (liftVar b))
      (liftVar_wellScoped (liftVar_wellScoped hb)) A
        (pushEnv D (pushEnv F env))).val = vnNat.{u} n := by
    rw [evalVar_lift2_any (hv := hb)]
    exact hn
  have hD2 : EvalVar (.b .z) (d := d + 2) hb0_2 A
      (pushEnv D (pushEnv F env)) = D :=
    evalVar_bound_zero A D (pushEnv F env)
  have hF2 : EvalVar (.b (.s .z)) (d := d + 2) hb1_2 A
      (pushEnv D (pushEnv F env)) = F := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A F env
  have hDval : D.val = vnNat.{u} (n + 1) := by
    have h' := (eval_succAt_of_input_any (γ := γ) hγ (d := d + 2)
      (inp := liftVar (liftVar b)) (out := .b .z)
      (liftVar_wellScoped (liftVar_wellScoped hb)) hb0_2
      A (pushEnv D (pushEnv F env)) n h_in2).mp h1
    simpa only [hD2] using h'
  have hFG : IsFuncGraph F.val D.val := by
    have h' := (eval_funcGraphAt_rankMem_iff_any (d := d + 2)
      (F := .b (.s .z)) (D := .b .z) hb1_2 hb0_2
      (x := A) (env := pushEnv D (pushEnv F env))).mp h2
    simpa only [hF2, hD2] using h'
  -- Base clause `F(0) = 0`.
  have hbase := h3
  simp only [mulBase, Eval] at hbase
  rcases hbase with ⟨z0, hz0, hzmap⟩
  have hz0v : z0.val = vnNat.{u} 0 := by
    have h' := (eval_zeroAt_rankMem_iff_any (d := d + 3) (v := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (a := A) (env := pushEnv z0 (pushEnv D (pushEnv F env)))).mp hz0
    simpa only [evalVar_bound_zero, vnNat_zero] using h'
  have hF3 : EvalVar (.b (.s (.s .z))) (d := d + 3)
      (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv z0 (pushEnv D (pushEnv F env))) = F := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A F env
  have hmap0 : GraphMaps F.val (vnNat.{u} 0) (vnNat.{u} 0) := by
    have h' := (eval_graphMapsAt_rankMem_iff_any (d := d + 3)
      (F := .b (.s (.s .z))) (a := .b .z) (b := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (x := A) (env := pushEnv z0 (pushEnv D (pushEnv F env)))).mp hzmap
    simpa only [hF3, evalVar_bound_zero, hz0v] using h'
  -- Step clause.
  have hstep : ∀ i' < n, ∀ x y : ZFSet.{u},
      GraphMaps F.val (vnNat.{u} i') x →
      GraphMaps F.val (vnNat.{u} (i' + 1)) y →
      ∀ k : ℕ, x = vnNat.{u} k → y = vnNat.{u} (m + k) :=
    mulStep_sound_aux (γ := γ) hγ (d := d) ha hb A env m n hm hn h4
  -- Final graph value.
  have hout2 : EvalVar (liftVar (liftVar o))
      (liftVar_wellScoped (liftVar_wellScoped ho)) A
        (pushEnv D (pushEnv F env)) = EvalVar o ho A env := by
    rw [evalVar_lift2_any (hv := ho)]
  have hmapN : GraphMaps F.val (vnNat.{u} n) (EvalVar o ho A env).val := by
    have h' := (eval_graphMapsAt_rankMem_iff_any (d := d + 2)
      (F := .b (.s .z)) (a := liftVar (liftVar b)) (b := liftVar (liftVar o))
      hb1_2 (liftVar_wellScoped (liftVar_wellScoped hb))
      (liftVar_wellScoped (liftVar_wellScoped ho))
      (x := A) (env := pushEnv D (pushEnv F env))).mp h5
    simpa only [hF2, h_in2, hout2, hn] using h'
  have hfinal := graphMaps_prec_unique (F := F.val) (n := n) (c₀ := 0)
    (fun _ k => m + k) (by simpa only [hDval] using hFG) hmap0 hstep
    n le_rfl (EvalVar o ho A env).val hmapN
  simpa only [natRec_add_mul] using hfinal

/-- Completeness of `mulAt`: the canonical sequence graph `j ↦ m * j` on
`n + 1` witnesses the object-language multiplication formula. -/
private theorem mulAt_complete_aux
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n)
    (hout : (EvalVar o ho A env).val = vnNat.{u} (m * n)) :
    Eval rankMem (mulAt a b o) (mulAt_relWellScoped2 ha hb ho) A env := by
  simp only [mulAt, Eval]
  let g : ℕ → ℕ := fun j => m * j
  let F : RankModel γ :=
    ⟨natSeqGraph.{u} g (n + 1), natSeqGraph_mem_vonNeumann hγ g (n + 1)⟩
  let D : RankModel γ :=
    ⟨vnNat.{u} (n + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (n + 1)⟩
  have hb0_2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hb1_2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have h_in2 : (EvalVar (liftVar (liftVar b))
      (liftVar_wellScoped (liftVar_wellScoped hb)) A
        (pushEnv D (pushEnv F env))).val = vnNat.{u} n := by
    rw [evalVar_lift2_any (hv := hb)]
    exact hn
  have hD2 : EvalVar (.b .z) (d := d + 2) hb0_2 A
      (pushEnv D (pushEnv F env)) = D :=
    evalVar_bound_zero A D (pushEnv F env)
  have hF2 : EvalVar (.b (.s .z)) (d := d + 2) hb1_2 A
      (pushEnv D (pushEnv F env)) = F := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A F env
  have hFG : IsFuncGraph F.val D.val := by
    simpa only [F, D, g] using isFuncGraph_natSeqGraph (g := g) (m := n + 1)
  refine ⟨F, D, ?_, ?_, ?_, ?_, ?_⟩
  · refine (eval_succAt_of_input_any (γ := γ) hγ (d := d + 2)
      (inp := liftVar (liftVar b)) (out := .b .z)
      (liftVar_wellScoped (liftVar_wellScoped hb)) hb0_2
      A (pushEnv D (pushEnv F env)) n h_in2).mpr ?_
    rw [hD2]
  · refine (eval_funcGraphAt_rankMem_iff_any (d := d + 2)
      (F := .b (.s .z)) (D := .b .z) hb1_2 hb0_2
      (x := A) (env := pushEnv D (pushEnv F env))).mpr ?_
    simpa only [hF2, hD2] using hFG
  · let z0 : RankModel γ :=
      ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le hγ 0⟩
    have hF3 : EvalVar (.b (.s (.s .z))) (d := d + 3)
        (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv z0 (pushEnv D (pushEnv F env))) = F := by
      rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
      rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
      exact evalVar_bound_zero A F env
    refine ⟨z0, ?_, ?_⟩
    · refine (eval_zeroAt_rankMem_iff_any (d := d + 3) (v := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (a := A) (env := pushEnv z0 (pushEnv D (pushEnv F env)))).mpr ?_
      rw [evalVar_bound_zero]
      simp only [z0, vnNat_zero]
    · refine (eval_graphMapsAt_rankMem_iff_any (d := d + 3)
        (F := .b (.s (.s .z))) (a := .b .z) (b := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv z0 (pushEnv D (pushEnv F env)))).mpr ?_
      rw [hF3, evalVar_bound_zero]
      have hg0 : GraphMaps (natSeqGraph.{u} g (n + 1)) (vnNat.{u} 0) (vnNat.{u} 0) := by
        refine (graphMaps_natSeqGraph_iff (g := g) (m := n + 1)).mpr
          ⟨0, Nat.succ_pos n, rfl, ?_⟩
        simp only [g, Nat.mul_zero]
      simpa only [F, g] using hg0
  · exact mulStep_complete_aux (γ := γ) hγ (d := d) ha hb A env m n hm hn
  · have hout2 : EvalVar (liftVar (liftVar o))
        (liftVar_wellScoped (liftVar_wellScoped ho)) A
          (pushEnv D (pushEnv F env)) = EvalVar o ho A env := by
      rw [evalVar_lift2_any (hv := ho)]
    have hmapN : GraphMaps F.val (vnNat.{u} n) (EvalVar o ho A env).val := by
      refine (graphMaps_natSeqGraph_iff (g := g) (m := n + 1)).mpr
        ⟨n, Nat.lt_succ_self n, rfl, ?_⟩
      simp only [g]
      exact hout
    refine (eval_graphMapsAt_rankMem_iff_any (d := d + 2)
      (F := .b (.s .z)) (a := liftVar (liftVar b)) (b := liftVar (liftVar o))
      hb1_2 (liftVar_wellScoped (liftVar_wellScoped hb))
      (liftVar_wellScoped (liftVar_wellScoped ho))
      (x := A) (env := pushEnv D (pushEnv F env))).mpr ?_
    simpa only [hF2, h_in2, hout2, hn, F] using hmapN

/-- `mulAt` represents natural-number multiplication uniformly in all parameters. -/
theorem mulAt_represents2 :
    RelRepresents2.{u} mulAt mulAt_relWellScoped2 (· * ·) := by
  intro γ hγ d a b o ha hb ho A env m n hm hn
  constructor
  · exact mulAt_sound_aux (γ := γ) hγ ha hb ho A env m n hm hn
  · exact mulAt_complete_aux (γ := γ) hγ ha hb ho A env m n hm hn

/-! ## Directed `V_ω` regressions (including aliases and zero cases) -/

/-- `2 + 3 = 5` in `V_ω` for the object-language addition builder. -/
theorem vOmega_addAt_2_3_5_true :
    Eval rankMem
      (addAt (.b .z) (.b (.s .z)) .x)
      (addAt_relWellScoped2 (d := 2) (by decide) (by decide) (by decide))
      ⟨vnNat.{0} 5, vnNat_mem_vonNeumann_of_omega0_le le_rfl 5⟩
      (pushEnv
        ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩
        (pushEnv
          ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
          Fin.elim0)) := by
  let A : RankModel (Ordinal.omega0.{0}) :=
    ⟨vnNat.{0} 5, vnNat_mem_vonNeumann_of_omega0_le le_rfl 5⟩
  let e : Fin 2 → RankModel (Ordinal.omega0.{0}) :=
    pushEnv
      ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩
      (pushEnv
        ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
        Fin.elim0)
  have hm : (EvalVar (.b .z) (d := 2) (by decide) A e).val = vnNat.{0} 2 := by
    rfl
  have hn : (EvalVar (.b (.s .z)) (d := 2) (by decide) A e).val = vnNat.{0} 3 := by
    rfl
  exact (addAt_represents2 (γ := Ordinal.omega0.{0}) le_rfl (d := 2)
    (i₁ := .b .z) (i₂ := .b (.s .z)) (o := .x)
    (by decide) (by decide) (by decide) A e 2 3 hm hn).mpr rfl

/-- The aliasing instance `addAt x x x` holds at `x = 0` in `V_ω`. -/
theorem vOmega_addAt_alias_zero_true :
    Eval rankMem (addAt .x .x .x)
      (addAt_relWellScoped2 (d := 0) (by decide) (by decide) (by decide))
      ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩ Fin.elim0 := by
  exact (addAt_represents2 (γ := Ordinal.omega0.{0}) le_rfl (d := 0)
    (i₁ := .x) (i₂ := .x) (o := .x) (by decide) (by decide) (by decide)
    ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩ Fin.elim0 0 0 rfl rfl).mpr rfl

/-- The aliasing instance `addAt x x x` fails at `x = 1` in `V_ω`. -/
theorem vOmega_addAt_alias_one_false :
    ¬ Eval rankMem (addAt .x .x .x)
      (addAt_relWellScoped2 (d := 0) (by decide) (by decide) (by decide))
      ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩ Fin.elim0 := by
  intro h
  have heq := (addAt_represents2 (γ := Ordinal.omega0.{0}) le_rfl (d := 0)
    (i₁ := .x) (i₂ := .x) (o := .x) (by decide) (by decide) (by decide)
    ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩ Fin.elim0 1 1 rfl rfl).mp h
  have h12 : (1 : ℕ) = 2 := vnNat_injective heq
  omega

/-- `3 * 4 = 12` in `V_ω` for the object-language multiplication builder. -/
theorem vOmega_mulAt_3_4_12_true :
    Eval rankMem
      (mulAt (.b .z) (.b (.s .z)) .x)
      (mulAt_relWellScoped2 (d := 2) (by decide) (by decide) (by decide))
      ⟨vnNat.{0} 12, vnNat_mem_vonNeumann_of_omega0_le le_rfl 12⟩
      (pushEnv
        ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
        (pushEnv
          ⟨vnNat.{0} 4, vnNat_mem_vonNeumann_of_omega0_le le_rfl 4⟩
          Fin.elim0)) := by
  let A : RankModel (Ordinal.omega0.{0}) :=
    ⟨vnNat.{0} 12, vnNat_mem_vonNeumann_of_omega0_le le_rfl 12⟩
  let e : Fin 2 → RankModel (Ordinal.omega0.{0}) :=
    pushEnv
      ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
      (pushEnv
        ⟨vnNat.{0} 4, vnNat_mem_vonNeumann_of_omega0_le le_rfl 4⟩
        Fin.elim0)
  have hm : (EvalVar (.b .z) (d := 2) (by decide) A e).val = vnNat.{0} 3 := by
    rfl
  have hn : (EvalVar (.b (.s .z)) (d := 2) (by decide) A e).val = vnNat.{0} 4 := by
    rfl
  exact (mulAt_represents2 (γ := Ordinal.omega0.{0}) le_rfl (d := 2)
    (i₁ := .b .z) (i₂ := .b (.s .z)) (o := .x)
    (by decide) (by decide) (by decide) A e 3 4 hm hn).mpr rfl

/-- Zero input: `0 * 0 = 0` in `V_ω` (aliased variables). -/
theorem vOmega_mulAt_zero_true :
    Eval rankMem (mulAt .x .x .x)
      (mulAt_relWellScoped2 (d := 0) (by decide) (by decide) (by decide))
      ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩ Fin.elim0 := by
  exact (mulAt_represents2 (γ := Ordinal.omega0.{0}) le_rfl (d := 0)
    (i₁ := .x) (i₂ := .x) (o := .x) (by decide) (by decide) (by decide)
    ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩ Fin.elim0 0 0 rfl rfl).mpr rfl

/-- The aliasing instance `mulAt x x x` holds at `x = 1` in `V_ω`. -/
theorem vOmega_mulAt_alias_one_true :
    Eval rankMem (mulAt .x .x .x)
      (mulAt_relWellScoped2 (d := 0) (by decide) (by decide) (by decide))
      ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩ Fin.elim0 := by
  exact (mulAt_represents2 (γ := Ordinal.omega0.{0}) le_rfl (d := 0)
    (i₁ := .x) (i₂ := .x) (o := .x) (by decide) (by decide) (by decide)
    ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩ Fin.elim0 1 1 rfl rfl).mpr rfl

/-- The aliasing instance `mulAt x x x` fails at `x = 2` in `V_ω`. -/
theorem vOmega_mulAt_alias_two_false :
    ¬ Eval rankMem (mulAt .x .x .x)
      (mulAt_relWellScoped2 (d := 0) (by decide) (by decide) (by decide))
      ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩ Fin.elim0 := by
  intro h
  have heq := (mulAt_represents2 (γ := Ordinal.omega0.{0}) le_rfl (d := 0)
    (i₁ := .x) (i₂ := .x) (o := .x) (by decide) (by decide) (by decide)
    ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩ Fin.elim0 2 2 rfl rfl).mp h
  have h24 : (2 : ℕ) = 4 := vnNat_injective heq
  omega

/-! ## Axiom audit (definitions and scope theorems; representation theorems appended below) -/

#print axioms addAt
#print axioms mulAt
#print axioms addBase
#print axioms addStep
#print axioms mulBase
#print axioms mulStep
#print axioms addAt_relWellScoped2
#print axioms mulAt_relWellScoped2
#print axioms evalVar_lift2_any
#print axioms evalVar_lift3_any
#print axioms evalVar_lift6_any
#print axioms addAt_represents2
#print axioms mulAt_represents2
#print axioms vOmega_addAt_2_3_5_true
#print axioms vOmega_addAt_alias_zero_true
#print axioms vOmega_addAt_alias_one_false
#print axioms vOmega_mulAt_3_4_12_true
#print axioms vOmega_mulAt_zero_true
#print axioms vOmega_mulAt_alias_one_true
#print axioms vOmega_mulAt_alias_two_false

end Kether
