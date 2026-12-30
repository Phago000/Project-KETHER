/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module
public import Kether.Comparison.Garden.OrigMetaCode
public import Mathlib.SetTheory.ZFC.VonNeumann
/-!
# Evaluation of original formulas and a small formula DSL
`OrigEvalTerm` and `OrigEvalWith` are the structural evaluators of the
original terms and formulas.  The remaining definitions introduce the
negation/implication/existential combinators used by the Henkin and
well-ordering witnesses, together with their evaluation and free-variable
laws.  Finally, `literal_multivar_henkin_inconsistent` records the Astra Q3
multi-variable Henkin inconsistency.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section

namespace Kether.Garden
attribute [local instance] Classical.propDecidable
/-- Evaluation of a term under an environment and two function symbols. -/
noncomputable def OrigEvalTerm (_U : ZFSet.{0}) (uFn tFn : ZFSet.{0} → ZFSet.{0})
    (env : ℕ → ZFSet.{0}) : OrigTerm → ZFSet.{0}
  | .var i => env i
  | .const _ => ∅
  | .univ t => uFn (OrigEvalTerm _U uFn tFn env t)
  | .theta t => tFn (OrigEvalTerm _U uFn tFn env t)
  | .func _ _ => ∅
/-- Evaluation of a formula; quantifiers range over `U`. -/
def OrigEvalWith (U : ZFSet.{0}) (uFn tFn : ZFSet.{0} → ZFSet.{0}) :
    OrigFormula → (ℕ → ZFSet.{0}) → Prop
  | .bot, _ => False
  | .mem t₁ t₂, env =>
      OrigEvalTerm U uFn tFn env t₁ ∈ OrigEvalTerm U uFn tFn env t₂
  | .rel _ _, _ => False
  | .neg P, env => ¬ OrigEvalWith U uFn tFn P env
  | .imp P Q, env => OrigEvalWith U uFn tFn P env → OrigEvalWith U uFn tFn Q env
  | .ex i P, env => ∃ y ∈ U, OrigEvalWith U uFn tFn P (Function.update env i y)
mutual
theorem origEvalTerm_agree_on_freeVars (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) :
    ∀ (t : OrigTerm) (env₁ env₂ : ℕ → ZFSet.{0}),
      (∀ i ∈ freeVarsTerm t, env₁ i = env₂ i) →
      OrigEvalTerm U uFn tFn env₁ t = OrigEvalTerm U uFn tFn env₂ t := by
  intro t env₁ env₂ h
  cases t with
  | var i => exact h i (by simp [freeVarsTerm])
  | const i => rfl
  | univ t => exact congrArg uFn (origEvalTerm_agree_on_freeVars U uFn tFn t env₁ env₂ h)
  | theta t => exact congrArg tFn (origEvalTerm_agree_on_freeVars U uFn tFn t env₁ env₂ h)
  | func i args => rfl
theorem origEvalTerm_agree_on_freeVars_list_dummy : ∀ (_ts : OrigTermList), True := by
  intro _
  trivial
end
mutual
theorem origEvalTerm_noTheta_irrel (U : ZFSet.{0})
    (uFn : ZFSet.{0} → ZFSet.{0}) :
    ∀ (t : OrigTerm) (tFn₁ tFn₂ : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}),
      hasThetaTerm t = false →
      OrigEvalTerm U uFn tFn₁ env t = OrigEvalTerm U uFn tFn₂ env t := by
  intro t tFn₁ tFn₂ env h
  cases t with
  | var i => rfl
  | const i => rfl
  | univ t => exact congrArg uFn (origEvalTerm_noTheta_irrel U uFn t tFn₁ tFn₂ env h)
  | theta t => simp [hasThetaTerm] at h
  | func i args => rfl
theorem origEvalTerm_noTheta_irrel_list_dummy : ∀ (_ts : OrigTermList), True := by
  intro _
  trivial
end
mutual
theorem origEvalTerm_mem_of_closed (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (h0 : (∅ : ZFSet.{0}) ∈ U)
    (hu : ∀ x ∈ U, uFn x ∈ U) (ht : ∀ x ∈ U, tFn x ∈ U)
    (env : ℕ → ZFSet.{0}) (henv : ∀ i, env i ∈ U) :
    ∀ t : OrigTerm, OrigEvalTerm U uFn tFn env t ∈ U := by
  intro t
  cases t with
  | var i => exact henv i
  | const i => exact h0
  | univ t => exact hu _ (origEvalTerm_mem_of_closed U uFn tFn h0 hu ht env henv t)
  | theta t => exact ht _ (origEvalTerm_mem_of_closed U uFn tFn h0 hu ht env henv t)
  | func i args => exact h0
theorem origEvalTerm_mem_of_closed_list_dummy : ∀ (_ts : OrigTermList), True := by
  intro _
  trivial
end
theorem origEvalWith_agree_on_freeVars (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) :
    ∀ (P : OrigFormula) (env₁ env₂ : ℕ → ZFSet.{0}),
      (∀ i ∈ freeVars P, env₁ i = env₂ i) →
      (OrigEvalWith U uFn tFn P env₁ ↔ OrigEvalWith U uFn tFn P env₂) := by
  intro P
  induction P with
  | bot =>
      intro env₁ env₂ h
      simp [OrigEvalWith]
  | mem t₁ t₂ =>
      intro env₁ env₂ h
      have h₁ := origEvalTerm_agree_on_freeVars U uFn tFn t₁ env₁ env₂
        (fun i hi => h i (by simp [freeVars, hi]))
      have h₂ := origEvalTerm_agree_on_freeVars U uFn tFn t₂ env₁ env₂
        (fun i hi => h i (by simp [freeVars, hi]))
      simp only [OrigEvalWith]
      rw [h₁, h₂]
  | rel i args =>
      intro env₁ env₂ h
      simp [OrigEvalWith]
  | neg P ih =>
      intro env₁ env₂ h
      have hP := ih env₁ env₂ (fun i hi => h i (by simpa [freeVars] using hi))
      simp only [OrigEvalWith]
      rw [hP]
  | imp P Q ihP ihQ =>
      intro env₁ env₂ h
      have hP := ihP env₁ env₂ (fun i hi => h i (by simp [freeVars, hi]))
      have hQ := ihQ env₁ env₂ (fun i hi => h i (by simp [freeVars, hi]))
      simp only [OrigEvalWith]
      rw [hP, hQ]
  | ex i P ih =>
      intro env₁ env₂ h
      simp only [OrigEvalWith]
      constructor
      · rintro ⟨y, hy, hE⟩
        refine ⟨y, hy, (ih _ _ (fun k hk => ?_)).1 hE⟩
        by_cases hki : k = i
        · subst hki
          simp
        · have hk' : k ∈ (freeVars P).erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
          have := h k (by simpa [freeVars] using hk')
          simpa [Function.update, hki] using this
      · rintro ⟨y, hy, hE⟩
        refine ⟨y, hy, (ih _ _ (fun k hk => ?_)).2 hE⟩
        by_cases hki : k = i
        · subst hki
          simp
        · have hk' : k ∈ (freeVars P).erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
          have := h k (by simpa [freeVars] using hk')
          simpa [Function.update, hki] using this
theorem origEvalWith_noTheta_irrel (U : ZFSet.{0})
    (uFn : ZFSet.{0} → ZFSet.{0}) :
    ∀ (P : OrigFormula) (tFn₁ tFn₂ : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}),
      hasTheta P = false →
      (OrigEvalWith U uFn tFn₁ P env ↔ OrigEvalWith U uFn tFn₂ P env) := by
  intro P
  induction P with
  | bot =>
      intro tFn₁ tFn₂ env h
      simp [OrigEvalWith]
  | mem t₁ t₂ =>
      intro tFn₁ tFn₂ env h
      simp only [hasTheta] at h
      have h₁ : hasThetaTerm t₁ = false := (Bool.or_eq_false_iff.mp h).1
      have h₂ : hasThetaTerm t₂ = false := (Bool.or_eq_false_iff.mp h).2
      have e₁ := origEvalTerm_noTheta_irrel U uFn t₁ tFn₁ tFn₂ env h₁
      have e₂ := origEvalTerm_noTheta_irrel U uFn t₂ tFn₁ tFn₂ env h₂
      simp only [OrigEvalWith]
      rw [e₁, e₂]
  | rel i args =>
      intro tFn₁ tFn₂ env h
      simp [OrigEvalWith]
  | neg P ih =>
      intro tFn₁ tFn₂ env h
      have hP := ih tFn₁ tFn₂ env (by simpa [hasTheta] using h)
      simp only [OrigEvalWith]
      rw [hP]
  | imp P Q ihP ihQ =>
      intro tFn₁ tFn₂ env h
      simp only [hasTheta] at h
      have hP := ihP tFn₁ tFn₂ env (Bool.or_eq_false_iff.mp h).1
      have hQ := ihQ tFn₁ tFn₂ env (Bool.or_eq_false_iff.mp h).2
      simp only [OrigEvalWith]
      rw [hP, hQ]
  | ex i P ih =>
      intro tFn₁ tFn₂ env h
      have h' : hasTheta P = false := by simpa [hasTheta] using h
      simp only [OrigEvalWith]
      constructor
      · rintro ⟨y, hy, hE⟩
        exact ⟨y, hy, (ih tFn₁ tFn₂ (Function.update env i y) h').1 hE⟩
      · rintro ⟨y, hy, hE⟩
        exact ⟨y, hy, (ih tFn₁ tFn₂ (Function.update env i y) h').2 hE⟩
/-- Conjunction in the original language. -/
def origAnd (P Q : OrigFormula) : OrigFormula := .neg (.imp P (.neg Q))
/-- Disjunction in the original language. -/
def origOr (P Q : OrigFormula) : OrigFormula := .imp (.neg P) Q
/-- Biconditional in the original language. -/
def origIff (P Q : OrigFormula) : OrigFormula := origAnd (.imp P Q) (.imp Q P)
/-- Universal quantification over the carrier `U`. -/
def origForall (i : ℕ) (P : OrigFormula) : OrigFormula := .neg (.ex i (.neg P))
/-- Equality of the values of two variables, tested by extensionality inside `U`. -/
def origEqVar (i j fresh : ℕ) : OrigFormula :=
  origForall fresh (origIff (.mem (.var fresh) (.var i)) (.mem (.var fresh) (.var j)))
/-- Inclusion of the value of one variable in another, tested inside `U`. -/
def origSubVar (i j fresh : ℕ) : OrigFormula :=
  origForall fresh (.imp (.mem (.var fresh) (.var i)) (.mem (.var fresh) (.var j)))
/-- The value of a variable is empty, tested inside `U`. -/
def origEmptyVar (i fresh : ℕ) : OrigFormula :=
  origForall fresh (.neg (.mem (.var fresh) (.var i)))
@[simp] theorem origEvalWith_origAnd (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (P Q : OrigFormula) (env : ℕ → ZFSet.{0}) :
    OrigEvalWith U uFn tFn (origAnd P Q) env ↔
      OrigEvalWith U uFn tFn P env ∧ OrigEvalWith U uFn tFn Q env := by
  unfold origAnd
  simp only [OrigEvalWith]
  constructor
  · intro h
    exact ⟨by_contra fun hP => h (fun hP' => absurd hP' hP),
      by_contra fun hQ => h (fun _ => hQ)⟩
  · rintro ⟨hP, hQ⟩ hPQ
    exact (hPQ hP) hQ
@[simp] theorem origEvalWith_origOr (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (P Q : OrigFormula) (env : ℕ → ZFSet.{0}) :
    OrigEvalWith U uFn tFn (origOr P Q) env ↔
      OrigEvalWith U uFn tFn P env ∨ OrigEvalWith U uFn tFn Q env := by
  unfold origOr
  simp only [OrigEvalWith]
  constructor
  · intro h
    by_cases hP : OrigEvalWith U uFn tFn P env
    · exact Or.inl hP
    · exact Or.inr (h hP)
  · rintro (hP | hQ) hn
    · exact absurd hP hn
    · exact hQ
@[simp] theorem origEvalWith_origIff (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (P Q : OrigFormula) (env : ℕ → ZFSet.{0}) :
    OrigEvalWith U uFn tFn (origIff P Q) env ↔
      (OrigEvalWith U uFn tFn P env ↔ OrigEvalWith U uFn tFn Q env) := by
  unfold origIff
  rw [origEvalWith_origAnd]
  simp only [OrigEvalWith]
  constructor
  · rintro ⟨hPQ, hQP⟩
    exact ⟨hPQ, hQP⟩
  · intro h
    exact ⟨h.mp, h.mpr⟩
@[simp] theorem origEvalWith_origForall (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (i : ℕ) (P : OrigFormula) (env : ℕ → ZFSet.{0}) :
    OrigEvalWith U uFn tFn (origForall i P) env ↔
      ∀ y ∈ U, OrigEvalWith U uFn tFn P (Function.update env i y) := by
  unfold origForall
  simp only [OrigEvalWith]
  constructor
  · intro h y hy
    by_contra hq
    exact h ⟨y, hy, hq⟩
  · rintro h ⟨y, hy, hq⟩
    exact hq (h y hy)
theorem origEvalWith_origEqVar (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (i j fresh : ℕ)
    (hif : i ≠ fresh) (hjf : j ≠ fresh) :
    OrigEvalWith U uFn tFn (origEqVar i j fresh) env ↔
      ∀ y ∈ U, y ∈ env i ↔ y ∈ env j := by
  unfold origEqVar
  rw [origEvalWith_origForall]
  constructor
  · intro h y hy
    have := h y hy
    rw [origEvalWith_origIff] at this
    simpa [OrigEvalWith, OrigEvalTerm, Function.update, hif, hjf] using this
  · intro h y hy
    rw [origEvalWith_origIff]
    have := h y hy
    simpa [OrigEvalWith, OrigEvalTerm, Function.update, hif, hjf] using this
theorem origEvalWith_origSubVar (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (i j fresh : ℕ)
    (hif : i ≠ fresh) (hjf : j ≠ fresh) :
    OrigEvalWith U uFn tFn (origSubVar i j fresh) env ↔
      ∀ y ∈ U, y ∈ env i → y ∈ env j := by
  unfold origSubVar
  rw [origEvalWith_origForall]
  constructor
  · intro h y hy hyi
    have hraw := h y hy
    simp only [OrigEvalWith] at hraw
    have hraw' := hraw (by simpa [OrigEvalTerm, Function.update, hif] using hyi)
    simpa [OrigEvalTerm, Function.update, hjf] using hraw'
  · intro h y hy
    simp only [OrigEvalWith]
    intro hraw
    have hyi : y ∈ env i := by simpa [OrigEvalTerm, Function.update, hif] using hraw
    simpa [OrigEvalTerm, Function.update, hjf] using h y hy hyi
theorem origEvalWith_origEmptyVar (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (i fresh : ℕ)
    (hif : i ≠ fresh) :
    OrigEvalWith U uFn tFn (origEmptyVar i fresh) env ↔
      ∀ y ∈ U, y ∉ env i := by
  unfold origEmptyVar
  rw [origEvalWith_origForall]
  constructor
  · intro h y hy hyi
    have := h y hy
    simp only [OrigEvalWith] at this
    exact this (by simpa [OrigEvalWith, OrigEvalTerm, Function.update, hif] using hyi)
  · intro h y hy
    simp only [OrigEvalWith]
    intro hyi
    exact h y hy (by simpa [OrigEvalWith, OrigEvalTerm, Function.update, hif] using hyi)
theorem origEvalWith_origEqVar_eq (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (i j fresh : ℕ)
    (hU : U.IsTransitive) (hi : env i ∈ U) (hj : env j ∈ U)
    (hif : i ≠ fresh) (hjf : j ≠ fresh) :
    OrigEvalWith U uFn tFn (origEqVar i j fresh) env ↔ env i = env j := by
  rw [origEvalWith_origEqVar U uFn tFn env i j fresh hif hjf]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    by_cases hz : z ∈ U
    · exact h z hz
    · have hzi : z ∉ env i := fun hzi => hz (hU.subset_of_mem hi hzi)
      have hzj : z ∉ env j := fun hzj => hz (hU.subset_of_mem hj hzj)
      simp [hzi, hzj]
  · intro h y hy
    rw [h]
theorem origEvalWith_origSubVar_subset (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (i j fresh : ℕ)
    (hU : U.IsTransitive) (hi : env i ∈ U) (hif : i ≠ fresh) (hjf : j ≠ fresh) :
    OrigEvalWith U uFn tFn (origSubVar i j fresh) env ↔ env i ⊆ env j := by
  rw [origEvalWith_origSubVar U uFn tFn env i j fresh hif hjf]
  constructor
  · intro h z hz
    exact h z (hU.subset_of_mem hi hz) hz
  · intro h y hy hz
    exact h hz
theorem origEvalWith_origEmptyVar_eq (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (i fresh : ℕ)
    (hU : U.IsTransitive) (hi : env i ∈ U) (hif : i ≠ fresh) :
    OrigEvalWith U uFn tFn (origEmptyVar i fresh) env ↔ env i = ∅ := by
  rw [origEvalWith_origEmptyVar U uFn tFn env i fresh hif]
  constructor
  · intro h
    apply (ZFSet.eq_empty _).mpr
    intro y hy
    exact h y (hU.subset_of_mem hi hy) hy
  · intro h y hy
    rw [h]
    exact ZFSet.notMem_empty y
@[simp] theorem hasTheta_origAnd (P Q : OrigFormula) :
    hasTheta (origAnd P Q) = (hasTheta P || hasTheta Q) := rfl
@[simp] theorem hasTheta_origOr (P Q : OrigFormula) :
    hasTheta (origOr P Q) = (hasTheta P || hasTheta Q) := rfl
@[simp] theorem hasTheta_origIff (P Q : OrigFormula) :
    hasTheta (origIff P Q) = (hasTheta P || hasTheta Q) := by
  simp [origIff, origAnd, hasTheta, hasThetaTerm, Bool.or_assoc, Bool.or_comm,
    Bool.or_left_comm]
@[simp] theorem hasTheta_origForall (i : ℕ) (P : OrigFormula) :
    hasTheta (origForall i P) = hasTheta P := rfl
@[simp] theorem hasTheta_origEqVar (i j fresh : ℕ) :
    hasTheta (origEqVar i j fresh) = false := by
  simp [origEqVar, origForall, origIff, origAnd, hasTheta, hasThetaTerm]
@[simp] theorem hasTheta_origSubVar (i j fresh : ℕ) :
    hasTheta (origSubVar i j fresh) = false := by
  simp [origSubVar, origForall, hasTheta, hasThetaTerm]
@[simp] theorem hasTheta_origEmptyVar (i fresh : ℕ) :
    hasTheta (origEmptyVar i fresh) = false := by
  simp [origEmptyVar, origForall, hasTheta, hasThetaTerm]
@[simp] theorem freeVars_origAnd (P Q : OrigFormula) :
    freeVars (origAnd P Q) = freeVars P ∪ freeVars Q := by simp [origAnd, freeVars]
@[simp] theorem freeVars_origOr (P Q : OrigFormula) :
    freeVars (origOr P Q) = freeVars P ∪ freeVars Q := by simp [origOr, freeVars]
@[simp] theorem freeVars_origIff (P Q : OrigFormula) :
    freeVars (origIff P Q) = freeVars P ∪ freeVars Q := by
  simp [origIff, origAnd, freeVars, Finset.union_assoc, Finset.union_comm,
    Finset.union_left_comm]
@[simp] theorem freeVars_origForall (i : ℕ) (P : OrigFormula) :
    freeVars (origForall i P) = (freeVars P).erase i := by simp [origForall, freeVars]
@[simp] theorem freeVars_origEqVar (i j fresh : ℕ) (hif : i ≠ fresh) (hjf : j ≠ fresh) :
    freeVars (origEqVar i j fresh) = ({i, j} : Finset ℕ) := by
  apply Finset.ext
  intro k
  simp [origEqVar, origForall, origIff, origAnd, freeVars, freeVarsTerm, hif, hjf,
    and_comm, or_comm, or_left_comm, or_assoc]
  omega
@[simp] theorem freeVars_origSubVar (i j fresh : ℕ) (hif : i ≠ fresh) (hjf : j ≠ fresh) :
    freeVars (origSubVar i j fresh) = ({i, j} : Finset ℕ) := by
  apply Finset.ext
  intro k
  simp [origSubVar, origForall, freeVars, freeVarsTerm, hif, hjf,
    and_comm, or_comm, or_left_comm, or_assoc]
  omega
@[simp] theorem freeVars_origEmptyVar (i fresh : ℕ) (hif : i ≠ fresh) :
    freeVars (origEmptyVar i fresh) = ({i} : Finset ℕ) := by
  apply Finset.ext
  intro k
  simp [origEmptyVar, origForall, freeVars, freeVarsTerm, hif]
  omega
/-- The literal equality test between variables `0` and `1`. -/
def origEq01 : OrigFormula := origEqVar 0 1 2
theorem origEq01_hasTheta : hasTheta origEq01 = false := by
  simp [origEq01]
theorem origEq01_freeVars : freeVars origEq01 = ({0, 1} : Finset ℕ) := by
  simp [origEq01, freeVars_origEqVar]
theorem origEvalWith_origEq01 (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) :
    OrigEvalWith U uFn tFn origEq01 env ↔
      ∀ y ∈ U, y ∈ env 0 ↔ y ∈ env 1 := by
  simpa [origEq01] using
    (origEvalWith_origEqVar U uFn tFn env 0 1 2 (by decide) (by decide))
/-- Astra Q3: the multi-variable literal Henkin condition is inconsistent. -/
theorem literal_multivar_henkin_inconsistent
    (U : ZFSet.{0}) (hU : U.IsTransitive)
    (a b : ZFSet.{0}) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (uFn θ : ZFSet.{0} → ZFSet.{0}) (c : ZFSet.{0})
    (h : ∀ env : ℕ → ZFSet.{0}, (∀ k, env k ∈ U) →
      (∃ x ∈ U, OrigEvalWith U uFn θ origEq01 (Function.update env 0 x)) →
      OrigEvalWith U uFn θ origEq01 (Function.update env 0 (θ c))) :
    False := by
  let envA : ℕ → ZFSet.{0} := fun _ => a
  let envB : ℕ → ZFSet.{0} := fun _ => b
  have hAex : ∃ x ∈ U, OrigEvalWith U uFn θ origEq01 (Function.update envA 0 x) := by
    refine ⟨a, ha, ?_⟩
    rw [origEvalWith_origEq01]
    intro y hy
    simp [envA]
  have hA := (origEvalWith_origEq01 U uFn θ _).1 (h envA (fun _ => ha) hAex)
  have hBex : ∃ x ∈ U, OrigEvalWith U uFn θ origEq01 (Function.update envB 0 x) := by
    refine ⟨b, hb, ?_⟩
    rw [origEvalWith_origEq01]
    intro y hy
    simp [envB]
  have hB := (origEvalWith_origEq01 U uFn θ _).1 (h envB (fun _ => hb) hBex)
  have hA' : ∀ y ∈ U, y ∈ θ c ↔ y ∈ a := by
    simpa [envA] using hA
  have hB' : ∀ y ∈ U, y ∈ θ c ↔ y ∈ b := by
    simpa [envB] using hB
  have hsub : a ⊆ b := by
    intro z hz
    have hzU : z ∈ U := hU.mem_trans hz ha
    exact (hB' z hzU).mp ((hA' z hzU).mpr hz)
  have hsub' : b ⊆ a := by
    intro z hz
    have hzU : z ∈ U := hU.mem_trans hz hb
    exact (hA' z hzU).mp ((hB' z hzU).mpr hz)
  apply hab
  apply ZFSet.ext
  intro z
  exact ⟨fun hz => hsub hz, fun hz => hsub' hz⟩


/-! ## Astra M0 Evaluator Hygiene Obligations (LEVEL4_SPEC §1.3) -/

theorem origEvalWith_congr_freeVars (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (P : OrigFormula) (env₁ env₂ : ℕ → ZFSet.{0})
    (h : ∀ i ∈ freeVars P, env₁ i = env₂ i) :
    OrigEvalWith U uFn tFn P env₁ ↔ OrigEvalWith U uFn tFn P env₂ :=
  origEvalWith_agree_on_freeVars U uFn tFn P env₁ env₂ h

theorem origEvalWith_thetaFree_independent (U : ZFSet.{0})
    (uFn : ZFSet.{0} → ZFSet.{0}) (P : OrigFormula) (tFn₁ tFn₂ : ZFSet.{0} → ZFSet.{0})
    (env : ℕ → ZFSet.{0}) (h : hasTheta P = false) :
    OrigEvalWith U uFn tFn₁ P env ↔ OrigEvalWith U uFn tFn₂ P env :=
  origEvalWith_noTheta_irrel U uFn P tFn₁ tFn₂ env h

theorem origEvalWith_closed_independent (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (P : OrigFormula) (env₁ env₂ : ℕ → ZFSet.{0})
    (hclosed : freeVars P = ∅) :
    OrigEvalWith U uFn tFn P env₁ ↔ OrigEvalWith U uFn tFn P env₂ :=
  origEvalWith_agree_on_freeVars U uFn tFn P env₁ env₂ (fun i hi => by simp [hclosed] at hi)

theorem origEvalWith_singleton_freeVars (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (P : OrigFormula) {j : ℕ}
    (hfv : freeVars P ⊆ {j}) (env : ℕ → ZFSet.{0}) (a : ZFSet.{0}) :
    OrigEvalWith U uFn tFn P (Function.update env j a) ↔
      OrigEvalWith U uFn tFn P (fun _ => a) := by
  apply origEvalWith_agree_on_freeVars
  intro i hi
  have hij : i = j := Finset.mem_singleton.mp (hfv hi)
  subst hij
  simp

end Kether.Garden
