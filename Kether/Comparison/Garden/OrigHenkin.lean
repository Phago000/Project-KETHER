/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.OrigEval
public import Kether.Comparison.Garden.Grothendieck

/-!
# Layerwise Henkin₁ completions, well-order-induced selectors, and global bridge

This module defines:
1. Set-theoretic strict well-orders `IsStrictWellOrderOn R U`, the unique
   minimum extractor `minByWellOrder`, the global restriction `globalWellOrderOn`,
   and the single-element promotion `promotedWellOrderOn` (used for Theorem B).
2. Witness sets `witnessSet h α P i` inside `gardenU h α`.
3. Chora's reference selector `origHenkinAt h α`.
4. Weak `Henkin₁` completion `IsHenkin1Valid h α Θ` and family predicate
   `IsHenkin1ValidFamily h Θ_fam` (`LEVEL4_SPEC §2`).
5. Coherent well-order-induced selector `thetaOfWellOrder h R α`, its `Henkin₁`
   validity, and the exact extensionality bridge
   `thetaOfWellOrder h (globalWellOrderOn (gardenAmbientU h)) α = origHenkinAt h α`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section

namespace Kether.Garden

attribute [local instance] Classical.propDecidable

/-! ## Strict well-orders on sets and minimum extraction -/

/-- A set-theoretic strict well-order relation on a carrier set `U`. -/
def IsStrictWellOrderOn (R U : ZFSet.{0}) : Prop :=
  (∀ p ∈ R, ∃ a ∈ U, ∃ b ∈ U, p = ZFSet.pair a b) ∧
  (∀ a ∈ U, ZFSet.pair a a ∉ R) ∧
  (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      ZFSet.pair a b ∈ R → ZFSet.pair b c ∈ R → ZFSet.pair a c ∈ R) ∧
  (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ZFSet.pair a b ∈ R ∨ ZFSet.pair b a ∈ R) ∧
  (∀ A : ZFSet.{0}, A ⊆ U → (∃ a, a ∈ A) → ∃ a ∈ A, ∀ b ∈ A, ZFSet.pair b a ∉ R)

/-- The set of `R`-minimal elements of `S`. -/
def wellOrderMinSet (R S : ZFSet.{0}) : Set ZFSet.{0} :=
  { a : ZFSet.{0} | a ∈ S ∧ ∀ b ∈ S, ZFSet.pair b a ∉ R }

theorem wellOrderMinSet_subsingleton {R U S : ZFSet.{0}}
    (hR : IsStrictWellOrderOn R U) (hSU : S ⊆ U) :
    (wellOrderMinSet R S).Subsingleton := by
  intro a ha b hb
  by_contra hne
  rcases hR.2.2.2.1 a (hSU ha.1) b (hSU hb.1) hne with hab | hba
  · exact hb.2 a ha.1 hab
  · exact ha.2 b hb.1 hba

theorem wellOrderMinSet_nonempty {R U S : ZFSet.{0}}
    (hR : IsStrictWellOrderOn R U) (hSU : S ⊆ U) (hne : ∃ a, a ∈ S) :
    (wellOrderMinSet R S).Nonempty := by
  rcases hR.2.2.2.2 S hSU hne with ⟨a, haS, hmin⟩
  exact ⟨a, haS, hmin⟩

/-- Extract the unique `R`-minimum of `S`, or `∅` if none exists (zero `Classical.choose`). -/
noncomputable def minByWellOrder (R S : ZFSet.{0}) : ZFSet.{0} :=
  if hne : (wellOrderMinSet R S).Nonempty then
    WellFounded.min (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
      (wellOrderMinSet R S) hne
  else ∅

theorem minByWellOrder_spec {R U S : ZFSet.{0}}
    (hR : IsStrictWellOrderOn R U) (hSU : S ⊆ U) (hne : ∃ a, a ∈ S) :
    minByWellOrder R S ∈ S ∧ ∀ b ∈ S, ZFSet.pair b (minByWellOrder R S) ∉ R := by
  have hne' := wellOrderMinSet_nonempty hR hSU hne
  unfold minByWellOrder
  rw [dite_eq_left hne']
  exact WellFounded.min_mem (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
    (wellOrderMinSet R S) hne'

theorem minByWellOrder_eq_of_min {R U S a : ZFSet.{0}}
    (hR : IsStrictWellOrderOn R U) (hSU : S ⊆ U)
    (haS : a ∈ S) (hmin : ∀ b ∈ S, ZFSet.pair b a ∉ R) :
    minByWellOrder R S = a := by
  have hspec := minByWellOrder_spec hR hSU ⟨a, haS⟩
  exact wellOrderMinSet_subsingleton hR hSU hspec ⟨haS, hmin⟩

theorem minByWellOrder_empty (R : ZFSet.{0}) : minByWellOrder R ∅ = ∅ := by
  have hne : ¬ (wellOrderMinSet R ∅).Nonempty := by
    rintro ⟨a, ha, _⟩
    exact ZFSet.notMem_empty a ha
  unfold minByWellOrder
  exact dite_eq_right hne

/-- `WellOrderingRel` restricted to ordered pairs of `U`. -/
noncomputable def globalWellOrderOn (U : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ a ∈ U, ∃ b ∈ U, p = ZFSet.pair a b ∧ WellOrderingRel a b)
    (ZFSet.powerset (ZFSet.powerset U))

theorem mem_globalWellOrderOn {U p : ZFSet.{0}} :
    p ∈ globalWellOrderOn U ↔
      ∃ a ∈ U, ∃ b ∈ U, p = ZFSet.pair a b ∧ WellOrderingRel a b := by
  unfold globalWellOrderOn
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨a, ha, b, hb, rfl, _⟩
    rw [ZFSet.mem_powerset]
    intro z hz
    rw [ZFSet.mem_powerset]
    intro w hw
    rw [ZFSet.pair, ZFSet.mem_pair] at hz
    rcases hz with rfl | rfl
    · rw [ZFSet.mem_singleton] at hw
      exact hw ▸ ha
    · rw [ZFSet.mem_pair] at hw
      rcases hw with rfl | rfl
      · exact ha
      · exact hb

theorem isStrictWellOrderOn_globalWellOrderOn (U : ZFSet.{0}) :
    IsStrictWellOrderOn (globalWellOrderOn U) U := by
  have htri : ∀ a b : ZFSet.{0},
      WellOrderingRel a b ∨ a = b ∨ WellOrderingRel b a :=
    fun a b => trichotomous_of WellOrderingRel a b
  have hwf : WellFounded (WellOrderingRel : ZFSet.{0} → ZFSet.{0} → Prop) :=
    (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
  have htransrel : ∀ {a b c : ZFSet.{0}}, WellOrderingRel a b → WellOrderingRel b c →
      WellOrderingRel a c := fun h1 h2 => IsTrans.trans _ _ _ h1 h2
  have hnotrel : ∀ {a : ZFSet.{0}}, ¬ WellOrderingRel a a :=
    fun hrel => hwf.irrefl.irrefl _ hrel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_globalWellOrderOn.1 hp with ⟨a, ha, b, hb, rfl, _⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · intro a _ hp
    rcases mem_globalWellOrderOn.1 hp with ⟨a', _, b', _, heq, hrel⟩
    rcases ZFSet.pair_injective heq with ⟨rfl, rfl⟩
    exact hnotrel hrel
  · intro a ha b _ c hc hab hbc
    rcases mem_globalWellOrderOn.1 hab with ⟨a1, _, b1, _, eqab, relab⟩
    rcases mem_globalWellOrderOn.1 hbc with ⟨b2, _, c2, _, eqbc, relbc⟩
    rcases ZFSet.pair_injective eqab with ⟨rfl, rfl⟩
    rcases ZFSet.pair_injective eqbc with ⟨hbb, rfl⟩
    subst hbb
    exact mem_globalWellOrderOn.2 ⟨a, ha, c, hc, rfl, htransrel relab relbc⟩
  · intro a ha b hb hab
    rcases htri a b with hrel | heq | hrel
    · exact Or.inl (mem_globalWellOrderOn.2 ⟨a, ha, b, hb, rfl, hrel⟩)
    · exact absurd heq hab
    · exact Or.inr (mem_globalWellOrderOn.2 ⟨b, hb, a, ha, rfl, hrel⟩)
  · intro A _ hne
    have hne' : (A : Set ZFSet.{0}).Nonempty := by
      rcases hne with ⟨a, ha⟩; exact ⟨a, ha⟩
    obtain ⟨a, haA, hmin⟩ := hwf.has_min (A : Set ZFSet.{0}) hne'
    refine ⟨a, haA, ?_⟩
    intro b hbA hpair
    rcases mem_globalWellOrderOn.1 hpair with ⟨b', _, a', _, heq, hrel⟩
    rcases ZFSet.pair_injective heq with ⟨rfl, rfl⟩
    exact hmin b hbA hrel

theorem minByWellOrder_globalWellOrderOn_eq_zfChoice {U S : ZFSet.{0}} (hSU : S ⊆ U) :
    minByWellOrder (globalWellOrderOn U) S = zfChoice S := by
  by_cases hne : ∃ a, a ∈ S
  · have hmem : zfChoice S ∈ S := zfChoice_mem hne
    have hmin : ∀ b ∈ S, ZFSet.pair b (zfChoice S) ∉ globalWellOrderOn U := by
      intro b hb hpair
      rcases mem_globalWellOrderOn.1 hpair with ⟨b', _, z', _, heq, hrel⟩
      rcases ZFSet.pair_injective heq with ⟨rfl, hz⟩
      have hnot := WellFounded.not_lt_min
        (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
        (s := {y : ZFSet.{0} | y ∈ S}) hb
      have hzEq : zfChoice S = WellFounded.min
          (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf {y : ZFSet.{0} | y ∈ S} hne := by
        unfold zfChoice
        exact dite_eq_left hne
      rw [← hz, hzEq] at hrel
      exact hnot hrel
    exact minByWellOrder_eq_of_min (isStrictWellOrderOn_globalWellOrderOn U) hSU hmem hmin
  · have hSe : S = ∅ := (ZFSet.eq_empty S).2 (fun a ha => hne ⟨a, ha⟩)
    subst hSe
    rw [minByWellOrder_empty, zfChoice_empty]

/-- Strict well-order on `U` obtained by promoting `target ∈ U` to be the least element. -/
noncomputable def promotedWellOrderOn (U target : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ a ∈ U, ∃ b ∈ U, p = ZFSet.pair a b ∧
      ((a = target ∧ b ≠ target) ∨ (a ≠ target ∧ b ≠ target ∧ WellOrderingRel a b)))
    (ZFSet.powerset (ZFSet.powerset U))

theorem mem_promotedWellOrderOn {U target p : ZFSet.{0}} :
    p ∈ promotedWellOrderOn U target ↔
      ∃ a ∈ U, ∃ b ∈ U, p = ZFSet.pair a b ∧
        ((a = target ∧ b ≠ target) ∨ (a ≠ target ∧ b ≠ target ∧ WellOrderingRel a b)) := by
  unfold promotedWellOrderOn
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨a, ha, b, hb, rfl, _⟩
    rw [ZFSet.mem_powerset]
    intro z hz
    rw [ZFSet.mem_powerset]
    intro w hw
    rw [ZFSet.pair, ZFSet.mem_pair] at hz
    rcases hz with rfl | rfl
    · rw [ZFSet.mem_singleton] at hw
      exact hw ▸ ha
    · rw [ZFSet.mem_pair] at hw
      rcases hw with rfl | rfl
      · exact ha
      · exact hb

theorem isStrictWellOrderOn_promotedWellOrderOn (U target : ZFSet.{0}) :
    IsStrictWellOrderOn (promotedWellOrderOn U target) U := by
  have htri : ∀ a b : ZFSet.{0},
      WellOrderingRel a b ∨ a = b ∨ WellOrderingRel b a :=
    fun a b => trichotomous_of WellOrderingRel a b
  have hwf : WellFounded (WellOrderingRel : ZFSet.{0} → ZFSet.{0} → Prop) :=
    (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
  have htransrel : ∀ {a b c : ZFSet.{0}}, WellOrderingRel a b → WellOrderingRel b c →
      WellOrderingRel a c := fun h1 h2 => IsTrans.trans _ _ _ h1 h2
  have hnotrel : ∀ {a : ZFSet.{0}}, ¬ WellOrderingRel a a :=
    fun hrel => hwf.irrefl.irrefl _ hrel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_promotedWellOrderOn.1 hp with ⟨a, ha, b, hb, rfl, _⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · intro a _ hp
    rcases mem_promotedWellOrderOn.1 hp with ⟨a', _, b', _, heq, hrel⟩
    rcases ZFSet.pair_injective heq with ⟨rfl, rfl⟩
    rcases hrel with ⟨rfl, hne⟩ | ⟨_, _, hwo⟩
    · exact hne rfl
    · exact hnotrel hwo
  · intro a ha b _ c hc hab hbc
    rcases mem_promotedWellOrderOn.1 hab with ⟨a1, _, b1, _, eqab, relab⟩
    rcases mem_promotedWellOrderOn.1 hbc with ⟨b2, _, c2, _, eqbc, relbc⟩
    rcases ZFSet.pair_injective eqab with ⟨rfl, rfl⟩
    rcases ZFSet.pair_injective eqbc with ⟨hbb, rfl⟩
    subst hbb
    apply mem_promotedWellOrderOn.2
    refine ⟨a, ha, c, hc, rfl, ?_⟩
    rcases relab with ⟨rfl, hbt⟩ | ⟨hat, hbt, hab'⟩
    · rcases relbc with ⟨hbt', _⟩ | ⟨_, hct, _⟩
      · exact (hbt hbt').elim
      · exact Or.inl ⟨rfl, hct⟩
    · rcases relbc with ⟨hbt', _⟩ | ⟨_, hct, hbc'⟩
      · exact (hbt hbt').elim
      · exact Or.inr ⟨hat, hct, htransrel hab' hbc'⟩
  · intro a ha b hb hab
    by_cases hat : a = target
    · subst hat
      exact Or.inl (mem_promotedWellOrderOn.2 ⟨a, ha, b, hb, rfl, Or.inl ⟨rfl, hab.symm⟩⟩)
    · by_cases hbt : b = target
      · subst hbt
        exact Or.inr (mem_promotedWellOrderOn.2 ⟨b, hb, a, ha, rfl, Or.inl ⟨rfl, hab⟩⟩)
      · rcases htri a b with hrel | heq | hrel
        · exact Or.inl (mem_promotedWellOrderOn.2 ⟨a, ha, b, hb, rfl, Or.inr ⟨hat, hbt, hrel⟩⟩)
        · exact absurd heq hab
        · exact Or.inr (mem_promotedWellOrderOn.2 ⟨b, hb, a, ha, rfl, Or.inr ⟨hbt, hat, hrel⟩⟩)
  · intro A _ hne
    by_cases ht : target ∈ A
    · refine ⟨target, ht, ?_⟩
      intro b _ hpair
      rcases mem_promotedWellOrderOn.1 hpair with ⟨b', _, t', _, heq, hrel⟩
      rcases ZFSet.pair_injective heq with ⟨rfl, rfl⟩
      rcases hrel with ⟨_, hne'⟩ | ⟨_, hne', _⟩
      · exact hne' rfl
      · exact hne' rfl
    · have hne' : (A : Set ZFSet.{0}).Nonempty := by
        rcases hne with ⟨a, ha⟩; exact ⟨a, ha⟩
      obtain ⟨a, haA, hmin⟩ := hwf.has_min (A : Set ZFSet.{0}) hne'
      refine ⟨a, haA, ?_⟩
      intro b hbA hpair
      rcases mem_promotedWellOrderOn.1 hpair with ⟨b', _, a', _, heq, hrel⟩
      rcases ZFSet.pair_injective heq with ⟨rfl, rfl⟩
      rcases hrel with ⟨rfl, _⟩ | ⟨_, _, hwo⟩
      · exact ht hbA
      · exact hmin b hbA hwo

theorem minByWellOrder_promoted_eq {U target S : ZFSet.{0}}
    (hSU : S ⊆ U) (htS : target ∈ S) :
    minByWellOrder (promotedWellOrderOn U target) S = target := by
  apply minByWellOrder_eq_of_min (isStrictWellOrderOn_promotedWellOrderOn U target) hSU htS
  intro b _ hpair
  rcases mem_promotedWellOrderOn.1 hpair with ⟨b', _, t', _, heq, hrel⟩
  rcases ZFSet.pair_injective heq with ⟨rfl, rfl⟩
  rcases hrel with ⟨_, hne⟩ | ⟨_, hne, _⟩
  · exact hne rfl
  · exact hne rfl

/-! ## Witness sets and Chora's reference selector `origHenkinAt` -/

/-- The witness set `W_α(P)` inside `gardenU h α` (`LEVEL4_SPEC §2`). -/
noncomputable def witnessSet (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (P : OrigFormula) (_i : ℕ) : ZFSet.{0} :=
  ZFSet.sep (fun x => OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) P
    (fun _ => x)) (gardenU h α)

theorem witnessSet_subset_gardenU (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (P : OrigFormula) (i : ℕ) : witnessSet h α P i ⊆ gardenU h α := by
  intro x hx
  exact (ZFSet.mem_sep.mp hx).1

theorem witnessSet_subset_ambient (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < eps0) (P : OrigFormula) (i : ℕ) :
    witnessSet h α P i ⊆ gardenAmbientU h :=
  fun _ hx => gardenU_subset_ambient h hα (witnessSet_subset_gardenU h α P i hx)

theorem witnessSet_indep_idx (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (P : OrigFormula) (i j : ℕ) : witnessSet h α P i = witnessSet h α P j := rfl

noncomputable def origHenkinWitnessVals (h : ∃ κ : Ordinal.{0}, TI κ)
    (α : Ordinal.{0}) (c : ZFSet.{0}) : Set ZFSet.{0} :=
  { y : ZFSet.{0} | ∃ (P : OrigFormula) (i : ℕ),
      hasTheta P = false ∧ freeVars P = {i} ∧
      c = vnNat.{0} (origMetaCode P) ∧
      y = zfChoice (witnessSet h α P i) }

theorem origHenkinWitnessVals_subsingleton (h : ∃ κ : Ordinal.{0}, TI κ)
    (α : Ordinal.{0}) (c : ZFSet.{0}) :
    (origHenkinWitnessVals h α c).Subsingleton := by
  intro y hy z hz
  rcases hy with ⟨P, i, _, hfv, hc, rfl⟩
  rcases hz with ⟨Q, j, _, hfvQ, hcQ, rfl⟩
  have hPQ : P = Q := origMetaCode_injective (vnNat_injective (hc.symm.trans hcQ))
  subst hPQ
  have hij : i = j := Finset.singleton_injective (hfv.symm.trans hfvQ)
  subst hij
  rfl

/-- Chora's reference layerwise Henkin selector (`zfChoice` on `witnessSet`). -/
noncomputable def origHenkinAt (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (c : ZFSet.{0}) : ZFSet.{0} :=
  if hne : (origHenkinWitnessVals h α c).Nonempty then
    WellFounded.min (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
      (origHenkinWitnessVals h α c) hne
  else ∅

theorem origHenkinAt_spec (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    {P : OrigFormula} {i : ℕ} (hP : hasTheta P = false) (hfv : freeVars P = {i}) :
    origHenkinAt h α (vnNat.{0} (origMetaCode P)) = zfChoice (witnessSet h α P i) := by
  have hmem : zfChoice (witnessSet h α P i) ∈
      origHenkinWitnessVals h α (vnNat.{0} (origMetaCode P)) :=
    ⟨P, i, hP, hfv, rfl, rfl⟩
  have hne : (origHenkinWitnessVals h α (vnNat.{0} (origMetaCode P))).Nonempty := ⟨_, hmem⟩
  unfold origHenkinAt
  rw [dite_eq_left hne]
  have hmin := WellFounded.min_mem (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
    (origHenkinWitnessVals h α (vnNat.{0} (origMetaCode P))) hne
  exact origHenkinWitnessVals_subsingleton h α _ hmin hmem

theorem origHenkinAt_default (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (c : ZFSet.{0}) (hne : ¬ (origHenkinWitnessVals h α c).Nonempty) :
    origHenkinAt h α c = ∅ := by
  unfold origHenkinAt
  exact dite_eq_right hne

/-! ## Weak `Henkin₁` Completion (`LEVEL4_SPEC §2`) -/

/-- Weak `Henkin₁` validity of a layerwise function `Θ` on `gardenU h α`. -/
def IsHenkin1Valid (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (Θ : ZFSet.{0} → ZFSet.{0}) : Prop :=
  (∀ x ∈ gardenU h α, Θ x ∈ gardenU h α) ∧
  ∀ (P : OrigFormula) (j : ℕ),
    hasTheta P = false → freeVars P ⊆ {j} →
    (∃ x ∈ gardenU h α,
      OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) P (fun _ => x)) →
    OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) P
      (fun _ => Θ (vnNat.{0} (origMetaCode P)))

/-- An ordinal-indexed family `Θ_fam` satisfying weak `Henkin₁` at every layer `< eps0`. -/
def IsHenkin1ValidFamily (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) : Prop :=
  ∀ α : Ordinal.{0}, α < eps0 → IsHenkin1Valid h α (Θ_fam α)

theorem isHenkin1Valid_iff_singleton (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (_hα : α < leastTI h) (Θ : ZFSet.{0} → ZFSet.{0}) :
    IsHenkin1Valid h α Θ ↔
      (∀ x ∈ gardenU h α, Θ x ∈ gardenU h α) ∧
      ∀ (P : OrigFormula) (j : ℕ),
        hasTheta P = false → freeVars P = {j} →
        (∃ x ∈ gardenU h α,
          OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) P (fun _ => x)) →
        OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) P
          (fun _ => Θ (vnNat.{0} (origMetaCode P))) := by
  constructor
  · rintro ⟨hmem, hsub⟩
    exact ⟨hmem, fun P j hP hfv => hsub P j hP (hfv ▸ Finset.Subset.refl _)⟩
  · rintro ⟨hmem, hsing⟩
    refine ⟨hmem, fun P j hP hsub hx => ?_⟩
    by_cases hfv : freeVars P = ∅
    · rcases hx with ⟨x, _, hxE⟩
      exact (origEvalWith_closed_independent (gardenU h α) (gardenUFnAt h α) (fun _ => ∅)
        P (fun _ => x) (fun _ => Θ (vnNat.{0} (origMetaCode P))) hfv).1 hxE
    · have hEq : freeVars P = {j} := by
        apply Finset.Subset.antisymm hsub
        intro k hk
        rw [Finset.mem_singleton] at hk
        subst k
        obtain ⟨k', hk'⟩ := Finset.ne_empty_iff_nonempty.mp hfv
        have hkj : k' = j := Finset.mem_singleton.mp (hsub hk')
        simpa [hkj] using hk'
      exact hsing P j hP hEq hx

/-! ## Coherent Well-Order-Induced Selector `thetaOfWellOrder` (`LEVEL4_SPEC §2`) -/

noncomputable def woHenkinWitnessVals (h : ∃ κ : Ordinal.{0}, TI κ)
    (R : ZFSet.{0}) (α : Ordinal.{0}) (c : ZFSet.{0}) : Set ZFSet.{0} :=
  { y : ZFSet.{0} | ∃ (P : OrigFormula) (i : ℕ),
      hasTheta P = false ∧ freeVars P = {i} ∧
      c = vnNat.{0} (origMetaCode P) ∧
      y = minByWellOrder R (witnessSet h α P i) }

theorem woHenkinWitnessVals_subsingleton (h : ∃ κ : Ordinal.{0}, TI κ)
    (R : ZFSet.{0}) (α : Ordinal.{0}) (c : ZFSet.{0}) :
    (woHenkinWitnessVals h R α c).Subsingleton := by
  intro y hy z hz
  rcases hy with ⟨P, i, _, hfv, hc, rfl⟩
  rcases hz with ⟨Q, j, _, hfvQ, hcQ, rfl⟩
  have hPQ : P = Q := origMetaCode_injective (vnNat_injective (hc.symm.trans hcQ))
  subst hPQ
  have hij : i = j := Finset.singleton_injective (hfv.symm.trans hfvQ)
  subst hij
  rfl

/-- Coherent layerwise Henkin selector `Θ^R_α` induced by a strict well-order `R` on `V_K`. -/
noncomputable def thetaOfWellOrder (h : ∃ κ : Ordinal.{0}, TI κ)
    (R : ZFSet.{0}) (α : Ordinal.{0}) (c : ZFSet.{0}) : ZFSet.{0} :=
  if hne : (woHenkinWitnessVals h R α c).Nonempty then
    WellFounded.min (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
      (woHenkinWitnessVals h R α c) hne
  else ∅

theorem thetaOfWellOrder_spec (h : ∃ κ : Ordinal.{0}, TI κ) (R : ZFSet.{0}) (α : Ordinal.{0})
    {P : OrigFormula} {i : ℕ} (hP : hasTheta P = false) (hfv : freeVars P = {i}) :
    thetaOfWellOrder h R α (vnNat.{0} (origMetaCode P)) =
      minByWellOrder R (witnessSet h α P i) := by
  have hmem : minByWellOrder R (witnessSet h α P i) ∈
      woHenkinWitnessVals h R α (vnNat.{0} (origMetaCode P)) :=
    ⟨P, i, hP, hfv, rfl, rfl⟩
  have hne : (woHenkinWitnessVals h R α (vnNat.{0} (origMetaCode P))).Nonempty := ⟨_, hmem⟩
  unfold thetaOfWellOrder
  rw [dite_eq_left hne]
  have hmin := WellFounded.min_mem (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
    (woHenkinWitnessVals h R α (vnNat.{0} (origMetaCode P))) hne
  exact woHenkinWitnessVals_subsingleton h R α _ hmin hmem

theorem thetaOfWellOrder_default (h : ∃ κ : Ordinal.{0}, TI κ) (R : ZFSet.{0})
    (α : Ordinal.{0}) (c : ZFSet.{0}) (hne : ¬ (woHenkinWitnessVals h R α c).Nonempty) :
    thetaOfWellOrder h R α c = ∅ := by
  unfold thetaOfWellOrder
  exact dite_eq_right hne

theorem thetaOfWellOrder_mem_gardenU (h : ∃ κ : Ordinal.{0}, TI κ) {R : ZFSet.{0}}
    (hR : IsStrictWellOrderOn R (gardenAmbientU h)) {α : Ordinal.{0}} (hα : α < eps0)
    (c : ZFSet.{0}) : thetaOfWellOrder h R α c ∈ gardenU h α := by
  have hαlt : α < leastTI h :=
    lt_trans hα (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))
  have hempty : (∅ : ZFSet.{0}) ∈ gardenU h α :=
    Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h α hαlt)
  unfold thetaOfWellOrder
  by_cases hne : (woHenkinWitnessVals h R α c).Nonempty
  · rw [dite_eq_left hne]
    have hmin := WellFounded.min_mem (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
      (woHenkinWitnessVals h R α c) hne
    rcases hmin with ⟨P, i, _, _, _, hy⟩
    rw [hy]
    by_cases hW : ∃ a, a ∈ witnessSet h α P i
    · exact witnessSet_subset_gardenU h α P i
        (minByWellOrder_spec hR (witnessSet_subset_ambient h hα P i) hW).1
    · have hWe : witnessSet h α P i = ∅ :=
        (ZFSet.eq_empty _).2 (fun a ha => hW ⟨a, ha⟩)
      rw [hWe, minByWellOrder_empty]
      exact hempty
  · rw [dite_eq_right hne]
    exact hempty

theorem thetaOfWellOrder_satisfies_henkin1 (h : ∃ κ : Ordinal.{0}, TI κ) {R : ZFSet.{0}}
    (hR : IsStrictWellOrderOn R (gardenAmbientU h)) {α : Ordinal.{0}} (hα : α < eps0) :
    IsHenkin1Valid h α (thetaOfWellOrder h R α) := by
  have hαlt : α < leastTI h :=
    lt_trans hα (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))
  rw [isHenkin1Valid_iff_singleton h hαlt]
  refine ⟨fun x _ => thetaOfWellOrder_mem_gardenU h hR hα x, ?_⟩
  intro P j hP hfv ⟨x, hxU, hxE⟩
  rw [thetaOfWellOrder_spec h R α hP hfv]
  have hxW : x ∈ witnessSet h α P j := ZFSet.mem_sep.mpr ⟨hxU, hxE⟩
  have hmin := (minByWellOrder_spec hR (witnessSet_subset_ambient h hα P j) ⟨x, hxW⟩).1
  exact (ZFSet.mem_sep.mp hmin).2

theorem thetaOfWellOrder_validFamily (h : ∃ κ : Ordinal.{0}, TI κ) {R : ZFSet.{0}}
    (hR : IsStrictWellOrderOn R (gardenAmbientU h)) :
    IsHenkin1ValidFamily h (thetaOfWellOrder h R) :=
  fun _ hα => thetaOfWellOrder_satisfies_henkin1 h hR hα

/-- Exact extensionality bridge: the global well-order induces Chora's `origHenkinAt`. -/
theorem thetaOfWellOrder_global_eq_origHenkinAt (h : ∃ κ : Ordinal.{0}, TI κ)
    {α : Ordinal.{0}} (hα : α < eps0) (c : ZFSet.{0}) :
    thetaOfWellOrder h (globalWellOrderOn (gardenAmbientU h)) α c = origHenkinAt h α c := by
  have hsets : woHenkinWitnessVals h (globalWellOrderOn (gardenAmbientU h)) α c =
      origHenkinWitnessVals h α c := by
    ext y
    simp only [woHenkinWitnessVals, origHenkinWitnessVals, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, i, hP, hfv, hc, rfl⟩
      exact ⟨P, i, hP, hfv, hc,
        minByWellOrder_globalWellOrderOn_eq_zfChoice (witnessSet_subset_ambient h hα P i)⟩
    · rintro ⟨P, i, hP, hfv, hc, rfl⟩
      exact ⟨P, i, hP, hfv, hc,
        (minByWellOrder_globalWellOrderOn_eq_zfChoice (witnessSet_subset_ambient h hα P i)).symm⟩
  unfold thetaOfWellOrder origHenkinAt
  simp only [hsets]

theorem origHenkinAt_validFamily (h : ∃ κ : Ordinal.{0}, TI κ) :
    IsHenkin1ValidFamily h (origHenkinAt h) := by
  intro α hα
  have hEq : origHenkinAt h α = thetaOfWellOrder h (globalWellOrderOn (gardenAmbientU h)) α := by
    funext c
    exact (thetaOfWellOrder_global_eq_origHenkinAt h hα c).symm
  rw [hEq]
  exact thetaOfWellOrder_satisfies_henkin1 h
    (isStrictWellOrderOn_globalWellOrderOn (gardenAmbientU h)) hα

end Kether.Garden
