/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.OrigHenkin
public import Kether.Comparison.Garden.OrigCNFSyntax
public import Kether.Comparison.Garden.KnuthUp
public import Kether.Comparison.Garden.FOU10NoTheta
public import Mathlib.NumberTheory.Bertrand

/-!
# M0 Garden Targets and Principal Meta-Level Theorems (Theorems A, B, C1, D)

This module defines the five Garden/LNGN invariants over the inaccessible tower
`gardenU h α = V_{λ_α}` (`α < ε₀`):
- `GardenCanonical h` (`Θ`-free verbatim Japanese encoding)
- `OrigLNGN_Valid h` (universal `Henkin₁` semantic validity)
- `OrigLNGN_Inf h` (minimum over all valid `Henkin₁` families, fixed across 10 steps)
- `OrigLNGN_WOInf h` (minimum over all coherent strict well-orders of `V_K`, fixed across 10 steps)
- `OrigLNGN h` (Chora's reference global-well-order single-model value)

and proves:
- **Theorem A**: `literal_multivar_henkin_inconsistent` (from `OrigEval`)
- **Theorem B**: `exists_wo_henkin1_exceeding_any_bound` and
  `exists_henkin1_family_exceeding_any_bound` with explicit 10-step fixed-budget persistence
- **Theorem C (Part 1)**: `henkin1_recovers_sentence_truth` via `Q_σ`
- **Theorem D**: `garden_five_term_chain` (`C ≤ V ≤ I ≤ WOInf ≤ O`)
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section

namespace Kether.Garden

attribute [local instance] Classical.propDecidable

/-! ## Helper lemmas on layer addresses and natural membership -/

theorem origCnf_lt_eps0 (i : ℕ) : (origCnf i).val.toOrdinal < eps0 :=
  cnf_toOrdinal_lt_eps0 (origCnf i)

theorem origCnf_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ) :
    (origCnf i).val.toOrdinal < leastTI h :=
  lt_trans (origCnf_lt_eps0 i) (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))

theorem empty_mem_gardenU (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) : (∅ : ZFSet.{0}) ∈ gardenU h α :=
  Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h α hα)

theorem vnNat_mem_gardenU (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) (m : ℕ) : vnNat.{0} m ∈ gardenU h α := by
  rw [gardenU, ZFSet.mem_vonNeumann, rank_vnNat]
  exact lt_trans (Ordinal.natCast_lt_omega0 m)
    (Grothendieck.omega0_lt_of_card_inaccessible (inaccOrd_card_isInaccessible_all h α hα))

theorem gardenU_isTransitive (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0}) :
    (gardenU h α).IsTransitive :=
  ZFSet.isTransitive_vonNeumann (inaccOrd h α)

/-! ## Parameterized definability, candidates, step sum, and 10-step LNGN -/

/-- Universal-closure definability of `m` by `P` at level `i` under family `Θ_fam`. -/
def OrigDefIn_With (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) (i : ℕ) (P : OrigFormula) (m : ℕ) : Prop :=
  let α := (origCnf i).val.toOrdinal
  let U := gardenU h α
  (∀ env : ℕ → ZFSet.{0}, (∀ k, env k ∈ U) →
    ∃! a : ZFSet.{0}, a ∈ U ∧
      OrigEvalWith U (gardenUFnAt h α) (Θ_fam α) P (Function.update env 0 a)) ∧
  (∀ env : ℕ → ZFSet.{0}, (∀ k, env k ∈ U) →
    OrigEvalWith U (gardenUFnAt h α) (Θ_fam α) P (Function.update env 0 (vnNat.{0} m)))

/-- Equivalent single-biconditional characterization of `OrigDefIn_With` (`LEVEL4_SPEC §1.3`). -/
theorem origDefIn_With_iff (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) (i : ℕ) (P : OrigFormula) (m : ℕ) :
    OrigDefIn_With h Θ_fam i P m ↔
      ∀ env : ℕ → ZFSet.{0}, (∀ k, env k ∈ gardenU h (origCnf i).val.toOrdinal) →
        ∀ a ∈ gardenU h (origCnf i).val.toOrdinal,
          OrigEvalWith (gardenU h (origCnf i).val.toOrdinal)
            (gardenUFnAt h (origCnf i).val.toOrdinal)
            (Θ_fam (origCnf i).val.toOrdinal) P (Function.update env 0 a) ↔ a = vnNat.{0} m := by
  let α := (origCnf i).val.toOrdinal
  have hα : α < leastTI h := origCnf_lt_leastTI h i
  have hmU : vnNat.{0} m ∈ gardenU h α := vnNat_mem_gardenU h hα m
  constructor
  · rintro ⟨huniq, hsat⟩ env henv a ha
    constructor
    · intro hEa
      rcases huniq env henv with ⟨b, _, hbu⟩
      have hab := hbu a ⟨ha, hEa⟩
      have hmb := hbu (vnNat.{0} m) ⟨hmU, hsat env henv⟩
      exact hab.trans hmb.symm
    · rintro rfl
      exact hsat env henv
  · intro hall
    refine ⟨fun env henv => ⟨vnNat.{0} m, ⟨hmU, (hall env henv _ hmU).2 rfl⟩,
      fun a ⟨ha, hEa⟩ => (hall env henv a ha).1 hEa⟩,
      fun env henv => (hall env henv _ hmU).2 rfl⟩

theorem origDefIn_With_unique (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) (i : ℕ) (P : OrigFormula) :
    Set.Subsingleton { m : ℕ | OrigDefIn_With h Θ_fam i P m } := by
  intro m₁ hm₁ m₂ hm₂
  let α := (origCnf i).val.toOrdinal
  have hα : α < leastTI h := origCnf_lt_leastTI h i
  have h0 : (∅ : ZFSet.{0}) ∈ gardenU h α := empty_mem_gardenU h hα
  have h1 := (origDefIn_With_iff h Θ_fam i P m₁).1 hm₁ (fun _ => ∅) (fun _ => h0)
  have h2 := (origDefIn_With_iff h Θ_fam i P m₂).1 hm₂ (fun _ => ∅) (fun _ => h0)
  have hE : OrigEvalWith (gardenU h α) (gardenUFnAt h α) (Θ_fam α) P
      (Function.update (fun _ => ∅) 0 (vnNat.{0} m₁)) :=
    (h1 _ (vnNat_mem_gardenU h hα m₁)).2 rfl
  exact vnNat_injective ((h2 _ (vnNat_mem_gardenU h hα m₁)).1 hE)

theorem origDefIn_With_congr_layer (h : ∃ κ : Ordinal.{0}, TI κ)
    {Θ₁ Θ₂ : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}} {i : ℕ}
    (heq : Θ₁ (origCnf i).val.toOrdinal = Θ₂ (origCnf i).val.toOrdinal)
    (P : OrigFormula) (m : ℕ) :
    OrigDefIn_With h Θ₁ i P m ↔ OrigDefIn_With h Θ₂ i P m := by
  simp only [OrigDefIn_With, heq]

/-- Candidate set under `Θ_fam` at budget `n` (distinct outputs `m`). -/
def OrigCandidates_With (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) (n : ℕ) : Set ℕ :=
  { m | ∃ i < n, ∃ P : OrigFormula, origMetaCode P < n ∧ OrigDefIn_With h Θ_fam i P m }

theorem finite_origCandidates_With (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) (n : ℕ) :
    (OrigCandidates_With h Θ_fam n).Finite := by
  have hI : ({ i : ℕ | i < n } : Set ℕ).Finite := Set.finite_lt_nat n
  have hF : ({ P : OrigFormula | origMetaCode P < n } : Set OrigFormula).Finite :=
    finite_origFormulas_metaCode_lt n
  have hU : (⋃ i ∈ ({ i : ℕ | i < n } : Set ℕ),
      ⋃ P ∈ ({ P : OrigFormula | origMetaCode P < n } : Set OrigFormula),
        { m : ℕ | OrigDefIn_With h Θ_fam i P m }).Finite :=
    hI.biUnion (fun i _ =>
      hF.biUnion (fun P _ => Set.Subsingleton.finite (origDefIn_With_unique h Θ_fam i P)))
  refine hU.subset ?_
  intro m hm
  rcases hm with ⟨i, hi, P, hP, hdef⟩
  simp only [Set.mem_iUnion]
  exact ⟨i, hi, P, hP, hdef⟩

/-- Exact distinct-output step sum `F_{Θ_fam}(n)` (`LEVEL4_SPEC §1.3`, JP original L173). -/
noncomputable def OrigStepSum_With (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) (n : ℕ) : ℕ :=
  (finite_origCandidates_With h Θ_fam n).toFinset.sum id

/-- Ten-step LNGN value under a fixed ordinal-indexed family `Θ_fam`. -/
noncomputable def OrigLNGN_With (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) : ℕ :=
  (OrigStepSum_With h Θ_fam)^[10] hyper10

theorem mem_origCandidates_With_le_stepSum (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) (n : ℕ) {m : ℕ}
    (hm : m ∈ OrigCandidates_With h Θ_fam n) : m ≤ OrigStepSum_With h Θ_fam n := by
  have hmem : m ∈ (finite_origCandidates_With h Θ_fam n).toFinset :=
    (Set.Finite.mem_toFinset (finite_origCandidates_With h Θ_fam n)).2 hm
  unfold OrigStepSum_With
  exact Finset.single_le_sum (fun x _ => Nat.zero_le x) hmem

theorem origStepSum_With_mono (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) : Monotone (OrigStepSum_With h Θ_fam) := by
  intro n m hnm
  have hsub : OrigCandidates_With h Θ_fam n ⊆ OrigCandidates_With h Θ_fam m := by
    intro x ⟨i, hi, P, hP, hdef⟩
    exact ⟨i, lt_of_lt_of_le hi hnm, P, lt_of_lt_of_le hP hnm, hdef⟩
  have hfin : (finite_origCandidates_With h Θ_fam n).toFinset ⊆
      (finite_origCandidates_With h Θ_fam m).toFinset :=
    Set.Finite.toFinset_subset_toFinset.2 hsub
  unfold OrigStepSum_With
  exact Finset.sum_le_sum_of_subset_of_nonneg hfin (fun _ _ _ => Nat.zero_le _)

theorem origLNGN_With_congr (h : ∃ κ : Ordinal.{0}, TI κ)
    {Θ₁ Θ₂ : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}}
    (heq : ∀ α < eps0, Θ₁ α = Θ₂ α) :
    OrigLNGN_With h Θ₁ = OrigLNGN_With h Θ₂ := by
  have hstep : OrigStepSum_With h Θ₁ = OrigStepSum_With h Θ₂ := by
    funext n
    have hc : OrigCandidates_With h Θ₁ n = OrigCandidates_With h Θ₂ n := by
      ext m
      simp only [OrigCandidates_With, Set.mem_ofPred_eq]
      exact exists_congr fun i => and_congr_right fun _ =>
        exists_congr fun P => and_congr_right fun _ =>
          origDefIn_With_congr_layer h (heq _ (origCnf_lt_eps0 i)) P m
    unfold OrigStepSum_With
    congr 1
    ext m
    simp only [Set.Finite.mem_toFinset, hc]
  unfold OrigLNGN_With
  rw [hstep]

/-! ## The Five Garden/LNGN Invariants (`LEVEL4_SPEC §2`) -/

/-- Track 2 (`Garden-Canonical`): `Θ`-free verbatim Japanese definability. -/
def GardenCanonicalDefIn (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ) (P : OrigFormula) (m : ℕ) : Prop :=
  hasTheta P = false ∧ OrigDefIn_With h (fun _ _ => ∅) i P m

theorem gardenCanonicalDefIn_unique (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ) (P : OrigFormula) :
    Set.Subsingleton { m : ℕ | GardenCanonicalDefIn h i P m } := by
  intro m₁ hm₁ m₂ hm₂
  exact origDefIn_With_unique h (fun _ _ => ∅) i P hm₁.2 hm₂.2

def GardenCanonicalCandidates (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) : Set ℕ :=
  { m | ∃ i < n, ∃ P : OrigFormula, origMetaCode P < n ∧ GardenCanonicalDefIn h i P m }

theorem finite_gardenCanonicalCandidates (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) :
    (GardenCanonicalCandidates h n).Finite := by
  refine (finite_origCandidates_With h (fun _ _ => ∅) n).subset ?_
  intro m ⟨i, hi, P, hP, _, hdef⟩
  exact ⟨i, hi, P, hP, hdef⟩

noncomputable def GardenCanonicalStepSum (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) : ℕ :=
  (finite_gardenCanonicalCandidates h n).toFinset.sum id

/-- Track 2 flagship value `GardenCanonical h`. -/
noncomputable def GardenCanonical (h : ∃ κ : Ordinal.{0}, TI κ) : ℕ :=
  (GardenCanonicalStepSum h)^[10] hyper10

/-- Track 3a (`OrigLNGN_Valid`): uniform definability across ALL weak `Henkin₁` completions. -/
def OrigDefIn_Valid (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ) (P : OrigFormula) (m : ℕ) : Prop :=
  ∀ Θ : ZFSet.{0} → ZFSet.{0},
    IsHenkin1Valid h (origCnf i).val.toOrdinal Θ →
    OrigDefIn_With h (fun _ => Θ) i P m

theorem origDefIn_Valid_unique (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ) (P : OrigFormula) :
    Set.Subsingleton { m : ℕ | OrigDefIn_Valid h i P m } := by
  intro m₁ hm₁ m₂ hm₂
  have hvalid : IsHenkin1Valid h (origCnf i).val.toOrdinal
      (origHenkinAt h (origCnf i).val.toOrdinal) :=
    origHenkinAt_validFamily h _ (origCnf_lt_eps0 i)
  exact origDefIn_With_unique h (fun _ => origHenkinAt h (origCnf i).val.toOrdinal) i P
    (hm₁ _ hvalid) (hm₂ _ hvalid)

def OrigValidCandidates (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) : Set ℕ :=
  { m | ∃ i < n, ∃ P : OrigFormula, origMetaCode P < n ∧ OrigDefIn_Valid h i P m }

theorem finite_origValidCandidates (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) :
    (OrigValidCandidates h n).Finite := by
  refine (finite_origCandidates_With h (origHenkinAt h) n).subset ?_
  intro m ⟨i, hi, P, hP, hval⟩
  have h1 := hval (origHenkinAt h (origCnf i).val.toOrdinal)
    (origHenkinAt_validFamily h _ (origCnf_lt_eps0 i))
  exact ⟨i, hi, P, hP, (origDefIn_With_congr_layer h rfl P m).1 h1⟩

noncomputable def OrigValidStepSum (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) : ℕ :=
  (finite_origValidCandidates h n).toFinset.sum id

/-- Track 3a flagship value `OrigLNGN_Valid h`. -/
noncomputable def OrigLNGN_Valid (h : ∃ κ : Ordinal.{0}, TI κ) : ℕ :=
  (OrigValidStepSum h)^[10] hyper10

/-- The nonempty set of 10-step values over all weak `Henkin₁`-valid families. -/
def origLNGNInfSet (h : ∃ κ : Ordinal.{0}, TI κ) : Set ℕ :=
  { v : ℕ | ∃ Θ_fam, IsHenkin1ValidFamily h Θ_fam ∧ v = OrigLNGN_With h Θ_fam }

theorem origLNGNInfSet_nonempty (h : ∃ κ : Ordinal.{0}, TI κ) :
    (origLNGNInfSet h).Nonempty :=
  ⟨OrigLNGN_With h (origHenkinAt h), origHenkinAt h, origHenkinAt_validFamily h, rfl⟩

/-- Track 3b flagship value `OrigLNGN_Inf h` (minimum over fixed valid families). -/
noncomputable def OrigLNGN_Inf (h : ∃ κ : Ordinal.{0}, TI κ) : ℕ :=
  WellFounded.min Nat.lt_wfRel.wf (origLNGNInfSet h) (origLNGNInfSet_nonempty h)

/-- The nonempty set of 10-step values over all coherent strict well-orders of `V_K`. -/
def origLNGNWOInfSet (h : ∃ κ : Ordinal.{0}, TI κ) : Set ℕ :=
  { v : ℕ | ∃ R : ZFSet.{0},
      IsStrictWellOrderOn R (gardenAmbientU h) ∧ v = OrigLNGN_With h (thetaOfWellOrder h R) }

theorem origLNGNWOInfSet_nonempty (h : ∃ κ : Ordinal.{0}, TI κ) :
    (origLNGNWOInfSet h).Nonempty :=
  ⟨OrigLNGN_With h (thetaOfWellOrder h (globalWellOrderOn (gardenAmbientU h))),
    globalWellOrderOn (gardenAmbientU h),
    isStrictWellOrderOn_globalWellOrderOn (gardenAmbientU h), rfl⟩

/-- Track 3c flagship value `OrigLNGN_WOInf h` (Astra §2.1 coherent well-order minimum). -/
noncomputable def OrigLNGN_WOInf (h : ∃ κ : Ordinal.{0}, TI κ) : ℕ :=
  WellFounded.min Nat.lt_wfRel.wf (origLNGNWOInfSet h) (origLNGNWOInfSet_nonempty h)

/-- Chora's reference fixed-model value `OrigLNGN h`. -/
noncomputable def OrigLNGN (h : ∃ κ : Ordinal.{0}, TI κ) : ℕ :=
  OrigLNGN_With h (origHenkinAt h)

/-! ## Theorem D: Five-Term Interpretation Hierarchy (`C ≤ V ≤ I ≤ WOInf ≤ O`) -/

private theorem iterate_le_of_le_mono {f g : ℕ → ℕ}
    (hle : ∀ n, f n ≤ g n) (hg : Monotone g) (k s : ℕ) :
    f^[k] s ≤ g^[k] s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact le_trans (hle _) (hg ih)

theorem origValidStepSum_mono (h : ∃ κ : Ordinal.{0}, TI κ) :
    Monotone (OrigValidStepSum h) := by
  intro n m hnm
  have hsub : OrigValidCandidates h n ⊆ OrigValidCandidates h m := by
    intro x ⟨i, hi, P, hP, hdef⟩
    exact ⟨i, lt_of_lt_of_le hi hnm, P, lt_of_lt_of_le hP hnm, hdef⟩
  have hfin : (finite_origValidCandidates h n).toFinset ⊆
      (finite_origValidCandidates h m).toFinset :=
    Set.Finite.toFinset_subset_toFinset.2 hsub
  unfold OrigValidStepSum
  exact Finset.sum_le_sum_of_subset_of_nonneg hfin (fun _ _ _ => Nat.zero_le _)

theorem gardenCanonicalStepSum_le_valid (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) :
    GardenCanonicalStepSum h n ≤ OrigValidStepSum h n := by
  have hsub : GardenCanonicalCandidates h n ⊆ OrigValidCandidates h n := by
    intro m ⟨i, hi, P, hP, hnoT, hdef⟩
    refine ⟨i, hi, P, hP, fun Θ _ => ?_⟩
    rw [origDefIn_With_iff] at hdef ⊢
    intro env henv a ha
    rw [origEvalWith_thetaFree_independent _ _ P Θ (fun _ => ∅) _ hnoT]
    exact hdef env henv a ha
  have hfin : (finite_gardenCanonicalCandidates h n).toFinset ⊆
      (finite_origValidCandidates h n).toFinset :=
    Set.Finite.toFinset_subset_toFinset.2 hsub
  unfold GardenCanonicalStepSum OrigValidStepSum
  exact Finset.sum_le_sum_of_subset_of_nonneg hfin (fun _ _ _ => Nat.zero_le _)

theorem origValidStepSum_le_with (h : ∃ κ : Ordinal.{0}, TI κ)
    {Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}} (hfam : IsHenkin1ValidFamily h Θ_fam) (n : ℕ) :
    OrigValidStepSum h n ≤ OrigStepSum_With h Θ_fam n := by
  have hsub : OrigValidCandidates h n ⊆ OrigCandidates_With h Θ_fam n := by
    intro m ⟨i, hi, P, hP, hval⟩
    exact ⟨i, hi, P, hP, (origDefIn_With_congr_layer h rfl P m).1
      (hval (Θ_fam (origCnf i).val.toOrdinal) (hfam _ (origCnf_lt_eps0 i)))⟩
  have hfin : (finite_origValidCandidates h n).toFinset ⊆
      (finite_origCandidates_With h Θ_fam n).toFinset :=
    Set.Finite.toFinset_subset_toFinset.2 hsub
  unfold OrigValidStepSum OrigStepSum_With
  exact Finset.sum_le_sum_of_subset_of_nonneg hfin (fun _ _ _ => Nat.zero_le _)

theorem gardenCanonical_le_origLNGN_Valid (h : ∃ κ : Ordinal.{0}, TI κ) :
    GardenCanonical h ≤ OrigLNGN_Valid h :=
  iterate_le_of_le_mono (gardenCanonicalStepSum_le_valid h) (origValidStepSum_mono h) 10 hyper10

theorem origLNGN_Valid_le_with (h : ∃ κ : Ordinal.{0}, TI κ)
    {Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}} (hfam : IsHenkin1ValidFamily h Θ_fam) :
    OrigLNGN_Valid h ≤ OrigLNGN_With h Θ_fam :=
  iterate_le_of_le_mono (origValidStepSum_le_with h hfam) (origStepSum_With_mono h Θ_fam) 10 hyper10

theorem origLNGN_Valid_le_origLNGN_Inf (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigLNGN_Valid h ≤ OrigLNGN_Inf h := by
  have hmem := WellFounded.min_mem Nat.lt_wfRel.wf (origLNGNInfSet h) (origLNGNInfSet_nonempty h)
  rcases hmem with ⟨Θ_fam, hfam, hv⟩
  unfold OrigLNGN_Inf
  rw [hv]
  exact origLNGN_Valid_le_with h hfam

theorem origLNGN_Inf_le_of_valid (h : ∃ κ : Ordinal.{0}, TI κ)
    {Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}} (hfam : IsHenkin1ValidFamily h Θ_fam) :
    OrigLNGN_Inf h ≤ OrigLNGN_With h Θ_fam := by
  have hmem : OrigLNGN_With h Θ_fam ∈ origLNGNInfSet h := ⟨Θ_fam, hfam, rfl⟩
  exact Nat.le_of_not_lt (WellFounded.not_lt_min Nat.lt_wfRel.wf (s := origLNGNInfSet h) hmem)

theorem origLNGN_Inf_le_origLNGN_WOInf (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigLNGN_Inf h ≤ OrigLNGN_WOInf h := by
  have hmem := WellFounded.min_mem Nat.lt_wfRel.wf (origLNGNWOInfSet h) (origLNGNWOInfSet_nonempty h)
  rcases hmem with ⟨R, hR, hv⟩
  unfold OrigLNGN_WOInf
  rw [hv]
  exact origLNGN_Inf_le_of_valid h (thetaOfWellOrder_validFamily h hR)

theorem origLNGN_WOInf_le_of_wo (h : ∃ κ : Ordinal.{0}, TI κ)
    {R : ZFSet.{0}} (hR : IsStrictWellOrderOn R (gardenAmbientU h)) :
    OrigLNGN_WOInf h ≤ OrigLNGN_With h (thetaOfWellOrder h R) := by
  have hmem : OrigLNGN_With h (thetaOfWellOrder h R) ∈ origLNGNWOInfSet h := ⟨R, hR, rfl⟩
  exact Nat.le_of_not_lt (WellFounded.not_lt_min Nat.lt_wfRel.wf (s := origLNGNWOInfSet h) hmem)

theorem origLNGN_WOInf_le_origLNGN (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigLNGN_WOInf h ≤ OrigLNGN h := by
  have hle := origLNGN_WOInf_le_of_wo h (isStrictWellOrderOn_globalWellOrderOn (gardenAmbientU h))
  have heq : OrigLNGN_With h (thetaOfWellOrder h (globalWellOrderOn (gardenAmbientU h))) =
      OrigLNGN h := by
    apply origLNGN_With_congr h
    intro α hα
    funext c
    exact thetaOfWellOrder_global_eq_origHenkinAt h hα c
  rwa [heq] at hle

/-- **Theorem D (`LEVEL4_SPEC §3`)**: Complete five-term interpretation hierarchy. -/
theorem garden_five_term_chain (h : ∃ κ : Ordinal.{0}, TI κ) :
    GardenCanonical h ≤ OrigLNGN_Valid h ∧
    OrigLNGN_Valid h ≤ OrigLNGN_Inf h ∧
    OrigLNGN_Inf h ≤ OrigLNGN_WOInf h ∧
    OrigLNGN_WOInf h ≤ OrigLNGN h :=
  ⟨gardenCanonical_le_origLNGN_Valid h,
   origLNGN_Valid_le_origLNGN_Inf h,
   origLNGN_Inf_le_origLNGN_WOInf h,
   origLNGN_WOInf_le_origLNGN h⟩

/-- Witness existence for `OrigLNGN_WOInf h`: realized by an actual coherent well-order `R`. -/
theorem exists_wo_realizing_origLNGN_WOInf (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∃ R : ZFSet.{0}, IsStrictWellOrderOn R (gardenAmbientU h) ∧
      OrigLNGN_With h (thetaOfWellOrder h R) = OrigLNGN_WOInf h := by
  have hmem := WellFounded.min_mem Nat.lt_wfRel.wf (origLNGNWOInfSet h) (origLNGNWOInfSet_nonempty h)
  rcases hmem with ⟨R, hR, hv⟩
  exact ⟨R, hR, hv.symm⟩

/-! ## Theorem C (Part 1): Interpretation-Independent Truth Recovery (`Q_σ`) -/

/-- `x₀ = {∅} = vnNat 1` (free variable `0` only, no `Θ`). -/
def origEqOne0 : OrigFormula :=
  origForall 1 (origIff (.mem (.var 1) (.var 0)) (origEmptyVar 1 2))

theorem origEqOne0_hasTheta : hasTheta origEqOne0 = false := by
  simp [origEqOne0, origForall, origIff, origAnd, origEmptyVar, hasTheta, hasThetaTerm]

theorem origEqOne0_freeVars : freeVars origEqOne0 = ({0} : Finset ℕ) := by
  decide

theorem origEvalWith_origEqOne0 {U : ZFSet.{0}} (hU : U.IsTransitive)
    (h0 : (∅ : ZFSet.{0}) ∈ U) (uFn tFn : ZFSet.{0} → ZFSet.{0})
    (env : ℕ → ZFSet.{0}) (he0 : env 0 ∈ U) :
    OrigEvalWith U uFn tFn origEqOne0 env ↔ env 0 = vnNat.{0} 1 := by
  unfold origEqOne0
  rw [origEvalWith_origForall]
  have h1 : vnNat.{0} 1 = ({∅} : ZFSet.{0}) := by
    rw [vnNat_succ, vnNat_zero]
    ext z
    simp
  rw [h1]
  constructor
  · intro hall
    apply ZFSet.ext
    intro y
    by_cases hy : y ∈ U
    · have hyE := hall y hy
      rw [origEvalWith_origIff] at hyE
      have he1 : OrigEvalWith U uFn tFn (origEmptyVar 1 2) (Function.update env 1 y) ↔ y = ∅ := by
        simpa using origEvalWith_origEmptyVar_eq U uFn tFn (Function.update env 1 y) 1 2
          hU (by simpa using hy) (by decide)
      rw [he1] at hyE
      have hmem : OrigEvalWith U uFn tFn (.mem (.var 1) (.var 0))
          (Function.update env 1 y) ↔ y ∈ env 0 := by
        simp [OrigEvalWith, OrigEvalTerm]
      rw [hmem] at hyE
      simpa [ZFSet.mem_singleton] using hyE
    · have hnot1 : y ∉ env 0 := fun hmem => hy (hU.subset_of_mem he0 hmem)
      have hnot2 : y ∉ ({∅} : ZFSet.{0}) := by
        rw [ZFSet.mem_singleton]
        rintro rfl
        exact hy h0
      exact iff_of_false hnot1 hnot2
  · intro heq y hy
    rw [origEvalWith_origIff]
    have he1 : OrigEvalWith U uFn tFn (origEmptyVar 1 2) (Function.update env 1 y) ↔ y = ∅ := by
      simpa using origEvalWith_origEmptyVar_eq U uFn tFn (Function.update env 1 y) 1 2
        hU (by simpa using hy) (by decide)
    rw [he1]
    simp [OrigEvalWith, OrigEvalTerm, heq, ZFSet.mem_singleton]

/-- Astra's truth-recovery formula `Q_σ(x₀) ≡ (x₀ = 1 ∧ σ) ∨ (x₀ = 0 ∧ ¬σ)`. -/
def origTruthProbe (σ : OrigFormula) : OrigFormula :=
  origOr (origAnd origEqOne0 σ) (origAnd (origEmptyVar 0 1) (.neg σ))

theorem origTruthProbe_hasTheta {σ : OrigFormula} (hσ : hasTheta σ = false) :
    hasTheta (origTruthProbe σ) = false := by
  simp [origTruthProbe, origOr, origAnd, origEqOne0_hasTheta, hasTheta,
    origEmptyVar, origForall, hasThetaTerm, hσ]

theorem origTruthProbe_freeVars {σ : OrigFormula} (hclosed : freeVars σ = ∅) :
    freeVars (origTruthProbe σ) = ({0} : Finset ℕ) := by
  simp [origTruthProbe, origOr, origAnd, freeVars, origEqOne0_freeVars,
    freeVars_origEmptyVar, hclosed]

/-- **Theorem C (Part 1, `LEVEL4_SPEC §3`)**: Every valid `Henkin₁` selector recovers the
truth value of every `Θ`-free sentence `σ` deterministically via `origTruthProbe σ`. -/
theorem henkin1_recovers_sentence_truth (h : ∃ κ : Ordinal.{0}, TI κ)
    {α : Ordinal.{0}} (hα : α < leastTI h)
    {σ : OrigFormula} (hnoT : hasTheta σ = false) (hclosed : freeVars σ = ∅)
    {Θ : ZFSet.{0} → ZFSet.{0}} (hΘ : IsHenkin1Valid h α Θ) :
    Θ (vnNat.{0} (origMetaCode (origTruthProbe σ))) = vnNat.{0} 1 ↔
      OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) σ (fun _ => ∅) := by
  have hU : (gardenU h α).IsTransitive := gardenU_isTransitive h α
  have h0 : (∅ : ZFSet.{0}) ∈ gardenU h α := empty_mem_gardenU h hα
  have h1U : vnNat.{0} 1 ∈ gardenU h α := vnNat_mem_gardenU h hα 1
  have h0U : vnNat.{0} 0 ∈ gardenU h α := vnNat_mem_gardenU h hα 0
  have hcU : vnNat.{0} (origMetaCode (origTruthProbe σ)) ∈ gardenU h α :=
    vnNat_mem_gardenU h hα _
  have hΘU : Θ (vnNat.{0} (origMetaCode (origTruthProbe σ))) ∈ gardenU h α := hΘ.1 _ hcU
  have hprobe_eval : ∀ x ∈ gardenU h α,
      OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) (origTruthProbe σ) (fun _ => x) ↔
        (x = vnNat.{0} 1 ∧
          OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) σ (fun _ => ∅)) ∨
        (x = vnNat.{0} 0 ∧
          ¬ OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) σ (fun _ => ∅)) := by
    intro x hx
    unfold origTruthProbe
    rw [origEvalWith_origOr, origEvalWith_origAnd, origEvalWith_origAnd]
    have hEq1 := origEvalWith_origEqOne0 hU h0 (gardenUFnAt h α) (fun _ => ∅) (fun _ => x) hx
    have hEq0 : OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅)
        (origEmptyVar 0 1) (fun _ => x) ↔ x = vnNat.{0} 0 := by
      rw [vnNat_zero]
      exact origEvalWith_origEmptyVar_eq (gardenU h α) (gardenUFnAt h α) (fun _ => ∅)
        (fun _ => x) 0 1 hU hx (by decide)
    have hσx := origEvalWith_closed_independent (gardenU h α) (gardenUFnAt h α) (fun _ => ∅)
      σ (fun _ => x) (fun _ => ∅) hclosed
    simp only [OrigEvalWith, hEq1, hEq0, hσx]
  have hex : ∃ x ∈ gardenU h α,
      OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) (origTruthProbe σ) (fun _ => x) := by
    by_cases hσ : OrigEvalWith (gardenU h α) (gardenUFnAt h α) (fun _ => ∅) σ (fun _ => ∅)
    · exact ⟨vnNat.{0} 1, h1U, (hprobe_eval _ h1U).2 (Or.inl ⟨rfl, hσ⟩)⟩
    · exact ⟨vnNat.{0} 0, h0U, (hprobe_eval _ h0U).2 (Or.inr ⟨rfl, hσ⟩)⟩
  have hchosen := hΘ.2 (origTruthProbe σ) 0 (origTruthProbe_hasTheta hnoT)
    (by rw [origTruthProbe_freeVars hclosed]) hex
  have hcase := (hprobe_eval _ hΘU).1 hchosen
  constructor
  · intro heq1
    rcases hcase with ⟨_, hσ⟩ | ⟨heq0, _⟩
    · exact hσ
    · exfalso
      have h10 : (1 : ℕ) = 0 := vnNat_injective (heq1.symm.trans heq0)
      omega
  · intro hσ
    rcases hcase with ⟨heq1, _⟩ | ⟨_, hnσ⟩
    · exact heq1
    · exact (hnσ hσ).elim

/-! ## Theorem B: Coherent Well-Order & Weak-Family Unboundedness with 10-Step Persistence -/

/-- Non-empty set witness formula `P₁(x₀) ≡ ∃ x₁ (x₁ ∈ x₀)` (`hasTheta = false`, `freeVars = {0}`). -/
def origNonempty0 : OrigFormula := .ex 1 (.mem (.var 1) (.var 0))

theorem origNonempty0_hasTheta : hasTheta origNonempty0 = false := by
  simp [origNonempty0, hasTheta, hasThetaTerm]

theorem origNonempty0_freeVars : freeVars origNonempty0 = ({0} : Finset ℕ) := by
  decide

theorem origNonempty0_witness_pos (h : ∃ κ : Ordinal.{0}, TI κ) {M : ℕ} (hM : 1 ≤ M) :
    vnNat.{0} M ∈ witnessSet h 0 origNonempty0 0 := by
  have h0lt : (0 : Ordinal.{0}) < leastTI h := leastTI_pos h
  refine ZFSet.mem_sep.mpr ⟨vnNat_mem_gardenU h h0lt M, ?_⟩
  refine ⟨vnNat.{0} 0, vnNat_mem_gardenU h h0lt 0, ?_⟩
  simp only [OrigEvalWith, OrigEvalTerm, Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
  exact (vnNat_mem_iff 0 M).2 (by omega)

/-- Fixed-variable unary numeral formula in `OrigFormula` (`x_0 = vnNat k`, using vars `0..4`). -/
def origSuccStep01 : OrigFormula :=
  origForall 2 (origIff (.mem (.var 2) (.var 0))
    (origOr (.mem (.var 2) (.var 1)) (origEqVar 2 1 3)))

def origNat0 : ℕ → OrigFormula
  | 0 => origEmptyVar 0 1
  | k + 1 => .ex 1 (origAnd (origSuccStep01) (.ex 0 (origAnd (origEqVar 0 1 2) (origNat0 k))))

private theorem origSuccStep01_eval {U : ZFSet.{0}} (hU : U.IsTransitive)
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0})
    (he0 : env 0 ∈ U) (he1 : env 1 ∈ U) :
    OrigEvalWith U uFn tFn origSuccStep01 env ↔ env 0 = insert (env 1) (env 1) := by
  unfold origSuccStep01
  rw [origEvalWith_origForall]
  constructor
  · intro hall
    apply ZFSet.ext
    intro w
    by_cases hw : w ∈ U
    · have hE := hall w hw
      rw [origEvalWith_origIff, origEvalWith_origOr] at hE
      have heq : OrigEvalWith U uFn tFn (origEqVar 2 1 3) (Function.update env 2 w) ↔ w = env 1 := by
        have h := origEvalWith_origEqVar_eq U uFn tFn (Function.update env 2 w) 2 1 3 hU
          (by simpa [Function.update_self] using hw)
          (by simpa [Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] using he1)
          (by decide) (by decide)
        simpa [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] using h
      rw [heq] at hE
      simp only [OrigEvalWith, OrigEvalTerm, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at hE
      rw [ZFSet.mem_insert_iff, or_comm]
      exact hE
    · have hnot0 : w ∉ env 0 := fun hm => hw (hU.subset_of_mem he0 hm)
      have hnot1 : w ∉ insert (env 1) (env 1) := by
        rw [ZFSet.mem_insert_iff]
        rintro (rfl | hm)
        · exact hw he1
        · exact hw (hU.subset_of_mem he1 hm)
      exact iff_of_false hnot0 hnot1
  · intro hins w hw
    rw [origEvalWith_origIff, origEvalWith_origOr]
    have heq : OrigEvalWith U uFn tFn (origEqVar 2 1 3) (Function.update env 2 w) ↔ w = env 1 := by
      have h := origEvalWith_origEqVar_eq U uFn tFn (Function.update env 2 w) 2 1 3 hU
        (by simpa [Function.update_self] using hw)
        (by simpa [Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] using he1)
        (by decide) (by decide)
      simpa [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] using h
    rw [heq]
    simp only [OrigEvalWith, OrigEvalTerm, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), hins,
      ZFSet.mem_insert_iff, or_comm]

private theorem zfset_insert_self_eq (x : ZFSet.{0}) : insert x x = x ∪ {x} := by
  apply ZFSet.ext
  intro w
  simp [ZFSet.mem_insert_iff, ZFSet.mem_union, ZFSet.mem_singleton, or_comm]

private theorem origNat0_eval {U : ZFSet.{0}} (hU : U.IsTransitive)
    (hvn : ∀ k : ℕ, vnNat.{0} k ∈ U) (uFn tFn : ZFSet.{0} → ZFSet.{0}) :
    ∀ (k : ℕ) (env : ℕ → ZFSet.{0}), env 0 ∈ U →
      (OrigEvalWith U uFn tFn (origNat0 k) env ↔ env 0 = vnNat.{0} k) := by
  intro k
  induction k with
  | zero =>
      intro env he0
      rw [origNat0, vnNat_zero]
      exact origEvalWith_origEmptyVar_eq U uFn tFn env 0 1 hU he0 (by decide)
  | succ k ih =>
      intro env he0
      simp only [origNat0, OrigEvalWith, origEvalWith_origAnd]
      constructor
      · rintro ⟨y, hyU, hsucc, z, hzU, heqz, hnatk⟩
        have hs := (origSuccStep01_eval hU uFn tFn (Function.update env 1 y)
          (by simpa [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] using he0)
          (by simpa [Function.update_self] using hyU)).1 hsucc
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at hs
        have hze : z = y := by
          have h := (origEvalWith_origEqVar_eq U uFn tFn
            (Function.update (Function.update env 1 y) 0 z) 0 1 2 hU
            (by simpa [Function.update_self] using hzU)
            (by simpa [Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), Function.update_self] using hyU)
            (by decide) (by decide)).1 heqz
          simpa [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)] using h
        have hzk : z = vnNat.{0} k := by
          have h := (ih (Function.update (Function.update env 1 y) 0 z)
            (by simpa [Function.update_self] using hzU)).1 hnatk
          simpa [Function.update_self] using h
        rw [hs, ← hze, hzk, vnNat_succ, zfset_insert_self_eq]
      · intro heq
        refine ⟨vnNat.{0} k, hvn k, ?_, vnNat.{0} k, hvn k, ?_, ?_⟩
        · rw [origSuccStep01_eval hU uFn tFn (Function.update env 1 (vnNat.{0} k))
            (by simpa [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] using he0)
            (by simpa [Function.update_self] using hvn k)]
          simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
            heq, vnNat_succ, zfset_insert_self_eq]
        · rw [origEvalWith_origEqVar_eq U uFn tFn
            (Function.update (Function.update env 1 (vnNat.{0} k)) 0 (vnNat.{0} k)) 0 1 2 hU
            (by simpa [Function.update_self] using hvn k)
            (by simpa [Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), Function.update_self] using hvn k)
            (by decide) (by decide)]
          simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
        · rw [ih (Function.update (Function.update env 1 (vnNat.{0} k)) 0 (vnNat.{0} k))
            (by simpa [Function.update_self] using hvn k)]
          simp only [Function.update_self]

/-- Extensional equality between `x₀` and `Θ(x₁)` using fresh variable `2`. -/
def origEqTheta01 : OrigFormula :=
  origForall 2 (origIff (.mem (.var 2) (.var 0)) (.mem (.var 2) (.theta (.var 1))))

/-- Fixed naming formula `Q_c(x₀) ≡ ∃ x₁ (x₁ = c ∧ x₀ = Θ(x₁))` for `c = origMetaCode origNonempty0`. -/
noncomputable def origChoiceProbeFormula : OrigFormula :=
  .ex 1 (origAnd (.ex 0 (origAnd (origEqVar 0 1 2) (origNat0 (origMetaCode origNonempty0))))
    origEqTheta01)

private theorem origChoiceProbeFormula_defIn (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0})
    (_hΘ0 : ∀ x ∈ gardenU h 0, Θ_fam 0 x ∈ gardenU h 0) {M : ℕ}
    (hval : Θ_fam 0 (vnNat.{0} (origMetaCode origNonempty0)) = vnNat.{0} M) :
    OrigDefIn_With h Θ_fam 0 origChoiceProbeFormula M := by
  have h0lt : (0 : Ordinal.{0}) < leastTI h := leastTI_pos h
  have hU : (gardenU h 0).IsTransitive := gardenU_isTransitive h 0
  have hvn : ∀ k : ℕ, vnNat.{0} k ∈ gardenU h 0 := vnNat_mem_gardenU h h0lt
  rw [origDefIn_With_iff]
  intro env henv a ha
  have hcnf0 : (origCnf 0).val.toOrdinal = 0 := by rw [origCnf_0, CNFOrd.zero_toOrdinal]
  rw [hcnf0] at ha henv ⊢
  simp only [origChoiceProbeFormula, OrigEvalWith, origEvalWith_origAnd]
  constructor
  · rintro ⟨y, hyU, ⟨z, hzU, heqz, hnat⟩, heqT⟩
    have hzy : z = y := by
      have h' := (origEvalWith_origEqVar_eq (gardenU h 0) (gardenUFnAt h 0) (Θ_fam 0)
        (Function.update (Function.update (Function.update env 0 a) 1 y) 0 z) 0 1 2 hU
        (by simpa [Function.update_self] using hzU)
        (by simpa [Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), Function.update_self] using hyU)
        (by decide) (by decide)).1 heqz
      simpa [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)] using h'
    have hzc : z = vnNat.{0} (origMetaCode origNonempty0) := by
      have h' := (origNat0_eval hU hvn (gardenUFnAt h 0) (Θ_fam 0)
        (origMetaCode origNonempty0) _ (by simpa [Function.update_self] using hzU)).1 hnat
      simpa [Function.update_self] using h'
    have hyc : y = vnNat.{0} (origMetaCode origNonempty0) := hzy.symm.trans hzc
    subst hyc
    unfold origEqTheta01 at heqT
    rw [origEvalWith_origForall] at heqT
    apply ZFSet.ext
    intro w
    by_cases hw : w ∈ gardenU h 0
    · have hE := heqT w hw
      rw [origEvalWith_origIff] at hE
      simp only [OrigEvalWith, OrigEvalTerm, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), hval] at hE
      exact hE
    · have hna : w ∉ a := fun hm => hw (hU.subset_of_mem ha hm)
      have hnm : w ∉ vnNat.{0} M := fun hm => hw (hU.subset_of_mem (hvn M) hm)
      exact iff_of_false hna hnm
  · rintro rfl
    refine ⟨vnNat.{0} (origMetaCode origNonempty0), hvn _, ?_, ?_⟩
    · refine ⟨vnNat.{0} (origMetaCode origNonempty0), hvn _, ?_, ?_⟩
      · rw [origEvalWith_origEqVar_eq (gardenU h 0) (gardenUFnAt h 0) (Θ_fam 0)
          _ 0 1 2 hU (by simpa [Function.update_self] using hvn _)
          (by simpa [Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), Function.update_self] using hvn _)
          (by decide) (by decide)]
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
      · rw [origNat0_eval hU hvn (gardenUFnAt h 0) (Θ_fam 0)
          (origMetaCode origNonempty0) _ (by simpa [Function.update_self] using hvn _)]
        simp only [Function.update_self]
    · unfold origEqTheta01
      rw [origEvalWith_origForall]
      intro w _
      rw [origEvalWith_origIff]
      simp only [OrigEvalWith, OrigEvalTerm, Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), hval]

/-! ### Explicit budget bound `origMetaCode origChoiceProbeFormula + 1 ≤ hyper10` -/

private theorem nthPrime_le_two_pow : ∀ n : ℕ, nthPrime n ≤ 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
      rw [nthPrime_zero]
      decide
  | succ n ih =>
      have hp_pos : 0 < nthPrime n := (nthPrime_prime n).pos
      have hber := Nat.exists_prime_lt_and_le_two_mul (nthPrime n) (Nat.ne_of_gt hp_pos)
      rcases hber with ⟨q, hq_prime, hlt, hle⟩
      have hsucc_le : nthPrime (n + 1) ≤ q := by
        have hlt_count : n + 1 ≤ Nat.count Nat.Prime q := by
          have hcn : Nat.count Nat.Prime (nthPrime n) = n :=
            Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
          have hmono := Nat.count_monotone Nat.Prime (Nat.succ_le_of_lt hlt)
          have hsucc_cnt : Nat.count Nat.Prime (nthPrime n + 1) = n + 1 := by
            rw [Nat.count_succ, ite_eq_left (nthPrime_prime n), hcn]
          exact hsucc_cnt ▸ hmono
        have hnth_q : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q :=
          Nat.nth_count hq_prime
        rw [← hnth_q]
        exact Nat.nth_monotone Nat.infinite_setOfPred_prime hlt_count
      have h2 : 2 * nthPrime n ≤ 2 ^ (n + 2) := by
        have := Nat.mul_le_mul_left 2 ih
        simpa [pow_succ, mul_comm] using this
      exact le_trans (le_trans hsucc_le hle) h2

private theorem origEncodeProd_le_two_pow (B : ℕ) :
    ∀ (k : ℕ) (xs : List ℕ), (∀ x ∈ xs, x ≤ B) →
      origEncodeProd k xs ≤ 2 ^ (xs.length * ((k + xs.length + 1) * B)) := by
  intro k xs
  induction xs generalizing k with
  | nil => intro _; simp [origEncodeProd]
  | cons x xs ih =>
      intro hB
      have hx : x ≤ B := hB x (by simp)
      have hxs : ∀ y ∈ xs, y ≤ B := fun y hy => hB y (by simp [hy])
      have hpk : nthPrime (k + 1) ≤ 2 ^ (k + (x :: xs).length + 1) :=
        le_trans (nthPrime_le_two_pow (k + 1))
          (Nat.pow_le_pow_right (by decide) (by simp))
      have hterm : nthPrime (k + 1) ^ x ≤ 2 ^ ((k + (x :: xs).length + 1) * B) :=
        calc
          nthPrime (k + 1) ^ x ≤ (2 ^ (k + (x :: xs).length + 1)) ^ x :=
            Nat.pow_le_pow_left hpk x
          _ = 2 ^ ((k + (x :: xs).length + 1) * x) := by rw [← pow_mul]
          _ ≤ 2 ^ ((k + (x :: xs).length + 1) * B) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hx)
      have hrec := ih (k + 1) hxs
      have hidx : k + 1 + xs.length + 1 = k + (x :: xs).length + 1 := by simp; omega
      rw [hidx] at hrec
      simp only [origEncodeProd, List.length_cons]
      calc
        nthPrime (k + 1) ^ x * origEncodeProd (k + 1) xs
            ≤ 2 ^ ((k + (xs.length + 1) + 1) * B) *
                2 ^ (xs.length * ((k + (xs.length + 1) + 1) * B)) :=
          Nat.mul_le_mul hterm hrec
        _ = 2 ^ ((xs.length + 1) * ((k + (xs.length + 1) + 1) * B)) := by
          rw [← pow_add]
          congr 1
          ring

private theorem origEncode_le_two_pow (a : List ℕ) (B : ℕ) (hB : ∀ x ∈ a, x ≤ B) :
    origEncode a ≤ 2 ^ (a.length + a.length * ((a.length + 1) * B)) := by
  unfold origEncode
  have hprod := origEncodeProd_le_two_pow B 0 a hB
  simp only [Nat.zero_add] at hprod
  have hmul : 2 ^ a.length * origEncodeProd 0 a ≤
      2 ^ (a.length + a.length * ((a.length + 1) * B)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hprod
  exact le_trans (Nat.sub_le _ 1) hmul

private def isSmallSym : OrigSymbol → Bool
  | .bot | .imp | .neg | .ex | .lp | .rp | .univ | .theta | .mem => true
  | .var i => decide (i ≤ 3)
  | .const i => decide (i = 0)
  | .func _ _ | .rel _ _ => false

private theorem symTuple_entry_le_nine {s : OrigSymbol} (hs : isSmallSym s = true) :
    ∀ x ∈ symTuple s, x ≤ 9 := by
  cases s with
  | bot | imp | neg | ex | lp | rp | univ | theta | mem =>
      decide
  | var i =>
      have hi : i ≤ 3 := of_decide_eq_true hs
      intro x hx
      simp only [symTuple, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  | const i =>
      have hi : i = 0 := of_decide_eq_true hs
      subst hi
      decide
  | func _ _ => simp [isSmallSym] at hs
  | rel _ _ => simp [isSmallSym] at hs

private theorem symTuple_length (s : OrigSymbol) : (symTuple s).length = 4 := by
  cases s <;> rfl

private theorem four_mul_le_ten_pow : ∀ y : ℕ, 1 ≤ y → 4 * y ≤ 10 ^ y := by
  intro y hy
  induction y with
  | zero => omega
  | succ y ih =>
      cases y with
      | zero => decide
      | succ y =>
          have hy' := ih (by omega)
          have h10 : 4 ≤ 10 ^ (y + 1) :=
            le_trans (by decide : 4 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          have hstep : 4 * (y + 2) ≤ 10 ^ (y + 1) + 10 ^ (y + 1) := by omega
          have h2 : 10 ^ (y + 1) + 10 ^ (y + 1) ≤ 10 ^ (y + 2) := by
            rw [show y + 2 = (y + 1) + 1 from rfl, pow_succ']
            omega
          exact le_trans hstep h2

private theorem poly_le_pow4 {x : ℕ} (hx : 10 ≤ x) :
    x + x * ((x + 1) * x) ≤ x ^ 4 := by
  have hx1 : x + 1 ≤ 2 * x := by omega
  have h1 : (x + 1) * x ≤ 2 * (x * x) := by
    have := Nat.mul_le_mul_right x hx1
    simpa [Nat.mul_assoc] using this
  have h2 : x * ((x + 1) * x) ≤ 2 * (x * (x * x)) := by
    have := Nat.mul_le_mul_left x h1
    calc
      x * ((x + 1) * x) ≤ x * (2 * (x * x)) := this
      _ = 2 * (x * (x * x)) := by ring
  have h3 : x ≤ x * (x * x) := by
    have hxx : 1 ≤ x * x := Nat.mul_pos (by omega) (by omega)
    simpa using Nat.mul_le_mul_left x hxx
  have h4 : x + x * ((x + 1) * x) ≤ 3 * (x * (x * x)) := by omega
  have h5 : 3 * (x * (x * x)) ≤ x * (x * (x * x)) :=
    Nat.mul_le_mul_right _ (by omega)
  have h6 : x * (x * (x * x)) = x ^ 4 := by ring
  exact le_trans h4 (h6 ▸ h5)

private theorem linear_le_ten_pow : ∀ z : ℕ, 4 ≤ z → 250 * z + 300 ≤ 10 ^ z := by
  intro z hz
  induction z with
  | zero => omega
  | succ z ih =>
      by_cases h4 : 4 ≤ z
      · have hz' := ih h4
        have h250 : 250 ≤ 10 ^ z :=
          le_trans (by decide : 250 ≤ 10 ^ 4) (Nat.pow_le_pow_right (by decide) h4)
        have hstep : 250 * (z + 1) + 300 ≤ 10 ^ z + 10 ^ z := by omega
        have h2 : 10 ^ z + 10 ^ z ≤ 10 ^ (z + 1) := by
          rw [pow_succ']
          omega
        exact le_trans hstep h2
      · have hzeq : z = 3 := by omega
        subst hzeq
        decide

private theorem toTokens_len_neg (p : OrigFormula) :
    (toTokens (.neg p)).length = (toTokens p).length + 3 := by
  simp [toTokens]

private theorem toTokens_len_imp (p q : OrigFormula) :
    (toTokens (.imp p q)).length = (toTokens p).length + (toTokens q).length + 3 := by
  simp [toTokens]; omega

private theorem toTokens_len_ex (v : ℕ) (p : OrigFormula) :
    (toTokens (.ex v p)).length = (toTokens p).length + 4 := by
  simp [toTokens]

private theorem toTokens_len_origAnd (p q : OrigFormula) :
    (toTokens (origAnd p q)).length = (toTokens p).length + (toTokens q).length + 9 := by
  simp [origAnd, toTokens_len_neg, toTokens_len_imp]; omega

private theorem toTokens_len_origOr (p q : OrigFormula) :
    (toTokens (origOr p q)).length = (toTokens p).length + (toTokens q).length + 6 := by
  simp [origOr, toTokens_len_neg, toTokens_len_imp]; omega

private theorem toTokens_len_origIff (p q : OrigFormula) :
    (toTokens (origIff p q)).length = 2 * (toTokens p).length + 2 * (toTokens q).length + 15 := by
  simp [origIff, toTokens_len_origAnd, toTokens_len_imp]; omega

private theorem toTokens_len_origForall (v : ℕ) (p : OrigFormula) :
    (toTokens (origForall v p)).length = (toTokens p).length + 10 := by
  simp [origForall, toTokens_len_neg, toTokens_len_ex]

private theorem toTokens_len_mem_var (i j : ℕ) :
    (toTokens (.mem (.var i) (.var j))).length = 3 := by
  simp [toTokens, toTokensTerm]

private theorem toTokens_len_origEqVar (i j k : ℕ) :
    (toTokens (origEqVar i j k)).length = 37 := by
  simp [origEqVar, toTokens_len_origForall, toTokens_len_origIff, toTokens_len_mem_var]

private theorem toTokens_len_origSuccStep01 :
    (toTokens origSuccStep01).length = 123 := by
  simp [origSuccStep01, toTokens_len_origForall, toTokens_len_origIff, toTokens_len_origOr,
    toTokens_len_mem_var, toTokens_len_origEqVar]

private theorem toTokens_len_origEqTheta01 :
    (toTokens origEqTheta01).length = 43 := by
  have hth : (toTokens (.mem (.var 2) (.theta (.var 1)))).length = 6 := by
    simp [toTokens, toTokensTerm]
  simp [origEqTheta01, toTokens_len_origForall, toTokens_len_origIff, toTokens_len_mem_var, hth]

private theorem isSmall_neg {p : OrigFormula} (hp : (toTokens p).all isSmallSym = true) :
    (toTokens (.neg p)).all isSmallSym = true := by
  simp only [toTokens, List.all_cons, List.all_append, List.all_nil, isSmallSym, hp,
    Bool.and_true, Bool.true_and]

private theorem isSmall_imp {p q : OrigFormula}
    (hp : (toTokens p).all isSmallSym = true) (hq : (toTokens q).all isSmallSym = true) :
    (toTokens (.imp p q)).all isSmallSym = true := by
  simp only [toTokens, List.all_cons, List.all_append, List.all_nil, isSmallSym, hp, hq,
    Bool.and_true, Bool.true_and]

private theorem isSmall_ex {v : ℕ} (hv : v ≤ 3) {p : OrigFormula}
    (hp : (toTokens p).all isSmallSym = true) :
    (toTokens (.ex v p)).all isSmallSym = true := by
  simp only [toTokens, List.all_cons, List.all_append, List.all_nil, isSmallSym, hp,
    decide_eq_true hv, Bool.and_true, Bool.true_and]

private theorem isSmall_origAnd {p q : OrigFormula}
    (hp : (toTokens p).all isSmallSym = true) (hq : (toTokens q).all isSmallSym = true) :
    (toTokens (origAnd p q)).all isSmallSym = true :=
  isSmall_neg (isSmall_imp hp (isSmall_neg hq))

private theorem isSmall_origOr {p q : OrigFormula}
    (hp : (toTokens p).all isSmallSym = true) (hq : (toTokens q).all isSmallSym = true) :
    (toTokens (origOr p q)).all isSmallSym = true :=
  isSmall_imp (isSmall_neg hp) hq

private theorem isSmall_origIff {p q : OrigFormula}
    (hp : (toTokens p).all isSmallSym = true) (hq : (toTokens q).all isSmallSym = true) :
    (toTokens (origIff p q)).all isSmallSym = true :=
  isSmall_origAnd (isSmall_imp hp hq) (isSmall_imp hq hp)

private theorem isSmall_origForall {v : ℕ} (hv : v ≤ 3) {p : OrigFormula}
    (hp : (toTokens p).all isSmallSym = true) :
    (toTokens (origForall v p)).all isSmallSym = true :=
  isSmall_neg (isSmall_ex hv (isSmall_neg hp))

private theorem isSmall_mem_var {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) :
    (toTokens (.mem (.var i) (.var j))).all isSmallSym = true := by
  simp only [toTokens, toTokensTerm, List.all_cons, List.all_append, List.all_nil,
    isSmallSym, decide_eq_true hi, decide_eq_true hj, Bool.and_true, Bool.true_and]

private theorem isSmall_origEqVar {i j k : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) (hk : k ≤ 3) :
    (toTokens (origEqVar i j k)).all isSmallSym = true :=
  isSmall_origForall hk (isSmall_origIff (isSmall_mem_var hk hi) (isSmall_mem_var hk hj))

private theorem isSmall_origSuccStep01 :
    (toTokens origSuccStep01).all isSmallSym = true :=
  isSmall_origForall (by decide)
    (isSmall_origIff (isSmall_mem_var (by decide) (by decide))
      (isSmall_origOr (isSmall_mem_var (by decide) (by decide))
        (isSmall_origEqVar (by decide) (by decide) (by decide))))

private theorem isSmall_origEqTheta01 :
    (toTokens origEqTheta01).all isSmallSym = true := by
  apply isSmall_origForall (by decide)
  apply isSmall_origIff (isSmall_mem_var (by decide) (by decide))
  simp only [toTokens, toTokensTerm, List.all_cons, List.all_append, List.all_nil,
    isSmallSym, Bool.and_true, Bool.true_and]
  decide

private theorem origNat0_tokens_bound :
    ∀ k : ℕ, (toTokens (origNat0 k)).length ≤ 250 * k + 50 ∧
      (toTokens (origNat0 k)).all isSmallSym = true := by
  intro k
  induction k with
  | zero =>
      refine ⟨by
        simp [origNat0, origEmptyVar, toTokens_len_origForall, toTokens_len_neg, toTokens_len_mem_var], ?_⟩
      apply isSmall_origForall (by decide)
      exact isSmall_neg (isSmall_mem_var (by decide) (by decide))
  | succ k ih =>
      constructor
      · simp only [origNat0, toTokens_len_ex, toTokens_len_origAnd, toTokens_len_origSuccStep01,
          toTokens_len_origEqVar]
        omega
      · exact isSmall_ex (by decide)
          (isSmall_origAnd isSmall_origSuccStep01
            (isSmall_ex (by decide)
              (isSmall_origAnd (isSmall_origEqVar (by decide) (by decide) (by decide)) ih.2)))

/-- Abstract base-10 tetration bound for `origEncode`: completely parametric in `T`,
so neither the elaborator nor the kernel ever reduces `Nat.pow` on large exponents. -/
private theorem origEncode_le_tower {T : ℕ → ℕ} (hTge1 : ∀ k, 1 ≤ T k)
    (hTstep : ∀ k, T (k + 1) = 10 ^ T k) (k : ℕ) (a : List ℕ)
    (hlen : a.length ≤ T (k + 1)) (hB : ∀ c ∈ a, c ≤ T (k + 1)) :
    origEncode a ≤ T (k + 3) := by
  set y := T k
  have hy1 : 1 ≤ y := hTge1 k
  have hx_eq : T (k + 1) = 10 ^ y := hTstep k
  rw [hx_eq] at hlen hB
  have hcode := origEncode_le_two_pow a (10 ^ y) hB
  have hx10 : 10 ≤ 10 ^ y := by
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hy1
    simpa using this
  have hexp1 : a.length + a.length * ((a.length + 1) * 10 ^ y) ≤ (10 ^ y) ^ 4 := by
    have h1 : a.length + 1 ≤ 10 ^ y + 1 := Nat.add_le_add_right hlen 1
    have h2 : (a.length + 1) * 10 ^ y ≤ (10 ^ y + 1) * 10 ^ y := Nat.mul_le_mul_right _ h1
    have h3 : a.length * ((a.length + 1) * 10 ^ y) ≤ 10 ^ y * ((10 ^ y + 1) * 10 ^ y) :=
      Nat.mul_le_mul hlen h2
    exact le_trans (Nat.add_le_add hlen h3) (poly_le_pow4 hx10)
  have hexp2 : (10 ^ y) ^ 4 ≤ 10 ^ (10 ^ y) := by
    rw [← pow_mul, mul_comm y 4]
    exact Nat.pow_le_pow_right (by decide) (four_mul_le_ten_pow y hy1)
  have hfinal : 2 ^ (a.length + a.length * ((a.length + 1) * 10 ^ y)) ≤ 10 ^ (10 ^ (10 ^ y)) :=
    le_trans (Nat.pow_le_pow_right (by decide) (le_trans hexp1 hexp2))
      (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _)
  rw [show k + 3 = (k + 2) + 1 from rfl, hTstep (k + 2),
      show k + 2 = (k + 1) + 1 from rfl, hTstep (k + 1), hx_eq]
  exact le_trans hcode hfinal

private theorem origChoiceProbeFormula_metaCode_succ_le_of_tower
    (T : ℕ → ℕ) (hT0 : T 0 = 1) (hTstep : ∀ k, T (k + 1) = 10 ^ T k)
    (hTmono : ∀ a b, a ≤ b → T a ≤ T b) :
    origMetaCode origChoiceProbeFormula + 1 ≤ T 10 := by
  have hTge1 : ∀ k, 1 ≤ T k := fun k => by
    rw [← hT0]; exact hTmono 0 k (Nat.zero_le k)
  have hT1 : T 1 = 10 := by rw [hTstep 0, hT0]; decide
  have hT2 : T 2 = 10 ^ 10 := by rw [hTstep 1, hT1]
  have hsym3 : ∀ {s : OrigSymbol}, isSmallSym s = true → symCode s ≤ T 3 := by
    intro s hs
    unfold symCode
    have hle := origEncode_le_two_pow (symTuple s) 9 (symTuple_entry_le_nine hs)
    rw [symTuple_length] at hle
    have h200 : 200 ≤ T 2 := by
      rw [hT2]
      exact le_trans (by decide : 200 ≤ 10 ^ 3)
        (Nat.pow_le_pow_right (by decide) (by decide : 3 ≤ 10))
    rw [hTstep 2]
    exact le_trans hle
      (le_trans (Nat.pow_le_pow_right (by decide) (by decide : 4 + 4 * ((4 + 1) * 9) ≤ 200))
        (le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) 200)
          (Nat.pow_le_pow_right (by decide) h200)))
  have hne5 : origMetaCode origNonempty0 ≤ T 5 := by
    have hlen : (toTokens origNonempty0).length = 7 := by decide
    have hall_bool : (toTokens origNonempty0).all isSmallSym = true := by decide
    have h7 : 7 ≤ T 3 := by
      have : 7 ≤ T 1 := by rw [hT1]; decide
      exact le_trans this (hTmono 1 3 (by decide))
    apply origEncode_le_tower hTge1 hTstep 2 ((toTokens origNonempty0).map symCode)
    · rw [List.length_map, hlen]
      exact h7
    · intro c hc
      rw [List.mem_map] at hc
      rcases hc with ⟨s, hs, rfl⟩
      exact hsym3 (List.all_eq_true.mp hall_bool s hs)
  have hnat := origNat0_tokens_bound (origMetaCode origNonempty0)
  have hL_k : (toTokens origChoiceProbeFormula).length ≤
      250 * origMetaCode origNonempty0 + 300 := by
    simp only [origChoiceProbeFormula, toTokens_len_ex, toTokens_len_origAnd,
      toTokens_len_origEqVar, toTokens_len_origEqTheta01]
    have h1 := hnat.1
    omega
  have hL_le6 : (toTokens origChoiceProbeFormula).length ≤ T 6 := by
    have hge4 : 4 ≤ T 5 := by
      have : 4 ≤ T 1 := by rw [hT1]; decide
      exact le_trans this (hTmono 1 5 (by decide))
    rw [hTstep 5]
    exact le_trans hL_k
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 250 hne5) 300)
        (linear_le_ten_pow _ hge4))
  have hall_bool : (toTokens origChoiceProbeFormula).all isSmallSym = true :=
    isSmall_ex (by decide)
      (isSmall_origAnd
        (isSmall_ex (by decide)
          (isSmall_origAnd (isSmall_origEqVar (by decide) (by decide) (by decide)) hnat.2))
        isSmall_origEqTheta01)
  have hcode8 : origMetaCode origChoiceProbeFormula ≤ T 8 := by
    apply origEncode_le_tower hTge1 hTstep 5 ((toTokens origChoiceProbeFormula).map symCode)
    · rw [List.length_map]
      exact hL_le6
    · intro c hc
      rw [List.mem_map] at hc
      rcases hc with ⟨s, hs, rfl⟩
      exact le_trans (hsym3 (List.all_eq_true.mp hall_bool s hs)) (hTmono 3 6 (by decide))
  have hlt9 : T 8 < T 9 := by
    rw [hTstep 8]
    exact Nat.lt_pow_self (by decide : 1 < 10)
  exact le_trans (Nat.succ_le_of_lt (lt_of_le_of_lt hcode8 hlt9)) (hTmono 9 10 (by decide))

private theorem knuthUp_level_le {k l a b : ℕ} (hkl : k ≤ l) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    knuthUp k a b ≤ knuthUp l a b := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact le_trans ih (knuthUp_mono_level ha hb)

private theorem knuthUp_two_le_hyper10 : knuthUp 2 10 10 ≤ hyper10 := by
  unfold hyper10
  exact knuthUp_level_le (by decide) (by decide) (by decide)

theorem origChoiceProbeFormula_metaCode_succ_le_hyper10 :
    origMetaCode origChoiceProbeFormula + 1 ≤ hyper10 :=
  le_trans
    (origChoiceProbeFormula_metaCode_succ_le_of_tower (knuthUp 2 10)
      (by simp [knuthUp])
      (fun k => by rw [knuthUp_succ_succ, knuthUp_one_eq_pow])
      (fun _ _ hab => knuthUp_succ_mono_right (k := 1) (a := 10) (by decide) hab))
    knuthUp_two_le_hyper10

/-- Fixed-budget 10-step persistence lemma (`LEVEL4_SPEC §3`, Astra P0-3). -/
theorem iterate_ge_of_step_persistence {F : ℕ → ℕ} {B M s : ℕ}
    (hBs : B ≤ s) (hBM : B ≤ M) (hstep : ∀ n, B ≤ n → M ≤ F n) :
    ∀ k : ℕ, 1 ≤ k → M ≤ F^[k] s := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction k' with
  | zero => exact hstep s hBs
  | succ k' ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ (le_trans hBM ih)

/-- **Theorem B (Coherent Well-Order Version, `LEVEL4_SPEC §3`, Astra §2.2)**:
No natural-number bound independent of the Henkin interpretation can dominate
all coherent well-order-induced single-model Garden values. -/
theorem exists_wo_henkin1_exceeding_any_bound (h : ∃ κ : Ordinal.{0}, TI κ) (N : ℕ) :
    ∃ R : ZFSet.{0}, IsStrictWellOrderOn R (gardenAmbientU h) ∧
      N < OrigLNGN_With h (thetaOfWellOrder h R) := by
  let B := origMetaCode origChoiceProbeFormula + 1
  let M := max (N + 1) B
  have hMpos : 1 ≤ M := by omega
  let R := promotedWellOrderOn (gardenAmbientU h) (vnNat.{0} M)
  have hR : IsStrictWellOrderOn R (gardenAmbientU h) :=
    isStrictWellOrderOn_promotedWellOrderOn (gardenAmbientU h) (vnNat.{0} M)
  refine ⟨R, hR, ?_⟩
  have h0eps : (0 : Ordinal.{0}) < eps0 :=
    lt_trans Ordinal.omega0_pos (lt_of_lt_of_le (by
      have : Ordinal.omega0 ^ (1 : Ordinal.{0}) < Ordinal.omega0 ^ Ordinal.omega0 :=
        (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 Ordinal.one_lt_omega0
      simpa [omegaTower] using this) (Ordinal.le_iSup omegaTower 2))
  have hΘval : thetaOfWellOrder h R 0 (vnNat.{0} (origMetaCode origNonempty0)) = vnNat.{0} M := by
    rw [thetaOfWellOrder_spec h R 0 origNonempty0_hasTheta origNonempty0_freeVars]
    exact minByWellOrder_promoted_eq (witnessSet_subset_ambient h h0eps origNonempty0 0)
      (origNonempty0_witness_pos h hMpos)
  have hdef : OrigDefIn_With h (thetaOfWellOrder h R) 0 origChoiceProbeFormula M :=
    origChoiceProbeFormula_defIn h (thetaOfWellOrder h R)
      (fun x _ => thetaOfWellOrder_mem_gardenU h hR h0eps x) hΘval
  have hstep : ∀ n, B ≤ n → M ≤ OrigStepSum_With h (thetaOfWellOrder h R) n := by
    intro n hn
    apply mem_origCandidates_With_le_stepSum
    exact ⟨0, by omega, origChoiceProbeFormula, by omega, hdef⟩
  have h10 : M ≤ OrigLNGN_With h (thetaOfWellOrder h R) :=
    iterate_ge_of_step_persistence origChoiceProbeFormula_metaCode_succ_le_hyper10
      (le_max_right _ _) hstep 10 (by decide)
  have hNM : N < M := by omega
  exact lt_of_lt_of_le hNM h10

/-- **Theorem B (Weak Family Version, `LEVEL4_SPEC §3`)**:
Immediate corollary over all weak `Henkin₁`-valid families. -/
theorem exists_henkin1_family_exceeding_any_bound (h : ∃ κ : Ordinal.{0}, TI κ) (N : ℕ) :
    ∃ Θ_fam, IsHenkin1ValidFamily h Θ_fam ∧ N < OrigLNGN_With h Θ_fam := by
  rcases exists_wo_henkin1_exceeding_any_bound h N with ⟨R, hR, hlt⟩
  exact ⟨thetaOfWellOrder h R, thetaOfWellOrder_validFamily h hR, hlt⟩

end Kether.Garden
