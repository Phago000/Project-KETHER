/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Semantics
public import Mathlib.Data.Finset.Max

/-!
# Candidate sets and the diagonal function

For a rank address `γ` with `ω ≤ γ`, this file defines the set of natural
numbers named by formulas of limited symbol cost, proves that this set is
finite, and defines the diagonal function `D` as one plus the maximum of the
padded candidate set.
-/

@[expose] public section

namespace Kether

universe u v

/-- The set of naturals named in `V_γ` by a formula of symbol cost at most `n`. -/
def Candidates (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ φ ∈ FormulasLe n, Name γ hγ φ k}

/-- Formulas in the budget whose names are realized in `V_γ`. -/
private def NamedFormulas (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    Set Formula :=
  {φ : Formula | φ.len ≤ n ∧ ∃ k : ℕ, Name γ hγ φ k}

/-- Choose a name for a formula when one exists, and return `0` otherwise. -/
private noncomputable def chosenName (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ)
    (φ : Formula) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, Name γ hγ φ k then Classical.choose h else 0

private theorem chosenName_spec {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ}
    {φ : Formula} (h : ∃ k : ℕ, Name γ hγ φ k) :
    Name γ hγ φ (chosenName γ hγ φ) := by
  unfold chosenName
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private theorem candidates_eq_image_chosen (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ)
    (n : ℕ) :
    Candidates γ hγ n = chosenName γ hγ '' NamedFormulas γ hγ n := by
  ext k
  constructor
  · rintro ⟨φ, hφ, hname⟩
    refine ⟨φ, ⟨hφ, k, hname⟩, ?_⟩
    exact name_unique (chosenName_spec (γ := γ) (hγ := hγ) (φ := φ) ⟨k, hname⟩) hname
  · rintro ⟨φ, ⟨hφ, hk⟩, rfl⟩
    exact ⟨φ, hφ, chosenName_spec (γ := γ) (hγ := hγ) (φ := φ) hk⟩

private theorem namedFormulas_finite (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    (NamedFormulas γ hγ n).Finite :=
  (finite_formulasLe n).subset fun _ hφ => hφ.1

theorem mem_candidates_iff {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ} {n k : ℕ} :
    k ∈ Candidates γ hγ n ↔ ∃ φ : Formula, φ.len ≤ n ∧ Name γ hγ φ k :=
  Iff.rfl

theorem candidates_mono (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) {m n : ℕ} (hmn : m ≤ n) :
    Candidates γ hγ m ⊆ Candidates γ hγ n := by
  rintro k ⟨φ, hφ, hname⟩
  exact ⟨φ, hφ.trans hmn, hname⟩

theorem candidates_eq_empty_of_lt_three (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ)
    {n : ℕ} (hn : n < 3) :
    Candidates γ hγ n = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro k hk
  rcases hk with ⟨φ, hφ, _⟩
  change φ.len ≤ n at hφ
  have hthree := three_le_len φ
  omega

theorem zero_mem_candidates_of_six_le (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ)
    {n : ℕ} (hn : 6 ≤ n) :
    0 ∈ Candidates γ hγ n := by
  refine ⟨zeroFormula, ?_, zeroFormula_names_zero hγ⟩
  change zeroFormula.len ≤ n
  rw [zeroFormula_len]
  exact hn

theorem candidates_nonempty_of_six_le (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ)
    {n : ℕ} (hn : 6 ≤ n) :
    (Candidates γ hγ n).Nonempty :=
  ⟨0, zero_mem_candidates_of_six_le γ hγ hn⟩

theorem finite_candidates (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    (Candidates γ hγ n).Finite := by
  rw [candidates_eq_image_chosen]
  exact (namedFormulas_finite γ hγ n).image (chosenName γ hγ)

/-- Finite set representation of `Candidates γ hγ n`, backed by `finite_candidates`. -/
noncomputable def candidateFinset (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    Finset ℕ :=
  (finite_candidates γ hγ n).toFinset

/-- The nonempty finite set `{0} ∪ S_γ(n)`. -/
noncomputable def paddedCandidates (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    Finset ℕ :=
  insert 0 (candidateFinset γ hγ n)

/-- The level-`γ` diagonal function `D_γ(n) = 1 + max({0} ∪ S_γ(n))`. -/
noncomputable def D (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) : ℕ :=
  1 + (paddedCandidates γ hγ n).max' (Finset.insert_nonempty 0 _)

theorem ncard_candidates_le_formulasLe (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    (Candidates γ hγ n).ncard ≤ (FormulasLe n).ncard := by
  rw [candidates_eq_image_chosen]
  exact (Set.ncard_image_le (namedFormulas_finite γ hγ n)).trans
    (Set.ncard_le_ncard (fun _ hφ => hφ.1) (finite_formulasLe n))

theorem ncard_candidates_le (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    (Candidates γ hγ n).ncard ≤ ∑ i ∈ Finset.range (n + 1), 9 ^ i :=
  (ncard_candidates_le_formulasLe γ hγ n).trans (ncard_formulasLe_le n)

@[simp]
theorem mem_candidateFinset_iff {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ} {n k : ℕ} :
    k ∈ candidateFinset γ hγ n ↔ k ∈ Candidates γ hγ n := by
  rw [candidateFinset, Set.Finite.mem_toFinset]

@[simp]
theorem mem_paddedCandidates_iff {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ} {n k : ℕ} :
    k ∈ paddedCandidates γ hγ n ↔ k = 0 ∨ k ∈ Candidates γ hγ n := by
  rw [paddedCandidates, Finset.mem_insert, mem_candidateFinset_iff]

theorem card_candidateFinset_eq_ncard (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    (candidateFinset γ hγ n).card = (Candidates γ hγ n).ncard := by
  rw [candidateFinset]
  exact (Set.ncard_eq_toFinset_card _ (finite_candidates γ hγ n)).symm

theorem card_candidateFinset_le (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    (candidateFinset γ hγ n).card ≤ ∑ i ∈ Finset.range (n + 1), 9 ^ i := by
  rw [card_candidateFinset_eq_ncard]
  exact ncard_candidates_le γ hγ n

/-! ## Elementary properties of the diagonal function -/

theorem D_pos (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    0 < D γ hγ n := by
  unfold D
  omega

theorem one_le_D (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    1 ≤ D γ hγ n := by
  unfold D
  omega

theorem lt_D_of_mem {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ} {n k : ℕ}
    (hk : k ∈ Candidates γ hγ n) :
    k < D γ hγ n := by
  have hkp : k ∈ paddedCandidates γ hγ n := by
    rw [mem_paddedCandidates_iff]
    exact Or.inr hk
  have hle : k ≤ (paddedCandidates γ hγ n).max' (Finset.insert_nonempty 0 _) :=
    Finset.le_max' (paddedCandidates γ hγ n) k hkp
  unfold D
  omega

theorem lt_D_of_name {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ} {n k : ℕ}
    {φ : Formula} (hlen : φ.len ≤ n) (hname : Name γ hγ φ k) :
    k < D γ hγ n :=
  lt_D_of_mem (γ := γ) (hγ := hγ) (n := n) (⟨φ, hlen, hname⟩)

theorem D_le_iff {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ} {n m : ℕ} :
    D γ hγ n ≤ m ↔ 1 ≤ m ∧ ∀ k ∈ Candidates γ hγ n, k < m := by
  constructor
  · intro hD
    refine ⟨(one_le_D γ hγ n).trans hD, ?_⟩
    intro k hk
    exact (lt_D_of_mem hk).trans_le hD
  · rintro ⟨hone, hub⟩
    have hmax : (paddedCandidates γ hγ n).max' (Finset.insert_nonempty 0 _) ≤ m - 1 := by
      refine Finset.max'_le (paddedCandidates γ hγ n) (Finset.insert_nonempty 0 _) (m - 1) ?_
      intro k hk
      rw [mem_paddedCandidates_iff] at hk
      rcases hk with rfl | hk
      · omega
      · have := hub k hk
        omega
    unfold D
    omega

theorem pred_D_eq_zero_or_mem (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    D γ hγ n - 1 = 0 ∨ D γ hγ n - 1 ∈ Candidates γ hγ n := by
  have hmem : (paddedCandidates γ hγ n).max' (Finset.insert_nonempty 0 _) ∈
      paddedCandidates γ hγ n :=
    Finset.max'_mem (paddedCandidates γ hγ n) (Finset.insert_nonempty 0 _)
  rw [mem_paddedCandidates_iff] at hmem
  rcases hmem with hzero | hmem
  · left
    unfold D
    omega
  · right
    have hsub : 1 + (paddedCandidates γ hγ n).max' (Finset.insert_nonempty 0 _) - 1 =
        (paddedCandidates γ hγ n).max' (Finset.insert_nonempty 0 _) := by omega
    rw [D, hsub]
    exact hmem

theorem pred_D_mem_candidates_of_nonempty {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ}
    {n : ℕ} (hne : (Candidates γ hγ n).Nonempty) :
    D γ hγ n - 1 ∈ Candidates γ hγ n := by
  rcases pred_D_eq_zero_or_mem γ hγ n with hzero | hmem
  · rcases hne with ⟨k, hk⟩
    have hlt := lt_D_of_mem hk
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    rw [hzero]
    exact hk
  · exact hmem

theorem pred_D_mem_candidates_of_one_lt {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ}
    {n : ℕ} (h : 1 < D γ hγ n) :
    D γ hγ n - 1 ∈ Candidates γ hγ n := by
  rcases pred_D_eq_zero_or_mem γ hγ n with hzero | hmem
  · omega
  · exact hmem

theorem D_eq_of_spec {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ} {n y : ℕ}
    (hpos : 0 < y)
    (hub : ∀ k ∈ Candidates γ hγ n, k < y)
    (htight : y - 1 = 0 ∨ y - 1 ∈ Candidates γ hγ n) :
    D γ hγ n = y := by
  have hDle : D γ hγ n ≤ y := (D_le_iff (γ := γ) (hγ := hγ) (n := n) (m := y)).mpr
    ⟨by omega, hub⟩
  have hyD : y ≤ D γ hγ n := by
    rcases htight with hzero | hmem
    · have hy : y = 1 := by omega
      rw [hy]
      exact one_le_D γ hγ n
    · have hlt := lt_D_of_mem hmem
      omega
  exact le_antisymm hDle hyD

/-! ## Monotonicity and comparison -/

theorem D_le_of_candidates_subset
    {γ₁ : Ordinal.{u}} {hγ₁ : Ordinal.omega0 ≤ γ₁}
    {γ₂ : Ordinal.{v}} {hγ₂ : Ordinal.omega0 ≤ γ₂} {n₁ n₂ : ℕ}
    (hsub : Candidates γ₁ hγ₁ n₁ ⊆ Candidates γ₂ hγ₂ n₂) :
    D γ₁ hγ₁ n₁ ≤ D γ₂ hγ₂ n₂ := by
  rw [D_le_iff (γ := γ₁) (hγ := hγ₁) (n := n₁) (m := D γ₂ hγ₂ n₂)]
  refine ⟨one_le_D γ₂ hγ₂ n₂, ?_⟩
  intro k hk
  exact lt_D_of_mem (hsub hk)

theorem D_mono (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) {m n : ℕ} (hmn : m ≤ n) :
    D γ hγ m ≤ D γ hγ n :=
  D_le_of_candidates_subset (candidates_mono γ hγ hmn)

theorem monotone_D (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) :
    Monotone (D γ hγ) := by
  intro m n hmn
  exact D_mono γ hγ hmn

/-! ## Unnameability within the budget -/

theorem D_not_mem_candidates (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    D γ hγ n ∉ Candidates γ hγ n := by
  intro hmem
  have hlt := lt_D_of_mem hmem
  exact (lt_irrefl _) hlt

theorem not_mem_candidates_of_D_le {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ}
    {n m : ℕ} (hm : D γ hγ n ≤ m) :
    m ∉ Candidates γ hγ n := by
  intro hmem
  have hlt := lt_D_of_mem hmem
  omega

theorem not_name_D_of_len_le (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) {n : ℕ}
    {φ : Formula} (hlen : φ.len ≤ n) :
    ¬ Name γ hγ φ (D γ hγ n) := by
  intro hname
  exact D_not_mem_candidates γ hγ n ⟨φ, hlen, hname⟩

theorem lt_len_of_name_D (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (n : ℕ)
    {φ : Formula} (hname : Name γ hγ φ (D γ hγ n)) :
    n < φ.len := by
  by_contra hnot
  exact not_name_D_of_len_le γ hγ (Nat.le_of_not_gt hnot) hname

/-! ## Boundary values and the `V_ω` regression -/

theorem D_eq_one_iff {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ} {n : ℕ} :
    D γ hγ n = 1 ↔ Candidates γ hγ n ⊆ {0} := by
  constructor
  · intro hD k hk
    have hlt := lt_D_of_mem hk
    rw [hD] at hlt
    have hk0 : k = 0 := by omega
    simp only [Set.mem_singleton_iff]
    exact hk0
  · intro hsub
    have hDle : D γ hγ n ≤ 1 :=
      (D_le_iff (γ := γ) (hγ := hγ) (n := n) (m := 1)).mpr
        ⟨le_rfl, by
          intro k hk
          have hk0 : k = 0 := by simpa using hsub hk
          omega⟩
    exact le_antisymm hDle (one_le_D γ hγ n)

theorem D_eq_one_of_lt_three (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ)
    {n : ℕ} (hn : n < 3) :
    D γ hγ n = 1 := by
  rw [D_eq_one_iff]
  rw [candidates_eq_empty_of_lt_three γ hγ hn]
  exact Set.empty_subset _

theorem vOmega_candidates_zero :
    Candidates Ordinal.omega0.{0} le_rfl 0 = ∅ :=
  candidates_eq_empty_of_lt_three Ordinal.omega0.{0} le_rfl (by decide)

theorem vOmega_D_zero :
    D Ordinal.omega0.{0} le_rfl 0 = 1 :=
  D_eq_one_of_lt_three Ordinal.omega0.{0} le_rfl (by decide)

theorem vOmega_D_two :
    D Ordinal.omega0.{0} le_rfl 2 = 1 :=
  D_eq_one_of_lt_three Ordinal.omega0.{0} le_rfl (by decide)

theorem vOmega_zero_mem_candidates_six :
    0 ∈ Candidates Ordinal.omega0.{0} le_rfl 6 :=
  zero_mem_candidates_of_six_le Ordinal.omega0.{0} le_rfl (by decide)

theorem vOmega_not_name_D {n : ℕ} {φ : Formula} (hlen : φ.len ≤ n) :
    ¬ Name Ordinal.omega0.{0} le_rfl φ (D Ordinal.omega0.{0} le_rfl n) :=
  not_name_D_of_len_le Ordinal.omega0.{0} le_rfl hlen

/-! ## Axiom audit -/

#print axioms Candidates
#print axioms candidateFinset
#print axioms paddedCandidates
#print axioms D
#print axioms mem_candidates_iff
#print axioms candidates_mono
#print axioms candidates_eq_empty_of_lt_three
#print axioms zero_mem_candidates_of_six_le
#print axioms candidates_nonempty_of_six_le
#print axioms finite_candidates
#print axioms ncard_candidates_le_formulasLe
#print axioms ncard_candidates_le
#print axioms mem_candidateFinset_iff
#print axioms mem_paddedCandidates_iff
#print axioms card_candidateFinset_eq_ncard
#print axioms card_candidateFinset_le
#print axioms D_pos
#print axioms one_le_D
#print axioms lt_D_of_mem
#print axioms lt_D_of_name
#print axioms D_le_iff
#print axioms pred_D_eq_zero_or_mem
#print axioms pred_D_mem_candidates_of_nonempty
#print axioms pred_D_mem_candidates_of_one_lt
#print axioms D_eq_of_spec
#print axioms D_le_of_candidates_subset
#print axioms D_mono
#print axioms monotone_D
#print axioms D_not_mem_candidates
#print axioms not_mem_candidates_of_D_le
#print axioms not_name_D_of_len_le
#print axioms lt_len_of_name_D
#print axioms D_eq_one_iff
#print axioms D_eq_one_of_lt_three
#print axioms vOmega_candidates_zero
#print axioms vOmega_D_zero
#print axioms vOmega_D_two
#print axioms vOmega_zero_mem_candidates_six
#print axioms vOmega_not_name_D

end Kether
