/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Diagonal

/-!
# Explicit naming of the natural number one

This file defines the closed formula `oneFormula` which defines the singleton
`{∅}`, proves its syntactic and semantic correctness, and derives the first
nontrivial lower bound for the diagonal function `D`.
-/

@[expose] public section

namespace Kether

universe u

private theorem pushEnv_one {M : Type u} {d : ℕ} (y : M) (env : Fin (d + 1) → M) :
    pushEnv y env (1 : Fin (d + 2)) = env 0 := by
  simpa using pushEnv_succ y env (0 : Fin (d + 1))

/-- The formula naming the von Neumann natural 1. -/
def oneFormula : Formula :=
  .c
    (.q (.m (.b .z) .x))
    (.n
      (.q
        (.c
          (.m (.b .z) .x)
          (.q (.m (.b .z) (.b (.s .z)))))))

theorem oneFormula_encode :
    encode oneFormula = "cqmbzxnqcmbzxqmbzbsz".toList := by
  decide

theorem oneFormula_len :
    oneFormula.len = 20 := by
  decide

theorem oneFormula_valid :
    WellScoped 0 oneFormula = true := by
  decide

/-- Semantic unfolding of `oneFormula` over an arbitrary binary relation. -/
theorem eval_oneFormula_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    (h : WellScoped d oneFormula = true) (a : M) (env : Fin d → M) :
    Eval E oneFormula h a env ↔
      (∃ y : M, E y a) ∧ ¬ ∃ y : M, E y a ∧ ∃ z : M, E z y := by
  simp [oneFormula, Eval, EvalVar, Index.toNat, pushEnv_one]

theorem vnNat_one : vnNat.{u} 1 = {vnNat.{u} 0} := by
  calc
    vnNat.{u} 1 = vnNat.{u} 0 ∪ {vnNat.{u} 0} := by
      simpa using vnNat_succ 0
    _ = {vnNat.{u} 0} := by
      rw [vnNat_zero]
      ext x
      simp [ZFSet.mem_union, ZFSet.mem_singleton]

private theorem mem_vonNeumann_of_mem_rankModel {γ : Ordinal.{u}} (a : RankModel γ)
    {x : ZFSet.{u}} (hx : x ∈ a.val) : x ∈ ZFSet.vonNeumann γ :=
  (ZFSet.isTransitive_vonNeumann γ).subset_of_mem a.property hx

private theorem one_predicate_iff {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    (a : RankModel γ) :
    ((∃ y : RankModel γ, y.val ∈ a.val) ∧
      ¬ ∃ y : RankModel γ, y.val ∈ a.val ∧ ∃ z : RankModel γ, z.val ∈ y.val) ↔
      a.val = vnNat.{u} 1 := by
  constructor
  · rintro ⟨⟨y0, hy0⟩, hno⟩
    have hy0_empty : y0.val = ∅ := by
      rw [ZFSet.eq_empty]
      intro z hz
      exact hno ⟨y0, hy0, ⟨⟨z, mem_vonNeumann_of_mem_rankModel y0 hz⟩, hz⟩⟩
    have hmem_empty : ∀ y : RankModel γ, y.val ∈ a.val → y.val = ∅ := by
      intro y hy
      rcases ZFSet.eq_empty_or_nonempty y.val with hemp | hne
      · exact hemp
      · rcases hne with ⟨z, hz⟩
        exact (hno ⟨y, hy, ⟨⟨z, mem_vonNeumann_of_mem_rankModel y hz⟩, hz⟩⟩).elim
    have hsingleton : a.val = {vnNat.{u} 0} := by
      apply ZFSet.ext
      intro x
      constructor
      · intro hx
        have hx_empty : x = ∅ :=
          hmem_empty ⟨x, mem_vonNeumann_of_mem_rankModel a hx⟩ hx
        simp only [ZFSet.mem_singleton]
        exact hx_empty.trans vnNat_zero.symm
      · intro hx
        rw [ZFSet.mem_singleton] at hx
        have hx_y0 : x = y0.val := hx.trans (vnNat_zero.trans hy0_empty.symm)
        simpa only [hx_y0] using hy0
    simpa only [vnNat_one] using hsingleton
  · intro ha
    rw [vnNat_one] at ha
    constructor
    · refine ⟨⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le hγ 0⟩, ?_⟩
      simp only [ha, ZFSet.mem_singleton]
    · rintro ⟨y, hy, z, hzy⟩
      rw [ha, ZFSet.mem_singleton] at hy
      rw [hy, vnNat_zero] at hzy
      exact ZFSet.notMem_empty z.val hzy

theorem oneFormula_names_one {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) :
    Name γ hγ oneFormula 1 := by
  refine ⟨by decide, ?_⟩
  intro a
  rw [eval_oneFormula_iff]
  exact one_predicate_iff hγ a

theorem vOmega_names_one :
    Name Ordinal.omega0.{0} le_rfl oneFormula 1 :=
  oneFormula_names_one le_rfl

theorem one_mem_candidates_of_twenty_le (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ)
    {n : ℕ} (hn : 20 ≤ n) :
    1 ∈ Candidates γ hγ n := by
  refine ⟨oneFormula, ?_, oneFormula_names_one hγ⟩
  change oneFormula.len ≤ n
  rw [oneFormula_len]
  exact hn

theorem two_le_D_of_twenty_le (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ)
    {n : ℕ} (hn : 20 ≤ n) :
    2 ≤ D γ hγ n := by
  have hlt := lt_D_of_mem (γ := γ) (hγ := hγ) (n := n)
    (one_mem_candidates_of_twenty_le γ hγ hn)
  omega

theorem two_le_ncard_candidates_of_twenty_le (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ)
  {n : ℕ} (hn : 20 ≤ n) :
    2 ≤ (Candidates γ hγ n).ncard := by
  let F : Finset ℕ := {0, 1}
  have hset : (F : Set ℕ) ⊆ Candidates γ hγ n := by
    intro k hk
    simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact zero_mem_candidates_of_six_le γ hγ (by omega)
    · exact one_mem_candidates_of_twenty_le γ hγ hn
  have hcard := Set.ncard_le_ncard hset (finite_candidates γ hγ n)
  have htwo : (F : Set ℕ).ncard = 2 := by
    rw [Set.ncard_coe_finset]
    decide
  omega

theorem vOmega_one_mem_candidates_twenty :
    1 ∈ Candidates Ordinal.omega0.{0} le_rfl 20 :=
  one_mem_candidates_of_twenty_le Ordinal.omega0.{0} le_rfl (by decide)

theorem vOmega_two_le_D_twenty :
    2 ≤ D Ordinal.omega0.{0} le_rfl 20 :=
  two_le_D_of_twenty_le Ordinal.omega0.{0} le_rfl (by decide)

/-! ## Axiom audit -/

#print axioms oneFormula
#print axioms oneFormula_encode
#print axioms oneFormula_len
#print axioms oneFormula_valid
#print axioms eval_oneFormula_iff
#print axioms vnNat_one
#print axioms oneFormula_names_one
#print axioms vOmega_names_one
#print axioms one_mem_candidates_of_twenty_le
#print axioms two_le_D_of_twenty_le
#print axioms two_le_ncard_candidates_of_twenty_le
#print axioms vOmega_one_mem_candidates_twenty
#print axioms vOmega_two_le_D_twenty

end Kether
