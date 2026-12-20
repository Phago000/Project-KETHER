/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module
public import Kether.LadderDomination
public import Kether.DefBaseDomination
/-! # The Kether Reflection Hierarchy, Kether's Mirror, and The Kether Number
Defines `K_α(n) = D_{κ₀ + ω·α}(n)`, `ketherMirrorNumber`, and the ten-fold diagonal
flagship `ketherNumber`; all large-cardinal hypotheses remain explicit parameters. -/
@[expose] public section
namespace Kether
universe u
private theorem D_congr_ord {α β : Ordinal.{u}} (hEq : α = β) (hα : Ordinal.omega0 ≤ α)
    (hβ : Ordinal.omega0 ≤ β) (n : ℕ) :
    D.{u} α hα n = D.{u} β hβ n := by
  subst hEq
  rfl
theorem omega0_le_leastTI_add_omega0_mul (h : ∃ κ : Ordinal.{u}, TI κ)
    (α : Ordinal.{u}) :
    Ordinal.omega0 ≤ leastTI h + Ordinal.omega0 * α :=
  le_trans (le_of_lt (omega0_lt_leastTI h))
    (le_self_add (a := leastTI h) (b := Ordinal.omega0 * α))
theorem isSuccLimit_leastTI_add_omega0_mul_nat (h : ∃ κ : Ordinal.{u}, TI κ)
    (m : ℕ) : Order.IsSuccLimit (leastTI h + Ordinal.omega0 * (m : Ordinal.{u})) := by
  induction m with
  | zero => simpa using leastTI_isSuccLimit h
  | succ m ih =>
      have hEq : leastTI h + Ordinal.omega0 * ((m + 1 : ℕ) : Ordinal.{u}) =
          (leastTI h + Ordinal.omega0 * (m : Ordinal.{u})) + Ordinal.omega0 := by
        rw [Nat.cast_succ, mul_add, mul_one, add_assoc]
      rw [hEq]; exact isSuccLimit_add_omega0 _
/-- Standard googology symbol-budget benchmark `10^100`. -/
def googol : ℕ := 10 ^ 100
/-- Kether Reflection Hierarchy `K_α(n) := D_{κ₀ + ω · α}(n)` (`SPEC.md §4.3`). -/
noncomputable def KetherHier (h : ∃ κ : Ordinal.{u}, TI κ) (α : Ordinal.{u}) (n : ℕ) : ℕ :=
  D.{u} (leastTI h + Ordinal.omega0 * α) (omega0_le_leastTI_add_omega0_mul h α) n
/-- Single-step benchmark `J(n) := D_{κ₀ + ω}(n)` (Kether's Mirror). -/
noncomputable def ketherMirrorFn (h : ∃ κ : Ordinal.{u}, TI κ) (n : ℕ) : ℕ :=
  KetherHier h 1 n
/-- Kether's Mirror (咎数) `D_{κ₀ + ω}(10^100)`, honoring Jiù (咎,
"The Hero in the Mirror"), archetype of the Reflection Barrier `V_{κ₀}`. -/
noncomputable def ketherMirrorNumber (h : ∃ κ : Ordinal.{u}, TI κ) : ℕ :=
  ketherMirrorFn h googol
/-- Diagonal ladder function `Keth(n) := D_{κ₀ + ω · n}(n)`. -/
noncomputable def ketherDiagFn (h : ∃ κ : Ordinal.{u}, TI κ) (n : ℕ) : ℕ :=
  KetherHier h (n : Ordinal.{u}) n
/-- The Kether Number (凯瑟数): `Keth^[10](10^100)`, ten-fold order-ladder diagonalization. -/
noncomputable def ketherNumber (h : ∃ κ : Ordinal.{u}, TI κ) : ℕ :=
  (ketherDiagFn h)^[10] googol
theorem ketherMirrorFn_eq_D (h : ∃ κ : Ordinal.{u}, TI κ) (n : ℕ) :
    ketherMirrorFn h n =
      D.{u} (leastTI h + Ordinal.omega0)
        (Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 (leastTI h))) n := by
  unfold ketherMirrorFn KetherHier; exact D_congr_ord (by rw [mul_one]) _ _ n
theorem ketherMirrorFn_eventually_dominates_computable (h : ∃ κ : Ordinal.{u}, TI κ)
    (f : ℕ → ℕ) (hf : Computable f) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → f L < ketherMirrorFn h L := by
  have hγ : Ordinal.omega0 ≤ leastTI h + Ordinal.omega0 :=
    Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 (leastTI h))
  obtain ⟨L₀, hpos, hdom⟩ :=
    D_eventually_dominates_computable (γ := leastTI h + Ordinal.omega0) hγ f hf
  refine ⟨L₀, hpos, ?_⟩; intro L hL; rw [ketherMirrorFn_eq_D h L]; exact hdom L hL
theorem ketherMirrorFn_not_computable (h : ∃ κ : Ordinal.{u}, TI κ) :
    ¬ Computable (ketherMirrorFn h) := by
  intro hc
  obtain ⟨L₀, _, hdom⟩ :=
    ketherMirrorFn_eventually_dominates_computable h (ketherMirrorFn h) hc
  exact (lt_irrefl _) (hdom L₀ le_rfl)
theorem ketherMirrorFn_dominates_definable_base (h : ∃ κ : Ordinal.{u}, TI κ)
    {α : Ordinal.{u}} (hα : α < leastTI h)
    (hdef : DefinableOrd (leastTI h + Ordinal.omega0) α) :
    let hαω : Ordinal.omega0 ≤ α + Ordinal.omega0 :=
      Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 α)
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → D.{u} (α + Ordinal.omega0) hαω n < ketherMirrorFn h n := by
  simpa only [ketherMirrorFn_eq_D] using def_plusω_dom h hα hdef
theorem ketherHier_step_strict_lt (h : ∃ κ : Ordinal.{u}, TI κ) :
    ∃ C : ℕ, ∀ m : ℕ, ∀ n : ℕ, C ≤ n →
      KetherHier h (m : Ordinal.{u}) n < KetherHier h ((m + 1 : ℕ) : Ordinal.{u}) n := by
  obtain ⟨C, hC⟩ := uniform_plus_omega_domination.{u}; refine ⟨C, ?_⟩; intro m n hn
  have hlim : Order.IsSuccLimit (leastTI h + Ordinal.omega0 * (m : Ordinal.{u})) :=
    isSuccLimit_leastTI_add_omega0_mul_nat h m
  have hstep := hC (γ := leastTI h + Ordinal.omega0 * (m : Ordinal.{u})) hlim n hn
  have hsucc : leastTI h + Ordinal.omega0 * ((m + 1 : ℕ) : Ordinal.{u}) =
      (leastTI h + Ordinal.omega0 * (m : Ordinal.{u})) + Ordinal.omega0 := by
    rw [Nat.cast_succ, mul_add, mul_one, add_assoc]
  unfold KetherHier; have hleft : D.{u} (leastTI h + Ordinal.omega0 * (m : Ordinal.{u}))
        (omega0_le_leastTI_add_omega0_mul h (m : Ordinal.{u})) n =
      D.{u} (leastTI h + Ordinal.omega0 * (m : Ordinal.{u}))
        (Ordinal.omega0_le_of_isSuccLimit hlim) n :=
    D_congr_ord rfl _ _ n
  have hright : D.{u} (leastTI h + Ordinal.omega0 * ((m + 1 : ℕ) : Ordinal.{u}))
        (omega0_le_leastTI_add_omega0_mul h ((m + 1 : ℕ) : Ordinal.{u})) n =
      D.{u} ((leastTI h + Ordinal.omega0 * (m : Ordinal.{u})) + Ordinal.omega0)
        ((Ordinal.omega0_le_of_isSuccLimit hlim).trans
          (le_self_add (a := leastTI h + Ordinal.omega0 * (m : Ordinal.{u}))
            (b := Ordinal.omega0))) n :=
    D_congr_ord hsucc _ _ n
  rw [hleft, hright]; exact hstep
theorem ketherHier_le_of_le (h : ∃ κ : Ordinal.{u}, TI κ) :
    ∃ C : ℕ, ∀ {m k n : ℕ}, C ≤ n → m ≤ k →
      KetherHier h (m : Ordinal.{u}) n ≤ KetherHier h (k : Ordinal.{u}) n := by
  obtain ⟨C, hC⟩ := ketherHier_step_strict_lt h; refine ⟨C, ?_⟩; intro m k n hn hmk
  induction k, hmk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact le_trans ih (le_of_lt (hC k n hn))
theorem ketherDiagFn_dominates_fixed_level_iter (h : ∃ κ : Ordinal.{u}, TI κ) (m : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → ∀ j ≤ n, ∀ k ≤ n,
      let hγ : Ordinal.omega0 ≤
          leastTI h + Ordinal.omega0 * (m : Ordinal.{u}) + (j : Ordinal.{u}) :=
        (omega0_le_leastTI_add_omega0_mul h (m : Ordinal.{u})).trans le_self_add
      (D.{u} (leastTI h + Ordinal.omega0 * (m : Ordinal.{u}) + (j : Ordinal.{u})) hγ)^[k] n <
        ketherDiagFn h n := by
  obtain ⟨C₁, hC₁⟩ := uniform_ladder_iteration_domination_forall.{u}
  obtain ⟨C₂, hC₂⟩ := ketherHier_le_of_le h; refine ⟨max (max C₁ C₂) (m + 1), ?_⟩
  intro n hn j hj k hk; dsimp only
  have hC₁n : C₁ ≤ n :=
    le_trans (le_trans (le_max_left C₁ C₂) (le_max_left (max C₁ C₂) (m + 1))) hn
  have hC₂n : C₂ ≤ n :=
    le_trans (le_trans (le_max_right C₁ C₂) (le_max_left (max C₁ C₂) (m + 1))) hn
  have hmn : m + 1 ≤ n := le_trans (le_max_right (max C₁ C₂) (m + 1)) hn
  let γ : Ordinal.{u} := leastTI h + Ordinal.omega0 * (m : Ordinal.{u})
  have hlim : Order.IsSuccLimit γ := isSuccLimit_leastTI_add_omega0_mul_nat h m
  have hstep := hC₁ (γ := γ) hlim n hC₁n j hj k hk; dsimp only at hstep
  have hsucc : leastTI h + Ordinal.omega0 * ((m + 1 : ℕ) : Ordinal.{u}) =
      γ + Ordinal.omega0 := by
    dsimp only [γ]; rw [Nat.cast_succ, mul_add, mul_one, add_assoc]
  have hK : D.{u} (γ + Ordinal.omega0)
        ((Ordinal.omega0_le_of_isSuccLimit hlim).trans
          (le_self_add (a := γ) (b := Ordinal.omega0))) n =
      KetherHier h ((m + 1 : ℕ) : Ordinal.{u}) n := by
    unfold KetherHier; exact (D_congr_ord hsucc _ _ n).symm
  rw [hK] at hstep
  have hle : KetherHier h ((m + 1 : ℕ) : Ordinal.{u}) n ≤ ketherDiagFn h n := by
    simpa only [ketherDiagFn] using hC₂ hC₂n hmn
  exact lt_of_lt_of_le hstep hle
theorem ketherDiagFn_dominates_mirror_iter (h : ∃ κ : Ordinal.{u}, TI κ) :
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → ∀ k ≤ n,
      (ketherMirrorFn h)^[k] n < ketherDiagFn h n := by
  obtain ⟨C, hC⟩ := ketherDiagFn_dominates_fixed_level_iter h 1; refine ⟨C, ?_⟩; intro n hn k hk
  have hstep := hC n hn 0 (Nat.zero_le n) k hk; dsimp only at hstep
  have hfun : (fun x : ℕ => D.{u}
        (leastTI h + Ordinal.omega0 * ((1 : ℕ) : Ordinal.{u}) +
          ((0 : ℕ) : Ordinal.{u}))
        ((omega0_le_leastTI_add_omega0_mul h ((1 : ℕ) : Ordinal.{u})).trans
          le_self_add) x) =
      ketherMirrorFn h := by
    funext x
    rw [ketherMirrorFn_eq_D h x]
    exact D_congr_ord (by rw [Nat.cast_one, Nat.cast_zero, mul_one, add_zero]) _ _ x
  rw [← hfun]; exact hstep
theorem ketherDiagFn_eventually_dominates_computable (h : ∃ κ : Ordinal.{u}, TI κ)
    (f : ℕ → ℕ) (hf : Computable f) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → f L < ketherDiagFn h L := by
  obtain ⟨C, hC⟩ := ketherDiagFn_dominates_mirror_iter h
  obtain ⟨L₀, hpos, hdom⟩ := ketherMirrorFn_eventually_dominates_computable h f hf
  refine ⟨max C L₀, le_trans hpos (le_max_right C L₀), ?_⟩; intro L hL
  have hCL : C ≤ L := le_trans (le_max_left C L₀) hL
  have hL0L : L₀ ≤ L := le_trans (le_max_right C L₀) hL
  have hstep := hC L hCL 1 (le_trans hpos hL0L)
  have hstep' : ketherMirrorFn h L < ketherDiagFn h L := by
    simpa only [Function.iterate_one] using hstep
  exact lt_trans (hdom L hL0L) hstep'
theorem ketherDiagFn_not_computable (h : ∃ κ : Ordinal.{u}, TI κ) :
    ¬ Computable (ketherDiagFn h) := by
  intro hc
  obtain ⟨L₀, _, hdom⟩ :=
    ketherDiagFn_eventually_dominates_computable h (ketherDiagFn h) hc
  exact (lt_irrefl _) (hdom L₀ le_rfl)
private theorem ketherDiagFn_pos (h : ∃ κ : Ordinal.{u}, TI κ) (n : ℕ) :
    0 < ketherDiagFn h n := by
  unfold ketherDiagFn KetherHier; exact D_pos _ _ _
theorem ketherMirrorNumber_pos (h : ∃ κ : Ordinal.{u}, TI κ) : 0 < ketherMirrorNumber h := by
  unfold ketherMirrorNumber ketherMirrorFn KetherHier; exact D_pos _ _ _
theorem ketherNumber_pos (h : ∃ κ : Ordinal.{u}, TI κ) : 0 < ketherNumber h := by
  unfold ketherNumber; rw [show (10 : ℕ) = 9 + 1 by decide, Function.iterate_succ_apply]
  exact ketherDiagFn_pos h _
#print axioms googol
#print axioms KetherHier
#print axioms ketherMirrorFn
#print axioms ketherMirrorNumber
#print axioms ketherDiagFn
#print axioms ketherNumber
#print axioms omega0_le_leastTI_add_omega0_mul
#print axioms isSuccLimit_leastTI_add_omega0_mul_nat
#print axioms ketherMirrorFn_eq_D
#print axioms ketherMirrorFn_eventually_dominates_computable
#print axioms ketherMirrorFn_not_computable
#print axioms ketherMirrorFn_dominates_definable_base
#print axioms ketherHier_step_strict_lt
#print axioms ketherHier_le_of_le
#print axioms ketherDiagFn_dominates_fixed_level_iter
#print axioms ketherDiagFn_dominates_mirror_iter
#print axioms ketherDiagFn_eventually_dominates_computable
#print axioms ketherDiagFn_not_computable
#print axioms ketherMirrorNumber_pos
#print axioms ketherNumber_pos
end Kether
