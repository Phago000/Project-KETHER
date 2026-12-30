/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module
public import Kether.Comparison.Garden.CNFOrd
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Infinite
/-!
# The original Cantor-normal-form syntax
A prime-factorisation recursion on natural numbers is shown to be a surjection
onto the Cantor normal forms below epsilon-zero.  The one-step operation
`omegaPowAdd` performs the leading monomial addition `ω ^ α + β` on the
binary normal forms; the number-theoretic recursion uses only `Nat.minFac`
and a fuel-driven factorization.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section

namespace Kether.Garden
open Ordinal
attribute [local instance] Classical.propDecidable
namespace PreCNF
private theorem isNF_add_iff (a b : PreCNF) :
    (add a b).IsNF = true ↔ a.IsNF = true ∧ b.IsNF = true ∧ headLe a b = true := by
  simp [IsNF, Bool.and_eq_true, and_assoc]
end PreCNF
/-- One-step normal-form addition: `ω ^ α + β` on Cantor normal forms. -/
noncomputable def omegaPowAdd (α β : CNFOrd) : CNFOrd :=
  if h : ∃ c d : PreCNF, β.val = PreCNF.add c d ∧ PreCNF.lt α.val c = true then β
  else
    ⟨PreCNF.add α.val β.val, by
      have hβ := β.property
      cases hv : β.val with
      | zero =>
          rw [PreCNF.isNF_add_iff]
          exact ⟨α.property, rfl, rfl⟩
      | add c d =>
          have hb : (PreCNF.add c d).IsNF = true := by simpa [hv] using hβ
          rw [PreCNF.isNF_add_iff]
          refine ⟨α.property, hb, ?_⟩
          have hlt : ¬ PreCNF.lt α.val c = true := fun hlt => h ⟨c, d, hv, hlt⟩
          simp [PreCNF.headLe, PreCNF.le, hlt]⟩
theorem omegaPowAdd_toOrdinal (α β : CNFOrd) :
    (omegaPowAdd α β).val.toOrdinal = Ordinal.omega0 ^ α.val.toOrdinal + β.val.toOrdinal := by
  by_cases h : ∃ c d : PreCNF, β.val = PreCNF.add c d ∧ PreCNF.lt α.val c = true
  · have hx : omegaPowAdd α β = β := by
      unfold omegaPowAdd
      exact dite_eq_left h
    rw [hx]
    rcases h with ⟨c, d, hβ, hlt⟩
    have hcNF : c.IsNF = true := by
      have hb : (PreCNF.add c d).IsNF = true := by
        have h' := β.property
        rw [hβ] at h'
        exact h'
      exact ((PreCNF.isNF_add_iff c d).1 hb).1
    have hord : α.val.toOrdinal < c.toOrdinal :=
      (cnf_lt_iff_toOrdinal_lt α ⟨c, hcNF⟩).1 hlt
    have hle : Ordinal.omega0 ^ α.val.toOrdinal * Ordinal.omega0 ≤
        Ordinal.omega0 ^ c.toOrdinal + d.toOrdinal := by
      rw [← Ordinal.opow_add_one]
      exact le_trans
        (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_of_lt hord))
        le_self_add
    have hsingle : Ordinal.omega0 ^ α.val.toOrdinal +
        (Ordinal.omega0 ^ c.toOrdinal + d.toOrdinal) =
        Ordinal.omega0 ^ c.toOrdinal + d.toOrdinal :=
      Ordinal.add_eq_right_iff_mul_omega0_le.2 hle
    simp only [hβ, PreCNF.toOrdinal]
    exact hsingle.symm
  · have hx : omegaPowAdd α β = ⟨PreCNF.add α.val β.val, by
        have hβ := β.property
        cases hv : β.val with
        | zero =>
            rw [PreCNF.isNF_add_iff]
            exact ⟨α.property, rfl, rfl⟩
        | add c d =>
            have hb : (PreCNF.add c d).IsNF = true := by simpa [hv] using hβ
            rw [PreCNF.isNF_add_iff]
            refine ⟨α.property, hb, ?_⟩
            have hlt : ¬ PreCNF.lt α.val c = true := fun hlt => h ⟨c, d, hv, hlt⟩
            simp [PreCNF.headLe, PreCNF.le, hlt]⟩ := by
      unfold omegaPowAdd
      exact dite_eq_right h
    rw [hx]
    rfl
theorem omegaPowAdd_toOrdinal_pos (α β : CNFOrd) :
    0 < (omegaPowAdd α β).val.toOrdinal := by
  rw [omegaPowAdd_toOrdinal]
  exact lt_of_lt_of_le (Ordinal.opow_pos _ Ordinal.omega0_pos) le_self_add
/-- Fuel-driven division by a fixed `p`, returning `(v, j)` with `m = p ^ v * j`. -/
def minFacSplitAux : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, m => (0, m)
  | fuel + 1, p, m =>
      if p ∣ m then
        let r := minFacSplitAux fuel p (m / p)
        (r.1 + 1, r.2)
      else (0, m)
/-- Split a number at its least prime factor: `(v, j)` with `m = p ^ v * j`, `p ∤ j`. -/
def minFacSplit (m : ℕ) : ℕ × ℕ := minFacSplitAux m m.minFac m
private theorem minFacSplitAux_spec (p fuel m : ℕ) :
    m = p ^ (minFacSplitAux fuel p m).1 * (minFacSplitAux fuel p m).2 := by
  induction fuel generalizing m with
  | zero => simp [minFacSplitAux]
  | succ fuel ih =>
      by_cases hd : p ∣ m
      · simp only [minFacSplitAux, hd, ↓reduceIte]
        have hrec := ih (m / p)
        rw [pow_succ', mul_assoc, ← hrec, Nat.mul_div_cancel' hd]
      · simp [minFacSplitAux, hd]
private theorem minFacSplitAux_eq (p : ℕ) (hp : p.Prime) :
    ∀ (fuel v j : ℕ), ¬ p ∣ j → v ≤ fuel →
      minFacSplitAux fuel p (p ^ v * j) = (v, j) := by
  intro fuel
  induction fuel with
  | zero =>
      intro v j hnd hv
      have hv0 : v = 0 := by omega
      subst hv0
      simp [minFacSplitAux, hnd]
  | succ fuel ih =>
      intro v j hnd hv
      cases v with
      | zero => simp [minFacSplitAux, hnd]
      | succ v =>
          have hd : p ∣ p ^ (v + 1) * j :=
            dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero v)) j
          have hdiv : p ^ (v + 1) * j / p = p ^ v * j := by
            rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
          simp only [minFacSplitAux, hd, hdiv, ite_true]
          rw [ih v j hnd (by omega)]
private theorem minFacSplitAux_not_dvd (p : ℕ) (hp : p.Prime) :
    ∀ (m fuel : ℕ), 1 ≤ m → m ≤ fuel → ¬ p ∣ (minFacSplitAux fuel p m).2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro fuel hm hf
      by_cases hd : p ∣ m
      · have hmp_pos : 1 ≤ m / p := by
          rw [Nat.one_le_div_iff hp.pos]
          exact Nat.le_of_dvd (by omega) hd
        have hmp_lt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
        obtain ⟨F, hF⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
        rw [hF]
        simp only [minFacSplitAux, hd, ↓reduceIte]
        exact ih (m / p) hmp_lt F hmp_pos (by omega)
      · cases fuel with
        | zero => simpa [minFacSplitAux] using hd
        | succ fuel => simp [minFacSplitAux, hd]
theorem minFacSplit_spec {m : ℕ} (hm : 2 ≤ m) :
    m = m.minFac ^ (minFacSplit m).1 * (minFacSplit m).2 ∧
      ¬ m.minFac ∣ (minFacSplit m).2 ∧ 1 ≤ (minFacSplit m).1 ∧ 1 ≤ (minFacSplit m).2 := by
  have hp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
  have h1 := minFacSplitAux_spec m.minFac m m
  have h2 := minFacSplitAux_not_dvd m.minFac hp m m (by omega) le_rfl
  have hpv : 1 ≤ m.minFac ^ (minFacSplitAux m m.minFac m).1 :=
    Nat.one_le_pow _ _ hp.pos
  have hpos : 1 ≤ m := by omega
  refine ⟨h1, h2, ?_, ?_⟩
  · change 1 ≤ (minFacSplitAux m m.minFac m).1
    by_contra h0
    have hzero : (minFacSplitAux m m.minFac m).1 = 0 := by omega
    rw [hzero, pow_zero, one_mul] at h1
    exact h2 (h1 ▸ Nat.minFac_dvd m)
  · change 1 ≤ (minFacSplitAux m m.minFac m).2
    by_contra h0
    have hzero : (minFacSplitAux m m.minFac m).2 = 0 := by omega
    rw [hzero, mul_zero] at h1
    omega
private theorem minFacSplit_eq_of {p v j m : ℕ} (hp : p.Prime)
    (hm : m = p ^ v * j) (hnd : ¬ p ∣ j) (hmin : m.minFac = p) (hv : v ≤ m) :
    minFacSplit m = (v, j) := by
  unfold minFacSplit
  rw [hmin]
  have harg : minFacSplitAux m p m = minFacSplitAux m p (p ^ v * j) := by rw [hm]
  rw [harg]
  exact minFacSplitAux_eq p hp m v j hnd hv
private theorem minFacSplit_bounds (i : ℕ) :
    (minFacSplit (i + 2)).1 - 1 < i + 1 ∧ (minFacSplit (i + 2)).2 - 1 < i + 1 := by
  have hs := minFacSplit_spec (m := i + 2) (by omega)
  rcases hs with ⟨hm, hnd, hv1, hj1⟩
  have hp : Nat.Prime (i + 2).minFac := Nat.minFac_prime (by omega)
  have hbase : (i + 2).minFac ^ (minFacSplit (i + 2)).1 * (minFacSplit (i + 2)).2 = i + 2 := hm.symm
  have hmul : (i + 2).minFac ^ (minFacSplit (i + 2)).1 ≤ i + 2 := by
    calc (i + 2).minFac ^ (minFacSplit (i + 2)).1
        ≤ (i + 2).minFac ^ (minFacSplit (i + 2)).1 * (minFacSplit (i + 2)).2 :=
          Nat.le_mul_of_pos_right _ hj1
      _ = i + 2 := hbase
  have hpow2 : 2 ^ (minFacSplit (i + 2)).1 ≤ (i + 2).minFac ^ (minFacSplit (i + 2)).1 :=
    Nat.pow_le_pow_left hp.two_le _
  have hfst : (minFacSplit (i + 2)).1 < i + 2 :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (le_trans hpow2 hmul)
  have hpv2 : 2 ≤ (i + 2).minFac ^ (minFacSplit (i + 2)).1 := by
    obtain ⟨w, hw⟩ : ∃ w, (minFacSplit (i + 2)).1 = w + 1 := ⟨(minFacSplit (i + 2)).1 - 1, by omega⟩
    rw [hw, pow_succ]
    have h1 : 1 ≤ (i + 2).minFac ^ w := Nat.one_le_pow _ _ hp.pos
    have h2 : 2 ≤ (i + 2).minFac := hp.two_le
    calc 2 = 1 * 2 := rfl
      _ ≤ (i + 2).minFac ^ w * (i + 2).minFac := Nat.mul_le_mul h1 h2
  have hmul2 : 2 * (minFacSplit (i + 2)).2 ≤ i + 2 := by
    calc 2 * (minFacSplit (i + 2)).2
        ≤ (i + 2).minFac ^ (minFacSplit (i + 2)).1 * (minFacSplit (i + 2)).2 :=
          Nat.mul_le_mul_right _ hpv2
      _ = i + 2 := hbase
  constructor <;> omega
/-- Fuel-driven prime-factorisation recursion on Cantor normal forms. -/
noncomputable def origCnfAux : ℕ → ℕ → CNFOrd
  | 0, _ => CNFOrd.zero
  | _ + 1, 0 => CNFOrd.zero
  | fuel + 1, i + 1 =>
      let r := minFacSplit (i + 2)
      omegaPowAdd (origCnfAux fuel (r.1 - 1)) (origCnfAux fuel (r.2 - 1))
/-- The original prime-factorisation recursion on Cantor normal forms. -/
noncomputable def origCnf (i : ℕ) : CNFOrd := origCnfAux i i
private theorem origCnfAux_eq_origCnf (i : ℕ) :
    ∀ fuel, i ≤ fuel → origCnfAux fuel i = origCnf i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro fuel hle
      cases i with
      | zero =>
          cases fuel with
          | zero => rfl
          | succ fuel => rfl
      | succ i =>
          cases fuel with
          | zero => omega
          | succ F =>
              have hle' : i ≤ F := by omega
              change origCnfAux (F + 1) (i + 1) = origCnfAux (i + 1) (i + 1)
              simp only [origCnfAux]
              have hb := minFacSplit_bounds i
              rw [ih _ (by omega) F (by omega), ih _ (by omega) i (by omega),
                ih _ (by omega) F (by omega), ih _ (by omega) i (by omega)]
theorem origCnf_zero : origCnf 0 = CNFOrd.zero := rfl
theorem origCnf_pos (i : ℕ) :
    origCnf (i + 1) = omegaPowAdd (origCnf ((minFacSplit (i + 2)).1 - 1))
      (origCnf ((minFacSplit (i + 2)).2 - 1)) := by
  change origCnfAux (i + 1) (i + 1) =
    omegaPowAdd (origCnf ((minFacSplit (i + 2)).1 - 1))
      (origCnf ((minFacSplit (i + 2)).2 - 1))
  simp only [origCnfAux]
  have hb := minFacSplit_bounds i
  rw [origCnfAux_eq_origCnf ((minFacSplit (i + 2)).1 - 1) i (by omega),
    origCnfAux_eq_origCnf ((minFacSplit (i + 2)).2 - 1) i (by omega)]
theorem origCnf_toOrdinal_pos (i : ℕ) : 0 < (origCnf (i + 1)).val.toOrdinal := by
  rw [origCnf_pos]
  exact omegaPowAdd_toOrdinal_pos _ _
theorem origCnf_toOrdinal_pos_succ (i : ℕ) :
    (origCnf (i + 1)).val.toOrdinal =
      Ordinal.omega0 ^ (origCnf ((minFacSplit (i + 2)).1 - 1)).val.toOrdinal +
        (origCnf ((minFacSplit (i + 2)).2 - 1)).val.toOrdinal := by
  rw [origCnf_pos, omegaPowAdd_toOrdinal]
private theorem mfs2 : minFacSplit 2 = (1, 1) :=
  minFacSplit_eq_of (p := 2) (v := 1) (j := 1) (m := 2) (by decide) (by decide) (by decide) (Nat.Prime.minFac_eq (by decide : Nat.Prime 2)) (by decide)
private theorem mfs3 : minFacSplit 3 = (1, 1) :=
  minFacSplit_eq_of (p := 3) (v := 1) (j := 1) (m := 3) (by decide) (by decide) (by decide) (Nat.Prime.minFac_eq (by decide : Nat.Prime 3)) (by decide)
private theorem mfs4 : minFacSplit 4 = (2, 1) :=
  minFacSplit_eq_of (p := 2) (v := 2) (j := 1) (m := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mfs6 : minFacSplit 6 = (1, 3) :=
  minFacSplit_eq_of (p := 2) (v := 1) (j := 3) (m := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem minFac_nine : Nat.minFac 9 = 3 := by
  have h1 : Nat.minFac 9 ≤ 3 := Nat.minFac_le_of_dvd (n := 9) (by decide) (by decide)
  have h2 : Nat.Prime (Nat.minFac 9) := Nat.minFac_prime (by decide)
  have h3 : Nat.minFac 9 ∣ 9 := Nat.minFac_dvd 9
  have hge : 2 ≤ Nat.minFac 9 := h2.two_le
  rcases (show Nat.minFac 9 = 2 ∨ Nat.minFac 9 = 3 by omega) with h | h
  · rw [h] at h3
    exact absurd h3 (by decide)
  · exact h
private theorem mfs9 : minFacSplit 9 = (2, 1) :=
  minFacSplit_eq_of (p := 3) (v := 2) (j := 1) (m := 9) (by decide) (by decide) (by decide) minFac_nine (by decide)
private theorem mfs12 : minFacSplit 12 = (2, 3) :=
  minFacSplit_eq_of (p := 2) (v := 2) (j := 3) (m := 12) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mfs16 : minFacSplit 16 = (4, 1) :=
  minFacSplit_eq_of (p := 2) (v := 4) (j := 1) (m := 16) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem mfs18 : minFacSplit 18 = (1, 9) :=
  minFacSplit_eq_of (p := 2) (v := 1) (j := 9) (m := 18) (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem omegaPowAdd_zero_zero : omegaPowAdd CNFOrd.zero CNFOrd.zero = CNFOrd.one := by
  apply cnf_toOrdinal_injective
  change (omegaPowAdd CNFOrd.zero CNFOrd.zero).val.toOrdinal = CNFOrd.one.val.toOrdinal
  rw [omegaPowAdd_toOrdinal, CNFOrd.zero_toOrdinal, CNFOrd.one_toOrdinal]
  simp
private theorem omegaPowAdd_one_zero : omegaPowAdd CNFOrd.one CNFOrd.zero = CNFOrd.omega := by
  apply cnf_toOrdinal_injective
  change (omegaPowAdd CNFOrd.one CNFOrd.zero).val.toOrdinal = CNFOrd.omega.val.toOrdinal
  rw [omegaPowAdd_toOrdinal, CNFOrd.one_toOrdinal, CNFOrd.zero_toOrdinal,
    CNFOrd.omega_toOrdinal]
  simp
private theorem omegaPowAdd_zero_one : omegaPowAdd CNFOrd.zero CNFOrd.one = CNFOrd.ofNat 2 := by
  apply cnf_toOrdinal_injective
  change (omegaPowAdd CNFOrd.zero CNFOrd.one).val.toOrdinal = (CNFOrd.ofNat 2).val.toOrdinal
  rw [omegaPowAdd_toOrdinal, CNFOrd.zero_toOrdinal, CNFOrd.one_toOrdinal,
    CNFOrd.ofNat_toOrdinal]
  rw [Ordinal.opow_zero, ← Nat.cast_one (R := Ordinal.{0}), ← Nat.cast_add]
private theorem omegaPowAdd_zero_omega : omegaPowAdd CNFOrd.zero CNFOrd.omega = CNFOrd.omega := by
  apply cnf_toOrdinal_injective
  change (omegaPowAdd CNFOrd.zero CNFOrd.omega).val.toOrdinal = CNFOrd.omega.val.toOrdinal
  rw [omegaPowAdd_toOrdinal, CNFOrd.zero_toOrdinal, CNFOrd.omega_toOrdinal]
  rw [Ordinal.opow_zero]
  exact (Ordinal.add_eq_right_iff_mul_omega0_le (a := 1) (b := Ordinal.omega0)).2 (by simp)
theorem origCnf_0 : origCnf 0 = CNFOrd.zero := rfl
theorem origCnf_1 : origCnf 1 = CNFOrd.one := by
  rw [origCnf_pos 0, mfs2]
  simp [origCnf_zero, omegaPowAdd_zero_zero]
theorem origCnf_2 : origCnf 2 = CNFOrd.one := by
  rw [origCnf_pos 1, mfs3]
  simp [origCnf_zero, omegaPowAdd_zero_zero]
theorem origCnf_3 : origCnf 3 = CNFOrd.omega := by
  rw [origCnf_pos 2, mfs4]
  simp [origCnf_1, origCnf_zero, omegaPowAdd_one_zero]
private theorem origCnf_8 : origCnf 8 = CNFOrd.omega := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, origCnf_pos 7, mfs9]
  simp [origCnf_1, origCnf_zero, omegaPowAdd_one_zero]
theorem origCnf_5 : origCnf 5 = CNFOrd.ofNat 2 := by
  rw [origCnf_pos 4, mfs6]
  simp [origCnf_2, origCnf_zero, omegaPowAdd_zero_one]
theorem origCnf_11 : origCnf 11 = omegaPowAdd CNFOrd.one CNFOrd.one := by
  rw [origCnf_pos 10, mfs12]
  simp [origCnf_1, origCnf_2]
theorem origCnf_15 : origCnf 15 = omegaPowAdd CNFOrd.omega CNFOrd.zero := by
  rw [origCnf_pos 14, mfs16]
  simp [origCnf_3, origCnf_zero]
theorem origCnf_17 : origCnf 17 = CNFOrd.omega := by
  rw [origCnf_pos 16, mfs18]
  simp [origCnf_8, origCnf_zero, omegaPowAdd_zero_omega]
private theorem origCnf_surjective_aux (x : PreCNF) :
    ∀ (hx : x.IsNF = true) (P : ℕ), ∃ m : ℕ, 1 ≤ m ∧
      (∀ q < P, q.Prime → ¬ q ∣ m) ∧ origCnf (m - 1) = ⟨x, hx⟩ := by
  induction x with
  | zero =>
      intro hx P
      exact ⟨1, by omega, (fun q _ hq hd => hq.not_dvd_one hd), by
        apply Subtype.ext
        rfl⟩
  | add a b iha ihb =>
      intro hx P
      have hx' := (PreCNF.isNF_add_iff a b).1 hx
      rcases hx' with ⟨ha, hb, hhead⟩
      obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes P
      obtain ⟨j, hj1, hjfac, hjb⟩ := ihb hb (p + 1)
      obtain ⟨e, he1, _, hea⟩ := iha ha P
      have hpj : ¬ p ∣ j := hjfac p (by omega) hpprime
      have hpj' : ∀ q < p, q.Prime → ¬ q ∣ j := fun q hq hqp => hjfac q (by omega) hqp
      have hp2 : 2 ≤ p := hpprime.two_le
      have hpow2 : 2 ≤ p ^ e := by
        have h2e : 2 ≤ 2 ^ e := by
          have := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) (show 1 ≤ e by omega)
          simpa using this
        exact le_trans h2e (Nat.pow_le_pow_left hp2 e)
      have hm2p : 2 ≤ p ^ e * j := le_trans hpow2 (Nat.le_mul_of_pos_right _ hj1)
      have hmin : (p ^ e * j).minFac = p := by
        apply le_antisymm
        · exact Nat.minFac_le_of_dvd (n := p ^ e * j) hpprime.two_le
            (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) j)
        · have hle := (Nat.le_minFac (m := p) (n := p ^ e * j)).2 (by
            intro q hq hqv
            rw [hq.dvd_mul] at hqv
            rcases hqv with hqpow | hqj
            · have hqp : q ∣ p := hq.dvd_of_dvd_pow hqpow
              have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hpprime).1 hqp
              exact le_of_eq hqp_eq.symm
            · by_contra hlt
              exact hpj' q (by omega) hq hqj)
          exact hle.resolve_left (by omega)
      have hvle : e ≤ p ^ e * j := le_of_lt (by
        calc e < 2 ^ e := Nat.lt_two_pow_self
          _ ≤ p ^ e := Nat.pow_le_pow_left hp2 e
          _ ≤ p ^ e * j := Nat.le_mul_of_pos_right _ hj1)
      have hsplit : minFacSplit (p ^ e * j) = (e, j) :=
        minFacSplit_eq_of hpprime rfl hpj hmin hvle
      refine ⟨p ^ e * j, by omega, ?_, ?_⟩
      · intro q hq hqp hqm
        have hqj : q ∣ j := by
          rcases hqp.dvd_mul.1 hqm with hqpow | hqj
          · have hqp' : q ∣ p := hqp.dvd_of_dvd_pow hqpow
            exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hpprime).1 hqp') (by omega)
          · exact hqj
        exact hjfac q (by omega) hqp hqj
      · have hpos : p ^ e * j - 1 = (p ^ e * j - 2) + 1 := by omega
        rw [hpos, origCnf_pos (p ^ e * j - 2), show p ^ e * j - 2 + 2 = p ^ e * j by omega,
          hsplit]
        simp only [Nat.add_sub_cancel]
        rw [hea, hjb]
        have hcomp := (PreCNF.isNF_add_iff a b).2 ⟨ha, hb, hhead⟩
        have hadd : omegaPowAdd (⟨a, ha⟩ : CNFOrd) (⟨b, hb⟩ : CNFOrd) =
            ⟨PreCNF.add a b, hcomp⟩ := by
          apply cnf_toOrdinal_injective
          change (omegaPowAdd (⟨a, ha⟩ : CNFOrd) (⟨b, hb⟩ : CNFOrd)).val.toOrdinal =
            (⟨PreCNF.add a b, hcomp⟩ : CNFOrd).val.toOrdinal
          exact omegaPowAdd_toOrdinal (⟨a, ha⟩ : CNFOrd) (⟨b, hb⟩ : CNFOrd)
        rw [hadd]
theorem origCnf_surjective : Function.Surjective origCnf := by
  intro α
  rcases α with ⟨x, hx⟩
  rcases origCnf_surjective_aux x hx 0 with ⟨m, _, _, hm⟩
  exact ⟨m - 1, hm⟩

end Kether.Garden
