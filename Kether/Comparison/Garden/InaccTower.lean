/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.InaccReflect
public import Kether.Comparison.Garden.CNFOrd
public import Mathlib.SetTheory.Ordinal.Exponential
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# The epsilon-zero tower of inaccessibles

The countable ordinal `eps0` is the supremum of the omega tower.  Below it
every ordinal has a normal-form code in `CNFOrd`, and the reflection theorem
supplies a strictly increasing tower of inaccessible ordinals indexed by
those codes.  The tower is bounded by the least reflection ordinal.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section

namespace Kether.Garden

open Ordinal

/-- The first fixed point of `ω ^ ·`, presented as a supremum of the omega tower. -/
noncomputable def eps0 : Ordinal.{0} := ⨆ n : ℕ, omegaTower n

private theorem lt_opow_of_lt_omegaTower : ∀ (n : ℕ) {γ : Ordinal.{0}},
    γ < omegaTower n → γ < Ordinal.omega0 ^ γ := by
  intro n
  induction n with
  | zero =>
      intro γ hγ
      have hγ0 : γ = 0 := Order.lt_one_iff.mp hγ
      subst hγ0
      simp [omegaTower, Ordinal.opow_zero]
  | succ n ih =>
      intro γ hγ
      by_cases hlt : γ < omegaTower n
      · exact ih hlt
      · have hle : omegaTower n ≤ γ := le_of_not_gt hlt
        have hmono : omegaTower (n + 1) ≤ Ordinal.omega0 ^ γ :=
          Ordinal.opow_le_opow_right Ordinal.omega0_pos hle
        exact lt_of_lt_of_le hγ hmono

/-- Below `eps0`, exponentiation strictly dominates the identity. -/
theorem lt_opow_of_lt_eps0 {γ : Ordinal.{0}} (hγ : γ < eps0) :
    γ < Ordinal.omega0 ^ γ := by
  have h' : γ < ⨆ n : ℕ, omegaTower n := hγ
  rw [Ordinal.lt_iSup_iff] at h'
  rcases h' with ⟨n, hn⟩
  exact lt_opow_of_lt_omegaTower n hn

namespace PreCNF

def rep (e : PreCNF) : ℕ → PreCNF → PreCNF
  | 0, rest => rest
  | k + 1, rest => add e (rep e k rest)

private theorem cmp_self_local : ∀ x : PreCNF, PreCNF.cmp x x = .eq
  | .zero => rfl
  | .add a b => by
      simp [PreCNF.cmp, cmp_self_local a, cmp_self_local b]

private theorem le_self_of_isNF (e : PreCNF) :
    PreCNF.le e e = true := by
  simp [PreCNF.le, PreCNF.lt, cmp_self_local e]

private theorem isNF_add_iff (a b : PreCNF) :
    (PreCNF.add a b).IsNF = true ↔
      a.IsNF = true ∧ b.IsNF = true ∧ PreCNF.headLe a b = true := by
  simp [PreCNF.IsNF, Bool.and_eq_true, and_assoc]

private theorem headLe_repeat {e rest : PreCNF}
    (hhr : PreCNF.headLe e rest = true) :
    ∀ k, PreCNF.headLe e (rep e k rest) = true
  | 0 => hhr
  | k + 1 => by
      simp [PreCNF.rep, PreCNF.headLe, le_self_of_isNF e]

private theorem isNF_repeat {e rest : PreCNF} (he : e.IsNF = true)
    (hrest : rest.IsNF = true) (hhr : PreCNF.headLe e rest = true) :
    ∀ k, (rep e k rest).IsNF = true
  | 0 => hrest
  | k + 1 => by
      rw [PreCNF.rep, isNF_add_iff]
      exact ⟨he, isNF_repeat he hrest hhr k, headLe_repeat hhr k⟩

private theorem add_mul_comm_nat (a : Ordinal.{0}) : ∀ k : ℕ,
    a + a * (k : Ordinal.{0}) = a * (k : Ordinal.{0}) + a := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one, Ordinal.mul_succ]
      rw [← add_assoc, ih]

private theorem add_coeff (a : Ordinal.{0}) (k : ℕ) :
    a + a * (k : Ordinal.{0}) = a * ((k + 1 : ℕ) : Ordinal.{0}) := by
  rw [add_mul_comm_nat a k]
  rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one, Ordinal.mul_succ]

private theorem toOrdinal_repeat (e rest : PreCNF) (k : ℕ) :
    (rep e k rest).toOrdinal =
      Ordinal.omega0 ^ e.toOrdinal * (k : Ordinal.{0}) + rest.toOrdinal := by
  induction k with
  | zero => simp [PreCNF.rep, PreCNF.toOrdinal]
  | succ k ih =>
      rw [PreCNF.rep, PreCNF.toOrdinal, ih]
      rw [← add_assoc]
      rw [add_coeff]

end PreCNF


private theorem preCnf_le_of_lt_opow {e c d : PreCNF}
    (he : e.IsNF = true) (hc : c.IsNF = true)
    (h : (PreCNF.add c d).toOrdinal < Ordinal.omega0 ^ e.toOrdinal) :
    PreCNF.le c e = true := by
  by_contra hle
  have hlt : PreCNF.lt e c = true := by
    cases hh : PreCNF.lt e c with
    | true => rfl
    | false =>
        exfalso
        apply hle
        simp [PreCNF.le, hh]
  have hltord : e.toOrdinal < c.toOrdinal :=
    (cnf_lt_iff_toOrdinal_lt (x := (⟨e, he⟩ : CNFOrd))
      (y := (⟨c, hc⟩ : CNFOrd))).1 hlt
  have hpowlt : Ordinal.omega0 ^ e.toOrdinal < Ordinal.omega0 ^ c.toOrdinal :=
    (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hltord
  have hpadd : (PreCNF.add c d).toOrdinal =
      Ordinal.omega0 ^ c.toOrdinal + d.toOrdinal := rfl
  have hle2 : Ordinal.omega0 ^ c.toOrdinal ≤ (PreCNF.add c d).toOrdinal := by
    rw [hpadd]
    exact le_self_add
  exact (not_lt_of_gt (lt_of_lt_of_le hpowlt hle2)) h

private theorem headLe_of_toOrdinal_lt_opow {e rest : PreCNF}
    (he : e.IsNF = true) (hrest : rest.IsNF = true)
    (h : rest.toOrdinal < Ordinal.omega0 ^ e.toOrdinal) :
    PreCNF.headLe e rest = true := by
  cases rest with
  | zero => simp [PreCNF.headLe]
  | add c d =>
      have hcd := ((PreCNF.isNF_add_iff c d).1 hrest)
      have hc : c.IsNF = true := hcd.1
      have hgoal : PreCNF.le c e = true :=
        preCnf_le_of_lt_opow he hc h
      simpa [PreCNF.headLe] using hgoal

/-- Every ordinal below `eps0` has a normal-form code in `CNFOrd`. -/
theorem exists_cnfOrd_of_lt_eps0 : ∀ γ : Ordinal.{0}, γ < eps0 →
    ∃ α : CNFOrd, α.val.toOrdinal = γ := by
  intro γ
  induction γ using Ordinal.lt_wf.induction with
  | ind γ ih =>
      intro hγ
      by_cases h0 : γ = 0
      · subst γ
        exact ⟨CNFOrd.zero, rfl⟩
      · let e : Ordinal.{0} := Ordinal.log Ordinal.omega0 γ
        have hγpow : γ < Ordinal.omega0 ^ γ := lt_opow_of_lt_eps0 hγ
        have heγ : e < γ := Ordinal.lt_log_of_lt_opow (b := Ordinal.omega0) h0 hγpow
        have heeps : e < eps0 := lt_trans heγ hγ
        rcases ih e heγ heeps with ⟨ecnf, hecnf⟩
        let pow : Ordinal.{0} := Ordinal.omega0 ^ e
        have hpowpos : 0 < pow := Ordinal.opow_pos _ Ordinal.omega0_pos
        have hpowne : pow ≠ 0 := ne_of_gt hpowpos
        let rem : Ordinal.{0} := γ % pow
        have hqpos : 0 < γ / pow := Ordinal.div_opow_log_pos Ordinal.omega0 h0
        have hqone : 1 ≤ γ / pow := Order.one_le_iff_ne_zero.mpr (ne_of_gt hqpos)
        have hmul : pow * 1 ≤ pow * (γ / pow) := mul_le_mul_right hqone pow
        have hpowle : pow ≤ γ := by
          have hmul' : pow ≤ pow * (γ / pow) := by simpa using hmul
          rw [← Ordinal.div_add_mod γ pow]
          exact le_trans hmul' le_self_add
        have hremγ : rem < γ := lt_of_lt_of_le (Ordinal.mod_lt γ hpowne) hpowle
        have hremeps : rem < eps0 := lt_trans hremγ hγ
        rcases ih rem hremγ hremeps with ⟨remcnf, hremcnf⟩
        have hrempow : rem < Ordinal.omega0 ^ e := by
          simpa [rem, pow, e] using Ordinal.mod_lt γ hpowne
        have hheadLe : PreCNF.headLe ecnf.val remcnf.val = true :=
          headLe_of_toOrdinal_lt_opow ecnf.property remcnf.property
            (by simpa [hecnf, hremcnf] using hrempow)
        have hqω : γ / pow < Ordinal.omega0 := by
          simpa [pow, e] using Ordinal.div_opow_log_lt γ Ordinal.one_lt_omega0
        rcases Ordinal.lt_omega0.mp hqω with ⟨k, hk⟩
        have hkpos : 0 < k := by
          by_contra hk0
          have hkzero : k = 0 := by omega
          rw [hkzero, Nat.cast_zero] at hk
          rw [hk] at hqpos
          exact (lt_irrefl _) hqpos
        have hrepNF : (PreCNF.rep ecnf.val k remcnf.val).IsNF = true :=
          PreCNF.isNF_repeat ecnf.property remcnf.property hheadLe k
        refine ⟨⟨PreCNF.rep ecnf.val k remcnf.val, hrepNF⟩, ?_⟩
        rw [PreCNF.toOrdinal_repeat, hecnf, hremcnf]
        have hqk : γ / pow = (k : Ordinal.{0}) := hk
        rw [← hqk]
        exact Ordinal.div_add_mod γ pow


private theorem omegaTower_pos (n : ℕ) : 0 < omegaTower n := by
  induction n with
  | zero => simp [omegaTower]
  | succ n ih =>
      change 0 < Ordinal.omega0 ^ omegaTower n
      exact Ordinal.opow_pos _ Ordinal.omega0_pos

private theorem eps0_card_le_aleph0 : eps0.card ≤ Cardinal.aleph0 := by
  apply Ordinal.card_iSup_le (ι := ℕ) (c := Cardinal.aleph0)
  · rw [Cardinal.mk_nat]
  · intro n
    induction n with
    | zero => simp [omegaTower]
    | succ n ih =>
        have hpos : omegaTower n ≠ 0 := ne_of_gt (omegaTower_pos n)
        change (Ordinal.omega0 ^ omegaTower n).card ≤ Cardinal.aleph0
        rw [Ordinal.card_omega0_opow hpos]
        exact max_le le_rfl ih

private theorem card_lt_leastTI_of_lt_eps0 (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ : Ordinal.{0}} (hγ : γ < eps0) : γ.card < (leastTI h).card := by
  have hle : γ.card ≤ eps0.card := Ordinal.card_le_card (le_of_lt hγ)
  exact lt_of_le_of_lt (le_trans hle eps0_card_le_aleph0)
    (TI.aleph0_lt_card (leastTI_TI h))

private theorem small_Iio_of_lt_eps0 {γ : Ordinal.{0}} (hγ : γ < eps0) :
    Small.{0, 1} (Set.Iio γ) := by
  have hcardle : Cardinal.mk (Set.Iio γ) ≤ (Cardinal.aleph0 : Cardinal.{1}) := by
    rw [Ordinal.cardinalMk_Iio]
    have h1 : γ.card ≤ (Cardinal.aleph0 : Cardinal.{0}) :=
      le_trans (Ordinal.card_le_card (le_of_lt hγ)) eps0_card_le_aleph0
    simpa using (Cardinal.lift_le.mpr h1)
  have hcount : Countable (Set.Iio γ) := Cardinal.mk_le_aleph0_iff.mp hcardle
  obtain ⟨f, hf⟩ := (countable_iff_exists_injective (Set.Iio γ)).mp hcount
  exact small_of_injective hf

/-- The least initial inaccessible cardinal ordinal strictly above `β` below `leastTI`. -/
noncomputable def leastInaccAbove (h : ∃ κ : Ordinal.{0}, TI κ)
    (β : Ordinal.{0}) : Ordinal.{0} :=
  if hβ : β < leastTI h then
    WellFounded.min Ordinal.lt_wf
      {α : Ordinal.{0} | β < α ∧ α < leastTI h ∧ α.card.IsInaccessible ∧ α.card.ord = α}
      (TI.exists_inacc_cardinal_above (leastTI_TI h) hβ)
  else 0

theorem leastInaccAbove_spec (h : ∃ κ : Ordinal.{0}, TI κ)
    {β : Ordinal.{0}} (hβ : β < leastTI h) :
    β < leastInaccAbove h β ∧ leastInaccAbove h β < leastTI h ∧
      (leastInaccAbove h β).card.IsInaccessible := by
  unfold leastInaccAbove
  rw [dite_eq_left hβ]
  have h := WellFounded.prop_min Ordinal.lt_wf
    (p := fun α : Ordinal.{0} =>
      β < α ∧ α < leastTI h ∧ α.card.IsInaccessible ∧ α.card.ord = α)
    (TI.exists_inacc_cardinal_above (leastTI_TI h) hβ)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem leastInaccAbove_card_ord_eq (h : ∃ κ : Ordinal.{0}, TI κ)
    {β : Ordinal.{0}} (hβ : β < leastTI h) :
    (leastInaccAbove h β).card.ord = leastInaccAbove h β := by
  unfold leastInaccAbove
  rw [dite_eq_left hβ]
  exact (WellFounded.prop_min Ordinal.lt_wf
    (p := fun α : Ordinal.{0} =>
      β < α ∧ α < leastTI h ∧ α.card.IsInaccessible ∧ α.card.ord = α)
    (TI.exists_inacc_cardinal_above (leastTI_TI h) hβ)).2.2.2


/-- Transfinite iteration of the next inaccessible cardinal below `leastTI`. -/
noncomputable def inaccOrd (h : ∃ κ : Ordinal.{0}, TI κ) : Ordinal.{0} → Ordinal.{0}
  | γ => Ordinal.limitRecOn γ
      (leastInaccAbove h 0)
      (fun _ ih => leastInaccAbove h ih)
      (fun lam _ ih => leastInaccAbove h (⨆ β : Set.Iio lam, ih β.1 β.2))

/-- The inaccessible tower indexed by Cantor normal forms below epsilon-zero. -/
noncomputable def inacc (h : ∃ κ : Ordinal.{0}, TI κ) (α : CNFOrd) : Ordinal.{0} :=
  inaccOrd h α.val.toOrdinal

/-- The next inaccessible above the whole `CNFOrd`-indexed tower. -/
noncomputable def kappaEps0 (h : ∃ κ : Ordinal.{0}, TI κ) : Ordinal.{0} :=
  leastInaccAbove h (⨆ α : CNFOrd, inacc h α)


private theorem inaccOrd_zero (h : ∃ κ : Ordinal.{0}, TI κ) :
    inaccOrd h 0 = leastInaccAbove h 0 := by
  unfold inaccOrd
  exact Ordinal.limitRecOn_zero _ _ _

private theorem inaccOrd_add_one (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0}) :
    inaccOrd h (α + 1) = leastInaccAbove h (inaccOrd h α) := by
  unfold inaccOrd
  rw [Ordinal.limitRecOn_add_one]

private theorem inaccOrd_limit (h : ∃ κ : Ordinal.{0}, TI κ) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    inaccOrd h lam = leastInaccAbove h (⨆ β : Set.Iio lam, inaccOrd h β.1) := by
  unfold inaccOrd
  rw [Ordinal.limitRecOn_limit lam _ _ _ hlam]

/-- All iterated inaccessible values below `eps0` remain below `leastTI`. -/
theorem inaccOrd_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < eps0 → inaccOrd h γ < leastTI h := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < eps0 → inaccOrd h x < leastTI h) γ ?_ ?_ ?_
  · intro _
    rw [inaccOrd_zero]
    have h0 : (0 : Ordinal.{0}) < leastTI h :=
      lt_trans Ordinal.omega0_pos (TI.omega0_lt (leastTI_TI h))
    exact (leastInaccAbove_spec h h0).2.1
  · intro α ih hα1
    have hα : α < eps0 := lt_trans (lt_add_one α) hα1
    have hpre := ih hα
    rw [inaccOrd_add_one]
    exact (leastInaccAbove_spec h hpre).2.1
  · intro lam hlam ih hlamε
    rw [inaccOrd_limit h hlam]
    have hcardlt : lam.card < (leastTI h).card := card_lt_leastTI_of_lt_eps0 h hlamε
    have hcard : Cardinal.lift.{0, 1} (Cardinal.mk (Set.Iio lam)) <
        (Ordinal.lift.{1, 0} (leastTI h)).cof := by
      rw [← Ordinal.lift_cof, TI.cof_eq_card (leastTI_TI h), Ordinal.cardinalMk_Iio]
      rw [Cardinal.lift_id']
      exact (Cardinal.lift_lt).2 hcardlt
    have hsup : (⨆ β : Set.Iio lam, inaccOrd h β.1) < leastTI h := by
      apply Ordinal.lift_iSup_lt_of_lt_cof hcard
      intro β
      exact ih β.1 β.2 (lt_trans β.2 hlamε)
    exact (leastInaccAbove_spec h hsup).2.1


private theorem sup_inaccOrd_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ)
    {lam : Ordinal.{0}} (hlamε : lam < eps0) :
    (⨆ β : Set.Iio lam, inaccOrd h β.1) < leastTI h := by
  have hcardlt : lam.card < (leastTI h).card := card_lt_leastTI_of_lt_eps0 h hlamε
  have hcard : Cardinal.lift.{0, 1} (Cardinal.mk (Set.Iio lam)) <
      (Ordinal.lift.{1, 0} (leastTI h)).cof := by
    rw [← Ordinal.lift_cof, TI.cof_eq_card (leastTI_TI h), Ordinal.cardinalMk_Iio]
    rw [Cardinal.lift_id']
    exact (Cardinal.lift_lt).2 hcardlt
  apply Ordinal.lift_iSup_lt_of_lt_cof hcard
  intro β
  exact inaccOrd_lt_leastTI h β.1 (lt_trans β.2 hlamε)

/-- `inaccOrd` strictly dominates the identity and is strictly monotone below `eps0`. -/
theorem inaccOrd_pos_and_strictMono (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < eps0 →
      γ < inaccOrd h γ ∧ ∀ β < γ, inaccOrd h β < inaccOrd h γ := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < eps0 → x < inaccOrd h x ∧
      ∀ β < x, inaccOrd h β < inaccOrd h x) γ ?_ ?_ ?_
  · intro _
    have h0 : (0 : Ordinal.{0}) < leastTI h :=
      lt_trans Ordinal.omega0_pos (TI.omega0_lt (leastTI_TI h))
    constructor
    · rw [inaccOrd_zero]
      exact (leastInaccAbove_spec h h0).1
    · intro β hβ
      exact (not_lt_of_ge (zero_le : (0 : Ordinal.{0}) ≤ β) hβ).elim
  · intro α ih hα1
    have hα : α < eps0 := lt_trans (lt_add_one α) hα1
    rcases ih hα with ⟨hαpos, hαmono⟩
    rw [inaccOrd_add_one]
    have hspec := leastInaccAbove_spec h
      (inaccOrd_lt_leastTI h α hα)
    constructor
    · have hsuccle : α + 1 ≤ inaccOrd h α := by
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hαpos
      exact lt_of_le_of_lt hsuccle hspec.1
    · intro β hβγ
      have hβγ' : β < Order.succ α := by
        rw [Order.succ_eq_add_one]
        exact hβγ
      have hβle : β ≤ α := Order.le_of_lt_succ hβγ'
      rcases lt_or_eq_of_le hβle with hβα | rfl
      · exact lt_trans (hαmono β hβα) hspec.1
      · exact hspec.1
  · intro lam hlam ih hlamε
    have : Small.{0, 1} (Set.Iio lam) := small_Iio_of_lt_eps0 hlamε
    rw [inaccOrd_limit h hlam]
    have hsup := sup_inaccOrd_lt_leastTI h hlamε
    have hspec := leastInaccAbove_spec h hsup
    constructor
    · have hlesup : lam ≤ ⨆ β : Set.Iio lam, inaccOrd h β.1 := by
        by_contra hnot
        have hsuplt : (⨆ β : Set.Iio lam, inaccOrd h β.1) < lam :=
          lt_of_not_ge hnot
        have hsucc_lt : Order.succ (⨆ β : Set.Iio lam, inaccOrd h β.1) < lam :=
          hlam.succ_lt hsuplt
        let bb : Set.Iio lam := ⟨Order.succ (⨆ β : Set.Iio lam, inaccOrd h β.1), hsucc_lt⟩
        have hbpos := (ih bb.1 bb.2 (lt_trans bb.2 hlamε)).1
        have hle : inaccOrd h bb.1 ≤ ⨆ β : Set.Iio lam, inaccOrd h β.1 :=
          Ordinal.le_iSup (fun β : Set.Iio lam => inaccOrd h β.1) bb
        have hloop : Order.succ (⨆ β : Set.Iio lam, inaccOrd h β.1) <
            (⨆ β : Set.Iio lam, inaccOrd h β.1) := lt_of_lt_of_le hbpos hle
        exact (lt_asymm hloop (Order.lt_succ _)).elim
      exact lt_of_le_of_lt hlesup hspec.1
    · intro β hβ
      have hle : inaccOrd h β ≤ ⨆ γ : Set.Iio lam, inaccOrd h γ.1 :=
        Ordinal.le_iSup (fun γ : Set.Iio lam => inaccOrd h γ.1) ⟨β, hβ⟩
      exact lt_of_le_of_lt hle hspec.1

theorem inaccOrd_strictMono (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ {β₁ β₂ : Ordinal.{0}}, β₁ < β₂ → β₂ < eps0 →
      inaccOrd h β₁ < inaccOrd h β₂ := by
  intro β₁ β₂ hβ hβeps
  exact (inaccOrd_pos_and_strictMono h β₂ hβeps).2 β₁ hβ


/-- Every CNF code denotes an ordinal below `eps0`. -/
theorem cnf_toOrdinal_lt_eps0 (α : CNFOrd) : α.val.toOrdinal < eps0 := by
  rcases cnf_toOrdinal_lt_omegaTower α with ⟨n, hn⟩
  exact lt_of_lt_of_le hn (Ordinal.le_iSup (fun k : ℕ => omegaTower k) n)

/-- The inaccessible tower is strictly increasing on `CNFOrd`. -/
theorem inacc_strictMono (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ {α β : CNFOrd}, α < β → inacc h α < inacc h β := by
  intro α β hαβ
  have hlt : α.val.toOrdinal < β.val.toOrdinal := (cnf_lt_iff_toOrdinal_lt α β).1 hαβ
  exact inaccOrd_strictMono h hlt (cnf_toOrdinal_lt_eps0 β)

private theorem iSup_inacc_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) :
    (⨆ α : CNFOrd, inacc h α) < leastTI h := by
  have hcount : Countable CNFOrd := cnfOfNat_surjective.countable
  have hcard : Cardinal.mk CNFOrd ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hcount
  have hcardcof : Cardinal.mk CNFOrd < (leastTI h).cof := by
    rw [TI.cof_eq_card (leastTI_TI h)]
    exact lt_of_le_of_lt hcard (TI.aleph0_lt_card (leastTI_TI h))
  apply Ordinal.iSup_lt_of_lt_cof hcardcof
  intro α
  exact inaccOrd_lt_leastTI h α.val.toOrdinal (cnf_toOrdinal_lt_eps0 α)

theorem inacc_lt_kappaEps0 (h : ∃ κ : Ordinal.{0}, TI κ) (α : CNFOrd) :
    inacc h α < kappaEps0 h := by
  have hsup := iSup_inacc_lt_leastTI h
  exact lt_of_le_of_lt (Ordinal.le_iSup (fun β : CNFOrd => inacc h β) α)
    (leastInaccAbove_spec h hsup).1

theorem kappaEps0_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) :
    kappaEps0 h < leastTI h :=
  (leastInaccAbove_spec h (iSup_inacc_lt_leastTI h)).2.1

theorem kappaEps0_isInaccessible (h : ∃ κ : Ordinal.{0}, TI κ) :
    (kappaEps0 h).card.IsInaccessible :=
  (leastInaccAbove_spec h (iSup_inacc_lt_leastTI h)).2.2


theorem kappaEps0_card_ord_eq (h : ∃ κ : Ordinal.{0}, TI κ) :
    (kappaEps0 h).card.ord = kappaEps0 h :=
  leastInaccAbove_card_ord_eq h (iSup_inacc_lt_leastTI h)

theorem kappaEps0_isSuccLimit (h : ∃ κ : Ordinal.{0}, TI κ) :
    Order.IsSuccLimit (kappaEps0 h) := by
  rw [← kappaEps0_card_ord_eq h]
  exact Cardinal.isSuccLimit_ord
    (le_of_lt (Cardinal.isInaccessible_def.mp (kappaEps0_isInaccessible h)).1)


theorem eps0_lt_kappaEps0 (h : ∃ κ : Ordinal.{0}, TI κ) :
    eps0 < kappaEps0 h := by
  by_contra hnot
  have hle : kappaEps0 h ≤ eps0 := le_of_not_gt hnot
  have hcardle : (kappaEps0 h).card ≤ eps0.card := Ordinal.card_le_card hle
  have hle2 : (kappaEps0 h).card ≤ Cardinal.aleph0 :=
    le_trans hcardle eps0_card_le_aleph0
  exact (not_lt_of_ge hle2)
    (Cardinal.isInaccessible_def.mp (kappaEps0_isInaccessible h)).1

theorem inaccOrd_card_isInaccessible (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < eps0 → (inaccOrd h γ).card.IsInaccessible := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < eps0 → (inaccOrd h x).card.IsInaccessible) γ ?_ ?_ ?_
  · intro _
    rw [inaccOrd_zero]
    have h0 : (0 : Ordinal.{0}) < leastTI h :=
      lt_trans Ordinal.omega0_pos (TI.omega0_lt (leastTI_TI h))
    exact (leastInaccAbove_spec h h0).2.2
  · intro α ih hα1
    have hα : α < eps0 := lt_trans (lt_add_one α) hα1
    rw [inaccOrd_add_one]
    exact (leastInaccAbove_spec h (inaccOrd_lt_leastTI h α hα)).2.2
  · intro lam hlam ih hlamε
    rw [inaccOrd_limit h hlam]
    exact (leastInaccAbove_spec h (sup_inaccOrd_lt_leastTI h hlamε)).2.2

private theorem omega0_lt_of_card_inaccessible_aux {γ : Ordinal.{0}}
    (hcard : γ.card.IsInaccessible) : Ordinal.omega0 < γ := by
  by_contra hnot
  have hle : γ ≤ Ordinal.omega0 := le_of_not_gt hnot
  have hcle : γ.card ≤ Cardinal.aleph0 := by
    simpa [Ordinal.card_omega0] using Ordinal.card_le_card hle
  exact (not_lt_of_ge hcle) (Cardinal.isInaccessible_def.mp hcard).1

theorem omega0_lt_inaccOrd (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ : Ordinal.{0}} (hγ : γ < eps0) : Ordinal.omega0 < inaccOrd h γ :=
  omega0_lt_of_card_inaccessible_aux (inaccOrd_card_isInaccessible h γ hγ)

theorem omega0_lt_inacc (h : ∃ κ : Ordinal.{0}, TI κ) (α : CNFOrd) :
    Ordinal.omega0 < inacc h α :=
  omega0_lt_inaccOrd h (cnf_toOrdinal_lt_eps0 α)


theorem inaccOrd_lt_kappaEps0 (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ : Ordinal.{0}} (hγ : γ < eps0) : inaccOrd h γ < kappaEps0 h := by
  rcases exists_cnfOrd_of_lt_eps0 γ hγ with ⟨α, hα⟩
  rw [← hα]
  exact inacc_lt_kappaEps0 h α


theorem inaccOrd_card_ord_eq (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < eps0 → (inaccOrd h γ).card.ord = inaccOrd h γ := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < eps0 → (inaccOrd h x).card.ord = inaccOrd h x) γ ?_ ?_ ?_
  · intro _
    rw [inaccOrd_zero]
    have h0 : (0 : Ordinal.{0}) < leastTI h :=
      lt_trans Ordinal.omega0_pos (TI.omega0_lt (leastTI_TI h))
    exact leastInaccAbove_card_ord_eq h h0
  · intro α ih hα1
    have hα : α < eps0 := lt_trans (lt_add_one α) hα1
    rw [inaccOrd_add_one]
    exact leastInaccAbove_card_ord_eq h (inaccOrd_lt_leastTI h α hα)
  · intro lam hlam ih hlamε
    rw [inaccOrd_limit h hlam]
    exact leastInaccAbove_card_ord_eq h (sup_inaccOrd_lt_leastTI h hlamε)

theorem inacc_card_ord_eq (h : ∃ κ : Ordinal.{0}, TI κ) (α : CNFOrd) :
    (inacc h α).card.ord = inacc h α :=
  inaccOrd_card_ord_eq h α.val.toOrdinal (cnf_toOrdinal_lt_eps0 α)

theorem card_lt_leastTI_of_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ : Ordinal.{0}} (hγ : γ < leastTI h) : γ.card < (leastTI h).card := by
  rcases lt_or_eq_of_le (Ordinal.card_le_card (le_of_lt hγ)) with hlt | heq
  · exact hlt
  · exfalso
    have hord : (leastTI h).card.ord ≤ γ := by
      rw [← heq]
      exact Cardinal.ord_card_le γ
    rw [TI.card_ord_eq (leastTI_TI h)] at hord
    exact not_lt_of_ge hord hγ
private theorem inaccOrd_zero' (h : ∃ κ : Ordinal.{0}, TI κ) :
    inaccOrd h 0 = leastInaccAbove h 0 := by
  unfold inaccOrd
  exact Ordinal.limitRecOn_zero _ _ _
private theorem inaccOrd_add_one' (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0}) :
    inaccOrd h (α + 1) = leastInaccAbove h (inaccOrd h α) := by
  unfold inaccOrd
  rw [Ordinal.limitRecOn_add_one]
private theorem inaccOrd_limit' (h : ∃ κ : Ordinal.{0}, TI κ) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    inaccOrd h lam = leastInaccAbove h (⨆ β : Set.Iio lam, inaccOrd h β.1) := by
  unfold inaccOrd
  rw [Ordinal.limitRecOn_limit lam _ _ _ hlam]
theorem inaccOrd_lt_leastTI_all (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < leastTI h → inaccOrd h γ < leastTI h := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < leastTI h → inaccOrd h x < leastTI h) γ ?_ ?_ ?_
  · intro _
    rw [inaccOrd_zero']
    exact (leastInaccAbove_spec h (leastTI_pos h)).2.1
  · intro α ih hα1
    have hα : α < leastTI h := lt_trans (lt_add_one α) hα1
    rw [inaccOrd_add_one']
    exact (leastInaccAbove_spec h (ih hα)).2.1
  · intro lam hlam ih hlamlt
    rw [inaccOrd_limit' h hlam]
    have hcardlt : lam.card < (leastTI h).card := card_lt_leastTI_of_lt_leastTI h hlamlt
    have hcard : Cardinal.lift.{0, 1} (Cardinal.mk (Set.Iio lam)) <
        (Ordinal.lift.{1, 0} (leastTI h)).cof := by
      rw [← Ordinal.lift_cof, TI.cof_eq_card (leastTI_TI h), Ordinal.cardinalMk_Iio]
      rw [Cardinal.lift_id']
      exact (Cardinal.lift_lt).2 hcardlt
    have hsup : (⨆ β : Set.Iio lam, inaccOrd h β.1) < leastTI h := by
      apply Ordinal.lift_iSup_lt_of_lt_cof hcard
      intro β
      exact ih β.1 β.2 (lt_trans β.2 hlamlt)
    exact (leastInaccAbove_spec h hsup).2.1
private theorem sup_inaccOrd_lt_leastTI_all (h : ∃ κ : Ordinal.{0}, TI κ)
    {lam : Ordinal.{0}} (hlam : lam < leastTI h) :
    (⨆ β : Set.Iio lam, inaccOrd h β.1) < leastTI h := by
  have hcardlt : lam.card < (leastTI h).card := card_lt_leastTI_of_lt_leastTI h hlam
  have hcard : Cardinal.lift.{0, 1} (Cardinal.mk (Set.Iio lam)) <
      (Ordinal.lift.{1, 0} (leastTI h)).cof := by
    rw [← Ordinal.lift_cof, TI.cof_eq_card (leastTI_TI h), Ordinal.cardinalMk_Iio]
    rw [Cardinal.lift_id']
    exact (Cardinal.lift_lt).2 hcardlt
  apply Ordinal.lift_iSup_lt_of_lt_cof hcard
  intro β
  exact inaccOrd_lt_leastTI_all h β.1 (lt_trans β.2 hlam)
theorem inaccOrd_pos_and_strictMono_all (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < leastTI h →
      γ < inaccOrd h γ ∧ ∀ β < γ, inaccOrd h β < inaccOrd h γ := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < leastTI h → x < inaccOrd h x ∧
      ∀ β < x, inaccOrd h β < inaccOrd h x) γ ?_ ?_ ?_
  · intro _
    constructor
    · rw [inaccOrd_zero']
      exact (leastInaccAbove_spec h (leastTI_pos h)).1
    · intro β hβ
      exact (not_lt_of_ge (zero_le : (0 : Ordinal.{0}) ≤ β) hβ).elim
  · intro α ih hα1
    have hα : α < leastTI h := lt_trans (lt_add_one α) hα1
    rcases ih hα with ⟨hαpos, hαmono⟩
    rw [inaccOrd_add_one']
    have hspec := leastInaccAbove_spec h (inaccOrd_lt_leastTI_all h α hα)
    constructor
    · have hsuccle : α + 1 ≤ inaccOrd h α := by
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hαpos
      exact lt_of_le_of_lt hsuccle hspec.1
    · intro β hβγ
      have hβγ' : β < Order.succ α := by
        rw [Order.succ_eq_add_one]
        exact hβγ
      have hβle : β ≤ α := Order.le_of_lt_succ hβγ'
      rcases lt_or_eq_of_le hβle with hβα | rfl
      · exact lt_trans (hαmono β hβα) hspec.1
      · exact hspec.1
  · intro lam hlam ih hlamlt
    have : Small.{0, 1} (Set.Iio lam) := inferInstance
    rw [inaccOrd_limit' h hlam]
    have hsup := sup_inaccOrd_lt_leastTI_all h hlamlt
    have hspec := leastInaccAbove_spec h hsup
    constructor
    · have hlesup : lam ≤ ⨆ β : Set.Iio lam, inaccOrd h β.1 := by
        by_contra hnot
        have hsuplt : (⨆ β : Set.Iio lam, inaccOrd h β.1) < lam :=
          lt_of_not_ge hnot
        have hsucc_lt : Order.succ (⨆ β : Set.Iio lam, inaccOrd h β.1) < lam :=
          hlam.succ_lt hsuplt
        let bb : Set.Iio lam := ⟨Order.succ (⨆ β : Set.Iio lam, inaccOrd h β.1), hsucc_lt⟩
        have hbpos := (ih bb.1 bb.2 (lt_trans bb.2 hlamlt)).1
        have hle : inaccOrd h bb.1 ≤ ⨆ β : Set.Iio lam, inaccOrd h β.1 :=
          Ordinal.le_iSup (fun β : Set.Iio lam => inaccOrd h β.1) bb
        have hloop : Order.succ (⨆ β : Set.Iio lam, inaccOrd h β.1) <
            (⨆ β : Set.Iio lam, inaccOrd h β.1) := lt_of_lt_of_le hbpos hle
        exact (lt_asymm hloop (Order.lt_succ _)).elim
      exact lt_of_le_of_lt hlesup hspec.1
    · intro β hβ
      have hle : inaccOrd h β ≤ ⨆ γ : Set.Iio lam, inaccOrd h γ.1 :=
        Ordinal.le_iSup (fun γ : Set.Iio lam => inaccOrd h γ.1) ⟨β, hβ⟩
      exact lt_of_le_of_lt hle hspec.1
theorem inaccOrd_strictMono_all (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ {β₁ β₂ : Ordinal.{0}}, β₁ < β₂ → β₂ < leastTI h →
      inaccOrd h β₁ < inaccOrd h β₂ := by
  intro β₁ β₂ hβ hβlt
  exact (inaccOrd_pos_and_strictMono_all h β₂ hβlt).2 β₁ hβ
theorem inaccOrd_card_isInaccessible_all (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < leastTI h → (inaccOrd h γ).card.IsInaccessible := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < leastTI h → (inaccOrd h x).card.IsInaccessible) γ ?_ ?_ ?_
  · intro _
    rw [inaccOrd_zero']
    exact (leastInaccAbove_spec h (leastTI_pos h)).2.2
  · intro α ih hα1
    have hα : α < leastTI h := lt_trans (lt_add_one α) hα1
    rw [inaccOrd_add_one']
    exact (leastInaccAbove_spec h (inaccOrd_lt_leastTI_all h α hα)).2.2
  · intro lam hlam ih hlamlt
    rw [inaccOrd_limit' h hlam]
    exact (leastInaccAbove_spec h (sup_inaccOrd_lt_leastTI_all h hlamlt)).2.2
theorem inaccOrd_card_ord_eq_all (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < leastTI h → (inaccOrd h γ).card.ord = inaccOrd h γ := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < leastTI h → (inaccOrd h x).card.ord = inaccOrd h x) γ ?_ ?_ ?_
  · intro _
    rw [inaccOrd_zero']
    exact leastInaccAbove_card_ord_eq h (leastTI_pos h)
  · intro α ih hα1
    have hα : α < leastTI h := lt_trans (lt_add_one α) hα1
    rw [inaccOrd_add_one']
    exact leastInaccAbove_card_ord_eq h (inaccOrd_lt_leastTI_all h α hα)
  · intro lam hlam ih hlamlt
    rw [inaccOrd_limit' h hlam]
    exact leastInaccAbove_card_ord_eq h (sup_inaccOrd_lt_leastTI_all h hlamlt)
/-- Disambiguated alias for the Garden inaccessible tower `λ_α` (`LEVEL4_SPEC §1.1`). -/
noncomputable abbrev gardenInacc (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0}) : Ordinal.{0} :=
  inaccOrd h α

theorem isSuccLimit_eps0 : Order.IsSuccLimit eps0 := by
  have hpos : (0 : Ordinal.{0}) < eps0 := lt_trans Ordinal.omega0_pos
    (by
      have h1 : Ordinal.omega0 < omegaTower 2 := by
        have : Ordinal.omega0 ^ (1 : Ordinal.{0}) < Ordinal.omega0 ^ Ordinal.omega0 :=
          (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 Ordinal.one_lt_omega0
        simpa [omegaTower] using this
      exact lt_of_lt_of_le h1 (Ordinal.le_iSup omegaTower 2))
  refine ⟨fun hmin => not_lt_of_ge (hmin (zero_le : (0 : Ordinal.{0}) ≤ eps0)) hpos, ?_⟩
  intro b hb
  have hlt : b < eps0 := hb.lt
  have hpow_lt : Ordinal.omega0 ^ b < eps0 := by
    rw [eps0, Ordinal.lt_iSup_iff] at hlt ⊢
    rcases hlt with ⟨n, hn⟩
    exact ⟨n + 1, (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hn⟩
  have hsucc_lt : Order.succ b < eps0 := by
    have hbp : b < Ordinal.omega0 ^ b := lt_opow_of_lt_eps0 hlt
    have hle : Order.succ b ≤ Ordinal.omega0 ^ b := Order.succ_le_of_lt hbp
    exact lt_of_le_of_lt hle hpow_lt
  have heq : Order.succ b = eps0 := hb.succ_eq
  rw [heq] at hsucc_lt
  exact (lt_irrefl eps0) hsucc_lt

theorem inaccOrd_eps0_eq_kappaEps0 (h : ∃ κ : Ordinal.{0}, TI κ) :
    inaccOrd h eps0 = kappaEps0 h := by
  rw [inaccOrd_limit' h isSuccLimit_eps0, kappaEps0]
  congr 1
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro β
    rcases exists_cnfOrd_of_lt_eps0 β.1 β.2 with ⟨c, hc⟩
    have : inaccOrd h β.1 = inacc h c := by simp [inacc, hc]
    rw [this]
    exact Ordinal.le_iSup (inacc h) c
  · apply Ordinal.iSup_le
    intro c
    exact Ordinal.le_iSup (fun β : Set.Iio eps0 => inaccOrd h β.1)
      ⟨c.val.toOrdinal, cnf_toOrdinal_lt_eps0 c⟩

end Kether.Garden
