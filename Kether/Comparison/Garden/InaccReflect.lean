/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.LeastTI
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.ZFC.Cardinal

/-!
# Reflection of strong inaccessibility below a TI ordinal

Adapts the three-in-one reflection sentence phiInacc directly to
Kether.TI.{0} and Kether.LeastTI, proving TI.exists_inacc_above and
TI.exists_inacc_cardinal_above.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

namespace Kether.Garden


namespace ChoraTI

open Ordinal

/-- An ordinal predecessor bound for a function on a set in `V_α`. -/
def BoundedOnRank (α : Ordinal.{0}) : Prop :=
  ∀ (B : ZFSet.{0}), B ∈ ZFSet.vonNeumann α →
    ∀ (f : {x // x ∈ B} → {γ : Ordinal.{0} // γ < α}),
      ∃ β < α, ∀ x, (f x).val < β

private theorem mem_vonNeumann_of_mem {γ : Ordinal.{0}} {x y : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) (hy : y ∈ x) :
    y ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann] at hx ⊢
  exact lt_trans (ZFSet.rank_lt_of_mem hy) hx

private theorem vonNeumann_mem_of_lt {α β : Ordinal.{0}} (h : α < β) :
    ZFSet.vonNeumann α ∈ ZFSet.vonNeumann β := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
  exact h

private theorem lt_of_vonNeumann_mem {α β : Ordinal.{0}}
    (h : ZFSet.vonNeumann α ∈ ZFSet.vonNeumann β) : α < β := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann] at h
  exact h

private theorem mem_add_two {γ : Ordinal.{0}} {x : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) :
    x ∈ ZFSet.vonNeumann (γ + (2 : Ordinal.{0})) := by
  exact ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hx

private theorem mk_lt_cof_of_bounded {α : Ordinal.{0}}
    (hα : Ordinal.omega0 < α) (hbdd : BoundedOnRank α)
    {B : ZFSet.{0}} (hB : B ∈ ZFSet.vonNeumann α) :
    Cardinal.mk {x // x ∈ B} < Cardinal.lift.{1, 0} α.cof := by
  by_contra hnot
  have hle : Cardinal.lift.{1, 0} α.cof ≤ Cardinal.mk {x // x ∈ B} :=
    le_of_not_gt hnot
  obtain ⟨S, hScof, hmkS⟩ := Order.exists_cof_eq (Set.Iio α)
  have hScofEq : Cardinal.mk S = Cardinal.lift.{1, 0} α.cof := by
    rw [hmkS, Ordinal.cof_Iio, ← Ordinal.lift_cof]
  have hleS : Cardinal.mk S ≤ Cardinal.mk {x // x ∈ B} := by
    rwa [hScofEq]
  rcases (Cardinal.le_def S {x // x ∈ B}).mp hleS with ⟨e⟩
  let f0 : {x // x ∈ B} → Ordinal.{0} :=
    Function.extend e (fun s : S => (s.val : Ordinal.{0})) (fun _ => 0)
  have hfval : ∀ s : S, f0 (e s) = (s.val : Ordinal.{0}) := by
    intro s
    exact Function.Injective.extend_apply e.injective _ _ s
  have hf0 : ∀ x, f0 x < α := by
    intro x
    by_cases hx : ∃ s : S, e s = x
    · rcases hx with ⟨s, rfl⟩
      rw [hfval s]
      exact s.val.property
    · have hzero : f0 x = 0 := by
        dsimp [f0]
        exact Function.extend_apply' _ _ x hx
      rw [hzero]
      exact lt_trans Ordinal.omega0_pos hα
  let f : {x // x ∈ B} → {γ : Ordinal.{0} // γ < α} := fun x => ⟨f0 x, hf0 x⟩
  have hfval' : ∀ s : S, (f (e s)).val = (s.val : Ordinal.{0}) := hfval
  rcases hbdd B hB f with ⟨β, hβα, hbound⟩
  rcases hScof (⟨β, hβα⟩ : Set.Iio α) with ⟨s, hsS, hleβs⟩
  let ss : S := ⟨s, hsS⟩
  have hlt : (f (e ss)).val < β := hbound (e ss)
  rw [hfval' ss] at hlt
  exact (not_le_of_gt hlt) hleβs

private theorem card_lt_cof_of_bounded {α : Ordinal.{0}}
    (hα : Ordinal.omega0 < α) (hbdd : BoundedOnRank α)
    {B : ZFSet.{0}} (hB : B ∈ ZFSet.vonNeumann α) :
    B.card < α.cof := by
  have h := mk_lt_cof_of_bounded hα hbdd hB
  rw [ZFSet.cardinalMk_coe_sort] at h
  exact Cardinal.lift_lt.mp h

private theorem ord_card_lt_cof_of_bounded {α : Ordinal.{0}}
    (hα : Ordinal.omega0 < α) (hbdd : BoundedOnRank α)
    {β : Ordinal.{0}} (hβ : β < α) :
    β.card < α.cof := by
  have hV : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann α :=
    vonNeumann_mem_of_lt hβ
  exact lt_of_le_of_lt (Ordinal.card_le_card_vonNeumann β)
    (card_lt_cof_of_bounded hα hbdd hV)

private theorem cof_ord_eq_of_bounded {α : Ordinal.{0}}
    (hα : Ordinal.omega0 < α) (hbdd : BoundedOnRank α) :
    α.cof.ord = α := by
  apply le_antisymm (Ordinal.ord_cof_le α)
  by_contra hnot
  have hlt : α.cof.ord < α := lt_of_not_ge hnot
  have h := ord_card_lt_cof_of_bounded hα hbdd hlt
  rw [Cardinal.card_ord] at h
  exact (lt_irrefl _) h

private theorem cof_eq_card_of_bounded {α : Ordinal.{0}}
    (hα : Ordinal.omega0 < α) (hbdd : BoundedOnRank α) :
    α.cof = α.card := by
  rw [← Cardinal.card_ord α.cof, cof_ord_eq_of_bounded hα hbdd]

private theorem card_ord_eq_of_bounded {α : Ordinal.{0}}
    (hα : Ordinal.omega0 < α) (hbdd : BoundedOnRank α) :
    α.card.ord = α := by
  rw [← cof_eq_card_of_bounded hα hbdd]
  exact cof_ord_eq_of_bounded hα hbdd

private theorem aleph0_lt_card_of_bounded {α : Ordinal.{0}}
    (hα : Ordinal.omega0 < α) (hbdd : BoundedOnRank α) :
    Cardinal.aleph0 < α.card := by
  have h := ord_card_lt_cof_of_bounded hα hbdd hα
  rw [Ordinal.card_omega0, cof_eq_card_of_bounded hα hbdd] at h
  exact h

private theorem add_omega0_lt_of_bounded {α : Ordinal.{0}}
    (hα : Ordinal.omega0 < α) (hbdd : BoundedOnRank α)
    {β : Ordinal.{0}} (hβ : β < α) : β + Ordinal.omega0 < α := by
  by_contra hnot
  have hle : α ≤ β + Ordinal.omega0 := le_of_not_gt hnot
  have hcardle : α.card ≤ (β + Ordinal.omega0).card := Ordinal.card_le_card hle
  have hsum : (β + Ordinal.omega0).card = β.card + Cardinal.aleph0 := by
    rw [Ordinal.card_add, Ordinal.card_omega0]
  rw [hsum] at hcardle
  have hβcard : β.card < α.card := by
    have h := ord_card_lt_cof_of_bounded hα hbdd hβ
    rwa [cof_eq_card_of_bounded hα hbdd] at h
  have hc : Cardinal.aleph0 ≤ α.card := (aleph0_lt_card_of_bounded hα hbdd).le
  have hsum_lt : β.card + Cardinal.aleph0 < α.card :=
    Cardinal.add_lt_of_lt hc hβcard (aleph0_lt_card_of_bounded hα hbdd)
  exact (not_lt_of_ge hcardle) hsum_lt

/-- A limit ordinal with the boundedness property has inaccessible cardinal. -/
theorem isInaccessible_of_bounded {α : Ordinal.{0}}
    (hlim : Order.IsSuccLimit α) (hα : Ordinal.omega0 < α)
    (hbdd : BoundedOnRank α) : Cardinal.IsInaccessible α.card := by
  refine Cardinal.isInaccessible_def.mpr ⟨?_, ?_, ?_⟩
  · exact aleph0_lt_card_of_bounded hα hbdd
  · refine ⟨(aleph0_lt_card_of_bounded hα hbdd).le, ?_⟩
    simp [card_ord_eq_of_bounded hα hbdd, cof_eq_card_of_bounded hα hbdd]
  · refine ⟨?_, ?_⟩
    · have h0 : (0 : Cardinal.{0}) < α.card := by
        exact lt_of_le_of_lt (by simp) (aleph0_lt_card_of_bounded hα hbdd)
      exact h0.ne'
    · intro μ hμ
      let β : Ordinal.{0} := μ.ord
      have hβcard : β.card = μ := Cardinal.card_ord μ
      have hβlt : β < α := by
        rw [← card_ord_eq_of_bounded hα hbdd]
        exact Cardinal.lt_ord.mpr (by simpa [β] using hμ)
      have hβ1 : β + 1 < α := by
        have := hlim.succ_lt hβlt
        simpa [Order.succ_eq_add_one] using this
      let B : ZFSet.{0} := ZFSet.vonNeumann (β + 1)
      have hB : B ∈ ZFSet.vonNeumann α := vonNeumann_mem_of_lt hβ1
      have hle : (2 : Cardinal.{0}) ^ μ ≤ B.card := by
        have hv : β.card ≤ (ZFSet.vonNeumann β).card :=
          Ordinal.card_le_card_vonNeumann β
        have hpow : (2 : Cardinal.{0}) ^ β.card ≤
            (2 : Cardinal.{0}) ^ (ZFSet.vonNeumann β).card :=
          Cardinal.power_le_power_left (by simp) hv
        have hBeq : B.card = (2 : Cardinal.{0}) ^ (ZFSet.vonNeumann β).card := by
          dsimp [B]
          rw [ZFSet.vonNeumann_add_one, ZFSet.card_powerset]
        rw [hβcard] at hpow
        rw [hBeq]
        exact hpow
      have hBlt : B.card < α.card := by
        simpa [cof_eq_card_of_bounded hα hbdd] using
          card_lt_cof_of_bounded hα hbdd hB
      exact lt_of_le_of_lt hle hBlt

end ChoraTI

theorem isInaccessible_of_bounded {α : Ordinal.{0}}
    (hlim : Order.IsSuccLimit α) (hα : Ordinal.omega0 < α)
    (hbdd : ChoraTI.BoundedOnRank α) : Cardinal.IsInaccessible α.card :=
  ChoraTI.isInaccessible_of_bounded hlim hα hbdd

theorem TI.cof_eq_card {κ : Ordinal.{0}} (hκ : Kether.TI κ) : κ.cof = κ.card := by
  have hreg := hκ.isRegular
  have hord := hκ.card_ord_eq
  simpa [hord] using hreg.cof_ord

theorem TI.omega0_lt {κ : Ordinal.{0}} (hκ : Kether.TI κ) : Ordinal.omega0 < κ := by
  by_contra hnot
  have hle : κ ≤ Ordinal.omega0 := le_of_not_gt hnot
  have hcle : κ.card ≤ Cardinal.aleph0 := by
    simpa [Ordinal.card_omega0] using Ordinal.card_le_card hle
  exact not_lt_of_ge hcle hκ.aleph0_lt_card

private theorem vonNeumann_mem_vonNeumann_of_lt {α β : Ordinal.{0}} (h : α < β) :
    ZFSet.vonNeumann α ∈ ZFSet.vonNeumann β := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
  exact h

private theorem add_one_lt_add_two (α : Ordinal.{0}) :
    α + (1 : Ordinal.{0}) < α + (2 : Ordinal.{0}) := by
  rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, ← add_assoc]
  exact lt_add_one (α + 1)

/-! ## The three-in-one reflection sentence -/

open Ordinal

def inVForm : ReflFormula 1 :=
  .ex (.ex (.conj (.mem 0 1) (.mem 1 2)))

def inVAt {n : ℕ} (i : Fin n) : ReflFormula n :=
  inVForm.reindex (fun _ : Fin 1 => i)

def isPairForm : ReflFormula 3 :=
  .all (.iff (.mem 3 0)
    (.disj
      (.all (.iff (.mem 4 3) (.eq 4 1)))
      (.all (.iff (.mem 4 3) (.disj (.eq 4 1) (.eq 4 2))))))

private theorem mem_of_mem_vonNeumann {γ : Ordinal.{0}} {x y : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) (hy : y ∈ x) :
    y ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann] at hx ⊢
  exact lt_trans (ZFSet.rank_lt_of_mem hy) hx

private theorem singleton_form_iff {γ : Ordinal.{0}} {u : ZFSet.{0}} {b : RankModel γ}
    (hu : u ∈ ZFSet.vonNeumann γ) :
    (∀ (a : ZFSet.{0}) (ha : a ∈ ZFSet.vonNeumann γ),
        a ∈ u ↔ (⟨a, ha⟩ : RankModel γ) = b) ↔ u = {b.val} := by
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      rw [ZFSet.mem_singleton]
      have hxV := mem_of_mem_vonNeumann hu hx
      have heq : (⟨x, hxV⟩ : RankModel γ) = b := (h x hxV).1 hx
      exact congrArg Subtype.val heq
    · intro hx
      rw [ZFSet.mem_singleton] at hx
      have hb : b.val ∈ u := (h b.val b.property).2 (Subtype.ext rfl)
      rwa [hx]
  · intro h a ha
    rw [h, ZFSet.mem_singleton]
    constructor
    · intro hx
      exact Subtype.ext hx
    · intro hx
      exact congrArg Subtype.val hx

private theorem pair_form_iff {γ : Ordinal.{0}} {u : ZFSet.{0}} {b c : RankModel γ}
    (hu : u ∈ ZFSet.vonNeumann γ) :
    (∀ (a : ZFSet.{0}) (ha : a ∈ ZFSet.vonNeumann γ),
        a ∈ u ↔ (⟨a, ha⟩ : RankModel γ) = b ∨ (⟨a, ha⟩ : RankModel γ) = c) ↔
      u = {b.val, c.val} := by
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      have hxV := mem_of_mem_vonNeumann hu hx
      rw [ZFSet.mem_pair]
      rcases (h x hxV).1 hx with hxb | hxc
      · left
        exact congrArg Subtype.val hxb
      · right
        exact congrArg Subtype.val hxc
    · intro hx
      rw [ZFSet.mem_pair] at hx
      rcases hx with hxb | hxc
      · have : (⟨b.val, b.property⟩ : RankModel γ) = b := Subtype.ext rfl
        have hbm : b.val ∈ u := (h b.val b.property).2 (Or.inl this)
        rwa [hxb]
      · have : (⟨c.val, c.property⟩ : RankModel γ) = c := Subtype.ext rfl
        have hcm : c.val ∈ u := (h c.val c.property).2 (Or.inr this)
        rwa [hxc]
  · intro h a ha
    rw [h, ZFSet.mem_pair]
    constructor
    · intro hx
      rcases hx with hxb | hxc
      · exact Or.inl (Subtype.ext hxb)
      · exact Or.inr (Subtype.ext hxc)
    · intro hx
      rcases hx with hxb | hxc
      · left
        exact congrArg Subtype.val hxb
      · right
        exact congrArg Subtype.val hxc

private theorem add_nat_lt_add_nat_of_lt {a b : Ordinal.{0}} (n : ℕ) (h : a < b) :
    a + (n : Ordinal.{0}) < b + (n : Ordinal.{0}) := by
  by_contra hnot
  have hle : b + (n : Ordinal.{0}) ≤ a + (n : Ordinal.{0}) := le_of_not_gt hnot
  have hba : b ≤ a := (Ordinal.add_le_add_iff_right n).1 hle
  exact (not_le_of_gt h) hba

private theorem singleton_mem_of_mem {α : Ordinal.{0}} {x : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann α) :
    ({x} : ZFSet.{0}) ∈ ZFSet.vonNeumann (α + 2) := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_singleton, Order.succ_eq_add_one]
  have h1 : x.rank + 1 < α + 1 := by
    simpa using add_nat_lt_add_nat_of_lt 1 (ZFSet.mem_vonNeumann.mp hx)
  have h2 : α + (1 : Ordinal.{0}) < α + 2 := by
    show α + 1 < α + 2
    rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, ← add_assoc]
    exact lt_add_one (α + 1)
  exact lt_trans h1 h2

private theorem zfPair_mem_of_mem {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    {x y : ZFSet.{0}} (hx : x ∈ ZFSet.vonNeumann α)
    (hy : y ∈ ZFSet.vonNeumann α) :
    ZFSet.pair x y ∈ ZFSet.vonNeumann α := by
  rw [ZFSet.mem_vonNeumann, ZFSet.pair, ZFSet.rank_pair]
  apply max_lt
  · rw [ZFSet.rank_singleton]
    exact hα.succ_lt (hα.succ_lt (ZFSet.mem_vonNeumann.mp hx))
  · rw [ZFSet.rank_pair]
    exact hα.succ_lt (max_lt (hα.succ_lt (ZFSet.mem_vonNeumann.mp hx))
      (hα.succ_lt (ZFSet.mem_vonNeumann.mp hy)))

private theorem pair_mem_of_mem {α : Ordinal.{0}} {x y : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann α) (hy : y ∈ ZFSet.vonNeumann α) :
    ({x, y} : ZFSet.{0}) ∈ ZFSet.vonNeumann (α + 2) := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_pair]
  apply max_lt
  · rw [Order.succ_eq_add_one]
    have h1 : x.rank + 1 < α + 1 := by
      simpa using add_nat_lt_add_nat_of_lt 1 (ZFSet.mem_vonNeumann.mp hx)
    have h2 : α + (1 : Ordinal.{0}) < α + 2 := by
      show α + 1 < α + 2
      rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, ← add_assoc]
      exact lt_add_one (α + 1)
    exact lt_trans h1 h2
  · rw [Order.succ_eq_add_one]
    have h1 : y.rank + 1 < α + 1 := by
      simpa using add_nat_lt_add_nat_of_lt 1 (ZFSet.mem_vonNeumann.mp hy)
    have h2 : α + (1 : Ordinal.{0}) < α + 2 := by
      show α + 1 < α + 2
      rw [show (2 : Ordinal.{0}) = 1 + 1 from one_add_one_eq_two.symm, ← add_assoc]
      exact lt_add_one (α + 1)
    exact lt_trans h1 h2

private theorem singleton_form_rm_iff {γ : Ordinal.{0}} {u : ZFSet.{0}} {b : RankModel γ}
    (hu : u ∈ ZFSet.vonNeumann γ) :
    (∀ a : RankModel γ, a.val ∈ u ↔ a = b) ↔ u = {b.val} := by
  rw [← singleton_form_iff hu]
  exact ⟨fun h a ha => h ⟨a, ha⟩, fun h ⟨a, ha⟩ => h a ha⟩

private theorem pair_form_rm_iff {γ : Ordinal.{0}} {u : ZFSet.{0}} {b c : RankModel γ}
    (hu : u ∈ ZFSet.vonNeumann γ) :
    (∀ a : RankModel γ, a.val ∈ u ↔ a = b ∨ a = c) ↔ u = {b.val, c.val} := by
  rw [← pair_form_iff hu]
  exact ⟨fun h a ha => h ⟨a, ha⟩, fun h ⟨a, ha⟩ => h a ha⟩

private theorem rankModel_val_eq_iff {γ : Ordinal.{0}} {a b : RankModel γ} :
    a.val = b.val ↔ a = b :=
  Subtype.ext_iff.symm

set_option linter.flexible false in
theorem eval_isPairForm_iff {α : Ordinal.{0}}
    {R : ZFSet.{0}} (p x y : RankModel (α + 2))
    (hx : x.val ∈ ZFSet.vonNeumann α)
    (hy : y.val ∈ ZFSet.vonNeumann α) :
    ReflEval (α + 2) R isPairForm ![p, x, y] ↔
      p.val = ({ {x.val}, {x.val, y.val} } : ZFSet.{0}) := by
  simp [isPairForm, ReflEval, Fin.snoc, Fin.castPred, Fin.castLT, rankModel_val_eq_iff]
  constructor
  · intro h
    have hpV : p.val ∈ ZFSet.vonNeumann (α + 2) := p.property
    apply ZFSet.ext
    intro u
    by_cases hu : u ∈ ZFSet.vonNeumann (α + 2)
    · have hs := singleton_form_rm_iff (b := x) hu
      have hp' := pair_form_rm_iff (b := x) (c := y) hu
      have hm := h ⟨u, hu⟩
      rw [hs, hp'] at hm
      constructor
      · intro hup
        rcases (hm.1 hup) with h1 | h2
        · rw [h1]
          simp
        · rw [h2]
          simp
      · intro hmem
        rw [ZFSet.mem_pair] at hmem
        exact hm.2 hmem
    · have hnotp : u ∉ p.val := fun hmem => hu (mem_of_mem_vonNeumann hpV hmem)
      have hnotpair : u ∉ ({ {x.val}, {x.val, y.val} } : ZFSet.{0}) := by
        intro hmem
        rw [ZFSet.mem_pair] at hmem
        rcases hmem with h1 | h1
        · rw [h1] at hu
          exact hu (singleton_mem_of_mem hx)
        · rw [h1] at hu
          exact hu (pair_mem_of_mem hx hy)
      exact iff_of_false hnotp hnotpair
  · intro h a
    have hs := singleton_form_rm_iff (b := x) a.property
    have hp' := pair_form_rm_iff (b := x) (c := y) a.property
    rw [h, ZFSet.mem_pair, ← hs, ← hp']

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem eval_inVForm_iff {γ : Ordinal.{0}} {R : ZFSet.{0}}
    (x : RankModel γ) :
    ReflEval γ R inVForm (fun _ : Fin 1 => x) ↔
      ∃ y z : RankModel γ, x.val ∈ y.val ∧ y.val ∈ z.val := by
  simp [inVForm, ReflEval, Fin.snoc]

example {γ : Ordinal.{0}} {R : ZFSet.{0}} {n : ℕ} (i : Fin n)
    (env : Fin n → RankModel γ) :
    ReflEval γ R (inVAt i) env ↔
      ∃ y z : RankModel γ, (env i).val ∈ y.val ∧ y.val ∈ z.val := by
  rw [inVAt, eval_reindex]
  exact eval_inVForm_iff (env i)


private theorem two_lt_of_lt_lt {a b c : Ordinal.{0}} (hab : a < b) (hbc : b < c) :
    a + 2 ≤ c := by
  have h1 : a + 1 ≤ b := by
    simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hab
  have h2 : b + 1 ≤ c := by
    simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hbc
  have h3 : (a + 1) + 1 ≤ b + 1 := add_le_add_left h1 1
  have h4 : a + 2 = (a + 1) + 1 := by rw [← one_add_one_eq_two, add_assoc]
  rw [h4]
  exact le_trans h3 h2

private theorem inV_iff_mem_vonNeumann {α : Ordinal.{0}}
    (x : RankModel (α + 2)) :
    (∃ y z : RankModel (α + 2), x.val ∈ y.val ∧ y.val ∈ z.val) ↔
      x.val ∈ ZFSet.vonNeumann α := by
  constructor
  · rintro ⟨y, z, hxy, hyz⟩
    have hxz : x.val.rank < z.val.rank :=
      lt_trans (ZFSet.rank_lt_of_mem hxy) (ZFSet.rank_lt_of_mem hyz)
    have hz : z.val.rank < α + 2 := ZFSet.mem_vonNeumann.mp z.property
    rw [ZFSet.mem_vonNeumann]
    by_contra hnot
    have hαx : α ≤ x.val.rank := le_of_not_gt hnot
    have h2 := two_lt_of_lt_lt (ZFSet.rank_lt_of_mem hxy) (ZFSet.rank_lt_of_mem hyz)
    have hle : α + 2 ≤ x.val.rank + 2 := add_le_add_left hαx 2
    exact (lt_irrefl (α + 2)) (lt_of_le_of_lt (le_trans hle h2) hz)
  · intro hx
    have hxα : x.val.rank < α := ZFSet.mem_vonNeumann.mp hx
    have h2 : x.val.rank + 2 < α + 2 := by
      by_contra hnot
      have hle : α + 2 ≤ x.val.rank + 2 := le_of_not_gt hnot
      have hαx : α ≤ x.val.rank := (Ordinal.add_le_add_iff_right 2).1 hle
      exact (not_le_of_gt hxα) hαx
    have h1 : x.val.rank + 1 < x.val.rank + 2 := by
      simp [← one_add_one_eq_two, add_assoc]
    have hyα : ({x.val} : ZFSet.{0}).rank < α + 2 := by
      rw [ZFSet.rank_singleton]
      exact lt_trans h1 h2
    have hzα : ({{x.val}} : ZFSet.{0}).rank < α + 2 := by
      rw [ZFSet.rank_singleton]
      have hySucc : ({x.val} : ZFSet.{0}).rank = x.val.rank + 1 := by
        rw [ZFSet.rank_singleton, Order.succ_eq_add_one]
      rw [hySucc, Order.succ_eq_add_one]
      simpa [add_assoc, ← one_add_one_eq_two] using h2
    have hyV : ({x.val} : ZFSet.{0}) ∈ ZFSet.vonNeumann (α + 2) :=
      ZFSet.mem_vonNeumann.mpr hyα
    have hzV : ({{x.val}} : ZFSet.{0}) ∈ ZFSet.vonNeumann (α + 2) :=
      ZFSet.mem_vonNeumann.mpr hzα
    exact ⟨⟨{x.val}, hyV⟩, ⟨{{x.val}}, hzV⟩, by simp, by simp⟩


set_option linter.unusedVariables false

def triple {n : ℕ} (p x y : Fin n) : Fin 3 → Fin n
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => x
  | ⟨2, _⟩ => y

def pairAt {n : ℕ} (p x y : Fin n) : ReflFormula n :=
  isPairForm.reindex (triple p x y)

def replFuncBody3 : ReflFormula 3 :=
  .imp (.mem 2 1)
    (.ex (.conj (inVAt (3 : Fin 4))
      (.conj
        (.ex (.conj (.mem (4 : Fin 5) 0)
          (pairAt (4 : Fin 5) 2 3)))
        (.all (.imp (inVAt (4 : Fin 5))
          (.imp (.ex (.conj (.mem (5 : Fin 6) 0)
              (pairAt (5 : Fin 6) 2 4)))
            (.eq 4 3)))))))

def funcCondAt2 : ReflFormula 2 :=
  .all replFuncBody3

def postPremise4 : ReflFormula 4 :=
  .ex (.conj (.mem 4 1)
    (.ex (.conj (.mem (5 : Fin 6) 0) (pairAt (5 : Fin 6) 4 3))))

def postBody4 : ReflFormula 4 :=
  .imp (inVAt (3 : Fin 4)) (.imp postPremise4 (.mem 3 2))

def bPost2 : ReflFormula 2 :=
  .ex (.conj (inVAt (2 : Fin 3)) (.all postBody4))

def phiReplBody2 : ReflFormula 2 :=
  .imp (inVAt (1 : Fin 2)) (.imp funcCondAt2 bPost2)

def SecondOrderReplacementInVα : ReflSentence :=
  .all (.all phiReplBody2)

def phiInacc : ReflSentence :=
  .conj
    (.ex (.conj inVForm (.predR 0)))
    (.conj
      (.all (.imp inVForm (.ex (.conj (inVAt (1 : Fin 2)) (.mem 0 1)))))
      SecondOrderReplacementInVα)


theorem eval_pairAt_model_iff {α : Ordinal.{0}}
    {R : ZFSet.{0}} {n : ℕ} (env : Fin n → RankModel (α + 2))
    (p x y : Fin n) (hx : (env x).val ∈ ZFSet.vonNeumann α)
    (hy : (env y).val ∈ ZFSet.vonNeumann α) :
    ReflEval (α + 2) R (pairAt p x y) env ↔
      (env p).val = ({ {(env x).val}, {(env x).val, (env y).val} } : ZFSet.{0}) := by
  rw [pairAt, eval_reindex]
  have hvec : (fun i => env (triple p x y i)) = ![env p, env x, env y] := by
    funext i
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => exfalso; omega
  rw [hvec]
  exact eval_isPairForm_iff (α := α) (R := R) (env p) (env x) (env y) hx hy


def InVE (γ : Ordinal.{0}) (R : ZFSet.{0}) (x : RankModel γ) : Prop :=
  ReflEval γ R inVForm (fun _ : Fin 1 => x)

def PairE (γ : Ordinal.{0}) (R : ZFSet.{0}) (p x y : RankModel γ) : Prop :=
  ReflEval γ R isPairForm ![p, x, y]

def FuncE (γ : Ordinal.{0}) (R : ZFSet.{0}) (F a : RankModel γ) : Prop :=
  ∀ x : RankModel γ, x.val ∈ a.val →
    ∃ y : RankModel γ, InVE γ R y ∧
      (∃ p : RankModel γ, p.val ∈ F.val ∧ PairE γ R p x y) ∧
      ∀ z : RankModel γ, InVE γ R z →
        (∃ q : RankModel γ, q.val ∈ F.val ∧ PairE γ R q x z) → z = y

def PostE (γ : Ordinal.{0}) (R : ZFSet.{0}) (F a b : RankModel γ) : Prop :=
  ∀ y : RankModel γ, InVE γ R y →
    (∃ x : RankModel γ, x.val ∈ a.val ∧
      ∃ p : RankModel γ, p.val ∈ F.val ∧ PairE γ R p x y) → y.val ∈ b.val

def PhiInaccCond (γ : Ordinal.{0}) (R : ZFSet.{0}) : Prop :=
  (∃ w : RankModel γ, InVE γ R w ∧ w.val ∈ R) ∧
  (∀ x : RankModel γ, InVE γ R x → ∃ y : RankModel γ, InVE γ R y ∧ x.val ∈ y.val) ∧
  (∀ F a : RankModel γ, InVE γ R a → FuncE γ R F a →
    ∃ b : RankModel γ, InVE γ R b ∧ PostE γ R F a b)

theorem eval_inVAt_iff {γ : Ordinal.{0}} {R : ZFSet.{0}} {n : ℕ}
    (env : Fin n → RankModel γ) (i : Fin n) :
    ReflEval γ R (inVAt i) env ↔ InVE γ R (env i) := by
  rw [inVAt, eval_reindex]
  rfl

theorem eval_pairAt_iff {γ : Ordinal.{0}} {R : ZFSet.{0}} {n : ℕ}
    (env : Fin n → RankModel γ) (p x y : Fin n) :
    ReflEval γ R (pairAt p x y) env ↔ PairE γ R (env p) (env x) (env y) := by
  rw [pairAt, eval_reindex]
  have hvec : (fun i => env (triple p x y i)) = ![env p, env x, env y] := by
    funext i
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => exfalso; omega
  rw [hvec]
  rfl

theorem fin_snoc_vec2 {γ : Ordinal.{0}} (F a x : RankModel γ) :
    Fin.snoc (α := fun _ : Fin 3 => RankModel γ) (![F, a] : Fin 2 → RankModel γ) x =
      ![F, a, x] := by
  funext i
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

theorem eval_replFuncBody3_iff {γ : Ordinal.{0}} {R : ZFSet.{0}}
    (F a x : RankModel γ) :
    ReflEval γ R replFuncBody3 ![F, a, x] ↔
      (x.val ∈ a.val → ∃ y : RankModel γ, InVE γ R y ∧
        (∃ p : RankModel γ, p.val ∈ F.val ∧ PairE γ R p x y) ∧
        ∀ z : RankModel γ, InVE γ R z →
          (∃ q : RankModel γ, q.val ∈ F.val ∧ PairE γ R q x z) → z = y) := by
  simp [replFuncBody3, ReflEval, InVE, PairE, Fin.snoc, Fin.castPred, Fin.castLT,
    eval_inVAt_iff, eval_pairAt_iff, rankModel_val_eq_iff]

theorem eval_funcCondAt2_iff {γ : Ordinal.{0}} {R : ZFSet.{0}}
    (F a : RankModel γ) :
    ReflEval γ R funcCondAt2 ![F, a] ↔ FuncE γ R F a := by
  rw [funcCondAt2, eval_all]
  simp only [FuncE]
  apply forall_congr'
  intro x
  rw [fin_snoc_vec2 F a x]
  exact eval_replFuncBody3_iff F a x

theorem eval_postPremise4_iff {γ : Ordinal.{0}} {R : ZFSet.{0}}
    (F a b y : RankModel γ) :
    ReflEval γ R postPremise4 ![F, a, b, y] ↔
      ∃ x : RankModel γ, x.val ∈ a.val ∧
        ∃ p : RankModel γ, p.val ∈ F.val ∧ PairE γ R p x y := by
  simp [postPremise4, ReflEval, PairE, Fin.snoc, Fin.castPred, Fin.castLT, eval_pairAt_iff]

theorem eval_postBody4_iff {γ : Ordinal.{0}} {R : ZFSet.{0}}
    (F a b y : RankModel γ) :
    ReflEval γ R postBody4 ![F, a, b, y] ↔
      InVE γ R y →
        (∃ x : RankModel γ, x.val ∈ a.val ∧
          ∃ p : RankModel γ, p.val ∈ F.val ∧ PairE γ R p x y) → y.val ∈ b.val := by
  simp [postBody4, ReflEval, InVE, eval_inVAt_iff,
    eval_postPremise4_iff, eval_imp]

theorem fin_snoc_vec3 {γ : Ordinal.{0}} (F a b y : RankModel γ) :
    Fin.snoc (α := fun _ : Fin 4 => RankModel γ) (![F, a, b] : Fin 3 → RankModel γ) y =
      ![F, a, b, y] := by
  funext i
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

theorem eval_bPost2_iff {γ : Ordinal.{0}} {R : ZFSet.{0}}
    (F a : RankModel γ) :
    ReflEval γ R bPost2 ![F, a] ↔
      ∃ b : RankModel γ, InVE γ R b ∧ PostE γ R F a b := by
  simp [bPost2, ReflEval, InVE, PostE, eval_inVAt_iff, eval_postBody4_iff,
    Fin.snoc, Fin.castPred, Fin.castLT, fin_snoc_vec2, fin_snoc_vec3]

theorem eval_phiReplBody2_iff {γ : Ordinal.{0}} {R : ZFSet.{0}}
    (F a : RankModel γ) :
    ReflEval γ R phiReplBody2 ![F, a] ↔
      InVE γ R a → FuncE γ R F a →
        ∃ b : RankModel γ, InVE γ R b ∧ PostE γ R F a b := by
  simp [phiReplBody2, ReflEval, InVE, FuncE, eval_inVAt_iff,
    eval_funcCondAt2_iff, eval_bPost2_iff, eval_imp]

theorem fin_snoc_one {γ : Ordinal.{0}} (x : RankModel γ) :
    Fin.snoc (α := fun _ : Fin 1 => RankModel γ) Fin.elim0 x = fun _ : Fin 1 => x := by
  funext i
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  simp [Fin.snoc]

theorem fin_snoc_fin0 {γ : Ordinal.{0}} (x y : RankModel γ) :
    Fin.snoc (α := fun _ : Fin 2 => RankModel γ)
      (Fin.snoc (α := fun _ : Fin 1 => RankModel γ) Fin.elim0 x) y = ![x, y] := by
  funext i
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => rfl
  | 1 => rfl

theorem fin_snoc_pair {γ : Ordinal.{0}} (F a : RankModel γ) :
    Fin.snoc (α := fun _ : Fin 2 => RankModel γ)
      (Fin.snoc (α := fun _ : Fin 1 => RankModel γ) Fin.elim0 F) a = ![F, a] := by
  funext i
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => rfl
  | 1 => rfl

theorem eval_phiWitness_iff {γ : Ordinal.{0}} {R : ZFSet.{0}} :
    ReflEval γ R (.ex (.conj inVForm (.predR 0))) Fin.elim0 ↔
      ∃ w : RankModel γ, InVE γ R w ∧ w.val ∈ R := by
  simp [ReflEval, InVE, fin_snoc_one]

theorem fin_snoc_const1 {γ : Ordinal.{0}} (x y : RankModel γ) :
    Fin.snoc (α := fun _ : Fin 2 => RankModel γ) (fun _ : Fin 1 => x) y = ![x, y] := by
  funext i
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => rfl
  | 1 => rfl

theorem eval_phiBound_iff {γ : Ordinal.{0}} {R : ZFSet.{0}} :
    ReflEval γ R (.all (.imp inVForm
      (.ex (.conj (inVAt (1 : Fin 2)) (.mem 0 1))))) Fin.elim0 ↔
      ∀ x : RankModel γ, InVE γ R x → ∃ y : RankModel γ, InVE γ R y ∧ x.val ∈ y.val := by
  rw [eval_all]
  apply forall_congr'
  intro x
  rw [fin_snoc_one x, eval_imp]
  apply imp_congr_right
  intro hx
  change (∃ y : RankModel γ,
    ReflEval γ R (inVAt (1 : Fin 2)) (Fin.snoc (fun _ : Fin 1 => x) y) ∧
      x.val ∈ y.val) ↔ _
  apply exists_congr
  intro y
  rw [fin_snoc_const1 x y]
  simp [ReflEval, InVE, eval_inVAt_iff]

theorem eval_repl_sentence_iff {γ : Ordinal.{0}} {R : ZFSet.{0}} :
    ReflEval γ R SecondOrderReplacementInVα Fin.elim0 ↔
      ∀ F a : RankModel γ, InVE γ R a → FuncE γ R F a →
        ∃ b : RankModel γ, InVE γ R b ∧ PostE γ R F a b := by
  rw [SecondOrderReplacementInVα, eval_all]
  apply forall_congr'
  intro F
  rw [eval_all]
  apply forall_congr'
  intro a
  rw [fin_snoc_pair F a]
  exact eval_phiReplBody2_iff F a

theorem eval_phiInacc_iff {γ : Ordinal.{0}} {R : ZFSet.{0}} :
    ReflSat γ R phiInacc ↔ PhiInaccCond γ R := by
  rw [ReflSat, phiInacc]
  change (ReflEval γ R (.ex (.conj inVForm (.predR 0))) Fin.elim0 ∧
    (ReflEval γ R (.all (.imp inVForm
        (.ex (.conj (inVAt (1 : Fin 2)) (.mem 0 1))))) Fin.elim0 ∧
      ReflEval γ R SecondOrderReplacementInVα Fin.elim0)) ↔ PhiInaccCond γ R
  rw [eval_phiWitness_iff, eval_phiBound_iff, eval_repl_sentence_iff]
  rfl


/-! ## Semantic translation of the three-in-one sentence -/

private theorem InVE_iff_mem {α : Ordinal.{0}} {R : ZFSet.{0}}
    (x : RankModel (α + 2)) :
    InVE (α + 2) R x ↔ x.val ∈ ZFSet.vonNeumann α := by
  simpa [InVE, eval_inVForm_iff] using inV_iff_mem_vonNeumann x

private theorem PairE_iff_pair {α : Ordinal.{0}} {R : ZFSet.{0}}
    (p x y : RankModel (α + 2))
    (hx : x.val ∈ ZFSet.vonNeumann α) (hy : y.val ∈ ZFSet.vonNeumann α) :
    PairE (α + 2) R p x y ↔ p.val = ZFSet.pair x.val y.val := by
  rw [PairE]
  simpa [ZFSet.pair] using eval_isPairForm_iff (α := α) (R := R) p x y hx hy


private theorem replacement_upper {κ : Ordinal.{0}} (hκ : TI κ)
    (R : ZFSet.{0}) {F a : RankModel (κ + 2)}
    (ha : InVE (κ + 2) R a)
    (hfunc : FuncE (κ + 2) R F a) :
    ∃ b : RankModel (κ + 2), InVE (κ + 2) R b ∧ PostE (κ + 2) R F a b := by
  have haκ : a.val ∈ ZFSet.vonNeumann κ :=
    (InVE_iff_mem (α := κ) (R := R) a).1 ha
  have hdomV : ∀ x : {x : ZFSet.{0} // x ∈ a.val},
      x.val ∈ ZFSet.vonNeumann (κ + 2) := by
    intro x
    have hxκ : x.val ∈ ZFSet.vonNeumann κ :=
      (ZFSet.isTransitive_vonNeumann κ).subset_of_mem haκ x.property
    exact ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hxκ
  have hsel : ∀ x : {x : ZFSet.{0} // x ∈ a.val},
      ∃ y : RankModel (κ + 2), InVE (κ + 2) R y ∧
        (∃ p : RankModel (κ + 2),
          p.val ∈ F.val ∧
            PairE (κ + 2) R p (⟨x.val, hdomV x⟩ : RankModel (κ + 2)) y) ∧
        ∀ z : RankModel (κ + 2), InVE (κ + 2) R z →
          (∃ q : RankModel (κ + 2),
            q.val ∈ F.val ∧
              PairE (κ + 2) R q (⟨x.val, hdomV x⟩ : RankModel (κ + 2)) z) → z = y := by
    intro x
    exact hfunc ⟨x.val, hdomV x⟩ x.property
  let ysel : {x : ZFSet.{0} // x ∈ a.val} → RankModel (κ + 2) :=
    fun x => Exists.choose (hsel x)
  have hysel : ∀ x : {x : ZFSet.{0} // x ∈ a.val},
      InVE (κ + 2) R (ysel x) ∧
        (∃ p : RankModel (κ + 2),
          p.val ∈ F.val ∧
            PairE (κ + 2) R p (⟨x.val, hdomV x⟩ : RankModel (κ + 2)) (ysel x)) ∧
        ∀ z : RankModel (κ + 2), InVE (κ + 2) R z →
          (∃ q : RankModel (κ + 2),
            q.val ∈ F.val ∧
              PairE (κ + 2) R q (⟨x.val, hdomV x⟩ : RankModel (κ + 2)) z) →
            z = ysel x :=
    fun x => Exists.choose_spec (hsel x)
  let f0 : {x : ZFSet.{0} // x ∈ a.val} → Ordinal.{0} := fun x => (ysel x).val.rank
  have hf0 : ∀ x, f0 x < κ := by
    intro x
    have hyκ : (ysel x).val ∈ ZFSet.vonNeumann κ :=
      (InVE_iff_mem (α := κ) (R := R) (ysel x)).1 (hysel x).1
    exact ZFSet.mem_vonNeumann.mp hyκ
  rcases hκ.bounded_on_set haκ f0 hf0 with ⟨β, hβ, hbound⟩
  let b : RankModel (κ + 2) :=
    ⟨ZFSet.vonNeumann β,
      ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl)
        (vonNeumann_mem_vonNeumann_of_lt hβ)⟩
  refine ⟨b, ?_, ?_⟩
  · exact (InVE_iff_mem (α := κ) (R := R) b).2
      (vonNeumann_mem_vonNeumann_of_lt hβ)
  · intro y hyIn hpre
    rcases hpre with ⟨x, hxmem, p, hpF, hpair⟩
    let xs : {x : ZFSet.{0} // x ∈ a.val} := ⟨x.val, hxmem⟩
    have hxr : (⟨xs.val, hdomV xs⟩ : RankModel (κ + 2)) = x := Subtype.ext rfl
    have hpair' : PairE (κ + 2) R p (⟨xs.val, hdomV xs⟩ : RankModel (κ + 2)) y := by
      rw [hxr]
      exact hpair
    have hyEq : y = ysel xs :=
      (hysel xs).2.2 y hyIn ⟨p, hpF, hpair'⟩
    have hlt : y.val.rank < β := by
      have hrank : y.val.rank = f0 xs := by rw [hyEq]
      rw [hrank]
      exact hbound xs
    change y.val ∈ ZFSet.vonNeumann β
    exact ZFSet.mem_vonNeumann.mpr hlt

private theorem phiInacc_upper {κ δ : Ordinal.{0}} (hκ : TI κ) (hδ : δ < κ) :
    ReflSat (κ + 2) ({ZFSet.vonNeumann δ} : ZFSet.{0}) phiInacc := by
  rw [eval_phiInacc_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hwκ : ZFSet.vonNeumann δ ∈ ZFSet.vonNeumann κ :=
      vonNeumann_mem_vonNeumann_of_lt hδ
    have hwV : ZFSet.vonNeumann δ ∈ ZFSet.vonNeumann (κ + 2) :=
      ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hwκ
    refine ⟨⟨ZFSet.vonNeumann δ, hwV⟩, ?_, ?_⟩
    · exact (InVE_iff_mem (α := κ) (R := {ZFSet.vonNeumann δ}) _).2 hwκ
    · exact ZFSet.mem_singleton.mpr rfl
  · intro x hx
    have hxκ : x.val ∈ ZFSet.vonNeumann κ :=
      (InVE_iff_mem (α := κ) (R := {ZFSet.vonNeumann δ}) x).1 hx
    have hxrank : x.val.rank < κ := ZFSet.mem_vonNeumann.mp hxκ
    have hyκ : ({x.val} : ZFSet.{0}) ∈ ZFSet.vonNeumann κ := by
      rw [ZFSet.mem_vonNeumann, ZFSet.rank_singleton, Order.succ_eq_add_one]
      exact (TI.isSuccLimit hκ).succ_lt hxrank
    have hyV : ({x.val} : ZFSet.{0}) ∈ ZFSet.vonNeumann (κ + 2) :=
      ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hyκ
    refine ⟨⟨{x.val}, hyV⟩, ?_, ?_⟩
    · exact (InVE_iff_mem (α := κ) (R := {ZFSet.vonNeumann δ}) _).2 hyκ
    · exact ZFSet.mem_singleton.mpr rfl
  · intro F a ha hfunc
    exact replacement_upper hκ {ZFSet.vonNeumann δ} ha hfunc


private theorem isSuccLimit_of_phiInaccCond {α : Ordinal.{0}} {R : ZFSet.{0}}
    (hω : Ordinal.omega0 < α) (h : PhiInaccCond (α + 2) R) :
    Order.IsSuccLimit α := by
  rw [Ordinal.isSuccLimit_iff]
  constructor
  · exact ne_of_gt (lt_trans Ordinal.omega0_pos hω)
  · rw [Order.isSuccPrelimit_iff_succ_lt]
    intro β hβ
    have hxVα : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann α := by
      rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
      exact hβ
    have hxV2 : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann (α + 2) :=
      ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hxVα
    let x : RankModel (α + 2) := ⟨ZFSet.vonNeumann β, hxV2⟩
    have hxIn : InVE (α + 2) R x := (InVE_iff_mem x).2 hxVα
    rcases h.2.1 x hxIn with ⟨y, hyIn, hxy⟩
    have hyVα : y.val ∈ ZFSet.vonNeumann α := (InVE_iff_mem y).1 hyIn
    have hβy : β < y.val.rank := by
      have h' := ZFSet.rank_lt_of_mem hxy
      simpa [x] using h'
    exact lt_of_le_of_lt (Order.succ_le_of_lt hβy) (ZFSet.mem_vonNeumann.mp hyVα)


private theorem bounded_of_phiInaccCond {α : Ordinal.{0}} {R : ZFSet.{0}}
    (hω : Ordinal.omega0 < α) (h : PhiInaccCond (α + 2) R) :
    ChoraTI.BoundedOnRank α := by
  have hlim := isSuccLimit_of_phiInaccCond hω h
  intro B hB f
  let dom := {x : ZFSet.{0} // x ∈ B}
  let yval : dom → ZFSet.{0} := fun x => (f x).val.toZFSet
  let P : ZFSet.{0} → Prop := fun p => ∃ x : dom, p = ZFSet.pair x.val (yval x)
  let Fset : ZFSet.{0} := ZFSet.sep P (ZFSet.vonNeumann α)
  have hFsub : Fset ⊆ ZFSet.vonNeumann α := ZFSet.sep_subset
  have hFrank : Fset.rank ≤ α := by
    have h' := ZFSet.rank_mono hFsub
    simpa using h'
  have hFα1 : Fset ∈ ZFSet.vonNeumann (α + 1) := by
    rw [ZFSet.mem_vonNeumann]
    exact lt_of_le_of_lt hFrank (lt_add_one α)
  have hFα2 : Fset ∈ ZFSet.vonNeumann (α + 2) :=
    ZFSet.vonNeumann_subset_of_le (le_of_lt (add_one_lt_add_two α)) hFα1
  let F : RankModel (α + 2) := ⟨Fset, hFα2⟩
  have hBV2 : B ∈ ZFSet.vonNeumann (α + 2) :=
    ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hB
  let a : RankModel (α + 2) := ⟨B, hBV2⟩
  have haIn : InVE (α + 2) R a := (InVE_iff_mem a).2 hB
  have hfunc : FuncE (α + 2) R F a := by
    intro x hxmem
    have hxVα : x.val ∈ ZFSet.vonNeumann α :=
      (ZFSet.isTransitive_vonNeumann α).subset_of_mem hB hxmem
    let xs : dom := ⟨x.val, hxmem⟩
    have hyVα : yval xs ∈ ZFSet.vonNeumann α := by
      have hrank : (yval xs).rank = (f xs).val := by
        simp [yval]
      rw [ZFSet.mem_vonNeumann, hrank]
      exact (f xs).property
    have hyV2 : yval xs ∈ ZFSet.vonNeumann (α + 2) :=
      ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hyVα
    let y : RankModel (α + 2) := ⟨yval xs, hyV2⟩
    let pval : ZFSet.{0} := ZFSet.pair x.val (yval xs)
    have hpVα : pval ∈ ZFSet.vonNeumann α :=
      zfPair_mem_of_mem hlim hxVα hyVα
    have hpV2 : pval ∈ ZFSet.vonNeumann (α + 2) :=
      ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hpVα
    let p : RankModel (α + 2) := ⟨pval, hpV2⟩
    have hpF : p.val ∈ F.val := ZFSet.mem_sep.mpr ⟨hpVα, ⟨xs, rfl⟩⟩
    have hpair : PairE (α + 2) R p x y := by
      exact (PairE_iff_pair (R := R) p x y hxVα hyVα).2 rfl
    refine ⟨y, (InVE_iff_mem y).2 hyVα, ?_⟩
    constructor
    · exact ⟨p, hpF, hpair⟩
    · intro z hzIn hpre
      have hzVα : z.val ∈ ZFSet.vonNeumann α := (InVE_iff_mem z).1 hzIn
      rcases hpre with ⟨q, hqF, hqPair⟩
      have hqPair' : q.val = ZFSet.pair x.val z.val :=
        (PairE_iff_pair (R := R) q x z hxVα hzVα).1 hqPair
      have hqPred := (ZFSet.mem_sep.mp hqF).2
      rcases hqPred with ⟨t, ht⟩
      have hpairEq : ZFSet.pair t.val (yval t) = ZFSet.pair x.val z.val := by
        rw [← ht]
        exact hqPair'
      have htx : t.val = x.val := (ZFSet.pair_inj.mp hpairEq).1
      have hzy : z.val = yval t := (ZFSet.pair_inj.mp hpairEq).2.symm
      have htxs : t = xs := Subtype.ext htx
      subst htxs
      exact Subtype.ext hzy
  rcases h.2.2 F a haIn hfunc with ⟨b, hbIn, hpost⟩
  have hbVα : b.val ∈ ZFSet.vonNeumann α := (InVE_iff_mem b).1 hbIn
  refine ⟨b.val.rank, ZFSet.mem_vonNeumann.mp hbVα, ?_⟩
  intro x
  have hxVα : x.val ∈ ZFSet.vonNeumann α :=
    (ZFSet.isTransitive_vonNeumann α).subset_of_mem hB x.property
  have hxV2 : x.val ∈ ZFSet.vonNeumann (α + 2) :=
    ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hxVα
  let xr : RankModel (α + 2) := ⟨x.val, hxV2⟩
  have hyVα : yval x ∈ ZFSet.vonNeumann α := by
    have hrank : (yval x).rank = (f x).val := by
      simp [yval]
    rw [ZFSet.mem_vonNeumann, hrank]
    exact (f x).property
  have hyV2 : yval x ∈ ZFSet.vonNeumann (α + 2) :=
    ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hyVα
  let y : RankModel (α + 2) := ⟨yval x, hyV2⟩
  let pval : ZFSet.{0} := ZFSet.pair x.val (yval x)
  have hpVα : pval ∈ ZFSet.vonNeumann α :=
    zfPair_mem_of_mem hlim hxVα hyVα
  have hpV2 : pval ∈ ZFSet.vonNeumann (α + 2) :=
    ZFSet.vonNeumann_subset_of_le (le_add_right le_rfl) hpVα
  let p : RankModel (α + 2) := ⟨pval, hpV2⟩
  have hpF : p.val ∈ F.val := ZFSet.mem_sep.mpr ⟨hpVα, ⟨x, rfl⟩⟩
  have hpair : PairE (α + 2) R p xr y := by
    exact (PairE_iff_pair (R := R) p xr y hxVα hyVα).2 rfl
  have hpre : ∃ x' : RankModel (α + 2), x'.val ∈ a.val ∧
      ∃ p' : RankModel (α + 2), p'.val ∈ F.val ∧ PairE (α + 2) R p' x' y :=
    ⟨xr, x.property, p, hpF, hpair⟩
  have hyb : y.val ∈ b.val := hpost y ((InVE_iff_mem y).2 hyVα) hpre
  have hyrank : y.val.rank < b.val.rank := ZFSet.rank_lt_of_mem hyb
  have hyval : y.val.rank = (f x).val := by
    simp [y, yval]
  rwa [hyval] at hyrank


/-- Every reflection ordinal has an inaccessible ordinal above any smaller bound. -/
theorem TI.exists_inacc_above {κ : Ordinal.{0}} (hκ : TI κ)
    {β : Ordinal.{0}} (hβ : β < κ) :
    ∃ α : Ordinal.{0}, β < α ∧ α < κ ∧ α.card.IsInaccessible := by
  let δ : Ordinal.{0} := max β Ordinal.omega0
  have hδκ : δ < κ := max_lt hβ (TI.omega0_lt hκ)
  have hRsub : ({ZFSet.vonNeumann δ} : ZFSet.{0}) ⊆ ZFSet.vonNeumann κ := by
    intro x hx
    rw [ZFSet.mem_singleton] at hx
    subst x
    exact vonNeumann_mem_vonNeumann_of_lt hδκ
  have hupper : ReflSat (κ + 2) ({ZFSet.vonNeumann δ} : ZFSet.{0}) phiInacc :=
    phiInacc_upper hκ hδκ
  rcases hκ 2 le_rfl ({ZFSet.vonNeumann δ} : ZFSet.{0}) hRsub phiInacc hupper with
    ⟨α, hακ, hsat⟩
  have hcond : PhiInaccCond (α + 2) (truncPred ({ZFSet.vonNeumann δ} : ZFSet.{0}) α) :=
    (eval_phiInacc_iff).1 hsat
  have hδα : δ < α := by
    rcases hcond.1 with ⟨w, _, hwR⟩
    have hwPred := (mem_truncPred.mp hwR).1
    have hwEq : w.val = ZFSet.vonNeumann δ := by
      have := (mem_truncPred.mp hwR).2
      rwa [ZFSet.mem_singleton] at this
    have hδmem : ZFSet.vonNeumann δ ∈ ZFSet.vonNeumann α := by
      rw [← hwEq]
      exact hwPred
    simpa [ZFSet.mem_vonNeumann] using hδmem
  have hωα : Ordinal.omega0 < α :=
    lt_of_le_of_lt (le_max_right β Ordinal.omega0) hδα
  have hlim := isSuccLimit_of_phiInaccCond hωα hcond
  have hbdd := bounded_of_phiInaccCond hωα hcond
  refine ⟨α, lt_of_le_of_lt (le_max_left β Ordinal.omega0) hδα, hακ, ?_⟩
  exact isInaccessible_of_bounded hlim hωα hbdd


/-- The reflected inaccessible can be chosen to be an initial (cardinal) ordinal. -/
theorem TI.exists_inacc_cardinal_above {κ : Ordinal.{0}} (hκ : TI κ)
    {β : Ordinal.{0}} (hβ : β < κ) :
    ∃ α : Ordinal.{0}, β < α ∧ α < κ ∧ α.card.IsInaccessible ∧ α.card.ord = α := by
  let δ : Ordinal.{0} := max β Ordinal.omega0
  have hδκ : δ < κ := max_lt hβ (TI.omega0_lt hκ)
  have hRsub : ({ZFSet.vonNeumann δ} : ZFSet.{0}) ⊆ ZFSet.vonNeumann κ := by
    intro x hx
    rw [ZFSet.mem_singleton] at hx
    subst x
    exact vonNeumann_mem_vonNeumann_of_lt hδκ
  have hupper : ReflSat (κ + 2) ({ZFSet.vonNeumann δ} : ZFSet.{0}) phiInacc :=
    phiInacc_upper hκ hδκ
  rcases hκ 2 le_rfl ({ZFSet.vonNeumann δ} : ZFSet.{0}) hRsub phiInacc hupper with
    ⟨α, hακ, hsat⟩
  have hcond : PhiInaccCond (α + 2) (truncPred ({ZFSet.vonNeumann δ} : ZFSet.{0}) α) :=
    (eval_phiInacc_iff).1 hsat
  have hδα : δ < α := by
    rcases hcond.1 with ⟨w, _, hwR⟩
    have hwPred := (mem_truncPred.mp hwR).1
    have hwEq : w.val = ZFSet.vonNeumann δ := by
      have := (mem_truncPred.mp hwR).2
      rwa [ZFSet.mem_singleton] at this
    have hδmem : ZFSet.vonNeumann δ ∈ ZFSet.vonNeumann α := by
      rw [← hwEq]
      exact hwPred
    simpa [ZFSet.mem_vonNeumann] using hδmem
  have hωα : Ordinal.omega0 < α :=
    lt_of_le_of_lt (le_max_right β Ordinal.omega0) hδα
  have hbdd := bounded_of_phiInaccCond hωα hcond
  have hcardord : α.card.ord = α := ChoraTI.card_ord_eq_of_bounded hωα hbdd
  refine ⟨α, lt_of_le_of_lt (le_max_left β Ordinal.omega0) hδα, hακ, ?_, hcardord⟩
  exact isInaccessible_of_bounded (isSuccLimit_of_phiInaccCond hωα hcond) hωα hbdd

end Kether.Garden
