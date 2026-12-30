/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.InaccTower
public import Kether.Semantics
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Grothendieck universes and global choice

Using the well-ordering theorem on `ZFSet`, a global choice function selects a
least member of every nonempty set.  A rank level `V_γ` for an initial
inaccessible cardinal `γ` is then shown closed under empty set, pairing,
unions, powersets, infinity, separation, and full second-order replacement.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

namespace Kether.Garden

open Ordinal

/-- A global choice function on `ZFSet`, obtained from a well-ordering. -/
noncomputable def zfChoice (x : ZFSet.{0}) : ZFSet.{0} :=
  by
    classical
    exact if hx : ∃ y, y ∈ x then
      WellFounded.min (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
        {y : ZFSet.{0} | y ∈ x} hx
    else ∅

theorem zfChoice_mem {x : ZFSet.{0}} (hx : ∃ y, y ∈ x) : zfChoice x ∈ x := by
  unfold zfChoice
  rw [dite_eq_left hx]
  exact WellFounded.min_mem _
    {y : ZFSet.{0} | y ∈ x} hx

theorem zfChoice_empty : zfChoice (∅ : ZFSet.{0}) = ∅ := by
  unfold zfChoice
  rw [dite_eq_right]
  simp

theorem zfChoice_mem_vonNeumann {γ : Ordinal.{0}} (hγ : 0 < γ)
    {x : ZFSet.{0}} (hx : x ∈ ZFSet.vonNeumann γ) :
    zfChoice x ∈ ZFSet.vonNeumann γ := by
  by_cases hne : ∃ y, y ∈ x
  · exact (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hx (zfChoice_mem hne)
  · have hxempty : x = ∅ := by
      exact (ZFSet.eq_empty x).2 (fun y hy => hne ⟨y, hy⟩)
    have hz : zfChoice x = ∅ := by
      unfold zfChoice
      rw [dite_eq_right hne]
    rw [hz, ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact hγ

namespace Grothendieck

theorem omega0_lt_of_card_inaccessible {γ : Ordinal.{0}}
    (hcard : γ.card.IsInaccessible) : Ordinal.omega0 < γ := by
  by_contra hnot
  have hle : γ ≤ Ordinal.omega0 := le_of_not_gt hnot
  have hcle : γ.card ≤ Cardinal.aleph0 := by
    simpa [Ordinal.card_omega0] using Ordinal.card_le_card hle
  exact (not_lt_of_ge hcle) (Cardinal.isInaccessible_def.mp hcard).1

theorem isSuccLimit_of_card_inaccessible {γ : Ordinal.{0}}
    (hcard : γ.card.IsInaccessible) (hord : γ.card.ord = γ) :
    Order.IsSuccLimit γ := by
  rw [← hord]
  exact Cardinal.isSuccLimit_ord
    (le_of_lt (Cardinal.isInaccessible_def.mp hcard).1)

theorem empty_mem {γ : Ordinal.{0}} (hcard : γ.card.IsInaccessible) :
    (∅ : ZFSet.{0}) ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
  exact lt_trans Ordinal.omega0_pos (omega0_lt_of_card_inaccessible hcard)

theorem transitive {γ : Ordinal.{0}} {x y : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) (hy : y ∈ x) :
    y ∈ ZFSet.vonNeumann γ :=
  (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hx hy

theorem pair_mem {γ : Ordinal.{0}} (hlim : Order.IsSuccLimit γ)
    {x y : ZFSet.{0}} (hx : x ∈ ZFSet.vonNeumann γ)
    (hy : y ∈ ZFSet.vonNeumann γ) :
    ({x, y} : ZFSet.{0}) ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_pair]
  exact max_lt (hlim.succ_lt (ZFSet.mem_vonNeumann.mp hx))
    (hlim.succ_lt (ZFSet.mem_vonNeumann.mp hy))

theorem singleton_mem {γ : Ordinal.{0}} (hlim : Order.IsSuccLimit γ)
    {x : ZFSet.{0}} (hx : x ∈ ZFSet.vonNeumann γ) :
    ({x} : ZFSet.{0}) ∈ ZFSet.vonNeumann γ := by
  simpa using pair_mem hlim hx hx

theorem union_mem {γ : Ordinal.{0}} {x y : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) (hy : y ∈ ZFSet.vonNeumann γ) :
    x ∪ y ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_union]
  exact max_lt (ZFSet.mem_vonNeumann.mp hx) (ZFSet.mem_vonNeumann.mp hy)

theorem sUnion_mem {γ : Ordinal.{0}} {x : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) :
    ZFSet.sUnion x ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann]
  exact lt_of_le_of_lt (ZFSet.rank_sUnion_le x) (ZFSet.mem_vonNeumann.mp hx)

theorem powerset_mem {γ : Ordinal.{0}} (hlim : Order.IsSuccLimit γ)
    {x : ZFSet.{0}} (hx : x ∈ ZFSet.vonNeumann γ) :
    x.powerset ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_powerset]
  exact hlim.succ_lt (ZFSet.mem_vonNeumann.mp hx)

theorem omega_mem {γ : Ordinal.{0}} (hω : Ordinal.omega0 < γ) :
    Ordinal.omega0.toZFSet ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
  exact hω

theorem sep_mem {γ : Ordinal.{0}} {x : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) (P : ZFSet.{0} → Prop) :
    ZFSet.sep P x ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann]
  exact lt_of_le_of_lt (ZFSet.rank_mono (ZFSet.sep_subset (p := P)))
    (ZFSet.mem_vonNeumann.mp hx)

theorem regularity {γ : Ordinal.{0}} {x : ZFSet.{0}}
    (_hx : x ∈ ZFSet.vonNeumann γ) (hne : x ≠ ∅) :
    ∃ y ∈ x, x ∩ y = ∅ :=
  ZFSet.regularity x hne

end Grothendieck


/-- Full second-order replacement in `V_γ` for an initial inaccessible cardinal `γ`. -/
theorem vonNeumann_secondOrder_replacement {γ : Ordinal.{0}}
    (hcard : γ.card.IsInaccessible) (hord : γ.card.ord = γ)
    {A : ZFSet.{0}} (hA : A ∈ ZFSet.vonNeumann γ)
    (R : ZFSet.{0} → ZFSet.{0} → Prop)
    (hfun : ∀ x ∈ A, ∃! y, R x y)
    (hval : ∀ x ∈ A, ∀ y, R x y → y ∈ ZFSet.vonNeumann γ) :
    ∃ B : ZFSet.{0}, B ∈ ZFSet.vonNeumann γ ∧
      ∀ y : ZFSet.{0}, y ∈ B ↔ ∃ x ∈ A, R x y := by
  classical
  have hω : Ordinal.omega0 < γ := Grothendieck.omega0_lt_of_card_inaccessible hcard
  have hlim : Order.IsSuccLimit γ :=
    Grothendieck.isSuccLimit_of_card_inaccessible hcard hord
  let dom := {x : ZFSet.{0} // x ∈ A}
  have hchoose : ∀ x : dom, ∃ y : ZFSet.{0}, R x.val y := by
    intro x
    rcases hfun x.val x.property with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  let yof : dom → ZFSet.{0} := fun x => Exists.choose (hchoose x)
  have hyofR : ∀ x : dom, R x.val (yof x) := fun x => Exists.choose_spec (hchoose x)
  have hyofV : ∀ x : dom, yof x ∈ ZFSet.vonNeumann γ :=
    fun x => hval x.val x.property (yof x) (hyofR x)
  have huniq : ∀ (x : dom) (y : ZFSet.{0}), R x.val y → y = yof x := by
    intro x y hy
    rcases hfun x.val x.property with ⟨z, hz, hzu⟩
    have hyz : y = z := hzu y hy
    have hzy : yof x = z := hzu (yof x) (hyofR x)
    exact hyz.trans hzy.symm
  have hA_lt_card : A.card < γ.card := by
    have hcardA : A.card ≤ (ZFSet.vonNeumann A.rank).card :=
      ZFSet.card_mono (ZFSet.subset_vonNeumann_self A)
    have hpre := (Cardinal.preBeth_lt_preBeth (o₁ := A.rank) (o₂ := γ)).2
      (ZFSet.mem_vonNeumann.mp hA)
    have hpreord : Cardinal.preBeth γ = γ.card := by
      have h := hcard.preBeth_ord
      rwa [hord] at h
    have hpre2 : Cardinal.preBeth A.rank < γ.card := by
      simpa [hpreord] using hpre
    exact lt_of_le_of_lt hcardA (by simpa [ZFSet.card_vonNeumann] using hpre2)
  have hcof : γ.cof = γ.card := by
    simpa [hord] using hcard.isRegular.cof_ord
  have hdommk : Cardinal.mk dom = Cardinal.lift.{1, 0} A.card :=
    ZFSet.cardinalMk_coe_sort (x := A)
  have hdomcard : Cardinal.lift.{0, 1} (Cardinal.mk dom) <
      (Ordinal.lift.{1, 0} γ).cof := by
    rw [hdommk, ← Ordinal.lift_cof, hcof, Cardinal.lift_id']
    exact (Cardinal.lift_lt).2 hA_lt_card
  let f0 : dom → Ordinal.{0} := fun x => (yof x).rank
  have hf0 : ∀ x : dom, f0 x < γ := by
    intro x
    exact ZFSet.mem_vonNeumann.mp (hyofV x)
  have hsup : (⨆ x : dom, f0 x) < γ :=
    Ordinal.lift_iSup_lt_of_lt_cof hdomcard hf0
  let β : Ordinal.{0} := Order.succ (⨆ x : dom, f0 x)
  have hβγ : β < γ := hlim.succ_lt hsup
  have hVβ : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann γ :=
    ZFSet.mem_vonNeumann.mpr (by simpa [β] using hβγ)
  let B : ZFSet.{0} :=
    ZFSet.sep (fun y => ∃ x ∈ A, R x y) (ZFSet.vonNeumann β)
  refine ⟨B, ?_, ?_⟩
  · exact Grothendieck.sep_mem hVβ (fun y => ∃ x ∈ A, R x y)
  · intro y
    constructor
    · intro hyB
      exact (ZFSet.mem_sep.mp hyB).2
    · rintro ⟨x, hxA, hxy⟩
      let xd : dom := ⟨x, hxA⟩
      have hyeq : y = yof xd := huniq xd y hxy
      have hbdd : BddAbove (Set.range f0) := by
        refine ⟨γ, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact le_of_lt (hf0 z)
      have hle : f0 xd ≤ ⨆ z : dom, f0 z := le_ciSup hbdd xd
      have hlt : f0 xd < β := lt_of_le_of_lt hle (Order.lt_succ _)
      have hyVβ : y ∈ ZFSet.vonNeumann β := by
        rw [ZFSet.mem_vonNeumann, hyeq]
        exact hlt
      exact ZFSet.mem_sep.mpr ⟨hyVβ, ⟨x, hxA, hxy⟩⟩

/-- Root-level name for the replacement scheme in rank initial segments. -/
theorem vonNeumann_secondOrder_replacement' {γ : Ordinal.{0}}
    (hcard : γ.card.IsInaccessible) (hord : γ.card.ord = γ)
    {A : ZFSet.{0}} (hA : A ∈ ZFSet.vonNeumann γ)
    (R : ZFSet.{0} → ZFSet.{0} → Prop)
    (hfun : ∀ x ∈ A, ∃! y, R x y)
    (hval : ∀ x ∈ A, ∀ y, R x y → y ∈ ZFSet.vonNeumann γ) :
    ∃ B : ZFSet.{0}, B ∈ ZFSet.vonNeumann γ ∧
      ∀ y : ZFSet.{0}, y ∈ B ↔ ∃ x ∈ A, R x y :=
  vonNeumann_secondOrder_replacement hcard hord hA R hfun hval


/-! ## Finite-rank overhead lemmas (LEVEL4_SPEC §1.1, Astra §5.3) -/

theorem rank_lt_limit_of_le_add_nat {γ δ : Ordinal.{0}}
    (hlim : Order.IsSuccLimit δ) (hγδ : γ < δ) {x : ZFSet.{0}} {c : ℕ}
    (hx : x.rank ≤ γ + (c : Ordinal.{0})) : x.rank < δ := by
  have hadd : ∀ n : ℕ, γ + (n : Ordinal.{0}) < δ := by
    intro n
    induction n with
    | zero => simpa using hγδ
    | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← Order.succ_eq_add_one]
        exact hlim.succ_lt ih
  exact lt_of_le_of_lt hx (hadd c)

theorem mem_ambient_of_rank_le_add_nat {γ δ : Ordinal.{0}}
    (hlim : Order.IsSuccLimit δ) (hγδ : γ < δ) {x : ZFSet.{0}} {c : ℕ}
    (hx : x.rank ≤ γ + (c : Ordinal.{0})) : x ∈ ZFSet.vonNeumann δ :=
  ZFSet.mem_vonNeumann.mpr (rank_lt_limit_of_le_add_nat hlim hγδ hx)

theorem rank_kpair_le {x y : ZFSet.{0}} {α : Ordinal.{0}}
    (hx : x.rank ≤ α) (hy : y.rank ≤ α) :
    (ZFSet.pair x y).rank ≤ α + (2 : Ordinal.{0}) := by
  rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  have h2 : Order.succ (Order.succ α) = α + (2 : Ordinal.{0}) := by
    rw [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc, one_add_one_eq_two]
  rw [← h2]
  exact max_le (Order.succ_le_succ (Order.succ_le_succ hx))
    (Order.succ_le_succ (max_le (Order.succ_le_succ hx) (Order.succ_le_succ hy)))

theorem kpair_mem_ambient {γ δ : Ordinal.{0}}
    (hlim : Order.IsSuccLimit δ) (hγδ : γ < δ) {x y : ZFSet.{0}} {c : ℕ}
    (hx : x.rank ≤ γ + (c : Ordinal.{0})) (hy : y.rank ≤ γ + (c : Ordinal.{0})) :
    ZFSet.pair x y ∈ ZFSet.vonNeumann δ := by
  apply mem_ambient_of_rank_le_add_nat hlim hγδ (c := c + 2)
  calc
    (ZFSet.pair x y).rank ≤ (γ + (c : Ordinal.{0})) + (2 : Ordinal.{0}) := rank_kpair_le hx hy
    _ = γ + ((c + 2 : ℕ) : Ordinal.{0}) := by
      rw [add_assoc, Nat.cast_add, Nat.cast_ofNat]

theorem rank_rel_subset_le {A B R : ZFSet.{0}}
    (hR : ∀ p ∈ R, ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b) :
    R.rank ≤ max A.rank B.rank + ((3 : ℕ) : Ordinal.{0}) := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  rcases hR p hp with ⟨a, ha, b, hb, rfl⟩
  have ha' : a.rank ≤ max A.rank B.rank := le_trans (le_of_lt (ZFSet.rank_lt_of_mem ha)) (le_max_left _ _)
  have hb' : b.rank ≤ max A.rank B.rank := le_trans (le_of_lt (ZFSet.rank_lt_of_mem hb)) (le_max_right _ _)
  have h2 := rank_kpair_le ha' hb'
  have h3 : max A.rank B.rank + (2 : Ordinal.{0}) < max A.rank B.rank + ((3 : ℕ) : Ordinal.{0}) := by
    have h23 : ((3 : ℕ) : Ordinal.{0}) = (2 : Ordinal.{0}) + 1 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [h23, ← add_assoc]
    exact lt_add_one _
  exact lt_of_le_of_lt h2 h3

theorem rel_mem_ambient {γ δ : Ordinal.{0}}
    (hlim : Order.IsSuccLimit δ) (hγδ : γ < δ) {A B R : ZFSet.{0}}
    (hA : A.rank ≤ γ) (hB : B.rank ≤ γ)
    (hR : ∀ p ∈ R, ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b) :
    R ∈ ZFSet.vonNeumann δ := by
  apply mem_ambient_of_rank_le_add_nat hlim hγδ (c := 3)
  exact le_trans (rank_rel_subset_le hR) (add_le_add_left (max_le hA hB) ((3 : ℕ) : Ordinal.{0}))

/-! ## Frozen Garden Layer Universes A_α and Total Local Operator u_α (LEVEL4_SPEC §1.2) -/

/-- Layer universe A_α := V_{λ_α}. -/
noncomputable def gardenU (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0}) : ZFSet.{0} :=
  ZFSet.vonNeumann (inaccOrd h α)

/-- Ambient Garden domain A := V_K where K = λ_{ε₀} = kappaEps0 h. -/
noncomputable def gardenAmbientU (h : ∃ κ : Ordinal.{0}, TI κ) : ZFSet.{0} :=
  ZFSet.vonNeumann (kappaEps0 h)

/-- Total local universe operator u_α (LEVEL4_SPEC §1.2). -/
noncomputable def gardenUFnAt (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (x : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact if hord : x = x.rank.toZFSet ∧ x.rank < α then gardenU h x.rank else ∅

theorem gardenUFnAt_toZFSet_of_lt (h : ∃ κ : Ordinal.{0}, TI κ) {β α : Ordinal.{0}}
    (hβα : β < α) : gardenUFnAt h α β.toZFSet = gardenU h β := by
  classical
  unfold gardenUFnAt
  have hcond : β.toZFSet = (β.toZFSet).rank.toZFSet ∧ (β.toZFSet).rank < α := by
    rw [Ordinal.rank_toZFSet]
    exact ⟨rfl, hβα⟩
  rw [dite_eq_left hcond, Ordinal.rank_toZFSet]

theorem gardenUFnAt_default (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    {x : ZFSet.{0}} (hnot : ¬ (x = x.rank.toZFSet ∧ x.rank < α)) :
    gardenUFnAt h α x = ∅ := by
  classical
  unfold gardenUFnAt
  exact dite_eq_right hnot

theorem gardenUFnAt_mem_gardenU (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) (x : ZFSet.{0}) :
    gardenUFnAt h α x ∈ gardenU h α := by
  classical
  unfold gardenUFnAt
  by_cases hcond : x = x.rank.toZFSet ∧ x.rank < α
  · rw [dite_eq_left hcond, gardenU, gardenU, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
    exact inaccOrd_strictMono_all h hcond.2 hα
  · rw [dite_eq_right hcond]
    exact Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h α hα)

theorem gardenUFnAt_mem_ambient (h : ∃ κ : Ordinal.{0}, TI κ) (x : ZFSet.{0}) :
    gardenUFnAt h eps0 x ∈ gardenAmbientU h := by
  have heps : eps0 < leastTI h := lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h)
  have heq : gardenAmbientU h = gardenU h eps0 := by
    rw [gardenAmbientU, gardenU, inaccOrd_eps0_eq_kappaEps0]
  rw [heq]
  exact gardenUFnAt_mem_gardenU h heps x

theorem gardenU_subset_ambient (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < eps0) : gardenU h α ⊆ gardenAmbientU h := by
  have hlt : inaccOrd h α < kappaEps0 h := by
    rw [← inaccOrd_eps0_eq_kappaEps0 h]
    exact inaccOrd_strictMono_all h hα (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))
  exact ZFSet.vonNeumann_subset_of_le (le_of_lt hlt)

theorem gardenU_mem_ambient (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < eps0) : gardenU h α ∈ gardenAmbientU h := by
  rw [gardenU, gardenAmbientU, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
  rw [← inaccOrd_eps0_eq_kappaEps0 h]
  exact inaccOrd_strictMono_all h hα (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))

end Kether.Garden
