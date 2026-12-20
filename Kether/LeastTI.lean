/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.ReflectionSyntax
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.ZFC.Cardinal

/-!
# The least ordinal satisfying level-two reflection

This file defines the least ordinal satisfying the reflection scheme `TI`,
proves its basic closure properties, and derives that its cardinal is strongly
inaccessible.  The existence hypothesis is always an explicit parameter.
-/

@[expose] public section

namespace Kether

universe u

open FirstOrder

/-! ## A. The least reflection ordinal -/

noncomputable def leastTI (h : ∃ κ : Ordinal.{u}, TI κ) : Ordinal.{u} :=
  WellFounded.min wellFounded_lt {κ : Ordinal.{u} | TI κ} h

theorem leastTI_TI (h : ∃ κ : Ordinal.{u}, TI κ) : TI (leastTI h) := by
  simpa [leastTI] using
    (WellFounded.prop_min (p := fun κ : Ordinal.{u} => TI κ) wellFounded_lt h)

theorem leastTI_le (h : ∃ κ : Ordinal.{u}, TI κ) {κ : Ordinal.{u}} (hκ : TI κ) :
    leastTI h ≤ κ := by
  have hnot : ¬ κ < WellFounded.min wellFounded_lt {κ : Ordinal.{u} | TI κ} h := by
    simpa using (WellFounded.not_lt_min wellFounded_lt
      {κ : Ordinal.{u} | TI κ} (x := κ) hκ)
  exact le_of_not_gt (by simpa [leastTI] using hnot)

theorem not_TI_of_lt_leastTI (h : ∃ κ : Ordinal.{u}, TI κ) {α : Ordinal.{u}}
    (hα : α < leastTI h) : ¬ TI α := by
  intro hTI
  exact (not_le_of_gt hα) (leastTI_le h hTI)

/-! ## B. Rank-model heredity -/

private theorem mem_vonNeumann_of_mem {γ : Ordinal.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann γ) (hy : y ∈ x) :
    y ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann] at hx ⊢
  exact lt_trans (ZFSet.rank_lt_of_mem hy) hx

private theorem vonNeumann_mem_vonNeumann_of_lt {α β : Ordinal.{u}}
    (h : α < β) : ZFSet.vonNeumann α ∈ ZFSet.vonNeumann β := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
  exact h

private theorem lt_of_vonNeumann_mem_vonNeumann {α β : Ordinal.{u}}
    (h : ZFSet.vonNeumann α ∈ ZFSet.vonNeumann β) : α < β := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann] at h
  exact h

private theorem le_add_two (γ : Ordinal.{u}) : γ ≤ γ + (2 : ℕ) := by
  exact le_add_right le_rfl

private theorem mem_vonNeumann_add_two {γ : Ordinal.{u}} {x : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann γ) : x ∈ ZFSet.vonNeumann (γ + (2 : ℕ)) := by
  exact ZFSet.vonNeumann_subset_of_le (le_add_two γ) hx

/-! ## C. Basic closure properties of reflection ordinals -/

private def phiNonempty : ReflSentence :=
  .ex (.predR (Fin.last 0))

theorem TI.pos {κ : Ordinal.{u}} (hκ : TI κ) : 0 < κ := by
  have htop : ReflSat (κ + (2 : Ordinal.{u})) (∅ : ZFSet.{u})
      ReflFormula.top := by
    simp [ReflSat]
  rcases hκ 2 le_rfl (∅ : ZFSet.{u}) (ZFSet.empty_subset _)
    ReflFormula.top htop with ⟨α, hα, _⟩
  have h0 : (0 : Ordinal.{u}) ≤ α := by simp
  exact lt_of_le_of_lt h0 hα

private theorem TI.exists_between {κ : Ordinal.{u}} (hκ : TI κ)
    {β : Ordinal.{u}} (hβ : β < κ) :
    ∃ α, β < α ∧ α < κ := by
  let P : ZFSet.{u} → Prop := fun z => z = ZFSet.vonNeumann β
  have hβVκ : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann κ :=
    vonNeumann_mem_vonNeumann_of_lt hβ
  have hβR : ZFSet.vonNeumann β ∈
      ZFSet.sep P (ZFSet.vonNeumann κ) := by
    exact ZFSet.mem_sep.mpr ⟨hβVκ, rfl⟩
  have hupper : ReflSat (κ + (2 : Ordinal.{u}))
      (ZFSet.sep P (ZFSet.vonNeumann κ)) phiNonempty := by
    simp only [phiNonempty, ReflSat, ReflEval]
    refine ⟨⟨ZFSet.vonNeumann β,
      mem_vonNeumann_add_two (γ := κ) hβVκ⟩, ?_⟩
    change (ZFSet.vonNeumann β) ∈ ZFSet.sep P (ZFSet.vonNeumann κ)
    exact hβR
  rcases (TI_iff_pred κ).mp hκ 2 le_rfl P phiNonempty hupper with ⟨α, hα, hsat⟩
  rw [truncPred_sep_of_le (le_of_lt hα) P] at hsat
  simp only [phiNonempty, ReflSat, ReflEval, Fin.snoc_last] at hsat
  rcases hsat with ⟨x, hx⟩
  rw [ZFSet.mem_sep] at hx
  dsimp [P] at hx
  have hmem : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann α := by
    rw [← hx.2]
    exact hx.1
  exact ⟨α, lt_of_vonNeumann_mem_vonNeumann hmem, hα⟩

theorem TI.isSuccLimit {κ : Ordinal.{u}} (hκ : TI κ) : Order.IsSuccLimit κ := by
  rw [Ordinal.isSuccLimit_iff]
  constructor
  · exact ne_of_gt hκ.pos
  · intro β hβ
    rw [CovBy] at hβ
    rcases hκ.exists_between hβ.1 with ⟨α, hβα, hακ⟩
    exact hβ.2 hβα hακ

private theorem TI.succ_lt {κ : Ordinal.{u}} (hκ : TI κ) {β : Ordinal.{u}}
    (hβ : β < κ) : β + 1 < κ := by
  rcases hκ.exists_between hβ with ⟨α, hβα, hακ⟩
  have hs : Order.succ β ≤ α := Order.succ_le_of_lt hβα
  have hs' : β + 1 ≤ α := by simpa [Order.succ_eq_add_one] using hs
  exact lt_of_le_of_lt hs' hακ

private def phiLim : ReflSentence :=
  .conj (.ex (.predR 0))
    (.all (.imp (.predR 0) (.ex (.conj (.predR 1) (.mem 0 1)))))

private def phiLimCond (γ : Ordinal.{u}) : Prop :=
  (∃ e : RankModel (γ + (2 : ℕ)), e.val ∈ ZFSet.vonNeumann γ) ∧
    ∀ x : RankModel (γ + (2 : ℕ)), x.val ∈ ZFSet.vonNeumann γ →
      ∃ y : RankModel (γ + (2 : ℕ)),
        y.val ∈ ZFSet.vonNeumann γ ∧ x.val ∈ y.val

private theorem reflSat_phiLim_iff_clean (γ : Ordinal.{u}) :
    ReflSat (γ + (2 : ℕ)) (ZFSet.vonNeumann γ) phiLim ↔ phiLimCond γ := by
  dsimp only [phiLimCond]
  simp only [phiLim, ReflSat, ReflEval, ReflFormula.imp, ReflFormula.all]
  simp only [show (0 : Fin 1) = Fin.last 0 from rfl,
    show (1 : Fin 2) = Fin.last 1 from rfl,
    show (0 : Fin 2) = (Fin.last 0).castSucc from rfl,
    Fin.snoc_last, Fin.snoc_castSucc]
  classical
  push Not
  rfl

private theorem isSuccLimit_of_phiLimCond {γ : Ordinal.{u}}
    (hcond : phiLimCond γ) : Order.IsSuccLimit γ := by
  rcases hcond with ⟨⟨e, he⟩, hstep⟩
  rw [Ordinal.isSuccLimit_iff]
  constructor
  · intro hγ0
    simp [hγ0] at he
  · intro β hβ
    rw [CovBy] at hβ
    have hβVγ : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann γ :=
      vonNeumann_mem_vonNeumann_of_lt hβ.1
    let x : RankModel (γ + (2 : ℕ)) :=
      ⟨ZFSet.vonNeumann β, mem_vonNeumann_add_two hβVγ⟩
    rcases hstep x hβVγ with ⟨y, hyγ, hxy⟩
    have hyrank : y.val.rank < γ := by
      simpa [ZFSet.mem_vonNeumann] using hyγ
    have hxrank : x.val.rank = β := ZFSet.rank_vonNeumann β
    have hβy : β < y.val.rank := by
      simpa [hxrank] using (ZFSet.rank_lt_of_mem hxy)
    exact hβ.2 hβy hyrank

private theorem phiLimCond_of_isSuccLimit {γ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) : phiLimCond γ := by
  have hpos : 0 < γ := hlim.pos
  have hnomem0 : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann γ := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact hpos
  refine ⟨⟨⟨(∅ : ZFSet.{u}), mem_vonNeumann_add_two hnomem0⟩, hnomem0⟩, ?_⟩
  intro x hxγ
  have hxrank : x.val.rank < γ := by simpa [ZFSet.mem_vonNeumann] using hxγ
  have hslt : Order.succ x.val.rank < γ := by
    rcases (not_covBy_iff hxrank).mp (hlim.isSuccPrelimit x.val.rank) with
      ⟨δ, hxδ, hδγ⟩
    exact lt_of_le_of_lt (Order.succ_le_of_lt hxδ) hδγ
  let y : ZFSet.{u} := {x.val}
  have hyrank : y.rank < γ := by simpa [y, ZFSet.rank_singleton] using hslt
  refine ⟨⟨y, mem_vonNeumann_add_two ((ZFSet.mem_vonNeumann).mpr hyrank)⟩,
    (ZFSet.mem_vonNeumann).mpr hyrank, ?_⟩
  simp [y]

private theorem reflSat_phiLim_iff (γ : Ordinal.{u}) :
    ReflSat (γ + (2 : ℕ)) (ZFSet.vonNeumann γ) phiLim ↔
      Order.IsSuccLimit γ := by
  rw [reflSat_phiLim_iff_clean γ]
  exact ⟨isSuccLimit_of_phiLimCond, phiLimCond_of_isSuccLimit⟩

private theorem TI.omega0_lt {κ : Ordinal.{u}} (hκ : TI κ) :
    Ordinal.omega0 < κ := by
  have hlim := hκ.isSuccLimit
  have hphi : ReflSat (κ + (2 : ℕ)) (ZFSet.vonNeumann κ) phiLim :=
    (reflSat_phiLim_iff κ).mpr hlim
  have hR : ZFSet.vonNeumann κ ⊆ ZFSet.vonNeumann κ := subset_rfl
  rcases hκ 2 le_rfl (ZFSet.vonNeumann κ) hR phiLim hphi with ⟨α, hα, hsat⟩
  have htr : truncPred (ZFSet.vonNeumann κ) α = ZFSet.vonNeumann α := by
    ext x
    rw [mem_truncPred]
    constructor
    · rintro ⟨hx, _⟩
      exact hx
    · intro hx
      exact ⟨hx, ZFSet.vonNeumann_subset_of_le (le_of_lt hα) hx⟩
  have hαlim : Order.IsSuccLimit α := by
    apply (reflSat_phiLim_iff α).mp
    rw [htr] at hsat
    exact hsat
  exact lt_of_le_of_lt (Ordinal.omega0_le_of_isSuccLimit hαlim) hα

/-! ## D. Rank-layered two-variable coding -/

private def bdD (B : ZFSet.{u}) : ZFSet.{u} := {B}
private def bdH (B : ZFSet.{u}) : ZFSet.{u} := {bdD B}
private def bdS (B : ZFSet.{u}) (x : {x // x ∈ B}) : ZFSet.{u} :=
  {B, x.val}
private noncomputable def bdM (B : ZFSet.{u}) (f : {x // x ∈ B} → Ordinal.{u})
    (x : {x // x ∈ B}) : Ordinal.{u} :=
  max (B.rank + 2) (f x)
private noncomputable def bdQ (B : ZFSet.{u}) (f : {x // x ∈ B} → Ordinal.{u})
    (x : {x // x ∈ B}) : ZFSet.{u} :=
  insert B {bdS B x, ZFSet.vonNeumann (bdM B f x)}
private def bdPred (B : ZFSet.{u}) (f : {x // x ∈ B} → Ordinal.{u})
    (z : ZFSet.{u}) : Prop :=
  z = bdD B ∨ z = bdH B ∨ (∃ x, z = bdS B x) ∨ (∃ x, z = bdQ B f x)

private theorem rank_bdD (B : ZFSet.{u}) : (bdD B).rank = B.rank + 1 := by
  rw [bdD, ZFSet.rank_singleton, Order.succ_eq_add_one]

private theorem rank_bdH (B : ZFSet.{u}) : (bdH B).rank = B.rank + 2 := by
  rw [bdH, ZFSet.rank_singleton, rank_bdD, Order.succ_eq_add_one]
  rw [← one_add_one_eq_two, add_assoc]

private theorem rank_bdS {B : ZFSet.{u}} (x : {x // x ∈ B}) :
    (bdS B x).rank = B.rank + 1 := by
  have hx : x.val.rank < B.rank := ZFSet.rank_lt_of_mem x.property
  have hmax : max (Order.succ B.rank) (Order.succ x.val.rank) =
      Order.succ B.rank := by
    apply max_eq_left
    exact le_of_lt (Order.succ_lt_succ hx)
  rw [bdS, ZFSet.rank_pair, hmax, Order.succ_eq_add_one]

private theorem rank_bdQ (B : ZFSet.{u}) (f : {x // x ∈ B} → Ordinal.{u})
    (x : {x // x ∈ B}) :
    (bdQ B f x).rank = bdM B f x + 1 := by
  have hBm : B.rank < bdM B f x := by
    have h : B.rank + 2 ≤ bdM B f x := le_max_left _ _
    have hpos : (0 : Ordinal.{u}) < 2 := lt_trans zero_lt_one one_lt_two
    exact lt_of_lt_of_le (lt_add_of_pos_right B.rank hpos) h
  have hS : (bdS B x).rank = B.rank + 1 := rank_bdS x
  have hV : (ZFSet.vonNeumann (bdM B f x)).rank = bdM B f x :=
    ZFSet.rank_vonNeumann _
  have hPair : ({bdS B x, ZFSet.vonNeumann (bdM B f x)} : ZFSet.{u}).rank =
      bdM B f x + 1 := by
    rw [ZFSet.rank_pair, hS, hV, Order.succ_eq_add_one, Order.succ_eq_add_one]
    apply max_eq_right
    have h : B.rank + 2 ≤ bdM B f x := le_max_left _ _
    have h' : B.rank + 1 + 1 ≤ bdM B f x := by
      simpa [← one_add_one_eq_two, add_assoc] using h
    exact le_trans h' (le_add_right le_rfl)
  rw [bdQ, ZFSet.rank_insert, hPair]
  apply max_eq_right
  exact le_trans (Order.succ_le_of_lt hBm) (le_add_right le_rfl)

private theorem rank_lt_bdM (B : ZFSet.{u}) (f : {x // x ∈ B} → Ordinal.{u})
    (x : {x // x ∈ B}) : B.rank < bdM B f x := by
  have h : B.rank + 2 ≤ bdM B f x := le_max_left _ _
  have hlt : B.rank < B.rank + 2 := by
    rw [← one_add_one_eq_two]
    have h1 : B.rank < B.rank + 1 := lt_add_of_pos_right B.rank zero_lt_one
    simp
  exact lt_of_lt_of_le hlt h

private theorem add_one_lt_add_two (α : Ordinal.{u}) : α + 1 < α + 2 := by
  simp [← one_add_one_eq_two]

private theorem bdPred_rank_gt {B : ZFSet.{u}}
    (f : {x // x ∈ B} → Ordinal.{u}) {z : ZFSet.{u}} (hz : bdPred B f z) :
    B.rank < z.rank := by
  rcases hz with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [rank_bdD]
    exact lt_add_of_pos_right B.rank zero_lt_one
  · rw [rank_bdH]
    have h1 : B.rank < B.rank + 1 := lt_add_of_pos_right B.rank zero_lt_one
    have h2 : B.rank + 1 < B.rank + 2 := by
      rw [← one_add_one_eq_two]
      simp
    exact lt_trans h1 h2
  · rw [rank_bdS]
    exact lt_add_of_pos_right B.rank zero_lt_one
  · rw [rank_bdQ]
    exact lt_trans (rank_lt_bdM B f x) (lt_add_of_pos_right _ zero_lt_one)

private theorem bdPred_mem_vonNeumann {κ : Ordinal.{u}} (hκ : TI κ)
    {B : ZFSet.{u}} (hB : B ∈ ZFSet.vonNeumann κ)
    (f : {x // x ∈ B} → Ordinal.{u}) (hf : ∀ x, f x < κ)
    {z : ZFSet.{u}} (hz : bdPred B f z) : z ∈ ZFSet.vonNeumann κ := by
  rw [ZFSet.mem_vonNeumann] at hB ⊢
  have h1 : B.rank + 1 < κ := hκ.succ_lt hB
  have h2raw : (B.rank + 1) + 1 < κ := hκ.succ_lt h1
  have h2 : B.rank + 2 < κ := by
    simpa [← one_add_one_eq_two, add_assoc] using h2raw
  rcases hz with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · simpa [rank_bdD] using h1
  · simpa [rank_bdH] using h2
  · simpa [rank_bdS] using h1
  · have hm : bdM B f x < κ := max_lt h2 (hf x)
    have hm1 : bdM B f x + 1 < κ := hκ.succ_lt hm
    simpa [rank_bdQ] using hm1

private theorem bdPred_mem_add_two_sep {κ : Ordinal.{u}} (hκ : TI κ)
    {B : ZFSet.{u}} (hB : B ∈ ZFSet.vonNeumann κ)
    (f : {x // x ∈ B} → Ordinal.{u}) (hf : ∀ x, f x < κ)
    {z : ZFSet.{u}} (hz : bdPred B f z) :
    z ∈ ZFSet.vonNeumann (κ + (2 : ℕ)) ∧
      z ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann κ) := by
  have h := bdPred_mem_vonNeumann hκ hB f hf hz
  exact ⟨mem_vonNeumann_add_two h, ZFSet.mem_sep.mpr ⟨h, hz⟩⟩

private theorem not_bdPred_self (B : ZFSet.{u})
    (f : {x // x ∈ B} → Ordinal.{u}) : ¬ bdPred B f B := by
  intro hz
  exact (lt_irrefl _) (bdPred_rank_gt f hz)

private theorem bdS_ne_bdD {B : ZFSet.{u}} (x : {x // x ∈ B}) :
    bdS B x ≠ bdD B := by
  intro h
  have hxmem : x.val ∈ bdS B x := by simp [bdS]
  rw [h, bdD] at hxmem
  have hxeq : x.val = B := by simpa using hxmem
  have hlt := ZFSet.rank_lt_of_mem x.property
  rw [hxeq] at hlt
  exact (lt_irrefl _) hlt

private theorem bdS_ne_B {B : ZFSet.{u}} (x : {x // x ∈ B}) :
    bdS B x ≠ B := by
  intro h
  have hmem : B ∈ bdS B x := by simp [bdS]
  rw [h] at hmem
  exact (lt_irrefl B.rank (ZFSet.rank_lt_of_mem hmem)).elim

private theorem bdS_inj {B : ZFSet.{u}} {x t : {x // x ∈ B}}
    (h : bdS B x = bdS B t) : x = t := by
  have hmem : x.val ∈ bdS B t := by rw [← h]; simp [bdS]
  rw [bdS, ZFSet.mem_pair] at hmem
  rcases hmem with hx | hx
  · have hlt := ZFSet.rank_lt_of_mem x.property
    rw [hx] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact Subtype.ext hx

private theorem not_bdPred_of_mem_bdS {B : ZFSet.{u}}
    (f : {x // x ∈ B} → Ordinal.{u}) {x : {x // x ∈ B}} {y : ZFSet.{u}}
    (hy : y ∈ bdS B x) : ¬ bdPred B f y := by
  intro hyp
  rw [bdS, ZFSet.mem_pair] at hy
  have hgt := bdPred_rank_gt f hyp
  rcases hy with rfl | rfl
  · exact (lt_irrefl _) hgt
  · exact (not_lt_of_gt hgt) (ZFSet.rank_lt_of_mem x.property)

private theorem eq_bdQ_of_bdS_mem {B : ZFSet.{u}}
    (f : {x // x ∈ B} → Ordinal.{u}) {x : {x // x ∈ B}} {y : ZFSet.{u}}
    (hy : bdPred B f y) (hmem : bdS B x ∈ y) : y = bdQ B f x := by
  rcases hy with rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : bdS B x = B := by simpa [bdD] using hmem
    exact (bdS_ne_B x h1).elim
  · have h1 : bdS B x = bdD B := by simpa [bdH] using hmem
    exact (bdS_ne_bdD x h1).elim
  · rw [bdS, ZFSet.mem_pair] at hmem
    rcases hmem with h1 | h1
    · exact (bdS_ne_B x h1).elim
    · have hlt := ZFSet.rank_lt_of_mem t.property
      have hrank := congrArg ZFSet.rank h1
      rw [rank_bdS] at hrank; rw [← hrank] at hlt
      have hloop : B.rank < B.rank :=
        lt_trans (lt_add_of_pos_right B.rank zero_lt_one) hlt
      exact (lt_irrefl _ hloop).elim
  · rw [bdQ, ZFSet.mem_insert_iff, ZFSet.mem_pair] at hmem
    rcases hmem with h1 | h1 | h1
    · exact (bdS_ne_B x h1).elim
    · have hxt : x = t := bdS_inj h1
      subst hxt
      rfl
    · have hrank := congrArg ZFSet.rank h1
      rw [rank_bdS, ZFSet.rank_vonNeumann] at hrank
      have hle : B.rank + 2 ≤ bdM B f t := le_max_left _ _
      rw [← hrank] at hle
      have hlt : B.rank + 1 < B.rank + 2 := by
        simp [← one_add_one_eq_two]
      exact (not_lt_of_ge hle hlt).elim

private def phiBd : ReflSentence :=
  .conj
    (.ex (.conj (.predR 0) (.all (.imp (.mem 1 0) (.predR 1)))))
    (.all (.imp (.predR 0) (.ex (.conj (.predR 1) (.disj (.mem 0 1) (.mem 1 0))))))

private def phiBdModelCond (γ : Ordinal.{u}) (R : ZFSet.{u}) : Prop :=
  (∃ x : RankModel (γ + (2 : ℕ)), x.val ∈ R ∧
    ∀ y : RankModel (γ + (2 : ℕ)), y.val ∈ x.val → y.val ∈ R) ∧
  (∀ x : RankModel (γ + (2 : ℕ)), x.val ∈ R →
    ∃ y : RankModel (γ + (2 : ℕ)), y.val ∈ R ∧ (x.val ∉ y.val → y.val ∈ x.val))

private theorem eval_phiBd_iff_model (γ : Ordinal.{u}) (R : ZFSet.{u}) :
    ReflSat (γ + (2 : ℕ)) R phiBd ↔ phiBdModelCond γ R := by
  dsimp only [phiBdModelCond]
  simp only [phiBd, ReflSat, ReflEval, ReflFormula.imp, ReflFormula.all,
    ReflFormula.disj]
  simp only [show (0 : Fin 1) = Fin.last 0 from rfl,
    show (1 : Fin 2) = Fin.last 1 from rfl,
    show (0 : Fin 2) = (Fin.last 0).castSucc from rfl,
    Fin.snoc_last, Fin.snoc_castSucc]
  classical
  push Not
  rfl

private theorem phiBdModelCond_iff_raw (γ : Ordinal.{u}) (R : ZFSet.{u}) :
    phiBdModelCond γ R ↔
      (∃ x ∈ ZFSet.vonNeumann (γ + (2 : ℕ)),
        x ∈ R ∧ ∀ y ∈ ZFSet.vonNeumann (γ + (2 : ℕ)), y ∈ x → y ∈ R) ∧
      (∀ x ∈ ZFSet.vonNeumann (γ + (2 : ℕ)), x ∈ R →
        ∃ y ∈ ZFSet.vonNeumann (γ + (2 : ℕ)),
          y ∈ R ∧ (x ∈ y ∨ y ∈ x)) := by
  dsimp only [phiBdModelCond]
  constructor
  · rintro ⟨⟨x, hxR, hxT⟩, hN⟩
    constructor
    · refine ⟨x.val, x.property, hxR, ?_⟩
      intro y hyV hyx
      exact hxT ⟨y, hyV⟩ hyx
    · intro x hxV hxR
      rcases hN ⟨x, hxV⟩ hxR with ⟨y, hyR, hrel⟩
      refine ⟨y.val, y.property, hyR, ?_⟩
      exact or_iff_not_imp_left.mpr hrel
  · rintro ⟨⟨x, hxV, hxR, hxT⟩, hN⟩
    constructor
    · refine ⟨⟨x, hxV⟩, hxR, ?_⟩
      intro y hyx
      exact hxT y.val y.property hyx
    · intro x hxR
      rcases hN x.val x.property hxR with ⟨y, hyV, hyR, hrel⟩
      refine ⟨⟨y, hyV⟩, hyR, ?_⟩
      exact hrel.resolve_left

private theorem eval_phiBd_iff (γ : Ordinal.{u}) (R : ZFSet.{u}) :
    ReflSat (γ + (2 : ℕ)) R phiBd ↔
      (∃ x ∈ ZFSet.vonNeumann (γ + (2 : ℕ)),
        x ∈ R ∧ ∀ y ∈ ZFSet.vonNeumann (γ + (2 : ℕ)), y ∈ x → y ∈ R) ∧
      (∀ x ∈ ZFSet.vonNeumann (γ + (2 : ℕ)), x ∈ R →
        ∃ y ∈ ZFSet.vonNeumann (γ + (2 : ℕ)),
          y ∈ R ∧ (x ∈ y ∨ y ∈ x)) := by
  rw [eval_phiBd_iff_model, phiBdModelCond_iff_raw]

private theorem sat_phiBd_upper {κ : Ordinal.{u}} (hκ : TI κ)
    {B : ZFSet.{u}} (hB : B ∈ ZFSet.vonNeumann κ)
    (f : {x // x ∈ B} → Ordinal.{u}) (hf : ∀ x, f x < κ) :
    ReflSat (κ + (2 : ℕ))
      (ZFSet.sep (bdPred B f) (ZFSet.vonNeumann κ)) phiBd := by
  rw [eval_phiBd_iff]
  have hD := bdPred_mem_add_two_sep (z := bdD B) hκ hB f hf (by simp [bdPred])
  have hH := bdPred_mem_add_two_sep (z := bdH B) hκ hB f hf (by simp [bdPred])
  have hS : ∀ x, bdS B x ∈ ZFSet.vonNeumann (κ + (2 : ℕ)) ∧
      bdS B x ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann κ) :=
    fun x => bdPred_mem_add_two_sep hκ hB f hf (by simp [bdPred])
  have hQ : ∀ x, bdQ B f x ∈ ZFSet.vonNeumann (κ + (2 : ℕ)) ∧
      bdQ B f x ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann κ) :=
    fun x => bdPred_mem_add_two_sep hκ hB f hf (by simp [bdPred])
  constructor
  · refine ⟨bdH B, hH.1, hH.2, ?_⟩
    intro y _ hy
    rw [bdH, ZFSet.mem_singleton] at hy
    subst y
    exact hD.2
  · intro x _ hxR
    have hx : bdPred B f x := (ZFSet.mem_sep.mp hxR).2
    rcases hx with rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨bdH B, hH.1, hH.2, Or.inl (by simp [bdH])⟩
    · exact ⟨bdD B, hD.1, hD.2, Or.inr (by simp [bdH])⟩
    · exact ⟨bdQ B f t, (hQ t).1, (hQ t).2, Or.inl (by simp [bdQ])⟩
    · exact ⟨bdS B t, (hS t).1, (hS t).2, Or.inr (by simp [bdQ])⟩

private theorem eq_bdH_of_phiBd_witness {B : ZFSet.{u}}
    (f : {x // x ∈ B} → Ordinal.{u}) {α : Ordinal.{u}} {w : ZFSet.{u}}
    (hwV : w ∈ ZFSet.vonNeumann (α + (2 : ℕ)))
    (hwR : w ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann α))
    (hwT : ∀ y ∈ ZFSet.vonNeumann (α + (2 : ℕ)), y ∈ w →
      y ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann α))
    (hwPred : bdPred B f w) : w = bdH B := by
  rcases hwPred with rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hwin : B ∈ bdD B := by simp [bdD]
    have hBV2 : B ∈ ZFSet.vonNeumann (α + (2 : ℕ)) :=
      mem_vonNeumann_of_mem hwV hwin
    have hR : B ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann α) :=
      hwT B hBV2 hwin
    exact (not_bdPred_self B f (ZFSet.mem_sep.mp hR).2).elim
  · rfl
  · have hwin : B ∈ bdS B t := by simp [bdS]
    have hBV2 : B ∈ ZFSet.vonNeumann (α + (2 : ℕ)) :=
      mem_vonNeumann_of_mem hwV hwin
    have hR : B ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann α) :=
      hwT B hBV2 hwin
    exact (not_bdPred_self B f (ZFSet.mem_sep.mp hR).2).elim
  · have hwin : B ∈ bdQ B f t := by simp [bdQ]
    have hBV2 : B ∈ ZFSet.vonNeumann (α + (2 : ℕ)) :=
      mem_vonNeumann_of_mem hwV hwin
    have hR : B ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann α) :=
      hwT B hBV2 hwin
    exact (not_bdPred_self B f (ZFSet.mem_sep.mp hR).2).elim

private theorem decode_phiBd_step {B : ZFSet.{u}}
    (f : {x // x ∈ B} → Ordinal.{u}) {α : Ordinal.{u}}
    (hN : ∀ x ∈ ZFSet.vonNeumann (α + (2 : ℕ)),
      x ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann α) →
      ∃ y ∈ ZFSet.vonNeumann (α + (2 : ℕ)),
        y ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann α) ∧ (x ∈ y ∨ y ∈ x))
    (hBrank2 : B.rank + 2 < α) (x : {x // x ∈ B}) : f x < α := by
  have hBrank1 : B.rank + 1 < α :=
    lt_trans (add_one_lt_add_two B.rank) hBrank2
  have hSα : bdS B x ∈ ZFSet.vonNeumann α := by
    rw [ZFSet.mem_vonNeumann, rank_bdS]
    exact hBrank1
  have hSR : bdS B x ∈ ZFSet.sep (bdPred B f) (ZFSet.vonNeumann α) :=
    ZFSet.mem_sep.mpr ⟨hSα, by simp [bdPred]⟩
  have hSV2 : bdS B x ∈ ZFSet.vonNeumann (α + (2 : ℕ)) :=
    mem_vonNeumann_add_two hSα
  rcases hN (bdS B x) hSV2 hSR with ⟨y, _, hyR, hrel⟩
  have hyPred : bdPred B f y := (ZFSet.mem_sep.mp hyR).2
  have hyα : y ∈ ZFSet.vonNeumann α := (ZFSet.mem_sep.mp hyR).1
  have hmem : bdS B x ∈ y := by
    rcases hrel with hmem | hmem
    · exact hmem
    · exact (not_bdPred_of_mem_bdS f hmem hyPred).elim
  have hyEq : y = bdQ B f x := eq_bdQ_of_bdS_mem f hyPred hmem
  have hyRank : y.rank < α := (ZFSet.mem_vonNeumann.mp hyα)
  have hmRank : bdM B f x + 1 < α := by
    simpa [hyEq, rank_bdQ] using hyRank
  have hmLt : bdM B f x < α :=
    lt_trans (lt_add_of_pos_right _ zero_lt_one) hmRank
  exact lt_of_le_of_lt (le_max_right _ _) hmLt

private theorem decode_phiBd_lower {B : ZFSet.{u}}
    (f : {x // x ∈ B} → Ordinal.{u}) {α : Ordinal.{u}}
    (hsat : ReflSat (α + (2 : ℕ))
      (ZFSet.sep (bdPred B f) (ZFSet.vonNeumann α)) phiBd) :
    ∀ x, f x < α := by
  rw [eval_phiBd_iff] at hsat
  rcases hsat with ⟨⟨w, hwV, hwR, hwT⟩, hN⟩
  have hwα : w ∈ ZFSet.vonNeumann α := (ZFSet.mem_sep.mp hwR).1
  have hwPred : bdPred B f w := (ZFSet.mem_sep.mp hwR).2
  have hwEq : w = bdH B := eq_bdH_of_phiBd_witness f hwV hwR hwT hwPred
  have hwRank : w.rank < α := (ZFSet.mem_vonNeumann.mp hwα)
  have hBrank2 : B.rank + 2 < α := by
    simpa [hwEq, rank_bdH] using hwRank
  intro x
  exact decode_phiBd_step f hN hBrank2 x

theorem TI.bounded_on_set {κ : Ordinal.{u}} (hκ : TI κ)
    {B : ZFSet.{u}} (hB : B ∈ ZFSet.vonNeumann κ)
    (f : {x // x ∈ B} → Ordinal.{u}) (hf : ∀ x, f x < κ) :
    ∃ α < κ, ∀ x, f x < α := by
  have hupper : ReflSat (κ + (2 : ℕ))
      (ZFSet.sep (bdPred B f) (ZFSet.vonNeumann κ)) phiBd :=
    sat_phiBd_upper hκ hB f hf
  rcases (TI_iff_pred κ).mp hκ 2 le_rfl (bdPred B f) phiBd hupper with
    ⟨α, hα, hsat⟩
  rw [truncPred_sep_of_le (le_of_lt hα) (bdPred B f)] at hsat
  exact ⟨α, hα, decode_phiBd_lower f hsat⟩

/-! ## E. Cofinality, regularity and inaccessibility -/

private theorem TI.mk_lt_lift_cof {κ : Ordinal.{u}} (hκ : TI κ)
    {B : ZFSet.{u}} (hB : B ∈ ZFSet.vonNeumann κ) :
    Cardinal.mk {x // x ∈ B} < Cardinal.lift.{u + 1, u} κ.cof := by
  by_contra hnot
  have hle : Cardinal.lift.{u + 1, u} κ.cof ≤ Cardinal.mk {x // x ∈ B} := le_of_not_gt hnot
  obtain ⟨S, hScof, hmkS⟩ := Order.exists_cof_eq (Set.Iio κ)
  have hScofEq : Cardinal.mk S = Cardinal.lift.{u + 1, u} κ.cof := by
    rw [hmkS, Ordinal.cof_Iio, ← Ordinal.lift_cof]
  have hleS : Cardinal.mk S ≤ Cardinal.mk {x // x ∈ B} := by
    rwa [hScofEq]
  rcases (Cardinal.le_def S {x // x ∈ B}).mp hleS with ⟨e⟩
  let f : {x // x ∈ B} → Ordinal.{u} :=
    Function.extend e (fun s : S => (s.val : Ordinal.{u})) (fun _ => 0)
  have hval : ∀ s : S, f (e s) = (s.val : Ordinal.{u}) := by
    intro s; exact Function.Injective.extend_apply e.injective _ _ s
  have hf : ∀ x, f x < κ := by
    intro x
    by_cases hx : ∃ s : S, e s = x
    · rcases hx with ⟨s, hxs⟩
      rw [← hxs, hval s]
      exact s.val.property
    · have hzero : f x = 0 := by dsimp [f]; exact Function.extend_apply' _ _ x hx
      rw [hzero]
      exact hκ.pos
  rcases hκ.bounded_on_set hB f hf with ⟨α, hα, hbound⟩
  rcases hScof (⟨α, hα⟩ : Set.Iio κ) with ⟨s, hsS, hleαs⟩
  let ss : S := ⟨s, hsS⟩
  have hlt : f (e ss) < α := hbound (e ss)
  rw [hval ss] at hlt
  exact (not_le_of_gt hlt) hleαs

private theorem TI.zfCard_lt_cof {κ : Ordinal.{u}} (hκ : TI κ)
    {B : ZFSet.{u}} (hB : B ∈ ZFSet.vonNeumann κ) :
    B.card < κ.cof := by
  have h := hκ.mk_lt_lift_cof hB
  rw [ZFSet.cardinalMk_coe_sort] at h
  exact (Cardinal.lift_lt.mp h)

private theorem TI.card_lt_cof_of_lt {κ : Ordinal.{u}} (hκ : TI κ)
    {β : Ordinal.{u}} (hβ : β < κ) : β.card < κ.cof := by
  have hV : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann κ :=
    vonNeumann_mem_vonNeumann_of_lt hβ
  exact lt_of_le_of_lt (Ordinal.card_le_card_vonNeumann β)
    (hκ.zfCard_lt_cof hV)

private theorem TI.cof_ord_eq {κ : Ordinal.{u}} (hκ : TI κ) :
    κ.cof.ord = κ := by
  apply le_antisymm (Ordinal.ord_cof_le κ)
  by_contra hnot
  have hlt : κ.cof.ord < κ := lt_of_not_ge hnot
  have h := hκ.card_lt_cof_of_lt hlt
  rw [Cardinal.card_ord] at h
  exact (lt_irrefl _) h

private theorem TI.cof_eq_card {κ : Ordinal.{u}} (hκ : TI κ) :
    κ.cof = κ.card := by
  rw [← Cardinal.card_ord κ.cof, hκ.cof_ord_eq]

theorem TI.card_ord_eq {κ : Ordinal.{u}} (hκ : TI κ) : κ.card.ord = κ := by
  rw [← hκ.cof_eq_card]
  exact hκ.cof_ord_eq

theorem TI.aleph0_lt_card {κ : Ordinal.{u}} (hκ : TI κ) :
    Cardinal.aleph0 < κ.card := by
  have h := hκ.card_lt_cof_of_lt hκ.omega0_lt
  rwa [Ordinal.card_omega0, hκ.cof_eq_card] at h

theorem TI.add_omega0_lt {κ : Ordinal.{u}} (hκ : TI κ)
    {α : Ordinal.{u}} (hα : α < κ) : α + Ordinal.omega0 < κ := by
  by_contra hnot
  have hle : κ ≤ α + Ordinal.omega0 := le_of_not_gt hnot
  have hcardle : κ.card ≤ (α + Ordinal.omega0).card := Ordinal.card_le_card hle
  have hsum : (α + Ordinal.omega0).card = α.card + Cardinal.aleph0 := by
    rw [Ordinal.card_add, Ordinal.card_omega0]
  rw [hsum] at hcardle
  have hαcard : α.card < κ.card := by
    have h := hκ.card_lt_cof_of_lt hα
    rwa [hκ.cof_eq_card] at h
  have hc : Cardinal.aleph0 ≤ κ.card := (hκ.aleph0_lt_card).le
  have hsum_lt : α.card + Cardinal.aleph0 < κ.card :=
    Cardinal.add_lt_of_lt hc hαcard hκ.aleph0_lt_card
  exact (not_lt_of_ge hcardle) hsum_lt

theorem TI.isStrongLimit {κ : Ordinal.{u}} (hκ : TI κ) :
    Cardinal.IsStrongLimit κ.card := by
  constructor
  · have h0 : (0 : Cardinal.{u}) < κ.card := by
      exact lt_of_le_of_lt (by simp) hκ.aleph0_lt_card
    exact h0.ne'
  · intro μ hμ
    let β : Ordinal.{u} := μ.ord
    have hβcard : β.card = μ := Cardinal.card_ord μ
    have hβlt : β < κ := by
      rw [← hκ.card_ord_eq]; exact Cardinal.lt_ord.mpr (by simpa [β] using hμ)
    have hβ1 : β + 1 < κ := hκ.succ_lt hβlt
    let B : ZFSet.{u} := ZFSet.vonNeumann (β + 1)
    have hB : B ∈ ZFSet.vonNeumann κ :=
      vonNeumann_mem_vonNeumann_of_lt hβ1
    have hle : (2 : Cardinal.{u}) ^ μ ≤ B.card := by
      have hv : β.card ≤ (ZFSet.vonNeumann β).card :=
        Ordinal.card_le_card_vonNeumann β
      have hpow : (2 : Cardinal.{u}) ^ β.card ≤
          (2 : Cardinal.{u}) ^ (ZFSet.vonNeumann β).card :=
        Cardinal.power_le_power_left (by simp) hv
      have hBeq : B.card = (2 : Cardinal.{u}) ^ (ZFSet.vonNeumann β).card := by
        dsimp [B]
        rw [ZFSet.vonNeumann_add_one, ZFSet.card_powerset]
      rw [hβcard] at hpow
      rw [hBeq]
      exact hpow
    have hBlt : B.card < κ.card := by
      simpa [hκ.cof_eq_card] using hκ.zfCard_lt_cof hB
    exact lt_of_le_of_lt hle hBlt

theorem TI.isRegular {κ : Ordinal.{u}} (hκ : TI κ) :
    Cardinal.IsRegular κ.card := by
  constructor
  · exact hκ.aleph0_lt_card.le
  · simp [hκ.card_ord_eq, hκ.cof_eq_card]

theorem TI.isInaccessible {κ : Ordinal.{u}} (hκ : TI κ) :
    Cardinal.IsInaccessible κ.card := by
  exact Cardinal.isInaccessible_def.mpr
    ⟨hκ.aleph0_lt_card, hκ.isRegular, hκ.isStrongLimit⟩

/-! ## F. The least reflection ordinal and boundary regressions -/

theorem leastTI_pos (h : ∃ κ : Ordinal.{u}, TI κ) : 0 < leastTI h :=
  (leastTI_TI h).pos

theorem leastTI_isSuccLimit (h : ∃ κ : Ordinal.{u}, TI κ) :
    Order.IsSuccLimit (leastTI h) :=
  (leastTI_TI h).isSuccLimit

theorem omega0_lt_leastTI (h : ∃ κ : Ordinal.{u}, TI κ) :
    Ordinal.omega0 < leastTI h :=
  (leastTI_TI h).omega0_lt

theorem leastTI_bounded_on_set (h : ∃ κ : Ordinal.{u}, TI κ)
    {B : ZFSet.{u}} (hB : B ∈ ZFSet.vonNeumann (leastTI h))
    (f : {x // x ∈ B} → Ordinal.{u}) (hf : ∀ x, f x < leastTI h) :
    ∃ α < leastTI h, ∀ x, f x < α :=
  (leastTI_TI h).bounded_on_set hB f hf

theorem leastTI_card_ord_eq (h : ∃ κ : Ordinal.{u}, TI κ) :
    (leastTI h).card.ord = leastTI h :=
  (leastTI_TI h).card_ord_eq

theorem leastTI_aleph0_lt_card (h : ∃ κ : Ordinal.{u}, TI κ) :
    Cardinal.aleph0 < (leastTI h).card :=
  (leastTI_TI h).aleph0_lt_card

theorem leastTI_add_omega0_lt (h : ∃ κ : Ordinal.{u}, TI κ)
    {α : Ordinal.{u}} (hα : α < leastTI h) :
    α + Ordinal.omega0 < leastTI h :=
  (leastTI_TI h).add_omega0_lt hα

theorem leastTI_isStrongLimit (h : ∃ κ : Ordinal.{u}, TI κ) :
    Cardinal.IsStrongLimit (leastTI h).card :=
  (leastTI_TI h).isStrongLimit

theorem leastTI_isRegular (h : ∃ κ : Ordinal.{u}, TI κ) :
    Cardinal.IsRegular (leastTI h).card :=
  (leastTI_TI h).isRegular

theorem leastTI_isInaccessible (h : ∃ κ : Ordinal.{u}, TI κ) :
    Cardinal.IsInaccessible (leastTI h).card :=
  (leastTI_TI h).isInaccessible

theorem not_TI_zero : ¬ TI (0 : Ordinal.{u}) := by
  intro h
  exact (lt_irrefl _) (TI.pos h)

theorem not_TI_omega0 : ¬ TI (Ordinal.omega0 : Ordinal.{u}) := by
  intro h
  exact (lt_irrefl _) (TI.omega0_lt h)

/-! ## Public declaration audit -/

#print axioms leastTI
#print axioms leastTI_TI
#print axioms leastTI_le
#print axioms not_TI_of_lt_leastTI
#print axioms TI.pos
#print axioms TI.isSuccLimit
#print axioms TI.bounded_on_set
#print axioms TI.card_ord_eq
#print axioms TI.aleph0_lt_card
#print axioms TI.add_omega0_lt
#print axioms TI.isStrongLimit
#print axioms TI.isRegular
#print axioms TI.isInaccessible
#print axioms leastTI_pos
#print axioms leastTI_isSuccLimit
#print axioms omega0_lt_leastTI
#print axioms leastTI_bounded_on_set
#print axioms leastTI_card_ord_eq
#print axioms leastTI_aleph0_lt_card
#print axioms leastTI_add_omega0_lt
#print axioms leastTI_isStrongLimit
#print axioms leastTI_isRegular
#print axioms leastTI_isInaccessible
#print axioms not_TI_zero
#print axioms not_TI_omega0

end Kether
