/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.InternalSat
public import Kether.LeastTI

/-!
# Finite reflection from a single instance of TI

This file packages the finite truth predicate and the finite level-shift
assertions needed to obtain one common reflection ordinal for all offsets
`m ≤ M`, using a single application of `TI` at height `M + 6`.
-/

@[expose] public section

namespace Kether

universe u

open FirstOrder

/-! ## A. Ordinal arithmetic and index helpers -/

theorem omega0_lt_of_TI {κ : Ordinal.{u}} (hκ : TI κ) :
    Ordinal.omega0 < κ := by
  have h : Ordinal.omega0 < κ.card.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact hκ.aleph0_lt_card
  simpa [hκ.card_ord_eq] using h

private theorem add_natCast_succ (γ : Ordinal.{u}) (k : ℕ) :
    γ + ((k + 1 : ℕ) : Ordinal.{u}) = (γ + (k : Ordinal.{u})) + 1 := by
  rw [Nat.cast_add, Nat.cast_one, add_assoc]

private theorem add_six_le_add_M_six (γ : Ordinal.{u}) {m M : ℕ} (hm : m ≤ M) :
    (γ + (m : Ordinal.{u})) + 6 ≤ γ + ((M + 6 : ℕ) : Ordinal.{u}) := by
  have h1 : (γ + (m : Ordinal.{u})) + 6 ≤ (γ + (M : Ordinal.{u})) + 6 := by
    gcongr
  have h2 : (γ + (M : Ordinal.{u})) + 6 =
      γ + ((M + 6 : ℕ) : Ordinal.{u}) := by
    rw [Nat.cast_add]
    exact add_assoc γ (M : Ordinal.{u}) 6
  exact h1.trans_eq h2

private theorem add_m_lt_add_M_six (γ : Ordinal.{u}) {m M : ℕ} (hm : m ≤ M) :
    γ + (m : Ordinal.{u}) < γ + ((M + 6 : ℕ) : Ordinal.{u}) := by
  have hpos : (0 : Ordinal.{u}) < 6 := by
    exact_mod_cast (by decide : (0 : ℕ) < 6)
  have h1 : γ + (m : Ordinal.{u}) ≤ γ + (M : Ordinal.{u}) := by
    gcongr
  have h2 : (γ + (M : Ordinal.{u})) + 6 = γ + ((M + 6 : ℕ) : Ordinal.{u}) := by
    rw [Nat.cast_add]
    exact add_assoc γ (M : Ordinal.{u}) 6
  have h3 : γ + (M : Ordinal.{u}) < (γ + (M : Ordinal.{u})) + 6 :=
    lt_add_of_pos_right _ hpos
  exact lt_of_le_of_lt h1 (h3.trans_eq h2)

private theorem mem_vonNeumann_of_mem {γ : Ordinal.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann γ) (hy : y ∈ x) :
    y ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann] at hx ⊢
  exact lt_trans (ZFSet.rank_lt_of_mem hy) hx

private theorem snoc_fin1_0 {α : Type*} (e : Fin 1 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := by
  rfl

private theorem snoc_fin1_1 {α : Type*} (e : Fin 1 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = x := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]

private theorem snoc_fin2_0 {α : Type*} (e : Fin 2 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := by
  rfl

private theorem snoc_fin2_1 {α : Type*} (e : Fin 2 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = e 1 := by
  rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin2_2 {α : Type*} (e : Fin 2 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 2 = x := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]

private theorem snoc_fin3_0 {α : Type*} (e : Fin 3 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := by
  rfl

private theorem snoc_fin3_1 {α : Type*} (e : Fin 3 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = e 1 := by
  rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin3_2 {α : Type*} (e : Fin 3 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 2 = e 2 := by
  rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin3_3 {α : Type*} (e : Fin 3 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 3 = x := by
  rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]

private theorem snoc_fin0_0 {α : Type*} (x : α) :
    (Fin.snoc (α := fun _ => α) (Fin.elim0 : Fin 0 → α) x) 0 = x := by
  rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]

private theorem snoc_vec0 {α : Type*} (x : α) :
    (Fin.snoc (α := fun _ => α) (Fin.elim0 : Fin 0 → α) x) = ![x] := by
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  exact snoc_fin0_0 x

private theorem snoc_vec1 {α : Type*} (a b : α) :
    (Fin.snoc (α := fun _ => α) (![a] : Fin 1 → α) b) = ![a, b] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin1_1]
    · intro k
      exact Fin.elim0 k

private theorem snoc_vec2 {α : Type*} (a b c : α) :
    (Fin.snoc (α := fun _ => α) (![a, b] : Fin 2 → α) c) = ![a, b, c] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin2_1]
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp [snoc_fin2_2]
      · intro l
        exact Fin.elim0 l

private theorem snoc_vec3 {α : Type*} (a b c d : α) :
    (Fin.snoc (α := fun _ => α) (![a, b, c] : Fin 3 → α) d) = ![a, b, c, d] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin3_1]
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp [snoc_fin3_2]
      · intro l
        refine Fin.cases ?_ ?_ l
        · simp [snoc_fin3_3]
        · intro m
          exact Fin.elim0 m

private theorem snoc_fin4_0 {α : Type*} (e : Fin 4 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 0 = e 0 := by rfl

private theorem snoc_fin4_1 {α : Type*} (e : Fin 4 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 1 = e 1 := by
  rw [show (1 : Fin 5) = (1 : Fin 4).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin4_2 {α : Type*} (e : Fin 4 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 2 = e 2 := by
  rw [show (2 : Fin 5) = (2 : Fin 4).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin4_3 {α : Type*} (e : Fin 4 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 3 = e 3 := by
  rw [show (3 : Fin 5) = (3 : Fin 4).castSucc from rfl, Fin.snoc_castSucc]

private theorem snoc_fin4_4 {α : Type*} (e : Fin 4 → α) (x : α) :
    (Fin.snoc (α := fun _ => α) e x) 4 = x := by
  rw [show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]

private theorem snoc_vec4 {α : Type*} (a b c d e : α) :
    (Fin.snoc (α := fun _ => α) (![a, b, c, d] : Fin 4 → α) e) =
      ![a, b, c, d, e] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp [snoc_fin4_1]
    · intro k
      refine Fin.cases ?_ ?_ k
      · simp [snoc_fin4_2]
      · intro l
        refine Fin.cases ?_ ?_ l
        · simp [snoc_fin4_3]
        · intro m
          refine Fin.cases ?_ ?_ m
          · simp [snoc_fin4_4]
          · intro n
            exact Fin.elim0 n

private theorem omega_le_add_nat {γ : Ordinal.{u}} (hωγ : Ordinal.omega0 < γ)
    (n : ℕ) : Ordinal.omega0 ≤ γ + (n : Ordinal.{u}) := by
  refine le_trans hωγ.le (le_add_of_nonneg_right ?_)
  exact_mod_cast Nat.zero_le n

private theorem reverseEnv_fin0 {α : Type*} :
    (reverseEnv (Fin.elim0 : Fin 0 → α)) = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

private theorem vec4_get3 {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private theorem vec5_get4 {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 4 = e := rfl

private theorem vec5_get3 {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl

private theorem finCases_reverseEnv_0 {α : Type*} (a : α) :
    Fin.cases (motive := fun _ => α) a
      (reverseEnv (Fin.elim0 : Fin 0 → α)) = ![a] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    exact Fin.elim0 j

private theorem finCases_reverseEnv_2 {α : Type*} (x y z : α) :
    Fin.cases (motive := fun _ => α) x
      (reverseEnv (![z, y] : Fin 2 → α)) = ![x, y, z] := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro l
        exact Fin.elim0 l

/-! ## B. Top-down level location at arbitrary height -/

def isTopPrevRF : ReflFormula 1 :=
  .all (.all (.imp (.mem 2 1) (.mem 2 0)))

def isPowersetStepRF : ReflFormula 2 :=
  .all (.iff (.mem 2 1) (.all (.imp (.mem 3 2) (.mem 3 0))))

def isLevelDownRF : ℕ → ReflFormula 1
  | 0 => isTopPrevRF
  | k + 1 =>
      .ex (.conj ((isLevelDownRF k).reindex ![1]) isPowersetStepRF)

theorem eval_isTopPrevRF_iff (β : Ordinal.{u}) (R : ZFSet.{u})
    (y : RankModel (β + 1)) :
    ReflEval (β + 1) R isTopPrevRF ![y] ↔
      y.val = ZFSet.vonNeumann β := by
  simp only [isTopPrevRF, ReflFormula.all, ReflFormula.imp, ReflEval]
  simp only [show (2 : Fin 3) = Fin.last 2 from rfl,
    show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
    show (0 : Fin 3) = ((Fin.last 0).castSucc).castSucc from rfl,
    Fin.snoc_last, Fin.snoc_castSucc]
  classical
  push Not
  constructor
  · intro h
    apply ZFSet.ext
    intro w
    constructor
    · intro hw
      have hyP : y.val ∈ ZFSet.powerset (ZFSet.vonNeumann β) := by
        simpa [ZFSet.vonNeumann_add_one] using y.property
      exact (ZFSet.mem_powerset.mp hyP) hw
    · intro hw
      have hV : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann (β + 1) := by
        rw [ZFSet.vonNeumann_mem_vonNeumann_iff]
        exact lt_add_one β
      have hwV : w ∈ ZFSet.vonNeumann (β + 1) :=
        ZFSet.vonNeumann_subset_of_le (le_of_lt (lt_add_one β)) hw
      exact h ⟨ZFSet.vonNeumann β, hV⟩ ⟨w, hwV⟩ hw
  · intro hy x w hw
    have hxP : x.val ∈ ZFSet.powerset (ZFSet.vonNeumann β) := by
      simpa [ZFSet.vonNeumann_add_one] using x.property
    have hxSub : x.val ⊆ ZFSet.vonNeumann β := ZFSet.mem_powerset.mp hxP
    have hw' : w.val ∈ ZFSet.vonNeumann β := hxSub hw
    have hylast : (![y] : Fin 1 → RankModel (β + 1)) (Fin.last 0) = y := rfl
    rw [hylast, hy]
    exact hw'

private theorem eval_isTopPrevRF_add_succ (γ : Ordinal.{u}) (r : ℕ)
    (R : ZFSet.{u}) (y : RankModel (γ + ((r + 1 : ℕ) : Ordinal.{u}))) :
    ReflEval (γ + ((r + 1 : ℕ) : Ordinal.{u})) R isTopPrevRF ![y] ↔
      y.val = ZFSet.vonNeumann (γ + (r : Ordinal.{u})) := by
  simp only [isTopPrevRF, ReflFormula.all, ReflFormula.imp, ReflEval]
  simp only [show (2 : Fin 3) = Fin.last 2 from rfl,
    show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
    show (0 : Fin 3) = ((Fin.last 0).castSucc).castSucc from rfl,
    Fin.snoc_last, Fin.snoc_castSucc]
  classical
  push Not
  constructor
  · intro h
    apply ZFSet.ext
    intro w
    constructor
    · intro hw
      have hyV1 : y.val ∈ ZFSet.vonNeumann ((γ + (r : Ordinal.{u})) + 1) := by
        exact (add_natCast_succ γ r) ▸ y.property
      have hySub : y.val ⊆ ZFSet.vonNeumann (γ + (r : Ordinal.{u})) := by
        rw [← ZFSet.mem_powerset, ← ZFSet.vonNeumann_add_one]
        exact hyV1
      exact hySub hw
    · intro hw
      have hV : ZFSet.vonNeumann (γ + (r : Ordinal.{u})) ∈
          ZFSet.vonNeumann (γ + ((r + 1 : ℕ) : Ordinal.{u})) := by
        rw [add_natCast_succ γ r, ZFSet.vonNeumann_mem_vonNeumann_iff]
        exact lt_add_one _
      have hwV : w ∈ ZFSet.vonNeumann (γ + ((r + 1 : ℕ) : Ordinal.{u})) := by
        rw [add_natCast_succ γ r]
        exact ZFSet.vonNeumann_subset_of_le (le_of_lt (lt_add_one _)) hw
      exact h ⟨ZFSet.vonNeumann (γ + (r : Ordinal.{u})), hV⟩ ⟨w, hwV⟩ hw
  · intro hy x w hw
    have hxV1 : x.val ∈ ZFSet.vonNeumann ((γ + (r : Ordinal.{u})) + 1) := by
      exact (add_natCast_succ γ r) ▸ x.property
    have hxSub : x.val ⊆ ZFSet.vonNeumann (γ + (r : Ordinal.{u})) :=
      by
        rw [← ZFSet.mem_powerset, ← ZFSet.vonNeumann_add_one]
        exact hxV1
    have hw' : w.val ∈ ZFSet.vonNeumann (γ + (r : Ordinal.{u})) := hxSub hw
    have hylast : (![y] : Fin 1 → RankModel (γ + ((r + 1 : ℕ) : Ordinal.{u})))
        (Fin.last 0) = y := rfl
    rw [hylast, hy]
    exact hw'

theorem eval_isPowersetStepRF_iff {ξ δ : Ordinal.{u}} (hξ : ξ + 1 < δ)
    (R : ZFSet.{u}) (prev cur : RankModel δ)
    (hcur : cur.val = ZFSet.vonNeumann (ξ + 1)) :
    ReflEval δ R isPowersetStepRF ![prev, cur] ↔
      prev.val = ZFSet.vonNeumann ξ := by
  simp only [isPowersetStepRF, ReflEval, ReflFormula.all, ReflFormula.iff,
    ReflFormula.imp]
  simp only [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    show (2 : Fin 3) = Fin.last 2 from rfl,
    show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
    show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
    show (3 : Fin 4) = Fin.last 3 from rfl,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one]
  classical
  push Not
  have hξδ : ξ < δ := lt_trans (lt_add_one ξ) hξ
  have hVξδ : ZFSet.vonNeumann ξ ∈ ZFSet.vonNeumann δ :=
    ZFSet.vonNeumann_mem_of_lt hξδ
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      have hxVδ : x ∈ ZFSet.vonNeumann δ :=
        mem_vonNeumann_of_mem prev.property hx
      have hxrank : x.rank < prev.val.rank := ZFSet.rank_lt_of_mem hx
      have hprevrank : prev.val.rank < δ :=
        (ZFSet.mem_vonNeumann.mp prev.property)
      have hsingVδ : ({x} : ZFSet.{u}) ∈ ZFSet.vonNeumann δ := by
        rw [ZFSet.mem_vonNeumann, ZFSet.rank_singleton]
        exact lt_of_le_of_lt (Order.succ_le_of_lt hxrank) hprevrank
      let z : RankModel δ := ⟨{x}, hsingVδ⟩
      have hzSub : ∀ y : RankModel δ, y.val ∈ z.val → y.val ∈ prev.val := by
        intro y hy
        have hyx : y.val = x := by simpa [z] using hy
        simpa [hyx] using hx
      have hzCur : z.val ∈ cur.val := (h z).2 hzSub
      have hzV : z.val ∈ ZFSet.vonNeumann (ξ + 1) := by
        simpa [hcur] using hzCur
      have hzSubV : z.val ⊆ ZFSet.vonNeumann ξ :=
        subset_vonNeumann_iff_mem_add_one.mpr hzV
      exact hzSubV (by simp [z])
    · intro hx
      let z : RankModel δ := ⟨ZFSet.vonNeumann ξ, hVξδ⟩
      have hzCur : z.val ∈ cur.val := by
        rw [hcur]
        exact ZFSet.vonNeumann_mem_vonNeumann_iff.mpr (lt_add_one ξ)
      have hsub : ∀ y : RankModel δ, y.val ∈ z.val → y.val ∈ prev.val := by
        intro y hy
        have hyδ : y.val ∈ ZFSet.vonNeumann δ :=
          mem_vonNeumann_of_mem hVξδ hy
        exact (h z).1 hzCur ⟨y.val, hyδ⟩ hy
      exact hsub ⟨x, mem_vonNeumann_of_mem hVξδ hx⟩ hx
  · intro hprev x
    constructor
    · intro hx
      have hxV : x.val ∈ ZFSet.vonNeumann (ξ + 1) := by
        simpa [hcur] using hx
      have hxSub : x.val ⊆ ZFSet.vonNeumann ξ :=
        subset_vonNeumann_iff_mem_add_one.mpr hxV
      intro y hy
      rw [hprev]
      exact hxSub hy
    · intro hsub
      have hxSub : x.val ⊆ ZFSet.vonNeumann ξ := by
        intro a ha
        have haδ : a ∈ ZFSet.vonNeumann δ :=
          mem_vonNeumann_of_mem x.property ha
        simpa [hprev] using hsub ⟨a, haδ⟩ ha
      have hxV : x.val ∈ ZFSet.vonNeumann (ξ + 1) :=
        subset_vonNeumann_iff_mem_add_one.mp hxSub
      simpa [hcur] using hxV

private theorem reindex_one_comp_snoc {M : Type*} (y x : M) :
    (fun i : Fin 1 => (Fin.snoc (α := fun _ => M) (![y] : Fin 1 → M) x)
      ((![1] : Fin 1 → Fin 2) i)) = ![x] := by
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  simp [snoc_fin1_1]

theorem eval_isLevelDownRF_iff (γ : Ordinal.{u}) (r k : ℕ) (hk : k < r)
    (R : ZFSet.{u}) (y : RankModel (γ + (r : Ordinal.{u}))) :
    ReflEval (γ + (r : Ordinal.{u})) R (isLevelDownRF k) ![y] ↔
      y.val = ZFSet.vonNeumann (γ + ((r - 1 - k : ℕ) : Ordinal.{u})) := by
  induction k generalizing r with
  | zero =>
      cases r with
      | zero => omega
      | succ r' =>
          simpa [isLevelDownRF, Nat.add_sub_cancel] using
            eval_isTopPrevRF_add_succ γ r' R y
  | succ k ih =>
      simp only [isLevelDownRF, ReflEval]
      constructor
      · rintro ⟨x, hxle, hps⟩
        have hxle' := (eval_reindex
          (f := (![1] : Fin 1 → Fin 2)) (φ := isLevelDownRF k)
          (env := Fin.snoc (![y] : Fin 1 → RankModel (γ + (r : Ordinal.{u}))) x)).mp hxle
        rw [reindex_one_comp_snoc y x] at hxle'
        have hx : ReflEval (γ + (r : Ordinal.{u})) R (isLevelDownRF k) ![x] :=
          hxle'
        have hxval := (ih (r := r) (by omega) x).mp hx
        let n : ℕ := r - 1 - (k + 1)
        have hn : r - 1 - k = n + 1 := by omega
        have hcur : x.val = ZFSet.vonNeumann ((γ + (n : Ordinal.{u})) + 1) := by
          rw [hxval, hn, Nat.cast_add, Nat.cast_one, add_assoc]
        have hnlt : n + 1 < r := by omega
        have hξlt : (γ + (n : Ordinal.{u})) + 1 < γ + (r : Ordinal.{u}) := by
          have hcast : ((n + 1 : ℕ) : Ordinal.{u}) < (r : ℕ) :=
            Nat.cast_lt.mpr hnlt
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
            add_lt_add_right hcast γ
        have hyval := (eval_isPowersetStepRF_iff hξlt R y x hcur).mp hps
        simpa [n, Nat.cast_sub (by omega : 1 ≤ r)] using hyval
      · intro hyval
        let n : ℕ := r - 1 - (k + 1)
        have hn : r - 1 - k = n + 1 := by omega
        have hnlt : n + 1 < r := by omega
        have hξlt : (γ + (n : Ordinal.{u})) + 1 < γ + (r : Ordinal.{u}) := by
          have hcast : ((n + 1 : ℕ) : Ordinal.{u}) < (r : ℕ) :=
            Nat.cast_lt.mpr hnlt
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
            add_lt_add_right hcast γ
        let x : RankModel (γ + (r : Ordinal.{u})) :=
          ⟨ZFSet.vonNeumann ((γ + (n : Ordinal.{u})) + 1),
            ZFSet.vonNeumann_mem_of_lt hξlt⟩
        have hcur : x.val = ZFSet.vonNeumann ((γ + (n : Ordinal.{u})) + 1) := rfl
        have hyx : y.val = ZFSet.vonNeumann (γ + (n : Ordinal.{u})) := by
          simpa [n, Nat.cast_sub (by omega : 1 ≤ r)] using hyval
        have hxval : x.val = ZFSet.vonNeumann
            (γ + ((r - 1 - k : ℕ) : Ordinal.{u})) := by
          rw [hcur, hn, Nat.cast_add, Nat.cast_one, add_assoc]
        have hx : ReflEval (γ + (r : Ordinal.{u})) R (isLevelDownRF k) ![x] :=
          (ih (r := r) (by omega) x).mpr hxval
        have hps : ReflEval (γ + (r : Ordinal.{u})) R
            isPowersetStepRF ![y, x] :=
          (eval_isPowersetStepRF_iff hξlt R y x hcur).mpr hyx
        refine ⟨x, ?_, hps⟩
        have hx' : ReflEval (γ + (r : Ordinal.{u})) R (isLevelDownRF k)
            (fun i : Fin 1 =>
              (Fin.snoc (α := fun _ => RankModel (γ + (r : Ordinal.{u})))
                (![y] : Fin 1 → RankModel (γ + (r : Ordinal.{u}))) x)
              ((![1] : Fin 1 → Fin 2) i)) := by
          rw [reindex_one_comp_snoc y x]
          exact hx
        exact (eval_reindex
          (f := (![1] : Fin 1 → Fin 2)) (φ := isLevelDownRF k)
          (env := Fin.snoc (![y] : Fin 1 → RankModel (γ + (r : Ordinal.{u}))) x)).mpr hx'

/-! ## C. Layer-one wrappers for Kether formulas -/

def isNatRF : ReflFormula 1 :=
  ofFormula 0 (isFiniteOrdAt .x)
    (isFiniteOrdAt_wellScoped (d := 0) (v := .x) (by simp [WellScopedVar]))

def isEmptyRF : ReflFormula 1 := .all (.neg (.mem 1 0))

def natConstRF (m : ℕ) : ReflFormula 1 :=
  ofFormula 0 (natConstAt m .x)
    (natConstAt_wellScoped (d := 0) (v := .x) (by simp [WellScopedVar]))

def kpairRF : ReflFormula 3 :=
  ofFormula 2 (kpairAt .x (.b (.s .z)) (.b .z))
    (kpairAt_wellScoped (d := 2)
      (by simp [WellScopedVar])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]))

def satZeroRF (R_ws : RelBuilder) (hws : RelWellScoped R_ws) : ReflFormula 3 :=
  ofFormula 2 (satZeroAt R_ws .x (.b (.s .z)) (.b .z))
    (satZeroAt_wellScoped hws (n := 2)
      (by simp [WellScopedVar])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]))

private theorem eval_ofFormula_zero_vec {γ : Ordinal.{u}} {R : ZFSet.{u}}
    (φ : Formula) (h : WellScoped 0 φ = true) (a : RankModel γ) :
    ReflEval γ R (ofFormula 0 φ h) ![a] ↔
      Eval rankMem φ h a Fin.elim0 := by
  rw [← finCases_reverseEnv_0 a]
  exact eval_ofFormula_iff φ h a Fin.elim0

private theorem eval_ofFormula_two_vec {γ : Ordinal.{u}} {R : ZFSet.{u}}
    (φ : Formula) (h : WellScoped 2 φ = true)
    (p a b : RankModel γ) :
    ReflEval γ R (ofFormula 2 φ h) ![p, a, b] ↔
      Eval rankMem φ h p ![b, a] := by
  rw [← finCases_reverseEnv_2 p a b]
  exact eval_ofFormula_iff φ h p ![b, a]

theorem eval_isNatRF_iff (δ : Ordinal.{u}) (R : ZFSet.{u})
    (c : RankModel δ) :
    ReflEval δ R isNatRF ![c] ↔ ∃ k : ℕ, c.val = vnNat.{u} k := by
  rw [isNatRF, eval_ofFormula_zero_vec]
  simpa [EvalVar] using
    (eval_isFiniteOrdAt_rankMem_iff (γ := δ) (d := 0) (v := .x)
      (by simp [WellScopedVar]) c Fin.elim0)

theorem eval_isEmptyRF_iff (δ : Ordinal.{u}) (R : ZFSet.{u})
    (e : RankModel δ) :
    ReflEval δ R isEmptyRF ![e] ↔ e.val = ∅ := by
  rw [isEmptyRF, eval_all]
  simp only [ReflEval, snoc_fin1_0, snoc_fin1_1, Matrix.cons_val_zero]
  constructor
  · intro h
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      have hxδ : x ∈ ZFSet.vonNeumann δ :=
        mem_vonNeumann_of_mem e.property hx
      exact (h ⟨x, hxδ⟩ hx).elim
    · intro hx
      exact (ZFSet.notMem_empty x hx).elim
  · intro he x hx
    rw [he] at hx
    exact ZFSet.notMem_empty x.val hx

theorem eval_natConstRF_iff {δ : Ordinal.{u}} (hδ : Ordinal.omega0 ≤ δ)
    (R : ZFSet.{u}) (m : ℕ) (x : RankModel δ) :
    ReflEval δ R (natConstRF m) ![x] ↔ x.val = vnNat.{u} m := by
  rw [natConstRF, eval_ofFormula_zero_vec]
  simpa [EvalVar] using
    (eval_natConstAt_rankMem_iff (δ := δ) (n := m) (v := .x) hδ
      (by simp [WellScopedVar]) (h := natConstAt_wellScoped (n := m)
        (v := .x) (d := 0) (by simp [WellScopedVar])) x Fin.elim0)

theorem eval_kpairRF_iff (δ : Ordinal.{u}) (R : ZFSet.{u})
    (p a b : RankModel δ) :
    ReflEval δ R kpairRF ![p, a, b] ↔
      p.val = ZFSet.pair a.val b.val := by
  rw [kpairRF, eval_ofFormula_two_vec]
  have hk := eval_kpairAt_rankMem_iff
    (γ := δ) (d := 2) (p := .x) (a := .b (.s .z)) (b := .b .z)
    (by simp [WellScopedVar]) (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat]) p ![b, a]
  rw [hk, isKuratowskiPair_iff]
  simp [EvalVar, Index.toNat]

theorem eval_satZeroRF_iff {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    (R : ZFSet.{u}) (M C A : RankModel δ)
    (hM : M.val = ZFSet.vonNeumann β)
    {φ : Formula} (hφ : WellScoped 0 φ = true) (a : RankModel β)
    (hC : C.val = vnNat.{u} (codeFormula φ)) (hA : A.val = a.val) :
    ReflEval δ R (satZeroRF R_ws hws) ![M, C, A] ↔
      Eval rankMem φ hφ a Fin.elim0 := by
  simp only [satZeroRF]
  rw [eval_ofFormula_two_vec]
  exact eval_satZeroAt_iff (β := β) (δ := δ) hβ hδ hws hrep
    (n := 2) (M := .x) (C := .b (.s .z)) (Avar := .b .z)
    (by simp [WellScopedVar]) (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat]) M ![A, C]
    (by simpa [EvalVar] using hM) hφ a
    (by simpa [EvalVar, Index.toNat] using hC)
    (by simpa [EvalVar, Index.toNat] using hA)

/-! ## D. Detecting `ω` in a rank base -/

def hasOmegaInBaseRF : ReflFormula 1 :=
  .ex (.conj (.mem 1 0)
    (.conj (.ex (.mem 2 1))
      (.conj (.all (.imp (.mem 2 1) (isNatRF.reindex ![2])))
        (.all (.imp (.mem 2 1) (.ex (.conj (.mem 3 1) (.mem 2 3))))))))

private theorem eval_reindex_two_isNatRF_apply (δ : Ordinal.{u}) (R : ZFSet.{u})
    (env : Fin 3 → RankModel δ) :
    ReflEval δ R (isNatRF.reindex ![2]) env ↔
      ∃ k : ℕ, (env 2).val = vnNat.{u} k := by
  rw [eval_reindex]
  have hfun : (fun i : Fin 1 => env ((![2] : Fin 1 → Fin 3) i)) =
      ![env 2] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp
  rw [hfun, eval_isNatRF_iff]

private theorem omega_member_chain {δ : Ordinal.{u}} {w : RankModel δ}
    (hstep : ∀ x : RankModel δ, x.val ∈ w.val →
      ∃ y : RankModel δ, y.val ∈ w.val ∧ x.val ∈ y.val)
    (hnat : ∀ x : RankModel δ, x.val ∈ w.val → ∃ k : ℕ, x.val = vnNat.{u} k)
    (hne : ∃ z : RankModel δ, z.val ∈ w.val) :
    ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ vnNat.{u} k ∈ w.val := by
  intro n
  induction n with
  | zero =>
      rcases hne with ⟨z, hz⟩
      rcases hnat z hz with ⟨k, hk⟩
      exact ⟨k, Nat.zero_le _, by rwa [hk] at hz⟩
  | succ n ih =>
      rcases ih with ⟨k, hk, hvk⟩
      let x : RankModel δ := ⟨vnNat.{u} k, mem_vonNeumann_of_mem w.property hvk⟩
      rcases hstep x hvk with ⟨y, hyw, hxy⟩
      rcases hnat y hyw with ⟨k', hk'⟩
      have hlt : k < k' := by
        have hmem : vnNat.{u} k ∈ vnNat.{u} k' := by
          simpa [x, hk'] using hxy
        exact (vnNat_mem_iff k k').mp hmem
      exact ⟨k', Nat.succ_le_of_lt (lt_of_le_of_lt hk hlt), by rwa [hk'] at hyw⟩

theorem eval_hasOmegaInBaseRF_iff {γ δ : Ordinal.{u}} (hγδ : γ < δ)
    (R : ZFSet.{u}) (B : RankModel δ) (hB : B.val = ZFSet.vonNeumann γ) :
    ReflEval δ R hasOmegaInBaseRF ![B] ↔ Ordinal.omega0 < γ := by
  simp only [hasOmegaInBaseRF, ReflEval, ReflFormula.all, ReflFormula.imp,
    snoc_fin1_0, snoc_fin1_1, snoc_fin2_1, snoc_fin2_2,
    snoc_fin3_1, snoc_fin3_2, snoc_fin3_3,
    Matrix.cons_val_zero]
  classical
  push Not
  constructor
  · rintro ⟨w, hwB, hne, hnat, hstep⟩
    have hnat' : ∀ x : RankModel δ, x.val ∈ w.val → ∃ k : ℕ, x.val = vnNat.{u} k := by
      intro x hx
      have hxnat := hnat x hx
      have hx' := (eval_reindex_two_isNatRF_apply δ R
        (Fin.snoc (Fin.snoc ![B] w) x)).mp hxnat
      simpa [snoc_fin2_2] using hx'
    have hwV : w.val ∈ ZFSet.vonNeumann γ := by rwa [hB] at hwB
    have hwrank : w.val.rank < γ := ZFSet.mem_vonNeumann.mp hwV
    have hchain := omega_member_chain (δ := δ) (w := w) hstep hnat' hne
    apply lt_of_le_of_lt (Ordinal.omega0_le.mpr ?_) hwrank
    intro n
    rcases hchain n with ⟨k, hk, hvk⟩
    have hkrank : (k : Ordinal.{u}) < w.val.rank := by
      rw [← rank_vnNat k]
      exact ZFSet.rank_lt_of_mem hvk
    exact le_trans (Nat.cast_le.mpr hk) (le_of_lt hkrank)
  · intro hωγ
    let w : RankModel δ := ⟨Ordinal.omega0.toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact lt_trans hωγ hγδ⟩
    have hωmem : vnNat.{u} 0 ∈ w.val := by
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0)
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · rw [hB]
      dsimp [w]
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact hωγ
    · exact ⟨⟨vnNat.{u} 0, mem_vonNeumann_of_mem w.property hωmem⟩, hωmem⟩
    · intro x hx
      rcases Ordinal.mem_toZFSet_iff.mp hx with ⟨a, ha, hax⟩
      rcases Ordinal.lt_omega0.mp ha with ⟨k, rfl⟩
      apply (eval_reindex_two_isNatRF_apply δ R
        (Fin.snoc (Fin.snoc ![B] w) x)).mpr
      refine ⟨k, ?_⟩
      simpa [vnNat, snoc_fin2_2] using hax.symm
    · intro x hx
      rcases Ordinal.mem_toZFSet_iff.mp hx with ⟨a, ha, hax⟩
      rcases Ordinal.lt_omega0.mp ha with ⟨k, rfl⟩
      have hnext : vnNat.{u} (k + 1) ∈ w.val := by
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (Ordinal.natCast_lt_omega0 (k + 1))
      let y : RankModel δ :=
        ⟨vnNat.{u} (k + 1), mem_vonNeumann_of_mem w.property hnext⟩
      refine ⟨y, hnext, ?_⟩
      have hx' : x.val = vnNat.{u} k := hax.symm
      rw [hx']
      exact (vnNat_mem_iff k (k + 1)).mpr (Nat.lt_succ_self k)

/-! ## E. The finite theory predicate, route A -/

def theoryPred (R_ws : RelBuilder) (hws : RelWellScoped R_ws)
    (κ : Ordinal.{u}) (M : ℕ) (z : ZFSet.{u}) : Prop :=
  ∃ m ≤ M, ∃ c : ℕ,
    z = ZFSet.pair (vnNat.{u} m) (vnNat.{u} c) ∧
    ∃ (hM : ZFSet.vonNeumann (κ + (m : Ordinal.{u})) ∈
          ZFSet.vonNeumann (κ + ((M + 6 : ℕ) : Ordinal.{u})))
      (hc : vnNat.{u} c ∈ ZFSet.vonNeumann (κ + ((M + 6 : ℕ) : Ordinal.{u})))
      (h0 : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann (κ + ((M + 6 : ℕ) : Ordinal.{u}))),
      ReflEval (κ + ((M + 6 : ℕ) : Ordinal.{u})) ∅ (satZeroRF R_ws hws)
        ![⟨ZFSet.vonNeumann (κ + (m : Ordinal.{u})), hM⟩,
          ⟨vnNat.{u} c, hc⟩, ⟨∅, h0⟩]

theorem theoryPred_mem_vonNeumann_omega0 {R_ws : RelBuilder}
    {hws : RelWellScoped R_ws} {κ : Ordinal.{u}} {M : ℕ} {z : ZFSet.{u}}
    (hz : theoryPred R_ws hws κ M z) :
    z ∈ ZFSet.vonNeumann Ordinal.omega0 := by
  rcases hz with ⟨m, _, c, rfl, hM, hc, h0, _⟩
  rw [ZFSet.mem_vonNeumann]
  exact rank_pair_lt_omega0
    (by simp [rank_vnNat])
    (by simp [rank_vnNat])

theorem mem_sep_theoryPred_iff {R_ws : RelBuilder}
    {hws : RelWellScoped R_ws} {κ : Ordinal.{u}} {M : ℕ}
    (hκ : Ordinal.omega0 ≤ κ) (z : ZFSet.{u}) :
    z ∈ ZFSet.sep (theoryPred R_ws hws κ M) (ZFSet.vonNeumann κ) ↔
      theoryPred R_ws hws κ M z := by
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, hz⟩
    exact hz
  · intro hz
    exact ⟨ZFSet.vonNeumann_subset_of_le hκ
      (theoryPred_mem_vonNeumann_omega0 hz), hz⟩

theorem truncPred_sep_theoryPred_eq {R_ws : RelBuilder}
    {hws : RelWellScoped R_ws} {κ : Ordinal.{u}} {M : ℕ}
    {α : Ordinal.{u}} (hωα : Ordinal.omega0 < α) (hακ : α < κ) :
    truncPred (ZFSet.sep (theoryPred R_ws hws κ M) (ZFSet.vonNeumann κ)) α =
      ZFSet.sep (theoryPred R_ws hws κ M) (ZFSet.vonNeumann κ) := by
  rw [truncPred_sep_of_le (le_of_lt hακ) (theoryPred R_ws hws κ M)]
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sep, ZFSet.mem_sep]
  constructor
  · rintro ⟨hzα, hzP⟩
    exact ⟨ZFSet.vonNeumann_subset_of_le (le_of_lt hακ) hzα, hzP⟩
  · rintro ⟨_, hzP⟩
    exact ⟨ZFSet.vonNeumann_subset_of_le (le_of_lt hωα)
      (theoryPred_mem_vonNeumann_omega0 hzP), hzP⟩

/-! ## F. One finite reflection sentence and its consequences -/

def levelClauseRF (R_ws : RelBuilder) (hws : RelWellScoped R_ws)
    (M m : ℕ) : ReflSentence :=
  .ex (.conj (isLevelDownRF (M + 5 - m))
    (.ex (.conj ((natConstRF m).reindex ![1])
      (.ex (.conj (isEmptyRF.reindex ![2])
        (.all (.imp (isNatRF.reindex ![3])
          (.all (.imp (kpairRF.reindex ![4, 1, 3])
            (.iff (.predR 4) (satZeroRF R_ws hws |>.reindex ![0, 3, 2])))))))))))

private theorem eval_reindex_one_apply (γ : Ordinal.{u}) (R : ZFSet.{u})
    {n : ℕ} (φ : ReflFormula 1) (f : Fin 1 → Fin n)
    (env : Fin n → RankModel γ) :
    ReflEval γ R (φ.reindex f) env ↔
      ReflEval γ R φ ![env (f 0)] := by
  rw [eval_reindex]
  have hfun : (fun i : Fin 1 => env (f i)) = ![env (f 0)] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  rw [hfun]

private theorem eval_reindex_three_apply (γ : Ordinal.{u}) (R : ZFSet.{u})
    {n : ℕ} (φ : ReflFormula 3) (f : Fin 3 → Fin n)
    (env : Fin n → RankModel γ) :
    ReflEval γ R (φ.reindex f) env ↔
      ReflEval γ R φ ![env (f 0), env (f 1), env (f 2)] := by
  rw [eval_reindex]
  have hfun : (fun i : Fin 3 => env (f i)) =
      ![env (f 0), env (f 1), env (f 2)] := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k
        refine Fin.cases ?_ ?_ k
        · rfl
        · intro l
          exact Fin.elim0 l
  rw [hfun]

private theorem satZeroRF_isRFree (R_ws : RelBuilder) (hws : RelWellScoped R_ws) :
    (satZeroRF R_ws hws).IsRFree = true := by
  unfold satZeroRF
  exact isRFree_ofFormula _

theorem eval_levelClauseRF_iff (R_ws : RelBuilder) (hws : RelWellScoped R_ws)
    (γ : Ordinal.{u}) (hωγ : Ordinal.omega0 < γ) (M m : ℕ) (hm : m ≤ M)
    (R : ZFSet.{u}) :
    ReflSat (γ + ((M + 6 : ℕ) : Ordinal.{u})) R (levelClauseRF R_ws hws M m) ↔
      ∀ c : ℕ, ZFSet.pair (vnNat.{u} m) (vnNat.{u} c) ∈ R ↔
        ∃ (hM : ZFSet.vonNeumann (γ + (m : Ordinal.{u})) ∈
              ZFSet.vonNeumann (γ + ((M + 6 : ℕ) : Ordinal.{u})))
          (hc : vnNat.{u} c ∈
              ZFSet.vonNeumann (γ + ((M + 6 : ℕ) : Ordinal.{u})))
          (h0 : (∅ : ZFSet.{u}) ∈
              ZFSet.vonNeumann (γ + ((M + 6 : ℕ) : Ordinal.{u}))),
          ReflEval (γ + ((M + 6 : ℕ) : Ordinal.{u})) ∅ (satZeroRF R_ws hws)
            ![⟨ZFSet.vonNeumann (γ + (m : Ordinal.{u})), hM⟩,
              ⟨vnNat.{u} c, hc⟩, ⟨∅, h0⟩] := by
  have hωδ : Ordinal.omega0 ≤ γ + ((M + 6 : ℕ) : Ordinal.{u}) :=
    omega_le_add_nat hωγ (M + 6)
  have hγδ : γ ≤ γ + ((M + 6 : ℕ) : Ordinal.{u}) :=
    le_add_of_nonneg_right (by exact_mod_cast Nat.zero_le (M + 6))
  have hωδlt : Ordinal.omega0 < γ + ((M + 6 : ℕ) : Ordinal.{u}) :=
    lt_of_lt_of_le hωγ hγδ
  have hsub : M + 6 - 1 - (M + 5 - m) = m := by omega
  have hfree := satZeroRF_isRFree R_ws hws
  have hvn : ∀ c : ℕ, vnNat.{u} c ∈
      ZFSet.vonNeumann (γ + ((M + 6 : ℕ) : Ordinal.{u})) := by
    intro c
    rw [ZFSet.mem_vonNeumann, rank_vnNat]
    exact lt_of_lt_of_le (Ordinal.natCast_lt_omega0 c) hωδlt.le
  have hMmem : ZFSet.vonNeumann (γ + (m : Ordinal.{u})) ∈
      ZFSet.vonNeumann (γ + ((M + 6 : ℕ) : Ordinal.{u})) := by
    apply ZFSet.vonNeumann_mem_vonNeumann_iff.mpr
    exact add_lt_add_right (Nat.cast_lt.mpr (by omega : m < M + 6)) γ
  have h0mem : (∅ : ZFSet.{u}) ∈
      ZFSet.vonNeumann (γ + ((M + 6 : ℕ) : Ordinal.{u})) := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact lt_of_lt_of_le Ordinal.omega0_pos hωδlt.le
  have hpairmem : ∀ c : ℕ, ZFSet.pair (vnNat.{u} m) (vnNat.{u} c) ∈
      ZFSet.vonNeumann (γ + ((M + 6 : ℕ) : Ordinal.{u})) := by
    intro c
    rw [ZFSet.mem_vonNeumann]
    have hrm : ZFSet.rank (vnNat.{u} m) < Ordinal.omega0 := by
      rw [rank_vnNat]
      exact Ordinal.natCast_lt_omega0 m
    have hrc : ZFSet.rank (vnNat.{u} c) < Ordinal.omega0 := by
      rw [rank_vnNat]
      exact Ordinal.natCast_lt_omega0 c
    exact lt_trans (rank_pair_lt_omega0 hrm hrc) hωδlt
  simp only [levelClauseRF, ReflSat, ReflEval, ReflFormula.all, ReflFormula.imp,
    ReflFormula.iff, snoc_vec0, snoc_vec1, snoc_vec2, snoc_vec3, snoc_vec4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    vec5_get3, vec4_get3, vec5_get4, eval_reindex_one_apply,
    eval_reindex_three_apply, eval_isNatRF_iff, eval_isEmptyRF_iff,
    eval_kpairRF_iff, eval_natConstRF_iff hωδ,
    eval_isLevelDownRF_iff γ (M + 6) (M + 5 - m) (by omega)]
  classical
  push Not
  rw [hsub]
  constructor
  · rintro ⟨x, hx, x1, hx1, x2, hx2, hN⟩ c
    let C : RankModel (γ + ((M + 6 : ℕ) : Ordinal.{u})) :=
      ⟨vnNat.{u} c, hvn c⟩
    let P : RankModel (γ + ((M + 6 : ℕ) : Ordinal.{u})) :=
      ⟨ZFSet.pair (vnNat.{u} m) (vnNat.{u} c), hpairmem c⟩
    have hCv : C.val = vnNat.{u} c := rfl
    have hPv : P.val = ZFSet.pair (vnNat.{u} m) (vnNat.{u} c) := rfl
    have hnatC : ∃ k : ℕ, C.val = vnNat.{u} k := ⟨c, rfl⟩
    have hPval : P.val = x1.val.pair C.val := by
      simp [hPv, hCv, hx1]
    have hNc := hN C hnatC P hPval
    let X : RankModel (γ + ((M + 6 : ℕ) : Ordinal.{u})) :=
      ⟨ZFSet.vonNeumann (γ + (m : Ordinal.{u})), hMmem⟩
    let Z : RankModel (γ + ((M + 6 : ℕ) : Ordinal.{u})) := ⟨∅, h0mem⟩
    have hxX : x = X := Subtype.ext (by simpa [X] using hx)
    have hx1C : x1 = ⟨vnNat.{u} m, hvn m⟩ := Subtype.ext hx1
    have hx2Z : x2 = Z := Subtype.ext (by simpa [Z] using hx2)
    have hRchange : ReflEval (γ + ((M + 6 : ℕ) : Ordinal.{u})) R
        (satZeroRF R_ws hws) ![x, C, x2] ↔
        ReflEval (γ + ((M + 6 : ℕ) : Ordinal.{u})) ∅
          (satZeroRF R_ws hws) ![X, C, Z] := by
      rw [hxX, hx2Z]
      exact eval_rfree (satZeroRF R_ws hws) hfree ![X, C, Z]
    constructor
    · intro hp
      refine ⟨hMmem, hvn c, h0mem, ?_⟩
      exact hRchange.mp (hNc.1 hp)
    · rintro ⟨_, _, _, he⟩
      exact hNc.2 (hRchange.mpr he)
  · intro h
    let X : RankModel (γ + ((M + 6 : ℕ) : Ordinal.{u})) :=
      ⟨ZFSet.vonNeumann (γ + (m : Ordinal.{u})), hMmem⟩
    let N : RankModel (γ + ((M + 6 : ℕ) : Ordinal.{u})) :=
      ⟨vnNat.{u} m, hvn m⟩
    let Z : RankModel (γ + ((M + 6 : ℕ) : Ordinal.{u})) := ⟨∅, h0mem⟩
    refine ⟨X, ?_, N, rfl, Z, rfl, ?_⟩
    · simp [X]
    · intro x3 hnat x4 hx4
      rcases hnat with ⟨c, hcval⟩
      have hpairval : x4.val = ZFSet.pair (vnNat.{u} m) (vnNat.{u} c) := by
        simpa [N, hcval] using hx4
      let C : RankModel (γ + ((M + 6 : ℕ) : Ordinal.{u})) :=
        ⟨vnNat.{u} c, hvn c⟩
      have hx3C : x3 = C := Subtype.ext hcval
      have hRchange : ReflEval (γ + ((M + 6 : ℕ) : Ordinal.{u})) R
          (satZeroRF R_ws hws) ![X, x3, Z] ↔
          ReflEval (γ + ((M + 6 : ℕ) : Ordinal.{u})) ∅
            (satZeroRF R_ws hws) ![X, C, Z] := by
        rw [hx3C]
        exact eval_rfree (satZeroRF R_ws hws) hfree ![X, C, Z]
      constructor
      · intro hp
        have hp' : ZFSet.pair (vnNat.{u} m) (vnNat.{u} c) ∈ R := by
          simpa [hpairval] using hp
        rcases (h c).mp hp' with ⟨_, _, _, he⟩
        exact hRchange.mpr he
      · intro he
        rcases (h c).mpr ⟨hMmem, hvn c, h0mem, hRchange.mp he⟩ with hp
        simpa [hpairval] using hp

def bigConjRF : List ReflSentence → ReflSentence
  | [] => .top
  | σ :: rest => .conj σ (bigConjRF rest)

theorem eval_bigConjRF_iff (γ : Ordinal.{u}) (R : ZFSet.{u})
    (l : List ReflSentence) :
    ReflSat γ R (bigConjRF l) ↔ ∀ σ ∈ l, ReflSat γ R σ := by
  induction l with
  | nil =>
      simp [bigConjRF, ReflSat, ReflEval, ReflFormula.top]
  | cons σ rest ih =>
      rw [bigConjRF, ReflSat]
      simp only [ReflEval]
      constructor
      · intro h τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact h.1
        · exact (ih.mp h.2) τ hτ
      · intro h
        exact ⟨h σ (by simp), ih.mpr (fun τ hτ => h τ (by simp [hτ]))⟩

def reflectionSentence (R_ws : RelBuilder) (hws : RelWellScoped R_ws)
    (M : ℕ) : ReflSentence :=
  .conj
    (.ex (.conj (isLevelDownRF (M + 5)) hasOmegaInBaseRF))
    (bigConjRF ((List.range (M + 1)).map (levelClauseRF R_ws hws M)))

theorem reflectionSentence_holds_at_TI {κ : Ordinal.{u}} (hκ : TI κ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws) (M : ℕ) :
    ReflSat (κ + ((M + 6 : ℕ) : Ordinal.{u}))
      (ZFSet.sep (theoryPred R_ws hws κ M) (ZFSet.vonNeumann κ))
      (reflectionSentence R_ws hws M) := by
  have hωκ : Ordinal.omega0 < κ := omega0_lt_of_TI hκ
  have hωle : Ordinal.omega0 ≤ κ := hωκ.le
  have hκδ : κ < κ + ((M + 6 : ℕ) : Ordinal.{u}) := by
    simpa using add_lt_add_right (Nat.cast_lt.mpr (by omega : 0 < M + 6)) κ
  have hκδ_le : κ ≤ κ + ((M + 6 : ℕ) : Ordinal.{u}) := hκδ.le
  have hlevelArith : M + 6 - 1 - (M + 5) = 0 := by omega
  have hleft : ReflSat (κ + ((M + 6 : ℕ) : Ordinal.{u}))
      (ZFSet.sep (theoryPred R_ws hws κ M) (ZFSet.vonNeumann κ))
      (.ex (.conj (isLevelDownRF (M + 5)) hasOmegaInBaseRF)) := by
    let R0 : ZFSet.{u} := ZFSet.sep (theoryPred R_ws hws κ M) (ZFSet.vonNeumann κ)
    let B : RankModel (κ + ((M + 6 : ℕ) : Ordinal.{u})) :=
      ⟨ZFSet.vonNeumann κ, by
        apply ZFSet.vonNeumann_mem_vonNeumann_iff.mpr
        simpa using hκδ⟩
    refine ⟨B, ?_⟩
    constructor
    · have hdown : ReflEval (κ + ((M + 6 : ℕ) : Ordinal.{u})) R0
          (isLevelDownRF (M + 5)) ![B] :=
        (eval_isLevelDownRF_iff κ (M + 6) (M + 5) (by omega) R0 B).mpr
          (by simp [B])
      simpa [snoc_vec0] using hdown
    · have hh : ReflEval (κ + ((M + 6 : ℕ) : Ordinal.{u})) R0
          hasOmegaInBaseRF ![B] :=
        (eval_hasOmegaInBaseRF_iff hκδ R0 B rfl).mpr hωκ
      simpa [snoc_vec0] using hh
  simp only [reflectionSentence]
  simpa [ReflSat, ReflEval, ReflFormula.conj]
    using And.intro hleft (by
      change ReflSat (κ + ((M + 6 : ℕ) : Ordinal.{u}))
        (ZFSet.sep (theoryPred R_ws hws κ M) (ZFSet.vonNeumann κ))
        (bigConjRF ((List.range (M + 1)).map (levelClauseRF R_ws hws M)))
      rw [eval_bigConjRF_iff]
      intro σ hσ
      rcases List.mem_map.mp hσ with ⟨m, hm, rfl⟩
      have hmM : m ≤ M := Nat.lt_succ_iff.mp (List.mem_range.mp hm)
      rw [eval_levelClauseRF_iff R_ws hws κ hωκ M m hmM]
      intro c
      rw [mem_sep_theoryPred_iff (R_ws := R_ws) (hws := hws) hωle]
      constructor
      · intro hz
        rcases hz with ⟨m', hm', c', heq, hM', hc', h0', hev⟩
        have hp := ZFSet.pair_inj.mp heq
        have hmEq := vnNat_injective hp.1
        have hcEq := vnNat_injective hp.2
        subst hmEq
        subst hcEq
        exact ⟨hM', hc', h0', hev⟩
      · rintro ⟨hM, hc, h0, hev⟩
        exact ⟨m, hmM, c, rfl, hM, hc, h0, hev⟩)

private theorem omega0_lt_add_pos {γ : Ordinal.{u}} (_hωγ : Ordinal.omega0 < γ)
    (n : ℕ) (hn : 0 < n) : γ < γ + (n : Ordinal.{u}) := by
  simpa using add_lt_add_right (Nat.cast_lt.mpr hn) γ

theorem reflectionSentence_extract {κ : Ordinal.{u}} (hκ : TI κ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    (M : ℕ) {α : Ordinal.{u}} (hακ : α < κ)
    (hsat : ReflSat (α + ((M + 6 : ℕ) : Ordinal.{u}))
      (truncPred (ZFSet.sep (theoryPred R_ws hws κ M)
        (ZFSet.vonNeumann κ)) α)
      (reflectionSentence R_ws hws M)) :
    ∀ m ≤ M, ∀ σ : ReflSentence, (hσ : σ.IsRFree = true) →
      ReflSat (α + (m : Ordinal.{u})) ∅ σ ↔
        ReflSat (κ + (m : Ordinal.{u})) ∅ σ := by
  let Rκ : ZFSet.{u} :=
    ZFSet.sep (theoryPred R_ws hws κ M) (ZFSet.vonNeumann κ)
  let δα : Ordinal.{u} := α + ((M + 6 : ℕ) : Ordinal.{u})
  let δκ : Ordinal.{u} := κ + ((M + 6 : ℕ) : Ordinal.{u})
  have hωκ : Ordinal.omega0 < κ := omega0_lt_of_TI hκ
  have hαδ : α < δα := by
    simpa [δα] using add_lt_add_right (Nat.cast_lt.mpr (by omega : 0 < M + 6)) α
  have hlevelArith : M + 6 - 1 - (M + 5) = 0 := by omega
  have hboth := hsat
  simp only [reflectionSentence, ReflSat, ReflEval] at hboth
  rcases hboth with ⟨hleft, hright⟩
  simp only [snoc_vec0] at hleft
  rcases hleft with ⟨B, hdown, homega⟩
  have hd := (eval_isLevelDownRF_iff α (M + 6) (M + 5) (by omega)
    (truncPred Rκ α) B).mp hdown
  have hBval : B.val = ZFSet.vonNeumann α := by
    simpa [hlevelArith] using hd
  have hωα' : Ordinal.omega0 < α :=
    (eval_hasOmegaInBaseRF_iff hαδ (truncPred Rκ α) B hBval).mp homega
  have htrunc : truncPred Rκ α = Rκ :=
    truncPred_sep_theoryPred_eq (R_ws := R_ws) (hws := hws) hωα' hακ
  have hrightκ : ReflSat δα Rκ
      (bigConjRF ((List.range (M + 1)).map (levelClauseRF R_ws hws M))) := by
    change ReflEval δα Rκ _ Fin.elim0
    rw [← htrunc]
    exact hright
  rw [eval_bigConjRF_iff] at hrightκ
  have hκfull := reflectionSentence_holds_at_TI hκ hws M
  simp only [reflectionSentence, ReflSat, ReflEval] at hκfull
  have hκright : ReflSat δκ Rκ
      (bigConjRF ((List.range (M + 1)).map (levelClauseRF R_ws hws M))) :=
    hκfull.2
  rw [eval_bigConjRF_iff] at hκright
  have hωκle : Ordinal.omega0 ≤ κ := hωκ.le
  have hωαle : Ordinal.omega0 ≤ α := hωα'.le
  have hαδ_le : α ≤ δα := hαδ.le
  have hκδ : κ < δκ := omega0_lt_add_pos hωκ (M + 6) (by omega)
  intro m hm σ hσ
  have hlistmem : levelClauseRF R_ws hws M m ∈
      (List.range (M + 1)).map (levelClauseRF R_ws hws M) := by
    exact List.mem_map.mpr ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩
  have hcα := hrightκ _ hlistmem
  have hcκ := hκright _ hlistmem
  rw [eval_levelClauseRF_iff R_ws hws α hωα' M m hm] at hcα
  rw [eval_levelClauseRF_iff R_ws hws κ hωκ M m hm] at hcκ
  let c : ℕ := codeFormula (toFormula σ)
  have hMα : ZFSet.vonNeumann (α + (m : Ordinal.{u})) ∈
      ZFSet.vonNeumann δα := by
    apply ZFSet.vonNeumann_mem_vonNeumann_iff.mpr
    exact add_lt_add_right (Nat.cast_lt.mpr (by omega : m < M + 6)) α
  have hCα : vnNat.{u} c ∈ ZFSet.vonNeumann δα := by
    rw [ZFSet.mem_vonNeumann, rank_vnNat]
    exact lt_of_lt_of_le (Ordinal.natCast_lt_omega0 c)
      (lt_of_lt_of_le hωα' hαδ_le).le
  have h0α : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann δα := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact lt_of_lt_of_le Ordinal.omega0_pos (lt_of_lt_of_le hωα' hαδ_le).le
  have hMκ : ZFSet.vonNeumann (κ + (m : Ordinal.{u})) ∈
      ZFSet.vonNeumann δκ := by
    apply ZFSet.vonNeumann_mem_vonNeumann_iff.mpr
    exact add_lt_add_right (Nat.cast_lt.mpr (by omega : m < M + 6)) κ
  have hCκ : vnNat.{u} c ∈ ZFSet.vonNeumann δκ := by
    rw [ZFSet.mem_vonNeumann, rank_vnNat]
    exact lt_of_lt_of_le (Ordinal.natCast_lt_omega0 c)
      (lt_of_lt_of_le hωκ hκδ.le).le
  have h0κ : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann δκ := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact lt_of_lt_of_le Ordinal.omega0_pos (lt_of_lt_of_le hωκ hκδ.le).le
  have haα : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann (α + (m : Ordinal.{u})) := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact lt_of_lt_of_le Ordinal.omega0_pos (omega_le_add_nat hωα' m)
  have haκ : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann (κ + (m : Ordinal.{u})) := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact lt_of_lt_of_le Ordinal.omega0_pos (omega_le_add_nat hωκ m)
  let aα : RankModel (α + (m : Ordinal.{u})) := ⟨∅, haα⟩
  let aκ : RankModel (κ + (m : Ordinal.{u})) := ⟨∅, haκ⟩
  let Xα : RankModel δα := ⟨ZFSet.vonNeumann (α + (m : Ordinal.{u})), hMα⟩
  let Cα : RankModel δα := ⟨vnNat.{u} c, hCα⟩
  let Zα : RankModel δα := ⟨∅, h0α⟩
  let Xκ : RankModel δκ := ⟨ZFSet.vonNeumann (κ + (m : Ordinal.{u})), hMκ⟩
  let Cκ : RankModel δκ := ⟨vnNat.{u} c, hCκ⟩
  let Zκ : RankModel δκ := ⟨∅, h0κ⟩
  have htoα : Eval rankMem (toFormula σ) (wellScoped_toFormula σ) aα Fin.elim0 ↔
      ReflSat (α + (m : Ordinal.{u})) ∅ σ := by
    simpa [ReflSat, reverseEnv_fin0] using
      eval_toFormula_iff (γ := α + (m : Ordinal.{u})) σ hσ ∅ aα Fin.elim0
  have htoκ : Eval rankMem (toFormula σ) (wellScoped_toFormula σ) aκ Fin.elim0 ↔
      ReflSat (κ + (m : Ordinal.{u})) ∅ σ := by
    simpa [ReflSat, reverseEnv_fin0] using
      eval_toFormula_iff (γ := κ + (m : Ordinal.{u})) σ hσ ∅ aκ Fin.elim0
  have hsα : ReflEval δα ∅ (satZeroRF R_ws hws) ![Xα, Cα, Zα] ↔
      Eval rankMem (toFormula σ) (wellScoped_toFormula σ) aα Fin.elim0 :=
    eval_satZeroRF_iff (β := α + (m : Ordinal.{u})) (δ := δα)
      (omega_le_add_nat hωα' m) (add_six_le_add_M_six α hm)
      (R_ws := R_ws) (hws := hws) hrep ∅ Xα Cα Zα rfl
      (φ := toFormula σ) (wellScoped_toFormula σ) aα rfl rfl
  have hsκ : ReflEval δκ ∅ (satZeroRF R_ws hws) ![Xκ, Cκ, Zκ] ↔
      Eval rankMem (toFormula σ) (wellScoped_toFormula σ) aκ Fin.elim0 :=
    eval_satZeroRF_iff (β := κ + (m : Ordinal.{u})) (δ := δκ)
      (omega_le_add_nat hωκ m) (add_six_le_add_M_six κ hm)
      (R_ws := R_ws) (hws := hws) hrep ∅ Xκ Cκ Zκ rfl
      (φ := toFormula σ) (wellScoped_toFormula σ) aκ rfl rfl
  have hpairα : ZFSet.pair (vnNat.{u} m) (vnNat.{u} c) ∈ Rκ ↔
      ReflEval δα ∅ (satZeroRF R_ws hws) ![Xα, Cα, Zα] := by
    constructor
    · intro hp
      rcases (hcα c).mp hp with ⟨hM, hC, h0, hev⟩
      simpa [Xα, Cα, Zα, c] using hev
    · intro hev
      exact (hcα c).mpr ⟨hMα, hCα, h0α, hev⟩
  have hpairκ : ZFSet.pair (vnNat.{u} m) (vnNat.{u} c) ∈ Rκ ↔
      ReflEval δκ ∅ (satZeroRF R_ws hws) ![Xκ, Cκ, Zκ] := by
    constructor
    · intro hp
      rcases (hcκ c).mp hp with ⟨hM, hC, h0, hev⟩
      simpa [Xκ, Cκ, Zκ, c] using hev
    · intro hev
      exact (hcκ c).mpr ⟨hMκ, hCκ, h0κ, hev⟩
  have hαchain : ReflSat (α + (m : Ordinal.{u})) ∅ σ ↔
      ReflEval δα ∅ (satZeroRF R_ws hws) ![Xα, Cα, Zα] := by
    rw [← htoα, ← hsα]
  have hκchain : ReflSat (κ + (m : Ordinal.{u})) ∅ σ ↔
      ReflEval δκ ∅ (satZeroRF R_ws hws) ![Xκ, Cκ, Zκ] := by
    rw [← htoκ, ← hsκ]
  exact (hαchain.trans hpairα.symm).trans (hpairκ.trans hκchain.symm)

private theorem reflectionSentence_omega_lt {κ : Ordinal.{u}} (_hκ : TI κ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws) (M : ℕ)
    {α : Ordinal.{u}} (_hακ : α < κ)
    (hsat : ReflSat (α + ((M + 6 : ℕ) : Ordinal.{u}))
      (truncPred (ZFSet.sep (theoryPred R_ws hws κ M)
        (ZFSet.vonNeumann κ)) α)
      (reflectionSentence R_ws hws M)) : Ordinal.omega0 < α := by
  let Rκ : ZFSet.{u} :=
    ZFSet.sep (theoryPred R_ws hws κ M) (ZFSet.vonNeumann κ)
  have hlevelArith : M + 6 - 1 - (M + 5) = 0 := by omega
  have hαδ : α < α + ((M + 6 : ℕ) : Ordinal.{u}) := by
    simpa using add_lt_add_right (Nat.cast_lt.mpr (by omega : 0 < M + 6)) α
  have hboth := hsat
  simp only [reflectionSentence, ReflSat, ReflEval] at hboth
  rcases hboth with ⟨hleft, _⟩
  simp only [snoc_vec0] at hleft
  rcases hleft with ⟨B, hdown, homega⟩
  have hd := (eval_isLevelDownRF_iff α (M + 6) (M + 5) (by omega)
    (truncPred Rκ α) B).mp hdown
  have hBval : B.val = ZFSet.vonNeumann α := by
    simpa [hlevelArith] using hd
  exact (eval_hasOmegaInBaseRF_iff hαδ (truncPred Rκ α) B hBval).mp homega

theorem TI.finiteReflection {κ : Ordinal.{u}} (hκ : TI κ) (M : ℕ) :
    ∃ α < κ, Ordinal.omega0 < α ∧
      ∀ m ≤ M,
        letI : LSet.Structure (RankModel (α + (m : Ordinal.{u}))) := relStruct rankMem
        letI : LSet.Structure (RankModel (κ + (m : Ordinal.{u}))) := relStruct rankMem
        FirstOrder.Language.ElementarilyEquivalent LSet
          (RankModel (α + (m : Ordinal.{u}))) (RankModel (κ + (m : Ordinal.{u}))) := by
  rcases wellScopedCode_representable.{u} with ⟨R_ws, hws, hrep⟩
  rcases ((TI_iff_pred κ).mp hκ (M + 6) (by omega)
    (theoryPred R_ws hws κ M) (reflectionSentence R_ws hws M)
    (reflectionSentence_holds_at_TI hκ hws M)) with ⟨α, hακ, hsat⟩
  refine ⟨α, hακ, reflectionSentence_omega_lt hκ hws M hακ hsat, ?_⟩
  intro m hm
  rw [elementaryEquiv_iff_rfree]
  intro σ hσ
  exact reflectionSentence_extract hκ hws hrep M hακ hsat m hm σ hσ

theorem finiteReflection (h : ∃ κ : Ordinal.{u}, TI κ) (M : ℕ) :
    ∃ α < leastTI h,
      ∀ m ≤ M,
        letI : LSet.Structure (RankModel (α + (m : Ordinal.{u}))) := relStruct rankMem
        letI : LSet.Structure (RankModel (leastTI h + (m : Ordinal.{u}))) := relStruct rankMem
        FirstOrder.Language.ElementarilyEquivalent LSet
          (RankModel (α + (m : Ordinal.{u})))
          (RankModel (leastTI h + (m : Ordinal.{u}))) := by
  rcases (leastTI_TI h).finiteReflection M with ⟨α, hα, _, helem⟩
  exact ⟨α, hα, fun m hm => helem m hm⟩

theorem vTwo_isTopPrevRF_vOne_true :
    ∃ y : RankModel ((1 : Ordinal.{0}) + 1),
      y.val = ZFSet.vonNeumann (1 : Ordinal.{0}) ∧
        ReflEval ((1 : Ordinal.{0}) + 1) ∅ isTopPrevRF ![y] := by
  let y : RankModel ((1 : Ordinal.{0}) + 1) :=
    ⟨ZFSet.vonNeumann (1 : Ordinal.{0}),
      ZFSet.vonNeumann_mem_vonNeumann_iff.mpr (lt_add_one _)⟩
  refine ⟨y, rfl, ?_⟩
  rw [eval_isTopPrevRF_iff]

theorem vOmegaAddOne_hasOmegaInBaseRF_false :
    ∀ B : RankModel (Ordinal.omega0.{0} + 2),
      B.val = ZFSet.vonNeumann Ordinal.omega0.{0} →
        ¬ ReflEval (Ordinal.omega0.{0} + 2) ∅ hasOmegaInBaseRF ![B] := by
  intro B hB h
  have hγδ : Ordinal.omega0.{0} < Ordinal.omega0.{0} + 2 := by simp
  have h' := (eval_hasOmegaInBaseRF_iff hγδ ∅ B hB).mp h
  exact (lt_irrefl _) h'

theorem vOmegaAddTwo_hasOmegaInBaseRF_true :
    ∃ B : RankModel (Ordinal.omega0.{0} + 3),
      B.val = ZFSet.vonNeumann (Ordinal.omega0.{0} + 1) ∧
        ReflEval (Ordinal.omega0.{0} + 3) ∅ hasOmegaInBaseRF ![B] := by
  have hγδ : Ordinal.omega0.{0} + 1 < Ordinal.omega0.{0} + 3 := by simp
  have hωγδ : Ordinal.omega0.{0} < Ordinal.omega0.{0} + 1 := by simp
  let B : RankModel (Ordinal.omega0.{0} + 3) :=
    ⟨ZFSet.vonNeumann (Ordinal.omega0.{0} + 1),
      ZFSet.vonNeumann_mem_vonNeumann_iff.mpr hγδ⟩
  refine ⟨B, rfl, ?_⟩
  rw [eval_hasOmegaInBaseRF_iff hγδ ∅ B rfl]
  exact hωγδ

/-! ## Public declaration audit -/

#print axioms omega0_lt_of_TI
#print axioms isTopPrevRF
#print axioms isPowersetStepRF
#print axioms isLevelDownRF
#print axioms eval_isTopPrevRF_iff
#print axioms eval_isPowersetStepRF_iff
#print axioms eval_isLevelDownRF_iff
#print axioms isNatRF
#print axioms isEmptyRF
#print axioms natConstRF
#print axioms kpairRF
#print axioms satZeroRF
#print axioms eval_isNatRF_iff
#print axioms eval_isEmptyRF_iff
#print axioms eval_natConstRF_iff
#print axioms eval_kpairRF_iff
#print axioms eval_satZeroRF_iff
#print axioms hasOmegaInBaseRF
#print axioms eval_hasOmegaInBaseRF_iff
#print axioms theoryPred
#print axioms theoryPred_mem_vonNeumann_omega0
#print axioms mem_sep_theoryPred_iff
#print axioms truncPred_sep_theoryPred_eq
#print axioms levelClauseRF
#print axioms eval_levelClauseRF_iff
#print axioms bigConjRF
#print axioms eval_bigConjRF_iff
#print axioms reflectionSentence
#print axioms reflectionSentence_holds_at_TI
#print axioms reflectionSentence_extract
#print axioms TI.finiteReflection
#print axioms finiteReflection
#print axioms vTwo_isTopPrevRF_vOne_true
#print axioms vOmegaAddOne_hasOmegaInBaseRF_false
#print axioms vOmegaAddTwo_hasOmegaInBaseRF_true

end Kether
