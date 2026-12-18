/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Semantics
public import Mathlib.Data.Fintype.Card

/-!
# Ordinal recognition and unordered-pair matching theory

This file formalizes perfect matchings by unordered pairs, constructs the
canonical matching on `2 * n`, and proves that an ordinal admitting such a
matching is exactly the canonical von Neumann natural `2 * n`.
-/

@[expose] public section

namespace Kether

universe u

/-- `p` is the unordered pair `{a, b}` with `a ≠ b`. -/
def IsUnorderedPair (p a b : ZFSet.{u}) : Prop :=
  a ≠ b ∧ ∀ t : ZFSet.{u}, t ∈ p ↔ t = a ∨ t = b

/-- `p` pairs one element of `y` with one element of `x \ y`. -/
def IsMatchBlock (p y x : ZFSet.{u}) : Prop :=
  ∃ a b : ZFSet.{u}, a ∈ y ∧ (b ∈ x ∧ b ∉ y) ∧ IsUnorderedPair p a b

/-- `t` belongs to a unique element of `M`. -/
def CoveredOnce (t M : ZFSet.{u}) : Prop :=
  ∃ p : ZFSet.{u}, p ∈ M ∧ t ∈ p ∧ ∀ q : ZFSet.{u}, q ∈ M → t ∈ q → q = p

/-- `M` is an unordered-pair perfect matching between `y` and `x \ y`. -/
def IsMatching (M y x : ZFSet.{u}) : Prop :=
  y ⊆ x ∧
    (∀ p : ZFSet.{u}, p ∈ M → IsMatchBlock p y x) ∧
    (∀ t : ZFSet.{u}, t ∈ x → CoveredOnce t M)

private noncomputable def matchPairs (n : ℕ) : ℕ → ZFSet.{u}
  | 0 => ∅
  | k + 1 =>
      insert
        ({vnNat.{u} k, vnNat.{u} (n + k)} : ZFSet.{u})
        (matchPairs n k)

/-- The canonical matching `{{i, n + i} | i < n}` witnessing `2 * n`. -/
noncomputable def standardMatching (n : ℕ) : ZFSet.{u} :=
  Nat.rec (motive := fun _ => ZFSet.{u}) (∅ : ZFSet.{u})
    (fun k acc => insert ({vnNat.{u} k, vnNat.{u} (n + k)} : ZFSet.{u}) acc) n

/-! ## von Neumann naturals and ordinals -/

theorem mem_vnNat_iff {m : ℕ} {z : ZFSet.{u}} :
    z ∈ vnNat.{u} m ↔ ∃ j < m, z = vnNat.{u} j := by
  constructor
  · intro hz
    rw [vnNat, Ordinal.mem_toZFSet_iff] at hz
    rcases hz with ⟨a, ha, rfl⟩
    have haω : a < Ordinal.omega0.{u} :=
      ha.trans (Ordinal.natCast_lt_omega0 m)
    rcases Ordinal.lt_omega0.1 haω with ⟨j, rfl⟩
    refine ⟨j, ?_, rfl⟩
    exact_mod_cast ha
  · rintro ⟨j, hj, rfl⟩
    rw [vnNat, Ordinal.mem_toZFSet_iff]
    refine ⟨(j : Ordinal.{u}), ?_, rfl⟩
    exact_mod_cast hj

theorem vnNat_subset_iff (m n : ℕ) :
    vnNat.{u} m ⊆ vnNat.{u} n ↔ m ≤ n := by
  rw [vnNat, vnNat, Ordinal.toZFSet_subset_toZFSet_iff]
  constructor <;> intro h <;> exact_mod_cast h

theorem vnNat_isOrdinal (n : ℕ) :
    (vnNat.{u} n).IsOrdinal := by
  simpa only [vnNat] using ZFSet.isOrdinal_toZFSet (n : Ordinal.{u})

theorem isOrdinal_iff_transitive_and_mem_transitive (x : ZFSet.{u}) :
    x.IsOrdinal ↔ x.IsTransitive ∧ ∀ a ∈ x, a.IsTransitive :=
  ZFSet.isOrdinal_iff_forall_mem_isTransitive

/-! ## Unordered pairs and the standard matching -/

theorem isUnorderedPair_iff {p a b : ZFSet.{u}} :
    IsUnorderedPair p a b ↔ a ≠ b ∧ p = ({a, b} : ZFSet.{u}) := by
  constructor
  · rintro ⟨hne, hmem⟩
    refine ⟨hne, ?_⟩
    apply ZFSet.ext
    intro t
    rw [hmem t]
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  · rintro ⟨hne, rfl⟩
    refine ⟨hne, ?_⟩
    intro t
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]

private theorem mem_matchPairs_iff (n : ℕ) :
    ∀ {k : ℕ} {p : ZFSet.{u}},
      p ∈ matchPairs n k ↔
        ∃ i < k, p = ({vnNat.{u} i, vnNat.{u} (n + i)} : ZFSet.{u}) := by
  intro k
  induction k with
  | zero =>
      intro p
      simp only [matchPairs, ZFSet.notMem_empty, false_iff]
      rintro ⟨i, hi, _⟩
      omega
  | succ k ih =>
      intro p
      simp only [matchPairs, ZFSet.mem_insert_iff]
      constructor
      · rintro (rfl | hp)
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · rcases ih.mp hp with ⟨i, hi, rfl⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr (ih.mpr ⟨i, hlt, rfl⟩)
        · exact Or.inl rfl

theorem mem_standardMatching_iff {n : ℕ} {p : ZFSet.{u}} :
    p ∈ standardMatching.{u} n ↔
      ∃ i < n, p = ({vnNat.{u} i, vnNat.{u} (n + i)} : ZFSet.{u}) := by
  rw [show standardMatching.{u} n = matchPairs n n from
    (by
      have h : ∀ m k : ℕ,
          (Nat.rec (motive := fun _ => ZFSet.{u}) (∅ : ZFSet.{u})
            (fun k acc => insert ({vnNat.{u} k, vnNat.{u} (m + k)} : ZFSet.{u}) acc) k) =
          matchPairs m k := by
        intro m k
        induction k with
        | zero => rfl
        | succ k ih =>
            change insert ({vnNat.{u} k, vnNat.{u} (m + k)} : ZFSet.{u})
                (Nat.rec (motive := fun _ => ZFSet.{u}) (∅ : ZFSet.{u})
                  (fun k acc => insert ({vnNat.{u} k, vnNat.{u} (m + k)} : ZFSet.{u}) acc) k) =
              insert ({vnNat.{u} k, vnNat.{u} (m + k)} : ZFSet.{u}) (matchPairs m k)
            rw [ih]
      exact h n n)]
  exact mem_matchPairs_iff n

private theorem isMatchBlock_standardMatching {n i : ℕ} (hi : i < n) :
    IsMatchBlock
      ({vnNat.{u} i, vnNat.{u} (n + i)} : ZFSet.{u})
      (vnNat.{u} n) (vnNat.{u} (2 * n)) := by
  refine ⟨vnNat.{u} i, vnNat.{u} (n + i), ?_, ?_, ?_⟩
  · exact (mem_vnNat_iff (m := n) (z := vnNat.{u} i)).mpr ⟨i, hi, rfl⟩
  · constructor
    · exact (mem_vnNat_iff (m := 2 * n) (z := vnNat.{u} (n + i))).mpr
        ⟨n + i, by omega, rfl⟩
    · intro hmem
      rw [mem_vnNat_iff] at hmem
      rcases hmem with ⟨j, hj, heq⟩
      have := vnNat_injective heq
      omega
  · rw [isUnorderedPair_iff]
    constructor
    · intro heq
      have := vnNat_injective heq
      omega
    · rfl

private theorem coveredOnce_standardMatching_left {n j : ℕ} (hj : j < n) :
    CoveredOnce (vnNat.{u} j) (standardMatching.{u} n) := by
  refine ⟨({vnNat.{u} j, vnNat.{u} (n + j)} : ZFSet.{u}), ?_, ?_, ?_⟩
  · exact mem_standardMatching_iff.mpr ⟨j, hj, rfl⟩
  · simp [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  · intro q hq htq
    rw [mem_standardMatching_iff] at hq
    rcases hq with ⟨i, hi, rfl⟩
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at htq
    rcases htq with heq | heq
    · have hij : j = i := vnNat_injective heq
      subst hij
      rfl
    · have hij : j = n + i := vnNat_injective heq
      omega

private theorem coveredOnce_standardMatching_right {n j : ℕ} (hj : j < n) :
    CoveredOnce (vnNat.{u} (n + j)) (standardMatching.{u} n) := by
  refine ⟨({vnNat.{u} j, vnNat.{u} (n + j)} : ZFSet.{u}), ?_, ?_, ?_⟩
  · exact mem_standardMatching_iff.mpr ⟨j, hj, rfl⟩
  · simp [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  · intro q hq htq
    rw [mem_standardMatching_iff] at hq
    rcases hq with ⟨i, hi, rfl⟩
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at htq
    rcases htq with heq | heq
    · have hij : n + j = i := vnNat_injective heq
      omega
    · have hij : n + j = n + i := vnNat_injective heq
      have hji : j = i := by omega
      subst hji
      rfl

theorem isMatching_standardMatching (n : ℕ) :
    IsMatching (standardMatching.{u} n) (vnNat.{u} n) (vnNat.{u} (2 * n)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (vnNat_subset_iff n (2 * n)).mpr (by omega)
  · intro p hp
    rw [mem_standardMatching_iff] at hp
    rcases hp with ⟨i, hi, rfl⟩
    exact isMatchBlock_standardMatching hi
  · intro t ht
    rw [mem_vnNat_iff] at ht
    rcases ht with ⟨m, hm, rfl⟩
    rcases Nat.lt_or_ge m n with hmn | hmn
    · exact coveredOnce_standardMatching_left hmn
    · have hj : m - n < n := by omega
      have hmj : n + (m - n) = m := by omega
      simpa only [hmj] using coveredOnce_standardMatching_right (n := n) (j := m - n) hj

theorem rank_standardMatching_le (n : ℕ) :
    ZFSet.rank (standardMatching.{u} n) ≤ ((2 * n + 1 : ℕ) : Ordinal.{u}) := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  rw [mem_standardMatching_iff] at hp
  rcases hp with ⟨i, hi, rfl⟩
  have hsub : ({vnNat.{u} i, vnNat.{u} (n + i)} : ZFSet.{u}) ⊆ vnNat.{u} (2 * n) := by
    intro t ht
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact (mem_vnNat_iff (m := 2 * n)).mpr ⟨i, by omega, rfl⟩
    · exact (mem_vnNat_iff (m := 2 * n)).mpr ⟨n + i, by omega, rfl⟩
  have hrank : ZFSet.rank ({vnNat.{u} i, vnNat.{u} (n + i)} : ZFSet.{u}) ≤
      ((2 * n : ℕ) : Ordinal.{u}) := by
    have h := ZFSet.rank_mono hsub
    rwa [rank_vnNat] at h
  exact lt_of_le_of_lt hrank (by exact_mod_cast Nat.lt_succ_self (2 * n))

theorem standardMatching_mem_vonNeumann {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    standardMatching.{u} n ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann]
  exact lt_of_le_of_lt (rank_standardMatching_le n)
    ((Ordinal.natCast_lt_omega0 (2 * n + 1)).trans_le hγ)

/-! ## Matching combinatorics -/

private def Matched (M a b : ZFSet.{u}) : Prop :=
  ∃ p : ZFSet.{u}, p ∈ M ∧ a ∈ p ∧ b ∈ p

private theorem pair_of_block_of_mem {p y x a b : ZFSet.{u}}
    (hblock : IsMatchBlock p y x)
    (haY : a ∈ y) (haP : a ∈ p)
    (_hbX : b ∈ x) (hbY : b ∉ y) (hbP : b ∈ p) :
    IsUnorderedPair p a b := by
  rcases hblock with ⟨a', b', ha'Y, hrest⟩
  have hb'X : b' ∈ x := hrest.1.1
  have hb'Y : b' ∉ y := hrest.1.2
  have hne' : a' ≠ b' := hrest.2.1
  have hpair : ∀ t : ZFSet.{u}, t ∈ p ↔ t = a' ∨ t = b' := hrest.2.2
  have ha : a = a' := by
    rcases (hpair a).mp haP with h | h
    · exact h
    · exact absurd (h ▸ haY) hb'Y
  have hb : b = b' := by
    rcases (hpair b).mp hbP with h | h
    · exact absurd (h ▸ ha'Y) hbY
    · exact h
  rw [← ha, ← hb] at hpair hne'
  exact ⟨hne', hpair⟩

private theorem matched_right_unique {M y x a b1 b2 : ZFSet.{u}}
    (hM : IsMatching M y x)
    (haY : a ∈ y)
    (_hb1X : b1 ∈ x) (hb1Y : b1 ∉ y) (hm1 : Matched M a b1)
    (hb2X : b2 ∈ x) (hb2Y : b2 ∉ y) (hm2 : Matched M a b2) :
    b1 = b2 := by
  rcases hm1 with ⟨p1, hp1M, ha1p1, hb1p1⟩
  rcases hm2 with ⟨p2, hp2M, ha2p2, hb2p2⟩
  rcases hM.2.2 a (hM.1 haY) with ⟨p0, hp0M, hap0, huniq⟩
  have hp1 : p1 = p0 := huniq p1 hp1M ha1p1
  have hp2 : p2 = p0 := huniq p2 hp2M ha2p2
  have hpair2 : IsUnorderedPair p2 a b2 :=
    pair_of_block_of_mem (hM.2.1 p2 hp2M) haY ha2p2 hb2X hb2Y hb2p2
  have hb1p2 : b1 ∈ p2 := by
    exact (hp1.trans hp2.symm) ▸ hb1p1
  rcases (hpair2.2 b1).mp hb1p2 with h | h
  · exact absurd (h ▸ haY) hb1Y
  · exact h

private theorem matched_left_unique {M y x a1 a2 b : ZFSet.{u}}
    (hM : IsMatching M y x)
    (hbX : b ∈ x) (hbY : b ∉ y)
    (hm1 : Matched M a1 b) (hm2 : Matched M a2 b)
    (ha1Y : a1 ∈ y) (ha2Y : a2 ∈ y) :
    a1 = a2 := by
  rcases hm1 with ⟨p1, hp1M, ha1p1, hb1p1⟩
  rcases hm2 with ⟨p2, hp2M, ha2p2, hb2p2⟩
  rcases hM.2.2 b hbX with ⟨p0, hp0M, hbp0, huniq⟩
  have hp1 : p1 = p0 := huniq p1 hp1M hb1p1
  have hp2 : p2 = p0 := huniq p2 hp2M hb2p2
  have hpair2 : IsUnorderedPair p2 a2 b :=
    pair_of_block_of_mem (hM.2.1 p2 hp2M) ha2Y ha2p2 hbX hbY hb2p2
  have ha1p2 : a1 ∈ p2 := by
    exact (hp1.trans hp2.symm) ▸ ha1p1
  rcases (hpair2.2 a1).mp ha1p2 with h | h
  · exact h
  · exact absurd (h ▸ ha1Y) hbY

private theorem exists_left_of_mem_right {M y x b : ZFSet.{u}}
    (hM : IsMatching M y x) (hbX : b ∈ x) (hbY : b ∉ y) :
    ∃ a : ZFSet.{u}, a ∈ y ∧ Matched M a b := by
  rcases hM.2.2 b hbX with ⟨p, hpM, hbp, huniq⟩
  rcases hM.2.1 p hpM with ⟨a', b', ha'Y, hrest⟩
  have hb'X : b' ∈ x := hrest.1.1
  have hb'Y : b' ∉ y := hrest.1.2
  have hne' : a' ≠ b' := hrest.2.1
  have hpair : ∀ t : ZFSet.{u}, t ∈ p ↔ t = a' ∨ t = b' := hrest.2.2
  have hb_eq : b = b' := by
    rcases (hpair b).mp hbp with h | h
    · exact absurd (h ▸ ha'Y) hbY
    · exact h
  exact ⟨a', ha'Y, p, hpM, (hpair a').mpr (Or.inl rfl), hb_eq ▸ hbp⟩

private theorem exists_right_of_mem_left {M y x a : ZFSet.{u}}
    (hM : IsMatching M y x) (haY : a ∈ y) :
    ∃ b : ZFSet.{u}, b ∈ x ∧ b ∉ y ∧ Matched M a b := by
  rcases hM.2.2 a (hM.1 haY) with ⟨p, hpM, hap, huniq⟩
  rcases hM.2.1 p hpM with ⟨a', b', ha'Y, hrest⟩
  have hb'X : b' ∈ x := hrest.1.1
  have hb'Y : b' ∉ y := hrest.1.2
  have hne' : a' ≠ b' := hrest.2.1
  have hpair : ∀ t : ZFSet.{u}, t ∈ p ↔ t = a' ∨ t = b' := hrest.2.2
  exact ⟨b', hb'X, hb'Y, p, hpM, hap, (hpair b').mpr (Or.inr rfl)⟩

private theorem not_mem_two_mul_of_isMatching {n : ℕ} {x M : ZFSet.{u}}
    (hord : x.IsOrdinal) (hM : IsMatching M (vnNat.{u} n) x) :
    vnNat.{u} (2 * n) ∉ x := by
  intro hmem
  classical
  have hsub : vnNat.{u} (2 * n) ⊆ x := hord.subset_of_mem hmem
  have hrightX : ∀ j : Fin (n + 1), vnNat.{u} (n + j.val) ∈ x := by
    intro j
    have hjle : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
    rcases Nat.eq_or_lt_of_le hjle with heq | hlt
    · have hj : n + j.val = 2 * n := by omega
      simpa only [hj] using hmem
    · have hjlt : n + j.val < 2 * n := by omega
      exact hsub ((mem_vnNat_iff (m := 2 * n)).mpr ⟨n + j.val, hjlt, rfl⟩)
  have hrightNotY : ∀ j : Fin (n + 1), vnNat.{u} (n + j.val) ∉ vnNat.{u} n := by
    intro j h
    rw [mem_vnNat_iff] at h
    rcases h with ⟨k, hk, heq⟩
    have := vnNat_injective heq
    omega
  have hleft : ∀ j : Fin (n + 1),
      ∃ i : Fin n, Matched M (vnNat.{u} i.val) (vnNat.{u} (n + j.val)) := by
    intro j
    rcases exists_left_of_mem_right hM (hrightX j) (hrightNotY j) with ⟨a, haY, hm⟩
    rw [mem_vnNat_iff] at haY
    rcases haY with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, hm⟩
  choose f hf using hleft
  have hfinj : Function.Injective f := by
    intro j1 j2 hfij
    have hleft_eq : (f j1).val = (f j2).val := congrArg Fin.val hfij
    have hm1 := hf j1
    have hm2 := hf j2
    rw [← hleft_eq] at hm2
    have hright_eq := matched_right_unique hM
      ((mem_vnNat_iff (m := n)).mpr ⟨(f j1).val, (f j1).isLt, rfl⟩)
      (hrightX j1) (hrightNotY j1) hm1
      (hrightX j2) (hrightNotY j2) hm2
    have hval : n + j1.val = n + j2.val := vnNat_injective hright_eq
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at hcard
  omega

private theorem not_mem_of_isMatching_two_mul {n : ℕ} {x M : ZFSet.{u}}
    (hord : x.IsOrdinal) (hM : IsMatching M (vnNat.{u} n) x) :
    x ∉ vnNat.{u} (2 * n) := by
  intro hxmem
  classical
  rw [mem_vnNat_iff] at hxmem
  rcases hxmem with ⟨m, hm2n, rfl⟩
  have hnm : n ≤ m := (vnNat_subset_iff n m).mp hM.1
  have hleftIdx : ∀ i : Fin n,
      ∃ j : Fin (m - n),
        Matched M (vnNat.{u} i.val) (vnNat.{u} (n + j.val)) := by
    intro i
    have haiY : vnNat.{u} i.val ∈ vnNat.{u} n :=
      (mem_vnNat_iff (m := n)).mpr ⟨i.val, i.isLt, rfl⟩
    rcases exists_right_of_mem_left hM haiY with ⟨b, hbX, hbY, hm⟩
    rw [mem_vnNat_iff] at hbX
    rcases hbX with ⟨j, hjm, rfl⟩
    have hjn : n ≤ j := by
      by_contra h
      exact hbY ((mem_vnNat_iff (m := n)).mpr ⟨j, Nat.lt_of_not_ge h, rfl⟩)
    refine ⟨⟨j - n, by omega⟩, ?_⟩
    have hnj : n + (j - n) = j := by omega
    simpa only [hnj] using hm
  choose g hg using hleftIdx
  have hginj : Function.Injective g := by
    intro i1 i2 hgi
    have hval : (g i1).val = (g i2).val := congrArg Fin.val hgi
    have hjn_eq : n + (g i1).val = n + (g i2).val := by omega
    let j1 := n + (g i1).val
    have hj1_lt_m : j1 < m := by
      have hgi1 := (g i1).isLt
      dsimp only [j1]
      omega
    have hb1X : vnNat.{u} j1 ∈ vnNat.{u} m :=
      (mem_vnNat_iff (m := m)).mpr ⟨j1, hj1_lt_m, rfl⟩
    have hb1Y : vnNat.{u} j1 ∉ vnNat.{u} n := by
      intro h
      rw [mem_vnNat_iff] at h
      rcases h with ⟨k, hk, heq⟩
      have := vnNat_injective heq
      omega
    have hm1 : Matched M (vnNat.{u} i1.val) (vnNat.{u} j1) := by
      simpa only [j1] using hg i1
    have hm2 : Matched M (vnNat.{u} i2.val) (vnNat.{u} j1) := by
      have hEq : n + (g i2).val = j1 := hjn_eq.symm
      simpa only [hEq] using hg i2
    have ha1Y : vnNat.{u} i1.val ∈ vnNat.{u} n :=
      (mem_vnNat_iff (m := n)).mpr ⟨i1.val, i1.isLt, rfl⟩
    have ha2Y : vnNat.{u} i2.val ∈ vnNat.{u} n :=
      (mem_vnNat_iff (m := n)).mpr ⟨i2.val, i2.isLt, rfl⟩
    have hleft_eq := matched_left_unique hM hb1X hb1Y hm1 hm2 ha1Y ha2Y
    have hval_eq : i1.val = i2.val := vnNat_injective hleft_eq
    exact Fin.ext hval_eq
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin] at hcard
  omega

theorem eq_vnNat_two_mul_of_isOrdinal_of_isMatching {n : ℕ} {x M : ZFSet.{u}}
    (hord : x.IsOrdinal) (hM : IsMatching M (vnNat.{u} n) x) :
    x = vnNat.{u} (2 * n) := by
  have hupper := not_mem_two_mul_of_isMatching hord hM
  have hlower := not_mem_of_isMatching_two_mul hord hM
  rcases hord.mem_trichotomous (vnNat_isOrdinal (2 * n)) with h | h | h
  · exact (hlower h).elim
  · exact h
  · exact (hupper h).elim

theorem exists_isMatching_iff_of_isOrdinal {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) (x : RankModel γ) :
    (x.val.IsOrdinal ∧ ∃ M : RankModel γ, IsMatching M.val (vnNat.{u} n) x.val) ↔
      x.val = vnNat.{u} (2 * n) := by
  constructor
  · rintro ⟨hord, M, hM⟩
    exact eq_vnNat_two_mul_of_isOrdinal_of_isMatching hord hM
  · intro hx
    refine ⟨?_, ⟨⟨standardMatching.{u} n, standardMatching_mem_vonNeumann hγ n⟩, ?_⟩⟩
    · rw [hx]
      exact vnNat_isOrdinal (2 * n)
    · rw [hx]
      exact isMatching_standardMatching n

/-! ## Directed counterexamples and boundary regressions -/

theorem isMatching_zero_empty :
    IsMatching (∅ : ZFSet.{0}) (vnNat.{0} 0) (vnNat.{0} 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact subset_rfl
  · intro p hp
    exact (ZFSet.notMem_empty p hp).elim
  · intro t ht
    rw [vnNat_zero] at ht
    exact (ZFSet.notMem_empty t ht).elim

theorem not_exists_isMatching_zero_one :
    ¬ ∃ M : ZFSet.{0}, IsMatching M (vnNat.{0} 0) (vnNat.{0} 1) := by
  rintro ⟨M, hM⟩
  have hxmem : vnNat.{0} 0 ∈ vnNat.{0} 1 :=
    (mem_vnNat_iff (m := 1)).mpr ⟨0, by decide, rfl⟩
  rcases hM.2.2 _ hxmem with ⟨p, hpM, htp, huniq⟩
  rcases hM.2.1 p hpM with ⟨a, b, haY, _⟩
  rw [vnNat_zero] at haY
  exact ZFSet.notMem_empty a haY

theorem standardMatching_one_mem_eq_two :
    vnNat.{0} 2 ∈ standardMatching.{0} 1 := by
  rw [mem_standardMatching_iff]
  refine ⟨0, by decide, ?_⟩
  apply ZFSet.ext
  intro t
  rw [mem_vnNat_iff]
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj01 : j = 0 ∨ j = 1 := by have := hj; omega
    rcases hj01 with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

theorem not_isMatching_left_dup :
    ¬ IsMatching
      ({({vnNat.{0} 0, vnNat.{0} 1} : ZFSet.{0}),
        ({vnNat.{0} 0, vnNat.{0} 2} : ZFSet.{0})} : ZFSet.{0})
      (vnNat.{0} 1) (vnNat.{0} 3) := by
  let A : ZFSet.{0} := ({vnNat.{0} 0, vnNat.{0} 1} : ZFSet.{0})
  let B : ZFSet.{0} := ({vnNat.{0} 0, vnNat.{0} 2} : ZFSet.{0})
  change ¬ IsMatching ({A, B} : ZFSet.{0}) (vnNat.{0} 1) (vnNat.{0} 3)
  intro hM
  have h0x : vnNat.{0} 0 ∈ vnNat.{0} 3 :=
    (mem_vnNat_iff (m := 3)).mpr ⟨0, by decide, rfl⟩
  rcases hM.2.2 _ h0x with ⟨p, hpM, hp0, huniq⟩
  have hAM : A ∈ ({A, B} : ZFSet.{0}) := by simp
  have hBM : B ∈ ({A, B} : ZFSet.{0}) := by simp
  have h0A : vnNat.{0} 0 ∈ A := by simp [A]
  have h0B : vnNat.{0} 0 ∈ B := by simp [B]
  have hAp : A = p := huniq A hAM h0A
  have hBp : B = p := huniq B hBM h0B
  have hAB : A = B := hAp.trans hBp.symm
  have h1A : vnNat.{0} 1 ∈ A := by simp [A]
  have h1B : vnNat.{0} 1 ∈ B := hAB ▸ h1A
  simp only [B, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at h1B
  rcases h1B with h | h
  · have := vnNat_injective h
    omega
  · have := vnNat_injective h
    omega

theorem not_isMatching_right_dup :
    ¬ IsMatching
      ({({vnNat.{0} 0, vnNat.{0} 2} : ZFSet.{0}),
        ({vnNat.{0} 1, vnNat.{0} 2} : ZFSet.{0})} : ZFSet.{0})
      (vnNat.{0} 2) (vnNat.{0} 3) := by
  let A : ZFSet.{0} := ({vnNat.{0} 0, vnNat.{0} 2} : ZFSet.{0})
  let B : ZFSet.{0} := ({vnNat.{0} 1, vnNat.{0} 2} : ZFSet.{0})
  change ¬ IsMatching ({A, B} : ZFSet.{0}) (vnNat.{0} 2) (vnNat.{0} 3)
  intro hM
  have h2x : vnNat.{0} 2 ∈ vnNat.{0} 3 :=
    (mem_vnNat_iff (m := 3)).mpr ⟨2, by decide, rfl⟩
  rcases hM.2.2 _ h2x with ⟨p, hpM, hp2, huniq⟩
  have hAM : A ∈ ({A, B} : ZFSet.{0}) := by simp
  have hBM : B ∈ ({A, B} : ZFSet.{0}) := by simp
  have h2A : vnNat.{0} 2 ∈ A := by simp [A]
  have h2B : vnNat.{0} 2 ∈ B := by simp [B]
  have hAp : A = p := huniq A hAM h2A
  have hBp : B = p := huniq B hBM h2B
  have hAB : A = B := hAp.trans hBp.symm
  have h0A : vnNat.{0} 0 ∈ A := by simp [A]
  have h0B : vnNat.{0} 0 ∈ B := hAB ▸ h0A
  simp only [B, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at h0B
  rcases h0B with h | h
  · have := vnNat_injective h
    omega
  · have := vnNat_injective h
    omega

theorem not_isMatching_triple_block :
    ¬ IsMatching
      ({({vnNat.{0} 0, vnNat.{0} 1, vnNat.{0} 2} : ZFSet.{0})} : ZFSet.{0})
      (vnNat.{0} 1) (vnNat.{0} 3) := by
  let P : ZFSet.{0} := ({vnNat.{0} 0, vnNat.{0} 1, vnNat.{0} 2} : ZFSet.{0})
  change ¬ IsMatching ({P} : ZFSet.{0}) (vnNat.{0} 1) (vnNat.{0} 3)
  intro hM
  have hPM : P ∈ ({P} : ZFSet.{0}) := by simp
  rcases hM.2.1 P hPM with ⟨a, b, haY, hrest⟩
  have hpair : ∀ t : ZFSet.{0}, t ∈ P ↔ t = a ∨ t = b := hrest.2.2
  rw [mem_vnNat_iff] at haY
  rcases haY with ⟨ia, hia, rfl⟩
  have hia0 : ia = 0 := by omega
  subst hia0
  have h1P : vnNat.{0} 1 ∈ P := by simp [P]
  have h2P : vnNat.{0} 2 ∈ P := by simp [P]
  have h1 := (hpair (vnNat.{0} 1)).mp h1P
  have h2 := (hpair (vnNat.{0} 2)).mp h2P
  rcases h1 with h | h
  · have := vnNat_injective h
    omega
  · rcases h2 with h2 | h2
    · have := vnNat_injective h2
      omega
    · have := vnNat_injective (h2.trans h.symm)
      omega

theorem nonOrdinal_matching_counterexample :
    IsMatching
      ({({vnNat.{0} 0, vnNat.{0} 2} : ZFSet.{0})} : ZFSet.{0})
      (vnNat.{0} 1) ({vnNat.{0} 0, vnNat.{0} 2} : ZFSet.{0}) ∧
    ¬ ({vnNat.{0} 0, vnNat.{0} 2} : ZFSet.{0}).IsOrdinal := by
  let P : ZFSet.{0} := ({vnNat.{0} 0, vnNat.{0} 2} : ZFSet.{0})
  change IsMatching ({P} : ZFSet.{0}) (vnNat.{0} 1) P ∧ ¬ P.IsOrdinal
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [mem_vnNat_iff] at ht
      rcases ht with ⟨j, hj, rfl⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simp [P]
    · intro p hp
      have hp' : p = P := by simpa only [ZFSet.mem_singleton] using hp
      subst hp'
      refine ⟨vnNat.{0} 0, vnNat.{0} 2, ?_, ?_, ?_⟩
      · exact (mem_vnNat_iff (m := 1)).mpr ⟨0, by decide, rfl⟩
      · constructor
        · simp [P]
        · intro hmem
          rw [mem_vnNat_iff] at hmem
          rcases hmem with ⟨j, hj, heq⟩
          have := vnNat_injective heq
          omega
      · rw [isUnorderedPair_iff]
        constructor
        · intro heq
          have := vnNat_injective heq
          omega
        · rfl
    · intro t ht
      have ht' : t = vnNat.{0} 0 ∨ t = vnNat.{0} 2 := by
        simpa only [P, ZFSet.mem_insert_iff, ZFSet.mem_singleton] using ht
      refine ⟨P, by simp, ?_, ?_⟩
      · rcases ht' with rfl | rfl <;> simp [P]
      · intro q hq htq
        have hq' : q = P := by simpa only [ZFSet.mem_singleton] using hq
        exact hq'
  · intro hord
    have h1_2 : vnNat.{0} 1 ∈ vnNat.{0} 2 :=
      (mem_vnNat_iff (m := 2)).mpr ⟨1, by decide, rfl⟩
    have h2P : vnNat.{0} 2 ∈ P := by simp [P]
    have h1P : vnNat.{0} 1 ∈ P := hord.mem_trans h1_2 h2P
    have h1mem : vnNat.{0} 1 = vnNat.{0} 0 ∨ vnNat.{0} 1 = vnNat.{0} 2 := by
      simpa only [P, ZFSet.mem_insert_iff, ZFSet.mem_singleton] using h1P
    rcases h1mem with h | h
    · have := vnNat_injective h
      omega
    · have := vnNat_injective h
      omega

theorem not_exists_isMatching_one_omega :
    ¬ ∃ M : ZFSet.{0}, IsMatching M (vnNat.{0} 1) Ordinal.omega0.{0}.toZFSet := by
  rintro ⟨M, hM⟩
  have hord : Ordinal.omega0.{0}.toZFSet.IsOrdinal :=
    ZFSet.isOrdinal_toZFSet Ordinal.omega0.{0}
  have heq := eq_vnNat_two_mul_of_isOrdinal_of_isMatching hord hM
  have hrank := congrArg ZFSet.rank heq
  rw [Ordinal.rank_toZFSet, rank_vnNat] at hrank
  have hEq : Ordinal.omega0.{0} = ((2 : ℕ) : Ordinal.{0}) := by
    simpa only [Nat.mul_one] using hrank
  have hlt := Ordinal.natCast_lt_omega0 (2 : ℕ)
  rw [show ((2 : ℕ) : Ordinal.{0}) = Ordinal.omega0.{0} from hEq.symm] at hlt
  exact (lt_irrefl _ hlt).elim

/-! ## Axiom audit -/

#print axioms IsUnorderedPair
#print axioms IsMatchBlock
#print axioms CoveredOnce
#print axioms IsMatching
#print axioms standardMatching
#print axioms mem_vnNat_iff
#print axioms vnNat_subset_iff
#print axioms vnNat_isOrdinal
#print axioms isOrdinal_iff_transitive_and_mem_transitive
#print axioms isUnorderedPair_iff
#print axioms mem_standardMatching_iff
#print axioms isMatching_standardMatching
#print axioms rank_standardMatching_le
#print axioms standardMatching_mem_vonNeumann
#print axioms eq_vnNat_two_mul_of_isOrdinal_of_isMatching
#print axioms exists_isMatching_iff_of_isOrdinal
#print axioms isMatching_zero_empty
#print axioms not_exists_isMatching_zero_one
#print axioms standardMatching_one_mem_eq_two
#print axioms not_isMatching_left_dup
#print axioms not_isMatching_right_dup
#print axioms not_isMatching_triple_block
#print axioms nonOrdinal_matching_counterexample
#print axioms not_exists_isMatching_one_omega

end Kether
