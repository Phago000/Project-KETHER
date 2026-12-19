/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.InternalSat

/-!
# Parameter-free location of `V_γ` and the rank level `V_α`

This file develops the semantic and object-language layer needed to locate a
rank level `V_γ` inside rank models `V_δ` with `γ + 4 ≤ δ ≤ γ + ω`, for a
limit ordinal `γ`.  On the set-theoretic side it characterizes von Neumann
ordinals (`IsOrdSet`), limit ordinals, the greatest limit ordinal below `δ`,
and the canonical rank sequence graph `rankSeqGraph α`.

On the object-language side it introduces the pure nine-character formula
constructors `isLimitOrdAt`, `isMaxLimitOrdAt`, `isPowersetAt`,
`isRankSeqAt`, `isVonNeumannAt` and `isVGammaAt` (together with the reused
`isTransitiveAt` and the ordinal predicate `isOrdAt`), proves their
well-scopedness, and proves their exact rank-model semantics for arbitrary
variables (including aliases).  The main results are
`eval_isVonNeumannAt_rankMem_iff`, valid for every ordinal `α` and rank height
`δ ≥ α + 4`, and `eval_isVGammaAt_rankMem_iff`, which locates `V_γ` for every
limit `γ` and every `δ` with `γ + 4 ≤ δ ≤ γ + ω`.
-/

@[expose] public section

namespace Kether

universe u

/-! ## Semantic layer: ordinals, limit ordinals and the rank sequence -/

/-- A set is a von Neumann ordinal when it is transitive and every element is
transitive. -/
def IsOrdSet (x : ZFSet.{u}) : Prop :=
  x.IsTransitive ∧ ∀ y ∈ x, y.IsTransitive

/-- A set is a limit ordinal when it is a nonzero ordinal without greatest
element. -/
private def IsLimitOrdSet (x : ZFSet.{u}) : Prop :=
  IsOrdSet x ∧ x ≠ ∅ ∧ ∀ y ∈ x, ∃ z ∈ x, y ∈ z

/-- A transitive set of transitive sets is exactly the von Neumann ordinal
`α.toZFSet` for some ordinal `α`. -/
theorem isOrdSet_iff_exists_toZFSet {x : ZFSet.{u}} :
    IsOrdSet x ↔ ∃ α : Ordinal.{u}, x = α.toZFSet := by
  constructor
  · intro h
    have hord : x.IsOrdinal := ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr h
    exact ⟨x.rank, (hord.toZFSet_rank_eq).symm⟩
  · rintro ⟨α, rfl⟩
    exact ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp (ZFSet.isOrdinal_toZFSet α)

/-- A set is a limit ordinal (in the sense of `Order.IsSuccLimit` on its rank)
exactly when it is a nonzero ordinal without greatest element. -/
theorem isLimitOrd_iff {x : ZFSet.{u}} :
    (∃ α : Ordinal.{u}, x = α.toZFSet ∧ Order.IsSuccLimit α) ↔
      IsOrdSet x ∧ x ≠ ∅ ∧ ∀ y ∈ x, ∃ z ∈ x, y ∈ z := by
  constructor
  · rintro ⟨α, rfl, hlim⟩
    refine ⟨ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp
      (ZFSet.isOrdinal_toZFSet α), ?_, ?_⟩
    · intro hempty
      have hrank : (α.toZFSet).rank = 0 := by rw [hempty, ZFSet.rank_empty]
      rw [Ordinal.rank_toZFSet] at hrank
      exact (ne_of_gt hlim.pos) hrank
    · intro y hy
      rcases Ordinal.mem_toZFSet_iff.mp hy with ⟨β, hβ, rfl⟩
      refine ⟨(Order.succ β).toZFSet, ?_, ?_⟩
      · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.IsSuccLimit.succ_lt hlim hβ)
      · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ_iff.mpr le_rfl)
  · rintro ⟨hOrd, hne, hmax⟩
    rcases isOrdSet_iff_exists_toZFSet.mp hOrd with ⟨α, rfl⟩
    refine ⟨α, rfl, Ordinal.isSuccLimit_iff.mpr ⟨?_, ?_⟩⟩
    · intro hα0
      apply hne
      rw [hα0, Ordinal.toZFSet_zero]
    · rw [Order.isSuccPrelimit_iff_succ_lt]
      intro β hβ
      have hy : β.toZFSet ∈ α.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ
      rcases hmax _ hy with ⟨z, hz, hyz⟩
      rcases Ordinal.mem_toZFSet_iff.mp hz with ⟨γ, hγ, rfl⟩
      have hβγ : β < γ := Ordinal.toZFSet_mem_toZFSet_iff.mp hyz
      exact (Order.succ_le_of_lt hβγ).trans_lt hγ

/-- For a limit ordinal `γ`, every limit ordinal below `γ + ω` is at most `γ`. -/
private theorem limitOrd_le_of_lt_add_omega0 {γ α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) (hαδ : α < γ + Ordinal.omega0) : α ≤ γ := by
  by_contra hle
  have hγα : γ < α := lt_of_not_ge hle
  have hsub : γ + (α - γ) = α := Ordinal.add_sub_cancel_of_le hγα.le
  have hρlt : α - γ < Ordinal.omega0 := by
    have h1 : γ + (α - γ) < γ + Ordinal.omega0 := by rwa [hsub]
    exact (add_lt_add_iff_left γ).mp h1
  rcases Ordinal.lt_omega0.mp hρlt with ⟨n, hn⟩
  have hne : (n : Ordinal.{u}) ≠ 0 := by
    intro hzero
    rw [hn, hzero, add_zero] at hsub
    exact (lt_irrefl γ) (hsub ▸ hγα)
  cases n with
  | zero => exact hne rfl
  | succ m =>
      have hsucc : α = Order.succ (γ + (m : Ordinal.{u})) := by
        rw [← hsub, hn, Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
      have hp : Order.IsSuccPrelimit α := hα.isSuccPrelimit
      rw [hsucc] at hp
      exact Order.not_isSuccPrelimit_succ (γ + (m : Ordinal.{u})) hp

/-- For a limit ordinal `γ`, the greatest limit ordinal below `δ` is `γ`
whenever `γ < δ ≤ γ + ω`. -/
theorem isGreatest_limitOrd_eq_gamma {γ δ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ)
    (hγδ : γ < δ) (hδ : δ ≤ γ + Ordinal.omega0) :
    IsGreatest {α : Ordinal.{u} | Order.IsSuccLimit α ∧ α < δ} γ := by
  refine ⟨⟨hγ, hγδ⟩, ?_⟩
  rintro α ⟨hα, hαδ⟩
  exact limitOrd_le_of_lt_add_omega0 hα (hαδ.trans_le hδ)

/-- A limit ordinal `α` is the greatest limit ordinal below `δ` (for
`γ < δ ≤ γ + ω` with `γ` limit) exactly when `α = γ`. -/
theorem maxLimitOrd_iff_eq_gamma {γ δ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ)
    (hγδ : γ < δ) (hδ : δ ≤ γ + Ordinal.omega0) {α : Ordinal.{u}} :
    (Order.IsSuccLimit α ∧ α < δ ∧
        ∀ β : Ordinal.{u}, Order.IsSuccLimit β → β < δ → β ≤ α) ↔ α = γ := by
  constructor
  · rintro ⟨hα, hαδ, hmax⟩
    have hle : α ≤ γ := limitOrd_le_of_lt_add_omega0 hα (hαδ.trans_le hδ)
    have hγle : γ ≤ α := hmax γ hγ hγδ
    exact le_antisymm hle hγle
  · rintro rfl
    refine ⟨hγ, hγδ, ?_⟩
    intro β hβ hβδ
    exact limitOrd_le_of_lt_add_omega0 hβ (hβδ.trans_le hδ)

/-- The canonical graph of the rank sequence `β ↦ V_β` for `β ≤ α`: its
elements are the Kuratowski pairs `⟨β.toZFSet, V_β⟩`. -/
noncomputable def rankSeqGraph (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => ∃ β ≤ α, p = ZFSet.pair β.toZFSet (ZFSet.vonNeumann β))
    (ZFSet.vonNeumann (α + 3))

private theorem two_lt_three : (2 : Ordinal.{u}) < 3 := by
  have h : ((2 : ℕ) : Ordinal.{u}) < ((3 : ℕ) : Ordinal.{u}) := Nat.cast_lt.mpr (by decide)
  simpa using h

private theorem three_lt_four : (3 : Ordinal.{u}) < 4 := by
  have h : ((3 : ℕ) : Ordinal.{u}) < ((4 : ℕ) : Ordinal.{u}) := Nat.cast_lt.mpr (by decide)
  simpa using h

/-- The rank of a graph pair `⟨β.toZFSet, V_β⟩` is below `α + 3` for `β ≤ α`. -/
private theorem rank_pair_rankSeq_lt {α β : Ordinal.{u}} (hβ : β ≤ α) :
    ZFSet.rank (ZFSet.pair β.toZFSet (ZFSet.vonNeumann β)) < α + 3 := by
  have hp := rank_pair_le_add_two β.toZFSet (ZFSet.vonNeumann β)
  rw [Ordinal.rank_toZFSet, ZFSet.rank_vonNeumann, max_self] at hp
  have h1 : β + 2 ≤ α + 2 := (Ordinal.add_le_add_iff_right 2).mpr hβ
  have h2 : α + 2 < α + 3 := (add_lt_add_iff_left α).mpr two_lt_three
  exact hp.trans_lt (h1.trans_lt h2)

/-- Membership in the rank sequence graph. -/
theorem mem_rankSeqGraph_iff {α : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ rankSeqGraph α ↔ ∃ β ≤ α, p = ZFSet.pair β.toZFSet (ZFSet.vonNeumann β) := by
  rw [rankSeqGraph, ZFSet.mem_sep]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    rw [ZFSet.mem_vonNeumann]
    rcases h with ⟨β, hβ, rfl⟩
    exact rank_pair_rankSeq_lt hβ

/-- The rank of the rank sequence graph is at most `α + 3`. -/
theorem rankSeqGraph_rank_le (α : Ordinal.{u}) :
    (rankSeqGraph α).rank ≤ α + 3 := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  rcases mem_rankSeqGraph_iff.mp hp with ⟨β, hβ, rfl⟩
  exact rank_pair_rankSeq_lt hβ

/-- The rank sequence graph belongs to `V_{α+4}`. -/
theorem rankSeqGraph_mem_vonNeumann (α : Ordinal.{u}) :
    rankSeqGraph α ∈ ZFSet.vonNeumann (α + 4) := by
  rw [ZFSet.mem_vonNeumann]
  have hlt : α + 3 < α + 4 := (add_lt_add_iff_left α).mpr three_lt_four
  exact (rankSeqGraph_rank_le α).trans_lt hlt

/-! ## Object-language formula constructors -/

/-! ### Local well-scopedness helpers -/

private theorem e_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.e u v) = true := by
  simp [WellScoped, hu, hv]

private theorem m_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp [WellScoped, hu, hv]

private theorem n_ws {d : ℕ} {φ : Formula} (h : WellScoped d φ = true) :
    WellScoped d (.n φ) = true := by
  simpa [WellScoped] using h

private theorem c_ws {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp [WellScoped, hφ, hψ]

private theorem q_ws {d : ℕ} {φ : Formula} (h : WellScoped (d + 1) φ = true) :
    WellScoped d (.q φ) = true := h

private theorem bzero_ws (d : ℕ) : WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem bone_ws (d : ℕ) : WellScopedVar (d + 2) (.b (.s .z)) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem varAt_ws {d k : ℕ} (hk : k < d) :
    WellScopedVar d (varAt k) = true := by
  simp [varAt, WellScopedVar, toNat_ofNatIdx, hk]

private theorem liftBy_ws {d n : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScopedVar (d + n) (liftBy n v) = true := by
  induction n with
  | zero => simpa [liftBy] using hv
  | succ n ih =>
      simpa [liftBy, Nat.add_assoc] using liftVar_wellScoped ih

private theorem allN_ws {d n : ℕ} {φ : Formula}
    (h : WellScoped (d + n) φ = true) : WellScoped d (allN n φ) = true := by
  induction n generalizing d with
  | zero => simpa [allN] using h
  | succ n ih =>
      have h' : WellScoped ((d + 1) + n) φ = true := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simpa [allN] using allF_wellScoped (ih (d := d + 1) h')

private theorem exN_ws {d n : ℕ} {φ : Formula}
    (h : WellScoped (d + n) φ = true) : WellScoped d (exN n φ) = true := by
  induction n generalizing d with
  | zero => simpa [exN] using h
  | succ n ih =>
      have h' : WellScoped ((d + 1) + n) φ = true := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simpa [exN, WellScoped] using ih (d := d + 1) h'

/-! ### Transitivity, ordinals and limit ordinals -/

/-- The existing transitive-set formula preserves arbitrary-depth
well-scopedness. -/
theorem isTransitiveAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (isTransitiveAt v) = true := by
  change WellScoped d (transAt v) = true
  exact transAt_wellScoped hv

/-- `v` is a von Neumann ordinal: transitive and every element transitive. -/
def isOrdAt (v : Var) : Formula := ordinalAt v

/-- `isOrdAt` preserves arbitrary-depth well-scopedness. -/
theorem isOrdAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (isOrdAt v) = true := by
  change WellScoped d (ordinalAt v) = true
  exact ordinalAt_wellScoped hv

/-- `v` is a nonzero limit ordinal: a nonzero ordinal with no greatest
element, i.e. `∀ y ∈ v, ∃ z ∈ v, y ∈ z`. -/
def isLimitOrdAt (v : Var) : Formula :=
  .c (isOrdAt v)
    (.c (.n (zeroAt v))
      (allF (impF (.m (.b .z) (liftVar v))
        (.q (.c (.m (.b .z) (liftVar (liftVar v))) (.m (.b (.s .z)) (.b .z)))))))

/-- `isLimitOrdAt` preserves arbitrary-depth well-scopedness. -/
theorem isLimitOrdAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (isLimitOrdAt v) = true := by
  unfold isLimitOrdAt
  apply c_ws
  · exact isOrdAt_wellScoped hv
  · apply c_ws
    · exact n_ws (zeroAt_wellScoped hv)
    · apply allF_wellScoped
      apply impF_wellScoped
      · exact m_ws (bzero_ws d) (liftVar_wellScoped hv)
      · apply q_ws
        apply c_ws
        · exact m_ws (bzero_ws (d + 1)) (liftVar_wellScoped (liftVar_wellScoped hv))
        · exact m_ws (bone_ws d) (bzero_ws (d + 1))

/-- `v` is the greatest limit ordinal in the ambient rank model: it is a limit
ordinal and every limit ordinal is at most `v` (`y ∈ v ∨ y = v`). -/
def isMaxLimitOrdAt (v : Var) : Formula :=
  .c (isLimitOrdAt v)
    (allF (impF (isLimitOrdAt (.b .z))
      (orF (.m (.b .z) (liftVar v)) (.e (.b .z) (liftVar v)))))

/-- `isMaxLimitOrdAt` preserves arbitrary-depth well-scopedness. -/
theorem isMaxLimitOrdAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (isMaxLimitOrdAt v) = true := by
  unfold isMaxLimitOrdAt
  apply c_ws
  · exact isLimitOrdAt_wellScoped hv
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact isLimitOrdAt_wellScoped (bzero_ws d)
    · exact orF_wellScoped (m_ws (bzero_ws d) (liftVar_wellScoped hv))
        (e_ws (bzero_ws d) (liftVar_wellScoped hv))

/-- `p` is the power set of `v`: `p = P(v)`, stated as
`∀ z, (z ∈ p ↔ z ⊆ v)` (written with the primitive quantifier constructors). -/
def isPowersetAt (v p : Var) : Formula :=
  .n (.q (.n (iffF (.m (.b .z) (liftVar p))
    (allF (impF (.m (.b .z) (.b (.s .z)))
      (.m (.b .z) (liftVar (liftVar v))))))))

/-- `isPowersetAt` preserves arbitrary-depth well-scopedness. -/
theorem isPowersetAt_wellScoped {d : ℕ} {v p : Var}
    (hv : WellScopedVar d v = true) (hp : WellScopedVar d p = true) :
    WellScoped d (isPowersetAt v p) = true := by
  unfold isPowersetAt
  apply n_ws
  apply q_ws
  apply n_ws
  apply iffF_wellScoped
  · exact m_ws (bzero_ws d) (liftVar_wellScoped hp)
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact m_ws (bzero_ws (d + 1)) (bone_ws d)
    · exact m_ws (bzero_ws (d + 1)) (liftVar_wellScoped (liftVar_wellScoped hv))

/-! ### The rank sequence graph formula -/

/-- Domain cleanliness: every element of `F` is a pair `⟨k, v⟩` whose key
belongs to `A ∪ {A}`. -/
def isRankSeqCleanAt (A F : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar F))
    (exN 2 (.c (kpairAt (varAt 2) (varAt 1) (varAt 0))
      (orF (.m (varAt 1) (liftBy 3 A)) (.e (varAt 1) (liftBy 3 A))))))

/-- Function value existence and uniqueness on the domain `A ∪ {A}`. -/
def isRankSeqFuncAt (A F : Var) : Formula :=
  allF (impF (orF (.m (.b .z) (liftVar A)) (.e (.b .z) (liftVar A)))
    (exN 1 (.c (hasPairAt (varAt 1) (varAt 0) (liftBy 2 F))
      (allF (impF (hasPairAt (varAt 2) (varAt 0) (liftBy 3 F))
        (.e (varAt 0) (varAt 1)))))))

/-- Zero level: the value at the empty-set key is the empty set. -/
def isRankSeqZeroAt (F : Var) : Formula :=
  allN 2 (impF (.c (zeroAt (varAt 1)) (hasPairAt (varAt 1) (varAt 0) (liftBy 2 F)))
    (zeroAt (varAt 0)))

/-- Successor level: if `k` is the successor of `j`, then the value at `k` is
the power set of the value at `j`. -/
def isRankSeqSuccAt (A F : Var) : Formula :=
  allN 2 (impF
    (.c (orF (.m (varAt 1) (liftBy 2 A)) (.e (varAt 1) (liftBy 2 A)))
      (hasPairAt (varAt 1) (varAt 0) (liftBy 2 F)))
    (allN 2 (impF
      (.c (succAt (varAt 3) (varAt 1)) (hasPairAt (varAt 1) (varAt 0) (liftBy 4 F)))
      (isPowersetAt (varAt 2) (varAt 0)))))

/-- Limit level: at a limit key `k`, the value at `k` is the union of the
values at all keys `j ∈ k`. -/
def isRankSeqLimitAt (A F : Var) : Formula :=
  allN 2 (impF
    (.c (orF (.m (varAt 1) (liftBy 2 A)) (.e (varAt 1) (liftBy 2 A)))
      (.c (isLimitOrdAt (varAt 1)) (hasPairAt (varAt 1) (varAt 0) (liftBy 2 F))))
    (allN 1 (iffF (.m (varAt 0) (varAt 1))
      (exN 2 (.c (.m (varAt 1) (varAt 4))
        (.c (hasPairAt (varAt 1) (varAt 0) (liftBy 5 F)) (.m (varAt 2) (varAt 0))))))))

/-- `F` is the rank sequence graph on the ordinal `A`: domain cleanliness,
function existence and uniqueness, zero level `∅`, successor level power set,
and limit level union. -/
def isRankSeqAt (A F : Var) : Formula :=
  .c (isOrdAt A)
    (.c (isRankSeqCleanAt A F)
      (.c (isRankSeqFuncAt A F)
        (.c (isRankSeqZeroAt F)
          (.c (isRankSeqSuccAt A F) (isRankSeqLimitAt A F)))))

theorem isRankSeqCleanAt_wellScoped {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true) :
    WellScoped d (isRankSeqCleanAt A F) = true := by
  unfold isRankSeqCleanAt
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws (bzero_ws d) (liftVar_wellScoped hF)
  · apply exN_ws (n := 2)
    apply c_ws
    · exact kpairAt_wellScoped (varAt_ws (by omega)) (varAt_ws (by omega))
        (varAt_ws (by omega))
    · exact orF_wellScoped (m_ws (varAt_ws (by omega)) (liftBy_ws (n := 3) hA))
        (e_ws (varAt_ws (by omega)) (liftBy_ws (n := 3) hA))

theorem isRankSeqFuncAt_wellScoped {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true) :
    WellScoped d (isRankSeqFuncAt A F) = true := by
  unfold isRankSeqFuncAt
  apply allF_wellScoped
  apply impF_wellScoped
  · exact orF_wellScoped (m_ws (bzero_ws d) (liftVar_wellScoped hA))
      (e_ws (bzero_ws d) (liftVar_wellScoped hA))
  · apply exN_ws (n := 1)
    apply c_ws
    · exact hasPairAt_wellScoped (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 2) hF)
    · apply allF_wellScoped
      apply impF_wellScoped
      · exact hasPairAt_wellScoped (varAt_ws (by omega)) (varAt_ws (by omega))
          (liftBy_ws (n := 3) hF)
      · exact e_ws (varAt_ws (by omega)) (varAt_ws (by omega))

theorem isRankSeqZeroAt_wellScoped {d : ℕ} {F : Var}
    (hF : WellScopedVar d F = true) :
    WellScoped d (isRankSeqZeroAt F) = true := by
  unfold isRankSeqZeroAt
  apply allN_ws (n := 2)
  apply impF_wellScoped
  · apply c_ws
    · exact zeroAt_wellScoped (varAt_ws (by omega))
    · exact hasPairAt_wellScoped (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 2) hF)
  · exact zeroAt_wellScoped (varAt_ws (by omega))

theorem isRankSeqSuccAt_wellScoped {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true) :
    WellScoped d (isRankSeqSuccAt A F) = true := by
  unfold isRankSeqSuccAt
  apply allN_ws (n := 2)
  apply impF_wellScoped
  · apply c_ws
    · exact orF_wellScoped (m_ws (varAt_ws (by omega)) (liftBy_ws (n := 2) hA))
        (e_ws (varAt_ws (by omega)) (liftBy_ws (n := 2) hA))
    · exact hasPairAt_wellScoped (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 2) hF)
  · apply allN_ws (n := 2)
    apply impF_wellScoped
    · apply c_ws
      · exact succAt_wellScoped (varAt_ws (by omega)) (varAt_ws (by omega))
      · exact hasPairAt_wellScoped (varAt_ws (by omega)) (varAt_ws (by omega))
          (liftBy_ws (n := 4) hF)
    · exact isPowersetAt_wellScoped (varAt_ws (by omega)) (varAt_ws (by omega))

theorem isRankSeqLimitAt_wellScoped {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true) :
    WellScoped d (isRankSeqLimitAt A F) = true := by
  unfold isRankSeqLimitAt
  apply allN_ws (n := 2)
  apply impF_wellScoped
  · apply c_ws
    · exact orF_wellScoped (m_ws (varAt_ws (by omega)) (liftBy_ws (n := 2) hA))
        (e_ws (varAt_ws (by omega)) (liftBy_ws (n := 2) hA))
    · apply c_ws
      · exact isLimitOrdAt_wellScoped (varAt_ws (by omega))
      · exact hasPairAt_wellScoped (varAt_ws (by omega)) (varAt_ws (by omega))
          (liftBy_ws (n := 2) hF)
  · apply allN_ws (n := 1)
    apply iffF_wellScoped
    · exact m_ws (varAt_ws (by omega)) (varAt_ws (by omega))
    · apply exN_ws (n := 2)
      apply c_ws
      · exact m_ws (varAt_ws (by omega)) (varAt_ws (by omega))
      · apply c_ws
        · exact hasPairAt_wellScoped (varAt_ws (by omega)) (varAt_ws (by omega))
            (liftBy_ws (n := 5) hF)
        · exact m_ws (varAt_ws (by omega)) (varAt_ws (by omega))

/-- `isRankSeqAt` preserves arbitrary-depth well-scopedness. -/
theorem isRankSeqAt_wellScoped {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true) :
    WellScoped d (isRankSeqAt A F) = true := by
  unfold isRankSeqAt
  apply c_ws
  · exact isOrdAt_wellScoped hA
  · apply c_ws
    · exact isRankSeqCleanAt_wellScoped hA hF
    · apply c_ws
      · exact isRankSeqFuncAt_wellScoped hA hF
      · apply c_ws
        · exact isRankSeqZeroAt_wellScoped hF
        · apply c_ws
          · exact isRankSeqSuccAt_wellScoped hA hF
          · exact isRankSeqLimitAt_wellScoped hA hF

/-- `M` is the von Neumann rank level `V_A`: there is a rank sequence graph
for `A` whose value at `A` is `M`. -/
def isVonNeumannAt (A M : Var) : Formula :=
  .q (.c (isRankSeqAt (liftVar A) (.b .z)) (hasPairAt (liftVar A) (liftVar M) (.b .z)))

/-- `isVonNeumannAt` preserves arbitrary-depth well-scopedness. -/
theorem isVonNeumannAt_wellScoped {d : ℕ} {A M : Var}
    (hA : WellScopedVar d A = true) (hM : WellScopedVar d M = true) :
    WellScoped d (isVonNeumannAt A M) = true := by
  unfold isVonNeumannAt
  apply q_ws
  apply c_ws
  · exact isRankSeqAt_wellScoped (liftVar_wellScoped hA) (bzero_ws d)
  · exact hasPairAt_wellScoped (liftVar_wellScoped hA) (liftVar_wellScoped hM)
      (bzero_ws d)

/-- `M` is the rank level `V_γ` where `γ` is the greatest limit ordinal in the
ambient rank model. -/
def isVGammaAt (M : Var) : Formula :=
  .q (.c (isMaxLimitOrdAt (.b .z)) (isVonNeumannAt (.b .z) (liftVar M)))

/-- `isVGammaAt` preserves arbitrary-depth well-scopedness. -/
theorem isVGammaAt_wellScoped {d : ℕ} {M : Var}
    (hM : WellScopedVar d M = true) :
    WellScoped d (isVGammaAt M) = true := by
  unfold isVGammaAt
  apply q_ws
  apply c_ws
  · exact isMaxLimitOrdAt_wellScoped (bzero_ws d)
  · exact isVonNeumannAt_wellScoped (bzero_ws d) (liftVar_wellScoped hM)

/-! ## Evaluation helpers and rank-model semantics -/

private theorem evalVar_bound_zero_any {M : Type u} {d : ℕ} (A y : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv A (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem evalVar_bound_one_any {M : Type u} {d : ℕ} (A x y : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 2) (.b (.s .z)) = true} :
    EvalVar (.b (.s .z)) hv A (pushEnv y (pushEnv x env)) = x := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y (pushEnv x env) (Fin.succ (0 : Fin (d + 1))) = x
  rw [pushEnv_succ, pushEnv_zero]

private theorem evalVar_proof_irrel {M : Type u} {d : ℕ} {v : Var}
    (hv hv' : WellScopedVar d v = true) (A : M) (env : Fin d → M) :
    EvalVar v hv A env = EvalVar v hv' A env := by
  cases v with
  | x => rfl
  | b i => simp only [EvalVar]

private theorem eval_allF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ : Formula} {h : WellScoped d (allF φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allF φ) h a env ↔
      ∀ y : M, Eval E φ (by simpa only [allF, WellScoped] using h) a (pushEnv y env) := by
  have hφ : WellScoped (d + 1) φ = true := by
    simpa only [allF, WellScoped] using h
  have he : (allF_wellScoped hφ : WellScoped d (allF φ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  simpa only [allF, WellScoped] using eval_allF_iff (E := E) (hφ := hφ) a env

private theorem eval_impF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (impF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (impF φ ψ) h a env ↔
      (Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [impF, WellScoped, Bool.and_eq_true] using h
        exact hb.1) a env →
       Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [impF, WellScoped, Bool.and_eq_true] using h
        exact hb.2) a env) := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    simpa only [impF, WellScoped, Bool.and_eq_true] using h
  have he : (impF_wellScoped hb.1 hb.2 : WellScoped d (impF φ ψ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_impF_iff (E := E) (hφ := hb.1) (hψ := hb.2) a env

private theorem eval_orF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (orF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (orF φ ψ) h a env ↔
      Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [orF, WellScoped, Bool.and_eq_true] using h
        exact hb.1) a env ∨
      Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [orF, WellScoped, Bool.and_eq_true] using h
        exact hb.2) a env := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    simpa only [orF, WellScoped, Bool.and_eq_true] using h
  have he : (orF_wellScoped hb.1 hb.2 : WellScoped d (orF φ ψ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_orF_iff (E := E) (hφ := hb.1) (hψ := hb.2) a env

private theorem eval_iffF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (iffF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (iffF φ ψ) h a env ↔
      (Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          have h' := h
          simp only [iffF, impF, WellScoped, Bool.and_eq_true] at h'
          exact ⟨h'.1.1, h'.1.2⟩
        exact hb.1) a env ↔
       Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          have h' := h
          simp only [iffF, impF, WellScoped, Bool.and_eq_true] at h'
          exact ⟨h'.1.1, h'.1.2⟩
        exact hb.2) a env) := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    have h' := h
    simp only [iffF, impF, WellScoped, Bool.and_eq_true] at h'
    exact ⟨h'.1.1, h'.1.2⟩
  have he : (iffF_wellScoped hb.1 hb.2 : WellScoped d (iffF φ ψ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_iffF_iff (E := E) (hφ := hb.1) (hψ := hb.2) a env

private theorem eval_m_rankMem_any {γ : Ordinal.{u}} {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (.m u v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (.m u v) h A env ↔
      (EvalVar u hu A env).val ∈ (EvalVar v hv A env).val := by
  simp only [Eval, rankMem]

private theorem eval_e_rankMem_any {γ : Ordinal.{u}} {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (.e u v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (.e u v) h A env ↔
      (EvalVar u hu A env).val = (EvalVar v hv A env).val := by
  simp only [Eval]
  rw [evalVar_proof_irrel _ hu A env, evalVar_proof_irrel _ hv A env]
  exact Subtype.ext_iff

private theorem eval_kpairAt_any {γ : Ordinal.{u}} {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    {h : WellScoped d (kpairAt p a b) = true} (x : RankModel γ)
    (env : Fin d → RankModel γ) :
    Eval rankMem (kpairAt p a b) h x env ↔
      IsKuratowskiPair (EvalVar p hp x env).val
        (EvalVar a ha x env).val (EvalVar b hb x env).val := by
  have he : h = kpairAt_wellScoped hp ha hb := Subsingleton.elim _ _
  rw [he]
  exact eval_kpairAt_rankMem_iff hp ha hb x env

private theorem eval_hasPairAt_any {γ : Ordinal.{u}} {d : ℕ} {pd e T : Var}
    (hpd : WellScopedVar d pd = true) (he : WellScopedVar d e = true)
    (hT : WellScopedVar d T = true)
    {h : WellScoped d (hasPairAt pd e T) = true} (A : RankModel γ)
    (env : Fin d → RankModel γ) :
    Eval rankMem (hasPairAt pd e T) h A env ↔
      ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val ∈
        (EvalVar T hT A env).val := by
  have heq : h = hasPairAt_wellScoped hpd he hT := Subsingleton.elim _ _
  rw [heq]
  unfold hasPairAt
  simp only [Eval, evalVar_bound_zero_any]
  constructor
  · rintro ⟨y, hk, hm⟩
    have hk' : Eval rankMem (kpairAt (.b .z) (liftVar pd) (liftVar e))
        (kpairAt_wellScoped (bzero_ws d) (liftVar_wellScoped hpd)
          (liftVar_wellScoped he)) A (pushEnv y env) := hk
    have hpair := (eval_kpairAt_any (bzero_ws d) (liftVar_wellScoped hpd)
      (liftVar_wellScoped he) (x := A) (env := pushEnv y env)).mp hk'
    rw [evalVar_liftVar_any hpd A y env, evalVar_liftVar_any he A y env,
      evalVar_bound_zero_any A y env] at hpair
    have hpair' : y.val = ZFSet.pair (EvalVar pd hpd A env).val
        (EvalVar e he A env).val := isKuratowskiPair_iff.mp hpair
    change y.val ∈ (EvalVar (liftVar T) (liftVar_wellScoped hT) A (pushEnv y env)).val at hm
    rw [evalVar_liftVar_any hT A y env] at hm
    rwa [hpair'] at hm
  · intro hmem
    have hV : (EvalVar T hT A env).val ∈ ZFSet.vonNeumann γ :=
      (EvalVar T hT A env).property
    have hmemV : ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val ∈
        ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hV hmem
    let y : RankModel γ :=
      ⟨ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val, hmemV⟩
    refine ⟨y, ?_, ?_⟩
    · apply (eval_kpairAt_any (bzero_ws d) (liftVar_wellScoped hpd)
        (liftVar_wellScoped he) (x := A) (env := pushEnv y env)).mpr
      rw [evalVar_liftVar_any hpd A y env, evalVar_liftVar_any he A y env,
        evalVar_bound_zero_any A y env]
      exact isKuratowskiPair_iff.mpr rfl
    · change y.val ∈ (EvalVar (liftVar T) (liftVar_wellScoped hT) A (pushEnv y env)).val
      rw [evalVar_liftVar_any hT A y env]
      exact hmem

private theorem eval_succAt_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {inp out : Var} (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (succAt inp out) = true} (A : M) (env : Fin d → M) :
    Eval E (succAt inp out) h A env ↔
      ∀ z : M, E z (EvalVar out ho A env) ↔
        E z (EvalVar inp hi A env) ∨ z = EvalVar inp hi A env := by
  have he : h = succAt_wellScoped hi ho := Subsingleton.elim _ _
  rw [he]
  exact eval_succAt_iff (E := E) hi ho A env

private theorem eval_succAt_rankMem_any {γ : Ordinal.{u}} {d : ℕ}
    {inp out : Var} (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (succAt inp out) = true} (A : RankModel γ)
    (env : Fin d → RankModel γ) :
    Eval rankMem (succAt inp out) h A env ↔
      (EvalVar out ho A env).val =
        (EvalVar inp hi A env).val ∪ {(EvalVar inp hi A env).val} := by
  have hbase := eval_succAt_any (E := rankMem) hi ho (h := h) A env
  constructor
  · intro hz
    apply ZFSet.ext
    intro t
    constructor
    · intro ht
      simp only [ZFSet.mem_union, ZFSet.mem_singleton]
      have htV : t ∈ ZFSet.vonNeumann γ :=
        (ZFSet.isTransitive_vonNeumann γ).subset_of_mem
          (EvalVar out ho A env).property ht
      have hzz := (hbase.mp hz) ⟨t, htV⟩
      rcases hzz.mp ht with hy | hy
      · exact Or.inl hy
      · exact Or.inr (congrArg Subtype.val hy)
    · intro ht
      simp only [ZFSet.mem_union, ZFSet.mem_singleton] at ht
      rcases ht with ht | rfl
      · have htV : t ∈ ZFSet.vonNeumann γ :=
          (ZFSet.isTransitive_vonNeumann γ).subset_of_mem
            (EvalVar inp hi A env).property ht
        exact (hbase.mp hz) ⟨t, htV⟩ |>.mpr (Or.inl ht)
      · exact (hbase.mp hz) (EvalVar inp hi A env) |>.mpr (Or.inr rfl)
  · intro heq
    apply hbase.mpr
    intro z
    simp only [rankMem]
    rw [heq]
    simp only [ZFSet.mem_union, ZFSet.mem_singleton]
    constructor
    · rintro (hz | heq')
      · exact Or.inl hz
      · exact Or.inr (Subtype.ext heq')
    · rintro (hz | heq')
      · exact Or.inl hz
      · exact Or.inr (congrArg Subtype.val heq')

/-! ### Semantics of the ordinal predicates -/

private theorem eval_isOrdAt_any {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (isOrdAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isOrdAt v) h A env ↔
      IsOrdSet (EvalVar v hv A env).val := by
  have hproof : h = isOrdAt_wellScoped hv := Subsingleton.elim _ _
  rw [hproof]
  change Eval rankMem (ordinalAt v) (ordinalAt_wellScoped hv) A env ↔
    IsOrdSet (EvalVar v hv A env).val
  rw [eval_ordinalAt_rankMem_iff (γ := δ) (d := d) (u := v) hv A env]
  exact ZFSet.isOrdinal_iff_forall_mem_isTransitive

/-- In every rank model `V_δ` (with no assumption on `δ`), the ordinal
predicate holds of an element exactly when that element is a von Neumann
ordinal. -/
theorem eval_isOrdAt_rankMem_iff {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isOrdAt v) (isOrdAt_wellScoped hv) A env ↔
      IsOrdSet (EvalVar v hv A env).val :=
  eval_isOrdAt_any hv A env

private theorem eval_isLimitOrdAt_any {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (isLimitOrdAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isLimitOrdAt v) h A env ↔
      IsOrdSet (EvalVar v hv A env).val ∧ (EvalVar v hv A env).val ≠ ∅ ∧
        ∀ y ∈ (EvalVar v hv A env).val,
          ∃ z ∈ (EvalVar v hv A env).val, y ∈ z := by
  have hproof : h = isLimitOrdAt_wellScoped hv := Subsingleton.elim _ _
  rw [hproof]
  unfold isLimitOrdAt
  simp only [Eval]
  constructor
  · rintro ⟨hOrd, hne, hU⟩
    refine ⟨(eval_isOrdAt_any hv A env).mp hOrd, ?_, ?_⟩
    · intro h0
      exact hne ((eval_zeroAt_rankMem_iff hv A env).mpr h0)
    · intro y hy
      have hyV : y ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar v hv A env).property hy
      let yr : RankModel δ := ⟨y, hyV⟩
      have hUy := (eval_allF_iff_any (E := rankMem) A env).mp hU yr
      have hImp := (eval_impF_iff_any (E := rankMem) A (pushEnv yr env)).mp hUy
      have hq := hImp (by
        simp only [Eval]
        rw [evalVar_bound_zero_any, evalVar_liftVar_any hv A yr env]
        exact hy)
      simp only [Eval] at hq
      rcases hq with ⟨z, hzx, hyz⟩
      rw [evalVar_liftVar_any (liftVar_wellScoped hv) A z (pushEnv yr env),
        evalVar_liftVar_any hv A yr env] at hzx
      rw [evalVar_bound_one_any A yr z env, evalVar_bound_zero_any A z (pushEnv yr env)] at hyz
      exact ⟨z.val, hzx, hyz⟩
  · rintro ⟨hOrd, hne, hmax⟩
    refine ⟨(eval_isOrdAt_any hv A env).mpr hOrd, ?_, ?_⟩
    · intro hz
      exact hne ((eval_zeroAt_rankMem_iff hv A env).mp hz)
    · apply (eval_allF_iff_any (E := rankMem) A env).mpr
      intro yr
      apply (eval_impF_iff_any (E := rankMem) A (pushEnv yr env)).mpr
      intro hmy
      have hy : yr.val ∈ (EvalVar v hv A env).val := by
        have h := hmy
        simp only [Eval] at h
        rwa [evalVar_bound_zero_any, evalVar_liftVar_any hv A yr env] at h
      rcases hmax yr.val hy with ⟨z, hzx, hyz⟩
      have hzV : z ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (EvalVar v hv A env).property hzx
      let zr : RankModel δ := ⟨z, hzV⟩
      refine ⟨zr, ?_⟩
      simp only [Eval]
      constructor
      · rw [evalVar_liftVar_any (liftVar_wellScoped hv) A zr (pushEnv yr env),
          evalVar_liftVar_any hv A yr env]
        exact hzx
      · rw [evalVar_bound_one_any A yr zr env, evalVar_bound_zero_any A zr (pushEnv yr env)]
        exact hyz

/-- The limit-ordinal predicate holds of an element of a rank model exactly
when that element is an ordinal whose rank is a successor limit. -/
theorem eval_isLimitOrdAt_rankMem_iff {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isLimitOrdAt v) (isLimitOrdAt_wellScoped hv) A env ↔
      IsOrdSet (EvalVar v hv A env).val ∧
        Order.IsSuccLimit (EvalVar v hv A env).val.rank := by
  rw [eval_isLimitOrdAt_any hv A env]
  constructor
  · rintro ⟨hOrd, hne, hmax⟩
    refine ⟨hOrd, ?_⟩
    have := (isLimitOrd_iff (x := (EvalVar v hv A env).val)).mpr ⟨hOrd, hne, hmax⟩
    rcases this with ⟨α, hα, hlim⟩
    rwa [hα, Ordinal.rank_toZFSet]
  · rintro ⟨hOrd, hlim⟩
    rcases isOrdSet_iff_exists_toZFSet.mp hOrd with ⟨α, hα⟩
    have hαr : α = (EvalVar v hv A env).val.rank := by rw [hα, Ordinal.rank_toZFSet]
    have hlimα : Order.IsSuccLimit α := by rwa [hαr]
    rcases (isLimitOrd_iff (x := (EvalVar v hv A env).val)).mp ⟨α, hα, hlimα⟩ with
      ⟨_, hne, hmax⟩
    exact ⟨hOrd, hne, hmax⟩

private theorem rankMem_subset_iff {δ : Ordinal.{u}} {x y : RankModel δ} :
    x.val ⊆ y.val ↔ ∀ w : RankModel δ, w.val ∈ x.val → w.val ∈ y.val := by
  constructor
  · intro h w hw
    exact h hw
  · intro h a ha
    have haV : a ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem x.property ha
    exact h ⟨a, haV⟩ ha

private theorem eval_isPowersetAt_any {δ : Ordinal.{u}} {d : ℕ} {v p : Var}
    (hv : WellScopedVar d v = true) (hp : WellScopedVar d p = true)
    {h : WellScoped d (isPowersetAt v p) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isPowersetAt v p) h A env ↔
      (EvalVar p hp A env).val = (EvalVar v hv A env).val.powerset := by
  have hproof : h = isPowersetAt_wellScoped hv hp := Subsingleton.elim _ _
  rw [hproof]
  unfold isPowersetAt
  classical
  simp only [Eval, not_exists, not_not]
  have hred : (∀ z : RankModel δ, z.val ∈ (EvalVar p hp A env).val ↔
      ∀ w : RankModel δ, w.val ∈ z.val → w.val ∈ (EvalVar v hv A env).val) ↔
      (EvalVar p hp A env).val = (EvalVar v hv A env).val.powerset := by
    constructor
    · intro h
      apply ZFSet.ext
      intro x
      constructor
      · intro hx
        have hxV : x ∈ ZFSet.vonNeumann δ :=
          (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar p hp A env).property hx
        rw [ZFSet.mem_powerset]
        exact (rankMem_subset_iff (x := ⟨x, hxV⟩) (y := EvalVar v hv A env)).mpr
          ((h ⟨x, hxV⟩).mp hx)
      · intro hx
        have hxV : x ∈ ZFSet.vonNeumann δ := by
          rw [ZFSet.mem_vonNeumann]
          exact (ZFSet.rank_mono (ZFSet.mem_powerset.mp hx)).trans_lt
            (ZFSet.mem_vonNeumann.mp (EvalVar v hv A env).property)
        exact (h ⟨x, hxV⟩).mpr
          ((rankMem_subset_iff (x := ⟨x, hxV⟩) (y := EvalVar v hv A env)).mp
            (ZFSet.mem_powerset.mp hx))
    · intro heq z
      rw [heq, ZFSet.mem_powerset, rankMem_subset_iff]
  rw [← hred]
  apply forall_congr'
  intro z
  constructor
  · intro hE
    have hiff := (eval_iffF_iff_any (E := rankMem) A (pushEnv z env)).mp hE
    constructor
    · intro hzp
      have hall := (eval_allF_iff_any (E := rankMem) A (pushEnv z env)).mp
        (hiff.mp (by
          simp only [Eval]
          rw [evalVar_bound_zero_any, evalVar_liftVar_any hp A z env]
          exact hzp))
      intro w hwz
      have hw := (eval_impF_iff_any (E := rankMem) A (pushEnv w (pushEnv z env))).mp (hall w)
      have hmv := hw (by
        simp only [Eval]
        rw [evalVar_bound_zero_any, evalVar_bound_one_any A z w env]
        exact hwz)
      have h := hmv
      simp only [Eval] at h
      rwa [evalVar_bound_zero_any, evalVar_liftVar_any (liftVar_wellScoped hv) A w (pushEnv z env),
        evalVar_liftVar_any hv A z env] at h
    · intro hsub
      have hmem := hiff.mpr (by
        apply (eval_allF_iff_any (E := rankMem) A (pushEnv z env)).mpr
        intro w
        apply (eval_impF_iff_any (E := rankMem) A (pushEnv w (pushEnv z env))).mpr
        intro hmz
        have hwz := hmz
        simp only [Eval] at hwz
        rw [evalVar_bound_zero_any, evalVar_bound_one_any A z w env] at hwz
        simp only [Eval]
        rw [evalVar_bound_zero_any, evalVar_liftVar_any (liftVar_wellScoped hv) A w (pushEnv z env),
          evalVar_liftVar_any hv A z env]
        exact hsub w hwz)
      have h := hmem
      simp only [Eval] at h
      rwa [evalVar_bound_zero_any, evalVar_liftVar_any hp A z env] at h
  · intro hR
    apply (eval_iffF_iff_any (E := rankMem) A (pushEnv z env)).mpr
    constructor
    · intro hm
      have hmem := hm
      simp only [Eval] at hmem
      rw [evalVar_bound_zero_any, evalVar_liftVar_any hp A z env] at hmem
      have hsub := hR.mp hmem
      apply (eval_allF_iff_any (E := rankMem) A (pushEnv z env)).mpr
      intro w
      apply (eval_impF_iff_any (E := rankMem) A (pushEnv w (pushEnv z env))).mpr
      intro hmz
      have hwz := hmz
      simp only [Eval] at hwz
      rw [evalVar_bound_zero_any, evalVar_bound_one_any A z w env] at hwz
      simp only [Eval]
      rw [evalVar_bound_zero_any, evalVar_liftVar_any (liftVar_wellScoped hv) A w (pushEnv z env),
        evalVar_liftVar_any hv A z env]
      exact hsub w hwz
    · intro hall
      have hall' := (eval_allF_iff_any (E := rankMem) A (pushEnv z env)).mp hall
      have hsub : ∀ w : RankModel δ, w.val ∈ z.val → w.val ∈ (EvalVar v hv A env).val := by
        intro w hwz
        have hw := (eval_impF_iff_any (E := rankMem) A (pushEnv w (pushEnv z env))).mp (hall' w)
        have hmv := hw (by
          simp only [Eval]
          rw [evalVar_bound_zero_any, evalVar_bound_one_any A z w env]
          exact hwz)
        have h := hmv
        simp only [Eval] at h
        rwa [evalVar_bound_zero_any,
          evalVar_liftVar_any (liftVar_wellScoped hv) A w (pushEnv z env),
          evalVar_liftVar_any hv A z env] at h
      have hzp := hR.mpr hsub
      simp only [Eval]
      rw [evalVar_bound_zero_any, evalVar_liftVar_any hp A z env]
      exact hzp

/-- Power-set absoluteness: in every rank model, `isPowersetAt v p` holds
exactly when the value of `p` is the power set of the value of `v`. -/
theorem eval_isPowersetAt_rankMem_iff {δ : Ordinal.{u}} {d : ℕ} {v p : Var}
    (hv : WellScopedVar d v = true) (hp : WellScopedVar d p = true)
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isPowersetAt v p) (isPowersetAt_wellScoped hv hp) A env ↔
      (EvalVar p hp A env).val = (EvalVar v hv A env).val.powerset :=
  eval_isPowersetAt_any hv hp A env

private theorem eval_isLimitOrdAt_rank_any {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (isLimitOrdAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isLimitOrdAt v) h A env ↔
      IsOrdSet (EvalVar v hv A env).val ∧
        Order.IsSuccLimit (EvalVar v hv A env).val.rank := by
  have hproof : h = isLimitOrdAt_wellScoped hv := Subsingleton.elim _ _
  rw [hproof]
  exact eval_isLimitOrdAt_rankMem_iff hv A env

private theorem eval_isMaxLimitOrdAt_any {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (isMaxLimitOrdAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isMaxLimitOrdAt v) h A env ↔
      (IsOrdSet (EvalVar v hv A env).val ∧
          Order.IsSuccLimit (EvalVar v hv A env).val.rank) ∧
        ∀ y : RankModel δ, IsOrdSet y.val → Order.IsSuccLimit y.val.rank →
          y.val ∈ (EvalVar v hv A env).val ∨ y.val = (EvalVar v hv A env).val := by
  have hproof : h = isMaxLimitOrdAt_wellScoped hv := Subsingleton.elim _ _
  rw [hproof]
  unfold isMaxLimitOrdAt
  simp only [Eval]
  constructor
  · rintro ⟨hlimv, hall⟩
    refine ⟨(eval_isLimitOrdAt_rank_any hv A env).mp hlimv, ?_⟩
    intro y hOrd hLim
    have hUy := (eval_allF_iff_any (E := rankMem) A env).mp hall y
    have hImp := (eval_impF_iff_any (E := rankMem) A (pushEnv y env)).mp hUy
    have hor := hImp ((eval_isLimitOrdAt_rank_any (bzero_ws d) A (pushEnv y env)).mpr ⟨hOrd, hLim⟩)
    rcases (eval_orF_iff_any (E := rankMem) A (pushEnv y env)).mp hor with hm | he
    · left
      have h := hm
      simp only [Eval] at h
      rwa [evalVar_bound_zero_any, evalVar_liftVar_any hv A y env] at h
    · right
      have h := he
      simp only [Eval] at h
      rw [evalVar_bound_zero_any, evalVar_liftVar_any hv A y env] at h
      exact congrArg Subtype.val h
  · rintro ⟨⟨hOrd, hLim⟩, hmax⟩
    refine ⟨(eval_isLimitOrdAt_rank_any hv A env).mpr ⟨hOrd, hLim⟩, ?_⟩
    apply (eval_allF_iff_any (E := rankMem) A env).mpr
    intro y
    apply (eval_impF_iff_any (E := rankMem) A (pushEnv y env)).mpr
    intro hy
    have hyc := (eval_isLimitOrdAt_rank_any (bzero_ws d) A (pushEnv y env)).mp hy
    apply (eval_orF_iff_any (E := rankMem) A (pushEnv y env)).mpr
    rcases hmax y hyc.1 hyc.2 with hmem | heq
    · left
      simp only [Eval]
      rw [evalVar_bound_zero_any, evalVar_liftVar_any hv A y env]
      exact hmem
    · right
      simp only [Eval]
      rw [evalVar_bound_zero_any, evalVar_liftVar_any hv A y env]
      exact Subtype.ext heq

/-- For a limit ordinal `γ` and `γ < δ ≤ γ + ω`, the greatest-limit-ordinal
predicate holds in `V_δ` exactly at `γ`. -/
theorem eval_isMaxLimitOrdAt_rankMem_iff {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) (hγδ : γ < δ) (hδ : δ ≤ γ + Ordinal.omega0)
    {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isMaxLimitOrdAt v) (isMaxLimitOrdAt_wellScoped hv) A env ↔
      (EvalVar v hv A env).val = γ.toZFSet := by
  let x : RankModel δ := EvalVar v hv A env
  change Eval rankMem (isMaxLimitOrdAt v) (isMaxLimitOrdAt_wellScoped hv) A env ↔
    x.val = γ.toZFSet
  rw [eval_isMaxLimitOrdAt_any hv A env]
  constructor
  · rintro ⟨⟨hOrd, hLim⟩, hmax⟩
    rcases isOrdSet_iff_exists_toZFSet.mp hOrd with ⟨α, hα⟩
    have hαr : α = x.val.rank := by rw [hα, Ordinal.rank_toZFSet]
    have hαLim : Order.IsSuccLimit α := by rwa [hαr]
    have hαδ : α < δ := by
      rw [hαr]
      exact ZFSet.mem_vonNeumann.mp x.property
    have hmaxα : ∀ β : Ordinal.{u}, Order.IsSuccLimit β → β < δ → β ≤ α := by
      intro β hβ hβδ
      have hyV : β.toZFSet ∈ ZFSet.vonNeumann δ := by
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact hβδ
      let yr : RankModel δ := ⟨β.toZFSet, hyV⟩
      have hβord : IsOrdSet β.toZFSet :=
        ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp (ZFSet.isOrdinal_toZFSet β)
      have hβlim : Order.IsSuccLimit β.toZFSet.rank := by
        rwa [Ordinal.rank_toZFSet]
      have h := hmax yr hβord hβlim
      rw [hα] at h
      rcases h with hmem | heq
      · exact le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp hmem)
      · exact le_of_eq (Ordinal.toZFSet_injective heq)
    have hαγ : α = γ := (maxLimitOrd_iff_eq_gamma hlim hγδ hδ).mp ⟨hαLim, hαδ, hmaxα⟩
    rw [hα, hαγ]
  · intro hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hx]
      exact ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp (ZFSet.isOrdinal_toZFSet γ)
    · rw [hx, Ordinal.rank_toZFSet]
      exact hlim
    · intro y hOrd hLim
      rcases isOrdSet_iff_exists_toZFSet.mp hOrd with ⟨α, hα⟩
      have hαr : α = y.val.rank := by rw [hα, Ordinal.rank_toZFSet]
      have hαLim : Order.IsSuccLimit α := by rwa [hαr]
      have hαδ : α < δ := by
        rw [hαr]
        exact ZFSet.mem_vonNeumann.mp y.property
      have hle : α ≤ γ := (isGreatest_limitOrd_eq_gamma hlim hγδ hδ).2 ⟨hαLim, hαδ⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · left
        rw [hx, hα]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      · right
        rw [hx, hα, heq]

private theorem boundSucc_wellScoped_inv {d : ℕ} {i : Index}
    (hv : WellScopedVar (d + 1) (.b (.s i)) = true) :
    WellScopedVar d (.b i) = true := by
  have h : Index.toNat i + 1 < d + 1 := by
    simpa [WellScopedVar, Index.toNat, decide_eq_true_eq] using hv
  simp only [WellScopedVar, decide_eq_true_eq]
  omega

private theorem pushEnv_fin_succ' {M : Type u} {d : ℕ} (y : M) (env : Fin d → M)
    (i : ℕ) (hi : i + 1 < d + 1) :
    pushEnv y env ⟨i + 1, hi⟩ = env ⟨i, Nat.lt_of_succ_lt_succ hi⟩ := by
  simp only [pushEnv]
  exact Fin.cases_succ' hi

private theorem evalVar_bound_succ_any {M : Type u} {d : ℕ} (a y : M)
    (env : Fin d → M) (i : Index)
    {hv : WellScopedVar (d + 1) (.b (.s i)) = true} :
    EvalVar (.b (.s i)) hv a (pushEnv y env) =
      EvalVar (.b i) (boundSucc_wellScoped_inv hv) a env := by
  simp only [EvalVar, Index.toNat]
  have hi : Index.toNat i + 1 < d + 1 := by
    simpa [WellScopedVar, Index.toNat, decide_eq_true_eq] using hv
  exact pushEnv_fin_succ' y env (Index.toNat i) hi

private def SeqClean (A F : ZFSet.{u}) : Prop :=
  ∀ p ∈ F, ∃ k v, (k ∈ A ∨ k = A) ∧ p = ZFSet.pair k v

private theorem mem_vonNeumann_fst_of_pair_mem {δ : Ordinal.{u}} {k v : ZFSet.{u}}
    {F : ZFSet.{u}} (hF : F ∈ ZFSet.vonNeumann δ) (hp : ZFSet.pair k v ∈ F) :
    k ∈ ZFSet.vonNeumann δ := by
  have hpairV : ZFSet.pair k v ∈ ZFSet.vonNeumann δ :=
    (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hF hp
  have hsetV : ({k, v} : ZFSet.{u}) ∈ ZFSet.vonNeumann δ := by
    apply (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpairV
    rw [ZFSet.pair]
    exact ZFSet.mem_pair.mpr (Or.inr rfl)
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hsetV
    (ZFSet.mem_pair.mpr (Or.inl rfl))

private theorem mem_vonNeumann_snd_of_pair_mem {δ : Ordinal.{u}} {k v : ZFSet.{u}}
    {F : ZFSet.{u}} (hF : F ∈ ZFSet.vonNeumann δ) (hp : ZFSet.pair k v ∈ F) :
    v ∈ ZFSet.vonNeumann δ := by
  have hpairV : ZFSet.pair k v ∈ ZFSet.vonNeumann δ :=
    (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hF hp
  have hsetV : ({k, v} : ZFSet.{u}) ∈ ZFSet.vonNeumann δ := by
    apply (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpairV
    rw [ZFSet.pair]
    exact ZFSet.mem_pair.mpr (Or.inr rfl)
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hsetV
    (ZFSet.mem_pair.mpr (Or.inr rfl))

private theorem eval_isRankSeqCleanAt_any {δ : Ordinal.{u}} {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true)
    {h : WellScoped d (isRankSeqCleanAt A F) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isRankSeqCleanAt A F) h A0 env ↔
      SeqClean (EvalVar A hA A0 env).val (EvalVar F hF A0 env).val := by
  have hproof : h = isRankSeqCleanAt_wellScoped hA hF := Subsingleton.elim _ _
  rw [hproof]
  unfold isRankSeqCleanAt
  constructor
  · intro hE p hp
    have hpV : p ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar F hF A0 env).property hp
    let pr : RankModel δ := ⟨p, hpV⟩
    have h1 := (eval_allF_iff_any (E := rankMem) A0 env).mp hE pr
    have h2 := (eval_impF_iff_any (E := rankMem) A0 (pushEnv pr env)).mp h1
    have h3 := h2 (by
      simp only [Eval]
      rw [evalVar_bound_zero_any, evalVar_liftVar_any hF A0 pr env]
      exact hp)
    have h4 := h3
    simp only [exN, Eval] at h4
    rcases h4 with ⟨k, v, hpair, hor⟩
    let E : Fin (d + 3) → RankModel δ := pushEnv v (pushEnv k (pushEnv pr env))
    have hk := (eval_kpairAt_any (d := d + 3) (p := varAt 2) (a := varAt 1)
      (b := varAt 0) (varAt_ws (by omega)) (varAt_ws (by omega)) (varAt_ws (by omega))
      (x := A0) (env := E)).mp hpair
    simp only [E, varAt, ofNatIdx, evalVar_bound_succ_any,
      evalVar_bound_zero_any] at hk
    have hpv : p = ZFSet.pair k.val v.val := by
      simpa only [pr] using isKuratowskiPair_iff.mp hk
    rcases (eval_orF_iff_any (E := rankMem) A0 E).mp hor with hm | he
    · refine ⟨k.val, v.val, Or.inl ?_, hpv⟩
      have h := hm
      simp only [Eval] at h
      simp only [E, varAt, ofNatIdx, evalVar_bound_succ_any,
        evalVar_bound_zero_any, liftBy] at h
      rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hA)) A0 v
          (pushEnv k (pushEnv pr env)),
        evalVar_liftVar_any (liftVar_wellScoped hA) A0 k (pushEnv pr env),
        evalVar_liftVar_any hA A0 pr env] at h
      exact h
    · refine ⟨k.val, v.val, Or.inr ?_, hpv⟩
      have h := he
      simp only [Eval] at h
      simp only [E, varAt, ofNatIdx, evalVar_bound_succ_any,
        evalVar_bound_zero_any, liftBy] at h
      rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hA)) A0 v
          (pushEnv k (pushEnv pr env)),
        evalVar_liftVar_any (liftVar_wellScoped hA) A0 k (pushEnv pr env),
        evalVar_liftVar_any hA A0 pr env] at h
      exact congrArg Subtype.val h
  · intro hclean
    apply (eval_allF_iff_any (E := rankMem) A0 env).mpr
    intro pr
    apply (eval_impF_iff_any (E := rankMem) A0 (pushEnv pr env)).mpr
    intro hmem
    have hp : pr.val ∈ (EvalVar F hF A0 env).val := by
      have h := hmem
      simp only [Eval] at h
      rwa [evalVar_bound_zero_any, evalVar_liftVar_any hF A0 pr env] at h
    rcases hclean pr.val hp with ⟨k, v, hkA, hpv⟩
    have hFv : (EvalVar F hF A0 env).val ∈ ZFSet.vonNeumann δ :=
      (EvalVar F hF A0 env).property
    have hpairV : ZFSet.pair k v ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hFv (hpv ▸ hp)
    let kr : RankModel δ := ⟨k, mem_vonNeumann_fst_of_pair_mem hFv (hpv ▸ hp)⟩
    let vr : RankModel δ := ⟨v, mem_vonNeumann_snd_of_pair_mem hFv (hpv ▸ hp)⟩
    unfold exN
    refine ⟨kr, ?_⟩
    refine ⟨vr, ?_⟩
    let E3 : Fin (d + 3) → RankModel δ := pushEnv vr (pushEnv kr (pushEnv pr env))
    constructor
    · apply (eval_kpairAt_any (d := d + 3) (p := varAt 2) (a := varAt 1)
        (b := varAt 0) (varAt_ws (by omega)) (varAt_ws (by omega)) (varAt_ws (by omega))
        (x := A0) (env := E3)).mpr
      simp only [E3, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any]
      rw [hpv]
      exact isKuratowskiPair_iff.mpr rfl
    · apply (eval_orF_iff_any (E := rankMem) A0 E3).mpr
      rcases hkA with hkIn | hkEq
      · left
        simp only [Eval]
        simp only [E3, varAt, ofNatIdx, evalVar_bound_succ_any,
          evalVar_bound_zero_any, liftBy]
        rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hA)) A0 vr
            (pushEnv kr (pushEnv pr env)),
          evalVar_liftVar_any (liftVar_wellScoped hA) A0 kr (pushEnv pr env),
          evalVar_liftVar_any hA A0 pr env]
        exact hkIn
      · right
        simp only [Eval]
        simp only [E3, varAt, ofNatIdx, evalVar_bound_succ_any,
          evalVar_bound_zero_any, liftBy]
        rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hA)) A0 vr
            (pushEnv kr (pushEnv pr env)),
          evalVar_liftVar_any (liftVar_wellScoped hA) A0 kr (pushEnv pr env),
          evalVar_liftVar_any hA A0 pr env]
        exact Subtype.ext hkEq

private def SeqZero (F : ZFSet.{u}) : Prop :=
  ∀ k v, k = ∅ → ZFSet.pair k v ∈ F → v = ∅

private theorem eval_isRankSeqZeroAt_any {δ : Ordinal.{u}} {d : ℕ} {F : Var}
    (hF : WellScopedVar d F = true)
    {h : WellScoped d (isRankSeqZeroAt F) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isRankSeqZeroAt F) h A0 env ↔
      SeqZero (EvalVar F hF A0 env).val := by
  have hproof : h = isRankSeqZeroAt_wellScoped hF := Subsingleton.elim _ _
  rw [hproof]
  unfold isRankSeqZeroAt
  simp only [allN]
  constructor
  · intro hE k v hk hp
    have hFv : (EvalVar F hF A0 env).val ∈ ZFSet.vonNeumann δ :=
      (EvalVar F hF A0 env).property
    let kr : RankModel δ := ⟨k, mem_vonNeumann_fst_of_pair_mem hFv hp⟩
    let vr : RankModel δ := ⟨v, mem_vonNeumann_snd_of_pair_mem hFv hp⟩
    have h1 := (eval_allF_iff_any (E := rankMem) A0 env).mp hE kr
    have h2 := (eval_allF_iff_any (E := rankMem) A0 (pushEnv kr env)).mp h1 vr
    have h3 := (eval_impF_iff_any (E := rankMem) A0 (pushEnv vr (pushEnv kr env))).mp h2
    have hcon := h3 (by
      refine ⟨?_, ?_⟩
      · apply (eval_zeroAt_rankMem_iff (hv := varAt_ws (by omega)) (a := A0)
          (env := pushEnv vr (pushEnv kr env))).mpr
        simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any]
        exact hk
      · apply (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
          (liftBy_ws (n := 2) hF) (A := A0) (env := pushEnv vr (pushEnv kr env))).mpr
        simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy]
        rw [evalVar_liftVar_any (liftVar_wellScoped hF) A0 vr (pushEnv kr env),
          evalVar_liftVar_any hF A0 kr env]
        exact hp)
    have hz' := (eval_zeroAt_rankMem_iff (hv := varAt_ws (by omega)) (a := A0)
      (env := pushEnv vr (pushEnv kr env))).mp hcon
    simpa only [varAt, ofNatIdx, evalVar_bound_zero_any] using hz'
  · intro hzero
    apply (eval_allF_iff_any (E := rankMem) A0 env).mpr
    intro k
    apply (eval_allF_iff_any (E := rankMem) A0 (pushEnv k env)).mpr
    intro v
    apply (eval_impF_iff_any (E := rankMem) A0 (pushEnv v (pushEnv k env))).mpr
    intro hcon
    have hcon' := hcon
    simp only [Eval] at hcon'
    rcases hcon' with ⟨hz, hpE⟩
    have hk : k.val = ∅ := by
      have h := (eval_zeroAt_rankMem_iff (hv := varAt_ws (by omega)) (a := A0)
        (env := pushEnv v (pushEnv k env))).mp hz
      simpa only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any] using h
    have hp : ZFSet.pair k.val v.val ∈ (EvalVar F hF A0 env).val := by
      have h := (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 2) hF) (A := A0) (env := pushEnv v (pushEnv k env))).mp hpE
      simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy] at h
      rw [evalVar_liftVar_any (liftVar_wellScoped hF) A0 v (pushEnv k env),
        evalVar_liftVar_any hF A0 k env] at h
      exact h
    have hv := hzero k.val v.val hk hp
    apply (eval_zeroAt_rankMem_iff (hv := varAt_ws (by omega)) (a := A0)
      (env := pushEnv v (pushEnv k env))).mpr
    simpa only [varAt, ofNatIdx, evalVar_bound_zero_any] using hv

private def SeqFunc (A F : ZFSet.{u}) : Prop :=
  ∀ k, (k ∈ A ∨ k = A) → ∃ v, ZFSet.pair k v ∈ F ∧
    ∀ v', ZFSet.pair k v' ∈ F → v' = v

private theorem eval_isRankSeqFuncAt_any {δ : Ordinal.{u}} {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true)
    {h : WellScoped d (isRankSeqFuncAt A F) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isRankSeqFuncAt A F) h A0 env ↔
      SeqFunc (EvalVar A hA A0 env).val (EvalVar F hF A0 env).val := by
  have hproof : h = isRankSeqFuncAt_wellScoped hA hF := Subsingleton.elim _ _
  rw [hproof]
  unfold isRankSeqFuncAt
  constructor
  · intro hE k hkD
    have hkV : k ∈ ZFSet.vonNeumann δ := by
      rcases hkD with hkIn | hkEq
      · exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar A hA A0 env).property hkIn
      · rw [hkEq]
        exact (EvalVar A hA A0 env).property
    let kr : RankModel δ := ⟨k, hkV⟩
    have h1 := (eval_allF_iff_any (E := rankMem) A0 env).mp hE kr
    have h2 := (eval_impF_iff_any (E := rankMem) A0 (pushEnv kr env)).mp h1
    have hkD' : kr.val ∈ (EvalVar A hA A0 env).val ∨ kr.val = (EvalVar A hA A0 env).val := hkD
    have h3 := h2 (by
      apply (eval_orF_iff_any (E := rankMem) A0 (pushEnv kr env)).mpr
      rcases hkD' with hkIn | hkEq
      · left
        simp only [Eval]
        rw [evalVar_bound_zero_any, evalVar_liftVar_any hA A0 kr env]
        exact hkIn
      · right
        simp only [Eval]
        rw [evalVar_bound_zero_any, evalVar_liftVar_any hA A0 kr env]
        exact Subtype.ext hkEq)
    have h4 := h3
    simp only [exN, Eval] at h4
    rcases h4 with ⟨v, hpE, huniq⟩
    have hp : ZFSet.pair k v.val ∈ (EvalVar F hF A0 env).val := by
      have h := (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 2) hF) (A := A0) (env := pushEnv v (pushEnv kr env))).mp hpE
      simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy] at h
      rw [evalVar_liftVar_any (liftVar_wellScoped hF) A0 v (pushEnv kr env),
        evalVar_liftVar_any hF A0 kr env] at h
      exact h
    refine ⟨v.val, hp, ?_⟩
    intro v' hv'
    have hv'V : v' ∈ ZFSet.vonNeumann δ :=
      mem_vonNeumann_snd_of_pair_mem (EvalVar F hF A0 env).property hv'
    let vr' : RankModel δ := ⟨v', hv'V⟩
    have hU := (eval_allF_iff_any (E := rankMem) A0 (pushEnv v (pushEnv kr env))).mp huniq vr'
    have hImp := (eval_impF_iff_any (E := rankMem) A0
      (pushEnv vr' (pushEnv v (pushEnv kr env)))).mp hU
    have he := hImp (by
      apply (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 3) hF) (A := A0)
        (env := pushEnv vr' (pushEnv v (pushEnv kr env)))).mpr
      simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy]
      rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hF)) A0 vr'
          (pushEnv v (pushEnv kr env)),
        evalVar_liftVar_any (liftVar_wellScoped hF) A0 v (pushEnv kr env),
        evalVar_liftVar_any hF A0 kr env]
      exact hv')
    have h := he
    simp only [Eval] at h
    simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any] at h
    exact congrArg Subtype.val h
  · intro hfunc
    apply (eval_allF_iff_any (E := rankMem) A0 env).mpr
    intro k
    apply (eval_impF_iff_any (E := rankMem) A0 (pushEnv k env)).mpr
    intro hor
    have hkD : k.val ∈ (EvalVar A hA A0 env).val ∨ k.val = (EvalVar A hA A0 env).val := by
      rcases (eval_orF_iff_any (E := rankMem) A0 (pushEnv k env)).mp hor with hm | he
      · left
        have h := hm
        simp only [Eval] at h
        rwa [evalVar_bound_zero_any, evalVar_liftVar_any hA A0 k env] at h
      · right
        have h := he
        simp only [Eval] at h
        rw [evalVar_bound_zero_any, evalVar_liftVar_any hA A0 k env] at h
        exact congrArg Subtype.val h
    rcases hfunc k.val hkD with ⟨v, hp, huniq⟩
    have hvV : v ∈ ZFSet.vonNeumann δ :=
      mem_vonNeumann_snd_of_pair_mem (EvalVar F hF A0 env).property hp
    let vr : RankModel δ := ⟨v, hvV⟩
    unfold exN
    refine ⟨vr, ?_⟩
    constructor
    · apply (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 2) hF) (A := A0) (env := pushEnv vr (pushEnv k env))).mpr
      simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy]
      rw [evalVar_liftVar_any (liftVar_wellScoped hF) A0 vr (pushEnv k env),
        evalVar_liftVar_any hF A0 k env]
      exact hp
    · apply (eval_allF_iff_any (E := rankMem) A0 (pushEnv vr (pushEnv k env))).mpr
      intro v'
      apply (eval_impF_iff_any (E := rankMem) A0
        (pushEnv v' (pushEnv vr (pushEnv k env)))).mpr
      intro hpE'
      have hp' : ZFSet.pair k.val v'.val ∈ (EvalVar F hF A0 env).val := by
        have h := (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
          (liftBy_ws (n := 3) hF) (A := A0)
          (env := pushEnv v' (pushEnv vr (pushEnv k env)))).mp hpE'
        simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy] at h
        rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hF)) A0 v'
            (pushEnv vr (pushEnv k env)),
          evalVar_liftVar_any (liftVar_wellScoped hF) A0 vr (pushEnv k env),
          evalVar_liftVar_any hF A0 k env] at h
        exact h
      have hv' := huniq v'.val hp'
      simp only [Eval]
      simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any]
      exact Subtype.ext hv'

private def SeqSucc (A F : ZFSet.{u}) : Prop :=
  ∀ j u, (j ∈ A ∨ j = A) → ZFSet.pair j u ∈ F →
    ∀ k v, k = insert j j → ZFSet.pair k v ∈ F → v = u.powerset

private theorem eval_isRankSeqSuccAt_any {δ : Ordinal.{u}} {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true)
    {h : WellScoped d (isRankSeqSuccAt A F) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isRankSeqSuccAt A F) h A0 env ↔
      SeqSucc (EvalVar A hA A0 env).val (EvalVar F hF A0 env).val := by
  have hproof : h = isRankSeqSuccAt_wellScoped hA hF := Subsingleton.elim _ _
  rw [hproof]
  unfold isRankSeqSuccAt
  simp only [allN]
  constructor
  · intro hE j u hju hpju k v hk hpkv
    have hFv : (EvalVar F hF A0 env).val ∈ ZFSet.vonNeumann δ :=
      (EvalVar F hF A0 env).property
    let jr : RankModel δ := ⟨j, mem_vonNeumann_fst_of_pair_mem hFv hpju⟩
    let ur : RankModel δ := ⟨u, mem_vonNeumann_snd_of_pair_mem hFv hpju⟩
    have h1 := (eval_allF_iff_any (E := rankMem) A0 env).mp hE jr
    have h2 := (eval_allF_iff_any (E := rankMem) A0 (pushEnv jr env)).mp h1 ur
    have h3 := (eval_impF_iff_any (E := rankMem) A0 (pushEnv ur (pushEnv jr env))).mp h2
    have h4 := h3 (by
      refine ⟨?_, ?_⟩
      · apply (eval_orF_iff_any (E := rankMem) A0 (pushEnv ur (pushEnv jr env))).mpr
        rcases hju with hin | heq
        · left
          simp only [Eval]
          simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy]
          rw [evalVar_liftVar_any (liftVar_wellScoped hA) A0 ur (pushEnv jr env),
            evalVar_liftVar_any hA A0 jr env]
          exact hin
        · right
          simp only [Eval]
          simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy]
          rw [evalVar_liftVar_any (liftVar_wellScoped hA) A0 ur (pushEnv jr env),
            evalVar_liftVar_any hA A0 jr env]
          exact Subtype.ext heq
      · apply (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
          (liftBy_ws (n := 2) hF) (A := A0) (env := pushEnv ur (pushEnv jr env))).mpr
        simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy]
        rw [evalVar_liftVar_any (liftVar_wellScoped hF) A0 ur (pushEnv jr env),
          evalVar_liftVar_any hF A0 jr env]
        exact hpju)
    let kr : RankModel δ := ⟨k, mem_vonNeumann_fst_of_pair_mem hFv hpkv⟩
    let vr : RankModel δ := ⟨v, mem_vonNeumann_snd_of_pair_mem hFv hpkv⟩
    have h5 := (eval_allF_iff_any (E := rankMem) A0 (pushEnv ur (pushEnv jr env))).mp h4 kr
    have h6 := (eval_allF_iff_any (E := rankMem) A0
      (pushEnv kr (pushEnv ur (pushEnv jr env)))).mp h5 vr
    have h7 := (eval_impF_iff_any (E := rankMem) A0
      (pushEnv vr (pushEnv kr (pushEnv ur (pushEnv jr env))))).mp h6
    let E4 : Fin (d + 4) → RankModel δ :=
      pushEnv vr (pushEnv kr (pushEnv ur (pushEnv jr env)))
    have hk' : kr.val = jr.val ∪ {jr.val} := by
      have hk0 : kr.val = insert j j := hk
      rw [hk0, ZFSet.insert_eq]
      apply ZFSet.ext
      intro x
      simp only [ZFSet.mem_union, ZFSet.mem_singleton]
      tauto
    have hk'' : (EvalVar (varAt 1) (varAt_ws (by omega)) A0 E4).val =
        (EvalVar (varAt 3) (varAt_ws (by omega)) A0 E4).val ∪
          {(EvalVar (varAt 3) (varAt_ws (by omega)) A0 E4).val} := by
      simp only [E4, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any]
      exact hk'
    have h8 := h7 (by
      refine ⟨?_, ?_⟩
      · exact (eval_succAt_rankMem_any (varAt_ws (by omega)) (varAt_ws (by omega))
          A0 E4).mpr hk''
      · apply (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
          (liftBy_ws (n := 4) hF) (A := A0) (env := E4)).mpr
        simp only [varAt, ofNatIdx, liftBy]
        rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF)))
            A0 vr (pushEnv kr (pushEnv ur (pushEnv jr env))),
          evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hF)) A0 kr
            (pushEnv ur (pushEnv jr env)),
          evalVar_liftVar_any (liftVar_wellScoped hF) A0 ur (pushEnv jr env),
          evalVar_liftVar_any hF A0 jr env]
        exact hpkv)
    have hpows := (eval_isPowersetAt_rankMem_iff (varAt_ws (by omega)) (varAt_ws (by omega))
      A0 E4).mp h8
    simp only [E4, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any] at hpows
    exact hpows
  · intro hsucc
    apply (eval_allF_iff_any (E := rankMem) A0 env).mpr
    intro j
    apply (eval_allF_iff_any (E := rankMem) A0 (pushEnv j env)).mpr
    intro u
    apply (eval_impF_iff_any (E := rankMem) A0 (pushEnv u (pushEnv j env))).mpr
    intro hant
    have hant' := hant
    simp only [Eval] at hant'
    rcases hant' with ⟨hor, hpE⟩
    have hju : j.val ∈ (EvalVar A hA A0 env).val ∨
        j.val = (EvalVar A hA A0 env).val := by
      rcases (eval_orF_iff_any (E := rankMem) A0 (pushEnv u (pushEnv j env))).mp hor with hm | he
      · left
        have h := hm
        simp only [Eval] at h
        simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy] at h
        rw [evalVar_liftVar_any (liftVar_wellScoped hA) A0 u (pushEnv j env),
          evalVar_liftVar_any hA A0 j env] at h
        exact h
      · right
        have h := he
        simp only [Eval] at h
        simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy] at h
        rw [evalVar_liftVar_any (liftVar_wellScoped hA) A0 u (pushEnv j env),
          evalVar_liftVar_any hA A0 j env] at h
        exact congrArg Subtype.val h
    have hpju : ZFSet.pair j.val u.val ∈ (EvalVar F hF A0 env).val := by
      have h := (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 2) hF) (A := A0) (env := pushEnv u (pushEnv j env))).mp hpE
      simp only [varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy] at h
      rw [evalVar_liftVar_any (liftVar_wellScoped hF) A0 u (pushEnv j env),
        evalVar_liftVar_any hF A0 j env] at h
      exact h
    apply (eval_allF_iff_any (E := rankMem) A0 (pushEnv u (pushEnv j env))).mpr
    intro k
    apply (eval_allF_iff_any (E := rankMem) A0
      (pushEnv k (pushEnv u (pushEnv j env)))).mpr
    intro v
    apply (eval_impF_iff_any (E := rankMem) A0
      (pushEnv v (pushEnv k (pushEnv u (pushEnv j env))))).mpr
    intro hant2
    have hant2' := hant2
    simp only [Eval] at hant2'
    rcases hant2' with ⟨hsuccE, hpE2⟩
    let E4 : Fin (d + 4) → RankModel δ :=
      pushEnv v (pushEnv k (pushEnv u (pushEnv j env)))
    have hsucc' := (eval_succAt_rankMem_any (varAt_ws (by omega)) (varAt_ws (by omega))
      A0 E4).mp hsuccE
    simp only [E4, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any] at hsucc'
    have hk : k.val = insert j.val j.val := by
      rw [hsucc', ZFSet.insert_eq]
      apply ZFSet.ext
      intro x
      simp only [ZFSet.mem_union, ZFSet.mem_singleton]
      tauto
    have hpkv : ZFSet.pair k.val v.val ∈ (EvalVar F hF A0 env).val := by
      have h := (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 4) hF) (A := A0) (env := E4)).mp hpE2
      simp only [varAt, ofNatIdx, liftBy] at h
      rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF)))
          A0 v (pushEnv k (pushEnv u (pushEnv j env))),
        evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hF)) A0 k
          (pushEnv u (pushEnv j env)),
        evalVar_liftVar_any (liftVar_wellScoped hF) A0 u (pushEnv j env),
        evalVar_liftVar_any hF A0 j env] at h
      exact h
    have hv := hsucc j.val u.val hju hpju k.val v.val hk hpkv
    apply (eval_isPowersetAt_rankMem_iff (varAt_ws (by omega)) (varAt_ws (by omega))
      A0 E4).mpr
    simp only [varAt, ofNatIdx]
    exact hv

private def SeqLimit (A F : ZFSet.{u}) : Prop :=
  ∀ k v, (k ∈ A ∨ k = A) → IsLimitOrdSet k → ZFSet.pair k v ∈ F →
    ∀ x, x ∈ v ↔ ∃ j ∈ k, ∃ u, ZFSet.pair j u ∈ F ∧ x ∈ u

private theorem isLimitOrdSet_of_rank {x : ZFSet.{u}} (hOrd : IsOrdSet x)
    (hlim : Order.IsSuccLimit x.rank) : IsLimitOrdSet x := by
  have hx : x = x.rank.toZFSet := by
    rcases isOrdSet_iff_exists_toZFSet.mp hOrd with ⟨α, hα⟩
    rw [hα, Ordinal.rank_toZFSet]
  exact (isLimitOrd_iff (x := x)).mp ⟨x.rank, hx, hlim⟩

private theorem mem_pair_k_eq_sc {δ : Ordinal.{u}} {k v : ZFSet.{u}}
    {F : ZFSet.{u}} (hF : F ∈ ZFSet.vonNeumann δ) (hp : ZFSet.pair k v ∈ F) :
    k ∈ ZFSet.vonNeumann δ :=
  mem_vonNeumann_fst_of_pair_mem hF hp

private theorem eval_isRankSeqLimitAt_forward {δ : Ordinal.{u}} {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true)
    {h : WellScoped d (isRankSeqLimitAt A F) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hE : Eval rankMem (isRankSeqLimitAt A F) h A0 env) :
    SeqLimit (EvalVar A hA A0 env).val (EvalVar F hF A0 env).val := by
  have hproof : h = isRankSeqLimitAt_wellScoped hA hF := Subsingleton.elim _ _
  rw [hproof] at hE
  unfold isRankSeqLimitAt at hE
  simp only [allN] at hE
  intro k v hkD hkLim hpkv x
  have hFv : (EvalVar F hF A0 env).val ∈ ZFSet.vonNeumann δ :=
    (EvalVar F hF A0 env).property
  let kr : RankModel δ := ⟨k, mem_vonNeumann_fst_of_pair_mem hFv hpkv⟩
  let vr : RankModel δ := ⟨v, mem_vonNeumann_snd_of_pair_mem hFv hpkv⟩
  let E2 : Fin (d + 2) → RankModel δ := pushEnv vr (pushEnv kr env)
  have hkLim' : IsOrdSet k ∧ Order.IsSuccLimit k.rank := by
    refine ⟨hkLim.1, ?_⟩
    rcases (isLimitOrd_iff (x := k)).mpr hkLim with ⟨α, hα, hlimα⟩
    rw [hα, Ordinal.rank_toZFSet]
    exact hlimα
  have h1 := (eval_allF_iff_any (E := rankMem) A0 env).mp hE kr
  have h2 := (eval_allF_iff_any (E := rankMem) A0 (pushEnv kr env)).mp h1 vr
  have h3 := (eval_impF_iff_any (E := rankMem) A0 E2).mp h2
  have h4 := h3 (by
    refine ⟨?_, ?_, ?_⟩
    · apply (eval_orF_iff_any (E := rankMem) A0 E2).mpr
      rcases hkD with hin | heq
      · left
        simp only [Eval]
        simp only [E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy]
        rw [evalVar_liftVar_any (liftVar_wellScoped hA) A0 vr (pushEnv kr env),
          evalVar_liftVar_any hA A0 kr env]
        exact hin
      · right
        simp only [Eval]
        simp only [E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy]
        rw [evalVar_liftVar_any (liftVar_wellScoped hA) A0 vr (pushEnv kr env),
          evalVar_liftVar_any hA A0 kr env]
        exact Subtype.ext heq
    · apply (eval_isLimitOrdAt_rank_any (varAt_ws (by omega)) A0 E2).mpr
      simp only [E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any]
      exact hkLim'
    · apply (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 2) hF) (A := A0) (env := E2)).mpr
      simp only [E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy]
      rw [evalVar_liftVar_any (liftVar_wellScoped hF) A0 vr (pushEnv kr env),
        evalVar_liftVar_any hF A0 kr env]
      exact hpkv)
  constructor
  · intro hxv
    have hxV : x ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem vr.property hxv
    let xr : RankModel δ := ⟨x, hxV⟩
    let E3 : Fin (d + 3) → RankModel δ := pushEnv xr E2
    have h6 := (eval_allF_iff_any (E := rankMem) A0 E2).mp h4 xr
    have hiff := (eval_iffF_iff_any (E := rankMem) A0 E3).mp h6
    have hex := hiff.mp (by
      simp only [Eval]
      simp only [E3, E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any]
      exact hxv)
    have h7 := hex
    simp only [exN, Eval] at h7
    rcases h7 with ⟨jr, ur, hjkE, hpjuE, hxuE⟩
    let E5 : Fin (d + 5) → RankModel δ := pushEnv ur (pushEnv jr E3)
    have hjk : jr.val ∈ k := by
      have h := hjkE
      simp only [E3, E2, varAt, ofNatIdx] at h
      exact h
    have hxu : x ∈ ur.val := by
      have h := hxuE
      simp only [E3, E2, varAt, ofNatIdx] at h
      exact h
    have hpju : ZFSet.pair jr.val ur.val ∈ (EvalVar F hF A0 env).val := by
      have h := (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 5) hF) (A := A0) (env := E5)).mp hpjuE
      simp only [E5, E3, E2, varAt, ofNatIdx, evalVar_bound_succ_any,
        evalVar_bound_zero_any, liftBy] at h
      rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped hF)))) A0 ur
          (pushEnv jr (pushEnv xr (pushEnv vr (pushEnv kr env)))),
        evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped hF))) A0 jr
          (pushEnv xr (pushEnv vr (pushEnv kr env))),
        evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hF)) A0 xr
          (pushEnv vr (pushEnv kr env)),
        evalVar_liftVar_any (liftVar_wellScoped hF) A0 vr (pushEnv kr env),
        evalVar_liftVar_any hF A0 kr env] at h
      exact h
    exact ⟨jr.val, hjk, ur.val, hpju, hxu⟩
  · intro hex
    have hxV : x ∈ ZFSet.vonNeumann δ := by
      rcases hex with ⟨j, hjk, u, hpju, hxu⟩
      have huV : u ∈ ZFSet.vonNeumann δ :=
        mem_vonNeumann_snd_of_pair_mem hFv hpju
      exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem huV hxu
    let xr : RankModel δ := ⟨x, hxV⟩
    let E3 : Fin (d + 3) → RankModel δ := pushEnv xr E2
    rcases hex with ⟨j, hjk, u, hpju, hxu⟩
    have hkV : k ∈ ZFSet.vonNeumann δ := kr.property
    have hjV : j ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hkV hjk
    have huV : u ∈ ZFSet.vonNeumann δ :=
      mem_vonNeumann_snd_of_pair_mem hFv hpju
    let jr : RankModel δ := ⟨j, hjV⟩
    let ur : RankModel δ := ⟨u, huV⟩
    let E5 : Fin (d + 5) → RankModel δ := pushEnv ur (pushEnv jr E3)
    have h6 := (eval_allF_iff_any (E := rankMem) A0 E2).mp h4 xr
    have hiff := (eval_iffF_iff_any (E := rankMem) A0 E3).mp h6
    apply hiff.mpr
    unfold exN
    refine ⟨jr, ?_⟩
    refine ⟨ur, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [E3, E2, varAt, ofNatIdx]
      exact hjk
    · apply (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 5) hF) (A := A0) (env := E5)).mpr
      simp only [E5, E3, E2, varAt, ofNatIdx, evalVar_bound_succ_any,
        evalVar_bound_zero_any, liftBy]
      rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped hF)))) A0 ur
          (pushEnv jr (pushEnv xr (pushEnv vr (pushEnv kr env)))),
        evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped hF))) A0 jr
          (pushEnv xr (pushEnv vr (pushEnv kr env))),
        evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hF)) A0 xr
          (pushEnv vr (pushEnv kr env)),
        evalVar_liftVar_any (liftVar_wellScoped hF) A0 vr (pushEnv kr env),
        evalVar_liftVar_any hF A0 kr env]
      exact hpju
    · simp only [E3, E2, varAt, ofNatIdx]
      exact hxu

private theorem eval_isRankSeqLimitAt_any {δ : Ordinal.{u}} {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true)
    {h : WellScoped d (isRankSeqLimitAt A F) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isRankSeqLimitAt A F) h A0 env ↔
      SeqLimit (EvalVar A hA A0 env).val (EvalVar F hF A0 env).val := by
  have hproof : h = isRankSeqLimitAt_wellScoped hA hF := Subsingleton.elim _ _
  rw [hproof]
  unfold isRankSeqLimitAt
  simp only [allN]
  constructor
  · intro hE
    exact eval_isRankSeqLimitAt_forward hA hF A0 env hE
  · intro hlim
    apply (eval_allF_iff_any (E := rankMem) A0 env).mpr
    intro k
    apply (eval_allF_iff_any (E := rankMem) A0 (pushEnv k env)).mpr
    intro v
    apply (eval_impF_iff_any (E := rankMem) A0 (pushEnv v (pushEnv k env))).mpr
    intro hant
    have hant' := hant
    simp only [Eval] at hant'
    rcases hant' with ⟨hor, hlimE, hpE⟩
    let E2 : Fin (d + 2) → RankModel δ := pushEnv v (pushEnv k env)
    have hkD : k.val ∈ (EvalVar A hA A0 env).val ∨
        k.val = (EvalVar A hA A0 env).val := by
      rcases (eval_orF_iff_any (E := rankMem) A0 E2).mp hor with hm | he
      · left
        have h := hm
        simp only [Eval] at h
        simp only [E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy] at h
        rw [evalVar_liftVar_any (liftVar_wellScoped hA) A0 v (pushEnv k env),
          evalVar_liftVar_any hA A0 k env] at h
        exact h
      · right
        have h := he
        simp only [Eval] at h
        simp only [E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy] at h
        rw [evalVar_liftVar_any (liftVar_wellScoped hA) A0 v (pushEnv k env),
          evalVar_liftVar_any hA A0 k env] at h
        exact congrArg Subtype.val h
    have hlimRank := (eval_isLimitOrdAt_rank_any (varAt_ws (by omega)) A0 E2).mp hlimE
    simp only [E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any] at hlimRank
    have hkLim : IsLimitOrdSet k.val := isLimitOrdSet_of_rank hlimRank.1 hlimRank.2
    have hpkv : ZFSet.pair k.val v.val ∈ (EvalVar F hF A0 env).val := by
      have h := (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
        (liftBy_ws (n := 2) hF) (A := A0) (env := E2)).mp hpE
      simp only [E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any, liftBy] at h
      rw [evalVar_liftVar_any (liftVar_wellScoped hF) A0 v (pushEnv k env),
        evalVar_liftVar_any hF A0 k env] at h
      exact h
    apply (eval_allF_iff_any (E := rankMem) A0 E2).mpr
    intro xr
    let E3x : Fin (d + 3) → RankModel δ := pushEnv xr E2
    apply (eval_iffF_iff_any (E := rankMem) A0 E3x).mpr
    constructor
    · intro hm
      have hx : xr.val ∈ v.val := by
        have h := hm
        simp only [Eval] at h
        simp only [E3x, E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any] at h
        exact h
      rcases (hlim k.val v.val hkD hkLim hpkv xr.val).mp hx with ⟨j, hjk, u, hpju, hxu⟩
      have hFv : (EvalVar F hF A0 env).val ∈ ZFSet.vonNeumann δ :=
        (EvalVar F hF A0 env).property
      have hkV : k.val ∈ ZFSet.vonNeumann δ := k.property
      have hjV : j ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hkV hjk
      have huV : u ∈ ZFSet.vonNeumann δ :=
        mem_vonNeumann_snd_of_pair_mem hFv hpju
      let jr : RankModel δ := ⟨j, hjV⟩
      let ur : RankModel δ := ⟨u, huV⟩
      let E5 : Fin (d + 5) → RankModel δ := pushEnv ur (pushEnv jr E3x)
      unfold exN
      refine ⟨jr, ?_⟩
      refine ⟨ur, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [E3x, E2, varAt, ofNatIdx]
        exact hjk
      · apply (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
          (liftBy_ws (n := 5) hF) (A := A0) (env := E5)).mpr
        simp only [E5, E3x, E2, varAt, ofNatIdx, evalVar_bound_succ_any,
          evalVar_bound_zero_any, liftBy]
        rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hF)))) A0 ur
            (pushEnv jr (pushEnv xr (pushEnv v (pushEnv k env)))),
          evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped hF))) A0 jr
            (pushEnv xr (pushEnv v (pushEnv k env))),
          evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hF)) A0 xr
            (pushEnv v (pushEnv k env)),
          evalVar_liftVar_any (liftVar_wellScoped hF) A0 v (pushEnv k env),
          evalVar_liftVar_any hF A0 k env]
        exact hpju
      · simp only [E3x, E2, varAt, ofNatIdx]
        exact hxu
    · intro hex
      have hex' := hex
      simp only [exN, Eval] at hex'
      rcases hex' with ⟨jr, ur, hjkE, hpjuE, hxuE⟩
      let E5 : Fin (d + 5) → RankModel δ := pushEnv ur (pushEnv jr E3x)
      have hjk : jr.val ∈ k.val := by
        have h := hjkE
        simp only [E3x, E2, varAt, ofNatIdx] at h
        exact h
      have hxu : xr.val ∈ ur.val := by
        have h := hxuE
        simp only [E3x, E2, varAt, ofNatIdx] at h
        exact h
      have hpju : ZFSet.pair jr.val ur.val ∈ (EvalVar F hF A0 env).val := by
        have h := (eval_hasPairAt_any (varAt_ws (by omega)) (varAt_ws (by omega))
          (liftBy_ws (n := 5) hF) (A := A0) (env := E5)).mp hpjuE
        simp only [E5, E3x, E2, varAt, ofNatIdx, evalVar_bound_succ_any,
          evalVar_bound_zero_any, liftBy] at h
        rw [evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hF)))) A0 ur
            (pushEnv jr (pushEnv xr (pushEnv v (pushEnv k env)))),
          evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped hF))) A0 jr
            (pushEnv xr (pushEnv v (pushEnv k env))),
          evalVar_liftVar_any (liftVar_wellScoped (liftVar_wellScoped hF)) A0 xr
            (pushEnv v (pushEnv k env)),
          evalVar_liftVar_any (liftVar_wellScoped hF) A0 v (pushEnv k env),
          evalVar_liftVar_any hF A0 k env] at h
        exact h
      have hxv : xr.val ∈ v.val :=
        (hlim k.val v.val hkD hkLim hpkv xr.val).mpr ⟨jr.val, hjk, ur.val, hpju, hxu⟩
      simp only [Eval]
      simp only [E3x, E2, varAt, ofNatIdx, evalVar_bound_succ_any, evalVar_bound_zero_any]
      exact hxv

private theorem eval_isRankSeqAt_any {δ : Ordinal.{u}} {d : ℕ} {A F : Var}
    (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true)
    {h : WellScoped d (isRankSeqAt A F) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isRankSeqAt A F) h A0 env ↔
      IsOrdSet (EvalVar A hA A0 env).val ∧
        SeqClean (EvalVar A hA A0 env).val (EvalVar F hF A0 env).val ∧
        SeqFunc (EvalVar A hA A0 env).val (EvalVar F hF A0 env).val ∧
        SeqZero (EvalVar F hF A0 env).val ∧
        SeqSucc (EvalVar A hA A0 env).val (EvalVar F hF A0 env).val ∧
        SeqLimit (EvalVar A hA A0 env).val (EvalVar F hF A0 env).val := by
  have hproof : h = isRankSeqAt_wellScoped hA hF := Subsingleton.elim _ _
  rw [hproof]
  unfold isRankSeqAt
  simp only [Eval]
  constructor
  · rintro ⟨hOrd, hClean, hFunc, hZero, hSucc, hLim⟩
    exact ⟨(eval_isOrdAt_any hA A0 env).mp hOrd,
      (eval_isRankSeqCleanAt_any hA hF A0 env).mp hClean,
      (eval_isRankSeqFuncAt_any hA hF A0 env).mp hFunc,
      (eval_isRankSeqZeroAt_any hF A0 env).mp hZero,
      (eval_isRankSeqSuccAt_any hA hF A0 env).mp hSucc,
      (eval_isRankSeqLimitAt_any hA hF A0 env).mp hLim⟩
  · rintro ⟨hOrd, hClean, hFunc, hZero, hSucc, hLim⟩
    exact ⟨(eval_isOrdAt_any hA A0 env).mpr hOrd,
      (eval_isRankSeqCleanAt_any hA hF A0 env).mpr hClean,
      (eval_isRankSeqFuncAt_any hA hF A0 env).mpr hFunc,
      (eval_isRankSeqZeroAt_any hF A0 env).mpr hZero,
      (eval_isRankSeqSuccAt_any hA hF A0 env).mpr hSucc,
      (eval_isRankSeqLimitAt_any hA hF A0 env).mpr hLim⟩

theorem ordinal_lt_add_four (α : Ordinal.{u}) : α < α + 4 := by
  have h04 : ((0 : ℕ) : Ordinal.{u}) < ((4 : ℕ) : Ordinal.{u}) :=
    Nat.cast_lt.mpr (by decide)
  have h04' : (0 : Ordinal.{u}) < 4 := h04
  have h := (add_lt_add_iff_left α).mpr h04'
  simpa only [add_zero] using h

/-- Pointwise transfinite induction on the rank sequence: if `F` is a rank
sequence graph for `α`, then for every `β ≤ α` the value of `F` at `β` is
`V_β`. -/
theorem eval_isRankSeqAt_value_eq {α δ : Ordinal.{u}} (hαδ : α + 4 ≤ δ)
    {d : ℕ} {A F : Var} (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true)
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hAeq : (EvalVar A hA A0 env).val = α.toZFSet)
    (hEval : Eval rankMem (isRankSeqAt A F) (isRankSeqAt_wellScoped hA hF) A0 env)
    {β : Ordinal.{u}} (hβ : β ≤ α) {v : RankModel δ}
    (hv : ZFSet.pair β.toZFSet v.val ∈ (EvalVar F hF A0 env).val) :
    v.val = ZFSet.vonNeumann β := by
  have hs := (eval_isRankSeqAt_any hA hF A0 env).mp hEval
  rcases hs with ⟨hOrd, hClean, hFunc, hZero, hSucc, hLim⟩
  have hαδlt : α < δ := (ordinal_lt_add_four α).trans_le hαδ
  revert v
  revert hβ
  refine WellFoundedLT.induction
    (motive := fun β : Ordinal.{u} => β ≤ α → ∀ v : RankModel δ,
      ZFSet.pair β.toZFSet v.val ∈ (EvalVar F hF A0 env).val →
        v.val = ZFSet.vonNeumann β) β ?_
  intro β ih hβ v hv
  by_cases hβ0 : β = 0
  · subst hβ0
    have hk : ZFSet.pair ∅ v.val ∈ (EvalVar F hF A0 env).val := by
      simpa [Ordinal.toZFSet_zero] using hv
    have hzero := hZero ∅ v.val rfl hk
    rw [hzero, ZFSet.vonNeumann_zero]
  · by_cases hlimβ : Order.IsSuccLimit β
    · -- limit case: value at β is the union of the values at γ < β
      have hβδ : β < δ := lt_of_le_of_lt hβ hαδlt
      have hkD : β.toZFSet ∈ (EvalVar A hA A0 env).val ∨
          β.toZFSet = (EvalVar A hA A0 env).val := by
        by_cases hβα : β = α
        · right
          rw [hβα, hAeq]
        · left
          rw [hAeq]
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_le_of_ne hβ hβα)
      have hkLim : IsLimitOrdSet β.toZFSet := by
        apply isLimitOrdSet_of_rank
        · exact ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp
            (ZFSet.isOrdinal_toZFSet β)
        · rw [Ordinal.rank_toZFSet]; exact hlimβ
      have hlimEq := hLim β.toZFSet v.val hkD hkLim hv
      apply ZFSet.ext
      intro x
      rw [hlimEq x]
      constructor
      · rintro ⟨j, hjk, u, hpju, hxu⟩
        rcases Ordinal.mem_toZFSet_iff.mp hjk with ⟨γ, hγβ, rfl⟩
        have huV : u ∈ ZFSet.vonNeumann δ :=
          mem_vonNeumann_snd_of_pair_mem (EvalVar F hF A0 env).property hpju
        let ur : RankModel δ := ⟨u, huV⟩
        have hueq : ur.val = ZFSet.vonNeumann γ :=
          ih γ hγβ (le_trans (le_of_lt hγβ) hβ) ur hpju
        have hsub : ZFSet.vonNeumann γ ⊆ ZFSet.vonNeumann β :=
          ZFSet.vonNeumann_subset_of_le (le_of_lt hγβ)
        have hxu' : x ∈ ur.val := hxu
        rw [hueq] at hxu'
        exact hsub hxu' 
      · intro hx
        have hpre : Order.IsSuccPrelimit β := hlimβ.isSuccPrelimit
        have hVeq := ZFSet.vonNeumann_of_isSuccPrelimit hpre
        have hx' : x ∈ ZFSet.iUnion (fun a : Set.Iio β => ZFSet.vonNeumann (a : Ordinal)) := by
          rwa [hVeq] at hx
        rw [ZFSet.mem_iUnion] at hx'
        rcases hx' with ⟨a, hxa⟩
        let γ : Ordinal.{u} := (a : Ordinal.{u})
        have hγβ : γ < β := a.property
        have hjk : γ.toZFSet ∈ β.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ
        have hkDγ : γ.toZFSet ∈ (EvalVar A hA A0 env).val ∨
            γ.toZFSet = (EvalVar A hA A0 env).val := by
          left
          rw [hAeq]
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_lt_of_le hγβ hβ)
        rcases hFunc γ.toZFSet hkDγ with ⟨u, hpju, huniq⟩
        have huV : u ∈ ZFSet.vonNeumann δ :=
          mem_vonNeumann_snd_of_pair_mem (EvalVar F hF A0 env).property hpju
        let ur : RankModel δ := ⟨u, huV⟩
        have hueq : u = ZFSet.vonNeumann γ :=
          ih γ hγβ (le_trans (le_of_lt hγβ) hβ) ur hpju
        refine ⟨γ.toZFSet, hjk, u, hpju, ?_⟩
        rw [hueq]
        exact hxa
    · -- successor case: β = γ + 1 is the power set of the value at γ
      have hnotpre : ¬ Order.IsSuccPrelimit β := by
        intro hp
        exact hlimβ (Ordinal.isSuccLimit_iff.mpr ⟨hβ0, hp⟩)
      rcases Order.not_isSuccPrelimit_iff_succ_eq.mp hnotpre with ⟨γ, hmaxγ, hγsucc⟩
      have hγβ : γ < β := by
        rw [← hγsucc]
        exact Order.lt_succ_iff.mpr le_rfl
      have hβeq : β = γ + 1 := by
        rw [← hγsucc, Order.succ_eq_add_one]
      have hkDγ : γ.toZFSet ∈ (EvalVar A hA A0 env).val ∨
          γ.toZFSet = (EvalVar A hA A0 env).val := by
        left
        rw [hAeq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_lt_of_le hγβ hβ)
      rcases hFunc γ.toZFSet hkDγ with ⟨u, hpju, huniq⟩
      have huV : u ∈ ZFSet.vonNeumann δ :=
        mem_vonNeumann_snd_of_pair_mem (EvalVar F hF A0 env).property hpju
      let ur : RankModel δ := ⟨u, huV⟩
      have hueq : u = ZFSet.vonNeumann γ :=
        ih γ hγβ (le_trans (le_of_lt hγβ) hβ) ur hpju
      have hk : β.toZFSet = insert γ.toZFSet γ.toZFSet := by
        rw [hβeq, Ordinal.toZFSet_add_one]
      have hv' := hSucc γ.toZFSet u hkDγ hpju β.toZFSet v.val hk hv
      rw [hv', hueq, ← ZFSet.vonNeumann_add_one γ, ← hβeq]

private theorem mem_or_eq_toZFSet_iff {α : Ordinal.{u}} {k : ZFSet.{u}} :
    (k ∈ α.toZFSet ∨ k = α.toZFSet) ↔ ∃ β ≤ α, k = β.toZFSet := by
  constructor
  · rintro (hk | rfl)
    · rcases Ordinal.mem_toZFSet_iff.mp hk with ⟨β, hβ, rfl⟩
      exact ⟨β, le_of_lt hβ, rfl⟩
    · exact ⟨α, le_rfl, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    rcases lt_or_eq_of_le hβ with hlt | heq
    · left
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
    · right
      rw [heq]

/-- The rank sequence formula holds in `V_δ` (with `α + 4 ≤ δ`) exactly when
`F` is the canonical graph `rankSeqGraph α`. -/
theorem eval_isRankSeqAt_rankMem_iff {α δ : Ordinal.{u}} (hαδ : α + 4 ≤ δ)
    {d : ℕ} {A F : Var} (hA : WellScopedVar d A = true) (hF : WellScopedVar d F = true)
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hAeq : (EvalVar A hA A0 env).val = α.toZFSet) :
    Eval rankMem (isRankSeqAt A F) (isRankSeqAt_wellScoped hA hF) A0 env ↔
      (EvalVar F hF A0 env).val = rankSeqGraph α := by
  constructor
  · intro hEval
    have hs := (eval_isRankSeqAt_any hA hF A0 env).mp hEval
    rcases hs with ⟨hOrd, hClean, hFunc, hZero, hSucc, hLim⟩
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      rcases hClean p hp with ⟨k, v, hkA, rfl⟩
      have hkβ : ∃ β ≤ α, k = β.toZFSet := by
        rw [hAeq] at hkA
        exact mem_or_eq_toZFSet_iff.mp hkA
      rcases hkβ with ⟨β, hβα, rfl⟩
      have hvV : v ∈ ZFSet.vonNeumann δ :=
        mem_vonNeumann_snd_of_pair_mem (EvalVar F hF A0 env).property hp
      let vr : RankModel δ := ⟨v, hvV⟩
      have hveq : vr.val = ZFSet.vonNeumann β :=
        eval_isRankSeqAt_value_eq hαδ hA hF A0 env hAeq hEval hβα hp
      exact mem_rankSeqGraph_iff.mpr ⟨β, hβα, by
        have hveq' : v = ZFSet.vonNeumann β := hveq
        rw [hveq']⟩
    · intro hp
      rcases mem_rankSeqGraph_iff.mp hp with ⟨β, hβα, rfl⟩
      have hkD : β.toZFSet ∈ (EvalVar A hA A0 env).val ∨
          β.toZFSet = (EvalVar A hA A0 env).val := by
        rw [hAeq]
        rcases lt_or_eq_of_le hβα with hlt | heq
        · left
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
        · right
          rw [heq]
      rcases hFunc β.toZFSet hkD with ⟨v, hpv, huniq⟩
      have hvV : v ∈ ZFSet.vonNeumann δ :=
        mem_vonNeumann_snd_of_pair_mem (EvalVar F hF A0 env).property hpv
      let vr : RankModel δ := ⟨v, hvV⟩
      have hveq : vr.val = ZFSet.vonNeumann β :=
        eval_isRankSeqAt_value_eq hαδ hA hF A0 env hAeq hEval hβα hpv
      have : ZFSet.pair β.toZFSet (ZFSet.vonNeumann β) ∈
          (EvalVar F hF A0 env).val := by
        rw [← hveq]
        exact hpv
      exact this
  · intro hFeq
    apply (eval_isRankSeqAt_any hA hF A0 env).mpr
    rw [hFeq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hAeq]
      exact ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp (ZFSet.isOrdinal_toZFSet α)
    · -- SeqClean
      intro p hp
      rcases mem_rankSeqGraph_iff.mp hp with ⟨β, hβα, rfl⟩
      refine ⟨β.toZFSet, ZFSet.vonNeumann β, ?_, rfl⟩
      rw [hAeq]
      exact mem_or_eq_toZFSet_iff.mpr ⟨β, hβα, rfl⟩
    · -- SeqFunc
      intro k hkD
      rw [hAeq] at hkD
      rcases mem_or_eq_toZFSet_iff.mp hkD with ⟨β, hβα, rfl⟩
      refine ⟨ZFSet.vonNeumann β, ?_, ?_⟩
      · exact mem_rankSeqGraph_iff.mpr ⟨β, hβα, rfl⟩
      · intro v' hp'
        rcases mem_rankSeqGraph_iff.mp hp' with ⟨γ, hγα, heq⟩
        have hβγ : β = γ := by
          have h := (ZFSet.pair_inj.mp heq).1
          exact Ordinal.toZFSet_injective h
        have hveq := (ZFSet.pair_inj.mp heq).2
        rw [← hβγ] at hveq
        exact hveq
    · -- SeqZero
      intro k v hk hp
      rcases mem_rankSeqGraph_iff.mp hp with ⟨β, hβα, heq⟩
      have hkβ : k = β.toZFSet := (ZFSet.pair_inj.mp heq).1
      have hvβ : v = ZFSet.vonNeumann β := (ZFSet.pair_inj.mp heq).2
      have hβ0 : β = 0 := by
        apply Ordinal.toZFSet_injective
        rw [← hkβ, hk, Ordinal.toZFSet_zero]
      rw [hvβ, hβ0, ZFSet.vonNeumann_zero]
    · -- SeqSucc
      intro j u hju hpju k v hk hpkv
      rw [hAeq] at hju
      rcases mem_or_eq_toZFSet_iff.mp hju with ⟨β, hβα, rfl⟩
      rcases mem_rankSeqGraph_iff.mp hpju with ⟨γ, hγα, heq⟩
      have hβγ : β = γ := Ordinal.toZFSet_injective (ZFSet.pair_inj.mp heq).1
      have hueq : u = ZFSet.vonNeumann β := by
        have h := (ZFSet.pair_inj.mp heq).2
        rw [← hβγ] at h
        exact h
      rcases mem_rankSeqGraph_iff.mp hpkv with ⟨η, hηα, heq2⟩
      have hkη : insert β.toZFSet β.toZFSet = η.toZFSet := by
        rw [← hk]
        exact (ZFSet.pair_inj.mp heq2).1
      have hvη : v = ZFSet.vonNeumann η := (ZFSet.pair_inj.mp heq2).2
      have hηeq : η = β + 1 := by
        apply Ordinal.toZFSet_injective
        rw [Ordinal.toZFSet_add_one]
        exact hkη.symm
      rw [hueq, hvη, hηeq, ZFSet.vonNeumann_add_one]
    · -- SeqLimit
      intro k v hkD hkLim hpkv x
      rw [hAeq] at hkD
      rcases mem_or_eq_toZFSet_iff.mp hkD with ⟨β, hβα, rfl⟩
      rcases mem_rankSeqGraph_iff.mp hpkv with ⟨γ, hγα, heq⟩
      have hβγ : β = γ := Ordinal.toZFSet_injective (ZFSet.pair_inj.mp heq).1
      have hv : v = ZFSet.vonNeumann β := by
        have h := (ZFSet.pair_inj.mp heq).2
        rw [← hβγ] at h
        exact h
      have hlimβ : Order.IsSuccLimit β := by
        rcases (isLimitOrd_iff (x := β.toZFSet)).mpr hkLim with ⟨α', hα', hlimα'⟩
        have hαβ : α' = β := Ordinal.toZFSet_injective hα'.symm
        rw [hαβ] at hlimα'
        exact hlimα'
      rw [hv]
      constructor
      · intro hx
        have hpre : Order.IsSuccPrelimit β := hlimβ.isSuccPrelimit
        have hVeq := ZFSet.vonNeumann_of_isSuccPrelimit hpre
        have hx' : x ∈ ZFSet.iUnion (fun a : Set.Iio β => ZFSet.vonNeumann (a : Ordinal)) := by
          rwa [hVeq] at hx
        rw [ZFSet.mem_iUnion] at hx'
        rcases hx' with ⟨a, hxa⟩
        let γ' : Ordinal.{u} := (a : Ordinal.{u})
        have hγβ : γ' < β := a.property
        refine ⟨γ'.toZFSet, ?_, ZFSet.vonNeumann γ', ?_, hxa⟩
        · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ
        · exact mem_rankSeqGraph_iff.mpr ⟨γ', le_trans (le_of_lt hγβ) hβα, rfl⟩
      · rintro ⟨j, hjk, u, hpju, hxu⟩
        rcases Ordinal.mem_toZFSet_iff.mp hjk with ⟨γ', hγβ, rfl⟩
        rcases mem_rankSeqGraph_iff.mp hpju with ⟨η, hηα, heq⟩
        have hγη : γ' = η := Ordinal.toZFSet_injective (ZFSet.pair_inj.mp heq).1
        have hueq : u = ZFSet.vonNeumann γ' := by
          have h := (ZFSet.pair_inj.mp heq).2
          rw [← hγη] at h
          exact h
        rw [hueq] at hxu
        exact ZFSet.vonNeumann_subset_of_le (le_of_lt hγβ) hxu

/-- Rank-model semantics of the von Neumann level formula, for every ordinal
`α` and every rank height `δ ≥ α + 4`. -/
theorem eval_isVonNeumannAt_rankMem_iff {α δ : Ordinal.{u}} (hαδ : α + 4 ≤ δ)
    {d : ℕ} {A M : Var} (hA : WellScopedVar d A = true) (hM : WellScopedVar d M = true)
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hAeq : (EvalVar A hA A0 env).val = α.toZFSet) :
    Eval rankMem (isVonNeumannAt A M) (isVonNeumannAt_wellScoped hA hM) A0 env ↔
      (EvalVar M hM A0 env).val = ZFSet.vonNeumann α := by
  unfold isVonNeumannAt
  constructor
  · intro hE
    have hE' := hE
    simp only [Eval] at hE'
    rcases hE' with ⟨F, hseq, hpair⟩
    let E1 : Fin (d + 1) → RankModel δ := pushEnv F env
    have hAeq1 : (EvalVar (liftVar A) (liftVar_wellScoped hA) A0 E1).val = α.toZFSet := by
      simp only [E1]
      rw [evalVar_liftVar_any hA A0 F env]
      exact hAeq
    have hFgraph := (eval_isRankSeqAt_rankMem_iff hαδ (liftVar_wellScoped hA)
      (bzero_ws d) A0 E1 hAeq1).mp hseq
    have hFval : F.val = rankSeqGraph α := by
      have h := hFgraph
      simp only [E1, evalVar_bound_zero_any] at h
      exact h
    have hp := (eval_hasPairAt_any (liftVar_wellScoped hA) (liftVar_wellScoped hM)
      (bzero_ws d) (A := A0) (env := E1)).mp hpair
    simp only [E1] at hp
    rw [evalVar_liftVar_any hA A0 F env, evalVar_liftVar_any hM A0 F env,
      evalVar_bound_zero_any] at hp
    rw [hAeq, hFval] at hp
    rcases mem_rankSeqGraph_iff.mp hp with ⟨β, hβα, heq⟩
    have hαβ : α = β := Ordinal.toZFSet_injective (ZFSet.pair_inj.mp heq).1
    have hMval : (EvalVar M hM A0 env).val = ZFSet.vonNeumann β :=
      (ZFSet.pair_inj.mp heq).2
    rw [hMval, ← hαβ]
  · intro hMeq
    have hFV : rankSeqGraph α ∈ ZFSet.vonNeumann δ :=
      ZFSet.vonNeumann_subset_of_le hαδ (rankSeqGraph_mem_vonNeumann α)
    let Fr : RankModel δ := ⟨rankSeqGraph α, hFV⟩
    refine ⟨Fr, ?_⟩
    simp only [Eval]
    constructor
    · refine (eval_isRankSeqAt_rankMem_iff hαδ (liftVar_wellScoped hA)
        (bzero_ws d) A0 (pushEnv Fr env) ?_).mpr ?_
      · rw [evalVar_liftVar_any hA A0 Fr env]
        exact hAeq
      · have h : EvalVar (.b .z) (bzero_ws d) A0 (pushEnv Fr env) = Fr :=
          evalVar_bound_zero_any A0 Fr env
        have h' := congrArg Subtype.val h
        simpa only [Fr] using h' 
    · refine (eval_hasPairAt_any (liftVar_wellScoped hA) (liftVar_wellScoped hM)
        (bzero_ws d) (A := A0) (env := pushEnv Fr env)).mpr ?_
      rw [evalVar_liftVar_any hA A0 Fr env, evalVar_liftVar_any hM A0 Fr env,
        evalVar_bound_zero_any, hAeq, hMeq]
      exact mem_rankSeqGraph_iff.mpr ⟨α, le_rfl, rfl⟩

/-- Rank-model semantics of the parameter-free location formula for `V_γ`:
for every limit ordinal `γ` and every `δ` with `γ + 4 ≤ δ ≤ γ + ω`, the
formula `isVGammaAt M` holds in `V_δ` exactly when `M` denotes `V_γ`. -/
theorem eval_isVGammaAt_rankMem_iff {γ δ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    (hδ4 : γ + 4 ≤ δ) (hδ : δ ≤ γ + Ordinal.omega0)
    {d : ℕ} {M : Var} (hM : WellScopedVar d M = true)
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isVGammaAt M) (isVGammaAt_wellScoped hM) A0 env ↔
      (EvalVar M hM A0 env).val = ZFSet.vonNeumann γ := by
  have hγδ : γ < δ := (ordinal_lt_add_four γ).trans_le hδ4
  unfold isVGammaAt
  constructor
  · intro hE
    have hE' := hE
    simp only [Eval] at hE'
    rcases hE' with ⟨A, hmax, hvn⟩
    let E1 : Fin (d + 1) → RankModel δ := pushEnv A env
    have hAeq : (EvalVar (.b .z) (bzero_ws d) A0 E1).val = γ.toZFSet := by
      have h := (eval_isMaxLimitOrdAt_rankMem_iff hlim hγδ hδ (bzero_ws d) A0 E1).mp hmax
      simpa only [E1, evalVar_bound_zero_any] using h
    have hMval := (eval_isVonNeumannAt_rankMem_iff hδ4 (bzero_ws d)
      (liftVar_wellScoped hM) A0 E1 hAeq).mp hvn
    simp only [E1] at hMval
    rwa [evalVar_liftVar_any hM A0 A env] at hMval
  · intro hMeq
    have hγV : γ.toZFSet ∈ ZFSet.vonNeumann δ := by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact hγδ
    let Ar : RankModel δ := ⟨γ.toZFSet, hγV⟩
    refine ⟨Ar, ?_⟩
    simp only [Eval]
    constructor
    · refine (eval_isMaxLimitOrdAt_rankMem_iff hlim hγδ hδ (bzero_ws d)
        A0 (pushEnv Ar env)).mpr ?_
      have h : EvalVar (.b .z) (bzero_ws d) A0 (pushEnv Ar env) = Ar :=
        evalVar_bound_zero_any A0 Ar env
      have h' := congrArg Subtype.val h
      simpa only [Ar] using h' 
    · refine (eval_isVonNeumannAt_rankMem_iff hδ4 (bzero_ws d)
        (liftVar_wellScoped hM) A0 (pushEnv Ar env) ?_).mpr ?_
      · have h : EvalVar (.b .z) (bzero_ws d) A0 (pushEnv Ar env) = Ar :=
          evalVar_bound_zero_any A0 Ar env
        have h' := congrArg Subtype.val h
        simpa only [Ar] using h'
      · rw [evalVar_liftVar_any hM A0 Ar env]
        exact hMeq

/-! ## Stage 1 directed regressions -/

private theorem four_le_six : (4 : Ordinal.{u}) ≤ 6 := by
  have h : ((4 : ℕ) : Ordinal.{u}) < ((6 : ℕ) : Ordinal.{u}) :=
    Nat.cast_lt.mpr (by decide)
  exact le_of_lt (by simpa using h)

private theorem four_le_omega0 : (4 : Ordinal.{u}) ≤ Ordinal.omega0 :=
  le_of_lt (Ordinal.natCast_lt_omega0 4)

private theorem six_le_omega0 : (6 : Ordinal.{u}) ≤ Ordinal.omega0 :=
  le_of_lt (Ordinal.natCast_lt_omega0 6)

private theorem two_pos_ordinal : (0 : Ordinal.{u}) < 2 := by
  have h : ((0 : ℕ) : Ordinal.{u}) < ((2 : ℕ) : Ordinal.{u}) :=
    Nat.cast_lt.mpr (by decide)
  exact h

private theorem omega_mul_two_isSuccLimit :
    Order.IsSuccLimit (Ordinal.omega0.{u} * 2) :=
  Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 two_pos_ordinal

theorem ordinal_lt_add_six (α : Ordinal.{u}) : α < α + 6 := by
  have h06 : ((0 : ℕ) : Ordinal.{u}) < ((6 : ℕ) : Ordinal.{u}) :=
    Nat.cast_lt.mpr (by decide)
  have h06' : (0 : Ordinal.{u}) < 6 := h06
  have h := (add_lt_add_iff_left α).mpr h06'
  simpa only [add_zero] using h

theorem ordinal_lt_add_omega0 (α : Ordinal.{u}) :
    α < α + Ordinal.omega0 := by
  have h := (add_lt_add_iff_left α).mpr Ordinal.omega0_pos
  simpa only [add_zero] using h

theorem vonNeumann_mem_of_lt {γ δ : Ordinal.{u}} (h : γ < δ) :
    ZFSet.vonNeumann γ ∈ ZFSet.vonNeumann δ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
  exact h

/-- The ordinal `ω` as a set belongs to `V_{ω+4}`. -/
theorem omega_toZFSet_mem_omega_add_four :
    (Ordinal.omega0.{u}).toZFSet ∈ ZFSet.vonNeumann (Ordinal.omega0.{u} + 4) := by
  rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
  exact ordinal_lt_add_four Ordinal.omega0

/-- In `V_{ω+4}`, `isVGammaAt` holds exactly at `V_ω`. -/
theorem vGamma_omega_add_four_locate (A : RankModel (Ordinal.omega0.{u} + 4)) :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
        A Fin.elim0 ↔ A.val = ZFSet.vonNeumann Ordinal.omega0 :=
  eval_isVGammaAt_rankMem_iff Ordinal.isSuccLimit_omega0 le_rfl
    ((add_le_add_iff_left Ordinal.omega0).mpr four_le_omega0) (by decide) A Fin.elim0

/-- `V_ω` itself satisfies `isVGammaAt` in `V_{ω+4}`. -/
theorem vGamma_omega_add_four_true :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
      ⟨ZFSet.vonNeumann Ordinal.omega0, vonNeumann_mem_of_lt (γ := Ordinal.omega0)
        (δ := Ordinal.omega0 + 4) (ordinal_lt_add_four _)⟩ Fin.elim0 :=
  (vGamma_omega_add_four_locate _).mpr rfl

/-- In `V_{ω+6}`, `isVGammaAt` holds exactly at `V_ω`. -/
theorem vGamma_omega_add_six_locate (A : RankModel (Ordinal.omega0.{u} + 6)) :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
        A Fin.elim0 ↔ A.val = ZFSet.vonNeumann Ordinal.omega0 :=
  eval_isVGammaAt_rankMem_iff Ordinal.isSuccLimit_omega0
    ((add_le_add_iff_left Ordinal.omega0).mpr four_le_six)
    ((add_le_add_iff_left Ordinal.omega0).mpr six_le_omega0) (by decide) A Fin.elim0

/-- `V_ω` itself satisfies `isVGammaAt` in `V_{ω+6}`. -/
theorem vGamma_omega_add_six_true :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
      ⟨ZFSet.vonNeumann Ordinal.omega0, vonNeumann_mem_of_lt (γ := Ordinal.omega0)
        (δ := Ordinal.omega0 + 6) (ordinal_lt_add_six _)⟩ Fin.elim0 :=
  (vGamma_omega_add_six_locate _).mpr rfl

/-- In `V_{ω+ω}`, `isVGammaAt` holds exactly at `V_ω`. -/
theorem vGamma_omega_add_omega_locate (A : RankModel (Ordinal.omega0.{u} + Ordinal.omega0.{u})) :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
        A Fin.elim0 ↔ A.val = ZFSet.vonNeumann Ordinal.omega0 :=
  eval_isVGammaAt_rankMem_iff Ordinal.isSuccLimit_omega0
    ((add_le_add_iff_left Ordinal.omega0).mpr four_le_omega0) le_rfl (by decide) A Fin.elim0

/-- `V_ω` itself satisfies `isVGammaAt` in `V_{ω+ω}`. -/
theorem vGamma_omega_add_omega_true :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
      ⟨ZFSet.vonNeumann Ordinal.omega0, vonNeumann_mem_of_lt (γ := Ordinal.omega0)
        (δ := Ordinal.omega0 + Ordinal.omega0) (ordinal_lt_add_omega0 _)⟩ Fin.elim0 :=
  (vGamma_omega_add_omega_locate _).mpr rfl

/-- In `V_{ω*2+4}`, `isVGammaAt` holds exactly at `V_{ω*2}`. -/
theorem vGamma_omega_mul_two_add_four_locate
    (A : RankModel (Ordinal.omega0.{u} * 2 + 4)) :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
        A Fin.elim0 ↔ A.val = ZFSet.vonNeumann (Ordinal.omega0 * 2) :=
  eval_isVGammaAt_rankMem_iff omega_mul_two_isSuccLimit le_rfl
    ((add_le_add_iff_left (Ordinal.omega0 * 2)).mpr four_le_omega0) (by decide) A Fin.elim0

/-- `V_{ω*2}` itself satisfies `isVGammaAt` in `V_{ω*2+4}`. -/
theorem vGamma_omega_mul_two_add_four_true :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
      ⟨ZFSet.vonNeumann (Ordinal.omega0 * 2), vonNeumann_mem_of_lt
        (γ := Ordinal.omega0 * 2) (δ := Ordinal.omega0 * 2 + 4)
        (ordinal_lt_add_four _)⟩ Fin.elim0 :=
  (vGamma_omega_mul_two_add_four_locate _).mpr rfl

/-- In `V_{ω*2+6}`, `isVGammaAt` holds exactly at `V_{ω*2}`. -/
theorem vGamma_omega_mul_two_add_six_locate
    (A : RankModel (Ordinal.omega0.{u} * 2 + 6)) :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
        A Fin.elim0 ↔ A.val = ZFSet.vonNeumann (Ordinal.omega0 * 2) :=
  eval_isVGammaAt_rankMem_iff omega_mul_two_isSuccLimit
    ((add_le_add_iff_left (Ordinal.omega0 * 2)).mpr four_le_six)
    ((add_le_add_iff_left (Ordinal.omega0 * 2)).mpr six_le_omega0) (by decide) A Fin.elim0

/-- `V_{ω*2}` itself satisfies `isVGammaAt` in `V_{ω*2+6}`. -/
theorem vGamma_omega_mul_two_add_six_true :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
      ⟨ZFSet.vonNeumann (Ordinal.omega0 * 2), vonNeumann_mem_of_lt
        (γ := Ordinal.omega0 * 2) (δ := Ordinal.omega0 * 2 + 6)
        (ordinal_lt_add_six _)⟩ Fin.elim0 :=
  (vGamma_omega_mul_two_add_six_locate _).mpr rfl

/-- In `V_{ω*2+ω}`, `isVGammaAt` holds exactly at `V_{ω*2}`. -/
theorem vGamma_omega_mul_two_add_omega_locate
    (A : RankModel (Ordinal.omega0.{u} * 2 + Ordinal.omega0.{u})) :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
        A Fin.elim0 ↔ A.val = ZFSet.vonNeumann (Ordinal.omega0 * 2) :=
  eval_isVGammaAt_rankMem_iff omega_mul_two_isSuccLimit
    ((add_le_add_iff_left (Ordinal.omega0 * 2)).mpr four_le_omega0) le_rfl
    (by decide) A Fin.elim0

/-- `V_{ω*2}` itself satisfies `isVGammaAt` in `V_{ω*2+ω}`. -/
theorem vGamma_omega_mul_two_add_omega_true :
    Eval rankMem (isVGammaAt .x) (isVGammaAt_wellScoped (d := 0) (M := .x) (by decide))
      ⟨ZFSet.vonNeumann (Ordinal.omega0 * 2), vonNeumann_mem_of_lt
        (γ := Ordinal.omega0 * 2) (δ := Ordinal.omega0 * 2 + Ordinal.omega0)
        (ordinal_lt_add_omega0 _)⟩ Fin.elim0 :=
  (vGamma_omega_mul_two_add_omega_locate _).mpr rfl

/-- A fake rank-sequence graph (the ordinal `ω` used as its own graph) is
rejected by `isRankSeqAt` in `V_{ω+4}`. -/
theorem isRankSeqAt_rejects_fake_graph (A0 : RankModel (Ordinal.omega0.{u} + 4))
    (hA0 : A0.val = (Ordinal.omega0.{u}).toZFSet) :
    ¬ Eval rankMem (isRankSeqAt .x .x)
        (isRankSeqAt_wellScoped (d := 0) (A := .x) (F := .x) (by decide) (by decide))
        A0 Fin.elim0 := by
  intro hE
  have hAeq : (EvalVar .x (by decide : WellScopedVar 0 .x = true) A0 Fin.elim0).val =
      (Ordinal.omega0.{u}).toZFSet := hA0
  have hgraph := (eval_isRankSeqAt_rankMem_iff (α := Ordinal.omega0) (δ := Ordinal.omega0 + 4)
    le_rfl (d := 0) (A := .x) (F := .x) (by decide) (by decide) A0 Fin.elim0 hAeq).mp hE
  have hF : (Ordinal.omega0.{u}).toZFSet = rankSeqGraph Ordinal.omega0 := by
    rw [← hA0]
    exact hgraph
  have hz : (∅ : ZFSet.{u}) ∈ (Ordinal.omega0.{u}).toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  have hz' : (∅ : ZFSet.{u}) ∈ rankSeqGraph Ordinal.omega0 := by
    rwa [hF] at hz
  rcases mem_rankSeqGraph_iff.mp hz' with ⟨β, hβ, heq⟩
  have hpair : ({β.toZFSet} : ZFSet.{u}) ∈
      ZFSet.pair β.toZFSet (ZFSet.vonNeumann β) := by
    rw [ZFSet.pair]
    exact ZFSet.mem_pair.mpr (Or.inl rfl)
  rw [← heq] at hpair
  exact ZFSet.notMem_empty _ hpair

/-- The local alias regression: in `V_{ω+4}`, `isVonNeumannAt .x .x` is false
when `.x` denotes `ω` (since `ω ≠ V_ω`). -/
theorem isVonNeumannAt_alias_x_x_omega_false :
    ¬ Eval rankMem (isVonNeumannAt .x .x)
        (isVonNeumannAt_wellScoped (d := 0) (A := .x) (M := .x) (by decide) (by decide))
        ⟨(Ordinal.omega0.{u}).toZFSet, omega_toZFSet_mem_omega_add_four⟩ Fin.elim0 := by
  intro hE
  let A0 : RankModel (Ordinal.omega0.{u} + 4) :=
    ⟨(Ordinal.omega0.{u}).toZFSet, omega_toZFSet_mem_omega_add_four⟩
  have hAeq : (EvalVar .x (by decide : WellScopedVar 0 .x = true) A0 Fin.elim0).val =
      (Ordinal.omega0.{u}).toZFSet := rfl
  have hval := (eval_isVonNeumannAt_rankMem_iff (α := Ordinal.omega0)
    (δ := Ordinal.omega0 + 4) le_rfl (d := 0) (A := .x) (M := .x) (by decide) (by decide)
    A0 Fin.elim0 hAeq).mp hE
  have hω : (Ordinal.omega0.{u}).toZFSet = ZFSet.vonNeumann Ordinal.omega0 := hval
  have hmemV : ({ {∅} } : ZFSet.{u}) ∈ ZFSet.vonNeumann Ordinal.omega0 := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_singleton, ZFSet.rank_singleton, ZFSet.rank_empty]
    have h2 : Order.succ (Order.succ (0 : Ordinal.{u})) = 2 := by
      rw [Order.succ_eq_add_one, Order.succ_eq_add_one, zero_add]
      have h : ((1 : ℕ) : Ordinal.{u}) + ((1 : ℕ) : Ordinal.{u}) = ((2 : ℕ) : Ordinal.{u}) := by
        rw [← Nat.cast_add]
      simpa only [Nat.cast_one, Nat.cast_ofNat] using h
    rw [h2]
    exact Ordinal.natCast_lt_omega0 2
  have hnot : ({ {∅} } : ZFSet.{u}) ∉ (Ordinal.omega0.{u}).toZFSet := by
    intro h
    rcases Ordinal.mem_toZFSet_iff.mp h with ⟨β, hβ, heq⟩
    have hord : ({ {∅} } : ZFSet.{u}).IsOrdinal := by
      rw [← heq]
      exact ZFSet.isOrdinal_toZFSet β
    have h1 : ({∅} : ZFSet.{u}) ∈ ({ {∅} } : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    have h2 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    have h3 : (∅ : ZFSet.{u}) ∈ ({ {∅} } : ZFSet.{u}) :=
      hord.isTransitive.subset_of_mem h1 h2
    rw [ZFSet.mem_singleton] at h3
    have h4 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← h3] at h4
    exact ZFSet.notMem_empty _ h4
  rw [← hω] at hmemV
  exact hnot hmemV

/-! ## Axiom audit -/

#print axioms isTransitiveAt
#print axioms IsOrdSet
#print axioms isOrdSet_iff_exists_toZFSet
#print axioms isLimitOrd_iff
#print axioms isGreatest_limitOrd_eq_gamma
#print axioms maxLimitOrd_iff_eq_gamma
#print axioms rankSeqGraph
#print axioms mem_rankSeqGraph_iff
#print axioms rankSeqGraph_rank_le
#print axioms rankSeqGraph_mem_vonNeumann
#print axioms isTransitiveAt_wellScoped
#print axioms isOrdAt
#print axioms isOrdAt_wellScoped
#print axioms isLimitOrdAt
#print axioms isLimitOrdAt_wellScoped
#print axioms isMaxLimitOrdAt
#print axioms isMaxLimitOrdAt_wellScoped
#print axioms isPowersetAt
#print axioms isPowersetAt_wellScoped
#print axioms isRankSeqCleanAt
#print axioms isRankSeqFuncAt
#print axioms isRankSeqZeroAt
#print axioms isRankSeqSuccAt
#print axioms isRankSeqLimitAt
#print axioms isRankSeqAt
#print axioms isRankSeqCleanAt_wellScoped
#print axioms isRankSeqFuncAt_wellScoped
#print axioms isRankSeqZeroAt_wellScoped
#print axioms isRankSeqSuccAt_wellScoped
#print axioms isRankSeqLimitAt_wellScoped
#print axioms isRankSeqAt_wellScoped
#print axioms isVonNeumannAt
#print axioms isVonNeumannAt_wellScoped
#print axioms isVGammaAt
#print axioms isVGammaAt_wellScoped
#print axioms eval_isOrdAt_rankMem_iff
#print axioms eval_isLimitOrdAt_rankMem_iff
#print axioms eval_isPowersetAt_rankMem_iff
#print axioms eval_isMaxLimitOrdAt_rankMem_iff
#print axioms ordinal_lt_add_four
#print axioms eval_isRankSeqAt_value_eq
#print axioms eval_isRankSeqAt_rankMem_iff
#print axioms eval_isVonNeumannAt_rankMem_iff
#print axioms eval_isVGammaAt_rankMem_iff
#print axioms ordinal_lt_add_six
#print axioms ordinal_lt_add_omega0
#print axioms vonNeumann_mem_of_lt
#print axioms omega_toZFSet_mem_omega_add_four
#print axioms vGamma_omega_add_four_locate
#print axioms vGamma_omega_add_four_true
#print axioms vGamma_omega_add_six_locate
#print axioms vGamma_omega_add_six_true
#print axioms vGamma_omega_add_omega_locate
#print axioms vGamma_omega_add_omega_true
#print axioms vGamma_omega_mul_two_add_four_locate
#print axioms vGamma_omega_mul_two_add_four_true
#print axioms vGamma_omega_mul_two_add_six_locate
#print axioms vGamma_omega_mul_two_add_six_true
#print axioms vGamma_omega_mul_two_add_omega_locate
#print axioms vGamma_omega_mul_two_add_omega_true
#print axioms isRankSeqAt_rejects_fake_graph
#print axioms isVonNeumannAt_alias_x_x_omega_false

end Kether
