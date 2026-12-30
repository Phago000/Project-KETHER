/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.OrigHenkin
public import Kether.FiniteGraphs
public import Kether.RankLocate

/-!
# Ambient Rank Bridge and Finite-Overhead Encodings (Milestone M0.5)

Bridges `RankModel δ` (`δ` a limit ordinal above `K = kappaEps0 h`) with ordinary
`ZFSet.{0}` representations of:
1. Function graphs `graphOfFn D f` (with zero `Small` universe obligations);
2. Total `ω → A` environment graphs (`IsTotEnv`, `IsTotEnvPush`, `IsTotEnvUpdate`);
3. Signed truth tables `G ⊆ {0, 1} × ω × FuncSet(ω, A)` for Astra's positive
   minimal-closure satisfaction (`LEVEL4_SPEC §1.1`, Astra P0-5, §5.3, §7.2);
4. Garden layerwise `Θ`-graphs, layerwise families, and strict well-orders on `V_K`.

Every encoded object is certified to have rank `≤ max ω (rank A) + c` for an explicit
small constant `c`, hence belongs to `ZFSet.vonNeumann δ` uniformly for every limit
ordinal `δ > max ω (rank A)`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

namespace Kether.Garden

open Ordinal Kether

/-! ## Bridging `vnNat n` and `Ordinal.omega0.toZFSet` -/

theorem vnNat_eq_natCast_toZFSet : ∀ n : ℕ, vnNat.{0} n = ((n : Ordinal.{0}).toZFSet) := by
  intro n
  induction n with
  | zero =>
      rw [vnNat_zero, Nat.cast_zero, Ordinal.toZFSet_zero]
  | succ n ih =>
      apply ZFSet.ext
      intro z
      rw [vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton, ih,
        Ordinal.mem_toZFSet_iff, Ordinal.mem_toZFSet_iff]
      constructor
      · rintro (⟨α, hα, rfl⟩ | rfl)
        · exact ⟨α, lt_trans hα (by rw [Nat.cast_succ]; exact lt_add_one _), rfl⟩
        · exact ⟨(n : Ordinal.{0}), by rw [Nat.cast_succ]; exact lt_add_one _, rfl⟩
      · rintro ⟨α, hα, rfl⟩
        rw [Nat.cast_succ, ← Order.succ_eq_add_one, Order.lt_succ_iff] at hα
        rcases lt_or_eq_of_le hα with hlt | rfl
        · exact Or.inl ⟨α, hlt, rfl⟩
        · exact Or.inr rfl

theorem vnNat_mem_omega0_toZFSet (n : ℕ) : vnNat.{0} n ∈ Ordinal.omega0.toZFSet := by
  rw [vnNat_eq_natCast_toZFSet, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.lt_omega0.mpr ⟨n, rfl⟩

theorem mem_omega0_toZFSet_iff {x : ZFSet.{0}} :
    x ∈ Ordinal.omega0.toZFSet ↔ ∃ n : ℕ, x = vnNat.{0} n := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    rcases Ordinal.lt_omega0.mp hα with ⟨n, rfl⟩
    exact ⟨n, (vnNat_eq_natCast_toZFSet n).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(n : Ordinal.{0}), Ordinal.lt_omega0.mpr ⟨n, rfl⟩, (vnNat_eq_natCast_toZFSet n).symm⟩

theorem vnNat_succ_eq_insert (n : ℕ) : vnNat.{0} (n + 1) = insert (vnNat.{0} n) (vnNat.{0} n) := by
  apply ZFSet.ext
  intro z
  simp [vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_insert_iff, or_comm]

theorem rank_omega0_toZFSet : Ordinal.omega0.toZFSet.rank = Ordinal.omega0 :=
  Ordinal.rank_toZFSet Ordinal.omega0

theorem omega0_toZFSet_mem_vonNeumann {δ : Ordinal.{0}} (hω : Ordinal.omega0 < δ) :
    Ordinal.omega0.toZFSet ∈ ZFSet.vonNeumann δ := by
  rw [ZFSet.mem_vonNeumann, rank_omega0_toZFSet]
  exact hω

theorem rank_lt_add_nat_succ {α : Ordinal.{0}} (c : ℕ) :
    α + (c : Ordinal.{0}) < α + ((c + 1 : ℕ) : Ordinal.{0}) := by
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact lt_add_one _

theorem rank_kpair_lt_of_lt {x y : ZFSet.{0}} {α : Ordinal.{0}}
    (hx : x.rank < α) (hy : y.rank < α) :
    (ZFSet.pair x y).rank < α + ((3 : ℕ) : Ordinal.{0}) := by
  have h2 := rank_kpair_le (le_of_lt hx) (le_of_lt hy)
  have h23 : α + (2 : Ordinal.{0}) < α + ((3 : ℕ) : Ordinal.{0}) := by
    simpa [Nat.cast_ofNat] using rank_lt_add_nat_succ (α := α) 2
  exact lt_of_le_of_lt h2 h23

theorem graphMaps_iff_pair_mem {F a b : ZFSet.{0}} :
    GraphMaps F a b ↔ ZFSet.pair a b ∈ F := by
  constructor
  · rintro ⟨p, hp, hk⟩
    rwa [← isKuratowskiPair_iff.mp hk]
  · intro hp
    exact ⟨ZFSet.pair a b, hp, isKuratowskiPair_iff.mpr rfl⟩

/-! ## General Function Graphs via `ZFSet.sep` on `V_{γ + 3}` (Zero `Small` Overhead) -/

/-- Canonical set-theoretic graph of `f : ZFSet → ZFSet` on domain `D` into codomain `B`. -/
noncomputable def graphOfFn (D B : ZFSet.{0}) (f : ZFSet.{0} → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ a ∈ D, p = ZFSet.pair a (f a))
    (ZFSet.vonNeumann (max D.rank B.rank + ((3 : ℕ) : Ordinal.{0})))

theorem mem_graphOfFn_iff {D B : ZFSet.{0}} {f : ZFSet.{0} → ZFSet.{0}}
    (hf : ∀ a ∈ D, f a ∈ B) {p : ZFSet.{0}} :
    p ∈ graphOfFn D B f ↔ ∃ a ∈ D, p = ZFSet.pair a (f a) := by
  unfold graphOfFn
  rw [ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨a, ha, rfl⟩
    refine ⟨?_, a, ha, rfl⟩
    rw [ZFSet.mem_vonNeumann]
    exact rank_kpair_lt_of_lt
      (lt_of_lt_of_le (ZFSet.rank_lt_of_mem ha) (le_max_left _ _))
      (lt_of_lt_of_le (ZFSet.rank_lt_of_mem (hf a ha)) (le_max_right _ _))

theorem graphMaps_graphOfFn_iff {D B : ZFSet.{0}} {f : ZFSet.{0} → ZFSet.{0}}
    (hf : ∀ a ∈ D, f a ∈ B) {a b : ZFSet.{0}} :
    GraphMaps (graphOfFn D B f) a b ↔ a ∈ D ∧ b = f a := by
  rw [graphMaps_iff_pair_mem, mem_graphOfFn_iff hf]
  constructor
  · rintro ⟨a', ha', heq⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨ha', rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨a, ha, rfl⟩

theorem isFuncGraph_graphOfFn {D B : ZFSet.{0}} {f : ZFSet.{0} → ZFSet.{0}}
    (hf : ∀ a ∈ D, f a ∈ B) : IsFuncGraph (graphOfFn D B f) D := by
  constructor
  · intro p hp
    rcases (mem_graphOfFn_iff hf).mp hp with ⟨a, ha, rfl⟩
    exact ⟨a, f a, ha, isKuratowskiPair_iff.mpr rfl⟩
  · intro a ha
    refine ⟨f a, (graphMaps_graphOfFn_iff hf).mpr ⟨ha, rfl⟩, ?_⟩
    intro b' hb'
    exact ((graphMaps_graphOfFn_iff hf).mp hb').2

theorem graphOfFn_rank_le (D B : ZFSet.{0}) (f : ZFSet.{0} → ZFSet.{0}) :
    (graphOfFn D B f).rank ≤ max D.rank B.rank + ((3 : ℕ) : Ordinal.{0}) := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  exact ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1

theorem graphOfFn_mem_ambient {γ δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hγδ : γ < δ)
    {D B : ZFSet.{0}} (hD : D.rank ≤ γ) (hB : B.rank ≤ γ) (f : ZFSet.{0} → ZFSet.{0}) :
    graphOfFn D B f ∈ ZFSet.vonNeumann δ := by
  apply mem_ambient_of_rank_le_add_nat hlim hγδ (c := 3)
  exact le_trans (graphOfFn_rank_le D B f)
    (add_le_add_left (max_le hD hB) ((3 : ℕ) : Ordinal.{0}))

/-! ## Total `ω → A` Environment Graphs (`IsTotEnv`, Push, Update) -/

/-- A total assignment graph `ρ : ω → A` encoded as a `ZFSet.{0}` functional graph. -/
def IsTotEnv (A ρ : ZFSet.{0}) : Prop :=
  IsFuncGraph ρ Ordinal.omega0.toZFSet ∧
    ∀ k ∈ Ordinal.omega0.toZFSet, ∀ b, GraphMaps ρ k b → b ∈ A

/-- Push a new value `y ∈ A` onto de Bruijn position `0`, shifting every `k ↦ k + 1`. -/
def IsTotEnvPush (A ρ y ρ' : ZFSet.{0}) : Prop :=
  IsTotEnv A ρ ∧ y ∈ A ∧ IsTotEnv A ρ' ∧
    GraphMaps ρ' (vnNat.{0} 0) y ∧
    ∀ k ∈ Ordinal.omega0.toZFSet, ∀ w,
      GraphMaps ρ k w → GraphMaps ρ' (insert k k) w

/-- Update named variable `v ∈ ω` in `ρ` to `y ∈ A`, keeping all other coordinates fixed. -/
def IsTotEnvUpdate (A ρ v y ρ' : ZFSet.{0}) : Prop :=
  IsTotEnv A ρ ∧ v ∈ Ordinal.omega0.toZFSet ∧ y ∈ A ∧ IsTotEnv A ρ' ∧
    GraphMaps ρ' v y ∧
    ∀ k ∈ Ordinal.omega0.toZFSet, k ≠ v → ∀ w,
      GraphMaps ρ k w → GraphMaps ρ' k w

/-- Canonical `ZFSet.{0}` graph of a Lean environment `e : ℕ → ZFSet.{0}` into `A`. -/
noncomputable def totEnvGraph (A : ZFSet.{0}) (e : ℕ → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ n : ℕ, p = ZFSet.pair (vnNat.{0} n) (e n))
    (ZFSet.vonNeumann (max Ordinal.omega0 A.rank + ((3 : ℕ) : Ordinal.{0})))

theorem mem_totEnvGraph_iff {A : ZFSet.{0}} {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ A)
    {p : ZFSet.{0}} :
    p ∈ totEnvGraph A e ↔ ∃ n : ℕ, p = ZFSet.pair (vnNat.{0} n) (e n) := by
  unfold totEnvGraph
  rw [ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨n, rfl⟩
    refine ⟨?_, n, rfl⟩
    rw [ZFSet.mem_vonNeumann]
    have hn : (vnNat.{0} n).rank < Ordinal.omega0 := by
      rw [rank_vnNat]
      exact Ordinal.lt_omega0.mpr ⟨n, rfl⟩
    exact rank_kpair_lt_of_lt
      (lt_of_lt_of_le hn (le_max_left _ _))
      (lt_of_lt_of_le (ZFSet.rank_lt_of_mem (he n)) (le_max_right _ _))

theorem graphMaps_totEnvGraph_iff {A : ZFSet.{0}} {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ A)
    {k w : ZFSet.{0}} :
    GraphMaps (totEnvGraph A e) k w ↔ ∃ n : ℕ, k = vnNat.{0} n ∧ w = e n := by
  rw [graphMaps_iff_pair_mem, mem_totEnvGraph_iff he]
  constructor
  · rintro ⟨n, heq⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨n, rfl, rfl⟩
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨n, rfl⟩

theorem graphMaps_totEnvGraph_vnNat_iff {A : ZFSet.{0}} {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ A)
    (n : ℕ) (w : ZFSet.{0}) :
    GraphMaps (totEnvGraph A e) (vnNat.{0} n) w ↔ w = e n := by
  rw [graphMaps_totEnvGraph_iff he]
  constructor
  · rintro ⟨m, hnm, rfl⟩
    have := vnNat_injective hnm
    subst this
    rfl
  · rintro rfl
    exact ⟨n, rfl, rfl⟩

theorem isTotEnv_totEnvGraph {A : ZFSet.{0}} {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ A) :
    IsTotEnv A (totEnvGraph A e) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases (mem_totEnvGraph_iff he).mp hp with ⟨n, rfl⟩
    exact ⟨vnNat.{0} n, e n, vnNat_mem_omega0_toZFSet n, isKuratowskiPair_iff.mpr rfl⟩
  · intro k hk
    rcases mem_omega0_toZFSet_iff.mp hk with ⟨n, rfl⟩
    refine ⟨e n, (graphMaps_totEnvGraph_vnNat_iff he n (e n)).mpr rfl, ?_⟩
    intro b' hb'
    exact (graphMaps_totEnvGraph_vnNat_iff he n b').mp hb'
  · intro k hk b hb
    rcases mem_omega0_toZFSet_iff.mp hk with ⟨n, rfl⟩
    rw [(graphMaps_totEnvGraph_vnNat_iff he n b).mp hb]
    exact he n

theorem isTotEnv_rank_le {A ρ : ZFSet.{0}} (hρ : IsTotEnv A ρ) :
    ρ.rank ≤ max Ordinal.omega0 A.rank + ((3 : ℕ) : Ordinal.{0}) := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  rcases hρ.1.1 p hp with ⟨a, b, haω, hk⟩
  have hpeq : p = ZFSet.pair a b := isKuratowskiPair_iff.mp hk
  have hbA : b ∈ A := hρ.2 a haω b ⟨p, hp, hk⟩
  rw [hpeq]
  exact rank_kpair_lt_of_lt
    (lt_of_lt_of_le (by rw [← rank_omega0_toZFSet]; exact ZFSet.rank_lt_of_mem haω) (le_max_left _ _))
    (lt_of_lt_of_le (ZFSet.rank_lt_of_mem hbA) (le_max_right _ _))

theorem totEnvGraph_mem_ambient {γ δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hγδ : γ < δ)
    (hωγ : Ordinal.omega0 ≤ γ) {A : ZFSet.{0}} (hA : A.rank ≤ γ)
    {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ A) :
    totEnvGraph A e ∈ ZFSet.vonNeumann δ := by
  apply mem_ambient_of_rank_le_add_nat hlim hγδ (c := 3)
  exact le_trans (isTotEnv_rank_le (isTotEnv_totEnvGraph he))
    (add_le_add_left (max_le hωγ hA) ((3 : ℕ) : Ordinal.{0}))

/-- Extensional equality of two total environments agreeing on every `vnNat n`. -/
theorem isTotEnv_ext {A ρ₁ ρ₂ : ZFSet.{0}} (h₁ : IsTotEnv A ρ₁) (h₂ : IsTotEnv A ρ₂)
    (hagree : ∀ n : ℕ, ∀ w, GraphMaps ρ₁ (vnNat.{0} n) w → GraphMaps ρ₂ (vnNat.{0} n) w) :
    ρ₁ = ρ₂ := by
  apply ZFSet.ext
  intro p
  constructor
  · intro hp
    rcases h₁.1.1 p hp with ⟨a, b, haω, hk⟩
    rcases mem_omega0_toZFSet_iff.mp haω with ⟨n, rfl⟩
    have hpeq : p = ZFSet.pair (vnNat.{0} n) b := isKuratowskiPair_iff.mp hk
    rw [hpeq]
    exact graphMaps_iff_pair_mem.mp (hagree n b ⟨p, hp, hk⟩)
  · intro hp
    rcases h₂.1.1 p hp with ⟨a, b, haω, hk⟩
    rcases mem_omega0_toZFSet_iff.mp haω with ⟨n, rfl⟩
    have hpeq : p = ZFSet.pair (vnNat.{0} n) b := isKuratowskiPair_iff.mp hk
    rcases h₁.1.2 (vnNat.{0} n) haω with ⟨b₁, hb₁, _⟩
    have hb₁₂ : GraphMaps ρ₂ (vnNat.{0} n) b₁ := hagree n b₁ hb₁
    rcases h₂.1.2 (vnNat.{0} n) haω with ⟨b₂, _, huniq⟩
    have hbeqb₁ : b = b₁ := (huniq b ⟨p, hp, hk⟩).trans (huniq b₁ hb₁₂).symm
    rw [hpeq, hbeqb₁]
    exact graphMaps_iff_pair_mem.mp hb₁

/-- Pushing `y` onto `totEnvGraph A e` uniquely determines the pushed environment graph. -/
def pushNatEnv (y : ZFSet.{0}) (e : ℕ → ZFSet.{0}) : ℕ → ZFSet.{0}
  | 0 => y
  | k + 1 => e k

theorem isTotEnvPush_totEnvGraph_iff {A : ZFSet.{0}} {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ A)
    {y ρ' : ZFSet.{0}} (hy : y ∈ A) :
    IsTotEnvPush A (totEnvGraph A e) y ρ' ↔ ρ' = totEnvGraph A (pushNatEnv y e) := by
  have he' : ∀ n, pushNatEnv y e n ∈ A := fun n => by
    cases n with
    | zero => exact hy
    | succ k => exact he k
  constructor
  · rintro ⟨_, _, hρ', h0, hstep⟩
    apply isTotEnv_ext hρ' (isTotEnv_totEnvGraph he')
    intro n w hnw
    cases n with
    | zero =>
        rcases hρ'.1.2 (vnNat.{0} 0) (vnNat_mem_omega0_toZFSet 0) with ⟨b, _, huniq⟩
        have hwy : w = y := (huniq w hnw).trans (huniq y h0).symm
        rw [hwy]
        exact (graphMaps_totEnvGraph_vnNat_iff he' 0 y).mpr rfl
    | succ k =>
        have hk : GraphMaps (totEnvGraph A e) (vnNat.{0} k) (e k) :=
          (graphMaps_totEnvGraph_vnNat_iff he k (e k)).mpr rfl
        have hk' : GraphMaps ρ' (vnNat.{0} (k + 1)) (e k) := by
          rw [vnNat_succ_eq_insert]
          exact hstep (vnNat.{0} k) (vnNat_mem_omega0_toZFSet k) (e k) hk
        rcases hρ'.1.2 (vnNat.{0} (k + 1)) (vnNat_mem_omega0_toZFSet (k + 1)) with ⟨b, _, huniq⟩
        have hwe : w = e k := (huniq w hnw).trans (huniq (e k) hk').symm
        rw [hwe]
        exact (graphMaps_totEnvGraph_vnNat_iff he' (k + 1) (e k)).mpr rfl
  · rintro rfl
    refine ⟨isTotEnv_totEnvGraph he, hy, isTotEnv_totEnvGraph he',
      (graphMaps_totEnvGraph_vnNat_iff he' 0 y).mpr rfl, ?_⟩
    intro k hk w hkw
    rcases mem_omega0_toZFSet_iff.mp hk with ⟨n, rfl⟩
    have hwe : w = e n := (graphMaps_totEnvGraph_vnNat_iff he n w).mp hkw
    rw [← vnNat_succ_eq_insert, hwe]
    exact (graphMaps_totEnvGraph_vnNat_iff he' (n + 1) (e n)).mpr rfl

theorem isTotEnvUpdate_totEnvGraph_iff {A : ZFSet.{0}} {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ A)
    {v : ℕ} {y ρ' : ZFSet.{0}} (hy : y ∈ A) :
    IsTotEnvUpdate A (totEnvGraph A e) (vnNat.{0} v) y ρ' ↔
      ρ' = totEnvGraph A (Function.update e v y) := by
  have he' : ∀ n, Function.update e v y n ∈ A := fun n => by
    by_cases hnv : n = v
    · subst hnv; simp [Function.update_self, hy]
    · simp [Function.update_of_ne hnv, he n]
  constructor
  · rintro ⟨_, _, _, hρ', hv, hother⟩
    apply isTotEnv_ext hρ' (isTotEnv_totEnvGraph he')
    intro n w hnw
    by_cases hnv : n = v
    · subst hnv
      rcases hρ'.1.2 (vnNat.{0} n) (vnNat_mem_omega0_toZFSet n) with ⟨b, _, huniq⟩
      have hwy : w = y := (huniq w hnw).trans (huniq y hv).symm
      rw [hwy]
      exact (graphMaps_totEnvGraph_vnNat_iff he' n y).mpr (by simp [Function.update_self])
    · have hne : vnNat.{0} n ≠ vnNat.{0} v := fun h => hnv (vnNat_injective h)
      have hn : GraphMaps (totEnvGraph A e) (vnNat.{0} n) (e n) :=
        (graphMaps_totEnvGraph_vnNat_iff he n (e n)).mpr rfl
      have hn' : GraphMaps ρ' (vnNat.{0} n) (e n) :=
        hother (vnNat.{0} n) (vnNat_mem_omega0_toZFSet n) hne (e n) hn
      rcases hρ'.1.2 (vnNat.{0} n) (vnNat_mem_omega0_toZFSet n) with ⟨b, _, huniq⟩
      have hwe : w = e n := (huniq w hnw).trans (huniq (e n) hn').symm
      rw [hwe]
      exact (graphMaps_totEnvGraph_vnNat_iff he' n (e n)).mpr (by simp [Function.update_of_ne hnv])
  · rintro rfl
    refine ⟨isTotEnv_totEnvGraph he, vnNat_mem_omega0_toZFSet v, hy, isTotEnv_totEnvGraph he',
      (graphMaps_totEnvGraph_vnNat_iff he' v y).mpr (by simp [Function.update_self]), ?_⟩
    intro k hk hkv w hkw
    rcases mem_omega0_toZFSet_iff.mp hk with ⟨n, rfl⟩
    have hnv : n ≠ v := fun h => hkv (by rw [h])
    have hwe : w = e n := (graphMaps_totEnvGraph_vnNat_iff he n w).mp hkw
    rw [hwe]
    exact (graphMaps_totEnvGraph_vnNat_iff he' n (e n)).mpr (by simp [Function.update_of_ne hnv])

/-! ## Signed Truth Tables `G ⊆ {0, 1} × ω × FuncSet(ω, A)` (Astra P0-5, §5.3) -/

/-- A signed truth entry `⟨b, ⟨c, ρ⟩⟩` with `b ∈ {0, 1}`, formula code `c`, and env `ρ`. -/
noncomputable def signedEntry (b c : ℕ) (ρ : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.pair (vnNat.{0} b) (ZFSet.pair (vnNat.{0} c) ρ)

theorem signedEntry_inj {b₁ c₁ b₂ c₂ : ℕ} {ρ₁ ρ₂ : ZFSet.{0}}
    (h : signedEntry b₁ c₁ ρ₁ = signedEntry b₂ c₂ ρ₂) :
    b₁ = b₂ ∧ c₁ = c₂ ∧ ρ₁ = ρ₂ := by
  unfold signedEntry at h
  rcases ZFSet.pair_inj.mp h with ⟨hb, hcr⟩
  rcases ZFSet.pair_inj.mp hcr with ⟨hc, hρ⟩
  exact ⟨vnNat_injective hb, vnNat_injective hc, hρ⟩

theorem rank_signedEntry_lt {A ρ : ZFSet.{0}} (hρ : IsTotEnv A ρ) (b c : ℕ) :
    (signedEntry b c ρ).rank < max Ordinal.omega0 A.rank + ((8 : ℕ) : Ordinal.{0}) := by
  set α := max Ordinal.omega0 A.rank
  have hρr : ρ.rank ≤ α + ((3 : ℕ) : Ordinal.{0}) := isTotEnv_rank_le hρ
  have hcr : (vnNat.{0} c).rank ≤ α + ((3 : ℕ) : Ordinal.{0}) := by
    rw [rank_vnNat]
    exact le_trans (le_of_lt (Ordinal.lt_omega0.mpr ⟨c, rfl⟩)) (le_trans (le_max_left _ _) le_self_add)
  have hpair1 : (ZFSet.pair (vnNat.{0} c) ρ).rank ≤ α + ((5 : ℕ) : Ordinal.{0}) := by
    calc
      (ZFSet.pair (vnNat.{0} c) ρ).rank ≤ (α + ((3 : ℕ) : Ordinal.{0})) + (2 : Ordinal.{0}) :=
        rank_kpair_le hcr hρr
      _ = α + ((5 : ℕ) : Ordinal.{0}) := by
        rw [add_assoc, show ((3 : ℕ) : Ordinal.{0}) + (2 : Ordinal.{0}) = ((5 : ℕ) : Ordinal.{0}) by
          rw [show (2 : Ordinal.{0}) = ((2 : ℕ) : Ordinal.{0}) from rfl, ← Nat.cast_add]]
  have hbr : (vnNat.{0} b).rank ≤ α + ((5 : ℕ) : Ordinal.{0}) := by
    rw [rank_vnNat]
    exact le_trans (le_of_lt (Ordinal.lt_omega0.mpr ⟨b, rfl⟩)) (le_trans (le_max_left _ _) le_self_add)
  have hpair2 : (signedEntry b c ρ).rank ≤ α + ((7 : ℕ) : Ordinal.{0}) := by
    calc
      (signedEntry b c ρ).rank ≤ (α + ((5 : ℕ) : Ordinal.{0})) + (2 : Ordinal.{0}) :=
        rank_kpair_le hbr hpair1
      _ = α + ((7 : ℕ) : Ordinal.{0}) := by
        rw [add_assoc, show ((5 : ℕ) : Ordinal.{0}) + (2 : Ordinal.{0}) = ((7 : ℕ) : Ordinal.{0}) by
          rw [show (2 : Ordinal.{0}) = ((2 : ℕ) : Ordinal.{0}) from rfl, ← Nat.cast_add]]
  exact lt_of_le_of_lt hpair2 (rank_lt_add_nat_succ (α := α) 7)

/-- Canonical ambient signed truth table for a predicate `P : ℕ → ZFSet.{0} → Prop`
over `IsTotEnv A ρ` (living in `V_{max ω (rank A) + 9} ⊆ V_δ`). -/
noncomputable def signedTable (A : ZFSet.{0}) (P : ℕ → ZFSet.{0} → Prop) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ (b c : ℕ) (ρ : ZFSet.{0}),
      IsTotEnv A ρ ∧ p = signedEntry b c ρ ∧
      ((b = 1 ∧ P c ρ) ∨ (b = 0 ∧ ¬ P c ρ)))
    (ZFSet.vonNeumann (max Ordinal.omega0 A.rank + ((8 : ℕ) : Ordinal.{0})))

theorem signedEntry_mem_signedTable_iff {A : ZFSet.{0}} {P : ℕ → ZFSet.{0} → Prop}
    {b c : ℕ} {ρ : ZFSet.{0}} (hρ : IsTotEnv A ρ) :
    signedEntry b c ρ ∈ signedTable A P ↔ (b = 1 ∧ P c ρ) ∨ (b = 0 ∧ ¬ P c ρ) := by
  unfold signedTable
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, b', c', ρ', _, heq, hP⟩
    rcases signedEntry_inj heq with ⟨rfl, rfl, rfl⟩
    exact hP
  · intro hP
    refine ⟨ZFSet.mem_vonNeumann.mpr (rank_signedEntry_lt hρ b c), b, c, ρ, hρ, rfl, hP⟩

theorem signedTable_mem_ambient {γ δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hγδ : γ < δ)
    (hωγ : Ordinal.omega0 ≤ γ) {A : ZFSet.{0}} (hA : A.rank ≤ γ)
    (P : ℕ → ZFSet.{0} → Prop) :
    signedTable A P ∈ ZFSet.vonNeumann δ := by
  apply mem_ambient_of_rank_le_add_nat hlim hγδ (c := 8)
  rw [ZFSet.rank_le_iff]
  intro p hp
  have hlt := ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1
  exact lt_of_lt_of_le hlt (add_le_add_left (max_le hωγ hA) ((8 : ℕ) : Ordinal.{0}))

/-! ## Astra §7.2 Ambient Membership Certificates for Garden Objects -/

/-- The `ZFSet.{0}` graph of a layerwise function `Θ : A_α → A_α` (`α < ε₀`). -/
noncomputable def thetaGraph (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (Θ : ZFSet.{0} → ZFSet.{0}) : ZFSet.{0} :=
  graphOfFn (gardenU h α) (gardenU h α) Θ

theorem thetaGraph_mem_ambient {h : ∃ κ : Ordinal.{0}, TI κ} {δ : Ordinal.{0}}
    (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {α : Ordinal.{0}} (hα : α < eps0) (Θ : ZFSet.{0} → ZFSet.{0}) :
    thetaGraph h α Θ ∈ ZFSet.vonNeumann δ := by
  have hA : (gardenU h α).rank ≤ kappaEps0 h := by
    rw [gardenU, ZFSet.rank_vonNeumann]
    exact le_of_lt (inaccOrd_lt_kappaEps0 h hα)
  exact graphOfFn_mem_ambient hlim hKδ hA hA Θ

/-- Any strict well-order `R` on `V_K` belongs to every limit `V_δ` with `K < δ`. -/
theorem wellOrder_mem_ambient {h : ∃ κ : Ordinal.{0}, TI κ} {δ : Ordinal.{0}}
    (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {R : ZFSet.{0}} (hR : IsStrictWellOrderOn R (gardenAmbientU h)) :
    R ∈ ZFSet.vonNeumann δ := by
  have hA : (gardenAmbientU h).rank ≤ kappaEps0 h := by
    unfold gardenAmbientU
    rw [ZFSet.rank_vonNeumann]
  exact rel_mem_ambient hlim hKδ hA hA hR.1

/-- The entire layerwise family `{⟨α, graph(Θ_α)⟩ | α < ε₀}` as a single `ZFSet.{0}` in `V_δ`. -/
noncomputable def layerFamilyGraph (h : ∃ κ : Ordinal.{0}, TI κ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ α < eps0, p = ZFSet.pair α.toZFSet (thetaGraph h α (Θ_fam α)))
    (ZFSet.vonNeumann (kappaEps0 h + ((6 : ℕ) : Ordinal.{0})))

theorem mem_layerFamilyGraph_iff {h : ∃ κ : Ordinal.{0}, TI κ}
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) {p : ZFSet.{0}} :
    p ∈ layerFamilyGraph h Θ_fam ↔
      ∃ α < eps0, p = ZFSet.pair α.toZFSet (thetaGraph h α (Θ_fam α)) := by
  unfold layerFamilyGraph
  rw [ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨α, hα, rfl⟩
    refine ⟨?_, α, hα, rfl⟩
    rw [ZFSet.mem_vonNeumann]
    have hαr : α.toZFSet.rank < kappaEps0 h + ((3 : ℕ) : Ordinal.{0}) := by
      rw [Ordinal.rank_toZFSet]
      exact lt_of_lt_of_le (lt_trans hα (eps0_lt_kappaEps0 h)) le_self_add
    have hgr : (thetaGraph h α (Θ_fam α)).rank < kappaEps0 h + ((3 : ℕ) : Ordinal.{0}) := by
      have h1 := graphOfFn_rank_le (gardenU h α) (gardenU h α) (Θ_fam α)
      have hU : (gardenU h α).rank < kappaEps0 h := by
        rw [gardenU, ZFSet.rank_vonNeumann]
        exact inaccOrd_lt_kappaEps0 h hα
      have hmax : max (gardenU h α).rank (gardenU h α).rank = (gardenU h α).rank := max_self _
      rw [hmax] at h1
      have hltK := rank_lt_limit_of_le_add_nat (kappaEps0_isSuccLimit h) hU h1
      exact lt_of_lt_of_le hltK le_self_add
    have h6 : (kappaEps0 h + ((3 : ℕ) : Ordinal.{0})) + ((3 : ℕ) : Ordinal.{0}) =
        kappaEps0 h + ((6 : ℕ) : Ordinal.{0}) := by
      rw [add_assoc, show ((3 : ℕ) : Ordinal.{0}) + ((3 : ℕ) : Ordinal.{0}) = ((6 : ℕ) : Ordinal.{0}) by
        rw [show (6 : ℕ) = 3 + 3 from rfl, Nat.cast_add]]
    rw [← h6]
    exact rank_kpair_lt_of_lt hαr hgr

theorem layerFamilyGraph_mem_ambient {h : ∃ κ : Ordinal.{0}, TI κ} {δ : Ordinal.{0}}
    (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    (Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}) :
    layerFamilyGraph h Θ_fam ∈ ZFSet.vonNeumann δ := by
  apply mem_ambient_of_rank_le_add_nat hlim hKδ (c := 6)
  rw [ZFSet.rank_le_iff]
  intro p hp
  exact ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1

end Kether.Garden
