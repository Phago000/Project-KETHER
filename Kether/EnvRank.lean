/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.ComputableRepresent
public import Kether.SyntaxPrimrec

/-!
# Uniform environment graphs, finite-rank truth sets and environment formulas

This file develops the semantic layer for the internalized satisfaction
construction.  It defines canonical finite environment graphs over a rank
model, the predicates `IsEnvGraph` and `IsPushEnv` characterizing them
extensionally, rank bounds giving a uniform additive slack of six, and the
finite-rank truth set `truthSet`.

On the object-language side it introduces computable formula constructors for
numerals (`natConstAt`), tagged pairing (`tagPairAt`), environment graphs
(`isEnvGraphAt`) and environment pushing (`isPushEnvAt`), with exact
rank-model semantics for arbitrary aliases of the variables.
-/

@[expose] public section

namespace Kether

universe u

/-! ## Semantic layer: canonical finite environment graphs -/

/-- The canonical environment graph over `a` and `env`: it contains the pair
`⟨0, a⟩` together with `⟨i+1, env i⟩` for each `i : Fin d`, and nothing else. -/
noncomputable def envGraph {β : Ordinal.{u}} :
    (d : ℕ) → RankModel β → (Fin d → RankModel β) → ZFSet.{u}
  | 0, a, _ => {ZFSet.pair (vnNat 0) a.val}
  | d + 1, a, env =>
      insert
        (ZFSet.pair (vnNat (d + 1)) (env (Fin.last d)).val)
        (envGraph d a (Fin.init env))

/-- Membership in the canonical environment graph. -/
theorem mem_envGraph_iff {β : Ordinal.{u}} {d : ℕ} {a : RankModel β}
    {env : Fin d → RankModel β} {p : ZFSet.{u}} :
    p ∈ envGraph d a env ↔
      p = ZFSet.pair (vnNat 0) a.val ∨
        ∃ i : Fin d, p = ZFSet.pair (vnNat (i.val + 1)) (env i).val := by
  induction d generalizing a with
  | zero =>
      simp only [envGraph, ZFSet.mem_singleton]
      constructor
      · intro h
        exact Or.inl h
      · rintro (h | ⟨i, -⟩)
        · exact h
        · exact Fin.elim0 i
  | succ d ih =>
      rw [envGraph]
      simp only [ZFSet.mem_insert_iff]
      constructor
      · rintro (hp | hp)
        · refine Or.inr ⟨Fin.last d, ?_⟩
          simpa using hp
        · rcases ih.mp hp with hp | ⟨i, hi⟩
          · exact Or.inl hp
          · refine Or.inr ⟨i.castSucc, ?_⟩
            exact hi
      · rintro (hp | ⟨i, hi⟩)
        · exact Or.inr (ih.mpr (Or.inl hp))
        · revert hi
          refine Fin.lastCases ?_ ?_ i
          · intro hi
            left
            simpa using hi
          · intro j hi
            right
            apply ih.mpr
            refine Or.inr ⟨j, ?_⟩
            exact hi

/-- The pair at key `0` belongs to the environment graph. -/
theorem pair_zero_mem_envGraph {β : Ordinal.{u}} {d : ℕ} (a : RankModel β)
    (env : Fin d → RankModel β) :
    ZFSet.pair (vnNat 0) a.val ∈ envGraph d a env :=
  mem_envGraph_iff.mpr (Or.inl rfl)

/-- The pair at key `i+1` belongs to the environment graph. -/
theorem pair_succ_mem_envGraph {β : Ordinal.{u}} {d : ℕ} (a : RankModel β)
    (env : Fin d → RankModel β) (i : Fin d) :
    ZFSet.pair (vnNat (i.val + 1)) (env i).val ∈ envGraph d a env :=
  mem_envGraph_iff.mpr (Or.inr ⟨i, rfl⟩)

/-- Membership of a pair with a natural-number key in the environment graph. -/
theorem pair_vnNat_mem_envGraph_iff {β : Ordinal.{u}} {d : ℕ} {a : RankModel β}
    {env : Fin d → RankModel β} {k : ℕ} {w : ZFSet.{u}} :
    ZFSet.pair (vnNat k) w ∈ envGraph d a env ↔
      (k = 0 ∧ w = a.val) ∨ ∃ j : Fin d, k = j.val + 1 ∧ w = (env j).val := by
  rw [mem_envGraph_iff]
  constructor
  · rintro (h | ⟨i, h⟩)
    · have hk : vnNat k = vnNat 0 := (ZFSet.pair_inj.mp h).1
      have hw : w = a.val := (ZFSet.pair_inj.mp h).2
      exact Or.inl ⟨vnNat_injective hk, hw⟩
    · have hk : vnNat k = vnNat (i.val + 1) := (ZFSet.pair_inj.mp h).1
      have hw : w = (env i).val := (ZFSet.pair_inj.mp h).2
      exact Or.inr ⟨i, vnNat_injective hk, hw⟩
  · rintro (⟨hk, hw⟩ | ⟨i, hk, hw⟩)
    · left
      rw [hk, hw]
    · right
      refine ⟨i, ?_⟩
      rw [hk, hw]

/-- The environment graph codes the value of every well-scoped variable at its
canonical key `codeVar v`. -/
theorem pair_codeVar_mem_envGraph {β : Ordinal.{u}} {d : ℕ} {a : RankModel β}
    {env : Fin d → RankModel β} (v : Var) (hv : WellScopedVar d v = true)
    (w : ZFSet.{u}) :
    ZFSet.pair (vnNat (codeVar v)) w ∈ envGraph d a env ↔
      w = (EvalVar v hv a env).val := by
  rw [pair_vnNat_mem_envGraph_iff]
  cases v with
  | x =>
      simp only [codeVar, EvalVar]
      constructor
      · rintro (⟨-, hw⟩ | ⟨j, hj, -⟩)
        · exact hw
        · omega
      · intro hw
        exact Or.inl ⟨trivial, hw⟩
  | b i =>
      have hi : i.toNat < d := by
        simpa only [WellScopedVar, decide_eq_true_eq] using hv
      simp only [codeVar, EvalVar]
      constructor
      · rintro (⟨h0, -⟩ | ⟨j, hk, hw⟩)
        · omega
        · have hj : j.val = i.toNat := by omega
          have hj' : j = ⟨i.toNat, hi⟩ := Fin.ext hj
          subst hj'
          exact hw
      · intro hw
        refine Or.inr ⟨⟨i.toNat, hi⟩, rfl, ?_⟩
        simpa only using hw

/-- An extensional environment graph over `M` with `d+1` keys `0, …, d`: every
element is a pair `⟨vnNat k, w⟩` with `k < d+1` and `w ∈ M`, and every such key
has a unique value in `M`. -/
def IsEnvGraph (M : ZFSet.{u}) (d : ℕ) (e : ZFSet.{u}) : Prop :=
  (∀ p : ZFSet.{u}, p ∈ e →
    ∃ k : ℕ, k < d + 1 ∧ ∃ w : ZFSet.{u}, w ∈ M ∧ p = ZFSet.pair (vnNat k) w) ∧
  (∀ k : ℕ, k < d + 1 →
    ∃ w : ZFSet.{u}, w ∈ M ∧ ZFSet.pair (vnNat k) w ∈ e ∧
      ∀ w' : ZFSet.{u}, w' ∈ M → ZFSet.pair (vnNat k) w' ∈ e → w' = w)

/-- The graph `e'` is obtained from `e` by pushing `y` at key `1`, keeping the
value at key `0` and shifting every bound-variable key `k ≥ 1` to `k+1`. -/
def IsPushEnv (M : ZFSet.{u}) (d : ℕ) (e y e' : ZFSet.{u}) : Prop :=
  IsEnvGraph M d e ∧ y ∈ M ∧ IsEnvGraph M (d + 1) e' ∧
    (∀ w : ZFSet.{u}, ZFSet.pair (vnNat 0) w ∈ e →
      ZFSet.pair (vnNat 0) w ∈ e') ∧
    ZFSet.pair (vnNat 1) y ∈ e' ∧
    (∀ k : ℕ, 1 ≤ k → k < d + 1 → ∀ w : ZFSet.{u},
      ZFSet.pair (vnNat k) w ∈ e → ZFSet.pair (vnNat (k + 1)) w ∈ e')

theorem IsPushEnv.envGraph_left {M : ZFSet.{u}} {d : ℕ} {e y e' : ZFSet.{u}}
    (h : IsPushEnv M d e y e') : IsEnvGraph M d e := h.1

theorem IsPushEnv.mem_y {M : ZFSet.{u}} {d : ℕ} {e y e' : ZFSet.{u}}
    (h : IsPushEnv M d e y e') : y ∈ M := h.2.1

theorem IsPushEnv.envGraph_right {M : ZFSet.{u}} {d : ℕ} {e y e' : ZFSet.{u}}
    (h : IsPushEnv M d e y e') : IsEnvGraph M (d + 1) e' := h.2.2.1

theorem IsPushEnv.mem_zero {M : ZFSet.{u}} {d : ℕ} {e y e' : ZFSet.{u}}
    (h : IsPushEnv M d e y e') :
    ∀ w : ZFSet.{u}, ZFSet.pair (vnNat 0) w ∈ e →
      ZFSet.pair (vnNat 0) w ∈ e' := h.2.2.2.1

theorem IsPushEnv.mem_one {M : ZFSet.{u}} {d : ℕ} {e y e' : ZFSet.{u}}
    (h : IsPushEnv M d e y e') : ZFSet.pair (vnNat 1) y ∈ e' := h.2.2.2.2.1

theorem IsPushEnv.mem_shift {M : ZFSet.{u}} {d : ℕ} {e y e' : ZFSet.{u}}
    (h : IsPushEnv M d e y e') :
    ∀ k : ℕ, 1 ≤ k → k < d + 1 → ∀ w : ZFSet.{u},
      ZFSet.pair (vnNat k) w ∈ e → ZFSet.pair (vnNat (k + 1)) w ∈ e' :=
  h.2.2.2.2.2

/-- Existence of the value at a key of an environment graph. -/
theorem IsEnvGraph.exists_pair {M : ZFSet.{u}} {d : ℕ} {e : ZFSet.{u}}
    (h : IsEnvGraph M d e) {k : ℕ} (hk : k < d + 1) :
    ∃ w : ZFSet.{u}, w ∈ M ∧ ZFSet.pair (vnNat k) w ∈ e := by
  obtain ⟨w, hwM, hwe, -⟩ := h.2 k hk
  exact ⟨w, hwM, hwe⟩

/-- Uniqueness of the value at a key of an environment graph. -/
theorem IsEnvGraph.unique_value {M : ZFSet.{u}} {d : ℕ} {e : ZFSet.{u}}
    (h : IsEnvGraph M d e) {k : ℕ} (hk : k < d + 1) {w w' : ZFSet.{u}}
    (hw : w ∈ M) (hw' : w' ∈ M)
    (he : ZFSet.pair (vnNat k) w ∈ e) (he' : ZFSet.pair (vnNat k) w' ∈ e) :
    w = w' := by
  obtain ⟨u, -, -, huniq⟩ := h.2 k hk
  exact (huniq w hw he).trans (huniq w' hw' he').symm

theorem isEnvGraph_envGraph {β : Ordinal.{u}} {d : ℕ} (a : RankModel β)
    (env : Fin d → RankModel β) :
    IsEnvGraph (ZFSet.vonNeumann β) d (envGraph d a env) := by
  constructor
  · intro p hp
    rcases mem_envGraph_iff.mp hp with rfl | ⟨i, rfl⟩
    · refine ⟨0, by omega, a.val, a.property, rfl⟩
    · refine ⟨i.val + 1, by omega, (env i).val, (env i).property, rfl⟩
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨a.val, a.property, pair_zero_mem_envGraph a env, ?_⟩
      intro w' hw' hmem
      rcases (pair_vnNat_mem_envGraph_iff.mp hmem) with ⟨-, rfl⟩ | ⟨j, hj, -⟩
      · rfl
      · omega
    · have hkpos : 1 ≤ k := by omega
      let j : Fin d := ⟨k - 1, by omega⟩
      have hjval : j.val + 1 = k := by simp only [j]; omega
      refine ⟨(env j).val, (env j).property, ?_, ?_⟩
      · simpa only [hjval] using pair_succ_mem_envGraph a env j
      · intro w' hw' hmem
        rcases (pair_vnNat_mem_envGraph_iff.mp hmem) with ⟨hk0', -⟩ | ⟨i, hi, hw'⟩
        · omega
        · have hij : i = j := Fin.ext (by omega)
          subst hij
          exact hw'

/-- Extensional environment graphs over `V_β` are exactly the canonical graphs
`envGraph d a env`. -/
theorem isEnvGraph_iff_exists_env {β : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    {d : ℕ} {e : ZFSet.{u}} :
    IsEnvGraph (ZFSet.vonNeumann β) d e ↔
      ∃ (a : RankModel β) (env : Fin d → RankModel β), e = envGraph d a env := by
  have _ := hβ
  classical
  constructor
  · intro he
    have h0 := he.exists_pair (d := d) (k := 0) (by omega)
    obtain ⟨w0, hw0M, hw0e⟩ := h0
    have hk : ∀ i : Fin d, ∃ w : ZFSet.{u},
        w ∈ ZFSet.vonNeumann β ∧
          ZFSet.pair (vnNat (i.val + 1)) w ∈ e := by
      intro i
      exact he.exists_pair (by omega)
    choose w hwM hwe using hk
    let a : RankModel β := ⟨w0, hw0M⟩
    let env : Fin d → RankModel β := fun i => ⟨w i, hwM i⟩
    refine ⟨a, env, ?_⟩
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      rcases he.1 p hp with ⟨k, hk, w', hw'M, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hw' : w' = w0 :=
          he.unique_value (by omega) hw'M hw0M hp hw0e
        subst hw'
        rw [mem_envGraph_iff]
        exact Or.inl rfl
      · have hkpos : 1 ≤ k := by omega
        let j : Fin d := ⟨k - 1, by omega⟩
        have hjval : j.val + 1 = k := by simp only [j]; omega
        have hmem1 : ZFSet.pair (vnNat (j.val + 1)) w' ∈ e := by
          simpa only [hjval] using hp
        have hw' : w' = w j :=
          he.unique_value (by omega) hw'M (hwM j) hmem1 (hwe j)
        subst hw'
        rw [mem_envGraph_iff]
        refine Or.inr ⟨j, ?_⟩
        simp only [hjval]
        rfl
    · intro hp
      rcases mem_envGraph_iff.mp hp with rfl | ⟨i, rfl⟩
      · exact hw0e
      · exact hwe i
  · rintro ⟨a, env, rfl⟩
    exact isEnvGraph_envGraph a env

/-- Pushing `y` onto a canonical environment graph gives the canonical graph of
`pushEnv y env`, keeping the value at key `0`. -/
theorem isPushEnv_envGraph {β : Ordinal.{u}} {d : ℕ} (a : RankModel β)
    (env : Fin d → RankModel β) (y : RankModel β) :
    IsPushEnv (ZFSet.vonNeumann β) d (envGraph d a env) y.val
      (envGraph (d + 1) a (pushEnv y env)) := by
  refine ⟨isEnvGraph_envGraph a env, y.property, isEnvGraph_envGraph a (pushEnv y env),
    ?_, ?_, ?_⟩
  · intro w hw
    rcases (pair_vnNat_mem_envGraph_iff.mp hw) with ⟨-, rfl⟩ | ⟨j, hj, -⟩
    · exact pair_zero_mem_envGraph a (pushEnv y env)
    · omega
  · have h1 : ZFSet.pair (vnNat 1) y.val =
        ZFSet.pair (vnNat ((0 : Fin (d + 1)).val + 1)) ((pushEnv y env) 0).val := by
      simp
    rw [h1]
    exact pair_succ_mem_envGraph a (pushEnv y env) (0 : Fin (d + 1))
  · intro k hk1 hkd w hw
    have hk0 : k ≠ 0 := by omega
    rcases (pair_vnNat_mem_envGraph_iff.mp hw) with ⟨hk', -⟩ | ⟨j, hj, rfl⟩
    · omega
    · have hk' : k = j.val + 1 := hj
      have h1 : ZFSet.pair (vnNat (k + 1)) (env j).val =
          ZFSet.pair (vnNat ((Fin.succ j).val + 1))
            ((pushEnv y env) (Fin.succ j)).val := by
        have hjd : j.val < d := j.isLt
        have hidx : k + 1 = (Fin.succ j).val + 1 := by
          simp only [Fin.val_succ]
          omega
        rw [hidx, pushEnv_succ]
      rw [h1]
      exact pair_succ_mem_envGraph a (pushEnv y env) (Fin.succ j)

/-- Any member of a push extension is also a member of every other push
extension of the same environment graph. -/
theorem isPushEnv_mem_of_mem {M : ZFSet.{u}} {d : ℕ} {e y e₁ e₂ : ZFSet.{u}}
    (h₁ : IsPushEnv M d e y e₁) (h₂ : IsPushEnv M d e y e₂)
    {p : ZFSet.{u}} (hp : p ∈ e₁) : p ∈ e₂ := by
  rcases h₁.envGraph_right.1 p hp with ⟨k, hk, w, hwM, rfl⟩
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨u, huM, hue⟩ := h₁.envGraph_left.exists_pair (k := 0) (by omega)
    have hue1 : ZFSet.pair (vnNat 0) u ∈ e₁ := h₁.mem_zero u hue
    have hw : w = u :=
      h₁.envGraph_right.unique_value (by omega) hwM huM hp hue1
    rw [hw]
    exact h₂.mem_zero u hue
  · by_cases hk1 : k = 1
    · subst hk1
      have hyM : y ∈ M := h₁.mem_y
      have hpair1 : ZFSet.pair (vnNat 1) y ∈ e₁ := h₁.mem_one
      obtain ⟨u, huM, hue, huniq⟩ := h₁.envGraph_right.2 1 (by omega)
      have hw : w = y := (huniq w hwM hp).trans (huniq y hyM hpair1).symm
      rw [hw]
      exact h₂.mem_one
    · have hk2 : 2 ≤ k := by omega
      let j : ℕ := k - 1
      have hj1 : 1 ≤ j := by omega
      have hjd : j < d + 1 := by omega
      have hjk : j + 1 = k := by omega
      obtain ⟨u, huM, hue⟩ := h₁.envGraph_left.exists_pair (k := j) hjd
      have hm1 : ZFSet.pair (vnNat k) u ∈ e₁ := by
        have h := h₁.mem_shift j hj1 hjd u hue
        simpa only [hjk] using h
      have hw : w = u :=
        h₁.envGraph_right.unique_value hk hwM huM hp hm1
      have hm2 : ZFSet.pair (vnNat k) u ∈ e₂ := by
        have h := h₂.mem_shift j hj1 hjd u hue
        simpa only [hjk] using h
      rw [hw]
      exact hm2

/-- The push extension of an environment graph is unique. -/
theorem isPushEnv_unique {M : ZFSet.{u}} {d : ℕ} {e y e₁ e₂ : ZFSet.{u}}
    (h₁ : IsPushEnv M d e y e₁) (h₂ : IsPushEnv M d e y e₂) : e₁ = e₂ := by
  apply ZFSet.ext
  intro p
  exact ⟨isPushEnv_mem_of_mem h₁ h₂, isPushEnv_mem_of_mem h₂ h₁⟩

/-- Extensional push environments over `V_β` are exactly canonical pushes. -/
theorem isPushEnv_envGraph_iff {β : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    {d : ℕ} {e y e' : ZFSet.{u}} (hy : y ∈ ZFSet.vonNeumann β) :
    IsPushEnv (ZFSet.vonNeumann β) d e y e' ↔
      ∃ (a : RankModel β) (env : Fin d → RankModel β),
        e = envGraph d a env ∧
          e' = envGraph (d + 1) a (pushEnv ⟨y, hy⟩ env) := by
  constructor
  · rintro ⟨he, -, he', hm0, hm1, hm2⟩
    obtain ⟨a, env, rfl⟩ := (isEnvGraph_iff_exists_env hβ).mp he
    refine ⟨a, env, rfl, ?_⟩
    -- both `e'` and the canonical push are push extensions of the same graph
    have hpush := isPushEnv_envGraph (β := β) (d := d) a env ⟨y, hy⟩
    exact isPushEnv_unique
      ⟨isEnvGraph_envGraph a env, hy, he', hm0, hm1, hm2⟩ hpush
  · rintro ⟨a, env, rfl, rfl⟩
    exact isPushEnv_envGraph a env ⟨y, hy⟩

private theorem two_lt_three : (2 : Ordinal.{u}) < 3 := by
  have h : ((2 : ℕ) : Ordinal.{u}) < ((3 : ℕ) : Ordinal.{u}) := Nat.cast_lt.mpr (by decide)
  simpa using h

private theorem four_lt_five : (4 : Ordinal.{u}) < 5 := by
  have h : ((4 : ℕ) : Ordinal.{u}) < ((5 : ℕ) : Ordinal.{u}) := Nat.cast_lt.mpr (by decide)
  simpa using h

private theorem five_lt_six : (5 : Ordinal.{u}) < 6 := by
  have h : ((5 : ℕ) : Ordinal.{u}) < ((6 : ℕ) : Ordinal.{u}) := Nat.cast_lt.mpr (by decide)
  simpa using h

private theorem two_add_two_eq_four : (2 : Ordinal.{u}) + 2 = 4 := by
  have h : ((2 : ℕ) : Ordinal.{u}) + ((2 : ℕ) : Ordinal.{u}) = ((4 : ℕ) : Ordinal.{u}) := by
    rw [← Nat.cast_add]
  simpa using h

/-- The rank of a Kuratowski pair is at most the maximum of the two ranks plus two. -/
theorem rank_pair_le_add_two (x y : ZFSet.{u}) :
    ZFSet.rank (ZFSet.pair x y) ≤ max (ZFSet.rank x) (ZFSet.rank y) + 2 := by
  rw [ZFSet.rank_le_iff]
  intro z hz
  have hz' : z = {x} ∨ z = {x, y} := by
    simpa only [ZFSet.pair, ZFSet.mem_pair] using hz
  have hlt : max (ZFSet.rank x) (ZFSet.rank y) + 1 <
      max (ZFSet.rank x) (ZFSet.rank y) + 2 := add_lt_add_right one_lt_two _
  have hx : ZFSet.rank x + 1 < max (ZFSet.rank x) (ZFSet.rank y) + 2 :=
    (add_le_add_left (le_max_left _ _) 1).trans_lt hlt
  have hy : ZFSet.rank y + 1 < max (ZFSet.rank x) (ZFSet.rank y) + 2 :=
    (add_le_add_left (le_max_right _ _) 1).trans_lt hlt
  rcases hz' with rfl | rfl
  · rw [ZFSet.rank_singleton, Order.succ_eq_add_one]
    exact hx
  · rw [ZFSet.rank_pair, Order.succ_eq_add_one, Order.succ_eq_add_one]
    exact max_lt hx hy

/-- The rank of a key pair is at most `β + 1` whenever both the key and the
value have rank below `β`. -/
theorem rank_kpair_le_add_one {β : Ordinal.{u}} {k : ℕ} {w : ZFSet.{u}}
    (hk : (k : Ordinal.{u}) < β) (hw : ZFSet.rank w < β) :
    ZFSet.rank (ZFSet.pair (vnNat k) w) ≤ β + 1 := by
  have hmax : max (ZFSet.rank (vnNat k)) (ZFSet.rank w) < β := by
    rw [rank_vnNat]
    exact max_lt hk hw
  have hle := rank_pair_le_add_two (vnNat k) w
  have hsucc : max (ZFSet.rank (vnNat k)) (ZFSet.rank w) + 1 ≤ β := by
    simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt hmax
  have h2 : max (ZFSet.rank (vnNat k)) (ZFSet.rank w) + 2 ≤ β + 1 := by
    have h := add_le_add_left hsucc 1
    simpa only [add_assoc, one_add_one_eq_two] using h
  exact hle.trans h2

/-- Every extensional environment graph over `V_β` has rank at most `β + 2`. -/
theorem isEnvGraph_rank_le {β : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    {d : ℕ} {e : ZFSet.{u}} (he : IsEnvGraph (ZFSet.vonNeumann β) d e) :
    ZFSet.rank e ≤ β + 2 := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  rcases he.1 p hp with ⟨k, hk, w, hwM, rfl⟩
  have hkβ : (k : Ordinal.{u}) < β := (Ordinal.natCast_lt_omega0 k).trans_le hβ
  have hwβ : ZFSet.rank w < β := ZFSet.mem_vonNeumann.mp hwM
  exact (rank_kpair_le_add_one hkβ hwβ).trans_lt (add_lt_add_right one_lt_two β)

/-- Every extensional environment graph over `V_β` belongs to `V_{β+3}`. -/
theorem isEnvGraph_mem_vonNeumann {β : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    {d : ℕ} {e : ZFSet.{u}} (he : IsEnvGraph (ZFSet.vonNeumann β) d e) :
    e ∈ ZFSet.vonNeumann (β + 3) := by
  rw [ZFSet.mem_vonNeumann]
  exact (isEnvGraph_rank_le hβ he).trans_lt (add_lt_add_right two_lt_three β)

/-- Every canonical environment graph over `V_β` belongs to `V_{β+3}`. -/
theorem envGraph_mem_vonNeumann {β : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (d : ℕ) (a : RankModel β) (env : Fin d → RankModel β) :
    envGraph d a env ∈ ZFSet.vonNeumann (β + 3) :=
  isEnvGraph_mem_vonNeumann hβ (isEnvGraph_envGraph a env)

/-- Rank of a truth-set element is strictly below `β + 5`. -/
theorem truthPair_rank_lt {β : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (d : ℕ) (φ : Formula) (a : RankModel β) (env : Fin d → RankModel β) :
    ZFSet.rank
      (ZFSet.pair (vnNat (Nat.pair d (codeFormula φ))) (envGraph d a env)) <
        β + 5 := by
  have hcode : ZFSet.rank (vnNat (Nat.pair d (codeFormula φ))) < β := by
    rw [rank_vnNat]
    exact (Ordinal.natCast_lt_omega0 _).trans_le hβ
  have henv : ZFSet.rank (envGraph d a env) ≤ β + 2 :=
    isEnvGraph_rank_le hβ (isEnvGraph_envGraph a env)
  have hmax : max (ZFSet.rank (vnNat (Nat.pair d (codeFormula φ))))
      (ZFSet.rank (envGraph d a env)) ≤ β + 2 :=
    max_le (hcode.le.trans (le_self_add (a := β) (b := (2 : Ordinal.{u})))) henv
  have hle := rank_pair_le_add_two (vnNat (Nat.pair d (codeFormula φ)))
    (envGraph d a env)
  have hstep : max (ZFSet.rank (vnNat (Nat.pair d (codeFormula φ))))
      (ZFSet.rank (envGraph d a env)) + 2 ≤ (β + 2) + 2 :=
    add_le_add_left hmax 2
  have hlt : (β + 2) + 2 < β + 5 := by
    have h : (2 : Ordinal.{u}) + 2 < 5 := by
      have hc : ((2 : ℕ) : Ordinal.{u}) + ((2 : ℕ) : Ordinal.{u}) <
          ((5 : ℕ) : Ordinal.{u}) := by
        have hnat : (2 : ℕ) + 2 < 5 := by decide
        rw [← Nat.cast_add]
        exact (Nat.cast_lt (α := Ordinal.{u})).mpr hnat
      simpa using hc
    have := add_lt_add_right h β
    simpa only [add_assoc] using this
  exact (hle.trans hstep).trans_lt hlt

/-- Monotonicity of `ω ≤ ·` along `β + 6 ≤ δ`. -/
theorem omega0_le_of_add_le {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (h : β + 6 ≤ δ) : Ordinal.omega0 ≤ δ :=
  hβ.trans ((le_self_add (a := β) (b := (6 : Ordinal.{u}))).trans h)

/-- The finite-rank truth set at height `β`: pairs consisting of a formula
code (paired with its binding depth) and a canonical environment graph over
`V_β`, satisfying the formula under rank-model semantics. -/
noncomputable def truthSet (β : Ordinal.{u}) (hβ : Ordinal.omega0 ≤ β) :
    ZFSet.{u} :=
  let _ := hβ
  ZFSet.sep
    (fun p : ZFSet.{u} =>
      ∃ (d : ℕ) (φ : Formula) (hws : WellScoped d φ = true)
        (a : RankModel β) (env : Fin d → RankModel β),
        p = ZFSet.pair (vnNat (Nat.pair d (codeFormula φ))) (envGraph d a env) ∧
          Eval rankMem φ hws a env)
    (ZFSet.vonNeumann (β + 5))

/-- Membership in the finite-rank truth set. -/
theorem mem_truthSet_iff {β : Ordinal.{u}} {hβ : Ordinal.omega0 ≤ β}
    {p : ZFSet.{u}} :
    p ∈ truthSet β hβ ↔
      ∃ (d : ℕ) (φ : Formula) (hws : WellScoped d φ = true)
        (a : RankModel β) (env : Fin d → RankModel β),
        p = ZFSet.pair (vnNat (Nat.pair d (codeFormula φ))) (envGraph d a env) ∧
          Eval rankMem φ hws a env := by
  unfold truthSet
  rw [ZFSet.mem_sep]
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨d, φ, hws, a, env, rfl, -⟩
    rw [ZFSet.mem_vonNeumann]
    exact truthPair_rank_lt hβ d φ a env

/-- The truth set has rank at most `β + 5`. -/
theorem truthSet_rank_le (β : Ordinal.{u}) (hβ : Ordinal.omega0 ≤ β) :
    ZFSet.rank (truthSet β hβ) ≤ β + 5 := by
  have hsub : truthSet β hβ ⊆ ZFSet.vonNeumann (β + 5) := by
    intro p hp
    unfold truthSet at hp
    exact (ZFSet.mem_sep.mp hp).1
  simpa only [ZFSet.rank_vonNeumann] using ZFSet.rank_mono hsub

/-- The truth set belongs to `V_{β+6}`. -/
theorem truthSet_mem_vonNeumann (β : Ordinal.{u}) (hβ : Ordinal.omega0 ≤ β) :
    truthSet β hβ ∈ ZFSet.vonNeumann (β + 6) := by
  rw [ZFSet.mem_vonNeumann]
  exact (truthSet_rank_le β hβ).trans_lt (add_lt_add_right five_lt_six β)

/-- Uniform additive rank slack of six, with an additional `+ω` bound. -/
theorem uniform_rank_slack_six {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (m : ℕ) :
    truthSet (γ + (m : Ordinal.{u}))
        (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))) ∈
        ZFSet.vonNeumann (γ + (m : Ordinal.{u}) + 6) ∧
      truthSet (γ + (m : Ordinal.{u}))
        (hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))) ∈
        ZFSet.vonNeumann (γ + Ordinal.omega0) := by
  have hγm : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
    hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
  have hm5 : (m : Ordinal.{u}) + 5 < Ordinal.omega0 := by
    have hc : ((m + 5 : ℕ) : Ordinal.{u}) < Ordinal.omega0 :=
      Ordinal.natCast_lt_omega0 (m + 5)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hc
  have hlt : γ + (m : Ordinal.{u}) + 5 < γ + Ordinal.omega0 := by
    have h := add_lt_add_right hm5 γ
    simpa only [add_assoc] using h
  refine ⟨truthSet_mem_vonNeumann _ hγm, ?_⟩
  rw [ZFSet.mem_vonNeumann]
  exact (truthSet_rank_le _ hγm).trans_lt hlt

/-! ## Object-language numerals and tagged pairing -/

/-- Object-language numeral `v = vnNat n`, uniformly at every binding depth:
`0` is `zeroAt`, `1` is `oneAt`, and `n+2` is a predecessor numeral pushed
under one binder and followed by a successor step. -/
def natConstAt : ℕ → Var → Formula
  | 0, v => zeroAt v
  | 1, v => oneAt v
  | n + 2, v => .q (.c (natConstAt (n + 1) (.b .z)) (succAt (.b .z) (liftVar v)))

theorem natConstAt_wellScoped {d : ℕ} {n : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScoped d (natConstAt n v) = true := by
  induction n generalizing d v with
  | zero => exact zeroAt_wellScoped hv
  | succ n ih =>
      cases n with
      | zero => exact oneAt_wellScoped hv
      | succ n =>
          have hb : WellScopedVar (d + 1) (.b .z) = true := by
            simp [WellScopedVar, Index.toNat]
          have hbody : WellScoped (d + 1) (natConstAt (n + 1) (.b .z)) = true :=
            ih (d := d + 1) (v := .b .z) hb
          have hsucc : WellScoped (d + 1) (succAt (.b .z) (liftVar v)) = true :=
            succAt_wellScoped hb (liftVar_wellScoped hv)
          simp only [natConstAt, WellScoped, hbody, hsucc, Bool.and_true]

private theorem evalVar_bound_zero_any {M : Type u} {d : ℕ} (A y : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv A (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem evalVar_bound_one_any {M : Type u} {d : ℕ} (A y₁ y₀ : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 2) (.b (.s .z)) = true} :
    EvalVar (.b (.s .z)) hv A (pushEnv y₁ (pushEnv y₀ env)) = y₀ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y₁ (pushEnv y₀ env) (1 : Fin (d + 2)) = y₀
  rw [show pushEnv y₁ (pushEnv y₀ env) (1 : Fin (d + 2)) =
      (pushEnv y₀ env) 0 from by
    simpa using pushEnv_succ y₁ (pushEnv y₀ env) (0 : Fin (d + 1))]
  rw [pushEnv_zero]

private theorem evalVar_bound_two_any {M : Type u} {d : ℕ}
    (A y₂ y₁ y₀ : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 3) (.b (.s (.s .z))) = true} :
    EvalVar (.b (.s (.s .z))) hv A (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) = y₀ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)) (2 : Fin (d + 3)) = y₀
  rw [show pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)) (2 : Fin (d + 3)) =
      (pushEnv y₁ (pushEnv y₀ env)) 1 from by
    simpa using pushEnv_succ y₂ (pushEnv y₁ (pushEnv y₀ env)) (1 : Fin (d + 2))]
  rw [show pushEnv y₁ (pushEnv y₀ env) (1 : Fin (d + 2)) =
      (pushEnv y₀ env) 0 from by
    simpa using pushEnv_succ y₁ (pushEnv y₀ env) (0 : Fin (d + 1))]
  rw [pushEnv_zero]

private theorem evalVar_bound_three_any {M : Type u} {d : ℕ}
    (A y₃ y₂ y₁ y₀ : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true} :
    EvalVar (.b (.s (.s (.s .z)))) hv A
      (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)))) = y₀ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (3 : Fin (d + 4)) = y₀
  rw [show pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (3 : Fin (d + 4)) =
      (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) 2 from
    pushEnv_succ y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (2 : Fin (d + 3))]
  rw [show pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)) (2 : Fin (d + 3)) =
      (pushEnv y₁ (pushEnv y₀ env)) 1 from by
    simpa using pushEnv_succ y₂ (pushEnv y₁ (pushEnv y₀ env)) (1 : Fin (d + 2))]
  rw [show pushEnv y₁ (pushEnv y₀ env) (1 : Fin (d + 2)) =
      (pushEnv y₀ env) 0 from by
    simpa using pushEnv_succ y₁ (pushEnv y₀ env) (0 : Fin (d + 1))]
  rw [pushEnv_zero]

private theorem evalVar_bound_one_three_any {M : Type u} {d : ℕ}
    (A y₂ y₁ y₀ : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 3) (.b (.s .z)) = true} :
    EvalVar (.b (.s .z)) hv A (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) = y₁ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)) (1 : Fin (d + 3)) = y₁
  rw [show pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)) (1 : Fin (d + 3)) =
      (pushEnv y₁ (pushEnv y₀ env)) 0 from
    pushEnv_succ y₂ (pushEnv y₁ (pushEnv y₀ env)) (0 : Fin (d + 2))]
  rw [pushEnv_zero]

private theorem evalVar_bound_one_four_any {M : Type u} {d : ℕ}
    (A y₃ y₂ y₁ y₀ : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 4) (.b (.s .z)) = true} :
    EvalVar (.b (.s .z)) hv A
      (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)))) = y₂ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (1 : Fin (d + 4)) = y₂
  rw [show pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (1 : Fin (d + 4)) =
      (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) 0 from
    pushEnv_succ y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (0 : Fin (d + 3))]
  rw [pushEnv_zero]

private theorem evalVar_bound_one_five_any {M : Type u} {d : ℕ}
    (A y₄ y₃ y₂ y₁ y₀ : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 5) (.b (.s .z)) = true} :
    EvalVar (.b (.s .z)) hv A
      (pushEnv y₄ (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))))) = y₃ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y₄ (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))))
    (1 : Fin (d + 5)) = y₃
  rw [show pushEnv y₄ (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))))
      (1 : Fin (d + 5)) =
      (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)))) 0 from
    pushEnv_succ y₄ (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))))
      (0 : Fin (d + 4))]
  rw [pushEnv_zero]

private theorem evalVar_bound_three_five_any {M : Type u} {d : ℕ}
    (A y₄ y₃ y₂ y₁ y₀ : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 5) (.b (.s (.s (.s .z)))) = true} :
    EvalVar (.b (.s (.s (.s .z)))) hv A
      (pushEnv y₄ (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))))) = y₁ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y₄ (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))))
    (3 : Fin (d + 5)) = y₁
  rw [show pushEnv y₄ (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))))
      (3 : Fin (d + 5)) =
      (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)))) 2 from
    pushEnv_succ y₄ (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))))
      (2 : Fin (d + 4))]
  rw [show pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (2 : Fin (d + 4)) =
      (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) 1 from
    pushEnv_succ y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (1 : Fin (d + 3))]
  rw [show pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)) (1 : Fin (d + 3)) =
      (pushEnv y₁ (pushEnv y₀ env)) 0 from
    pushEnv_succ y₂ (pushEnv y₁ (pushEnv y₀ env)) (0 : Fin (d + 2))]
  rw [pushEnv_zero]

private theorem evalVar_bound_two_four_any {M : Type u} {d : ℕ}
    (A y₃ y₂ y₁ y₀ : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 4) (.b (.s (.s .z))) = true} :
    EvalVar (.b (.s (.s .z))) hv A
      (pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)))) = y₁ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (2 : Fin (d + 4)) = y₁
  rw [show pushEnv y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (2 : Fin (d + 4)) =
      (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) 1 from
    pushEnv_succ y₃ (pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env))) (1 : Fin (d + 3))]
  rw [show pushEnv y₂ (pushEnv y₁ (pushEnv y₀ env)) (1 : Fin (d + 3)) =
      (pushEnv y₁ (pushEnv y₀ env)) 0 from
    pushEnv_succ y₂ (pushEnv y₁ (pushEnv y₀ env)) (0 : Fin (d + 2))]
  rw [pushEnv_zero]

/-- From a scope proof for the lifted variable, derive one for the original. -/
private theorem unliftWellScopedVar {d : ℕ} : (v : Var) →
    WellScopedVar (d + 1) (liftVar v) = true → WellScopedVar d v = true
  | .x, _ => rfl
  | .b i, h => by
      simp only [WellScopedVar, liftVar, Index.toNat] at h
      have h' := of_decide_eq_true h
      simp only [WellScopedVar, decide_eq_true_eq]
      omega

/-- Directed form of `evalVar_liftVar` whose proof argument is determined by
the left-hand side, so that it can be used for rewriting under binders. -/
private theorem evalVar_liftVar_directed {M : Type u} {d : ℕ} {v : Var}
    (hv' : WellScopedVar (d + 1) (liftVar v) = true)
    (A y : M) (env : Fin d → M) :
    EvalVar (liftVar v) hv' A (pushEnv y env) =
      EvalVar v (unliftWellScopedVar v hv') A env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i => simp [liftVar, EvalVar, Index.toNat, pushEnv]

/-- `succAt` evaluated in a rank model forces the output to be the union of the
input with its singleton. -/
private theorem succAt_eval_union {δ : Ordinal.{u}} {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    {h : WellScoped d (succAt inp out) = true}
    (hs : Eval rankMem (succAt inp out) h A env) :
    (EvalVar out ho A env).val =
      (EvalVar inp hi A env).val ∪ {(EvalVar inp hi A env).val} := by
  have hcan : WellScoped d (succAt inp out) = true := succAt_wellScoped hi ho
  have hEq : h = hcan := Subsingleton.elim _ _
  rw [hEq] at hs
  have hforall := (eval_succAt_iff (E := rankMem) hi ho A env).mp hs
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_union, ZFSet.mem_singleton]
  constructor
  · intro hz
    have hzV : z ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        (EvalVar out ho A env).property hz
    have h1 := hforall ⟨z, hzV⟩
    rcases h1.mp hz with hz' | heq'
    · exact Or.inl hz'
    · exact Or.inr (congrArg Subtype.val heq')
  · rintro (hz | rfl)
    · have hzV : z ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (EvalVar inp hi A env).property hz
      exact (hforall ⟨z, hzV⟩).mpr (Or.inl hz)
    · exact (hforall (EvalVar inp hi A env)).mpr (Or.inr rfl)

private theorem eval_natConstAt_rankMem_iff_any {δ : Ordinal.{u}}
    (hδ : Ordinal.omega0 ≤ δ) {d : ℕ} {n : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (natConstAt n v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (natConstAt n v) h A env ↔ (EvalVar v hv A env).val = vnNat n := by
  induction n generalizing d v A with
  | zero =>
      have hcan : WellScoped d (natConstAt 0 v) = true := zeroAt_wellScoped hv
      have hEq : h = hcan := Subsingleton.elim _ _
      rw [hEq]
      change Eval rankMem (zeroAt v) hcan A env ↔ _
      rw [eval_zeroAt_rankMem_iff (hv := hv) (h := hcan)]
      simp [vnNat_zero]
  | succ n ih =>
      cases n with
      | zero =>
          have hcan : WellScoped d (natConstAt 1 v) = true := oneAt_wellScoped hv
          have hEq : h = hcan := Subsingleton.elim _ _
          rw [hEq]
          change Eval rankMem (oneAt v) hcan A env ↔ _
          rw [eval_oneAt_rankMem_iff (hv := hv) (h := hcan)]
          have h1 : vnNat.{u} 1 = ({∅} : ZFSet.{u}) := by
            rw [vnNat_succ, vnNat_zero]
            apply ZFSet.ext
            intro z
            simp only [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.notMem_empty, false_or]
          rw [h1]
      | succ n =>
          have hb : WellScopedVar (d + 1) (.b .z) = true := by
            simp [WellScopedVar, Index.toNat]
          have hbody : WellScoped (d + 1) (natConstAt (n + 1) (.b .z)) = true :=
            natConstAt_wellScoped (d := d + 1) (n := n + 1) (v := .b .z) hb
          have hsucc : WellScoped (d + 1) (succAt (.b .z) (liftVar v)) = true :=
            succAt_wellScoped hb (liftVar_wellScoped hv)
          have hcan : WellScoped d (natConstAt (n + 2) v) = true := by
            simp only [natConstAt, WellScoped, hbody, hsucc, Bool.and_true]
          have hEq : h = hcan := Subsingleton.elim _ _
          rw [hEq]
          change Eval rankMem
            (.q (.c (natConstAt (n + 1) (.b .z)) (succAt (.b .z) (liftVar v))))
            hcan A env ↔ _
          simp only [Eval]
          constructor
          · rintro ⟨y, hc, hs⟩
            have hy : y.val = vnNat (n + 1) := by
              have hval :=
                (ih (d := d + 1) (v := .b .z) hb (A := A) (env := pushEnv y env)).mp hc
              simpa only [evalVar_bound_zero_any] using hval
            have hs' := succAt_eval_union (d := d + 1) (inp := .b .z) (out := liftVar v)
              hb (liftVar_wellScoped hv) A (pushEnv y env) hs
            have hsuccval : (EvalVar v hv A env).val = y.val ∪ {y.val} := by
              rw [evalVar_liftVar hv A y env, evalVar_bound_zero_any] at hs'
              exact hs'
            calc (EvalVar v hv A env).val = y.val ∪ {y.val} := hsuccval
              _ = vnNat (n + 1) ∪ {vnNat (n + 1)} := by rw [hy]
              _ = vnNat (n + 2) := by simpa using (vnNat_succ (n + 1)).symm
          · intro hval
            have hyM : vnNat.{u} (n + 1) ∈ ZFSet.vonNeumann δ :=
              vnNat_mem_vonNeumann_of_omega0_le hδ (n + 1)
            let y : RankModel δ := ⟨vnNat (n + 1), hyM⟩
            refine ⟨y, ?_, ?_⟩
            · apply (ih (d := d + 1) (v := .b .z) hb (A := A) (env := pushEnv y env)).mpr
              simpa only [evalVar_bound_zero_any] using
                (show y.val = vnNat (n + 1) from rfl)
            · rw [eval_succAt_iff (E := rankMem) (d := d + 1) (inp := .b .z)
                (out := liftVar v) hb (liftVar_wellScoped hv) A (pushEnv y env)]
              intro z
              rw [evalVar_liftVar hv A y env, evalVar_bound_zero_any]
              change z.val ∈ (EvalVar v hv A env).val ↔ z.val ∈ y.val ∨ z = y
              rw [hval, vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton]
              constructor
              · rintro (hz | hz)
                · exact Or.inl hz
                · exact Or.inr (Subtype.ext hz)
              · rintro (hz | hz)
                · exact Or.inl hz
                · exact Or.inr (congrArg Subtype.val hz)

/-- Rank-model semantics of the uniform numeral formula: under `ω ≤ δ`,
`natConstAt n v` holds exactly when `v` denotes the von Neumann natural `n`. -/
theorem eval_natConstAt_rankMem_iff {δ : Ordinal.{u}}
    (hδ : Ordinal.omega0 ≤ δ) {d : ℕ} {n : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (natConstAt n v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (natConstAt n v) h A env ↔ (EvalVar v hv A env).val = vnNat n :=
  eval_natConstAt_rankMem_iff_any hδ hv A env

/-- Object-language tagged pairing: `c = Nat.pair t p + 1`, the tagged code of
tag `t` and payload `p`. -/
def tagPairAt (t p c : Var) : Formula :=
  .q (.c (natPairAt (liftVar t) (liftVar p) (.b .z)) (succAt (.b .z) (liftVar c)))

theorem tagPairAt_wellScoped {d : ℕ} {t p c : Var}
    (ht : WellScopedVar d t = true) (hp : WellScopedVar d p = true)
    (hc : WellScopedVar d c = true) :
    WellScoped d (tagPairAt t p c) = true := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hnp : WellScoped (d + 1) (natPairAt (liftVar t) (liftVar p) (.b .z)) = true :=
    natPairAt_relWellScoped2 (liftVar_wellScoped ht) (liftVar_wellScoped hp) hb
  have hsucc : WellScoped (d + 1) (succAt (.b .z) (liftVar c)) = true :=
    succAt_wellScoped hb (liftVar_wellScoped hc)
  simp only [tagPairAt, WellScoped, hnp, hsucc, Bool.and_true]

private theorem eval_tagPairAt_rankMem_iff_any {δ : Ordinal.{u}}
    (hδ : Ordinal.omega0 ≤ δ) {d : ℕ} {t p c : Var}
    (ht : WellScopedVar d t = true) (hp : WellScopedVar d p = true)
    (hc : WellScopedVar d c = true)
    {h : WellScoped d (tagPairAt t p c) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (m n : ℕ)
    (hm : (EvalVar t ht A env).val = vnNat m)
    (hn : (EvalVar p hp A env).val = vnNat n) :
    Eval rankMem (tagPairAt t p c) h A env ↔
      (EvalVar c hc A env).val = vnNat (Nat.pair m n + 1) := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hcan : WellScoped d (tagPairAt t p c) = true := tagPairAt_wellScoped ht hp hc
  have hEq : h = hcan := Subsingleton.elim _ _
  rw [hEq]
  change Eval rankMem
    (.q (.c (natPairAt (liftVar t) (liftVar p) (.b .z))
      (succAt (.b .z) (liftVar c)))) hcan A env ↔ _
  simp only [Eval]
  constructor
  · rintro ⟨y, hpair_eval, hs⟩
    have hsuccval : (EvalVar c hc A env).val = y.val ∪ {y.val} := by
      have hs' := succAt_eval_union (d := d + 1) (inp := .b .z) (out := liftVar c)
        hb (liftVar_wellScoped hc) A (pushEnv y env) hs
      rw [evalVar_liftVar hc A y env, evalVar_bound_zero_any] at hs'
      exact hs'
    have hpair : Eval rankMem (natPairAt (liftVar t) (liftVar p) (.b .z))
        (natPairAt_relWellScoped2 (liftVar_wellScoped ht) (liftVar_wellScoped hp) hb)
        A (pushEnv y env) := hpair_eval
    have hy : y.val = vnNat (Nat.pair m n) := by
      have hrep := natPairAt_represents2 (γ := δ) hδ (d := d + 1)
        (i₁ := liftVar t) (i₂ := liftVar p) (o := .b .z)
        (liftVar_wellScoped ht) (liftVar_wellScoped hp) hb A (pushEnv y env) m n
        (by rw [evalVar_liftVar ht A y env]; exact hm)
        (by rw [evalVar_liftVar hp A y env]; exact hn)
      have := hrep.mp hpair
      simpa only [evalVar_bound_zero_any] using this
    calc (EvalVar c hc A env).val = y.val ∪ {y.val} := hsuccval
      _ = vnNat (Nat.pair m n) ∪ {vnNat (Nat.pair m n)} := by rw [hy]
      _ = vnNat (Nat.pair m n + 1) := by
        simpa using (vnNat_succ (Nat.pair m n)).symm
  · intro hval
    have hyM : vnNat.{u} (Nat.pair m n) ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hδ (Nat.pair m n)
    let y : RankModel δ := ⟨vnNat (Nat.pair m n), hyM⟩
    refine ⟨y, ?_, ?_⟩
    · have hpair : Eval rankMem (natPairAt (liftVar t) (liftVar p) (.b .z))
          (natPairAt_relWellScoped2 (liftVar_wellScoped ht) (liftVar_wellScoped hp) hb)
          A (pushEnv y env) := by
        apply (natPairAt_represents2 (γ := δ) hδ (d := d + 1)
          (i₁ := liftVar t) (i₂ := liftVar p) (o := .b .z)
          (liftVar_wellScoped ht) (liftVar_wellScoped hp) hb A (pushEnv y env) m n
          (by rw [evalVar_liftVar ht A y env]; exact hm)
          (by rw [evalVar_liftVar hp A y env]; exact hn)).mpr
        simpa only [evalVar_bound_zero_any] using (show y.val = vnNat (Nat.pair m n) from rfl)
      exact hpair
    · rw [eval_succAt_iff (E := rankMem) (d := d + 1) (inp := .b .z)
        (out := liftVar c) hb (liftVar_wellScoped hc) A (pushEnv y env)]
      intro z
      rw [evalVar_liftVar hc A y env, evalVar_bound_zero_any]
      change z.val ∈ (EvalVar c hc A env).val ↔ z.val ∈ y.val ∨ z = y
      rw [hval, vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton]
      constructor
      · rintro (hz | hz)
        · exact Or.inl hz
        · exact Or.inr (Subtype.ext hz)
      · rintro (hz | hz)
        · exact Or.inl hz
        · exact Or.inr (congrArg Subtype.val hz)

/-- Rank-model semantics of tagged pairing: when the tag and payload denote
`vnNat m` and `vnNat n`, the output denotes `vnNat (Nat.pair m n + 1)`. -/
theorem eval_tagPairAt_rankMem_iff {δ : Ordinal.{u}}
    (hδ : Ordinal.omega0 ≤ δ) {d : ℕ} {t p c : Var}
    (ht : WellScopedVar d t = true) (hp : WellScopedVar d p = true)
    (hc : WellScopedVar d c = true)
    {h : WellScoped d (tagPairAt t p c) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (m n : ℕ)
    (hm : (EvalVar t ht A env).val = vnNat m)
    (hn : (EvalVar p hp A env).val = vnNat n) :
    Eval rankMem (tagPairAt t p c) h A env ↔
      (EvalVar c hc A env).val = vnNat (Nat.pair m n + 1) :=
  eval_tagPairAt_rankMem_iff_any hδ ht hp hc A env m n hm hn

/-- Constant-tag pairing: the tag is given by a natural number and pinned in the
object language with `natConstAt`. -/
def tagConstAt (t : ℕ) (p c : Var) : Formula :=
  .q (.c (natConstAt t (.b .z)) (tagPairAt (.b .z) (liftVar p) (liftVar c)))

theorem tagConstAt_wellScoped {d : ℕ} {t : ℕ} {p c : Var}
    (hp : WellScopedVar d p = true) (hc : WellScopedVar d c = true) :
    WellScoped d (tagConstAt t p c) = true := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hn : WellScoped (d + 1) (natConstAt t (.b .z)) = true :=
    natConstAt_wellScoped (d := d + 1) (n := t) (v := .b .z) hb
  have htp : WellScoped (d + 1) (tagPairAt (.b .z) (liftVar p) (liftVar c)) = true :=
    tagPairAt_wellScoped hb (liftVar_wellScoped hp) (liftVar_wellScoped hc)
  simp only [tagConstAt, WellScoped, hn, htp, Bool.and_true]

private theorem eval_tagConstAt_rankMem_iff_any {δ : Ordinal.{u}}
    (hδ : Ordinal.omega0 ≤ δ) {d : ℕ} {t : ℕ} {p c : Var}
    (hp : WellScopedVar d p = true) (hc : WellScopedVar d c = true)
    {h : WellScoped d (tagConstAt t p c) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (m : ℕ)
    (hm : (EvalVar p hp A env).val = vnNat m) :
    Eval rankMem (tagConstAt t p c) h A env ↔
      (EvalVar c hc A env).val = vnNat (Nat.pair t m + 1) := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hcan : WellScoped d (tagConstAt t p c) = true := tagConstAt_wellScoped hp hc
  have hEq : h = hcan := Subsingleton.elim _ _
  rw [hEq]
  change Eval rankMem
    (.q (.c (natConstAt t (.b .z))
      (tagPairAt (.b .z) (liftVar p) (liftVar c)))) hcan A env ↔ _
  simp only [Eval]
  constructor
  · rintro ⟨y, hnat, htp⟩
    have hy : y.val = vnNat t := by
      have hval :=
        (eval_natConstAt_rankMem_iff_any (δ := δ) hδ (d := d + 1) (n := t)
          (v := .b .z) hb (A := A) (env := pushEnv y env)).mp hnat
      simpa only [evalVar_bound_zero_any] using hval
    have ht' : Eval rankMem (tagPairAt (.b .z) (liftVar p) (liftVar c))
        (tagPairAt_wellScoped hb (liftVar_wellScoped hp) (liftVar_wellScoped hc))
        A (pushEnv y env) := htp
    have hres := (eval_tagPairAt_rankMem_iff_any (δ := δ) hδ (d := d + 1)
      (t := .b .z) (p := liftVar p) (c := liftVar c)
      hb (liftVar_wellScoped hp) (liftVar_wellScoped hc) A (pushEnv y env) t m
      (by simpa only [evalVar_bound_zero_any] using hy)
      (by rw [evalVar_liftVar hp A y env]; exact hm)).mp ht'
    rw [evalVar_liftVar hc A y env] at hres
    exact hres
  · intro hval
    have hyM : vnNat.{u} t ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hδ t
    let y : RankModel δ := ⟨vnNat t, hyM⟩
    refine ⟨y, ?_, ?_⟩
    · apply (eval_natConstAt_rankMem_iff_any (δ := δ) hδ (d := d + 1) (n := t)
        (v := .b .z) hb (A := A) (env := pushEnv y env)).mpr
      simpa only [evalVar_bound_zero_any] using (show y.val = vnNat t from rfl)
    · apply (eval_tagPairAt_rankMem_iff_any (δ := δ) hδ (d := d + 1)
        (t := .b .z) (p := liftVar p) (c := liftVar c)
        hb (liftVar_wellScoped hp) (liftVar_wellScoped hc)
        (A := A) (env := pushEnv y env) t m
        (by simpa only [evalVar_bound_zero_any] using (show y.val = vnNat t from rfl))
        (by rw [evalVar_liftVar hp A y env]; exact hm)).mpr
      rw [evalVar_liftVar hc A y env]
      exact hval

/-- Rank-model semantics of constant-tag pairing: when the payload denotes
`vnNat m`, the output denotes `vnNat (Nat.pair t m + 1)`. -/
theorem eval_tagConstAt_rankMem_iff {δ : Ordinal.{u}}
    (hδ : Ordinal.omega0 ≤ δ) {d : ℕ} {t : ℕ} {p c : Var}
    (hp : WellScopedVar d p = true) (hc : WellScopedVar d c = true)
    {h : WellScoped d (tagConstAt t p c) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (m : ℕ)
    (hm : (EvalVar p hp A env).val = vnNat m) :
    Eval rankMem (tagConstAt t p c) h A env ↔
      (EvalVar c hc A env).val = vnNat (Nat.pair t m + 1) :=
  eval_tagConstAt_rankMem_iff_any hδ hp hc A env m hm

/-! ## Object-language environment graphs -/

private theorem m_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp [WellScoped, hu, hv]

private theorem e_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.e u v) = true := by
  simp [WellScoped, hu, hv]

private theorem c_ws {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp [WellScoped, hφ, hψ]

private theorem q_ws {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true) :
    WellScoped d (.q φ) = true := hφ

/-- A set is an environment graph over `M` with key set `D`: every element is
a pair whose first coordinate lies in `D` and whose second coordinate lies in
`M`, and every key in `D` has a unique value in `M`. -/
def IsEnvGraphOver (M D e : ZFSet.{u}) : Prop :=
  (∀ p : ZFSet.{u}, p ∈ e →
    ∃ k : ZFSet.{u}, k ∈ D ∧ ∃ w : ZFSet.{u}, w ∈ M ∧ p = ZFSet.pair k w) ∧
  (∀ k : ZFSet.{u}, k ∈ D →
    ∃ w : ZFSet.{u}, w ∈ M ∧ ZFSet.pair k w ∈ e ∧
      ∀ w' : ZFSet.{u}, w' ∈ M → ZFSet.pair k w' ∈ e → w' = w)

private theorem mem_vnNat_iff' {n : ℕ} {x : ZFSet.{u}} :
    x ∈ vnNat n ↔ ∃ m : ℕ, m < n ∧ x = vnNat m := by
  rw [vnNat, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have haω : a < Ordinal.omega0.{u} := ha.trans (Ordinal.natCast_lt_omega0 n)
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp haω
    refine ⟨m, ?_, rfl⟩
    exact (Nat.cast_lt (α := Ordinal.{u})).mp ha
  · rintro ⟨m, hm, rfl⟩
    exact ⟨(m : Ordinal.{u}), (Nat.cast_lt (α := Ordinal.{u})).mpr hm, rfl⟩

theorem isEnvGraph_iff_isEnvGraphOver {M : ZFSet.{u}} {d : ℕ} {e : ZFSet.{u}} :
    IsEnvGraph M d e ↔ IsEnvGraphOver M (vnNat (d + 1)) e := by
  constructor
  · rintro ⟨hlegal, hex⟩
    constructor
    · intro p hp
      rcases hlegal p hp with ⟨k, hk, w, hwM, rfl⟩
      exact ⟨vnNat k, (mem_vnNat_iff').mpr ⟨k, hk, rfl⟩, w, hwM, rfl⟩
    · intro k hk
      rcases (mem_vnNat_iff').mp hk with ⟨m, hm, rfl⟩
      exact hex m hm
  · rintro ⟨hlegal, hex⟩
    constructor
    · intro p hp
      rcases hlegal p hp with ⟨k, hk, w, hwM, rfl⟩
      rcases (mem_vnNat_iff').mp hk with ⟨m, hm, hk⟩
      subst hk
      exact ⟨m, hm, w, hwM, rfl⟩
    · intro m hm
      exact hex (vnNat m) ((mem_vnNat_iff').mpr ⟨m, hm, rfl⟩)

/-- Core object-language environment-graph predicate at a layer where the
successor `d1` of the depth is already available. -/
def isEnvGraphCoreAt (M e d1 : Var) : Formula :=
  .c
    (allF (impF (.m (.b .z) (liftVar e))
      (.q (.c (.m (.b .z) (liftVar (liftVar d1)))
        (.q (.c (.m (.b .z) (liftVar (liftVar (liftVar M))))
          (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))))))))
    (allF (impF (.m (.b .z) (liftVar d1))
      (.q (.c (.m (.b .z) (liftVar (liftVar M)))
        (.c
          (.q (.c (.m (.b .z) (liftVar (liftVar (liftVar e))))
                 (kpairAt (.b .z) (.b (.s (.s .z))) (.b (.s .z)))))
          (allF (impF (.m (.b .z) (liftVar (liftVar (liftVar M))))
            (impF
              (.q (.c (.m (.b .z) (liftVar (liftVar (liftVar (liftVar e)))))
                     (kpairAt (.b .z) (.b (.s (.s (.s .z)))) (.b (.s .z)))))
              (.e (.b .z) (.b (.s .z)))))))))))

/-- Object-language environment-graph predicate for `M`, with depth `d` pinned
through its successor `d1` and graph `e`. -/
def isEnvGraphAt (M D E : Var) : Formula :=
  .q (.c (succAt (liftVar D) (.b .z))
        (isEnvGraphCoreAt (liftVar M) (liftVar E) (.b .z)))

theorem isEnvGraphCoreAt_wellScoped {d : ℕ} {M e d1 : Var}
    (hM : WellScopedVar d M = true) (he : WellScopedVar d e = true)
    (hd1 : WellScopedVar d d1 = true) :
    WellScoped d (isEnvGraphCoreAt M e d1) = true := by
  unfold isEnvGraphCoreAt
  apply c_ws
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped he)
    · apply q_ws
      apply c_ws
      · exact m_ws (by simp [WellScopedVar, Index.toNat])
          (liftVar_wellScoped (liftVar_wellScoped hd1))
      · apply q_ws
        apply c_ws
        · exact m_ws (by simp [WellScopedVar, Index.toNat])
            (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hM)))
        · exact kpairAt_wellScoped (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hd1)
    · apply q_ws
      apply c_ws
      · exact m_ws (by simp [WellScopedVar, Index.toNat])
          (liftVar_wellScoped (liftVar_wellScoped hM))
      · apply c_ws
        · apply q_ws
          apply c_ws
          · exact m_ws (by simp [WellScopedVar, Index.toNat])
              (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped he)))
          · exact kpairAt_wellScoped (by simp [WellScopedVar, Index.toNat])
              (by simp [WellScopedVar, Index.toNat])
              (by simp [WellScopedVar, Index.toNat])
        · apply allF_wellScoped
          apply impF_wellScoped
          · exact m_ws (by simp [WellScopedVar, Index.toNat])
              (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hM)))
          · apply impF_wellScoped
            · apply q_ws
              apply c_ws
              · exact m_ws (by simp [WellScopedVar, Index.toNat])
                  (liftVar_wellScoped (liftVar_wellScoped
                    (liftVar_wellScoped (liftVar_wellScoped he))))
              · exact kpairAt_wellScoped (by simp [WellScopedVar, Index.toNat])
                  (by simp [WellScopedVar, Index.toNat])
                  (by simp [WellScopedVar, Index.toNat])
            · exact e_ws (by simp [WellScopedVar, Index.toNat])
                (by simp [WellScopedVar, Index.toNat])

theorem isEnvGraphAt_wellScoped {d : ℕ} {M D E : Var}
    (hM : WellScopedVar d M = true) (hD : WellScopedVar d D = true)
    (hE : WellScopedVar d E = true) :
    WellScoped d (isEnvGraphAt M D E) = true := by
  unfold isEnvGraphAt
  apply q_ws
  apply c_ws
  · exact succAt_wellScoped (liftVar_wellScoped hD)
      (by simp [WellScopedVar, Index.toNat])
  · exact isEnvGraphCoreAt_wellScoped (liftVar_wellScoped hM)
      (liftVar_wellScoped hE) (by simp [WellScopedVar, Index.toNat])

private theorem eval_kpairAt_eq_pair {δ : Ordinal.{u}} {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    {h : WellScoped d (kpairAt p a b) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (kpairAt p a b) h A env ↔
      (EvalVar p hp A env).val =
        ZFSet.pair (EvalVar a ha A env).val (EvalVar b hb A env).val := by
  have hcan : WellScoped d (kpairAt p a b) = true := kpairAt_wellScoped hp ha hb
  have hEq : h = hcan := Subsingleton.elim _ _
  rw [hEq, eval_kpairAt_rankMem_iff hp ha hb A env]
  exact isKuratowskiPair_iff

theorem eval_isEnvGraphCoreAt_rankMem_iff {δ : Ordinal.{u}} {d : ℕ} {M e d1 : Var}
    (hM : WellScopedVar d M = true) (he : WellScopedVar d e = true)
    (hd1 : WellScopedVar d d1 = true)
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isEnvGraphCoreAt M e d1)
        (isEnvGraphCoreAt_wellScoped hM he hd1) A env ↔
      IsEnvGraphOver (EvalVar M hM A env).val (EvalVar d1 hd1 A env).val
        (EvalVar e he A env).val := by
  have hkA : ∀ (A' : RankModel δ) (env' : Fin (d + 3) → RankModel δ),
      Eval rankMem (kpairAt (.b (.s (.s .z))) (.b (.s .z)) (.b .z))
          (kpairAt_wellScoped (d := d + 3) (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])) A' env' ↔
        (EvalVar (.b (.s (.s .z))) (d := d + 3)
            (by simp [WellScopedVar, Index.toNat]) A' env').val =
          ZFSet.pair
            (EvalVar (.b (.s .z)) (d := d + 3)
              (by simp [WellScopedVar, Index.toNat]) A' env').val
            (EvalVar (.b .z) (d := d + 3)
              (by simp [WellScopedVar, Index.toNat]) A' env').val := by
    intro A' env'
    exact eval_kpairAt_eq_pair (d := d + 3) _ _ _ A' env'
  have hkB : ∀ (A' : RankModel δ) (env' : Fin (d + 3) → RankModel δ),
      Eval rankMem (kpairAt (.b .z) (.b (.s (.s .z))) (.b (.s .z)))
          (kpairAt_wellScoped (d := d + 3) (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])) A' env' ↔
        (EvalVar (.b .z) (d := d + 3)
            (by simp [WellScopedVar, Index.toNat]) A' env').val =
          ZFSet.pair
            (EvalVar (.b (.s (.s .z))) (d := d + 3)
              (by simp [WellScopedVar, Index.toNat]) A' env').val
            (EvalVar (.b (.s .z)) (d := d + 3)
              (by simp [WellScopedVar, Index.toNat]) A' env').val := by
    intro A' env'
    exact eval_kpairAt_eq_pair (d := d + 3) _ _ _ A' env'
  have hkC : ∀ (A' : RankModel δ) (env' : Fin (d + 4) → RankModel δ),
      Eval rankMem (kpairAt (.b .z) (.b (.s (.s (.s .z)))) (.b (.s .z)))
          (kpairAt_wellScoped (d := d + 4) (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])) A' env' ↔
        (EvalVar (.b .z) (d := d + 4)
            (by simp [WellScopedVar, Index.toNat]) A' env').val =
          ZFSet.pair
            (EvalVar (.b (.s (.s (.s .z)))) (d := d + 4)
              (by simp [WellScopedVar, Index.toNat]) A' env').val
            (EvalVar (.b (.s .z)) (d := d + 4)
              (by simp [WellScopedVar, Index.toNat]) A' env').val := by
    intro A' env'
    exact eval_kpairAt_eq_pair (d := d + 4) _ _ _ A' env'
  simp only [isEnvGraphCoreAt, Eval, allF, impF,
    evalVar_bound_zero_any, evalVar_bound_one_any, evalVar_bound_two_any,
    evalVar_bound_three_any, evalVar_liftVar_directed, hkA, hkB, hkC,
    not_exists, not_not]
  constructor
  · rintro ⟨hA, hB⟩
    constructor
    · intro p hp
      by_contra hno
      have hpV : p ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (EvalVar e he A env).property hp
      let pv : RankModel δ := ⟨p, hpV⟩
      apply hA pv
      refine ⟨hp, ?_⟩
      intro k hk
      rcases hk with ⟨hkD, w, hwM, hpw⟩
      exact hno ⟨k.val, hkD, w.val, hwM, hpw⟩
    · intro k hk
      by_contra hno
      have hkV : k ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (EvalVar d1 hd1 A env).property hk
      let kv : RankModel δ := ⟨k, hkV⟩
      apply hB kv
      refine ⟨hk, ?_⟩
      intro w hw
      rcases hw with ⟨hwM, hP, huniq⟩
      apply hno
      refine ⟨w.val, hwM, ?_, ?_⟩
      · rcases hP with ⟨y, hyE, hyeq⟩
        rw [← hyeq]
        exact hyE
      · intro w' hw'M hpair
        by_contra hne
        have hw'V : w' ∈ ZFSet.vonNeumann δ :=
          (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
            (EvalVar M hM A env).property hw'M
        let w'v : RankModel δ := ⟨w', hw'V⟩
        have hpairV : ZFSet.pair k w' ∈ ZFSet.vonNeumann δ :=
          (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
            (EvalVar e he A env).property hpair
        let y' : RankModel δ := ⟨ZFSet.pair k w', hpairV⟩
        exact huniq w'v ⟨hw'M, ⟨y', hpair, rfl⟩,
          fun h => hne (congrArg Subtype.val h)⟩
  · rintro ⟨hlegal, hex⟩
    constructor
    · intro x
      rintro ⟨hxE, hball⟩
      rcases hlegal x.val hxE with ⟨k, hkD, w, hwM, hxeq⟩
      have hkV : k ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (EvalVar d1 hd1 A env).property hkD
      have hwV : w ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (EvalVar M hM A env).property hwM
      exact hball ⟨k, hkV⟩ ⟨hkD, ⟨w, hwV⟩, hwM, hxeq⟩
    · intro x
      rintro ⟨hxD, hball⟩
      rcases hex x.val hxD with ⟨w, hwM, hpw, huniq⟩
      have hwV : w ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (EvalVar M hM A env).property hwM
      let wv : RankModel δ := ⟨w, hwV⟩
      apply hball wv
      refine ⟨hwM, ?_, ?_⟩
      · have hpairV : ZFSet.pair x.val w ∈ ZFSet.vonNeumann δ :=
          (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
            (EvalVar e he A env).property hpw
        exact ⟨⟨ZFSet.pair x.val w, hpairV⟩, hpw, rfl⟩
      · intro x₂ hx₂
        rcases hx₂ with ⟨hx₂M, hP, hne⟩
        rcases hP with ⟨y, hyE, hyeq⟩
        have hpair : ZFSet.pair x.val x₂.val ∈ (EvalVar e he A env).val := by
          rw [← hyeq]
          exact hyE
        have hx₂eq : x₂.val = w := huniq x₂.val hx₂M hpair
        exact hne (Subtype.ext hx₂eq)

/-- Rank-model semantics of the object-language environment-graph predicate.
Under `ω ≤ β`, `β + 3 ≤ δ`, when `M` denotes `V_β` and `d` denotes `vnNat n`,
the formula holds exactly when `e` is an extensional environment graph over
`V_β` with `n+1` keys. -/
theorem eval_isEnvGraphAt_rankMem_iff {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 3 ≤ δ) {d : ℕ} {M D E : Var}
    (hM : WellScopedVar d M = true) (hD : WellScopedVar d D = true)
    (hE : WellScopedVar d E = true)
    (A : RankModel δ) (env : Fin d → RankModel δ) (n : ℕ)
    (hMv : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hDv : (EvalVar D hD A env).val = vnNat n) :
    Eval rankMem (isEnvGraphAt M D E) (isEnvGraphAt_wellScoped hM hD hE) A env ↔
      IsEnvGraph (ZFSet.vonNeumann β) n (EvalVar E hE A env).val := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hcan : WellScoped d (isEnvGraphAt M D E) = true := isEnvGraphAt_wellScoped hM hD hE
  have hEq : isEnvGraphAt_wellScoped hM hD hE = hcan := Subsingleton.elim _ _
  rw [hEq]
  change Eval rankMem
    (.q (.c (succAt (liftVar D) (.b .z))
      (isEnvGraphCoreAt (liftVar M) (liftVar E) (.b .z)))) hcan A env ↔ _
  simp only [Eval]
  constructor
  · rintro ⟨y, hs, hc⟩
    have hsucc := succAt_eval_union (d := d + 1) (inp := liftVar D) (out := .b .z)
      (liftVar_wellScoped hD) hb A (pushEnv y env) hs
    rw [evalVar_liftVar hD A y env, hDv, evalVar_bound_zero_any] at hsucc
    have hy : y.val = vnNat (n + 1) := by
      rw [hsucc]
      exact (vnNat_succ n).symm
    have hM' : (EvalVar (liftVar M) (liftVar_wellScoped hM) A (pushEnv y env)).val =
        ZFSet.vonNeumann β := by
      rw [evalVar_liftVar hM A y env]
      exact hMv
    have hd1' : (EvalVar (.b .z) hb A (pushEnv y env)).val = vnNat (n + 1) := by
      rw [evalVar_bound_zero_any]
      exact hy
    have hE' : (EvalVar (liftVar E) (liftVar_wellScoped hE) A (pushEnv y env)).val =
        (EvalVar E hE A env).val := by
      rw [evalVar_liftVar hE A y env]
    have hcore := (eval_isEnvGraphCoreAt_rankMem_iff (δ := δ) (d := d + 1)
      (M := liftVar M) (e := liftVar E) (d1 := .b .z)
      (liftVar_wellScoped hM) (liftVar_wellScoped hE) hb A (pushEnv y env)).mp hc
    rw [hM', hd1', hE'] at hcore
    exact (isEnvGraph_iff_isEnvGraphOver (M := ZFSet.vonNeumann β) (d := n)
      (e := (EvalVar E hE A env).val)).mpr hcore
  · intro hiso
    have hβδ : β ≤ δ :=
      (le_self_add (a := β) (b := (3 : Ordinal.{u}))).trans hδ
    have hωδ : Ordinal.omega0 ≤ δ := hβ.trans hβδ
    have hyM : vnNat.{u} (n + 1) ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hωδ (n + 1)
    let y : RankModel δ := ⟨vnNat (n + 1), hyM⟩
    have hM' : (EvalVar (liftVar M) (liftVar_wellScoped hM) A (pushEnv y env)).val =
        ZFSet.vonNeumann β := by
      rw [evalVar_liftVar hM A y env]
      exact hMv
    have hd1' : (EvalVar (.b .z) hb A (pushEnv y env)).val = vnNat (n + 1) := by
      rw [evalVar_bound_zero_any]
    have hE' : (EvalVar (liftVar E) (liftVar_wellScoped hE) A (pushEnv y env)).val =
        (EvalVar E hE A env).val := by
      rw [evalVar_liftVar hE A y env]
    have hcore_over : IsEnvGraphOver (ZFSet.vonNeumann β) (vnNat (n + 1))
        (EvalVar E hE A env).val :=
      (isEnvGraph_iff_isEnvGraphOver (M := ZFSet.vonNeumann β) (d := n)
        (e := (EvalVar E hE A env).val)).mp hiso
    refine ⟨y, ?_, ?_⟩
    · rw [eval_succAt_iff (E := rankMem) (d := d + 1) (inp := liftVar D)
        (out := .b .z) (liftVar_wellScoped hD) hb A (pushEnv y env)]
      intro z
      rw [evalVar_liftVar hD A y env, evalVar_bound_zero_any]
      change z.val ∈ (vnNat (n + 1) : ZFSet.{u}) ↔
        z.val ∈ (EvalVar D hD A env).val ∨ z = EvalVar D hD A env
      rw [hDv, vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton]
      constructor
      · rintro (hz | hz)
        · exact Or.inl hz
        · exact Or.inr (Subtype.ext (hz.trans hDv.symm))
      · rintro (hz | hz)
        · exact Or.inl hz
        · exact Or.inr ((congrArg Subtype.val hz).trans hDv)
    · apply (eval_isEnvGraphCoreAt_rankMem_iff (δ := δ) (d := d + 1)
        (M := liftVar M) (e := liftVar E) (d1 := .b .z)
        (liftVar_wellScoped hM) (liftVar_wellScoped hE) hb A (pushEnv y env)).mpr
      rw [hM', hd1', hE']
      exact hcore_over

/-- Object-language statement that `e` maps the key `k` to the value `w`:
there is a pair `p ∈ e` which is the Kuratowski pair `⟨k,w⟩`. -/
def kpMemAt (e k w : Var) : Formula :=
  .q (.c (.m (.b .z) (liftVar e)) (kpairAt (.b .z) (liftVar k) (liftVar w)))

theorem kpMemAt_wellScoped {d : ℕ} {e k w : Var}
    (he : WellScopedVar d e = true) (hk : WellScopedVar d k = true)
    (hw : WellScopedVar d w = true) :
    WellScoped d (kpMemAt e k w) = true := by
  unfold kpMemAt
  apply q_ws
  apply c_ws
  · exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped he)
  · exact kpairAt_wellScoped (by simp [WellScopedVar, Index.toNat])
      (liftVar_wellScoped hk) (liftVar_wellScoped hw)

theorem eval_kpMemAt_rankMem_iff {δ : Ordinal.{u}} {d : ℕ} {e k w : Var}
    (he : WellScopedVar d e = true) (hk : WellScopedVar d k = true)
    (hw : WellScopedVar d w = true)
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (kpMemAt e k w) (kpMemAt_wellScoped he hk hw) A env ↔
      ∃ p : RankModel δ, rankMem p (EvalVar e he A env) ∧
        p.val = ZFSet.pair (EvalVar k hk A env).val (EvalVar w hw A env).val := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  simp only [kpMemAt, Eval, evalVar_bound_zero_any, evalVar_liftVar_directed]
  constructor
  · rintro ⟨y, hy, heval⟩
    have hk' := (eval_kpairAt_eq_pair (d := d + 1) (p := .b .z)
        (a := liftVar k) (b := liftVar w) hb (liftVar_wellScoped hk)
        (liftVar_wellScoped hw) A (pushEnv y env)).mp heval
    refine ⟨y, hy, ?_⟩
    simpa only [evalVar_bound_zero_any, evalVar_liftVar_directed] using hk'
  · rintro ⟨p, hp, hpair⟩
    refine ⟨p, hp, ?_⟩
    apply (eval_kpairAt_eq_pair (d := d + 1) (p := .b .z)
      (a := liftVar k) (b := liftVar w) hb (liftVar_wellScoped hk)
      (liftVar_wellScoped hw) A (pushEnv p env)).mpr
    simpa only [evalVar_bound_zero_any, evalVar_liftVar_directed] using hpair

/-! ### Components of the push-environment formula -/

/-- `∃ d1, d1 = d ∪ {d} ∧ isEnvGraphAt M d1 e'`. -/
def pushEnvExistsAt (M D E' : Var) : Formula :=
  .q (.c (succAt (liftVar D) (.b .z))
        (isEnvGraphAt (liftVar M) (.b .z) (liftVar E')))

/-- First push equation: the key `0` keeps its value. -/
def pushMapZeroAt (E E' : Var) : Formula :=
  .q (.c (zeroAt (.b .z))
        (allF (impF
          (kpMemAt (liftVar (liftVar E)) (.b (.s .z)) (.b .z))
          (kpMemAt (liftVar (liftVar E')) (.b (.s .z)) (.b .z)))))

/-- Second push equation: the new value `y` is stored at key `1`. -/
def pushMapOneAt (Y E' : Var) : Formula :=
  .q (.c (oneAt (.b .z))
        (kpMemAt (liftVar E') (.b .z) (liftVar Y)))

/-- Third push equation: every old bound-variable key `k ≥ 1` shifts to `k+1`. -/
def pushMapShiftAt (D E E' : Var) : Formula :=
  .q (.c (succAt (liftVar D) (.b .z))
    (allF (impF
      (.c (.n (zeroAt (.b .z))) (.m (.b .z) (.b (.s .z))))
      (.q (.c (succAt (.b (.s .z)) (.b .z))
        (allF (impF
          (kpMemAt (liftVar (liftVar (liftVar (liftVar E))))
            (.b (.s (.s .z))) (.b .z))
          (kpMemAt (liftVar (liftVar (liftVar (liftVar E'))))
            (.b (.s .z)) (.b .z)))))))))

/-- Object-language predicate that `(M,d,e,y,e')` is a push environment. -/
def isPushEnvAt (M D E Y E' : Var) : Formula :=
  .c (isEnvGraphAt M D E)
    (.c (.m Y M)
      (.c (pushEnvExistsAt M D E')
        (.c (pushMapZeroAt E E')
          (.c (pushMapOneAt Y E') (pushMapShiftAt D E E')))))

theorem pushEnvExistsAt_wellScoped {d : ℕ} {M D E' : Var}
    (hM : WellScopedVar d M = true) (hD : WellScopedVar d D = true)
    (hE' : WellScopedVar d E' = true) :
    WellScoped d (pushEnvExistsAt M D E') = true := by
  unfold pushEnvExistsAt
  apply q_ws
  apply c_ws
  · exact succAt_wellScoped (liftVar_wellScoped hD)
      (by simp [WellScopedVar, Index.toNat])
  · exact isEnvGraphAt_wellScoped (liftVar_wellScoped hM)
      (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hE')

theorem pushMapZeroAt_wellScoped {d : ℕ} {E E' : Var}
    (hE : WellScopedVar d E = true) (hE' : WellScopedVar d E' = true) :
    WellScoped d (pushMapZeroAt E E') = true := by
  unfold pushMapZeroAt
  apply q_ws
  apply c_ws
  · exact zeroAt_wellScoped (by simp [WellScopedVar, Index.toNat])
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact kpMemAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hE))
        (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
    · exact kpMemAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hE'))
        (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])

theorem pushMapOneAt_wellScoped {d : ℕ} {Y E' : Var}
    (hY : WellScopedVar d Y = true) (hE' : WellScopedVar d E' = true) :
    WellScoped d (pushMapOneAt Y E') = true := by
  unfold pushMapOneAt
  apply q_ws
  apply c_ws
  · exact oneAt_wellScoped (by simp [WellScopedVar, Index.toNat])
  · exact kpMemAt_wellScoped (liftVar_wellScoped hE')
      (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hY)

theorem pushMapShiftAt_wellScoped {d : ℕ} {D E E' : Var}
    (hD : WellScopedVar d D = true) (hE : WellScopedVar d E = true)
    (hE' : WellScopedVar d E' = true) :
    WellScoped d (pushMapShiftAt D E E') = true := by
  unfold pushMapShiftAt
  apply q_ws
  apply c_ws
  · exact succAt_wellScoped (liftVar_wellScoped hD)
      (by simp [WellScopedVar, Index.toNat])
  · apply allF_wellScoped
    apply impF_wellScoped
    · apply c_ws
      · exact zeroAt_wellScoped (by simp [WellScopedVar, Index.toNat])
      · exact m_ws (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])
    · apply q_ws
      apply c_ws
      · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])
      · apply allF_wellScoped
        apply impF_wellScoped
        · exact kpMemAt_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hE))))
            (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
        · exact kpMemAt_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hE'))))
            (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])

theorem isPushEnvAt_wellScoped {d : ℕ} {M D E Y E' : Var}
    (hM : WellScopedVar d M = true) (hD : WellScopedVar d D = true)
    (hE : WellScopedVar d E = true) (hY : WellScopedVar d Y = true)
    (hE' : WellScopedVar d E' = true) :
    WellScoped d (isPushEnvAt M D E Y E') = true := by
  unfold isPushEnvAt
  apply c_ws
  · exact isEnvGraphAt_wellScoped hM hD hE
  · apply c_ws
    · exact m_ws hY hM
    · apply c_ws
      · exact pushEnvExistsAt_wellScoped hM hD hE'
      · apply c_ws
        · exact pushMapZeroAt_wellScoped hE hE'
        · apply c_ws
          · exact pushMapOneAt_wellScoped hY hE'
          · exact pushMapShiftAt_wellScoped hD hE hE'

private theorem vnNat_one_eq_singleton : vnNat.{u} 1 = ({∅} : ZFSet.{u}) := by
  rw [vnNat_succ, vnNat_zero]
  apply ZFSet.ext
  intro z
  simp only [ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.notMem_empty, false_or]

theorem eval_pushMapZeroAt_rankMem_iff {δ : Ordinal.{u}} {d : ℕ} {E E' : Var}
    (hE : WellScopedVar d E = true) (hE' : WellScopedVar d E' = true)
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (pushMapZeroAt E E') (pushMapZeroAt_wellScoped hE hE') A env ↔
      ∀ w : RankModel δ,
        ZFSet.pair (vnNat 0) w.val ∈ (EvalVar E hE A env).val →
        ZFSet.pair (vnNat 0) w.val ∈ (EvalVar E' hE' A env).val := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hzero : ∀ (A' : RankModel δ) (env' : Fin d → RankModel δ)
      (z : RankModel δ),
      Eval rankMem (zeroAt (.b .z)) (zeroAt_wellScoped hb) A' (pushEnv z env') ↔
        z.val = ∅ := by
    intro A' env' z
    rw [eval_zeroAt_rankMem_iff (hv := hb) (h := zeroAt_wellScoped hb) A' (pushEnv z env')]
    rw [evalVar_bound_zero_any]
  have hkpair : ∀ (A' : RankModel δ) (env' : Fin (d + 3) → RankModel δ),
      Eval rankMem (kpairAt (.b .z) (liftVar (.b (.s .z))) (liftVar (.b .z)))
          (kpairAt_wellScoped (d := d + 3) (by simp [WellScopedVar, Index.toNat])
            (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
              WellScopedVar (d + 2) (.b (.s .z)) = true))
            (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
              WellScopedVar (d + 2) (.b .z) = true))) A' env' ↔
        (EvalVar (.b .z) (d := d + 3) (by simp [WellScopedVar, Index.toNat]) A' env').val =
          ZFSet.pair
            (EvalVar (liftVar (.b (.s .z))) (d := d + 3)
              (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
                WellScopedVar (d + 2) (.b (.s .z)) = true)) A' env').val
            (EvalVar (liftVar (.b .z)) (d := d + 3)
              (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
                WellScopedVar (d + 2) (.b .z) = true)) A' env').val := by
    intro A' env'
    exact eval_kpairAt_eq_pair (d := d + 3) _ _ _ A' env'
  simp only [pushMapZeroAt, Eval, allF, impF, kpMemAt,
    evalVar_bound_zero_any, evalVar_bound_one_any,
    evalVar_liftVar_directed, hzero, hkpair,
    not_exists, not_not]
  constructor
  · rintro ⟨y, hy0, hall⟩ w hw
    by_contra hno
    have hpairV : ZFSet.pair (vnNat 0) w.val ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        (EvalVar E hE A env).property hw
    let p : RankModel δ := ⟨ZFSet.pair (vnNat 0) w.val, hpairV⟩
    have hA : ∃ p : RankModel δ, rankMem p (EvalVar E hE A env) ∧
        p.val = ZFSet.pair y.val w.val := by
      refine ⟨p, hw, ?_⟩
      simp only [p, vnNat_zero, hy0]
    have hB : ∀ q : RankModel δ,
        ¬(rankMem q (EvalVar E' hE' A env) ∧ q.val = ZFSet.pair y.val w.val) := by
      intro q hq
      rcases hq with ⟨hqE', hqeq⟩
      apply hno
      have hqeq' : q.val = ZFSet.pair (vnNat 0) w.val := by
        rw [hqeq, hy0, vnNat_zero]
      rw [← hqeq']
      exact hqE'
    exact (hall w) ⟨hA, hB⟩
  · intro hall
    have hδpos : (0 : Ordinal.{u}) < δ :=
      lt_of_le_of_lt (zero_le : (0 : Ordinal.{u}) ≤ ZFSet.rank A.val)
        (ZFSet.mem_vonNeumann.mp A.property)
    have hyM : vnNat.{u} 0 ∈ ZFSet.vonNeumann δ := by
      rw [ZFSet.mem_vonNeumann, rank_vnNat]
      exact hδpos
    let y : RankModel δ := ⟨vnNat 0, hyM⟩
    refine ⟨y, ?_, ?_⟩
    · exact vnNat_zero
    · intro w
      rintro ⟨hA, hB⟩
      rcases hA with ⟨p, hpE, hpeq⟩
      have hpeq' : p.val = ZFSet.pair (vnNat 0) w.val := by
        simpa only [y] using hpeq
      have hpairw : ZFSet.pair (vnNat 0) w.val ∈ (EvalVar E hE A env).val := by
        rw [← hpeq']
        exact hpE
      have hpairwE' : ZFSet.pair (vnNat 0) w.val ∈ (EvalVar E' hE' A env).val :=
        hall w hpairw
      have hpairV : ZFSet.pair (vnNat 0) w.val ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (EvalVar E' hE' A env).property hpairwE'
      let q : RankModel δ := ⟨ZFSet.pair (vnNat 0) w.val, hpairV⟩
      have hqeq : q.val = ZFSet.pair y.val w.val := by
        change ZFSet.pair (vnNat 0) w.val = ZFSet.pair (vnNat 0) w.val
        rfl
      exact hB q ⟨hpairwE', hqeq⟩

theorem eval_pushMapOneAt_rankMem_iff {δ : Ordinal.{u}} {d : ℕ} {Y E' : Var}
    (hY : WellScopedVar d Y = true) (hE' : WellScopedVar d E' = true)
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (pushMapOneAt Y E') (pushMapOneAt_wellScoped hY hE') A env ↔
      ZFSet.pair (vnNat 1) (EvalVar Y hY A env).val ∈
        (EvalVar E' hE' A env).val := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hone : ∀ (A' : RankModel δ) (env' : Fin d → RankModel δ)
      (z : RankModel δ),
      Eval rankMem (oneAt (.b .z)) (oneAt_wellScoped hb) A' (pushEnv z env') ↔
        z.val = vnNat.{u} 1 := by
    intro A' env' z
    rw [eval_oneAt_rankMem_iff (hv := hb) (h := oneAt_wellScoped hb) A' (pushEnv z env')]
    rw [evalVar_bound_zero_any]
    constructor
    · intro h
      rw [vnNat_one_eq_singleton]
      exact h
    · intro h
      rw [vnNat_one_eq_singleton] at h
      exact h
  have hkp : ∀ (A' : RankModel δ) (env' : Fin (d + 1) → RankModel δ),
      Eval rankMem (kpMemAt (liftVar E') (.b .z) (liftVar Y))
          (kpMemAt_wellScoped (liftVar_wellScoped hE')
            (by simp [WellScopedVar, Index.toNat])
            (liftVar_wellScoped hY)) A' env' ↔
        ∃ p : RankModel δ,
          rankMem p (EvalVar (liftVar E') (liftVar_wellScoped hE') A' env') ∧
            p.val = ZFSet.pair
              (EvalVar (.b .z) (by simp [WellScopedVar, Index.toNat]) A' env').val
              (EvalVar (liftVar Y) (liftVar_wellScoped hY) A' env').val := by
    intro A' env'
    exact eval_kpMemAt_rankMem_iff _ _ _ A' env'
  simp only [pushMapOneAt, Eval, evalVar_bound_zero_any,
    evalVar_liftVar_directed, hone, hkp]
  constructor
  · rintro ⟨y, hy, p, hp, hpeq⟩
    rw [← hy, ← hpeq]
    exact hp
  · intro hmem
    have h1mem : ({vnNat 1} : ZFSet.{u}) ∈
        ZFSet.pair (vnNat 1) (EvalVar Y hY A env).val := by
      rw [ZFSet.pair]
      exact (ZFSet.mem_pair).mpr (Or.inl rfl)
    have h1mem' : vnNat 1 ∈ ({vnNat 1} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    have hrank1 : ZFSet.rank (vnNat 1) <
        ZFSet.rank (ZFSet.pair (vnNat 1) (EvalVar Y hY A env).val) :=
      (ZFSet.rank_lt_of_mem h1mem').trans (ZFSet.rank_lt_of_mem h1mem)
    rw [rank_vnNat] at hrank1
    have hrankpair : ZFSet.rank
        (ZFSet.pair (vnNat 1) (EvalVar Y hY A env).val) < δ :=
      (ZFSet.rank_lt_of_mem hmem).trans
        (ZFSet.mem_vonNeumann.mp (EvalVar E' hE' A env).property)
    have h1δ : ((1 : ℕ) : Ordinal.{u}) < δ :=
      hrank1.trans hrankpair
    have hyM : vnNat.{u} 1 ∈ ZFSet.vonNeumann δ := by
      rw [ZFSet.mem_vonNeumann, rank_vnNat]
      exact h1δ
    have hpairV : ZFSet.pair (vnNat 1) (EvalVar Y hY A env).val ∈
        ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        (EvalVar E' hE' A env).property hmem
    let y : RankModel δ := ⟨vnNat 1, hyM⟩
    let p : RankModel δ :=
      ⟨ZFSet.pair (vnNat 1) (EvalVar Y hY A env).val, hpairV⟩
    refine ⟨y, ?_, p, hmem, ?_⟩
    · rfl
    · change ZFSet.pair (vnNat 1) (EvalVar Y hY A env).val =
        ZFSet.pair (vnNat 1) (EvalVar Y hY A env).val
      rfl

theorem eval_pushEnvExistsAt_rankMem_iff {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 3 ≤ δ) {d : ℕ} {M D E' : Var}
    (hM : WellScopedVar d M = true) (hD : WellScopedVar d D = true)
    (hE' : WellScopedVar d E' = true)
    (A : RankModel δ) (env : Fin d → RankModel δ) (n : ℕ)
    (hMv : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hDv : (EvalVar D hD A env).val = vnNat n) :
    Eval rankMem (pushEnvExistsAt M D E')
        (pushEnvExistsAt_wellScoped hM hD hE') A env ↔
      IsEnvGraph (ZFSet.vonNeumann β) (n + 1) (EvalVar E' hE' A env).val := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hcan : WellScoped d (pushEnvExistsAt M D E') = true :=
    pushEnvExistsAt_wellScoped hM hD hE'
  have hEq : pushEnvExistsAt_wellScoped hM hD hE' = hcan := Subsingleton.elim _ _
  rw [hEq]
  change Eval rankMem
    (.q (.c (succAt (liftVar D) (.b .z))
      (isEnvGraphAt (liftVar M) (.b .z) (liftVar E')))) hcan A env ↔ _
  simp only [Eval]
  constructor
  · rintro ⟨y, hs, hc⟩
    have hsucc := succAt_eval_union (d := d + 1) (inp := liftVar D) (out := .b .z)
      (liftVar_wellScoped hD) hb A (pushEnv y env) hs
    rw [evalVar_liftVar hD A y env, hDv, evalVar_bound_zero_any] at hsucc
    have hy : y.val = vnNat (n + 1) := by
      rw [hsucc]
      exact (vnNat_succ n).symm
    have hM' : (EvalVar (liftVar M) (liftVar_wellScoped hM) A (pushEnv y env)).val =
        ZFSet.vonNeumann β := by
      rw [evalVar_liftVar hM A y env]
      exact hMv
    have hE'' : (EvalVar (liftVar E') (liftVar_wellScoped hE') A (pushEnv y env)).val =
        (EvalVar E' hE' A env).val := by
      rw [evalVar_liftVar hE' A y env]
    have hres := (eval_isEnvGraphAt_rankMem_iff (β := β) (δ := δ) hβ hδ
      (d := d + 1) (M := liftVar M) (D := .b .z) (E := liftVar E')
      (liftVar_wellScoped hM) hb (liftVar_wellScoped hE') A (pushEnv y env) (n + 1)
      hM' (by rw [evalVar_bound_zero_any]; exact hy)).mp hc
    rwa [hE''] at hres
  · intro hiso
    have hβδ : β ≤ δ :=
      (le_self_add (a := β) (b := (3 : Ordinal.{u}))).trans hδ
    have hωδ : Ordinal.omega0 ≤ δ := hβ.trans hβδ
    have hyM : vnNat.{u} (n + 1) ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hωδ (n + 1)
    let y : RankModel δ := ⟨vnNat (n + 1), hyM⟩
    have hM' : (EvalVar (liftVar M) (liftVar_wellScoped hM) A (pushEnv y env)).val =
        ZFSet.vonNeumann β := by
      rw [evalVar_liftVar hM A y env]
      exact hMv
    have hE'' : (EvalVar (liftVar E') (liftVar_wellScoped hE') A (pushEnv y env)).val =
        (EvalVar E' hE' A env).val := by
      rw [evalVar_liftVar hE' A y env]
    refine ⟨y, ?_, ?_⟩
    · rw [eval_succAt_iff (E := rankMem) (d := d + 1) (inp := liftVar D)
        (out := .b .z) (liftVar_wellScoped hD) hb A (pushEnv y env)]
      intro z
      rw [evalVar_liftVar hD A y env, evalVar_bound_zero_any]
      change z.val ∈ (vnNat (n + 1) : ZFSet.{u}) ↔
        z.val ∈ (EvalVar D hD A env).val ∨ z = EvalVar D hD A env
      rw [hDv, vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton]
      constructor
      · rintro (hz | hz)
        · exact Or.inl hz
        · exact Or.inr (Subtype.ext (hz.trans hDv.symm))
      · rintro (hz | hz)
        · exact Or.inl hz
        · exact Or.inr ((congrArg Subtype.val hz).trans hDv)
    · apply (eval_isEnvGraphAt_rankMem_iff (β := β) (δ := δ) hβ hδ
        (d := d + 1) (M := liftVar M) (D := .b .z) (E := liftVar E')
        (liftVar_wellScoped hM) hb (liftVar_wellScoped hE') A (pushEnv y env) (n + 1)
        hM' ?_).mpr
      · rw [hE'']
        exact hiso
      · rw [evalVar_bound_zero_any]

theorem eval_pushMapShiftAt_rankMem_iff {δ : Ordinal.{u}} {d : ℕ} {D E E' : Var}
    (hD : WellScopedVar d D = true) (hE : WellScopedVar d E = true)
    (hE' : WellScopedVar d E' = true) (hδ : Ordinal.omega0 ≤ δ)
    (A : RankModel δ) (env : Fin d → RankModel δ) (n : ℕ)
    (hDv : (EvalVar D hD A env).val = vnNat n) :
    Eval rankMem (pushMapShiftAt D E E') (pushMapShiftAt_wellScoped hD hE hE') A env ↔
      ∀ k : ℕ, 1 ≤ k → k < n + 1 → ∀ w : ZFSet.{u},
        ZFSet.pair (vnNat k) w ∈ (EvalVar E hE A env).val →
        ZFSet.pair (vnNat (k + 1)) w ∈ (EvalVar E' hE' A env).val := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hb2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hzeroGen : ∀ (A' : RankModel δ) (env' : Fin (d + 1) → RankModel δ)
      (z : RankModel δ),
      Eval rankMem (zeroAt (.b .z)) (zeroAt_wellScoped hb2) A' (pushEnv z env') ↔
        z.val = ∅ := by
    intro A' env' z
    rw [eval_zeroAt_rankMem_iff (hv := hb2) (h := zeroAt_wellScoped hb2) A' (pushEnv z env')]
    rw [evalVar_bound_zero_any]
  have hsuccD : ∀ (A' : RankModel δ) (env' : Fin d → RankModel δ)
      (z : RankModel δ),
      Eval rankMem (succAt (liftVar D) (.b .z))
          (succAt_wellScoped (liftVar_wellScoped hD) hb) A' (pushEnv z env') ↔
        z.val = (EvalVar D hD A' env').val ∪ {(EvalVar D hD A' env').val} := by
    intro A' env' z
    constructor
    · intro hs
      have h := succAt_eval_union (d := d + 1) (inp := liftVar D) (out := .b .z)
        (liftVar_wellScoped hD) hb A' (pushEnv z env') hs
      rw [evalVar_liftVar hD A' z env', evalVar_bound_zero_any] at h
      exact h
    · intro hz
      rw [eval_succAt_iff (E := rankMem) (d := d + 1) (inp := liftVar D) (out := .b .z)
        (liftVar_wellScoped hD) hb A' (pushEnv z env')]
      intro z'
      rw [evalVar_liftVar hD A' z env', evalVar_bound_zero_any]
      change z'.val ∈ z.val ↔ z'.val ∈ (EvalVar D hD A' env').val ∨ z' = EvalVar D hD A' env'
      rw [hz, ZFSet.mem_union, ZFSet.mem_singleton]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Subtype.ext h)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (congrArg Subtype.val h)
  have hsuccK : ∀ (A' : RankModel δ) (env' : Fin d → RankModel δ)
      (d1 k k1 : RankModel δ),
      Eval rankMem (succAt (.b (.s .z)) (.b .z))
          (succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat]))
          A' (pushEnv k1 (pushEnv k (pushEnv d1 env'))) ↔ k1.val = k.val ∪ {k.val} := by
    intro A' env' d1 k k1
    constructor
    · intro hs
      have h := succAt_eval_union (d := d + 3) (inp := .b (.s .z)) (out := .b .z)
        (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
        A' (pushEnv k1 (pushEnv k (pushEnv d1 env'))) hs
      rw [evalVar_bound_zero_any] at h
      rw [evalVar_bound_one_three_any] at h
      exact h
    · intro hk1
      rw [eval_succAt_iff (E := rankMem) (d := d + 3) (inp := .b (.s .z)) (out := .b .z)
        (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
        A' (pushEnv k1 (pushEnv k (pushEnv d1 env')))]
      intro z
      rw [evalVar_bound_zero_any, evalVar_bound_one_three_any]
      change z.val ∈ k1.val ↔ z.val ∈ k.val ∨ z = k
      rw [hk1, ZFSet.mem_union, ZFSet.mem_singleton]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Subtype.ext h)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (congrArg Subtype.val h)
  have hkpair5 : ∀ (A' : RankModel δ) (env' : Fin (d + 5) → RankModel δ),
      Eval rankMem (kpairAt (.b .z) (liftVar (.b (.s (.s .z)))) (liftVar (.b .z)))
          (kpairAt_wellScoped (d := d + 5) (by simp [WellScopedVar, Index.toNat])
            (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
              WellScopedVar (d + 4) (.b (.s (.s .z))) = true))
            (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
              WellScopedVar (d + 4) (.b .z) = true))) A' env' ↔
        (EvalVar (.b .z) (d := d + 5) (by simp [WellScopedVar, Index.toNat]) A' env').val =
          ZFSet.pair
            (EvalVar (liftVar (.b (.s (.s .z)))) (d := d + 5)
              (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
                WellScopedVar (d + 4) (.b (.s (.s .z))) = true)) A' env').val
            (EvalVar (liftVar (.b .z)) (d := d + 5)
              (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
                WellScopedVar (d + 4) (.b .z) = true)) A' env').val := by
    intro A' env'
    exact eval_kpairAt_eq_pair (d := d + 5) _ _ _ A' env'
  have hkpair5b : ∀ (A' : RankModel δ) (env' : Fin (d + 5) → RankModel δ),
      Eval rankMem (kpairAt (.b .z) (liftVar (.b (.s .z))) (liftVar (.b .z)))
          (kpairAt_wellScoped (d := d + 5) (by simp [WellScopedVar, Index.toNat])
            (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
              WellScopedVar (d + 4) (.b (.s .z)) = true))
            (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
              WellScopedVar (d + 4) (.b .z) = true))) A' env' ↔
        (EvalVar (.b .z) (d := d + 5) (by simp [WellScopedVar, Index.toNat]) A' env').val =
          ZFSet.pair
            (EvalVar (liftVar (.b (.s .z))) (d := d + 5)
              (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
                WellScopedVar (d + 4) (.b (.s .z)) = true)) A' env').val
            (EvalVar (liftVar (.b .z)) (d := d + 5)
              (liftVar_wellScoped (by simp [WellScopedVar, Index.toNat] :
                WellScopedVar (d + 4) (.b .z) = true)) A' env').val := by
    intro A' env'
    exact eval_kpairAt_eq_pair (d := d + 5) _ _ _ A' env'
  simp only [pushMapShiftAt, Eval, allF, impF, kpMemAt,
    evalVar_bound_zero_any, evalVar_bound_one_any,
    evalVar_bound_two_any,
    evalVar_liftVar_directed, hzeroGen, hsuccD, hsuccK, hkpair5, hkpair5b,
    not_exists, not_not]
  constructor
  · rintro ⟨y, hy, hall⟩ k hk1 hk2 w hw
    have hyv : y.val = vnNat (n + 1) := by
      rw [hy, hDv]
      exact (vnNat_succ n).symm
    have hkV : vnNat.{u} k ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hδ k
    have hpE : ZFSet.pair (vnNat k) w ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        (EvalVar E hE A env).property hw
    have hpairw : ({vnNat k, w} : ZFSet.{u}) ∈ ZFSet.pair (vnNat k) w := by
      rw [ZFSet.pair]
      exact (ZFSet.mem_pair).mpr (Or.inr rfl)
    have hwV : w ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpE hpairw)
        ((ZFSet.mem_pair).mpr (Or.inr rfl))
    let x : RankModel δ := ⟨vnNat k, hkV⟩
    let wv : RankModel δ := ⟨w, hwV⟩
    have hxM : x.val ≠ ∅ := by
      intro h
      change vnNat k = ∅ at h
      have h0 : vnNat k = vnNat 0 := by
        rw [h, vnNat_zero]
      have := vnNat_injective h0
      omega
    have hxy : rankMem x y := by
      change vnNat k ∈ y.val
      rw [hyv]
      exact (vnNat_mem_iff k (n + 1)).mpr hk2
    have hP : ∃ p : RankModel δ, rankMem p (EvalVar E hE A env) ∧
        p.val = ZFSet.pair x.val wv.val :=
      ⟨⟨ZFSet.pair (vnNat k) w, hpE⟩, hw, rfl⟩
    by_contra hno
    apply hall x
    refine ⟨⟨hxM, hxy⟩, ?_⟩
    intro x₁ hx₁
    rcases hx₁ with ⟨hx₁val, hx₁H⟩
    have hx₁v : x₁.val = vnNat (k + 1) := by
      rw [hx₁val]
      exact (vnNat_succ k).symm
    apply hx₁H wv
    refine ⟨?_, ?_⟩
    · exact hP
    · intro p' hp'
      rcases hp' with ⟨hp'E, hp'eq⟩
      apply hno
      have hgoal : ZFSet.pair (vnNat (k + 1)) w = p'.val := by
        rw [hp'eq, hx₁v]
      rw [hgoal]
      exact hp'E
  · intro Hnat
    have hyM : vnNat.{u} (n + 1) ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le hδ (n + 1)
    let y : RankModel δ := ⟨vnNat (n + 1), hyM⟩
    refine ⟨y, ?_, ?_⟩
    · rw [hDv]
      exact vnNat_succ n
    · intro x
      rintro ⟨⟨hxne, hxy⟩, hxall⟩
      rcases x with ⟨xv, hxv⟩
      rcases (mem_vnNat_iff').mp hxy with ⟨m, hm, rfl⟩
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        exact hxne vnNat_zero
      have hsuccM : vnNat.{u} (m + 1) ∈ ZFSet.vonNeumann δ :=
        vnNat_mem_vonNeumann_of_omega0_le hδ (m + 1)
      let x1 : RankModel δ := ⟨vnNat (m + 1), hsuccM⟩
      apply hxall x1
      refine ⟨?_, ?_⟩
      · exact vnNat_succ m
      · intro x2
        rintro ⟨⟨p, hpE, hpeq⟩, hQ⟩
        have hmem : ZFSet.pair (vnNat m) x2.val ∈ (EvalVar E hE A env).val := by
          rw [← hpeq]
          exact hpE
        have hout := Hnat m hm1 hm x2.val hmem
        have hpairV : ZFSet.pair (vnNat (m + 1)) x2.val ∈ ZFSet.vonNeumann δ :=
          (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
            (EvalVar E' hE' A env).property hout
        let p' : RankModel δ := ⟨ZFSet.pair (vnNat (m + 1)) x2.val, hpairV⟩
        have hpeq' : p'.val = ZFSet.pair x1.val x2.val := rfl
        exact hQ p' ⟨hout, hpeq'⟩

private theorem pushZero_quantifier_iff {δ : Ordinal.{u}}
    {Ev Ev' : ZFSet.{u}}
    (hEv : ∀ w : ZFSet.{u}, ZFSet.pair (vnNat 0) w ∈ Ev → w ∈ ZFSet.vonNeumann δ) :
    (∀ w : RankModel δ,
        ZFSet.pair (vnNat 0) w.val ∈ Ev → ZFSet.pair (vnNat 0) w.val ∈ Ev') ↔
      (∀ w : ZFSet.{u}, ZFSet.pair (vnNat 0) w ∈ Ev → ZFSet.pair (vnNat 0) w ∈ Ev') := by
  constructor
  · intro h w hw
    exact h ⟨w, hEv w hw⟩ hw
  · intro h w hw
    exact h w.val hw

theorem eval_isPushEnvAt_rankMem_iff {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 3 ≤ δ) {d : ℕ} {M D E Y E' : Var}
    (hM : WellScopedVar d M = true) (hD : WellScopedVar d D = true)
    (hE : WellScopedVar d E = true) (hY : WellScopedVar d Y = true)
    (hE' : WellScopedVar d E' = true)
    (A : RankModel δ) (env : Fin d → RankModel δ) (n : ℕ)
    (hMv : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hDv : (EvalVar D hD A env).val = vnNat n) :
    Eval rankMem (isPushEnvAt M D E Y E')
        (isPushEnvAt_wellScoped hM hD hE hY hE') A env ↔
      IsPushEnv (ZFSet.vonNeumann β) n (EvalVar E hE A env).val
        (EvalVar Y hY A env).val (EvalVar E' hE' A env).val := by
  have hωδ : Ordinal.omega0 ≤ δ :=
    hβ.trans ((le_self_add (a := β) (b := (3 : Ordinal.{u}))).trans hδ)
  have hcan : WellScoped d (isPushEnvAt M D E Y E') = true :=
    isPushEnvAt_wellScoped hM hD hE hY hE'
  have hEq : isPushEnvAt_wellScoped hM hD hE hY hE' = hcan := Subsingleton.elim _ _
  rw [hEq]
  have hgraph := eval_isEnvGraphAt_rankMem_iff (β := β) (δ := δ) hβ hδ
    (d := d) (M := M) (D := D) (E := E) hM hD hE A env n hMv hDv
  have hEx := eval_pushEnvExistsAt_rankMem_iff (β := β) (δ := δ) hβ hδ
    (d := d) (M := M) (D := D) (E' := E') hM hD hE' A env n hMv hDv
  have hZero := eval_pushMapZeroAt_rankMem_iff (d := d) (E := E) (E' := E') hE hE' A env
  have hOne := eval_pushMapOneAt_rankMem_iff (d := d) (Y := Y) (E' := E') hY hE' A env
  have hShift := eval_pushMapShiftAt_rankMem_iff (d := d) (D := D) (E := E) (E' := E')
    hD hE hE' hωδ A env n hDv
  simp only [isPushEnvAt, Eval, hgraph, hEx, hZero, hOne, hShift]
  have hEvzero : ∀ w : ZFSet.{u},
      ZFSet.pair (vnNat 0) w ∈ (EvalVar E hE A env).val →
        w ∈ ZFSet.vonNeumann δ := by
    intro w hw
    have hpV : ZFSet.pair (vnNat 0) w ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        (EvalVar E hE A env).property hw
    have hpairw : ({vnNat 0, w} : ZFSet.{u}) ∈ ZFSet.pair (vnNat 0) w := by
      rw [ZFSet.pair]
      exact (ZFSet.mem_pair).mpr (Or.inr rfl)
    exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
      ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpV hpairw)
      ((ZFSet.mem_pair).mpr (Or.inr rfl))
  rw [pushZero_quantifier_iff hEvzero]
  unfold rankMem
  rw [hMv]
  unfold IsPushEnv
  rfl

/-! ## Regressions for the object-language environment formulas -/

private theorem omega0_lt_add_three : Ordinal.omega0.{u} < Ordinal.omega0.{u} + 3 := by
  have h03 : (0 : Ordinal.{u}) < 3 :=
    lt_of_le_of_lt (zero_le : (0 : Ordinal.{u}) ≤ 1)
      (lt_trans one_lt_two two_lt_three)
  have h := (add_lt_add_iff_left Ordinal.omega0.{u}).mpr h03
  simpa only [add_zero] using h

/-- The tagged-pair formula with all three arguments aliased to the free
variable is false at the zero model element: `0 = Nat.pair 0 0 + 1` is
impossible. -/
theorem tagPairAt_alias_x_zero_false {δ : Ordinal.{u}} (hδ : Ordinal.omega0 ≤ δ) :
    ¬ Eval rankMem (tagPairAt .x .x .x)
        (tagPairAt_wellScoped (d := 0) (by decide) (by decide) (by decide))
        ⟨vnNat 0, vnNat_mem_vonNeumann_of_omega0_le hδ 0⟩ Fin.elim0 := by
  intro h
  have hres := (eval_tagPairAt_rankMem_iff (δ := δ) hδ (d := 0)
    (t := .x) (p := .x) (c := .x) (by decide) (by decide) (by decide)
    (A := ⟨vnNat 0, vnNat_mem_vonNeumann_of_omega0_le hδ 0⟩) (env := Fin.elim0)
    (m := 0) (n := 0) (by simp [EvalVar]) (by simp [EvalVar])).mp h
  have hpq : Nat.pair 0 0 = 0 := by decide
  have hres' : vnNat.{u} 0 = vnNat (Nat.pair 0 0 + 1) := by
    simpa only [EvalVar] using hres
  have h0eq : (0 : ℕ) = Nat.pair 0 0 + 1 := by
    exact vnNat_injective hres'
  omega

/-- In `V_{ω+3}`, the environment-graph formula accepts the canonical graph of
the two-level environment `(0, 1)`. -/
theorem isEnvGraphAt_vOmega_add_three_true :
    ∃ (A : RankModel (Ordinal.omega0.{u} + 3))
      (env : Fin 2 → RankModel (Ordinal.omega0.{u} + 3)),
      Eval rankMem (isEnvGraphAt (.b (.s .z)) (.b .z) .x)
        (isEnvGraphAt_wellScoped (d := 2) (by decide) (by decide) (by decide)) A env := by
  let a0 : RankModel Ordinal.omega0.{u} :=
    ⟨vnNat 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
  let env0 : Fin 2 → RankModel Ordinal.omega0.{u} := fun i =>
    ⟨vnNat (i.val + 1), vnNat_mem_vonNeumann_of_omega0_le le_rfl (i.val + 1)⟩
  let g : ZFSet.{u} := envGraph 2 a0 env0
  have hg : g ∈ ZFSet.vonNeumann (Ordinal.omega0.{u} + 3) :=
    envGraph_mem_vonNeumann le_rfl 2 a0 env0
  let A : RankModel (Ordinal.omega0.{u} + 3) := ⟨g, hg⟩
  let Vω : RankModel (Ordinal.omega0.{u} + 3) :=
    ⟨ZFSet.vonNeumann Ordinal.omega0.{u}, ZFSet.vonNeumann_mem_of_lt omega0_lt_add_three⟩
  let dval : RankModel (Ordinal.omega0.{u} + 3) :=
    ⟨vnNat 2, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt omega0_lt_add_three) 2⟩
  let env : Fin 2 → RankModel (Ordinal.omega0.{u} + 3) :=
    fun i => if i.val = 0 then dval else Vω
  refine ⟨A, env, ?_⟩
  apply (eval_isEnvGraphAt_rankMem_iff (β := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 3) le_rfl le_rfl (d := 2)
    (M := .b (.s .z)) (D := .b .z) (E := .x) (by decide) (by decide) (by decide)
    A env 2 ?_ ?_).mpr
  · change IsEnvGraph (ZFSet.vonNeumann Ordinal.omega0.{u}) 2 A.val
    simpa only [A, g] using isEnvGraph_envGraph a0 env0
  · have : (EvalVar (.b (.s .z)) (by decide : WellScopedVar 2 (.b (.s .z)) = true)
        A env).val = (env 1).val := rfl
    rw [this]
    change (if (1 : Fin 2).val = 0 then dval.val else Vω.val) = ZFSet.vonNeumann Ordinal.omega0.{u}
    simp [Vω]
  · have : (EvalVar (.b .z) (by decide : WellScopedVar 2 (.b .z) = true)
        A env).val = (env 0).val := rfl
    rw [this]
    change (if (0 : Fin 2).val = 0 then dval.val else Vω.val) = vnNat 2
    simp [dval]

/-- In `V_{ω+3}`, the environment-graph formula rejects the canonical graph
when a junk element `∅` (which is not a pair) is inserted. -/
theorem isEnvGraphAt_junk_false :
    ∃ (A : RankModel (Ordinal.omega0.{u} + 3))
      (env : Fin 2 → RankModel (Ordinal.omega0.{u} + 3)),
      ¬ Eval rankMem (isEnvGraphAt (.b (.s .z)) (.b .z) .x)
        (isEnvGraphAt_wellScoped (d := 2) (by decide) (by decide) (by decide)) A env := by
  let a0 : RankModel Ordinal.omega0.{u} :=
    ⟨vnNat 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
  let env0 : Fin 2 → RankModel Ordinal.omega0.{u} := fun i =>
    ⟨vnNat (i.val + 1), vnNat_mem_vonNeumann_of_omega0_le le_rfl (i.val + 1)⟩
  let g : ZFSet.{u} := envGraph 2 a0 env0
  let junk : ZFSet.{u} := insert (vnNat 0) g
  have hg : g ∈ ZFSet.vonNeumann (Ordinal.omega0.{u} + 3) :=
    envGraph_mem_vonNeumann le_rfl 2 a0 env0
  have hgrank : ZFSet.rank g ≤ Ordinal.omega0.{u} + 2 :=
    isEnvGraph_rank_le le_rfl (isEnvGraph_envGraph a0 env0)
  have hgranklt : ZFSet.rank g < Ordinal.omega0.{u} + 3 :=
    hgrank.trans_lt (add_lt_add_right two_lt_three Ordinal.omega0.{u})
  have hjunk : junk ∈ ZFSet.vonNeumann (Ordinal.omega0.{u} + 3) := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_insert]
    apply max_lt
    · rw [rank_vnNat, Order.succ_eq_add_one, Nat.cast_zero, zero_add]
      exact Ordinal.one_lt_omega0.trans_le
        (le_self_add (a := Ordinal.omega0.{u}) (b := (3 : Ordinal.{u})))
    · exact hgranklt
  let A : RankModel (Ordinal.omega0.{u} + 3) := ⟨junk, hjunk⟩
  let Vω : RankModel (Ordinal.omega0.{u} + 3) :=
    ⟨ZFSet.vonNeumann Ordinal.omega0.{u}, ZFSet.vonNeumann_mem_of_lt omega0_lt_add_three⟩
  let dval : RankModel (Ordinal.omega0.{u} + 3) :=
    ⟨vnNat 2, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt omega0_lt_add_three) 2⟩
  let env : Fin 2 → RankModel (Ordinal.omega0.{u} + 3) :=
    fun i => if i.val = 0 then dval else Vω
  refine ⟨A, env, ?_⟩
  rw [eval_isEnvGraphAt_rankMem_iff (β := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 3) le_rfl le_rfl (d := 2)
    (M := .b (.s .z)) (D := .b .z) (E := .x) (by decide) (by decide) (by decide)
    A env 2 ?_ ?_]
  · intro hiso
    rcases hiso.1 (vnNat 0) (ZFSet.mem_insert _ _) with ⟨k, hk, w, hwM, heq⟩
    have hmem : ({vnNat k} : ZFSet.{u}) ∈ ZFSet.pair (vnNat k) w := by
      rw [ZFSet.pair]
      exact (ZFSet.mem_pair).mpr (Or.inl rfl)
    rw [← heq, vnNat_zero] at hmem
    exact ZFSet.notMem_empty _ hmem
  · have : (EvalVar (.b (.s .z)) (by decide : WellScopedVar 2 (.b (.s .z)) = true)
        A env).val = (env 1).val := rfl
    rw [this]
    change (if (1 : Fin 2).val = 0 then dval.val else Vω.val) = ZFSet.vonNeumann Ordinal.omega0.{u}
    simp [Vω]
  · have : (EvalVar (.b .z) (by decide : WellScopedVar 2 (.b .z) = true)
        A env).val = (env 0).val := rfl
    rw [this]
    change (if (0 : Fin 2).val = 0 then dval.val else Vω.val) = vnNat 2
    simp [dval]

#print axioms envGraph
#print axioms mem_envGraph_iff
#print axioms pair_zero_mem_envGraph
#print axioms pair_succ_mem_envGraph
#print axioms pair_vnNat_mem_envGraph_iff
#print axioms pair_codeVar_mem_envGraph
#print axioms IsEnvGraph
#print axioms IsPushEnv
#print axioms IsPushEnv.envGraph_left
#print axioms IsPushEnv.mem_y
#print axioms IsPushEnv.envGraph_right
#print axioms IsPushEnv.mem_zero
#print axioms IsPushEnv.mem_one
#print axioms IsPushEnv.mem_shift
#print axioms IsEnvGraph.exists_pair
#print axioms IsEnvGraph.unique_value
#print axioms isEnvGraph_envGraph
#print axioms isEnvGraph_iff_exists_env
#print axioms isPushEnv_envGraph
#print axioms isPushEnv_mem_of_mem
#print axioms isPushEnv_unique
#print axioms isPushEnv_envGraph_iff
#print axioms rank_pair_le_add_two
#print axioms rank_kpair_le_add_one
#print axioms isEnvGraph_rank_le
#print axioms isEnvGraph_mem_vonNeumann
#print axioms envGraph_mem_vonNeumann
#print axioms truthPair_rank_lt
#print axioms omega0_le_of_add_le
#print axioms truthSet
#print axioms mem_truthSet_iff
#print axioms truthSet_rank_le
#print axioms truthSet_mem_vonNeumann
#print axioms uniform_rank_slack_six
#print axioms natConstAt
#print axioms natConstAt_wellScoped
#print axioms eval_natConstAt_rankMem_iff
#print axioms tagPairAt
#print axioms tagPairAt_wellScoped
#print axioms eval_tagPairAt_rankMem_iff
#print axioms tagConstAt
#print axioms tagConstAt_wellScoped
#print axioms eval_tagConstAt_rankMem_iff
#print axioms IsEnvGraphOver
#print axioms isEnvGraph_iff_isEnvGraphOver
#print axioms isEnvGraphCoreAt
#print axioms isEnvGraphAt
#print axioms isEnvGraphCoreAt_wellScoped
#print axioms isEnvGraphAt_wellScoped
#print axioms eval_isEnvGraphCoreAt_rankMem_iff
#print axioms eval_isEnvGraphAt_rankMem_iff
#print axioms kpMemAt
#print axioms kpMemAt_wellScoped
#print axioms eval_kpMemAt_rankMem_iff
#print axioms pushEnvExistsAt
#print axioms pushMapZeroAt
#print axioms pushMapOneAt
#print axioms pushMapShiftAt
#print axioms isPushEnvAt
#print axioms pushEnvExistsAt_wellScoped
#print axioms pushMapZeroAt_wellScoped
#print axioms pushMapOneAt_wellScoped
#print axioms pushMapShiftAt_wellScoped
#print axioms isPushEnvAt_wellScoped
#print axioms eval_pushMapZeroAt_rankMem_iff
#print axioms eval_pushMapOneAt_rankMem_iff
#print axioms eval_pushEnvExistsAt_rankMem_iff
#print axioms eval_pushMapShiftAt_rankMem_iff
#print axioms eval_isPushEnvAt_rankMem_iff
#print axioms tagPairAt_alias_x_zero_false
#print axioms isEnvGraphAt_vOmega_add_three_true
#print axioms isEnvGraphAt_junk_false

end Kether
