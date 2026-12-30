/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.OrigHenkin

/-!
# Preservation of `WO(U(0))` across every `Henkin₁` completion

This module ports the first-order formula `origWOU0Formula` asserting that its
free variable `x₀` is a strict well-order on `gardenU h 0` (referenced via
`u(∅)` inside `gardenU h 1`), proves its evaluator soundness and syntactic
properties (`hasTheta = false`, `freeVars = {0}`), and establishes Theorem C
Part 2 (`LEVEL4_SPEC §3`): for EVERY weak `Henkin₁` completion `Θ` at layer `1`,
the witness `Θ (vnNat (origMetaCode origWOU0Formula))` belongs to `gardenU h 1`
and is a strict well-order on `gardenU h 0`.
-/

set_option linter.style.longLine false
@[expose] public section

namespace Kether.Garden

attribute [local instance] Classical.propDecidable

/-! ## Private helper lemmas for `gardenU h 0` and `gardenU h 1` -/

private theorem one_lt_eps0 : (1 : Ordinal.{0}) < eps0 := by
  have h1 : (1 : Ordinal.{0}) < omegaTower 1 := by
    simp [omegaTower]
  exact lt_of_lt_of_le h1 (Ordinal.le_iSup (fun k : ℕ => omegaTower k) 1)

private theorem one_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) :
    (1 : Ordinal.{0}) < leastTI h :=
  lt_trans Ordinal.one_lt_omega0 (TI.omega0_lt (leastTI_TI h))

private theorem gardenUFnAt_one_empty (h : ∃ κ : Ordinal.{0}, TI κ) :
    gardenUFnAt h 1 (∅ : ZFSet.{0}) = gardenU h 0 := by
  simpa [Ordinal.toZFSet_zero] using
    gardenUFnAt_toZFSet_of_lt h (β := 0) (α := 1) zero_lt_one

private theorem gardenU_one_isSuccLimit (h : ∃ κ : Ordinal.{0}, TI κ) :
    Order.IsSuccLimit (inaccOrd h 1) :=
  Grothendieck.isSuccLimit_of_card_inaccessible
    (inaccOrd_card_isInaccessible_all h 1 (one_lt_leastTI h))
    (inaccOrd_card_ord_eq_all h 1 (one_lt_leastTI h))

private theorem gardenU_one_singleton_mem (h : ∃ κ : Ordinal.{0}, TI κ)
    {x : ZFSet.{0}} (hx : x ∈ gardenU h 1) : ({x} : ZFSet.{0}) ∈ gardenU h 1 :=
  Grothendieck.singleton_mem (gardenU_one_isSuccLimit h) hx

private theorem gardenU_one_pair_mem (h : ∃ κ : Ordinal.{0}, TI κ)
    {x y : ZFSet.{0}} (hx : x ∈ gardenU h 1) (hy : y ∈ gardenU h 1) :
    ({x, y} : ZFSet.{0}) ∈ gardenU h 1 :=
  Grothendieck.pair_mem (gardenU_one_isSuccLimit h) hx hy

private theorem gardenU_one_kpair_mem (h : ∃ κ : Ordinal.{0}, TI κ)
    {a b : ZFSet.{0}} (ha : a ∈ gardenU h 1) (hb : b ∈ gardenU h 1) :
    ZFSet.pair a b ∈ gardenU h 1 := by
  rw [ZFSet.pair]
  exact gardenU_one_pair_mem h (gardenU_one_singleton_mem h ha)
    (gardenU_one_pair_mem h ha hb)

private theorem gardenU_zero_mem_one (h : ∃ κ : Ordinal.{0}, TI κ) :
    gardenU h 0 ∈ gardenU h 1 := by
  rw [gardenU, gardenU, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
  exact inaccOrd_strictMono_all h zero_lt_one (one_lt_leastTI h)

private theorem mem_gardenU_one_of_mem_zero (h : ∃ κ : Ordinal.{0}, TI κ)
    {a : ZFSet.{0}} (ha : a ∈ gardenU h 0) : a ∈ gardenU h 1 :=
  (ZFSet.isTransitive_vonNeumann (inaccOrd h 1)).subset_of_mem
    (gardenU_zero_mem_one h) ha

private theorem globalWellOrderOn_zero_mem_one (h : ∃ κ : Ordinal.{0}, TI κ) :
    globalWellOrderOn (gardenU h 0) ∈ gardenU h 1 := by
  have hlim := gardenU_one_isSuccLimit h
  have hpow1 : ZFSet.powerset (gardenU h 0) ∈ gardenU h 1 :=
    Grothendieck.powerset_mem hlim (gardenU_zero_mem_one h)
  have hpow2 : ZFSet.powerset (ZFSet.powerset (gardenU h 0)) ∈ gardenU h 1 :=
    Grothendieck.powerset_mem hlim hpow1
  unfold globalWellOrderOn
  exact Grothendieck.sep_mem hpow2 _

private theorem vnNat_mem_gardenU_one (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) :
    vnNat.{0} n ∈ gardenU h 1 := by
  rw [gardenU, ZFSet.mem_vonNeumann, vnNat, Ordinal.rank_toZFSet]
  exact lt_trans (Ordinal.natCast_lt_omega0 n)
    (Grothendieck.omega0_lt_of_card_inaccessible
      (inaccOrd_card_isInaccessible_all h 1 (one_lt_leastTI h)))

/-! ## Kuratowski pairing and relation membership inside `U` -/

/-- Membership in a singleton, stated inside `U`. -/
def origSingletonAt (z a : ℕ) : OrigFormula :=
  origForall 21 (origIff (.mem (.var 21) (.var z)) (origEqVar 21 a 22))

/-- Membership in an unordered pair, stated inside `U`. -/
def origDoubletonAt (z a b : ℕ) : OrigFormula :=
  origForall 21 (origIff (.mem (.var 21) (.var z))
    (origOr (origEqVar 21 a 22) (origEqVar 21 b 22)))

/-- `p` is the Kuratowski pair of `a` and `b`, stated inside `U`. -/
def origPairAt (p a b : ℕ) : OrigFormula :=
  origForall 20 (origIff (.mem (.var 20) (.var p))
    (origOr (origSingletonAt 20 a) (origDoubletonAt 20 a b)))

/-- The relation membership `(a, b) ∈ R`, with the pair witnessed inside `U`. -/
def origRelMemb (R a b : ℕ) : OrigFormula :=
  .ex 19 (origAnd (.mem (.var 19) (.var R)) (origPairAt 19 a b))

private theorem origEvalWith_origSingletonAt (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (z a : ℕ)
    (hU : U.IsTransitive) (hz : env z ∈ U) (ha : env a ∈ U)
    (hz21 : z ≠ 21) (ha21 : a ≠ 21) (ha22 : a ≠ 22) :
    OrigEvalWith U uFn tFn (origSingletonAt z a) env ↔ env z = ({env a} : ZFSet.{0}) := by
  unfold origSingletonAt
  rw [origEvalWith_origForall]
  have hbody : ∀ y ∈ U, (OrigEvalWith U uFn tFn
      (origIff (.mem (.var 21) (.var z)) (origEqVar 21 a 22))
      (Function.update env 21 y) ↔ (y ∈ env z ↔ y = env a)) := by
    intro y hy
    rw [origEvalWith_origIff]
    have h1 : OrigEvalWith U uFn tFn (.mem (.var 21) (.var z))
        (Function.update env 21 y) ↔ y ∈ env z := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hz21]
    have h2 : OrigEvalWith U uFn tFn (origEqVar 21 a 22)
        (Function.update env 21 y) ↔ y = env a := by
      have hzU : Function.update env 21 y 21 ∈ U := by simpa using hy
      have haU : Function.update env 21 y a ∈ U := by
        simpa [Function.update, ha21] using ha
      have hEq := origEvalWith_origEqVar_eq U uFn tFn (Function.update env 21 y) 21 a 22 hU
        hzU haU (by decide) ha22
      simpa [Function.update, ha21] using hEq
    rw [h1, h2]
  constructor
  · intro h
    apply ZFSet.ext
    intro y
    by_cases hy : y ∈ U
    · rw [ZFSet.mem_singleton]
      exact (hbody y hy).mp (h y hy)
    · have hnotz : y ∉ env z := fun h' => hy (hU.subset_of_mem hz h')
      have hnoth : y ∉ ({env a} : ZFSet.{0}) := by
        rw [ZFSet.mem_singleton]
        intro heq
        exact hy (heq ▸ ha)
      simp [hnotz, hnoth]
  · intro heq y hy
    rw [hbody y hy, heq, ZFSet.mem_singleton]

private theorem origEvalWith_origDoubletonAt (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (z a b : ℕ)
    (hU : U.IsTransitive) (hz : env z ∈ U) (ha : env a ∈ U) (hb : env b ∈ U)
    (hz21 : z ≠ 21) (ha21 : a ≠ 21) (hb21 : b ≠ 21)
    (ha22 : a ≠ 22) (hb22 : b ≠ 22) :
    OrigEvalWith U uFn tFn (origDoubletonAt z a b) env ↔
      env z = ({env a, env b} : ZFSet.{0}) := by
  unfold origDoubletonAt
  rw [origEvalWith_origForall]
  have hbody : ∀ y ∈ U, (OrigEvalWith U uFn tFn
      (origIff (.mem (.var 21) (.var z))
        (origOr (origEqVar 21 a 22) (origEqVar 21 b 22)))
      (Function.update env 21 y) ↔ (y ∈ env z ↔ y = env a ∨ y = env b)) := by
    intro y hy
    rw [origEvalWith_origIff, origEvalWith_origOr]
    have h1 : OrigEvalWith U uFn tFn (.mem (.var 21) (.var z))
        (Function.update env 21 y) ↔ y ∈ env z := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hz21]
    have h2a : OrigEvalWith U uFn tFn (origEqVar 21 a 22)
        (Function.update env 21 y) ↔ y = env a := by
      have hzU : Function.update env 21 y 21 ∈ U := by simpa using hy
      have haU : Function.update env 21 y a ∈ U := by
        simpa [Function.update, ha21] using ha
      have hEq := origEvalWith_origEqVar_eq U uFn tFn (Function.update env 21 y) 21 a 22 hU
        hzU haU (by decide) ha22
      simpa [Function.update, ha21] using hEq
    have h2b : OrigEvalWith U uFn tFn (origEqVar 21 b 22)
        (Function.update env 21 y) ↔ y = env b := by
      have hzU : Function.update env 21 y 21 ∈ U := by simpa using hy
      have hbU : Function.update env 21 y b ∈ U := by
        simpa [Function.update, hb21] using hb
      have hEq := origEvalWith_origEqVar_eq U uFn tFn (Function.update env 21 y) 21 b 22 hU
        hzU hbU (by decide) hb22
      simpa [Function.update, hb21] using hEq
    rw [h1, h2a, h2b]
  constructor
  · intro h
    apply ZFSet.ext
    intro y
    by_cases hy : y ∈ U
    · rw [ZFSet.mem_pair]
      exact (hbody y hy).mp (h y hy)
    · have hnotz : y ∉ env z := fun h' => hy (hU.subset_of_mem hz h')
      have hnoth : y ∉ ({env a, env b} : ZFSet.{0}) := by
        rw [ZFSet.mem_pair]
        rintro (rfl | rfl)
        · exact hy ha
        · exact hy hb
      simp [hnotz, hnoth]
  · intro heq y hy
    rw [hbody y hy, heq, ZFSet.mem_pair]

private theorem origEvalWith_origPairAt (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (p a b : ℕ)
    (hU : U.IsTransitive) (hp : env p ∈ U) (ha : env a ∈ U) (hb : env b ∈ U)
    (hp20 : p ≠ 20) (ha20 : a ≠ 20) (hb20 : b ≠ 20)
    (ha21 : a ≠ 21) (hb21 : b ≠ 21) (ha22 : a ≠ 22) (hb22 : b ≠ 22)
    (hsing : ({env a} : ZFSet.{0}) ∈ U) (hdouble : ({env a, env b} : ZFSet.{0}) ∈ U) :
    OrigEvalWith U uFn tFn (origPairAt p a b) env ↔
      env p = ZFSet.pair (env a) (env b) := by
  unfold origPairAt
  rw [origEvalWith_origForall]
  have hbody : ∀ z ∈ U, (OrigEvalWith U uFn tFn
      (origIff (.mem (.var 20) (.var p))
        (origOr (origSingletonAt 20 a) (origDoubletonAt 20 a b)))
      (Function.update env 20 z) ↔ (z ∈ env p ↔ z = {env a} ∨ z = {env a, env b})) := by
    intro z hz
    rw [origEvalWith_origIff, origEvalWith_origOr]
    have h1 : OrigEvalWith U uFn tFn (.mem (.var 20) (.var p))
        (Function.update env 20 z) ↔ z ∈ env p := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hp20]
    have h2a : OrigEvalWith U uFn tFn (origSingletonAt 20 a)
        (Function.update env 20 z) ↔ z = {env a} := by
      have hzU : Function.update env 20 z 20 ∈ U := by simpa using hz
      have haU : Function.update env 20 z a ∈ U := by
        simpa [Function.update, ha20] using ha
      have hEq := origEvalWith_origSingletonAt U uFn tFn (Function.update env 20 z) 20 a hU
        hzU haU (by decide) ha21 ha22
      simpa [Function.update, ha20] using hEq
    have h2b : OrigEvalWith U uFn tFn (origDoubletonAt 20 a b)
        (Function.update env 20 z) ↔ z = {env a, env b} := by
      have hzU : Function.update env 20 z 20 ∈ U := by simpa using hz
      have haU : Function.update env 20 z a ∈ U := by
        simpa [Function.update, ha20] using ha
      have hbU : Function.update env 20 z b ∈ U := by
        simpa [Function.update, hb20] using hb
      have hEq := origEvalWith_origDoubletonAt U uFn tFn (Function.update env 20 z) 20 a b hU
        hzU haU hbU (by decide) ha21 hb21 ha22 hb22
      simpa [Function.update, ha20, hb20] using hEq
    rw [h1, h2a, h2b]
  have hpairmem : ∀ z, z ∈ ZFSet.pair (env a) (env b) ↔
      z = {env a} ∨ z = {env a, env b} := by
    intro z
    simp [ZFSet.pair]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    by_cases hz : z ∈ U
    · rw [hpairmem]
      exact (hbody z hz).mp (h z hz)
    · have hnotp : z ∉ env p := fun h' => hz (hU.subset_of_mem hp h')
      have hnoth : z ∉ ZFSet.pair (env a) (env b) := by
        rw [hpairmem]
        rintro (rfl | rfl)
        · exact hz hsing
        · exact hz hdouble
      simp [hnotp, hnoth]
  · intro heq z hz
    rw [hbody z hz, heq, hpairmem]

private theorem origEvalWith_origRelMemb (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (R a b : ℕ)
    (hU : U.IsTransitive) (_hR : env R ∈ U) (ha : env a ∈ U) (hb : env b ∈ U)
    (hR19 : R ≠ 19) (ha19 : a ≠ 19) (hb19 : b ≠ 19)
    (ha20 : a ≠ 20) (hb20 : b ≠ 20) (ha21 : a ≠ 21) (hb21 : b ≠ 21)
    (ha22 : a ≠ 22) (hb22 : b ≠ 22)
    (hsing : ({env a} : ZFSet.{0}) ∈ U) (hdouble : ({env a, env b} : ZFSet.{0}) ∈ U)
    (hpairU : ZFSet.pair (env a) (env b) ∈ U) :
    OrigEvalWith U uFn tFn (origRelMemb R a b) env ↔
      ZFSet.pair (env a) (env b) ∈ env R := by
  unfold origRelMemb
  simp only [OrigEvalWith, origEvalWith_origAnd]
  constructor
  · rintro ⟨p, hpU, hpR, hpairEval⟩
    have hpeq : p = ZFSet.pair (env a) (env b) := by
      have ha' : Function.update env 19 p a ∈ U := by simpa [Function.update, ha19] using ha
      have hb' : Function.update env 19 p b ∈ U := by simpa [Function.update, hb19] using hb
      have hsing' : ({Function.update env 19 p a} : ZFSet.{0}) ∈ U := by
        simpa [Function.update, ha19] using hsing
      have hdouble' : ({Function.update env 19 p a, Function.update env 19 p b} : ZFSet.{0}) ∈ U := by
        simpa [Function.update, ha19, hb19] using hdouble
      have hEq := (origEvalWith_origPairAt U uFn tFn (Function.update env 19 p) 19 a b hU
        (by simpa using hpU) ha' hb' (by decide) ha20 hb20 ha21 hb21 ha22 hb22
        hsing' hdouble').1 hpairEval
      simpa [Function.update, ha19, hb19] using hEq
    have hpR' : p ∈ env R := by simpa [OrigEvalTerm, Function.update, hR19] using hpR
    exact hpeq ▸ hpR'
  · intro hpR
    refine ⟨ZFSet.pair (env a) (env b), hpairU, ?_, ?_⟩
    · simpa [OrigEvalTerm, Function.update, hR19] using hpR
    · have ha' : Function.update env 19 (ZFSet.pair (env a) (env b)) a ∈ U := by
        simpa [Function.update, ha19] using ha
      have hb' : Function.update env 19 (ZFSet.pair (env a) (env b)) b ∈ U := by
        simpa [Function.update, hb19] using hb
      have hsing' : ({Function.update env 19 (ZFSet.pair (env a) (env b)) a} : ZFSet.{0}) ∈ U := by
        simpa [Function.update, ha19] using hsing
      have hdouble' : ({Function.update env 19 (ZFSet.pair (env a) (env b)) a,
          Function.update env 19 (ZFSet.pair (env a) (env b)) b} : ZFSet.{0}) ∈ U := by
        simpa [Function.update, ha19, hb19] using hdouble
      exact (origEvalWith_origPairAt U uFn tFn
        (Function.update env 19 (ZFSet.pair (env a) (env b))) 19 a b hU
        (by simpa using hpairU) ha' hb' (by decide) ha20 hb20 ha21 hb21 ha22 hb22
        hsing' hdouble').2 (by simp [Function.update, ha19, hb19])

/-! ## The `WO(U(0))` formula and its semantics inside `gardenU h 1` -/

/-- Every element of `x₀` is a Kuratowski pair of elements of `u(∅)`. -/
def origWOUPairF : OrigFormula :=
  origForall 1 (.imp (.mem (.var 1) (.var 0))
    (.ex 2 (origAnd (.mem (.var 2) (.univ (.const 0)))
      (.ex 3 (origAnd (.mem (.var 3) (.univ (.const 0))) (origPairAt 1 2 3))))))

/-- Irreflexivity of `x₀` on `u(∅)`. -/
def origWOUIrreflF : OrigFormula :=
  origForall 1 (.imp (.mem (.var 1) (.univ (.const 0)))
    (.neg (origRelMemb 0 1 1)))

/-- Transitivity of `x₀` on `u(∅)`. -/
def origWOUTransF : OrigFormula :=
  origForall 1 (.imp (.mem (.var 1) (.univ (.const 0)))
    (origForall 2 (.imp (.mem (.var 2) (.univ (.const 0)))
      (origForall 3 (.imp (.mem (.var 3) (.univ (.const 0)))
        (.imp (origAnd (origRelMemb 0 1 2) (origRelMemb 0 2 3))
          (origRelMemb 0 1 3)))))))

/-- Trichotomy/linearity of `x₀` on distinct elements of `u(∅)`. -/
def origWOULinearF : OrigFormula :=
  origForall 1 (.imp (.mem (.var 1) (.univ (.const 0)))
    (origForall 2 (.imp (.mem (.var 2) (.univ (.const 0)))
      (.imp (.neg (origEqVar 1 2 3))
        (origOr (origRelMemb 0 1 2) (origRelMemb 0 2 1))))))

/-- Well-foundedness of `x₀` on nonempty subsets of `u(∅)`. -/
def origWOUWellF : OrigFormula :=
  origForall 1 (.imp
    (origAnd
      (origForall 2 (.imp (.mem (.var 2) (.var 1)) (.mem (.var 2) (.univ (.const 0)))))
      (.ex 3 (.mem (.var 3) (.var 1))))
    (.ex 4 (origAnd (.mem (.var 4) (.var 1))
      (origForall 5 (.imp (.mem (.var 5) (.var 1)) (.neg (origRelMemb 0 5 4)))))))

/-- The formula saying that `x₀` is a strict well-ordering of `gardenU h 0`. -/
def origWOU0Formula : OrigFormula :=
  origAnd origWOUPairF (origAnd origWOUIrreflF
    (origAnd origWOUTransF (origAnd origWOULinearF origWOUWellF)))

@[simp] private theorem origEvalTerm_univ_const_zero (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) :
    OrigEvalTerm (gardenU h 1) (gardenUFnAt h 1) tFn env (.univ (.const 0)) =
      gardenU h 0 := by
  simp [OrigEvalTerm, gardenUFnAt_one_empty]

private theorem origEvalWith_wouPair (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ gardenU h 1) :
    OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn origWOUPairF env ↔
      ∀ p ∈ env 0, ∃ a ∈ gardenU h 0, ∃ b ∈ gardenU h 0, p = ZFSet.pair a b := by
  have hU : (gardenU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
  unfold origWOUPairF
  rw [origEvalWith_origForall]
  constructor
  · intro hall p hp
    have hpU : p ∈ gardenU h 1 := hU.subset_of_mem hR hp
    have hb := hall p hpU
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalTerm_univ_const_zero] at hb
    have hmem : OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn (.mem (.var 1) (.var 0))
        (Function.update env 1 p) := by
      simpa [OrigEvalWith, OrigEvalTerm, Function.update] using hp
    rcases hb hmem with ⟨a, _, ha0, b, _, hb0, hpair⟩
    refine ⟨a, ha0, b, hb0, ?_⟩
    have hmem0 : a ∈ gardenU h 1 := mem_gardenU_one_of_mem_zero h ha0
    have hmem1 : b ∈ gardenU h 1 := mem_gardenU_one_of_mem_zero h hb0
    have hEq := (origEvalWith_origPairAt (gardenU h 1) (gardenUFnAt h 1) tFn
      (Function.update (Function.update (Function.update env 1 p) 2 a) 3 b) 1 2 3
      hU (by simpa [Function.update] using hpU) (by simpa [Function.update] using hmem0)
      (by simpa [Function.update] using hmem1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa [Function.update] using gardenU_one_singleton_mem h hmem0)
      (by simpa [Function.update] using gardenU_one_pair_mem h hmem0 hmem1)).1 hpair
    simpa [Function.update] using hEq
  · intro hall p hpU
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalTerm_univ_const_zero]
    intro hp
    have hp0 : p ∈ env 0 := by simpa [OrigEvalTerm, Function.update] using hp
    obtain ⟨a, ha0, b, hb0, hpEq⟩ := hall p hp0
    have hmem0 : a ∈ gardenU h 1 := mem_gardenU_one_of_mem_zero h ha0
    have hmem1 : b ∈ gardenU h 1 := mem_gardenU_one_of_mem_zero h hb0
    have hpairEval : OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn (origPairAt 1 2 3)
        (Function.update (Function.update (Function.update env 1 p) 2 a) 3 b) :=
      (origEvalWith_origPairAt (gardenU h 1) (gardenUFnAt h 1) tFn
        (Function.update (Function.update (Function.update env 1 p) 2 a) 3 b) 1 2 3
        hU (by simpa [Function.update] using hpU) (by simpa [Function.update] using hmem0)
        (by simpa [Function.update] using hmem1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simpa [Function.update] using gardenU_one_singleton_mem h hmem0)
        (by simpa [Function.update] using gardenU_one_pair_mem h hmem0 hmem1)).2
        (by simpa [Function.update] using hpEq)
    exact ⟨a, hmem0, ha0, b, hmem1, hb0, hpairEval⟩

private theorem origEvalWith_wouIrrefl (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ gardenU h 1) :
    OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn origWOUIrreflF env ↔
      ∀ a ∈ gardenU h 0, ZFSet.pair a a ∉ env 0 := by
  have hU : (gardenU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
  unfold origWOUIrreflF
  rw [origEvalWith_origForall]
  have hrelAt : ∀ a ∈ gardenU h 1,
      OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn (origRelMemb 0 1 1)
        (Function.update env 1 a) ↔ ZFSet.pair a a ∈ env 0 := by
    intro a haU
    have hEq := origEvalWith_origRelMemb (gardenU h 1) (gardenUFnAt h 1) tFn
      (Function.update env 1 a) 0 1 1 hU (by simpa [Function.update] using hR) haU haU
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (by simpa [Function.update] using gardenU_one_singleton_mem h haU)
      (by simpa [Function.update] using gardenU_one_pair_mem h haU haU)
      (by simpa [Function.update] using gardenU_one_kpair_mem h haU haU)
    simpa [Function.update] using hEq
  constructor
  · intro hall a ha0 hpairmem
    have haU : a ∈ gardenU h 1 := mem_gardenU_one_of_mem_zero h ha0
    have hb := hall a haU
    simp only [OrigEvalWith, origEvalTerm_univ_const_zero] at hb
    have hnot := hb (by simpa [OrigEvalTerm, Function.update] using ha0)
    exact hnot ((hrelAt a haU).2 hpairmem)
  · intro hzero a haU
    simp only [OrigEvalWith, origEvalTerm_univ_const_zero]
    intro hmem hrelEval
    have ha0 : a ∈ gardenU h 0 := by simpa [OrigEvalTerm, Function.update] using hmem
    exact hzero a ha0 ((hrelAt a haU).1 hrelEval)

private theorem origEvalWith_wouTrans (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ gardenU h 1) :
    OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn origWOUTransF env ↔
      ∀ a ∈ gardenU h 0, ∀ b ∈ gardenU h 0, ∀ c ∈ gardenU h 0,
        ZFSet.pair a b ∈ env 0 → ZFSet.pair b c ∈ env 0 →
        ZFSet.pair a c ∈ env 0 := by
  have hU : (gardenU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
  unfold origWOUTransF
  rw [origEvalWith_origForall]
  have hrels : ∀ (a b c : ZFSet.{0}),
      a ∈ gardenU h 1 → b ∈ gardenU h 1 → c ∈ gardenU h 1 →
      let env' := Function.update (Function.update (Function.update env 1 a) 2 b) 3 c
      (OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn (origRelMemb 0 1 2) env' ↔
          ZFSet.pair a b ∈ env 0) ∧
      (OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn (origRelMemb 0 2 3) env' ↔
          ZFSet.pair b c ∈ env 0) ∧
      (OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn (origRelMemb 0 1 3) env' ↔
          ZFSet.pair a c ∈ env 0) := by
    intro a b c haU hbU hcU
    let env' := Function.update (Function.update (Function.update env 1 a) 2 b) 3 c
    refine ⟨?_, ?_, ?_⟩
    · have hEq := origEvalWith_origRelMemb (gardenU h 1) (gardenUFnAt h 1) tFn env' 0 1 2 hU
        (by simpa [env', Function.update] using hR)
        (by simpa [env', Function.update] using haU)
        (by simpa [env', Function.update] using hbU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
        (by simpa [env', Function.update] using gardenU_one_singleton_mem h haU)
        (by simpa [env', Function.update] using gardenU_one_pair_mem h haU hbU)
        (by simpa [env', Function.update] using gardenU_one_kpair_mem h haU hbU)
      simpa [env', Function.update] using hEq
    · have hEq := origEvalWith_origRelMemb (gardenU h 1) (gardenUFnAt h 1) tFn env' 0 2 3 hU
        (by simpa [env', Function.update] using hR)
        (by simpa [env', Function.update] using hbU)
        (by simpa [env', Function.update] using hcU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
        (by simpa [env', Function.update] using gardenU_one_singleton_mem h hbU)
        (by simpa [env', Function.update] using gardenU_one_pair_mem h hbU hcU)
        (by simpa [env', Function.update] using gardenU_one_kpair_mem h hbU hcU)
      simpa [env', Function.update] using hEq
    · have hEq := origEvalWith_origRelMemb (gardenU h 1) (gardenUFnAt h 1) tFn env' 0 1 3 hU
        (by simpa [env', Function.update] using hR)
        (by simpa [env', Function.update] using haU)
        (by simpa [env', Function.update] using hcU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
        (by simpa [env', Function.update] using gardenU_one_singleton_mem h haU)
        (by simpa [env', Function.update] using gardenU_one_pair_mem h haU hcU)
        (by simpa [env', Function.update] using gardenU_one_kpair_mem h haU hcU)
      simpa [env', Function.update] using hEq
  constructor
  · intro hall a ha0 b hb0 c hc0 hab hbc
    have haU : a ∈ gardenU h 1 := mem_gardenU_one_of_mem_zero h ha0
    have hbU : b ∈ gardenU h 1 := mem_gardenU_one_of_mem_zero h hb0
    have hcU : c ∈ gardenU h 1 := mem_gardenU_one_of_mem_zero h hc0
    have h1 := hall a haU
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalWith_origForall,
      origEvalTerm_univ_const_zero] at h1
    have h6 := h1 (by simpa [OrigEvalTerm, Function.update] using ha0)
      b hbU (by simpa [OrigEvalTerm, Function.update] using hb0)
      c hcU (by simpa [OrigEvalTerm, Function.update] using hc0)
    rcases hrels a b c haU hbU hcU with ⟨hrelAB, hrelBC, hrelAC⟩
    exact hrelAC.1 (h6 ⟨hrelAB.2 hab, hrelBC.2 hbc⟩)
  · intro hall a haU
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalWith_origForall,
      origEvalTerm_univ_const_zero]
    intro haRaw b hbU hbRaw c hcU hcRaw hboth
    have ha0 : a ∈ gardenU h 0 := by simpa [OrigEvalTerm, Function.update] using haRaw
    have hb0 : b ∈ gardenU h 0 := by simpa [OrigEvalTerm, Function.update] using hbRaw
    have hc0 : c ∈ gardenU h 0 := by simpa [OrigEvalTerm, Function.update] using hcRaw
    rcases hrels a b c haU hbU hcU with ⟨hrelAB, hrelBC, hrelAC⟩
    exact hrelAC.2 (hall a ha0 b hb0 c hc0 (hrelAB.1 hboth.1) (hrelBC.1 hboth.2))

private theorem origEvalWith_wouLinear (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ gardenU h 1) :
    OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn origWOULinearF env ↔
      ∀ a ∈ gardenU h 0, ∀ b ∈ gardenU h 0, a ≠ b →
        ZFSet.pair a b ∈ env 0 ∨ ZFSet.pair b a ∈ env 0 := by
  have hU : (gardenU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
  unfold origWOULinearF
  rw [origEvalWith_origForall]
  have hrels : ∀ (a b : ZFSet.{0}), a ∈ gardenU h 1 → b ∈ gardenU h 1 →
      let env2 := Function.update (Function.update env 1 a) 2 b
      (OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn (origEqVar 1 2 3) env2 ↔ a = b) ∧
      (OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn (origRelMemb 0 1 2) env2 ↔
          ZFSet.pair a b ∈ env 0) ∧
      (OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn (origRelMemb 0 2 1) env2 ↔
          ZFSet.pair b a ∈ env 0) := by
    intro a b haU hbU
    let env2 := Function.update (Function.update env 1 a) 2 b
    refine ⟨?_, ?_, ?_⟩
    · have hEq := origEvalWith_origEqVar_eq (gardenU h 1) (gardenUFnAt h 1) tFn env2 1 2 3 hU
        (by simpa [env2, Function.update] using haU)
        (by simpa [env2, Function.update] using hbU) (by decide) (by decide)
      simpa [env2, Function.update] using hEq
    · have hEq := origEvalWith_origRelMemb (gardenU h 1) (gardenUFnAt h 1) tFn env2 0 1 2 hU
        (by simpa [env2, Function.update] using hR)
        (by simpa [env2, Function.update] using haU)
        (by simpa [env2, Function.update] using hbU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
        (by simpa [env2, Function.update] using gardenU_one_singleton_mem h haU)
        (by simpa [env2, Function.update] using gardenU_one_pair_mem h haU hbU)
        (by simpa [env2, Function.update] using gardenU_one_kpair_mem h haU hbU)
      simpa [env2, Function.update] using hEq
    · have hEq := origEvalWith_origRelMemb (gardenU h 1) (gardenUFnAt h 1) tFn env2 0 2 1 hU
        (by simpa [env2, Function.update] using hR)
        (by simpa [env2, Function.update] using hbU)
        (by simpa [env2, Function.update] using haU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
        (by simpa [env2, Function.update] using gardenU_one_singleton_mem h hbU)
        (by simpa [env2, Function.update] using gardenU_one_pair_mem h hbU haU)
        (by simpa [env2, Function.update] using gardenU_one_kpair_mem h hbU haU)
      simpa [env2, Function.update] using hEq
  constructor
  · intro hall a ha0 b hb0 hab
    have haU : a ∈ gardenU h 1 := mem_gardenU_one_of_mem_zero h ha0
    have hbU : b ∈ gardenU h 1 := mem_gardenU_one_of_mem_zero h hb0
    have h1 := hall a haU
    simp only [OrigEvalWith, origEvalWith_origForall, origEvalWith_origOr,
      origEvalTerm_univ_const_zero] at h1
    have h3 := h1 (by simpa [OrigEvalTerm, Function.update] using ha0)
      b hbU (by simpa [OrigEvalTerm, Function.update] using hb0)
    rcases hrels a b haU hbU with ⟨hEqVar, hrelAB, hrelBA⟩
    rcases h3 (fun hh => hab (hEqVar.mp hh)) with hAB | hBA
    · exact Or.inl (hrelAB.mp hAB)
    · exact Or.inr (hrelBA.mp hBA)
  · intro hall a haU
    simp only [OrigEvalWith, origEvalWith_origForall, origEvalWith_origOr,
      origEvalTerm_univ_const_zero]
    intro haRaw b hbU hbRaw hnotEq
    have ha0 : a ∈ gardenU h 0 := by simpa [OrigEvalTerm, Function.update] using haRaw
    have hb0 : b ∈ gardenU h 0 := by simpa [OrigEvalTerm, Function.update] using hbRaw
    rcases hrels a b haU hbU with ⟨hEqVar, hrelAB, hrelBA⟩
    rcases hall a ha0 b hb0 (fun heq => hnotEq (hEqVar.mpr heq)) with hAB | hBA
    · exact Or.inl (hrelAB.mpr hAB)
    · exact Or.inr (hrelBA.mpr hBA)

private theorem origEvalWith_wouWell (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ gardenU h 1) :
    OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn origWOUWellF env ↔
      ∀ A : ZFSet.{0}, A ⊆ gardenU h 0 → (∃ a, a ∈ A) →
        ∃ a ∈ A, ∀ b ∈ A, ZFSet.pair b a ∉ env 0 := by
  have hU : (gardenU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
  unfold origWOUWellF
  rw [origEvalWith_origForall]
  have hrelAt : ∀ (A a b : ZFSet.{0}),
      a ∈ gardenU h 1 → b ∈ gardenU h 1 →
      (OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn (origRelMemb 0 5 4)
        (Function.update (Function.update (Function.update env 1 A) 4 a) 5 b) ↔
          ZFSet.pair b a ∈ env 0) := by
    intro A a b haU hbU
    let envA := Function.update (Function.update (Function.update env 1 A) 4 a) 5 b
    have hEq := origEvalWith_origRelMemb (gardenU h 1) (gardenUFnAt h 1) tFn envA 0 5 4 hU
      (by simpa [envA, Function.update] using hR)
      (by simpa [envA, Function.update] using hbU)
      (by simpa [envA, Function.update] using haU)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (by simpa [envA, Function.update] using gardenU_one_singleton_mem h hbU)
      (by simpa [envA, Function.update] using gardenU_one_pair_mem h hbU haU)
      (by simpa [envA, Function.update] using gardenU_one_kpair_mem h hbU haU)
    simpa [envA, Function.update] using hEq
  constructor
  · intro hall A hsub hne
    have hpow : ZFSet.powerset (gardenU h 0) ∈ gardenU h 1 :=
      Grothendieck.powerset_mem (gardenU_one_isSuccLimit h) (gardenU_zero_mem_one h)
    have hAU : A ∈ gardenU h 1 := hU.subset_of_mem hpow (ZFSet.mem_powerset.mpr hsub)
    have hbody := hall A hAU
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalWith_origForall,
      origEvalTerm_univ_const_zero] at hbody
    have hante : (∀ x ∈ gardenU h 1, x ∈ A → x ∈ gardenU h 0) ∧
        (∃ x ∈ gardenU h 1, x ∈ A) := by
      refine ⟨fun x _ hxA => hsub hxA, ?_⟩
      rcases hne with ⟨a, ha⟩
      exact ⟨a, hU.subset_of_mem hAU ha, ha⟩
    rcases hbody hante with ⟨a, haU, haA, hmin⟩
    refine ⟨a, haA, fun b hbA hpair => ?_⟩
    have hbU : b ∈ gardenU h 1 := hU.subset_of_mem hAU hbA
    exact hmin b hbU hbA ((hrelAt A a b haU hbU).2 hpair)
  · intro hall A hAU
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalWith_origForall,
      origEvalTerm_univ_const_zero]
    intro hante
    have hsub : A ⊆ gardenU h 0 := fun x hx => hante.1 x (hU.subset_of_mem hAU hx) hx
    have hne : ∃ a, a ∈ A := by
      rcases hante.2 with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    rcases hall A hsub hne with ⟨a, haA, hmin⟩
    have haU : a ∈ gardenU h 1 := hU.subset_of_mem hAU haA
    refine ⟨a, haU, haA, fun b hbU hbA hEval => ?_⟩
    exact hmin b hbA ((hrelAt A a b haU hbU).1 hEval)

/-- Semantic characterization of `origWOU0Formula` over `gardenU h 1`. -/
theorem origWOU0Formula_eval_iff (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ gardenU h 1) :
    OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) tFn origWOU0Formula env ↔
      IsStrictWellOrderOn (env 0) (gardenU h 0) := by
  have hP := origEvalWith_wouPair h tFn env hR
  have hI := origEvalWith_wouIrrefl h tFn env hR
  have hT := origEvalWith_wouTrans h tFn env hR
  have hL := origEvalWith_wouLinear h tFn env hR
  have hW := origEvalWith_wouWell h tFn env hR
  unfold origWOU0Formula IsStrictWellOrderOn
  simp only [origEvalWith_origAnd]
  rw [hP, hI, hT, hL, hW]

/-- `origWOU0Formula` contains no `θ`-symbol. -/
theorem origWOU0Formula_hasTheta : hasTheta origWOU0Formula = false := by
  simp [origWOU0Formula, origWOUPairF, origWOUIrreflF, origWOUTransF, origWOULinearF,
    origWOUWellF, origPairAt, origSingletonAt, origDoubletonAt, origRelMemb, origEqVar,
    origForall, origIff, origAnd, origOr, hasTheta, hasThetaTerm]

/-- The only free variable of `origWOU0Formula` is `0`. -/
theorem origWOU0Formula_freeVars : freeVars origWOU0Formula = ({0} : Finset ℕ) := by
  decide

/-! ## Theorem C Part 2: `WO(U(0))` preservation across every `Henkin₁` completion -/

/-- Theorem C Part 2 (`LEVEL4_SPEC §3`): for every weak `Henkin₁` completion `Θ` at
layer `1`, the chosen witness for `origWOU0Formula` lies in `gardenU h 1` and is a
strict well-order on `gardenU h 0`. -/
theorem origWOU0_strict_wellOrder_of_henkin1 (h : ∃ κ : Ordinal.{0}, TI κ)
    {Θ : ZFSet.{0} → ZFSet.{0}} (hΘ : IsHenkin1Valid h 1 Θ) :
    Θ (vnNat.{0} (origMetaCode origWOU0Formula)) ∈ gardenU h 1 ∧
      IsStrictWellOrderOn (Θ (vnNat.{0} (origMetaCode origWOU0Formula))) (gardenU h 0) := by
  have hcodeU : vnNat.{0} (origMetaCode origWOU0Formula) ∈ gardenU h 1 :=
    vnNat_mem_gardenU_one h (origMetaCode origWOU0Formula)
  have hΘU : Θ (vnNat.{0} (origMetaCode origWOU0Formula)) ∈ gardenU h 1 :=
    hΘ.1 _ hcodeU
  have hWOU : globalWellOrderOn (gardenU h 0) ∈ gardenU h 1 :=
    globalWellOrderOn_zero_mem_one h
  have hEvalWO : OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) (fun _ => ∅)
      origWOU0Formula (fun _ => globalWellOrderOn (gardenU h 0)) :=
    (origWOU0Formula_eval_iff h (fun _ => ∅)
      (fun _ => globalWellOrderOn (gardenU h 0)) hWOU).2
      (isStrictWellOrderOn_globalWellOrderOn (gardenU h 0))
  have hfvSub : freeVars origWOU0Formula ⊆ {0} := by
    rw [origWOU0Formula_freeVars]
  have hEvalΘ : OrigEvalWith (gardenU h 1) (gardenUFnAt h 1) (fun _ => ∅)
      origWOU0Formula (fun _ => Θ (vnNat.{0} (origMetaCode origWOU0Formula))) :=
    hΘ.2 origWOU0Formula 0 origWOU0Formula_hasTheta hfvSub
      ⟨globalWellOrderOn (gardenU h 0), hWOU, hEvalWO⟩
  exact ⟨hΘU, (origWOU0Formula_eval_iff h (fun _ => ∅)
    (fun _ => Θ (vnNat.{0} (origMetaCode origWOU0Formula))) hΘU).1 hEvalΘ⟩

/-- Corollary for any well-order-induced selector `thetaOfWellOrder h R 1`. -/
theorem origWOU0_strict_wellOrder_of_wo (h : ∃ κ : Ordinal.{0}, TI κ)
    {R : ZFSet.{0}} (hR : IsStrictWellOrderOn R (gardenAmbientU h)) :
    thetaOfWellOrder h R 1 (vnNat.{0} (origMetaCode origWOU0Formula)) ∈ gardenU h 1 ∧
      IsStrictWellOrderOn
        (thetaOfWellOrder h R 1 (vnNat.{0} (origMetaCode origWOU0Formula)))
        (gardenU h 0) :=
  origWOU0_strict_wellOrder_of_henkin1 h
    (thetaOfWellOrder_satisfies_henkin1 h hR one_lt_eps0)

/-- Corollary for Chora's reference selector `origHenkinAt h 1`. -/
theorem origWOU0_strict_wellOrder_origHenkinAt (h : ∃ κ : Ordinal.{0}, TI κ) :
    origHenkinAt h 1 (vnNat.{0} (origMetaCode origWOU0Formula)) ∈ gardenU h 1 ∧
      IsStrictWellOrderOn
        (origHenkinAt h 1 (vnNat.{0} (origMetaCode origWOU0Formula)))
        (gardenU h 0) :=
  origWOU0_strict_wellOrder_of_henkin1 h
    (origHenkinAt_validFamily h 1 one_lt_eps0)

end Kether.Garden
