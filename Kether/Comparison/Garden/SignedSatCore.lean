/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.RankBridge
public import Kether.Comparison.Garden.FormulaCore

/-!
# M0.5 Vertical Slice: `isOmegaAt`, `isInaccCardAt`, Total Environments, and Signed Satisfaction

Validates and locks all four Astra-flagged high-risk mechanisms before M2:
1. `isOmegaAt v`: pure-`{∈}` definition of `ω = Ordinal.omega0.toZFSet` in every `RankModel δ`.
2. `isInaccCardAt lam` (Astra §5.2): direct single-clause pure-`{∈}` characterization of
   initial strongly inaccessible cardinals (`α.card.IsInaccessible ∧ α.card.ord = α`)
   uniformly in every limit `RankModel δ` with `ω < δ`, avoiding `isVonNeumannAt` inside
   the recognizer.
3. `isTotEnvAt`, `isTotEnvPushAt`, `hasSignedEntryAt`, `hasSignedBitAt`: reusable
   pure-`{∈}` builders for total `ω → A` environments and signed truth entries
   `⟨b, ⟨c, ρ⟩⟩ ∈ G`.
4. `ToySat` vertical slice (Astra P0-5): full soundness AND completeness of signed
   minimal-closure satisfaction (`∀ G, Closed(G) → ⟨1, c, ρ⟩ ∈ G`, strictly positive
   one-way `→` clauses, zero `iffF`) for a language with membership, negation, implication,
   and bounded existential quantification, with explicit affine length certificates.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

namespace Kether.Garden

open Ordinal Kether

universe u

/-! ## Proof-Irrelevant `allF` / `impF` / `allN` / `exN` Combinators (Zero Proof Arguments) -/

theorem eval_allF_iff' {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    {h : WellScoped d (allF φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allF φ) h a env ↔
      ∀ y : M, Eval E φ (by simpa [allF, WellScoped] using h) a (pushEnv y env) := by
  classical
  simp only [allF, Eval, not_exists, not_not]

theorem eval_impF_iff' {M : Type u} {E : M → M → Prop} {d : ℕ} {φ ψ : Formula}
    {h : WellScoped d (impF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (impF φ ψ) h a env ↔
      (Eval E φ ((Bool.and_eq_true (WellScoped d φ) (WellScoped d ψ)).mp (by simpa [impF, WellScoped] using h)).1 a env →
       Eval E ψ ((Bool.and_eq_true (WellScoped d φ) (WellScoped d ψ)).mp (by simpa [impF, WellScoped] using h)).2 a env) := by
  classical
  simp only [impF, Eval]
  tauto

theorem eval_allN_succ' {M : Type u} {E : M → M → Prop} {d n : ℕ} {φ : Formula}
    {h : WellScoped d (allN (n + 1) φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allN (n + 1) φ) h a env ↔
      ∀ y : M, Eval E (allN n φ) (by simpa [allN, allF, WellScoped] using h) a (pushEnv y env) :=
  eval_allF_iff' a env

theorem eval_c_iff' {M : Type u} {E : M → M → Prop} {d : ℕ} {φ ψ : Formula}
    {h : WellScoped d (.c φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (.c φ ψ) h a env ↔
      Eval E φ ((Bool.and_eq_true (WellScoped d φ) (WellScoped d ψ)).mp (by simpa [WellScoped] using h)).1 a env ∧
      Eval E ψ ((Bool.and_eq_true (WellScoped d φ) (WellScoped d ψ)).mp (by simpa [WellScoped] using h)).2 a env :=
  Iff.rfl

theorem ws_of_allN_zero {d : ℕ} {φ : Formula} (h : WellScoped d (allN 0 φ) = true) :
    WellScoped d φ = true := h

theorem ws_of_exN_zero {d : ℕ} {φ : Formula} (h : WellScoped d (exN 0 φ) = true) :
    WellScoped d φ = true := h

theorem eval_allN_zero' {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    {h : WellScoped d (allN 0 φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allN 0 φ) h a env ↔ Eval E φ (ws_of_allN_zero h) a env :=
  Iff.rfl

theorem eval_exN_succ' {M : Type u} {E : M → M → Prop} {d n : ℕ} {φ : Formula}
    {h : WellScoped d (exN (n + 1) φ) = true} (a : M) (env : Fin d → M) :
    Eval E (exN (n + 1) φ) h a env ↔
      ∃ y : M, Eval E (exN n φ) (by simpa [exN, WellScoped] using h) a (pushEnv y env) :=
  Iff.rfl

theorem eval_exN_zero' {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    {h : WellScoped d (exN 0 φ) = true} (a : M) (env : Fin d → M) :
    Eval E (exN 0 φ) h a env ↔ Eval E φ (ws_of_exN_zero h) a env :=
  Iff.rfl

theorem evalVar_liftBy_one {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h1 : WellScopedVar (d + 1) (liftBy 1 v) = true}
    (a y : M) (env : Fin d → M) :
    EvalVar (liftBy 1 v) h1 a (pushEnv y env) = EvalVar v hv a env :=
  evalVar_liftVar_eq hv a y env

theorem evalVar_b1_eq {M : Type u} {d : ℕ} {h : WellScopedVar (d + 2) (.b (.s .z)) = true}
    (a x y : M) (env : Fin d → M) :
    EvalVar (.b (.s .z)) h a (pushEnv y (pushEnv x env)) = x :=
  (evalVar_varAt_succ (k := 0) (by omega) a y (pushEnv x env)).trans
    (evalVar_varAt_zero a x env)

theorem evalVar_b2_eq {M : Type u} {d : ℕ} {h : WellScopedVar (d + 3) (.b (.s (.s .z))) = true}
    (a x y z : M) (env : Fin d → M) :
    EvalVar (.b (.s (.s .z))) h a (pushEnv z (pushEnv y (pushEnv x env))) = x :=
  (evalVar_varAt_succ (k := 1) (by omega) a z (pushEnv y (pushEnv x env))).trans
    ((evalVar_varAt_succ (k := 0) (by omega) a y (pushEnv x env)).trans
      (evalVar_varAt_zero a x env))

private theorem nat_pair_inj {a b c d : ℕ} (h : Nat.pair a b = Nat.pair c d) :
    a = c ∧ b = d := by
  have hu := congrArg Nat.unpair h
  simpa [Nat.unpair_pair] using hu

/-! ## Section 1: Pure-`{∈}` Definition of `ω` (`isOmegaAt`) -/

/-- `v = ω`: `v` is a limit ordinal and has no limit ordinal member. -/
def isOmegaAt (v : Var) : Formula :=
  .c (isLimitOrdAt v)
    (allF (impF (.m (.b .z) (liftVar v)) (.n (isLimitOrdAt (.b .z)))))

theorem isOmegaAt_wellScoped {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    WellScoped d (isOmegaAt v) = true := by
  unfold isOmegaAt
  apply ws_c (isLimitOrdAt_wellScoped hv)
  apply allF_wellScoped
  apply impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hv))
  exact ws_n (isLimitOrdAt_wellScoped (ws_b0 d))

theorem isOmegaAt_len_le {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (isOmegaAt v).len ≤ 260 + 14 * d := by
  unfold isOmegaAt
  rw [formula_len_c, allF_len, impF_len, formula_len_m, formula_len_n]
  have h1 := isLimitOrdAt_len_le hv
  have h2 := isLimitOrdAt_len_le (ws_b0 d)
  have h3 := encodeVar_liftVar_of_ws hv
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem eval_isOmegaAt_any {δ : Ordinal.{0}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (isOmegaAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isOmegaAt v) h A env ↔
      (EvalVar v hv A env).val = Ordinal.omega0.toZFSet := by
  unfold isOmegaAt at h ⊢
  simp only [Eval, eval_allF_iff', eval_impF_iff']
  constructor
  · rintro ⟨hlim, hno⟩
    rw [eval_isLimitOrdAt_any hv A env] at hlim
    rcases isOrdSet_iff_exists_toZFSet.mp hlim.1 with ⟨α, hαeq⟩
    have hαlim : Order.IsSuccLimit α := by
      have := hlim.2
      rwa [hαeq, Ordinal.rank_toZFSet] at this
    have hωle : Ordinal.omega0 ≤ α := Ordinal.omega0_le_of_isSuccLimit hαlim
    rcases lt_or_eq_of_le hωle with hlt | rfl
    · exfalso
      have hωmem : Ordinal.omega0.toZFSet ∈ (EvalVar v hv A env).val := by
        rw [hαeq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      have hωV : Ordinal.omega0.toZFSet ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar v hv A env).property hωmem
      let w : RankModel δ := ⟨Ordinal.omega0.toZFSet, hωV⟩
      have hnotlim := hno w (by
        simp only [rankMem]
        rw [evalVar_b0_eq, evalVar_liftVar_eq hv]
        exact hωmem)
      apply hnotlim
      apply (eval_isLimitOrdAt_any (ws_b0 d) A (pushEnv w env)).mpr
      rw [evalVar_b0_eq]
      exact ⟨isOrdSet_iff_exists_toZFSet.mpr ⟨Ordinal.omega0, rfl⟩, by
        simp [w, Ordinal.rank_toZFSet, Ordinal.isSuccLimit_omega0]⟩
    · exact hαeq
  · intro heq
    refine ⟨?_, ?_⟩
    · rw [eval_isLimitOrdAt_any hv A env, heq]
      exact ⟨isOrdSet_iff_exists_toZFSet.mpr ⟨Ordinal.omega0, rfl⟩, by
        simp [Ordinal.rank_toZFSet, Ordinal.isSuccLimit_omega0]⟩
    · intro y hy hylim
      simp only [rankMem] at hy
      rw [evalVar_b0_eq, evalVar_liftVar_eq hv, heq] at hy
      have hylim' := (eval_isLimitOrdAt_any (ws_b0 d) A (pushEnv y env)).mp hylim
      rw [evalVar_b0_eq] at hylim'
      rcases Ordinal.mem_toZFSet_iff.mp hy with ⟨β, hβlt, hβeq⟩
      have hβlim : Order.IsSuccLimit β := by
        have := hylim'.2
        rwa [← hβeq, Ordinal.rank_toZFSet] at this
      exact not_lt_of_ge (Ordinal.omega0_le_of_isSuccLimit hβlim) hβlt

/-! ## Section 2: Direct Pure-`{∈}` Inaccessibility `isInaccCardAt` (Astra §5.2) -/

/-- `ran(F) ⊆ B` on domain `P`: `∀ x ∈ P, ∀ y, GraphMaps F x y → y ∈ B`. -/
def graphRanSubAt (F P B : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar P))
    (allF (impF (graphMapsAt (liftBy 2 F) (.b (.s .z)) (.b .z))
      (.m (.b .z) (liftBy 2 B)))))

theorem graphRanSubAt_wellScoped {d : ℕ} {F P B : Var}
    (hF : WellScopedVar d F = true) (hP : WellScopedVar d P = true)
    (hB : WellScopedVar d B = true) :
    WellScoped d (graphRanSubAt F P B) = true := by
  unfold graphRanSubAt
  apply allF_wellScoped
  apply impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hP))
  apply allF_wellScoped
  apply impF_wellScoped
    (graphMapsAt_wellScoped (ws_liftBy (n := 2) hF) (ws_b1 d) (ws_b0 (d + 1)))
    (ws_m (ws_b0 (d + 1)) (ws_liftBy (n := 2) hB))

theorem graphRanSubAt_len_le {d : ℕ} {F P B : Var}
    (hF : WellScopedVar d F = true) (hP : WellScopedVar d P = true)
    (hB : WellScopedVar d B = true) :
    (graphRanSubAt F P B).len ≤ 220 + 10 * d := by
  unfold graphRanSubAt
  rw [allF_len, impF_len, formula_len_m, allF_len, impF_len, formula_len_m]
  have hgm := graphMapsAt_len_le (ws_liftBy (n := 2) hF) (ws_b1 d) (ws_b0 (d + 1))
  have eP := encodeVar_liftVar_of_ws hP
  have eB := encodeVar_liftBy_of_ws 2 hB
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem eval_graphRanSubAt_any {δ : Ordinal.{0}} {d : ℕ} {F P B : Var}
    (hF : WellScopedVar d F = true) (hP : WellScopedVar d P = true)
    (hB : WellScopedVar d B = true)
    {h : WellScoped d (graphRanSubAt F P B) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (graphRanSubAt F P B) h A env ↔
      ∀ x ∈ (EvalVar P hP A env).val, ∀ y,
        GraphMaps (EvalVar F hF A env).val x y → y ∈ (EvalVar B hB A env).val := by
  unfold graphRanSubAt at h ⊢
  simp only [eval_allF_iff', eval_impF_iff', Eval, rankMem]
  constructor
  · intro hall x hx y hxy
    have hxV : x ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar P hP A env).property hx
    have hyV : y ∈ ZFSet.vonNeumann δ := by
      have hpmem : ZFSet.pair x y ∈ (EvalVar F hF A env).val := graphMaps_iff_pair_mem.mp hxy
      have hpV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar F hF A env).property hpmem
      have hxyV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpV
        (ZFSet.mem_pair.mpr (Or.inr rfl))
      exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hxyV
        (ZFSet.mem_pair.mpr (Or.inr rfl))
    let xr : RankModel δ := ⟨x, hxV⟩
    let yr : RankModel δ := ⟨y, hyV⟩
    have h4 := hall xr (by rw [evalVar_b0_eq, evalVar_liftVar_eq hP]; exact hx) yr (by
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hF) (ws_b1 d) (ws_b0 (d + 1)),
        evalVar_liftBy_succ (ws_liftBy (n := 1) hF), evalVar_liftBy_one hF,
        evalVar_b1_eq, evalVar_b0_eq]
      exact hxy)
    rw [evalVar_b0_eq, evalVar_liftBy_succ (ws_liftBy (n := 1) hB), evalVar_liftBy_one hB] at h4
    exact h4
  · intro hall xr hxm yr hgm
    rw [evalVar_b0_eq, evalVar_liftVar_eq hP] at hxm
    rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hF) (ws_b1 d) (ws_b0 (d + 1)),
      evalVar_liftBy_succ (ws_liftBy (n := 1) hF), evalVar_liftBy_one hF,
      evalVar_b1_eq, evalVar_b0_eq] at hgm
    rw [evalVar_b0_eq, evalVar_liftBy_succ (ws_liftBy (n := 1) hB), evalVar_liftBy_one hB]
    exact hall xr.val hxm yr.val hgm

/-- Astra §5.2 direct single-clause strongly inaccessible initial ordinal predicate:
`lam` is a limit ordinal above `ω`, and for every `β ∈ lam`, `P = P(β)`, and every
ambient function graph `F : P → lam`, `ran(F)` is bounded below some `γ ∈ lam`. -/
def isInaccCardAt (lam : Var) : Formula :=
  .c (isLimitOrdAt lam)
    (.c (.q (.c (isOmegaAt (.b .z)) (.m (.b .z) (liftVar lam))))
      (allF (impF (.m (.b .z) (liftVar lam))
        (allF (impF (isPowersetAt (.b (.s .z)) (.b .z))
          (allF (impF (.c (funcGraphAt (.b .z) (.b (.s .z)))
              (graphRanSubAt (.b .z) (.b (.s .z)) (liftBy 3 lam)))
            (.q (.c (.m (.b .z) (liftBy 4 lam))
              (graphRanSubAt (.b (.s .z)) (.b (.s (.s .z))) (.b .z)))))))))))

theorem isInaccCardAt_wellScoped {d : ℕ} {lam : Var} (hlam : WellScopedVar d lam = true) :
    WellScoped d (isInaccCardAt lam) = true := by
  unfold isInaccCardAt
  apply ws_c (isLimitOrdAt_wellScoped hlam)
  apply ws_c
  · exact ws_q (ws_c (isOmegaAt_wellScoped (ws_b0 d)) (ws_m (ws_b0 d) (liftVar_wellScoped hlam)))
  · apply allF_wellScoped
    apply impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hlam))
    apply allF_wellScoped
    apply impF_wellScoped (isPowersetAt_wellScoped (ws_b1 d) (ws_b0 (d + 1)))
    apply allF_wellScoped
    apply impF_wellScoped
      (ws_c (funcGraphAt_wellScoped (ws_b0 (d + 2)) (ws_b1 (d + 1)))
        (graphRanSubAt_wellScoped (ws_b0 (d + 2)) (ws_b1 (d + 1)) (ws_liftBy (n := 3) hlam)))
    apply ws_q
    exact ws_c (ws_m (ws_b0 (d + 3)) (ws_liftBy (n := 4) hlam))
      (graphRanSubAt_wellScoped (ws_b1 (d + 2)) (ws_b2 (d + 1)) (ws_b0 (d + 3)))

theorem isInaccCardAt_len_le {d : ℕ} {lam : Var} (hlam : WellScopedVar d lam = true) :
    (isInaccCardAt lam).len ≤ 1650 + 55 * d := by
  unfold isInaccCardAt
  simp only [formula_len_c, formula_len_q, allF_len, impF_len, formula_len_m]
  have h1 := isLimitOrdAt_len_le hlam
  have h2 := isOmegaAt_len_le (ws_b0 d)
  have h3 := isPowersetAt_len_le (ws_b1 d) (ws_b0 (d + 1))
  have h4 := funcGraphAt_len_le (ws_b0 (d + 2)) (ws_b1 (d + 1))
  have h5 := graphRanSubAt_len_le (ws_b0 (d + 2)) (ws_b1 (d + 1)) (ws_liftBy (n := 3) hlam)
  have h6 := graphRanSubAt_len_le (ws_b1 (d + 2)) (ws_b2 (d + 1)) (ws_b0 (d + 3))
  have el1 := encodeVar_liftVar_of_ws hlam
  have el4 := encodeVar_liftBy_of_ws 4 hlam
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

private theorem card_toZFSet_eq (β : Ordinal.{0}) : β.toZFSet.card = β.card := by
  have heq : Cardinal.mk {x : ZFSet.{0} // x ∈ β.toZFSet} = Cardinal.mk (Set.Iio β) := by
    refine Cardinal.eq.mpr ⟨{
      toFun := fun x => ⟨x.val.rank, by
        rcases Ordinal.mem_toZFSet_iff.mp x.property with ⟨γ, hγ, he⟩
        rw [← he, Ordinal.rank_toZFSet]
        exact hγ⟩
      invFun := fun y => ⟨y.val.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr y.property⟩
      left_inv := fun x => by
        apply Subtype.ext
        rcases Ordinal.mem_toZFSet_iff.mp x.property with ⟨γ, _, he⟩
        dsimp only
        rw [← he, Ordinal.rank_toZFSet]
      right_inv := fun y => by
        apply Subtype.ext
        simp [Ordinal.rank_toZFSet]
    }⟩
  rw [ZFSet.cardinalMk_coe_sort, Ordinal.cardinalMk_Iio] at heq
  exact Cardinal.lift_inj.mp heq

private theorem inacc_of_powerset_bdd {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α)
    (hωα : Ordinal.omega0 < α)
    (hpow : ∀ β < α, ∀ f : ZFSet.{0} → ZFSet.{0},
      (∀ x ∈ β.toZFSet.powerset, f x ∈ α.toZFSet) →
      ∃ γ < α, ∀ x ∈ β.toZFSet.powerset, f x ∈ γ.toZFSet) :
    α.card.IsInaccessible ∧ α.card.ord = α := by
  classical
  have hpow_card_lt_cof : ∀ β < α, (2 : Cardinal.{0}) ^ β.card < α.cof := by
    intro β hβα
    let B : ZFSet.{0} := β.toZFSet.powerset
    have hBcard : B.card = (2 : Cardinal.{0}) ^ β.card := by
      dsimp [B]
      rw [ZFSet.card_powerset, card_toZFSet_eq]
    rw [← hBcard]
    have hmk : Cardinal.mk {x // x ∈ B} < Cardinal.lift.{1, 0} α.cof := by
      by_contra hnot
      have hle : Cardinal.lift.{1, 0} α.cof ≤ Cardinal.mk {x // x ∈ B} := le_of_not_gt hnot
      obtain ⟨S, hScof, hmkS⟩ := Order.exists_cof_eq (Set.Iio α)
      have hScofEq : Cardinal.mk S = Cardinal.lift.{1, 0} α.cof := by
        rw [hmkS, Ordinal.cof_Iio, ← Ordinal.lift_cof]
      have hleS : Cardinal.mk S ≤ Cardinal.mk {x // x ∈ B} := by rwa [hScofEq]
      rcases (Cardinal.le_def S {x // x ∈ B}).mp hleS with ⟨e⟩
      let g : {x // x ∈ B} → Ordinal.{0} :=
        Function.extend e (fun s : S => (s.val : Ordinal.{0})) (fun _ => 0)
      have hval : ∀ s : S, g (e s) = (s.val : Ordinal.{0}) :=
        fun s => Function.Injective.extend_apply e.injective _ _ s
      have hg : ∀ x, g x < α := by
        intro x
        by_cases hx : ∃ s : S, e s = x
        · rcases hx with ⟨s, hxs⟩
          rw [← hxs, hval s]
          exact s.val.property
        · have hzero : g x = 0 := by dsimp [g]; exact Function.extend_apply' _ _ x hx
          rw [hzero]
          exact hlim.pos
      let f : ZFSet.{0} → ZFSet.{0} := fun x =>
        if hx : x ∈ B then (g ⟨x, hx⟩).toZFSet else ∅
      have hf : ∀ x ∈ B, f x ∈ α.toZFSet := by
        intro x hx
        dsimp [f]
        rw [dite_eq_left hx]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hg ⟨x, hx⟩)
      rcases hpow β hβα f hf with ⟨γ, hγα, hγ⟩
      rcases hScof (⟨γ, hγα⟩ : Set.Iio α) with ⟨s, hsS, hleγs⟩
      let ss : S := ⟨s, hsS⟩
      have hmem := hγ (e ss).val (e ss).property
      dsimp [f] at hmem
      rw [ite_eq_left (e ss).property, hval ss] at hmem
      exact (not_le_of_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp hmem)) hleγs
    rw [ZFSet.cardinalMk_coe_sort] at hmk
    exact Cardinal.lift_lt.mp hmk
  have hcard_lt_cof : ∀ β < α, β.card < α.cof := fun β hβα =>
    lt_trans (Cardinal.cantor β.card) (hpow_card_lt_cof β hβα)
  have hcof_ord : α.cof.ord = α := by
    apply le_antisymm (Ordinal.ord_cof_le α)
    by_contra hnot
    have hlt : α.cof.ord < α := lt_of_not_ge hnot
    have h := hcard_lt_cof α.cof.ord hlt
    rw [Cardinal.card_ord] at h
    exact lt_irrefl _ h
  have hcof_eq : α.cof = α.card := by
    rw [← Cardinal.card_ord α.cof, hcof_ord]
  have hord : α.card.ord = α := by rw [← hcof_eq]; exact hcof_ord
  have hunc : Cardinal.aleph0 < α.card := by
    have h := hcard_lt_cof Ordinal.omega0 hωα
    rwa [Ordinal.card_omega0, hcof_eq] at h
  have hreg : α.card.IsRegular := ⟨hunc.le, by simp [hord, hcof_eq]⟩
  have hslim : α.card.IsStrongLimit := by
    refine ⟨(Cardinal.aleph0_pos.trans hunc).ne', ?_⟩
    intro μ hμ
    have hβlt : μ.ord < α := by
      rw [← hord]; exact Cardinal.ord_lt_ord.mpr hμ
    have h := hpow_card_lt_cof μ.ord hβlt
    rwa [Cardinal.card_ord, hcof_eq] at h
  exact ⟨Cardinal.isInaccessible_def.mpr ⟨hunc, hreg, hslim⟩, hord⟩

/-- Semantic equivalence of `isInaccCardAt`: inside any limit rank model `V_δ`,
`isInaccCardAt lam` characterizes initial strongly inaccessible cardinals `< δ`! -/
theorem eval_isInaccCardAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    {d : ℕ} {lam : Var} (hlam : WellScopedVar d lam = true)
    {h : WellScoped d (isInaccCardAt lam) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isInaccCardAt lam) h A env ↔
      ∃ α : Ordinal.{0}, α < δ ∧ (EvalVar lam hlam A env).val = α.toZFSet ∧
        α.card.IsInaccessible ∧ α.card.ord = α := by
  unfold isInaccCardAt at h ⊢
  simp only [Eval, eval_allF_iff', eval_impF_iff', rankMem]
  constructor
  · rintro ⟨hLim, ⟨w, hwOm, hwMem⟩, hBdd⟩
    rw [eval_isLimitOrdAt_any hlam A env] at hLim
    rcases isOrdSet_iff_exists_toZFSet.mp hLim.1 with ⟨α, hαeq⟩
    have hαδ : α < δ := by
      have hm := ZFSet.mem_vonNeumann.mp (EvalVar lam hlam A env).property
      rwa [hαeq, Ordinal.rank_toZFSet] at hm
    have hαlim : Order.IsSuccLimit α := by
      have := hLim.2
      rwa [hαeq, Ordinal.rank_toZFSet] at this
    have hwEq : w.val = Ordinal.omega0.toZFSet := by
      rw [eval_isOmegaAt_any (ws_b0 d), evalVar_b0_eq] at hwOm
      exact hwOm
    have hωα : Ordinal.omega0 < α := by
      rw [evalVar_b0_eq, evalVar_liftVar_eq hlam, hwEq, hαeq] at hwMem
      exact Ordinal.toZFSet_mem_toZFSet_iff.mp hwMem
    have hpow_bdd : ∀ β < α, ∀ f : ZFSet.{0} → ZFSet.{0},
        (∀ x ∈ β.toZFSet.powerset, f x ∈ α.toZFSet) →
        ∃ γ < α, ∀ x ∈ β.toZFSet.powerset, f x ∈ γ.toZFSet := by
      intro β hβα f hf
      have hβmem : β.toZFSet ∈ (EvalVar lam hlam A env).val := by
        rw [hαeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα
      have hβV : β.toZFSet ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar lam hlam A env).property hβmem
      let βr : RankModel δ := ⟨β.toZFSet, hβV⟩
      have hPV : β.toZFSet.powerset ∈ ZFSet.vonNeumann δ := by
        rw [ZFSet.mem_vonNeumann, ZFSet.rank_powerset, Ordinal.rank_toZFSet]
        exact hδlim.succ_lt (lt_trans hβα hαδ)
      let Pr : RankModel δ := ⟨β.toZFSet.powerset, hPV⟩
      let Fset := graphOfFn β.toZFSet.powerset α.toZFSet f
      have hPrank : β.toZFSet.powerset.rank ≤ α := by
        rw [ZFSet.rank_powerset, Ordinal.rank_toZFSet]
        exact Order.succ_le_of_lt hβα
      have hαrank : α.toZFSet.rank ≤ α := by rw [Ordinal.rank_toZFSet]
      have hFV : Fset ∈ ZFSet.vonNeumann δ :=
        graphOfFn_mem_ambient hδlim hαδ hPrank hαrank f
      let Fr : RankModel δ := ⟨Fset, hFV⟩
      have h6 := hBdd βr (by rw [evalVar_b0_eq, evalVar_liftVar_eq hlam]; exact hβmem) Pr (by
        rw [eval_isPowersetAt_any (ws_b1 d) (ws_b0 (d + 1)),
          evalVar_b0_eq, evalVar_b1_eq]) Fr ⟨by
        rw [eval_funcGraphAt_rankMem_iff_any (ws_b0 (d + 2)) (ws_b1 (d + 1)),
          evalVar_b0_eq, evalVar_b1_eq]
        exact isFuncGraph_graphOfFn hf, by
        rw [eval_graphRanSubAt_any (ws_b0 (d + 2)) (ws_b1 (d + 1)) (ws_liftBy (n := 3) hlam),
          evalVar_b0_eq, evalVar_b1_eq,
          evalVar_liftBy_succ (ws_liftBy (n := 2) hlam),
          evalVar_liftBy_succ (ws_liftBy (n := 1) hlam), evalVar_liftBy_one hlam, hαeq]
        intro x hx y hxy
        rw [((graphMaps_graphOfFn_iff hf).mp hxy).2]
        exact hf x hx⟩
      rcases h6 with ⟨γr, hγmem, hγran⟩
      rw [evalVar_b0_eq, evalVar_liftBy_succ (ws_liftBy (n := 3) hlam),
        evalVar_liftBy_succ (ws_liftBy (n := 2) hlam),
        evalVar_liftBy_succ (ws_liftBy (n := 1) hlam), evalVar_liftBy_one hlam, hαeq] at hγmem
      rcases Ordinal.mem_toZFSet_iff.mp hγmem with ⟨γ, hγα, hγeq⟩
      rw [eval_graphRanSubAt_any (ws_b1 (d + 2)) (ws_b2 (d + 1)) (ws_b0 (d + 3)),
        evalVar_b0_eq, evalVar_b1_eq, evalVar_b2_eq, ← hγeq] at hγran
      refine ⟨γ, hγα, ?_⟩
      intro x hx
      exact hγran x hx (f x) ((graphMaps_graphOfFn_iff hf).mpr ⟨hx, rfl⟩)
    rcases inacc_of_powerset_bdd hαlim hωα hpow_bdd with ⟨hinacc, hord⟩
    exact ⟨α, hαδ, hαeq, hinacc, hord⟩
  · rintro ⟨α, hαδ, hαeq, hcard, hord⟩
    have hαlim : Order.IsSuccLimit α :=
      Grothendieck.isSuccLimit_of_card_inaccessible hcard hord
    have hωα : Ordinal.omega0 < α :=
      Grothendieck.omega0_lt_of_card_inaccessible hcard
    refine ⟨?_, ?_, ?_⟩
    · rw [eval_isLimitOrdAt_any hlam A env, hαeq]
      exact ⟨isOrdSet_iff_exists_toZFSet.mpr ⟨α, rfl⟩, by simpa [Ordinal.rank_toZFSet] using hαlim⟩
    · let wr : RankModel δ := ⟨Ordinal.omega0.toZFSet, omega0_toZFSet_mem_vonNeumann (lt_trans hωα hαδ)⟩
      refine ⟨wr, ?_, ?_⟩
      · rw [eval_isOmegaAt_any (ws_b0 d) A (pushEnv wr env), evalVar_b0_eq]
      · rw [evalVar_b0_eq, evalVar_liftVar_eq hlam, hαeq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hωα
    · intro βr hβm Pr hPeq Fr ⟨hFG, hRan⟩
      rw [evalVar_b0_eq, evalVar_liftVar_eq hlam, hαeq] at hβm
      rcases Ordinal.mem_toZFSet_iff.mp hβm with ⟨β, hβα, hβeq⟩
      rw [eval_isPowersetAt_any (ws_b1 d) (ws_b0 (d + 1)),
        evalVar_b0_eq, evalVar_b1_eq] at hPeq
      rw [eval_funcGraphAt_rankMem_iff_any (ws_b0 (d + 2)) (ws_b1 (d + 1)),
        evalVar_b0_eq, evalVar_b1_eq] at hFG
      rw [eval_graphRanSubAt_any (ws_b0 (d + 2)) (ws_b1 (d + 1)) (ws_liftBy (n := 3) hlam),
        evalVar_b0_eq, evalVar_b1_eq,
        evalVar_liftBy_succ (ws_liftBy (n := 2) hlam),
        evalVar_liftBy_succ (ws_liftBy (n := 1) hlam), evalVar_liftBy_one hlam, hαeq] at hRan
      have hP_in_Vα : Pr.val ∈ ZFSet.vonNeumann α := by
        rw [hPeq, ← hβeq]
        exact Grothendieck.powerset_mem hαlim (by
          rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact hβα)
      have hfun : ∀ x ∈ Pr.val, ∃! y, GraphMaps Fr.val x y := by
        intro x hx
        rcases hFG.2 x hx with ⟨y, hy, huniq⟩
        exact ⟨y, hy, huniq⟩
      have hval : ∀ x ∈ Pr.val, ∀ y, GraphMaps Fr.val x y → y ∈ ZFSet.vonNeumann α := by
        intro x hx y hxy
        rcases Ordinal.mem_toZFSet_iff.mp (hRan x hx y hxy) with ⟨ξ, hξα, hξeq⟩
        rw [← hξeq, ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact hξα
      rcases vonNeumann_secondOrder_replacement hcard hord hP_in_Vα (GraphMaps Fr.val) hfun hval
        with ⟨B, hBVα, hBiff⟩
      let γ : Ordinal.{0} := B.rank
      have hγα : γ < α := ZFSet.mem_vonNeumann.mp hBVα
      have hγV : γ.toZFSet ∈ ZFSet.vonNeumann δ := by
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact lt_trans hγα hαδ
      let γr : RankModel δ := ⟨γ.toZFSet, hγV⟩
      refine ⟨γr, ?_, ?_⟩
      · rw [evalVar_b0_eq, evalVar_liftBy_succ (ws_liftBy (n := 3) hlam),
          evalVar_liftBy_succ (ws_liftBy (n := 2) hlam),
          evalVar_liftBy_succ (ws_liftBy (n := 1) hlam), evalVar_liftBy_one hlam, hαeq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hγα
      · rw [eval_graphRanSubAt_any (ws_b1 (d + 2)) (ws_b2 (d + 1)) (ws_b0 (d + 3)),
          evalVar_b0_eq, evalVar_b1_eq, evalVar_b2_eq]
        intro x hx y hxy
        have hyB : y ∈ B := (hBiff y).mpr ⟨x, hx, hxy⟩
        rcases Ordinal.mem_toZFSet_iff.mp (hRan x hx y hxy) with ⟨ξ, _, hξeq⟩
        rw [← hξeq]
        have hξγ : ξ < γ := by
          have := ZFSet.rank_lt_of_mem hyB
          rwa [← hξeq, Ordinal.rank_toZFSet] at this
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hξγ

/-! ## Section 3: Total Environment & Signed Entry Formulas -/

/-- `ρ` is a total environment `ω → A`: `∃ ω, ω = omega0 ∧ IsFuncGraph ρ ω ∧ ran(ρ) ⊆ A`. -/
def isTotEnvAt (A ρ : Var) : Formula :=
  .q (.c (isOmegaAt (.b .z))
    (.c (funcGraphAt (liftVar ρ) (.b .z))
      (graphRanSubAt (liftVar ρ) (.b .z) (liftVar A))))

theorem isTotEnvAt_wellScoped {d : ℕ} {A ρ : Var}
    (hA : WellScopedVar d A = true) (hρ : WellScopedVar d ρ = true) :
    WellScoped d (isTotEnvAt A ρ) = true := by
  unfold isTotEnvAt
  apply ws_q
  apply ws_c (isOmegaAt_wellScoped (ws_b0 d))
  exact ws_c (funcGraphAt_wellScoped (liftVar_wellScoped hρ) (ws_b0 d))
    (graphRanSubAt_wellScoped (liftVar_wellScoped hρ) (ws_b0 d) (liftVar_wellScoped hA))

theorem isTotEnvAt_len_le {d : ℕ} {A ρ : Var}
    (hA : WellScopedVar d A = true) (hρ : WellScopedVar d ρ = true) :
    (isTotEnvAt A ρ).len ≤ 1150 + 35 * d := by
  unfold isTotEnvAt
  simp only [formula_len_q, formula_len_c]
  have h1 := isOmegaAt_len_le (ws_b0 d)
  have h2 := funcGraphAt_len_le (liftVar_wellScoped hρ) (ws_b0 d)
  have h3 := graphRanSubAt_len_le (liftVar_wellScoped hρ) (ws_b0 d) (liftVar_wellScoped hA)
  omega

theorem eval_isTotEnvAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ)
    {d : ℕ} {A ρ : Var} (hA : WellScopedVar d A = true) (hρ : WellScopedVar d ρ = true)
    {h : WellScoped d (isTotEnvAt A ρ) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isTotEnvAt A ρ) h A0 env ↔
      IsTotEnv (EvalVar A hA A0 env).val (EvalVar ρ hρ A0 env).val := by
  unfold isTotEnvAt at h ⊢
  simp only [Eval]
  constructor
  · rintro ⟨w, hwOm, hFG, hRan⟩
    rw [eval_isOmegaAt_any (ws_b0 d), evalVar_b0_eq] at hwOm
    rw [eval_funcGraphAt_rankMem_iff_any (liftVar_wellScoped hρ) (ws_b0 d),
      evalVar_liftVar_eq hρ, evalVar_b0_eq, hwOm] at hFG
    rw [eval_graphRanSubAt_any (liftVar_wellScoped hρ) (ws_b0 d) (liftVar_wellScoped hA),
      evalVar_liftVar_eq hρ, evalVar_b0_eq, evalVar_liftVar_eq hA, hwOm] at hRan
    exact ⟨hFG, hRan⟩
  · rintro ⟨hFG, hRan⟩
    let wr : RankModel δ := ⟨Ordinal.omega0.toZFSet, omega0_toZFSet_mem_vonNeumann hωδ⟩
    refine ⟨wr, ?_, ?_, ?_⟩
    · rw [eval_isOmegaAt_any (ws_b0 d), evalVar_b0_eq]
    · rw [eval_funcGraphAt_rankMem_iff_any (liftVar_wellScoped hρ) (ws_b0 d),
        evalVar_liftVar_eq hρ, evalVar_b0_eq]
      exact hFG
    · rw [eval_graphRanSubAt_any (liftVar_wellScoped hρ) (ws_b0 d) (liftVar_wellScoped hA),
        evalVar_liftVar_eq hρ, evalVar_b0_eq, evalVar_liftVar_eq hA]
      exact hRan

/-- De Bruijn push relation `IsTotEnvPush A ρ y ρ'` in pure `{∈}`. -/
def isTotEnvPushAt (A ρ y ρ' : Var) : Formula :=
  .c (isTotEnvAt A ρ)
    (.c (.m y A)
      (.c (isTotEnvAt A ρ')
        (.c (.q (.c (zeroAt (.b .z)) (graphMapsAt (liftVar ρ') (.b .z) (liftVar y))))
          (.q (.c (isOmegaAt (.b .z))
            (allF (impF (.m (.b .z) (.b (.s .z)))
              (allF (impF (succAt (.b (.s .z)) (.b .z))
                (allF (impF (graphMapsAt (liftBy 4 ρ) (.b (.s (.s .z))) (.b .z))
                  (graphMapsAt (liftBy 4 ρ') (.b (.s .z)) (.b .z)))))))))))))

theorem isTotEnvPushAt_wellScoped {d : ℕ} {A ρ y ρ' : Var}
    (hA : WellScopedVar d A = true) (hρ : WellScopedVar d ρ = true)
    (hy : WellScopedVar d y = true) (hρ' : WellScopedVar d ρ' = true) :
    WellScoped d (isTotEnvPushAt A ρ y ρ') = true := by
  unfold isTotEnvPushAt
  apply ws_c (isTotEnvAt_wellScoped hA hρ)
  apply ws_c (ws_m hy hA)
  apply ws_c (isTotEnvAt_wellScoped hA hρ')
  apply ws_c
  · exact ws_q (ws_c (zeroAt_wellScoped (ws_b0 d))
      (graphMapsAt_wellScoped (liftVar_wellScoped hρ') (ws_b0 d) (liftVar_wellScoped hy)))
  · apply ws_q
    apply ws_c (isOmegaAt_wellScoped (ws_b0 d))
    apply allF_wellScoped
    apply impF_wellScoped (ws_m (ws_b0 (d + 1)) (ws_b1 d))
    apply allF_wellScoped
    apply impF_wellScoped (succAt_wellScoped (ws_b1 (d + 1)) (ws_b0 (d + 2)))
    apply allF_wellScoped
    exact impF_wellScoped
      (graphMapsAt_wellScoped (ws_liftBy (n := 4) hρ) (ws_b2 (d + 1)) (ws_b0 (d + 3)))
      (graphMapsAt_wellScoped (ws_liftBy (n := 4) hρ') (ws_b1 (d + 2)) (ws_b0 (d + 3)))

theorem isTotEnvPushAt_len_le {d : ℕ} {A ρ y ρ' : Var}
    (hA : WellScopedVar d A = true) (hρ : WellScopedVar d ρ = true)
    (hy : WellScopedVar d y = true) (hρ' : WellScopedVar d ρ' = true) :
    (isTotEnvPushAt A ρ y ρ').len ≤ 3300 + 120 * d := by
  unfold isTotEnvPushAt
  simp only [formula_len_c, formula_len_q, allF_len, impF_len, formula_len_m]
  have h1 := isTotEnvAt_len_le hA hρ
  have h2 := isTotEnvAt_len_le hA hρ'
  have h3 := zeroAt_len_le (ws_b0 d)
  have h4 := graphMapsAt_len_le (liftVar_wellScoped hρ') (ws_b0 d) (liftVar_wellScoped hy)
  have h5 := isOmegaAt_len_le (ws_b0 d)
  have h6 := succAt_len_le (ws_b1 (d + 1)) (ws_b0 (d + 2))
  have h7 := graphMapsAt_len_le (ws_liftBy (n := 4) hρ) (ws_b2 (d + 1)) (ws_b0 (d + 3))
  have h8 := graphMapsAt_len_le (ws_liftBy (n := 4) hρ') (ws_b1 (d + 2)) (ws_b0 (d + 3))
  have ey := encodeVar_len_of_ws hy
  have eA := encodeVar_len_of_ws hA
  have eb0 : (encodeVar (.b .z)).length = 2 := rfl
  have eb1 : (encodeVar (.b (.s .z))).length = 3 := rfl
  omega

theorem eval_isTotEnvPushAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ)
    {d : ℕ} {A ρ y ρ' : Var}
    (hA : WellScopedVar d A = true) (hρ : WellScopedVar d ρ = true)
    (hy : WellScopedVar d y = true) (hρ' : WellScopedVar d ρ' = true)
    {h : WellScoped d (isTotEnvPushAt A ρ y ρ') = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isTotEnvPushAt A ρ y ρ') h A0 env ↔
      IsTotEnvPush (EvalVar A hA A0 env).val (EvalVar ρ hρ A0 env).val
        (EvalVar y hy A0 env).val (EvalVar ρ' hρ' A0 env).val := by
  unfold isTotEnvPushAt at h ⊢
  simp only [Eval, eval_allF_iff', eval_impF_iff', rankMem]
  have hωpos : (0 : Ordinal.{0}) < δ := lt_trans Ordinal.omega0_pos hωδ
  constructor
  · rintro ⟨hEρ, hyA, hEρ', ⟨z0, hz0, hmap0⟩, ⟨w, hwOm, hshift⟩⟩
    rw [eval_isTotEnvAt_any hωδ hA hρ] at hEρ
    rw [eval_isTotEnvAt_any hωδ hA hρ'] at hEρ'
    rw [eval_zeroAt_any (ws_b0 d), evalVar_b0_eq] at hz0
    rw [eval_graphMapsAt_rankMem_iff_any (liftVar_wellScoped hρ') (ws_b0 d) (liftVar_wellScoped hy),
      evalVar_liftVar_eq hρ', evalVar_b0_eq, evalVar_liftVar_eq hy, hz0, ← vnNat_zero] at hmap0
    rw [eval_isOmegaAt_any (ws_b0 d), evalVar_b0_eq] at hwOm
    refine ⟨hEρ, hyA, hEρ', hmap0, ?_⟩
    intro k hk v hkv
    rcases mem_omega0_toZFSet_iff.mp hk with ⟨n, rfl⟩
    have hnV : vnNat.{0} n ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) n
    have hn1V : vnNat.{0} (n + 1) ∈ ZFSet.vonNeumann δ :=
      vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) (n + 1)
    have hvV : v ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar A hA A0 env).property (hEρ.2 _ hk v hkv)
    let kr : RankModel δ := ⟨vnNat.{0} n, hnV⟩
    let k1r : RankModel δ := ⟨vnNat.{0} (n + 1), hn1V⟩
    let vr : RankModel δ := ⟨v, hvV⟩
    have h6 := hshift kr (by
      rw [evalVar_b0_eq, evalVar_b1_eq, hwOm]
      exact hk) k1r (by
      rw [eval_succAt_any (ws_b1 (d + 1)) (ws_b0 (d + 2)),
        evalVar_b0_eq, evalVar_b1_eq]
      exact vnNat_succ_eq_insert n) vr (by
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 4) hρ) (ws_b2 (d + 1)) (ws_b0 (d + 3)),
        evalVar_liftBy_succ (ws_liftBy (n := 3) hρ), evalVar_liftBy_succ (ws_liftBy (n := 2) hρ),
        evalVar_liftBy_succ (ws_liftBy (n := 1) hρ), evalVar_liftBy_one hρ,
        evalVar_b2_eq, evalVar_b0_eq]
      exact hkv)
    rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 4) hρ') (ws_b1 (d + 2)) (ws_b0 (d + 3)),
      evalVar_liftBy_succ (ws_liftBy (n := 3) hρ'), evalVar_liftBy_succ (ws_liftBy (n := 2) hρ'),
      evalVar_liftBy_succ (ws_liftBy (n := 1) hρ'), evalVar_liftBy_one hρ',
      evalVar_b1_eq, evalVar_b0_eq] at h6
    rwa [← vnNat_succ_eq_insert n]
  · rintro ⟨hEρ, hyA, hEρ', hmap0, hshift⟩
    refine ⟨(eval_isTotEnvAt_any hωδ hA hρ A0 env).mpr hEρ, hyA,
      (eval_isTotEnvAt_any hωδ hA hρ' A0 env).mpr hEρ', ?_, ?_⟩
    · let z0 : RankModel δ := ⟨∅, by rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]; exact hωpos⟩
      refine ⟨z0, ?_, ?_⟩
      · rw [eval_zeroAt_any (ws_b0 d), evalVar_b0_eq]
      · rw [eval_graphMapsAt_rankMem_iff_any (liftVar_wellScoped hρ') (ws_b0 d) (liftVar_wellScoped hy),
          evalVar_liftVar_eq hρ', evalVar_b0_eq, evalVar_liftVar_eq hy]
        simpa [z0, vnNat_zero] using hmap0
    · let wr : RankModel δ := ⟨Ordinal.omega0.toZFSet, omega0_toZFSet_mem_vonNeumann hωδ⟩
      refine ⟨wr, (eval_isOmegaAt_any (ws_b0 d) A0 (pushEnv wr env)).mpr rfl, ?_⟩
      intro kr hkm k1r hk1eq vr hgm
      rw [evalVar_b0_eq, evalVar_b1_eq] at hkm
      rw [eval_succAt_any (ws_b1 (d + 1)) (ws_b0 (d + 2)),
        evalVar_b0_eq, evalVar_b1_eq] at hk1eq
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 4) hρ) (ws_b2 (d + 1)) (ws_b0 (d + 3)),
        evalVar_liftBy_succ (ws_liftBy (n := 3) hρ), evalVar_liftBy_succ (ws_liftBy (n := 2) hρ),
        evalVar_liftBy_succ (ws_liftBy (n := 1) hρ), evalVar_liftBy_one hρ,
        evalVar_b2_eq, evalVar_b0_eq] at hgm
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 4) hρ') (ws_b1 (d + 2)) (ws_b0 (d + 3)),
        evalVar_liftBy_succ (ws_liftBy (n := 3) hρ'), evalVar_liftBy_succ (ws_liftBy (n := 2) hρ'),
        evalVar_liftBy_succ (ws_liftBy (n := 1) hρ'), evalVar_liftBy_one hρ',
        evalVar_b1_eq, evalVar_b0_eq, hk1eq]
      exact hshift kr.val hkm vr.val hgm

/-- Signed truth-table membership `⟨b, ⟨c, ρ⟩⟩ ∈ G` in pure `{∈}`. -/
def hasSignedEntryAt (b c ρ G : Var) : Formula :=
  .q (.c (kpairAt (.b .z) (liftVar c) (liftVar ρ))
    (hasPairAt (liftVar b) (.b .z) (liftVar G)))

theorem hasSignedEntryAt_wellScoped {d : ℕ} {b c ρ G : Var}
    (hb : WellScopedVar d b = true) (hc : WellScopedVar d c = true)
    (hρ : WellScopedVar d ρ = true) (hG : WellScopedVar d G = true) :
    WellScoped d (hasSignedEntryAt b c ρ G) = true := by
  unfold hasSignedEntryAt
  exact ws_q (ws_c
    (kpairAt_wellScoped (ws_b0 d) (liftVar_wellScoped hc) (liftVar_wellScoped hρ))
    (hasPairAt_wellScoped (liftVar_wellScoped hb) (ws_b0 d) (liftVar_wellScoped hG)))

theorem hasSignedEntryAt_len_le {d : ℕ} {b c ρ G : Var}
    (hb : WellScopedVar d b = true) (hc : WellScopedVar d c = true)
    (hρ : WellScopedVar d ρ = true) (hG : WellScopedVar d G = true) :
    (hasSignedEntryAt b c ρ G).len ≤ 360 + 18 * d := by
  unfold hasSignedEntryAt
  rw [formula_len_q, formula_len_c]
  have h1 := kpairAt_len_le (ws_b0 d) (liftVar_wellScoped hc) (liftVar_wellScoped hρ)
  have h2 := hasPairAt_len_le (liftVar_wellScoped hb) (ws_b0 d) (liftVar_wellScoped hG)
  omega

theorem eval_hasSignedEntryAt_any {δ : Ordinal.{0}} {d : ℕ} {b c ρ G : Var}
    (hb : WellScopedVar d b = true) (hc : WellScopedVar d c = true)
    (hρ : WellScopedVar d ρ = true) (hG : WellScopedVar d G = true)
    {h : WellScoped d (hasSignedEntryAt b c ρ G) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (hasSignedEntryAt b c ρ G) h A env ↔
      ZFSet.pair (EvalVar b hb A env).val
        (ZFSet.pair (EvalVar c hc A env).val (EvalVar ρ hρ A env).val) ∈
        (EvalVar G hG A env).val := by
  unfold hasSignedEntryAt at h ⊢
  simp only [Eval]
  constructor
  · rintro ⟨p, hkp, hhp⟩
    rw [eval_kpairAt_any (ws_b0 d) (liftVar_wellScoped hc) (liftVar_wellScoped hρ),
      evalVar_b0_eq, evalVar_liftVar_eq hc, evalVar_liftVar_eq hρ] at hkp
    rw [eval_hasPairAt_any (liftVar_wellScoped hb) (ws_b0 d) (liftVar_wellScoped hG),
      evalVar_liftVar_eq hb, evalVar_b0_eq, evalVar_liftVar_eq hG, hkp] at hhp
    exact hhp
  · intro hmem
    have hp1 : ZFSet.pair (EvalVar b hb A env).val
        (ZFSet.pair (EvalVar c hc A env).val (EvalVar ρ hρ A env).val) ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar G hG A env).property hmem
    have hp2 : ({(EvalVar b hb A env).val,
        ZFSet.pair (EvalVar c hc A env).val (EvalVar ρ hρ A env).val} : ZFSet.{0}) ∈
        ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hp1 (ZFSet.mem_pair.mpr (Or.inr rfl))
    have hpV : ZFSet.pair (EvalVar c hc A env).val (EvalVar ρ hρ A env).val ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hp2 (ZFSet.mem_pair.mpr (Or.inr rfl))
    let p : RankModel δ := ⟨ZFSet.pair (EvalVar c hc A env).val (EvalVar ρ hρ A env).val, hpV⟩
    refine ⟨p, ?_, ?_⟩
    · rw [eval_kpairAt_any (ws_b0 d) (liftVar_wellScoped hc) (liftVar_wellScoped hρ),
        evalVar_b0_eq, evalVar_liftVar_eq hc, evalVar_liftVar_eq hρ]
    · rw [eval_hasPairAt_any (liftVar_wellScoped hb) (ws_b0 d) (liftVar_wellScoped hG),
        evalVar_liftVar_eq hb, evalVar_b0_eq, evalVar_liftVar_eq hG]
      exact hmem

/-- `hasSignedBitAt true c ρ G` asserts `⟨1, ⟨c, ρ⟩⟩ ∈ G`; `false` asserts `⟨0, ⟨c, ρ⟩⟩ ∈ G`. -/
def hasSignedBitAt (pos : Bool) (c ρ G : Var) : Formula :=
  .q (.c (if pos then oneAt (.b .z) else zeroAt (.b .z))
    (hasSignedEntryAt (.b .z) (liftVar c) (liftVar ρ) (liftVar G)))

theorem hasSignedBitAt_wellScoped (pos : Bool) {d : ℕ} {c ρ G : Var}
    (hc : WellScopedVar d c = true) (hρ : WellScopedVar d ρ = true)
    (hG : WellScopedVar d G = true) :
    WellScoped d (hasSignedBitAt pos c ρ G) = true := by
  unfold hasSignedBitAt
  apply ws_q
  apply ws_c
  · cases pos <;> simp [oneAt_wellScoped (ws_b0 d), zeroAt_wellScoped (ws_b0 d)]
  · exact hasSignedEntryAt_wellScoped (ws_b0 d) (liftVar_wellScoped hc)
      (liftVar_wellScoped hρ) (liftVar_wellScoped hG)

theorem hasSignedBitAt_len_le (pos : Bool) {d : ℕ} {c ρ G : Var}
    (hc : WellScopedVar d c = true) (hρ : WellScopedVar d ρ = true)
    (hG : WellScopedVar d G = true) :
    (hasSignedBitAt pos c ρ G).len ≤ 460 + 20 * d := by
  unfold hasSignedBitAt
  rw [formula_len_q, formula_len_c]
  have he := hasSignedEntryAt_len_le (ws_b0 d) (liftVar_wellScoped hc)
    (liftVar_wellScoped hρ) (liftVar_wellScoped hG)
  cases pos
  · have hz := zeroAt_len_le (ws_b0 d); simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have ho := oneAt_len_le (ws_b0 d); simp only [↓reduceIte]; omega

theorem eval_hasSignedBitAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ) (pos : Bool)
    {d : ℕ} {c ρ G : Var} (hc : WellScopedVar d c = true) (hρ : WellScopedVar d ρ = true)
    (hG : WellScopedVar d G = true) {h : WellScoped d (hasSignedBitAt pos c ρ G) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (hasSignedBitAt pos c ρ G) h A env ↔
      ZFSet.pair (vnNat.{0} (if pos then 1 else 0))
        (ZFSet.pair (EvalVar c hc A env).val (EvalVar ρ hρ A env).val) ∈
        (EvalVar G hG A env).val := by
  unfold hasSignedBitAt at h ⊢
  have h1eq : vnNat.{0} 1 = ({∅} : ZFSet.{0}) := by
    rw [vnNat_succ, vnNat_zero]; ext z; simp
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, Eval]
    constructor
    · rintro ⟨b, hb0, hent⟩
      rw [eval_zeroAt_any (ws_b0 d), evalVar_b0_eq] at hb0
      rw [eval_hasSignedEntryAt_any (ws_b0 d) (liftVar_wellScoped hc) (liftVar_wellScoped hρ)
        (liftVar_wellScoped hG), evalVar_b0_eq, evalVar_liftVar_eq hc, evalVar_liftVar_eq hρ,
        evalVar_liftVar_eq hG, hb0] at hent
      simpa [vnNat_zero] using hent
    · intro hmem
      let b0 : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωδ 0⟩
      refine ⟨b0, ?_, ?_⟩
      · rw [eval_zeroAt_any (ws_b0 d), evalVar_b0_eq]; exact vnNat_zero
      · rw [eval_hasSignedEntryAt_any (ws_b0 d) (liftVar_wellScoped hc) (liftVar_wellScoped hρ)
          (liftVar_wellScoped hG), evalVar_b0_eq, evalVar_liftVar_eq hc, evalVar_liftVar_eq hρ,
          evalVar_liftVar_eq hG]
        exact hmem
  · simp only [↓reduceIte, Eval]
    constructor
    · rintro ⟨b, hb1, hent⟩
      rw [eval_oneAt_any (ws_b0 d), evalVar_b0_eq] at hb1
      rw [eval_hasSignedEntryAt_any (ws_b0 d) (liftVar_wellScoped hc) (liftVar_wellScoped hρ)
        (liftVar_wellScoped hG), evalVar_b0_eq, evalVar_liftVar_eq hc, evalVar_liftVar_eq hρ,
        evalVar_liftVar_eq hG, hb1] at hent
      simpa [h1eq] using hent
    · intro hmem
      let b1 : RankModel δ := ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le hωδ 1⟩
      refine ⟨b1, ?_, ?_⟩
      · rw [eval_oneAt_any (ws_b0 d), evalVar_b0_eq]; exact h1eq
      · rw [eval_hasSignedEntryAt_any (ws_b0 d) (liftVar_wellScoped hc) (liftVar_wellScoped hρ)
          (liftVar_wellScoped hG), evalVar_b0_eq, evalVar_liftVar_eq hc, evalVar_liftVar_eq hρ,
          evalVar_liftVar_eq hG]
        exact hmem

/-! ## Section 4: M0.5 Signed Minimal-Closure Satisfaction Vertical Slice (Astra P0-5) -/

/-- Minimal test language with membership, negation, implication, and de Bruijn `∃`. -/
inductive ToyFormula : Type
  | mem (i j : ℕ)
  | neg (p : ToyFormula)
  | imp (p q : ToyFormula)
  | ex (p : ToyFormula)
  deriving DecidableEq

/-- `Nat.pair`-tagged code for `ToyFormula`. -/
def toyCode : ToyFormula → ℕ
  | .mem i j => Nat.pair 0 (Nat.pair i j)
  | .neg p => Nat.pair 1 (toyCode p)
  | .imp p q => Nat.pair 2 (Nat.pair (toyCode p) (toyCode q))
  | .ex p => Nat.pair 3 (toyCode p)

/-- Standard Tarski semantics of `ToyFormula` over `A : ZFSet.{0}`. -/
def ToyEval (A : ZFSet.{0}) : ToyFormula → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, e => e i ∈ e j
  | .neg p, e => ¬ ToyEval A p e
  | .imp p q, e => ToyEval A p e → ToyEval A q e
  | .ex p, e => ∃ y ∈ A, ToyEval A p (pushNatEnv y e)

/-- Helper `k = 2` and `k = 3` at arbitrary depth (reused for the 4 tags). -/
def twoAt (v : Var) : Formula := .q (.c (oneAt (.b .z)) (succAt (.b .z) (liftVar v)))
def threeAt (v : Var) : Formula := .q (.c (twoAt (.b .z)) (succAt (.b .z) (liftVar v)))

theorem twoAt_ws {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    WellScoped d (twoAt v) = true :=
  ws_q (ws_c (oneAt_wellScoped (ws_b0 d)) (succAt_wellScoped (ws_b0 d) (liftVar_wellScoped hv)))

theorem threeAt_ws {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    WellScoped d (threeAt v) = true :=
  ws_q (ws_c (twoAt_ws (ws_b0 d)) (succAt_wellScoped (ws_b0 d) (liftVar_wellScoped hv)))

theorem eval_twoAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ) {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (twoAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (twoAt v) h A env ↔ (EvalVar v hv A env).val = vnNat.{0} 2 := by
  unfold twoAt at h ⊢; simp only [Eval]
  have h1eq : vnNat.{0} 1 = ({∅} : ZFSet.{0}) := by rw [vnNat_succ, vnNat_zero]; ext z; simp
  constructor
  · rintro ⟨u, hu1, hsc⟩
    rw [eval_oneAt_any (ws_b0 d), evalVar_b0_eq, ← h1eq] at hu1
    rw [eval_succAt_any (ws_b0 d) (liftVar_wellScoped hv), evalVar_b0_eq,
      evalVar_liftVar_eq hv, hu1, ← vnNat_succ_eq_insert 1] at hsc
    exact hsc
  · intro heq
    let u1 : RankModel δ := ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le hωδ 1⟩
    refine ⟨u1, ?_, ?_⟩
    · rw [eval_oneAt_any (ws_b0 d), evalVar_b0_eq]; exact h1eq
    · rw [eval_succAt_any (ws_b0 d) (liftVar_wellScoped hv), evalVar_b0_eq,
        evalVar_liftVar_eq hv, heq, vnNat_succ_eq_insert 1]

theorem eval_threeAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ) {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (threeAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (threeAt v) h A env ↔ (EvalVar v hv A env).val = vnNat.{0} 3 := by
  unfold threeAt at h ⊢; simp only [Eval]
  constructor
  · rintro ⟨u, hu2, hsc⟩
    rw [eval_twoAt_any hωδ (ws_b0 d), evalVar_b0_eq] at hu2
    rw [eval_succAt_any (ws_b0 d) (liftVar_wellScoped hv), evalVar_b0_eq,
      evalVar_liftVar_eq hv, hu2, ← vnNat_succ_eq_insert 2] at hsc
    exact hsc
  · intro heq
    let u2 : RankModel δ := ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le hωδ 2⟩
    refine ⟨u2, ?_, ?_⟩
    · rw [eval_twoAt_any hωδ (ws_b0 d), evalVar_b0_eq]
    · rw [eval_succAt_any (ws_b0 d) (liftVar_wellScoped hv), evalVar_b0_eq,
        evalVar_liftVar_eq hv, heq, vnNat_succ_eq_insert 2]

/-- Small tag `t ∈ {0, 1, 2, 3}` predicate on variable `v`. -/
def smallTagAt (t : ℕ) (v : Var) : Formula :=
  match t with
  | 0 => zeroAt v
  | 1 => oneAt v
  | 2 => twoAt v
  | _ => threeAt v

theorem smallTagAt_ws (t : ℕ) {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    WellScoped d (smallTagAt t v) = true := by
  rcases t with _ | _ | _ | t'
  · exact zeroAt_wellScoped hv
  · exact oneAt_wellScoped hv
  · exact twoAt_ws hv
  · exact threeAt_ws hv

theorem smallTagAt_len_le (t : ℕ) {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (smallTagAt t v).len ≤ 250 + 20 * d := by
  rcases t with _ | _ | _ | t'
  · have := zeroAt_len_le hv; simp only [smallTagAt]; omega
  · have := oneAt_len_le hv; simp only [smallTagAt]; omega
  · simp only [smallTagAt]; unfold twoAt
    rw [formula_len_q, formula_len_c]
    have h1 := oneAt_len_le (ws_b0 d)
    have h2 := succAt_len_le (ws_b0 d) (liftVar_wellScoped hv)
    omega
  · simp only [smallTagAt]; unfold threeAt twoAt
    simp only [formula_len_q, formula_len_c]
    have h1 := oneAt_len_le (ws_b0 (d + 1))
    have h2 := succAt_len_le (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d))
    have h3 := succAt_len_le (ws_b0 d) (liftVar_wellScoped hv)
    omega

theorem eval_smallTagAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (t : ℕ) (ht : t ≤ 3) {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScoped d (smallTagAt t v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (smallTagAt t v) h A env ↔ (EvalVar v hv A env).val = vnNat.{0} t := by
  rcases t with _ | _ | _ | _ | t'
  · simp only [smallTagAt] at h ⊢; rw [eval_zeroAt_any hv, vnNat_zero]
  · simp only [smallTagAt] at h ⊢
    have h1eq : vnNat.{0} 1 = ({∅} : ZFSet.{0}) := by rw [vnNat_succ, vnNat_zero]; ext z; simp
    rw [eval_oneAt_any hv, h1eq]
  · simp only [smallTagAt] at h ⊢; exact eval_twoAt_any hωδ hv A env
  · simp only [smallTagAt] at h ⊢; exact eval_threeAt_any hωδ hv A env
  · omega

/-- `tagNatAt t payload out`: `out = Nat.pair t payload` for small tag `t ∈ {0,1,2,3}`. -/
def tagNatAt (t : ℕ) (payload out : Var) : Formula :=
  .q (.c (smallTagAt t (.b .z)) (natPairAt (.b .z) (liftVar payload) (liftVar out)))

theorem tagNatAt_ws (t : ℕ) {d : ℕ} {p o : Var}
    (hp : WellScopedVar d p = true) (ho : WellScopedVar d o = true) :
    WellScoped d (tagNatAt t p o) = true := by
  unfold tagNatAt
  exact ws_q (ws_c (smallTagAt_ws t (ws_b0 d))
    (natPairAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho)))

theorem eval_tagNatAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (t : ℕ) (ht : t ≤ 3) {d : ℕ} {p o : Var}
    (hp : WellScopedVar d p = true) (ho : WellScopedVar d o = true)
    {h : WellScoped d (tagNatAt t p o) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) {pn : ℕ}
    (hpn : (EvalVar p hp A env).val = vnNat.{0} pn) :
    Eval rankMem (tagNatAt t p o) h A env ↔
      (EvalVar o ho A env).val = vnNat.{0} (Nat.pair t pn) := by
  unfold tagNatAt at h ⊢; simp only [Eval]
  constructor
  · rintro ⟨u, hu, hnp⟩
    have hueq : u.val = vnNat.{0} t := by
      have := (eval_smallTagAt_any hωδ t ht (ws_b0 d) A (pushEnv u env)).mp hu
      rwa [evalVar_b0_eq] at this
    have h1 := (eval_natPairAt_any hωδ (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho)
      A (pushEnv u env) t pn (by rw [evalVar_b0_eq]; exact hueq)
      (by rw [evalVar_liftVar_eq hp]; exact hpn)).mp hnp
    rwa [evalVar_liftVar_eq ho] at h1
  · intro hoeq
    let ur : RankModel δ := ⟨vnNat.{0} t, vnNat_mem_vonNeumann_of_omega0_le hωδ t⟩
    refine ⟨ur, (eval_smallTagAt_any hωδ t ht (ws_b0 d) A (pushEnv ur env)).mpr (by rw [evalVar_b0_eq]), ?_⟩
    apply (eval_natPairAt_any hωδ (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho)
      A (pushEnv ur env) t pn (by rw [evalVar_b0_eq])
      (by rw [evalVar_liftVar_eq hp]; exact hpn)).mpr
    rw [evalVar_liftVar_eq ho]
    exact hoeq

/-! ### Positive Signed Closure Clauses for `ToyFormula` (Zero `iffF`!) -/

/-- Atomic membership closure (`tag 0`). -/
def toyClauseMemAt (A G : Var) : Formula :=
  allN 7 (impF
    (.c (isTotEnvAt (liftBy 7 A) (varAt 6))
      (.c (isFiniteOrdAt (varAt 5))
        (.c (isFiniteOrdAt (varAt 4))
          (.c (natPairAt (varAt 5) (varAt 4) (varAt 3))
            (.c (tagNatAt 0 (varAt 3) (varAt 2))
              (.c (graphMapsAt (varAt 6) (varAt 5) (varAt 1))
                (graphMapsAt (varAt 6) (varAt 4) (varAt 0))))))))
    (.c (impF (.m (varAt 1) (varAt 0)) (hasSignedBitAt true (varAt 2) (varAt 6) (liftBy 7 G)))
      (impF (.n (.m (varAt 1) (varAt 0))) (hasSignedBitAt false (varAt 2) (varAt 6) (liftBy 7 G)))))

/-- Negation closure (`tag 1`, strictly positive in `G`!). -/
def toyClauseNegAt (A G : Var) : Formula :=
  allN 3 (impF
    (.c (isTotEnvAt (liftBy 3 A) (varAt 2))
      (.c (isFiniteOrdAt (varAt 1)) (tagNatAt 1 (varAt 1) (varAt 0))))
    (.c (impF (hasSignedBitAt false (varAt 1) (varAt 2) (liftBy 3 G))
          (hasSignedBitAt true (varAt 0) (varAt 2) (liftBy 3 G)))
      (impF (hasSignedBitAt true (varAt 1) (varAt 2) (liftBy 3 G))
          (hasSignedBitAt false (varAt 0) (varAt 2) (liftBy 3 G)))))

/-- Implication closure (`tag 2`, strictly positive in `G`!). -/
def toyClauseImpAt (A G : Var) : Formula :=
  allN 5 (impF
    (.c (isTotEnvAt (liftBy 5 A) (varAt 4))
      (.c (isFiniteOrdAt (varAt 3))
        (.c (isFiniteOrdAt (varAt 2))
          (.c (natPairAt (varAt 3) (varAt 2) (varAt 1))
            (tagNatAt 2 (varAt 1) (varAt 0))))))
    (.c (impF (hasSignedBitAt false (varAt 3) (varAt 4) (liftBy 5 G))
          (hasSignedBitAt true (varAt 0) (varAt 4) (liftBy 5 G)))
      (.c (impF (hasSignedBitAt true (varAt 2) (varAt 4) (liftBy 5 G))
            (hasSignedBitAt true (varAt 0) (varAt 4) (liftBy 5 G)))
        (impF (.c (hasSignedBitAt true (varAt 3) (varAt 4) (liftBy 5 G))
                (hasSignedBitAt false (varAt 2) (varAt 4) (liftBy 5 G)))
          (hasSignedBitAt false (varAt 0) (varAt 4) (liftBy 5 G))))))

/-- Bounded existential closure (`tag 3`, strictly positive in `G`!). -/
def toyClauseExAt (A G : Var) : Formula :=
  allN 3 (impF
    (.c (isTotEnvAt (liftBy 3 A) (varAt 2))
      (.c (isFiniteOrdAt (varAt 1)) (tagNatAt 3 (varAt 1) (varAt 0))))
    (.c
      (impF
        (exN 2 (.c (isTotEnvPushAt (liftBy 5 A) (varAt 4) (varAt 1) (varAt 0))
          (hasSignedBitAt true (varAt 3) (varAt 0) (liftBy 5 G))))
        (hasSignedBitAt true (varAt 0) (varAt 2) (liftBy 3 G)))
      (impF
        (allN 2 (impF (isTotEnvPushAt (liftBy 5 A) (varAt 4) (varAt 1) (varAt 0))
          (hasSignedBitAt false (varAt 3) (varAt 0) (liftBy 5 G))))
        (hasSignedBitAt false (varAt 0) (varAt 2) (liftBy 3 G)))))

/-- Full positive signed closure predicate for `ToyFormula`. -/
def toyClosedAt (A G : Var) : Formula :=
  .c (toyClauseMemAt A G)
    (.c (toyClauseNegAt A G) (.c (toyClauseImpAt A G) (toyClauseExAt A G)))

/-- Minimal-closure signed satisfaction: `∀ G, toyClosedAt A G → ⟨1, c, ρ⟩ ∈ G`. -/
def toySatAt (A c ρ : Var) : Formula :=
  allF (impF (toyClosedAt (liftVar A) (.b .z))
    (hasSignedBitAt true (liftVar c) (liftVar ρ) (.b .z)))

theorem toyClosedAt_wellScoped {d : ℕ} {A G : Var}
    (hA : WellScopedVar d A = true) (hG : WellScopedVar d G = true) :
    WellScoped d (toyClosedAt A G) = true := by
  unfold toyClosedAt toyClauseMemAt toyClauseNegAt toyClauseImpAt toyClauseExAt
  refine ws_c ?_ (ws_c ?_ (ws_c ?_ ?_))
  · apply ws_allN (n := 7)
    apply impF_wellScoped
    · exact ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 7) hA) (ws_varAt (k := 6) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (k := 5) (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (k := 4) (by omega)))
            (ws_c (natPairAt_relWellScoped2 (ws_varAt (k := 5) (by omega))
                (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)))
              (ws_c (tagNatAt_ws 0 (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)))
                (ws_c (graphMapsAt_wellScoped (ws_varAt (k := 6) (by omega))
                    (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 1) (by omega)))
                  (graphMapsAt_wellScoped (ws_varAt (k := 6) (by omega))
                    (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 0) (by omega))))))))
    · exact ws_c
        (impF_wellScoped (ws_m (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)))
          (hasSignedBitAt_wellScoped true (ws_varAt (k := 2) (by omega))
            (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG)))
        (impF_wellScoped (ws_n (ws_m (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))))
          (hasSignedBitAt_wellScoped false (ws_varAt (k := 2) (by omega))
            (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG)))
  · apply ws_allN (n := 3)
    apply impF_wellScoped
    · exact ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 3) hA) (ws_varAt (k := 2) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (k := 1) (by omega)))
          (tagNatAt_ws 1 (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))))
    · exact ws_c
        (impF_wellScoped
          (hasSignedBitAt_wellScoped false (ws_varAt (k := 1) (by omega))
            (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
          (hasSignedBitAt_wellScoped true (ws_varAt (k := 0) (by omega))
            (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)))
        (impF_wellScoped
          (hasSignedBitAt_wellScoped true (ws_varAt (k := 1) (by omega))
            (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
          (hasSignedBitAt_wellScoped false (ws_varAt (k := 0) (by omega))
            (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)))
  · apply ws_allN (n := 5)
    apply impF_wellScoped
    · exact ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hA) (ws_varAt (k := 4) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (k := 3) (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (k := 2) (by omega)))
            (ws_c (natPairAt_relWellScoped2 (ws_varAt (k := 3) (by omega))
                (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)))
              (tagNatAt_ws 2 (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))))))
    · exact ws_c
        (impF_wellScoped
          (hasSignedBitAt_wellScoped false (ws_varAt (k := 3) (by omega))
            (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG))
          (hasSignedBitAt_wellScoped true (ws_varAt (k := 0) (by omega))
            (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
        (ws_c
          (impF_wellScoped
            (hasSignedBitAt_wellScoped true (ws_varAt (k := 2) (by omega))
              (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG))
            (hasSignedBitAt_wellScoped true (ws_varAt (k := 0) (by omega))
              (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
          (impF_wellScoped
            (ws_c (hasSignedBitAt_wellScoped true (ws_varAt (k := 3) (by omega))
                (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG))
              (hasSignedBitAt_wellScoped false (ws_varAt (k := 2) (by omega))
                (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
            (hasSignedBitAt_wellScoped false (ws_varAt (k := 0) (by omega))
              (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG))))
  · apply ws_allN (n := 3)
    apply impF_wellScoped
    · exact ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 3) hA) (ws_varAt (k := 2) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (k := 1) (by omega)))
          (tagNatAt_ws 3 (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))))
    · exact ws_c
        (impF_wellScoped
          (ws_exN (n := 2) (ws_c (isTotEnvPushAt_wellScoped (ws_liftBy (n := 5) hA)
              (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 1) (by omega))
              (ws_varAt (k := 0) (by omega)))
            (hasSignedBitAt_wellScoped true (ws_varAt (k := 3) (by omega))
              (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hG))))
          (hasSignedBitAt_wellScoped true (ws_varAt (k := 0) (by omega))
            (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)))
        (impF_wellScoped
          (ws_allN (n := 2) (impF_wellScoped
            (isTotEnvPushAt_wellScoped (ws_liftBy (n := 5) hA)
              (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 1) (by omega))
              (ws_varAt (k := 0) (by omega)))
            (hasSignedBitAt_wellScoped false (ws_varAt (k := 3) (by omega))
              (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hG))))
          (hasSignedBitAt_wellScoped false (ws_varAt (k := 0) (by omega))
            (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)))

theorem toySatAt_wellScoped {d : ℕ} {A c ρ : Var}
    (hA : WellScopedVar d A = true) (hc : WellScopedVar d c = true)
    (hρ : WellScopedVar d ρ = true) :
    WellScoped d (toySatAt A c ρ) = true := by
  unfold toySatAt
  exact allF_wellScoped (impF_wellScoped
    (toyClosedAt_wellScoped (liftVar_wellScoped hA) (ws_b0 d))
    (hasSignedBitAt_wellScoped true (liftVar_wellScoped hc) (liftVar_wellScoped hρ) (ws_b0 d)))

theorem tagNatAt_len_le (t : ℕ) {d : ℕ} {p o : Var}
    (hp : WellScopedVar d p = true) (ho : WellScopedVar d o = true) :
    (tagNatAt t p o).len ≤ 17000 + 480 * d := by
  unfold tagNatAt
  rw [formula_len_q, formula_len_c]
  have hnp := natPairAt_len_le (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho)
  have ht := smallTagAt_len_le t (ws_b0 d)
  omega

/-- Explicit affine length certificate for the M0.5 signed minimal-closure slice (`< 180k` at `d = 0`!). -/
theorem toySatAt_len_le {d : ℕ} {A c ρ : Var}
    (hA : WellScopedVar d A = true) (hc : WellScopedVar d c = true)
    (hρ : WellScopedVar d ρ = true) :
    (toySatAt A c ρ).len ≤ 180000 + 4000 * d := by
  unfold toySatAt toyClosedAt toyClauseMemAt toyClauseNegAt toyClauseImpAt toyClauseExAt
  simp only [allF_len, allN_len, exN_len, impF_len, formula_len_c, formula_len_n, formula_len_m]
  have hA1 := liftVar_wellScoped hA
  have hG0 := ws_b0 d
  have hmE := isTotEnvAt_len_le (ws_liftBy (n := 7) hA1) (ws_varAt (k := 6) (by omega))
  have hmF1 := isFiniteOrdAt_len_le (d := d + 8) (v := varAt 5) (ws_varAt (by omega))
  have hmF2 := isFiniteOrdAt_len_le (d := d + 8) (v := varAt 4) (ws_varAt (by omega))
  have hmNP := natPairAt_len_le (d := d + 8) (a := varAt 5) (b := varAt 4) (o := varAt 3)
    (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
  have hmT := tagNatAt_len_le 0 (d := d + 8) (p := varAt 3) (o := varAt 2)
    (ws_varAt (by omega)) (ws_varAt (by omega))
  have hmG1 := graphMapsAt_len_le (d := d + 8) (F := varAt 6) (a := varAt 5) (b := varAt 1)
    (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
  have hmG2 := graphMapsAt_len_le (d := d + 8) (F := varAt 6) (a := varAt 4) (b := varAt 0)
    (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
  have hmB1 := hasSignedBitAt_len_le true (d := d + 8) (c := varAt 2) (ρ := varAt 6)
    (G := liftBy 7 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG0)
  have hmB0 := hasSignedBitAt_len_le false (d := d + 8) (c := varAt 2) (ρ := varAt 6)
    (G := liftBy 7 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG0)
  have hnE := isTotEnvAt_len_le (ws_liftBy (n := 3) hA1) (ws_varAt (k := 2) (by omega))
  have hnF := isFiniteOrdAt_len_le (d := d + 4) (v := varAt 1) (ws_varAt (by omega))
  have hnT := tagNatAt_len_le 1 (d := d + 4) (p := varAt 1) (o := varAt 0)
    (ws_varAt (by omega)) (ws_varAt (by omega))
  have hnB1 := hasSignedBitAt_len_le false (d := d + 4) (c := varAt 1) (ρ := varAt 2)
    (G := liftBy 3 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG0)
  have hnB2 := hasSignedBitAt_len_le true (d := d + 4) (c := varAt 0) (ρ := varAt 2)
    (G := liftBy 3 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG0)
  have hnB3 := hasSignedBitAt_len_le true (d := d + 4) (c := varAt 1) (ρ := varAt 2)
    (G := liftBy 3 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG0)
  have hnB4 := hasSignedBitAt_len_le false (d := d + 4) (c := varAt 0) (ρ := varAt 2)
    (G := liftBy 3 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG0)
  have hiE := isTotEnvAt_len_le (ws_liftBy (n := 5) hA1) (ws_varAt (k := 4) (by omega))
  have hiF1 := isFiniteOrdAt_len_le (d := d + 6) (v := varAt 3) (ws_varAt (by omega))
  have hiF2 := isFiniteOrdAt_len_le (d := d + 6) (v := varAt 2) (ws_varAt (by omega))
  have hiNP := natPairAt_len_le (d := d + 6) (a := varAt 3) (b := varAt 2) (o := varAt 1)
    (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
  have hiT := tagNatAt_len_le 2 (d := d + 6) (p := varAt 1) (o := varAt 0)
    (ws_varAt (by omega)) (ws_varAt (by omega))
  have hiB1 := hasSignedBitAt_len_le false (d := d + 6) (c := varAt 3) (ρ := varAt 4)
    (G := liftBy 5 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG0)
  have hiB2 := hasSignedBitAt_len_le true (d := d + 6) (c := varAt 0) (ρ := varAt 4)
    (G := liftBy 5 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG0)
  have hiB3 := hasSignedBitAt_len_le true (d := d + 6) (c := varAt 2) (ρ := varAt 4)
    (G := liftBy 5 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG0)
  have hiB4 := hasSignedBitAt_len_le true (d := d + 6) (c := varAt 3) (ρ := varAt 4)
    (G := liftBy 5 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG0)
  have hiB5 := hasSignedBitAt_len_le false (d := d + 6) (c := varAt 2) (ρ := varAt 4)
    (G := liftBy 5 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG0)
  have hiB6 := hasSignedBitAt_len_le false (d := d + 6) (c := varAt 0) (ρ := varAt 4)
    (G := liftBy 5 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG0)
  have hxT := tagNatAt_len_le 3 (d := d + 4) (p := varAt 1) (o := varAt 0)
    (ws_varAt (by omega)) (ws_varAt (by omega))
  have hxP := isTotEnvPushAt_len_le (ws_liftBy (n := 5) hA1) (ws_varAt (k := 4) (by omega))
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hxB1 := hasSignedBitAt_len_le true (d := d + 6) (c := varAt 3) (ρ := varAt 0)
    (G := liftBy 5 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG0)
  have hxB2 := hasSignedBitAt_len_le false (d := d + 6) (c := varAt 3) (ρ := varAt 0)
    (G := liftBy 5 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG0)
  have hoB := hasSignedBitAt_len_le true (liftVar_wellScoped hc) (liftVar_wellScoped hρ) hG0
  have ev0 : (encodeVar (varAt 0)).length = 2 := by rw [← varCost, varCost_varAt]
  have ev1 : (encodeVar (varAt 1)).length = 3 := by rw [← varCost, varCost_varAt]
  omega

/-! ### Semantic Reflection (Both Soundness & Completeness) for `toySatAt` -/

/-- Semantic closure predicate corresponding to `toyClosedAt A G`. -/
def ToyClosed (A G : ZFSet.{0}) : Prop :=
  (∀ (i j : ℕ) (ρ x y : ZFSet.{0}), IsTotEnv A ρ →
      GraphMaps ρ (vnNat.{0} i) x → GraphMaps ρ (vnNat.{0} j) y →
      (x ∈ y → signedEntry 1 (Nat.pair 0 (Nat.pair i j)) ρ ∈ G) ∧
      (x ∉ y → signedEntry 0 (Nat.pair 0 (Nat.pair i j)) ρ ∈ G)) ∧
  (∀ (p : ℕ) (ρ : ZFSet.{0}), IsTotEnv A ρ →
      (signedEntry 0 p ρ ∈ G → signedEntry 1 (Nat.pair 1 p) ρ ∈ G) ∧
      (signedEntry 1 p ρ ∈ G → signedEntry 0 (Nat.pair 1 p) ρ ∈ G)) ∧
  (∀ (p q : ℕ) (ρ : ZFSet.{0}), IsTotEnv A ρ →
      (signedEntry 0 p ρ ∈ G → signedEntry 1 (Nat.pair 2 (Nat.pair p q)) ρ ∈ G) ∧
      (signedEntry 1 q ρ ∈ G → signedEntry 1 (Nat.pair 2 (Nat.pair p q)) ρ ∈ G) ∧
      (signedEntry 1 p ρ ∈ G → signedEntry 0 q ρ ∈ G →
        signedEntry 0 (Nat.pair 2 (Nat.pair p q)) ρ ∈ G)) ∧
  (∀ (p : ℕ) (ρ : ZFSet.{0}), IsTotEnv A ρ →
      ((∃ y ρ', IsTotEnvPush A ρ y ρ' ∧ signedEntry 1 p ρ' ∈ G) →
        signedEntry 1 (Nat.pair 3 p) ρ ∈ G) ∧
      ((∀ y ρ', IsTotEnvPush A ρ y ρ' → signedEntry 0 p ρ' ∈ G) →
        signedEntry 0 (Nat.pair 3 p) ρ ∈ G))

/-- Completeness of positive signed closure: every closed `G` contains BOTH signs of `ToyEval`! -/
theorem toyClosed_contains_signed {A G : ZFSet.{0}} (hG : ToyClosed A G) :
    ∀ (φ : ToyFormula) (e : ℕ → ZFSet.{0}), (∀ n, e n ∈ A) →
      (ToyEval A φ e → signedEntry 1 (toyCode φ) (totEnvGraph A e) ∈ G) ∧
      (¬ ToyEval A φ e → signedEntry 0 (toyCode φ) (totEnvGraph A e) ∈ G) := by
  intro φ
  induction φ with
  | mem i j =>
      intro e he
      have hρ := isTotEnv_totEnvGraph he
      have hi := (graphMaps_totEnvGraph_vnNat_iff he i (e i)).mpr rfl
      have hj := (graphMaps_totEnvGraph_vnNat_iff he j (e j)).mpr rfl
      exact hG.1 i j (totEnvGraph A e) (e i) (e j) hρ hi hj
  | neg p ih =>
      intro e he
      have hρ := isTotEnv_totEnvGraph he
      have hih := ih e he
      have hcl := hG.2.1 (toyCode p) (totEnvGraph A e) hρ
      constructor
      · intro hnp; exact hcl.1 (hih.2 hnp)
      · intro hnnp; exact hcl.2 (hih.1 (Classical.not_not.mp hnnp))
  | imp p q ihp ihq =>
      intro e he
      have hρ := isTotEnv_totEnvGraph he
      have hp := ihp e he
      have hq := ihq e he
      have hcl := hG.2.2.1 (toyCode p) (toyCode q) (totEnvGraph A e) hρ
      constructor
      · intro himp
        by_cases hpe : ToyEval A p e
        · exact hcl.2.1 (hq.1 (himp hpe))
        · exact hcl.1 (hp.2 hpe)
      · intro hnimp
        have hpe : ToyEval A p e := Classical.byContradiction fun hn => hnimp fun h => (hn h).elim
        have hnq : ¬ ToyEval A q e := fun hq' => hnimp fun _ => hq'
        exact hcl.2.2 (hp.1 hpe) (hq.2 hnq)
  | ex p ih =>
      intro e he
      have hρ := isTotEnv_totEnvGraph he
      have hcl := hG.2.2.2 (toyCode p) (totEnvGraph A e) hρ
      constructor
      · rintro ⟨y, hyA, hp⟩
        apply hcl.1
        refine ⟨y, totEnvGraph A (pushNatEnv y e),
          (isTotEnvPush_totEnvGraph_iff he hyA).mpr rfl, ?_⟩
        exact (ih (pushNatEnv y e) (fun n => by cases n <;> simp [pushNatEnv, hyA, he])).1 hp
      · intro hnex
        apply hcl.2
        intro y ρ' hpush
        have hyA : y ∈ A := hpush.2.1
        have hρ'eq : ρ' = totEnvGraph A (pushNatEnv y e) :=
          (isTotEnvPush_totEnvGraph_iff he hyA).mp hpush
        rw [hρ'eq]
        exact (ih (pushNatEnv y e) (fun n => by cases n <;> simp [pushNatEnv, hyA, he])).2
          (fun hp => hnex ⟨y, hyA, hp⟩)

theorem toyCode_injective : Function.Injective toyCode := by
  intro φ ψ
  induction φ generalizing ψ with
  | mem i j =>
      cases ψ with
      | mem i' j' =>
          intro h
          rcases nat_pair_inj (nat_pair_inj h).2 with ⟨rfl, rfl⟩
          rfl
      | neg _ | imp _ _ | ex _ => intro h; have := (nat_pair_inj h).1; omega
  | neg p ih =>
      cases ψ with
      | neg p' => intro h; rw [ih (nat_pair_inj h).2]
      | mem _ _ | imp _ _ | ex _ => intro h; have := (nat_pair_inj h).1; omega
  | imp p q ihp ihq =>
      cases ψ with
      | imp p' q' =>
          intro h
          rcases nat_pair_inj (nat_pair_inj h).2 with ⟨h1, h2⟩
          rw [ihp h1, ihq h2]
      | mem _ _ | neg _ | ex _ => intro h; have := (nat_pair_inj h).1; omega
  | ex p ih =>
      cases ψ with
      | ex p' => intro h; rw [ih (nat_pair_inj h).2]
      | mem _ _ | neg _ | imp _ _ => intro h; have := (nat_pair_inj h).1; omega

def ToyEvalCode (A : ZFSet.{0}) (c : ℕ) (ρ : ZFSet.{0}) : Prop :=
  ∃ (φ : ToyFormula) (e : ℕ → ZFSet.{0}),
    (∀ n, e n ∈ A) ∧ c = toyCode φ ∧ ρ = totEnvGraph A e ∧ ToyEval A φ e

noncomputable def envOfTotEnv {A ρ : ZFSet.{0}} (hρ : IsTotEnv A ρ) (n : ℕ) : ZFSet.{0} :=
  Exists.choose (hρ.1.2 (vnNat.{0} n) (vnNat_mem_omega0_toZFSet n))

theorem envOfTotEnv_spec {A ρ : ZFSet.{0}} (hρ : IsTotEnv A ρ) (n : ℕ) :
    GraphMaps ρ (vnNat.{0} n) (envOfTotEnv hρ n) ∧ envOfTotEnv hρ n ∈ A := by
  have h1 := (Exists.choose_spec (hρ.1.2 (vnNat.{0} n) (vnNat_mem_omega0_toZFSet n))).1
  exact ⟨h1, hρ.2 (vnNat.{0} n) (vnNat_mem_omega0_toZFSet n) _ h1⟩

theorem totEnv_eq_envOfTotEnv {A ρ : ZFSet.{0}} (hρ : IsTotEnv A ρ) :
    ρ = totEnvGraph A (envOfTotEnv hρ) := by
  have he : ∀ n, envOfTotEnv hρ n ∈ A := fun n => (envOfTotEnv_spec hρ n).2
  apply isTotEnv_ext hρ (isTotEnv_totEnvGraph he)
  intro n w hnw
  rcases hρ.1.2 (vnNat.{0} n) (vnNat_mem_omega0_toZFSet n) with ⟨b, _, huniq⟩
  have hweq : w = envOfTotEnv hρ n :=
    (huniq w hnw).trans (huniq _ (envOfTotEnv_spec hρ n).1).symm
  rw [hweq]
  exact (graphMaps_totEnvGraph_vnNat_iff he n _).mpr rfl

theorem toyEvalCode_iff {A : ZFSet.{0}} {φ : ToyFormula} {e : ℕ → ZFSet.{0}}
    (he : ∀ n, e n ∈ A) :
    ToyEvalCode A (toyCode φ) (totEnvGraph A e) ↔ ToyEval A φ e := by
  constructor
  · rintro ⟨φ', e', he', hc, hρ, hev⟩
    have hφ : φ' = φ := toyCode_injective hc.symm
    subst hφ
    have heeq : e' = e := by
      funext n
      have h1 : GraphMaps (totEnvGraph A e') (vnNat.{0} n) (e' n) :=
        (graphMaps_totEnvGraph_vnNat_iff he' n (e' n)).mpr rfl
      rw [← hρ] at h1
      exact (graphMaps_totEnvGraph_vnNat_iff he n (e' n)).mp h1
    rwa [← heeq]
  · intro hev
    exact ⟨φ, e, he, rfl, rfl, hev⟩

/-- Soundness signed table: agrees with `P` on `Valid` codes, and includes both bits
`{0, 1}` on invalid codes so positive closure clauses hold vacuously on junk codes
without needing object-language validity guards! -/
noncomputable def signedTableValid (A : ZFSet.{0}) (Valid : ℕ → Prop)
    (P : ℕ → ZFSet.{0} → Prop) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ (b c : ℕ) (ρ : ZFSet.{0}),
      IsTotEnv A ρ ∧ p = signedEntry b c ρ ∧
      ((Valid c ∧ ((b = 1 ∧ P c ρ) ∨ (b = 0 ∧ ¬ P c ρ))) ∨
       (¬ Valid c ∧ (b = 0 ∨ b = 1))))
    (ZFSet.vonNeumann (max Ordinal.omega0 A.rank + ((8 : ℕ) : Ordinal.{0})))

theorem signedEntry_mem_signedTableValid_iff {A : ZFSet.{0}} {Valid : ℕ → Prop}
    {P : ℕ → ZFSet.{0} → Prop} {b c : ℕ} {ρ : ZFSet.{0}} (hρ : IsTotEnv A ρ) :
    signedEntry b c ρ ∈ signedTableValid A Valid P ↔
      (Valid c ∧ ((b = 1 ∧ P c ρ) ∨ (b = 0 ∧ ¬ P c ρ))) ∨
      (¬ Valid c ∧ (b = 0 ∨ b = 1)) := by
  unfold signedTableValid
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, b', c', ρ', _, heq, hP⟩
    rcases signedEntry_inj heq with ⟨rfl, rfl, rfl⟩
    exact hP
  · intro hP
    refine ⟨ZFSet.mem_vonNeumann.mpr (rank_signedEntry_lt hρ b c), b, c, ρ, hρ, rfl, hP⟩

theorem signedTableValid_mem_ambient {γ δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hγδ : γ < δ)
    (hωγ : Ordinal.omega0 ≤ γ) {A : ZFSet.{0}} (hA : A.rank ≤ γ)
    (Valid : ℕ → Prop) (P : ℕ → ZFSet.{0} → Prop) :
    signedTableValid A Valid P ∈ ZFSet.vonNeumann δ := by
  apply mem_ambient_of_rank_le_add_nat hlim hγδ (c := 8)
  rw [ZFSet.rank_le_iff]
  intro p hp
  have hlt := ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1
  exact lt_of_lt_of_le hlt (add_le_add_left (max_le hωγ hA) ((8 : ℕ) : Ordinal.{0}))

def ToyValidCode (c : ℕ) : Prop := ∃ φ : ToyFormula, c = toyCode φ

private theorem toyValid_neg_iff {p : ℕ} :
    ToyValidCode (Nat.pair 1 p) ↔ ToyValidCode p := by
  constructor
  · rintro ⟨φ, hφ⟩
    cases φ with
    | neg ψ => exact ⟨ψ, (nat_pair_inj hφ).2⟩
    | mem _ _ | imp _ _ | ex _ => have := (nat_pair_inj hφ).1; omega
  · rintro ⟨ψ, rfl⟩
    exact ⟨.neg ψ, rfl⟩

private theorem toyValid_imp_iff {p q : ℕ} :
    ToyValidCode (Nat.pair 2 (Nat.pair p q)) ↔ ToyValidCode p ∧ ToyValidCode q := by
  constructor
  · rintro ⟨φ, hφ⟩
    cases φ with
    | imp ψ₁ ψ₂ =>
        rcases nat_pair_inj (nat_pair_inj hφ).2 with ⟨h1, h2⟩
        exact ⟨⟨ψ₁, h1⟩, ⟨ψ₂, h2⟩⟩
    | mem _ _ | neg _ | ex _ => have := (nat_pair_inj hφ).1; omega
  · rintro ⟨⟨ψ₁, rfl⟩, ⟨ψ₂, rfl⟩⟩
    exact ⟨.imp ψ₁ ψ₂, rfl⟩

private theorem toyValid_ex_iff {p : ℕ} :
    ToyValidCode (Nat.pair 3 p) ↔ ToyValidCode p := by
  constructor
  · rintro ⟨φ, hφ⟩
    cases φ with
    | ex ψ => exact ⟨ψ, (nat_pair_inj hφ).2⟩
    | mem _ _ | neg _ | imp _ _ => have := (nat_pair_inj hφ).1; omega
  · rintro ⟨ψ, rfl⟩
    exact ⟨.ex ψ, rfl⟩

/-- Soundness witness: `signedTableValid A ToyValidCode (ToyEvalCode A)` is `ToyClosed A`! -/
theorem toyClosed_signedTableValid (A : ZFSet.{0}) :
    ToyClosed A (signedTableValid A ToyValidCode (ToyEvalCode A)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j ρ x y hρ hx hy
    have he : ∀ n, envOfTotEnv hρ n ∈ A := fun n => (envOfTotEnv_spec hρ n).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    have hxe : x = envOfTotEnv hρ i := by
      rw [hρeq] at hx; exact (graphMaps_totEnvGraph_vnNat_iff he i x).mp hx
    have hye : y = envOfTotEnv hρ j := by
      rw [hρeq] at hy; exact (graphMaps_totEnvGraph_vnNat_iff he j y).mp hy
    constructor
    · intro hxy
      rw [signedEntry_mem_signedTableValid_iff hρ]
      left; refine ⟨⟨.mem i j, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
      rw [hρeq]
      exact (toyEvalCode_iff (φ := .mem i j) he).mpr (by simpa [ToyEval, hxe, hye] using hxy)
    · intro hnxy
      rw [signedEntry_mem_signedTableValid_iff hρ]
      left; refine ⟨⟨.mem i j, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
      rw [hρeq]
      intro hcode
      exact hnxy (by simpa [ToyEval, hxe, hye] using (toyEvalCode_iff (φ := .mem i j) he).mp hcode)
  · intro p ρ hρ
    have he : ∀ n, envOfTotEnv hρ n ∈ A := fun n => (envOfTotEnv_spec hρ n).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    by_cases hv : ToyValidCode p
    · rcases hv with ⟨φ, rfl⟩
      constructor
      · intro h0
        rw [signedEntry_mem_signedTableValid_iff hρ] at h0 ⊢
        rcases h0 with ⟨_, ⟨h10, _⟩ | ⟨_, hnp⟩⟩ | ⟨hnv, _⟩
        · omega
        · left; refine ⟨⟨.neg φ, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [hρeq] at hnp ⊢
          exact (toyEvalCode_iff (φ := .neg φ) he).mpr (fun hp => hnp ((toyEvalCode_iff he).mpr hp))
        · exact (hnv ⟨φ, rfl⟩).elim
      · intro h1
        rw [signedEntry_mem_signedTableValid_iff hρ] at h1 ⊢
        rcases h1 with ⟨_, ⟨_, hp⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
        · left; refine ⟨⟨.neg φ, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [hρeq] at hp ⊢
          intro hneg
          exact ((toyEvalCode_iff (φ := .neg φ) he).mp hneg) ((toyEvalCode_iff he).mp hp)
        · omega
        · exact (hnv ⟨φ, rfl⟩).elim
    · have hnv : ¬ ToyValidCode (Nat.pair 1 p) := fun h => hv (toyValid_neg_iff.mp h)
      constructor <;> intro _ <;> rw [signedEntry_mem_signedTableValid_iff hρ]
      · exact Or.inr ⟨hnv, Or.inr rfl⟩
      · exact Or.inr ⟨hnv, Or.inl rfl⟩
  · intro p q ρ hρ
    have he : ∀ n, envOfTotEnv hρ n ∈ A := fun n => (envOfTotEnv_spec hρ n).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    by_cases hv : ToyValidCode p ∧ ToyValidCode q
    · rcases hv with ⟨⟨φ, rfl⟩, ⟨ψ, rfl⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        rw [signedEntry_mem_signedTableValid_iff hρ] at h0 ⊢
        rcases h0 with ⟨_, ⟨h10, _⟩ | ⟨_, hnp⟩⟩ | ⟨hnv, _⟩
        · omega
        · left; refine ⟨⟨.imp φ ψ, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [hρeq] at hnp ⊢
          exact (toyEvalCode_iff (φ := .imp φ ψ) he).mpr (fun hp => (hnp ((toyEvalCode_iff he).mpr hp)).elim)
        · exact (hnv ⟨φ, rfl⟩).elim
      · intro h1
        rw [signedEntry_mem_signedTableValid_iff hρ] at h1 ⊢
        rcases h1 with ⟨_, ⟨_, hq⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
        · left; refine ⟨⟨.imp φ ψ, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [hρeq] at hq ⊢
          exact (toyEvalCode_iff (φ := .imp φ ψ) he).mpr (fun _ => (toyEvalCode_iff he).mp hq)
        · omega
        · exact (hnv ⟨ψ, rfl⟩).elim
      · intro h1 h0
        rw [signedEntry_mem_signedTableValid_iff hρ] at h1 h0 ⊢
        rcases h1 with ⟨_, ⟨_, hp⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
        · rcases h0 with ⟨_, ⟨h10, _⟩ | ⟨_, hnq⟩⟩ | ⟨hnv2, _⟩
          · omega
          · left; refine ⟨⟨.imp φ ψ, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
            rw [hρeq] at hp hnq ⊢
            intro himp
            exact hnq ((toyEvalCode_iff he).mpr
              (((toyEvalCode_iff (φ := .imp φ ψ) he).mp himp) ((toyEvalCode_iff he).mp hp)))
          · exact (hnv2 ⟨ψ, rfl⟩).elim
        · omega
        · exact (hnv ⟨φ, rfl⟩).elim
    · have hnv : ¬ ToyValidCode (Nat.pair 2 (Nat.pair p q)) := fun h => hv (toyValid_imp_iff.mp h)
      refine ⟨?_, ?_, ?_⟩
      · intro _; rw [signedEntry_mem_signedTableValid_iff hρ]; exact Or.inr ⟨hnv, Or.inr rfl⟩
      · intro _; rw [signedEntry_mem_signedTableValid_iff hρ]; exact Or.inr ⟨hnv, Or.inr rfl⟩
      · intro _ _; rw [signedEntry_mem_signedTableValid_iff hρ]; exact Or.inr ⟨hnv, Or.inl rfl⟩
  · intro p ρ hρ
    have he : ∀ n, envOfTotEnv hρ n ∈ A := fun n => (envOfTotEnv_spec hρ n).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    by_cases hv : ToyValidCode p
    · rcases hv with ⟨φ, rfl⟩
      constructor
      · rintro ⟨y, ρ', hpush, h1⟩
        have hyA : y ∈ A := hpush.2.1
        have hρ' : IsTotEnv A ρ' := hpush.2.2.1
        rw [hρeq] at hpush
        have hρ'eq : ρ' = totEnvGraph A (pushNatEnv y (envOfTotEnv hρ)) :=
          (isTotEnvPush_totEnvGraph_iff he hyA).mp hpush
        have he' : ∀ n, pushNatEnv y (envOfTotEnv hρ) n ∈ A := fun n => by
          cases n <;> simp [pushNatEnv, hyA, he]
        rw [signedEntry_mem_signedTableValid_iff hρ'] at h1
        rw [signedEntry_mem_signedTableValid_iff hρ]
        rcases h1 with ⟨_, ⟨_, hp⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
        · left; refine ⟨⟨.ex φ, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [hρ'eq] at hp
          rw [hρeq]
          exact (toyEvalCode_iff (φ := .ex φ) he).mpr ⟨y, hyA, (toyEvalCode_iff he').mp hp⟩
        · omega
        · exact (hnv ⟨φ, rfl⟩).elim
      · intro hall
        rw [signedEntry_mem_signedTableValid_iff hρ]
        left; refine ⟨⟨.ex φ, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
        rw [hρeq]
        intro hex
        rcases (toyEvalCode_iff (φ := .ex φ) he).mp hex with ⟨y, hyA, hpy⟩
        have he' : ∀ n, pushNatEnv y (envOfTotEnv hρ) n ∈ A := fun n => by
          cases n <;> simp [pushNatEnv, hyA, he]
        have hpush : IsTotEnvPush A ρ y (totEnvGraph A (pushNatEnv y (envOfTotEnv hρ))) := by
          have h1 := (isTotEnvPush_totEnvGraph_iff he hyA).mpr rfl
          rwa [← hρeq] at h1
        have h0 := hall y _ hpush
        rw [signedEntry_mem_signedTableValid_iff (isTotEnv_totEnvGraph he')] at h0
        rcases h0 with ⟨_, ⟨h10, _⟩ | ⟨_, hnp⟩⟩ | ⟨hnv, _⟩
        · omega
        · exact hnp ((toyEvalCode_iff he').mpr hpy)
        · exact (hnv ⟨φ, rfl⟩).elim
    · have hnv : ¬ ToyValidCode (Nat.pair 3 p) := fun h => hv (toyValid_ex_iff.mp h)
      constructor <;> intro _ <;> rw [signedEntry_mem_signedTableValid_iff hρ]
      · exact Or.inr ⟨hnv, Or.inr rfl⟩
      · exact Or.inr ⟨hnv, Or.inl rfl⟩

/-! ### Bridging `toyClosedAt` in `RankModel δ` with `ToyClosed` -/

private theorem eval_toyClosedAt_iff {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {A G : Var}
    (hA : WellScopedVar d A = true) (hG : WellScopedVar d G = true)
    {h : WellScoped d (toyClosedAt A G) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hA_lt : max Ordinal.omega0 (EvalVar A hA A0 env).val.rank < δ) :
    Eval rankMem (toyClosedAt A G) h A0 env ↔
      ToyClosed (EvalVar A hA A0 env).val (EvalVar G hG A0 env).val := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  unfold toyClosedAt toyClauseMemAt toyClauseNegAt toyClauseImpAt toyClauseExAt at h ⊢
  simp only [Eval]
  set Av := EvalVar A hA A0 env
  set Gv := EvalVar G hG A0 env
  have hρV : ∀ {ρ : ZFSet.{0}}, IsTotEnv Av.val ρ → ρ ∈ ZFSet.vonNeumann δ := by
    intro ρ hρ
    exact mem_ambient_of_rank_le_add_nat hδlim hA_lt (c := 3) (isTotEnv_rank_le hρ)
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · -- Clause 1: Mem
    simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_c_iff']
    simp only [Eval]
    constructor
    · intro hall i j ρ x y hρ hxi hyj
      let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
      let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωle i⟩
      let jr : RankModel δ := ⟨vnNat.{0} j, vnNat_mem_vonNeumann_of_omega0_le hωle j⟩
      let ijr : RankModel δ := ⟨vnNat.{0} (Nat.pair i j), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 0 (Nat.pair i j)), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let xr : RankModel δ := ⟨x, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property
        (hρ.2 _ (vnNat_mem_omega0_toZFSet i) x hxi)⟩
      let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property
        (hρ.2 _ (vnNat_mem_omega0_toZFSet j) y hyj)⟩
      let E7 := pushEnv yr (pushEnv xr (pushEnv cr (pushEnv ijr (pushEnv jr (pushEnv ir (pushEnv ρr env))))))
      have hA7 : EvalVar (liftBy 7 A) (ws_liftBy (n := 7) hA) A0 E7 = Av := by
        simp only [E7]; iterate 6 rw [evalVar_liftBy_succ (ws_liftBy hA)]
        exact evalVar_liftBy_one hA A0 ρr env
      have hG7 : EvalVar (liftBy 7 G) (ws_liftBy (n := 7) hG) A0 E7 = Gv := by
        simp only [E7]; iterate 6 rw [evalVar_liftBy_succ (ws_liftBy hG)]
        exact evalVar_liftBy_one hG A0 ρr env
      have hv0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E7 = yr := evalVar_varAt_zero _ _ _
      have hv1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E7 = xr := by
        rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
      have hv2 : EvalVar (varAt 2) (ws_varAt (by omega)) A0 E7 = cr := by
        iterate 2 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv3 : EvalVar (varAt 3) (ws_varAt (by omega)) A0 E7 = ijr := by
        iterate 3 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv4 : EvalVar (varAt 4) (ws_varAt (by omega)) A0 E7 = jr := by
        iterate 4 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv5 : EvalVar (varAt 5) (ws_varAt (by omega)) A0 E7 = ir := by
        iterate 5 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv6 : EvalVar (varAt 6) (ws_varAt (by omega)) A0 E7 = ρr := by
        iterate 6 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have h7 := hall ρr ir jr ijr cr xr yr ⟨by
        rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 7) hA) (ws_varAt (k := 6) (by omega)), hA7, hv6]; exact hρ,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (k := 5) (by omega)), hv5]; exact ⟨i, rfl⟩,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (k := 4) (by omega)), hv4]; exact ⟨j, rfl⟩,
        by rw [eval_natPairAt_any hωle (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega))
          (ws_varAt (k := 3) (by omega)) A0 E7 i j (by rw [hv5]) (by rw [hv4]), hv3],
        by rw [eval_tagNatAt_any hωle 0 (by decide) (ws_varAt (k := 3) (by omega))
          (ws_varAt (k := 2) (by omega)) A0 E7 (by rw [hv3]), hv2],
        by rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega))
          (ws_varAt (k := 1) (by omega)), hv6, hv5, hv1]; exact hxi,
        by rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 4) (by omega))
          (ws_varAt (k := 0) (by omega)), hv6, hv4, hv0]; exact hyj⟩
      constructor
      · intro hxy
        have hp := h7.1 (by simp only [rankMem]; rw [hv1, hv0]; exact hxy)
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 2) (by omega))
          (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG), hv2, hv6, hG7] at hp
        simpa [signedEntry] using hp
      · intro hnxy
        have hn := h7.2 (by simp only [rankMem]; rw [hv1, hv0]; exact hnxy)
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 2) (by omega))
          (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG), hv2, hv6, hG7] at hn
        simpa [signedEntry] using hn
    · intro hall ρr ir jr ijr cr xr yr ⟨hEρ, hiF, hjF, hnp, htag, hgx, hgy⟩
      let E7 := pushEnv yr (pushEnv xr (pushEnv cr (pushEnv ijr (pushEnv jr (pushEnv ir (pushEnv ρr env))))))
      have hA7 : EvalVar (liftBy 7 A) (ws_liftBy (n := 7) hA) A0 E7 = Av := by
        simp only [E7]; iterate 6 rw [evalVar_liftBy_succ (ws_liftBy hA)]
        exact evalVar_liftBy_one hA A0 ρr env
      have hG7 : EvalVar (liftBy 7 G) (ws_liftBy (n := 7) hG) A0 E7 = Gv := by
        simp only [E7]; iterate 6 rw [evalVar_liftBy_succ (ws_liftBy hG)]
        exact evalVar_liftBy_one hG A0 ρr env
      have hv0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E7 = yr := evalVar_varAt_zero _ _ _
      have hv1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E7 = xr := by
        rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
      have hv2 : EvalVar (varAt 2) (ws_varAt (by omega)) A0 E7 = cr := by
        iterate 2 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv3 : EvalVar (varAt 3) (ws_varAt (by omega)) A0 E7 = ijr := by
        iterate 3 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv4 : EvalVar (varAt 4) (ws_varAt (by omega)) A0 E7 = jr := by
        iterate 4 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv5 : EvalVar (varAt 5) (ws_varAt (by omega)) A0 E7 = ir := by
        iterate 5 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv6 : EvalVar (varAt 6) (ws_varAt (by omega)) A0 E7 = ρr := by
        iterate 6 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 7) hA) (ws_varAt (k := 6) (by omega)), hA7, hv6] at hEρ
      rcases (eval_isFiniteOrdAt_any (ws_varAt (k := 5) (by omega)) A0 E7).mp hiF with ⟨i, hi⟩
      rw [hv5] at hi
      rcases (eval_isFiniteOrdAt_any (ws_varAt (k := 4) (by omega)) A0 E7).mp hjF with ⟨j, hj⟩
      rw [hv4] at hj
      have hij := (eval_natPairAt_any hωle (ws_varAt (k := 5) (by omega))
        (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) A0 E7 i j
        (by rw [hv5]; exact hi) (by rw [hv4]; exact hj)).mp hnp
      rw [hv3] at hij
      have hc := (eval_tagNatAt_any hωle 0 (by decide) (ws_varAt (k := 3) (by omega))
        (ws_varAt (k := 2) (by omega)) A0 E7 (by rw [hv3]; exact hij)).mp htag
      rw [hv2] at hc
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega))
        (ws_varAt (k := 1) (by omega)), hv6, hv5, hv1, hi] at hgx
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 4) (by omega))
        (ws_varAt (k := 0) (by omega)), hv6, hv4, hv0, hj] at hgy
      have hres := hall i j ρr.val xr.val yr.val hEρ hgx hgy
      constructor
      · intro hxy
        simp only [rankMem] at hxy; rw [hv1, hv0] at hxy
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 2) (by omega))
          (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG), hv2, hv6, hG7, hc]
        simpa [signedEntry] using hres.1 hxy
      · intro hnxy
        simp only [rankMem] at hnxy; rw [hv1, hv0] at hnxy
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 2) (by omega))
          (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG), hv2, hv6, hG7, hc]
        simpa [signedEntry] using hres.2 hnxy
  · -- Clause 2: Neg
    simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_c_iff']
    constructor
    · intro hall p ρ hρ
      let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
      let pr : RankModel δ := ⟨vnNat.{0} p, vnNat_mem_vonNeumann_of_omega0_le hωle p⟩
      let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 1 p), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let E3 := pushEnv cr (pushEnv pr (pushEnv ρr env))
      have hA3 : EvalVar (liftBy 3 A) (ws_liftBy (n := 3) hA) A0 E3 = Av := by
        simp only [E3]; iterate 2 rw [evalVar_liftBy_succ (ws_liftBy hA)]
        exact evalVar_liftBy_one hA A0 ρr env
      have hG3 : EvalVar (liftBy 3 G) (ws_liftBy (n := 3) hG) A0 E3 = Gv := by
        simp only [E3]; iterate 2 rw [evalVar_liftBy_succ (ws_liftBy hG)]
        exact evalVar_liftBy_one hG A0 ρr env
      have hv0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E3 = cr := evalVar_varAt_zero _ _ _
      have hv1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E3 = pr := by
        rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
      have hv2 : EvalVar (varAt 2) (ws_varAt (by omega)) A0 E3 = ρr := by
        iterate 2 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have h3 := hall ρr pr cr ⟨by
        rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 3) hA) (ws_varAt (k := 2) (by omega)), hA3, hv2]; exact hρ,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (k := 1) (by omega)), hv1]; exact ⟨p, rfl⟩,
        by rw [eval_tagNatAt_any hωle 1 (by decide) (ws_varAt (k := 1) (by omega))
          (ws_varAt (k := 0) (by omega)) A0 E3 (by rw [hv1]), hv0]⟩
      constructor
      · intro h0
        have hp := h3.1 (by
          rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 1) (by omega))
            (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv1, hv2, hG3]; simpa [signedEntry] using h0)
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv0, hv2, hG3] at hp
        simpa [signedEntry] using hp
      · intro h1
        have hp := h3.2 (by
          rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 1) (by omega))
            (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv1, hv2, hG3]; simpa [signedEntry] using h1)
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv0, hv2, hG3] at hp
        simpa [signedEntry] using hp
    · intro hall ρr pr cr ⟨hEρ, hpF, htag⟩
      let E3 := pushEnv cr (pushEnv pr (pushEnv ρr env))
      have hA3 : EvalVar (liftBy 3 A) (ws_liftBy (n := 3) hA) A0 E3 = Av := by
        simp only [E3]; iterate 2 rw [evalVar_liftBy_succ (ws_liftBy hA)]
        exact evalVar_liftBy_one hA A0 ρr env
      have hG3 : EvalVar (liftBy 3 G) (ws_liftBy (n := 3) hG) A0 E3 = Gv := by
        simp only [E3]; iterate 2 rw [evalVar_liftBy_succ (ws_liftBy hG)]
        exact evalVar_liftBy_one hG A0 ρr env
      have hv0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E3 = cr := evalVar_varAt_zero _ _ _
      have hv1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E3 = pr := by
        rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
      have hv2 : EvalVar (varAt 2) (ws_varAt (by omega)) A0 E3 = ρr := by
        iterate 2 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 3) hA) (ws_varAt (k := 2) (by omega)), hA3, hv2] at hEρ
      rcases (eval_isFiniteOrdAt_any (ws_varAt (k := 1) (by omega)) A0 E3).mp hpF with ⟨p, hp⟩
      rw [hv1] at hp
      have hc := (eval_tagNatAt_any hωle 1 (by decide) (ws_varAt (k := 1) (by omega))
        (ws_varAt (k := 0) (by omega)) A0 E3 (by rw [hv1]; exact hp)).mp htag
      rw [hv0] at hc
      have hres := hall p ρr.val hEρ
      constructor
      · intro h0
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 1) (by omega))
          (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv1, hv2, hG3, hp] at h0
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv0, hv2, hG3, hc]
        simpa [signedEntry] using hres.1 (by simpa [signedEntry] using h0)
      · intro h1
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 1) (by omega))
          (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv1, hv2, hG3, hp] at h1
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv0, hv2, hG3, hc]
        simpa [signedEntry] using hres.2 (by simpa [signedEntry] using h1)
  · -- Clause 3: Imp
    simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_c_iff']
    constructor
    · intro hall p q ρ hρ
      let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
      let pr : RankModel δ := ⟨vnNat.{0} p, vnNat_mem_vonNeumann_of_omega0_le hωle p⟩
      let qr : RankModel δ := ⟨vnNat.{0} q, vnNat_mem_vonNeumann_of_omega0_le hωle q⟩
      let pqr : RankModel δ := ⟨vnNat.{0} (Nat.pair p q), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 2 (Nat.pair p q)), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let E5 := pushEnv cr (pushEnv pqr (pushEnv qr (pushEnv pr (pushEnv ρr env))))
      have hA5 : EvalVar (liftBy 5 A) (ws_liftBy (n := 5) hA) A0 E5 = Av := by
        simp only [E5]; iterate 4 rw [evalVar_liftBy_succ (ws_liftBy hA)]
        exact evalVar_liftBy_one hA A0 ρr env
      have hG5 : EvalVar (liftBy 5 G) (ws_liftBy (n := 5) hG) A0 E5 = Gv := by
        simp only [E5]; iterate 4 rw [evalVar_liftBy_succ (ws_liftBy hG)]
        exact evalVar_liftBy_one hG A0 ρr env
      have hv0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E5 = cr := evalVar_varAt_zero _ _ _
      have hv1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E5 = pqr := by
        rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
      have hv2 : EvalVar (varAt 2) (ws_varAt (by omega)) A0 E5 = qr := by
        iterate 2 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv3 : EvalVar (varAt 3) (ws_varAt (by omega)) A0 E5 = pr := by
        iterate 3 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv4 : EvalVar (varAt 4) (ws_varAt (by omega)) A0 E5 = ρr := by
        iterate 4 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have h5 := hall ρr pr qr pqr cr ⟨by
        rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (k := 4) (by omega)), hA5, hv4]; exact hρ,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (k := 3) (by omega)), hv3]; exact ⟨p, rfl⟩,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (k := 2) (by omega)), hv2]; exact ⟨q, rfl⟩,
        by rw [eval_natPairAt_any hωle (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
          (ws_varAt (k := 1) (by omega)) A0 E5 p q (by rw [hv3]) (by rw [hv2]), hv1],
        by rw [eval_tagNatAt_any hωle 2 (by decide) (ws_varAt (k := 1) (by omega))
          (ws_varAt (k := 0) (by omega)) A0 E5 (by rw [hv1]), hv0]⟩
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        have hr := h5.1 (by
          rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 3) (by omega))
            (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv3, hv4, hG5]; simpa [signedEntry] using h0)
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv0, hv4, hG5] at hr
        simpa [signedEntry] using hr
      · intro h1
        have hr := h5.2.1 (by
          rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 2) (by omega))
            (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv2, hv4, hG5]; simpa [signedEntry] using h1)
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv0, hv4, hG5] at hr
        simpa [signedEntry] using hr
      · intro h1 h0
        have hr := h5.2.2 ⟨by
          rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 3) (by omega))
            (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv3, hv4, hG5]; simpa [signedEntry] using h1,
          by
          rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 2) (by omega))
            (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv2, hv4, hG5]; simpa [signedEntry] using h0⟩
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv0, hv4, hG5] at hr
        simpa [signedEntry] using hr
    · intro hall ρr pr qr pqr cr ⟨hEρ, hpF, hqF, hnp, htag⟩
      let E5 := pushEnv cr (pushEnv pqr (pushEnv qr (pushEnv pr (pushEnv ρr env))))
      have hA5 : EvalVar (liftBy 5 A) (ws_liftBy (n := 5) hA) A0 E5 = Av := by
        simp only [E5]; iterate 4 rw [evalVar_liftBy_succ (ws_liftBy hA)]
        exact evalVar_liftBy_one hA A0 ρr env
      have hG5 : EvalVar (liftBy 5 G) (ws_liftBy (n := 5) hG) A0 E5 = Gv := by
        simp only [E5]; iterate 4 rw [evalVar_liftBy_succ (ws_liftBy hG)]
        exact evalVar_liftBy_one hG A0 ρr env
      have hv0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E5 = cr := evalVar_varAt_zero _ _ _
      have hv1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E5 = pqr := by
        rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
      have hv2 : EvalVar (varAt 2) (ws_varAt (by omega)) A0 E5 = qr := by
        iterate 2 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv3 : EvalVar (varAt 3) (ws_varAt (by omega)) A0 E5 = pr := by
        iterate 3 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have hv4 : EvalVar (varAt 4) (ws_varAt (by omega)) A0 E5 = ρr := by
        iterate 4 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (k := 4) (by omega)), hA5, hv4] at hEρ
      rcases (eval_isFiniteOrdAt_any (ws_varAt (k := 3) (by omega)) A0 E5).mp hpF with ⟨p, hp⟩
      rw [hv3] at hp
      rcases (eval_isFiniteOrdAt_any (ws_varAt (k := 2) (by omega)) A0 E5).mp hqF with ⟨q, hq⟩
      rw [hv2] at hq
      have hpq := (eval_natPairAt_any hωle (ws_varAt (k := 3) (by omega))
        (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) A0 E5 p q
        (by rw [hv3]; exact hp) (by rw [hv2]; exact hq)).mp hnp
      rw [hv1] at hpq
      have hc := (eval_tagNatAt_any hωle 2 (by decide) (ws_varAt (k := 1) (by omega))
        (ws_varAt (k := 0) (by omega)) A0 E5 (by rw [hv1]; exact hpq)).mp htag
      rw [hv0] at hc
      have hres := hall p q ρr.val hEρ
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 3) (by omega))
          (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv3, hv4, hG5, hp] at h0
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv0, hv4, hG5, hc]
        simpa [signedEntry] using hres.1 (by simpa [signedEntry] using h0)
      · intro h1
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 2) (by omega))
          (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv2, hv4, hG5, hq] at h1
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv0, hv4, hG5, hc]
        simpa [signedEntry] using hres.2.1 (by simpa [signedEntry] using h1)
      · rintro ⟨h1, h0⟩
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 3) (by omega))
          (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv3, hv4, hG5, hp] at h1
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 2) (by omega))
          (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv2, hv4, hG5, hq] at h0
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG), hv0, hv4, hG5, hc]
        simpa [signedEntry] using hres.2.2 (by simpa [signedEntry] using h1) (by simpa [signedEntry] using h0)
  · -- Clause 4: Ex
    simp only [eval_allN_succ', eval_allN_zero', eval_exN_succ', eval_exN_zero', eval_impF_iff', eval_c_iff']
    constructor
    · intro hall p ρ hρ
      let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
      let pr : RankModel δ := ⟨vnNat.{0} p, vnNat_mem_vonNeumann_of_omega0_le hωle p⟩
      let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 3 p), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let E3 := pushEnv cr (pushEnv pr (pushEnv ρr env))
      have hA3 : EvalVar (liftBy 3 A) (ws_liftBy (n := 3) hA) A0 E3 = Av := by
        simp only [E3]; iterate 2 rw [evalVar_liftBy_succ (ws_liftBy hA)]
        exact evalVar_liftBy_one hA A0 ρr env
      have hG3 : EvalVar (liftBy 3 G) (ws_liftBy (n := 3) hG) A0 E3 = Gv := by
        simp only [E3]; iterate 2 rw [evalVar_liftBy_succ (ws_liftBy hG)]
        exact evalVar_liftBy_one hG A0 ρr env
      have hv0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E3 = cr := evalVar_varAt_zero _ _ _
      have hv1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E3 = pr := by
        rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
      have hv2 : EvalVar (varAt 2) (ws_varAt (by omega)) A0 E3 = ρr := by
        iterate 2 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      have h3 := hall ρr pr cr ⟨by
        rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 3) hA) (ws_varAt (k := 2) (by omega)), hA3, hv2]; exact hρ,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (k := 1) (by omega)), hv1]; exact ⟨p, rfl⟩,
        by rw [eval_tagNatAt_any hωle 3 (by decide) (ws_varAt (k := 1) (by omega))
          (ws_varAt (k := 0) (by omega)) A0 E3 (by rw [hv1]), hv0]⟩
      constructor
      · rintro ⟨y, ρ', hpush, h1⟩
        let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property hpush.2.1⟩
        let ρ'r : RankModel δ := ⟨ρ', hρV hpush.2.2.1⟩
        let E5 := pushEnv ρ'r (pushEnv yr E3)
        have hA5 : EvalVar (liftBy 5 A) (ws_liftBy (n := 5) hA) A0 E5 = Av := by
          simp only [E5]; rw [evalVar_liftBy_succ (ws_liftBy (n := 4) hA),
            evalVar_liftBy_succ (ws_liftBy (n := 3) hA), hA3]
        have hG5 : EvalVar (liftBy 5 G) (ws_liftBy (n := 5) hG) A0 E5 = Gv := by
          simp only [E5]; rw [evalVar_liftBy_succ (ws_liftBy (n := 4) hG),
            evalVar_liftBy_succ (ws_liftBy (n := 3) hG), hG3]
        have hw0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E5 = ρ'r := evalVar_varAt_zero _ _ _
        have hw1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E5 = yr := by
          rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
        have hw3 : EvalVar (varAt 3) (ws_varAt (by omega)) A0 E5 = pr := by
          rw [evalVar_varAt_succ (by omega), evalVar_varAt_succ (by omega)]
          exact hv1
        have hw4 : EvalVar (varAt 4) (ws_varAt (by omega)) A0 E5 = ρr := by
          rw [evalVar_varAt_succ (by omega), evalVar_varAt_succ (by omega)]
          exact hv2
        have hr := h3.1 ⟨yr, ρ'r, by
          rw [eval_isTotEnvPushAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (k := 4) (by omega))
            (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)), hA5, hw4, hw1, hw0]; exact hpush,
          by
          rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 3) (by omega))
            (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hG), hw3, hw0, hG5]; simpa [signedEntry] using h1⟩
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv0, hv2, hG3] at hr
        simpa [signedEntry] using hr
      · intro hall0
        have hr := h3.2 (by
          intro yr ρ'r hpushE
          let E5 := pushEnv ρ'r (pushEnv yr E3)
          have hA5 : EvalVar (liftBy 5 A) (ws_liftBy (n := 5) hA) A0 E5 = Av := by
            simp only [E5]; rw [evalVar_liftBy_succ (ws_liftBy (n := 4) hA),
              evalVar_liftBy_succ (ws_liftBy (n := 3) hA), hA3]
          have hG5 : EvalVar (liftBy 5 G) (ws_liftBy (n := 5) hG) A0 E5 = Gv := by
            simp only [E5]; rw [evalVar_liftBy_succ (ws_liftBy (n := 4) hG),
              evalVar_liftBy_succ (ws_liftBy (n := 3) hG), hG3]
          have hw0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E5 = ρ'r := evalVar_varAt_zero _ _ _
          have hw1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E5 = yr := by
            rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
          have hw3 : EvalVar (varAt 3) (ws_varAt (by omega)) A0 E5 = pr := by
            rw [evalVar_varAt_succ (by omega), evalVar_varAt_succ (by omega)]
            exact hv1
          have hw4 : EvalVar (varAt 4) (ws_varAt (by omega)) A0 E5 = ρr := by
            rw [evalVar_varAt_succ (by omega), evalVar_varAt_succ (by omega)]
            exact hv2
          rw [eval_isTotEnvPushAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (k := 4) (by omega))
            (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)), hA5, hw4, hw1, hw0] at hpushE
          rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 3) (by omega))
            (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hG), hw3, hw0, hG5]
          simpa [signedEntry] using hall0 yr.val ρ'r.val hpushE)
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv0, hv2, hG3] at hr
        simpa [signedEntry] using hr
    · intro hall ρr pr cr ⟨hEρ, hpF, htag⟩
      let E3 := pushEnv cr (pushEnv pr (pushEnv ρr env))
      have hA3 : EvalVar (liftBy 3 A) (ws_liftBy (n := 3) hA) A0 E3 = Av := by
        simp only [E3]; iterate 2 rw [evalVar_liftBy_succ (ws_liftBy hA)]
        exact evalVar_liftBy_one hA A0 ρr env
      have hG3 : EvalVar (liftBy 3 G) (ws_liftBy (n := 3) hG) A0 E3 = Gv := by
        simp only [E3]; iterate 2 rw [evalVar_liftBy_succ (ws_liftBy hG)]
        exact evalVar_liftBy_one hG A0 ρr env
      have hv0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E3 = cr := evalVar_varAt_zero _ _ _
      have hv1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E3 = pr := by
        rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
      have hv2 : EvalVar (varAt 2) (ws_varAt (by omega)) A0 E3 = ρr := by
        iterate 2 rw [evalVar_varAt_succ (by omega)]
        exact evalVar_varAt_zero _ _ _
      rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 3) hA) (ws_varAt (k := 2) (by omega)), hA3, hv2] at hEρ
      rcases (eval_isFiniteOrdAt_any (ws_varAt (k := 1) (by omega)) A0 E3).mp hpF with ⟨p, hp⟩
      rw [hv1] at hp
      have hc := (eval_tagNatAt_any hωle 3 (by decide) (ws_varAt (k := 1) (by omega))
        (ws_varAt (k := 0) (by omega)) A0 E3 (by rw [hv1]; exact hp)).mp htag
      rw [hv0] at hc
      have hres := hall p ρr.val hEρ
      constructor
      · rintro ⟨yr, ρ'r, hpushE, h1E⟩
        let E5 := pushEnv ρ'r (pushEnv yr E3)
        have hA5 : EvalVar (liftBy 5 A) (ws_liftBy (n := 5) hA) A0 E5 = Av := by
          simp only [E5]; rw [evalVar_liftBy_succ (ws_liftBy (n := 4) hA),
            evalVar_liftBy_succ (ws_liftBy (n := 3) hA), hA3]
        have hG5 : EvalVar (liftBy 5 G) (ws_liftBy (n := 5) hG) A0 E5 = Gv := by
          simp only [E5]; rw [evalVar_liftBy_succ (ws_liftBy (n := 4) hG),
            evalVar_liftBy_succ (ws_liftBy (n := 3) hG), hG3]
        have hw0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E5 = ρ'r := evalVar_varAt_zero _ _ _
        have hw1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E5 = yr := by
          rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
        have hw3 : EvalVar (varAt 3) (ws_varAt (by omega)) A0 E5 = pr := by
          rw [evalVar_varAt_succ (by omega), evalVar_varAt_succ (by omega)]
          exact hv1
        have hw4 : EvalVar (varAt 4) (ws_varAt (by omega)) A0 E5 = ρr := by
          rw [evalVar_varAt_succ (by omega), evalVar_varAt_succ (by omega)]
          exact hv2
        rw [eval_isTotEnvPushAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (k := 4) (by omega))
          (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)), hA5, hw4, hw1, hw0] at hpushE
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 3) (by omega))
          (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hG), hw3, hw0, hG5, hp] at h1E
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv0, hv2, hG3, hc]
        simpa [signedEntry] using hres.1 ⟨yr.val, ρ'r.val, hpushE, by simpa [signedEntry] using h1E⟩
      · intro hall0
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 0) (by omega))
          (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG), hv0, hv2, hG3, hc]
        have hsem : ∀ y ρ', IsTotEnvPush Av.val ρr.val y ρ' → signedEntry 0 p ρ' ∈ Gv.val := by
          intro y ρ' hpush
          let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property hpush.2.1⟩
          let ρ'r : RankModel δ := ⟨ρ', hρV hpush.2.2.1⟩
          let E5 := pushEnv ρ'r (pushEnv yr E3)
          have hA5 : EvalVar (liftBy 5 A) (ws_liftBy (n := 5) hA) A0 E5 = Av := by
            simp only [E5]; rw [evalVar_liftBy_succ (ws_liftBy (n := 4) hA),
              evalVar_liftBy_succ (ws_liftBy (n := 3) hA), hA3]
          have hG5 : EvalVar (liftBy 5 G) (ws_liftBy (n := 5) hG) A0 E5 = Gv := by
            simp only [E5]; rw [evalVar_liftBy_succ (ws_liftBy (n := 4) hG),
              evalVar_liftBy_succ (ws_liftBy (n := 3) hG), hG3]
          have hw0 : EvalVar (varAt 0) (ws_varAt (by omega)) A0 E5 = ρ'r := evalVar_varAt_zero _ _ _
          have hw1 : EvalVar (varAt 1) (ws_varAt (by omega)) A0 E5 = yr := by
            rw [evalVar_varAt_succ (by omega), evalVar_varAt_zero]
          have hw3 : EvalVar (varAt 3) (ws_varAt (by omega)) A0 E5 = pr := by
            rw [evalVar_varAt_succ (by omega), evalVar_varAt_succ (by omega)]
            exact hv1
          have hw4 : EvalVar (varAt 4) (ws_varAt (by omega)) A0 E5 = ρr := by
            rw [evalVar_varAt_succ (by omega), evalVar_varAt_succ (by omega)]
            exact hv2
          have h0E := hall0 yr ρ'r (by
            rw [eval_isTotEnvPushAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (k := 4) (by omega))
              (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)), hA5, hw4, hw1, hw0]; exact hpush)
          rw [eval_hasSignedBitAt_any hωle false (ws_varAt (k := 3) (by omega))
            (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hG), hw3, hw0, hG5, hp] at h0E
          simpa [signedEntry] using h0E
        simpa [signedEntry] using hres.2 hsem

/-- **M0.5 Signed Minimal-Closure Vertical Slice Theorem (Astra P0-5)**:
For every limit `δ` with `max ω A.rank < δ`, every `φ : ToyFormula`, and every
environment `e : ℕ → ZFSet.{0}` into `A`, the one-way minimal-closure 9-char formula
`toySatAt` reflects `ToyEval A φ e` in BOTH directions! -/
theorem eval_toySatAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {A c ρ : Var}
    (hA : WellScopedVar d A = true) (hc : WellScopedVar d c = true)
    (hρ : WellScopedVar d ρ = true) {h : WellScoped d (toySatAt A c ρ) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hA_lt : max Ordinal.omega0 (EvalVar A hA A0 env).val.rank < δ)
    (φ : ToyFormula) (e : ℕ → ZFSet.{0}) (he : ∀ n, e n ∈ (EvalVar A hA A0 env).val)
    (hceq : (EvalVar c hc A0 env).val = vnNat.{0} (toyCode φ))
    (hρeq : (EvalVar ρ hρ A0 env).val = totEnvGraph (EvalVar A hA A0 env).val e) :
    Eval rankMem (toySatAt A c ρ) h A0 env ↔ ToyEval (EvalVar A hA A0 env).val φ e := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  unfold toySatAt at h ⊢
  simp only [eval_allF_iff', eval_impF_iff']
  set Av := EvalVar A hA A0 env
  constructor
  · intro hall
    let Gset := signedTableValid Av.val ToyValidCode (ToyEvalCode Av.val)
    have hGV : Gset ∈ ZFSet.vonNeumann δ :=
      signedTableValid_mem_ambient hδlim hA_lt (le_max_left _ _) (le_max_right _ _)
        ToyValidCode (ToyEvalCode Av.val)
    let Gr : RankModel δ := ⟨Gset, hGV⟩
    have h1 := hall Gr (by
      rw [eval_toyClosedAt_iff hδlim hωδ (liftVar_wellScoped hA) (ws_b0 d) A0 (pushEnv Gr env)
        (by rw [evalVar_liftVar_eq hA]; exact hA_lt), evalVar_liftVar_eq hA, evalVar_b0_eq]
      exact toyClosed_signedTableValid Av.val)
    rw [eval_hasSignedBitAt_any hωle true (liftVar_wellScoped hc) (liftVar_wellScoped hρ)
      (ws_b0 d), evalVar_liftVar_eq hc, evalVar_liftVar_eq hρ, evalVar_b0_eq, hceq, hρeq] at h1
    have hmem : signedEntry 1 (toyCode φ) (totEnvGraph Av.val e) ∈ Gset := by
      simpa [signedEntry] using h1
    rw [signedEntry_mem_signedTableValid_iff (isTotEnv_totEnvGraph he)] at hmem
    rcases hmem with ⟨_, ⟨_, hcode⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
    · exact (toyEvalCode_iff he).mp hcode
    · omega
    · exact (hnv ⟨φ, rfl⟩).elim
  · intro hev Gr hcl
    rw [eval_toyClosedAt_iff hδlim hωδ (liftVar_wellScoped hA) (ws_b0 d) A0 (pushEnv Gr env)
      (by rw [evalVar_liftVar_eq hA]; exact hA_lt), evalVar_liftVar_eq hA, evalVar_b0_eq] at hcl
    have hmem := (toyClosed_contains_signed hcl φ e he).1 hev
    rw [eval_hasSignedBitAt_any hωle true (liftVar_wellScoped hc) (liftVar_wellScoped hρ)
      (ws_b0 d), evalVar_liftVar_eq hc, evalVar_liftVar_eq hρ, evalVar_b0_eq, hceq, hρeq]
    simpa [signedEntry] using hmem

end Kether.Garden
