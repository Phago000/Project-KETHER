/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.GardenTargets
public import Kether.Comparison.Garden.Hyper10Formula
public import Kether.Comparison.Garden.NatArithAt
public import Kether.Comparison.Garden.CNFOrderAt
public import Kether.Comparison.Garden.OrigSyntaxAt
public import Kether.Comparison.Garden.GardenTowerAt
public import Kether.Comparison.Garden.OrigSatAt
public import Kether.Comparison.Garden.FOUDomination

/-!
# Milestone M4B: Pure-`{∈}` Naming and Concrete Domination of `OrigLNGN_WOInf`

Constructs the closed, parameter-free, pure-`{∈}` (equality-free, `iffF`-free) formula
`origLngnWOInfFormula : Kether.Formula` naming `OrigLNGN_WOInf h` in every limit rank model
`V_δ` with `kappaEps0 h < δ`, together with the principal comparison theorems:
- **Theorem E**: `origLngnWOInfFormula_names` and `origLngnWOInfFormula_len_lt`
- **Theorem F**: `garden_concrete_simultaneous_domination`
  (`max (FOU10_NoTheta h) (OrigLNGN_WOInf h) < min (K_0(googol)) (min J(googol) Keth^[10](googol))`)
- Transitivity corollaries for `OrigLNGN_Inf`, `OrigLNGN_Valid`, and `GardenCanonical`
- **Theorem G**: `exists_wo_model_dominated_by_kether` and
  `exists_henkin1_model_dominated_by_kether`.
-/

set_option linter.style.longLine false
@[expose] public section

namespace Kether.Garden

open Ordinal Kether

universe u

/-! ## Section 1: O(1) Evaluation, Variable-Lookup, and Rank Helpers -/

private theorem eval_c_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    {h : WellScoped d (.c φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (.c φ ψ) h a env ↔ Eval E φ hφ a env ∧ Eval E ψ hψ a env := by
  have hEq : h = ws_c hφ hψ := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_q_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true)
    {h : WellScoped d (.q φ) = true} (a : M) (env : Fin d → M) :
    Eval E (.q φ) h a env ↔ ∃ y : M, Eval E φ hφ a (pushEnv y env) := by
  have hEq : h = ws_q hφ := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_n_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped d φ = true)
    {h : WellScoped d (.n φ) = true} (a : M) (env : Fin d → M) :
    Eval E (.n φ) h a env ↔ ¬ Eval E φ hφ a env := by
  have hEq : h = ws_n hφ := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_allF_iff_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true)
    {h : WellScoped d (allF φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allF φ) h a env ↔ ∀ y : M, Eval E φ hφ a (pushEnv y env) := by
  have hEq : h = allF_wellScoped hφ := Subsingleton.elim _ _
  rw [hEq]
  exact eval_allF_iff (E := E) hφ a env

private theorem eval_impF_iff_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    {h : WellScoped d (impF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (impF φ ψ) h a env ↔ (Eval E φ hφ a env → Eval E ψ hψ a env) := by
  have hEq : h = impF_wellScoped hφ hψ := Subsingleton.elim _ _
  rw [hEq]
  exact eval_impF_any hφ hψ a env

private theorem eval_m_any {M : Type u} {E : M → M → Prop} {d : ℕ} {v1 v2 : Var}
    (h1 : WellScopedVar d v1 = true) (h2 : WellScopedVar d v2 = true)
    {h : WellScoped d (.m v1 v2) = true} (a : M) (env : Fin d → M) :
    Eval E (.m v1 v2) h a env ↔ E (EvalVar v1 h1 a env) (EvalVar v2 h2 a env) := by
  have hEq : h = ws_m h1 h2 := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_exN3_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 3) φ = true) {h : WellScoped d (exN 3 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (exN 3 φ) h a env ↔
      ∃ y2 y1 y0 : M, Eval E φ hφ a (pushEnv y0 (pushEnv y1 (pushEnv y2 env))) := by
  have hEq : h = ws_exN (n := 3) hφ := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_exN7_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 7) φ = true) {h : WellScoped d (exN 7 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (exN 7 φ) h a env ↔
      ∃ y6 y5 y4 y3 y2 y1 y0 : M,
        Eval E φ hφ a
          (pushEnv y0 (pushEnv y1 (pushEnv y2
            (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) := by
  have hEq : h = ws_exN (n := 7) hφ := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_exN8_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 8) φ = true) {h : WellScoped d (exN 8 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (exN 8 φ) h a env ↔
      ∃ y7 y6 y5 y4 y3 y2 y1 y0 : M,
        Eval E φ hφ a
          (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3
            (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 env)))))))) := by
  have hEq : h = ws_exN (n := 8) hφ := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_allN2_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 2) φ = true) {h : WellScoped d (allN 2 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (allN 2 φ) h a env ↔
      ∀ y1 y0 : M, Eval E φ hφ a (pushEnv y0 (pushEnv y1 env)) :=
  (eval_allF_iff_any (allF_wellScoped hφ) a env).trans
    (forall_congr' fun _ => eval_allF_iff_any hφ a _)

private theorem ev_v0 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 1) (varAt 0) = true}
    (a y0 : M) (env : Fin d → M) : EvalVar (varAt 0) h a (pushEnv y0 env) = y0 :=
  evalVar_varAt_zero a y0 env

private theorem ev_v1 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 2) (varAt 1) = true}
    (a y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 1) h a (pushEnv y0 (pushEnv y1 env)) = y1 :=
  (evalVar_varAt_succ (k := 0) (by omega) a y0 _).trans (ev_v0 a y1 env)

private theorem ev_v2 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 3) (varAt 2) = true}
    (a y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 2) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 env))) = y2 :=
  (evalVar_varAt_succ (k := 1) (by omega) a y0 _).trans (ev_v1 a y2 y1 env)

private theorem ev_v3 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 4) (varAt 3) = true}
    (a y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 3) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) = y3 :=
  (evalVar_varAt_succ (k := 2) (by omega) a y0 _).trans (ev_v2 a y3 y2 y1 env)

private theorem ev_v4 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 5) (varAt 4) = true}
    (a y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 4) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) = y4 :=
  (evalVar_varAt_succ (k := 3) (by omega) a y0 _).trans (ev_v3 a y4 y3 y2 y1 env)

private theorem ev_v5 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 6) (varAt 5) = true}
    (a y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 5) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) = y5 :=
  (evalVar_varAt_succ (k := 4) (by omega) a y0 _).trans (ev_v4 a y5 y4 y3 y2 y1 env)

private theorem ev_v6 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 7) (varAt 6) = true}
    (a y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 6) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2
        (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) = y6 :=
  (evalVar_varAt_succ (k := 5) (by omega) a y0 _).trans (ev_v5 a y6 y5 y4 y3 y2 y1 env)

private theorem ev_v7 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 8) (varAt 7) = true}
    (a y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 7) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3
        (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 env)))))))) = y7 :=
  (evalVar_varAt_succ (k := 6) (by omega) a y0 _).trans (ev_v6 a y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_v8 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 9) (varAt 8) = true}
    (a y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 8) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3
        (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 env))))))))) = y8 :=
  (evalVar_varAt_succ (k := 7) (by omega) a y0 _).trans (ev_v7 a y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_lstep {M : Type u} {d n : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + (n + 1)) (liftBy (n + 1) v) = true}
    (a y : M) (env : Fin (d + n) → M) :
    EvalVar (liftBy (n + 1) v) h a (pushEnv y env) =
      EvalVar (liftBy n v) (ws_liftBy (n := n) hv) a env :=
  evalVar_liftBy_succ (ws_liftBy (n := n) hv) a y env

private theorem ev_l1 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 1) (liftVar v) = true}
    (a y0 : M) (env : Fin d → M) :
    EvalVar (liftVar v) h a (pushEnv y0 env) = EvalVar v hv a env :=
  evalVar_liftVar_eq hv a y0 env

private theorem ev_l2 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 2) (liftBy 2 v) = true}
    (a y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 2 v) h a (pushEnv y0 (pushEnv y1 env)) = EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (evalVar_liftBy_one hv a y1 env)

private theorem ev_l3 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 3) (liftBy 3 v) = true}
    (a y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 3 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 env))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l2 hv a y2 y1 env)

private theorem ev_l4 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 4) (liftBy 4 v) = true}
    (a y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 4 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l3 hv a y3 y2 y1 env)

private theorem ev_l7 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 7) (liftBy 7 v) = true}
    (a y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 7 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2
        (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) =
      EvalVar v hv a env := by
  iterate 3 rw [ev_lstep hv a]
  exact ev_l4 hv a y6 y5 y4 y3 env

private theorem ev_l8 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 8) (liftBy 8 v) = true}
    (a y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 8 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3
        (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 env)))))))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l7 hv a y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_x {M : Type u} {d : ℕ} {h : WellScopedVar d .x = true}
    (a : M) (env : Fin d → M) : EvalVar .x h a env = a := rfl

private theorem encodeVar_varAt_len (k : ℕ) : (encodeVar (varAt k)).length = k + 2 := by
  rw [← varCost, varCost_varAt]

private theorem vnNat_mem_vnNat_iff_loc {vi vj : ℕ} :
    vnNat.{0} vi ∈ vnNat.{0} vj ↔ vi < vj := by
  rw [mem_vnNat_iff]
  constructor
  · rintro ⟨k, hk, heq⟩
    have := vnNat_injective heq
    omega
  · intro hij
    exact ⟨vi, hij, rfl⟩

private theorem toZFSet_inj_loc {α β : Ordinal.{0}} (h : α.toZFSet = β.toZFSet) : α = β := by
  have := congrArg ZFSet.rank h
  rwa [Ordinal.rank_toZFSet, Ordinal.rank_toZFSet] at this

private theorem toZFSet_add_one_eq_insert_loc (α : Ordinal.{0}) :
    (α + 1).toZFSet = insert α.toZFSet α.toZFSet := by
  apply ZFSet.ext
  intro z
  rw [Ordinal.mem_toZFSet_iff, ZFSet.mem_insert_iff, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hβ
    rcases lt_or_eq_of_le hβ with hlt | rfl
    · exact Or.inr ⟨β, hlt, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact ⟨α, lt_add_one α, rfl⟩
    · exact ⟨β, lt_trans hβ (lt_add_one α), rfl⟩

private theorem mem_ambient_of_pair_mem {δ : Ordinal.{0}} {vx vy : ZFSet.{0}}
    (hp : ZFSet.pair vx vy ∈ ZFSet.vonNeumann δ) : vy ∈ ZFSet.vonNeumann δ := by
  have hs := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hp (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hs (ZFSet.mem_pair.mpr (Or.inr rfl))

private theorem mem_ambient_of_graphMaps_loc {δ : Ordinal.{0}} {F : RankModel δ}
    {vx vy : ZFSet.{0}} (h : GraphMaps F.val vx vy) : vy ∈ ZFSet.vonNeumann δ :=
  mem_ambient_of_pair_mem ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem F.property
    (graphMaps_iff_pair_mem.mp h))

private theorem ordinal_add_four_le_of_lt_limit_loc {α δ : Ordinal.{0}}
    (hδlim : Order.IsSuccLimit δ) (hαδ : α < δ) : α + 4 ≤ δ := by
  have h1 := hδlim.succ_lt hαδ
  have h2 := hδlim.succ_lt h1
  have h3 := hδlim.succ_lt h2
  have h4 := hδlim.succ_lt h3
  have heq : Order.succ (Order.succ (Order.succ (Order.succ α))) = α + 4 := by
    simp only [Order.succ_eq_add_one, add_assoc]
    have h4eq : (1 : Ordinal.{0}) + (1 + (1 + 1)) = 4 := by
      rw [show (4 : Ordinal.{0}) = ((4 : ℕ) : Ordinal.{0}) from rfl,
        show (4 : ℕ) = 1 + (1 + (1 + 1)) from rfl]
      simp only [Nat.cast_add, Nat.cast_one]
    rw [h4eq]
  apply le_of_lt
  rwa [← heq]

/-- Any strict well-order on `gardenAmbientU h = V_K` has rank `≤ K + 3` and thus belongs
to every limit rank model `V_δ` with `K < δ`. -/
private theorem isStrictWellOrderOn_mem_ambient (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {Rset : ZFSet.{0}} (hWO : IsStrictWellOrderOn Rset (gardenAmbientU h)) :
    Rset ∈ ZFSet.vonNeumann δ := by
  apply mem_ambient_of_rank_le_add_nat hδlim hKδ (c := 3)
  rw [ZFSet.rank_le_iff]
  intro p hp
  rcases hWO.1 p hp with ⟨a, haU, b, hbU, rfl⟩
  have ha : a.rank < kappaEps0 h := ZFSet.mem_vonNeumann.mp haU
  have hb : b.rank < kappaEps0 h := ZFSet.mem_vonNeumann.mp hbU
  exact rank_kpair_lt_of_lt ha hb

private theorem gardenU_rank_lt_ambient (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hKδ : kappaEps0 h < δ) {α : Ordinal.{0}} (hα : α < eps0) :
    max Ordinal.omega0 (gardenU h α).rank < δ := by
  have hαTI : α < leastTI h :=
    lt_trans hα (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))
  have hωα : Ordinal.omega0 < inaccOrd h α :=
    Grothendieck.omega0_lt_of_card_inaccessible (inaccOrd_card_isInaccessible_all h α hαTI)
  have hαK : inaccOrd h α < kappaEps0 h := inaccOrd_lt_kappaEps0 h hα
  rw [gardenU, ZFSet.rank_vonNeumann]
  exact max_lt (lt_trans (lt_trans hωα hαK) hKδ) (lt_trans hαK hKδ)

private theorem gardenU_mem_ambient_loc (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hKδ : kappaEps0 h < δ) {α : Ordinal.{0}} (hα : α < eps0) :
    gardenU h α ∈ ZFSet.vonNeumann δ := by
  rw [gardenU, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
  exact lt_trans (inaccOrd_lt_kappaEps0 h hα) hKδ

private theorem gardenAmbientU_mem_ambient (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hKδ : kappaEps0 h < δ) :
    gardenAmbientU h ∈ ZFSet.vonNeumann δ := by
  rw [gardenAmbientU, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
  exact hKδ

/-! ## Section 2: Component 1 — Layer Definability (`origDefInWithLayerAt`) -/

/-- Pure-`{∈}` encoding of the biconditional characterization of `OrigDefIn_With` at a
fixed layer `(U, uFn, tFn)` for formula code `pc` and finite ordinal `vm`.
Binds `z0 = ∅ = vnNat 0` once outside the quantifier over total environments. -/
def origDefInWithLayerAt (U uFn tFn pc vm : Var) : Formula :=
  .q (.c (zeroAt (varAt 0))
    (allF (impF (isTotEnvAt (liftBy 2 U) (varAt 0))
      (allF (impF (.m (varAt 0) (liftBy 3 U))
        (allF (impF
          (isTotEnvUpdateAt (liftBy 4 U) (varAt 2) (varAt 3) (varAt 1) (varAt 0))
          (.c (impF (origSatAt (liftBy 4 U) (liftBy 4 uFn) (liftBy 4 tFn) (liftBy 4 pc) (varAt 0))
                (eqSetAt (varAt 1) (liftBy 4 vm)))
            (impF (eqSetAt (varAt 1) (liftBy 4 vm))
                (origSatAt (liftBy 4 U) (liftBy 4 uFn) (liftBy 4 tFn) (liftBy 4 pc) (varAt 0)))))))))))

theorem origDefInWithLayerAt_wellScoped {d : ℕ} {U uFn tFn pc vm : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hpc : WellScopedVar d pc = true)
    (hvm : WellScopedVar d vm = true) :
    WellScoped d (origDefInWithLayerAt U uFn tFn pc vm) = true :=
  ws_q (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
    (allF_wellScoped (impF_wellScoped
      (isTotEnvAt_wellScoped (ws_liftBy (n := 2) hU) (ws_varAt (by omega)))
      (allF_wellScoped (impF_wellScoped
        (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hU))
        (allF_wellScoped (impF_wellScoped
          (isTotEnvUpdateAt_wellScoped (ws_liftBy (n := 4) hU)
            (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c
            (impF_wellScoped
              (origSatAt_wellScoped (ws_liftBy (n := 4) hU) (ws_liftBy (n := 4) hu)
                (ws_liftBy (n := 4) ht) (ws_liftBy (n := 4) hpc) (ws_varAt (by omega)))
              (eqSetAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 4) hvm)))
            (impF_wellScoped
              (eqSetAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 4) hvm))
              (origSatAt_wellScoped (ws_liftBy (n := 4) hU) (ws_liftBy (n := 4) hu)
                (ws_liftBy (n := 4) ht) (ws_liftBy (n := 4) hpc) (ws_varAt (by omega))))))))))))

theorem origDefInWithLayerAt_len_le {d : ℕ} {U uFn tFn pc vm : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hpc : WellScopedVar d pc = true)
    (hvm : WellScopedVar d vm = true) :
    (origDefInWithLayerAt U uFn tFn pc vm).len ≤ 1350000 + 30000 * d := by
  unfold origDefInWithLayerAt
  simp only [formula_len_q, formula_len_c, allF_len, impF_len, formula_len_m]
  have hz := zeroAt_len_le (d := d + 1) (ws_varAt (k := 0) (by omega))
  have hte := isTotEnvAt_len_le (d := d + 2) (ws_liftBy (n := 2) hU) (ws_varAt (k := 0) (by omega))
  have hup := isTotEnvUpdateAt_len_le (d := d + 4) (ws_liftBy (n := 4) hU)
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 3) (by omega))
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hs := origSatAt_len_le (d := d + 4) (ws_liftBy (n := 4) hU) (ws_liftBy (n := 4) hu)
    (ws_liftBy (n := 4) ht) (ws_liftBy (n := 4) hpc) (ws_varAt (k := 0) (by omega))
  have heq := eqSetAt_len_le (d := d + 4) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 4) hvm)
  have eU3 := encodeVar_liftBy_of_ws 3 hU
  have ev0 := encodeVar_varAt_len 0
  omega

theorem eval_origDefInWithLayerAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {U uFn tFn pc vm : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hpc : WellScopedVar d pc = true)
    (hvm : WellScopedVar d vm = true)
    {hws : WellScoped d (origDefInWithLayerAt U uFn tFn pc vm) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hU_lt : max Ordinal.omega0 (EvalVar U hU A0 env).val.rank < δ)
    (h0 : (∅ : ZFSet.{0}) ∈ (EvalVar U hU A0 env).val)
    {uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}}
    (huCl : ∀ vz ∈ (EvalVar U hU A0 env).val, uFnFn vz ∈ (EvalVar U hU A0 env).val)
    (htCl : ∀ vz ∈ (EvalVar U hU A0 env).val, tFnFn vz ∈ (EvalVar U hU A0 env).val)
    (huEq : (EvalVar uFn hu A0 env).val =
      graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val uFnFn)
    (htEq : (EvalVar tFn ht A0 env).val =
      graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val tFnFn)
    (P : OrigFormula) (m : ℕ)
    (hpcEq : (EvalVar pc hpc A0 env).val = vnNat.{0} (origFormulaCode P))
    (hvmEq : (EvalVar vm hvm A0 env).val = vnNat.{0} m) :
    Eval rankMem (origDefInWithLayerAt U uFn tFn pc vm) hws A0 env ↔
      ∀ e : ℕ → ZFSet.{0}, (∀ k, e k ∈ (EvalVar U hU A0 env).val) →
        ∀ a ∈ (EvalVar U hU A0 env).val,
          OrigEvalWith (EvalVar U hU A0 env).val uFnFn tFnFn P (Function.update e 0 a) ↔
            a = vnNat.{0} m := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  set Uv := EvalVar U hU A0 env
  unfold origDefInWithLayerAt at hws ⊢
  have wz := zeroAt_wellScoped (d := d + 1) (ws_varAt (k := 0) (by omega))
  have wte := isTotEnvAt_wellScoped (d := d + 2) (ws_liftBy (n := 2) hU) (ws_varAt (k := 0) (by omega))
  have wm := ws_m (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 3) hU)
  have wup := isTotEnvUpdateAt_wellScoped (d := d + 4) (ws_liftBy (n := 4) hU)
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 3) (by omega))
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have ws := origSatAt_wellScoped (d := d + 4) (ws_liftBy (n := 4) hU) (ws_liftBy (n := 4) hu)
    (ws_liftBy (n := 4) ht) (ws_liftBy (n := 4) hpc) (ws_varAt (k := 0) (by omega))
  have weq := eqSetAt_wellScoped (d := d + 4) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 4) hvm)
  have wbic := ws_c (impF_wellScoped ws weq) (impF_wellScoped weq ws)
  have wall3 := allF_wellScoped (impF_wellScoped wup wbic)
  have wall2 := allF_wellScoped (impF_wellScoped wm wall3)
  have wall1 := allF_wellScoped (impF_wellScoped wte wall2)
  rw [eval_q_any (ws_c wz wall1) A0 env]
  constructor
  · rintro ⟨z0r, hbd⟩
    rcases (eval_c_any wz wall1 A0 _).mp hbd with ⟨hz0, hall1⟩
    have hz0eq : z0r.val = vnNat.{0} 0 := by
      have := (eval_zeroAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) A0 _).mp hz0
      rw [ev_v0] at this; rwa [vnNat_zero]
    intro e he a ha
    have he' : ∀ k, Function.update e 0 a k ∈ Uv.val := fun k => by
      by_cases hk : k = 0
      · subst hk; simp [Function.update_self, ha]
      · simp [Function.update_of_ne hk, he k]
    let ρr : RankModel δ := ⟨totEnvGraph Uv.val e,
      totEnvGraph_mem_ambient hδlim hU_lt (le_max_left _ _) (le_max_right _ _) he⟩
    let ar : RankModel δ := ⟨a, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Uv.property ha⟩
    let ρ'r : RankModel δ := ⟨totEnvGraph Uv.val (Function.update e 0 a),
      totEnvGraph_mem_ambient hδlim hU_lt (le_max_left _ _) (le_max_right _ _) he'⟩
    have s1 := (eval_impF_iff_any wte wall2 A0 _).mp
      ((eval_allF_iff_any (impF_wellScoped wte wall2) A0 _).mp hall1 ρr)
      ((eval_isTotEnvAt_any hωδ (ws_liftBy (n := 2) hU) (ws_varAt (by omega)) A0 _).mpr
        (by rw [ev_l2 hU, ev_v0]; exact isTotEnv_totEnvGraph he))
    have s2 := (eval_impF_iff_any wm wall3 A0 _).mp
      ((eval_allF_iff_any (impF_wellScoped wm wall3) A0 _).mp s1 ar)
      ((eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hU) A0 _).mpr
        (by rw [ev_v0, ev_l3 hU]; exact ha))
    have hupd : IsTotEnvUpdate Uv.val ρr.val (vnNat.{0} 0) a ρ'r.val :=
      (isTotEnvUpdate_totEnvGraph_iff he ha).mpr rfl
    have s3 := (eval_impF_iff_any wup wbic A0 _).mp
      ((eval_allF_iff_any (impF_wellScoped wup wbic) A0 _).mp s2 ρ'r)
      ((eval_isTotEnvUpdateAt_any hωδ (ws_liftBy (n := 4) hU)
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        A0 _).mpr (by rw [ev_l4 hU, ev_v2, ev_v3, ev_v1, ev_v0, hz0eq]; exact hupd))
    rcases (eval_c_any (impF_wellScoped ws weq) (impF_wellScoped weq ws) A0 _).mp s3
      with ⟨hmp, hmpr⟩
    have hsat_iff := eval_origSatAt_any hδlim hωδ
      (ws_liftBy (n := 4) hU) (ws_liftBy (n := 4) hu) (ws_liftBy (n := 4) ht)
      (ws_liftBy (n := 4) hpc) (ws_varAt (by omega)) (hws := ws) A0
      (pushEnv ρ'r (pushEnv ar (pushEnv ρr (pushEnv z0r env))))
      (by rw [ev_l4 hU]; exact hU_lt) (by rw [ev_l4 hU]; exact h0)
      (by rw [ev_l4 hU]; exact huCl) (by rw [ev_l4 hU]; exact htCl)
      (by rw [ev_l4 hu, ev_l4 hU]; exact huEq) (by rw [ev_l4 ht, ev_l4 hU]; exact htEq)
      P (Function.update e 0 a) (by rw [ev_l4 hU]; exact he')
      (by rw [ev_l4 hpc]; exact hpcEq) (by rw [ev_v0, ev_l4 hU])
    rw [ev_l4 hU] at hsat_iff
    have heq_iff := eval_eqSetAt_any (ws_varAt (by omega)) (ws_liftBy (n := 4) hvm) (h := weq) A0
      (pushEnv ρ'r (pushEnv ar (pushEnv ρr (pushEnv z0r env))))
    rw [ev_v1, ev_l4 hvm, hvmEq] at heq_iff
    constructor
    · intro hE
      exact heq_iff.mp ((eval_impF_iff_any ws weq A0 _).mp hmp (hsat_iff.mpr hE))
    · intro haeq
      exact hsat_iff.mp ((eval_impF_iff_any weq ws A0 _).mp hmpr (heq_iff.mpr haeq))
  · intro hall
    let z0r : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωle 0⟩
    refine ⟨z0r, (eval_c_any wz wall1 A0 _).mpr
      ⟨(eval_zeroAt_any (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v0]; exact vnNat_zero), ?_⟩⟩
    rw [eval_allF_iff_any (impF_wellScoped wte wall2) A0 _]; intro ρr
    rw [eval_impF_iff_any wte wall2 A0 _]; intro hte
    have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 2) hU) (ws_varAt (by omega)) A0 _).mp hte
    rw [ev_l2 hU, ev_v0] at hρ
    rw [eval_allF_iff_any (impF_wellScoped wm wall3) A0 _]; intro ar
    rw [eval_impF_iff_any wm wall3 A0 _]; intro hm
    have ha : ar.val ∈ Uv.val := by
      have := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hU) A0 _).mp hm
      rwa [ev_v0, ev_l3 hU] at this
    rw [eval_allF_iff_any (impF_wellScoped wup wbic) A0 _]; intro ρ'r
    rw [eval_impF_iff_any wup wbic A0 _]; intro hupE
    have hupd := (eval_isTotEnvUpdateAt_any hωδ (ws_liftBy (n := 4) hU)
      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      A0 _).mp hupE
    rw [ev_l4 hU, ev_v2, ev_v3, ev_v1, ev_v0] at hupd
    have he : ∀ k, envOfTotEnv hρ k ∈ Uv.val := fun k => (envOfTotEnv_spec hρ k).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    have hupd' : IsTotEnvUpdate Uv.val (totEnvGraph Uv.val (envOfTotEnv hρ))
        (vnNat.{0} 0) ar.val ρ'r.val := by
      rwa [← hρeq]
    have hρ'eq := (isTotEnvUpdate_totEnvGraph_iff he ha).mp hupd'
    have he' : ∀ k, Function.update (envOfTotEnv hρ) 0 ar.val k ∈ Uv.val := fun k => by
      by_cases hk : k = 0
      · subst hk; simp [Function.update_self, ha]
      · simp [Function.update_of_ne hk, he k]
    have hsat_iff := eval_origSatAt_any hδlim hωδ
      (ws_liftBy (n := 4) hU) (ws_liftBy (n := 4) hu) (ws_liftBy (n := 4) ht)
      (ws_liftBy (n := 4) hpc) (ws_varAt (by omega)) (hws := ws) A0
      (pushEnv ρ'r (pushEnv ar (pushEnv ρr (pushEnv z0r env))))
      (by rw [ev_l4 hU]; exact hU_lt) (by rw [ev_l4 hU]; exact h0)
      (by rw [ev_l4 hU]; exact huCl) (by rw [ev_l4 hU]; exact htCl)
      (by rw [ev_l4 hu, ev_l4 hU]; exact huEq) (by rw [ev_l4 ht, ev_l4 hU]; exact htEq)
      P (Function.update (envOfTotEnv hρ) 0 ar.val) (by rw [ev_l4 hU]; exact he')
      (by rw [ev_l4 hpc]; exact hpcEq) (by rw [ev_v0, ev_l4 hU]; exact hρ'eq)
    rw [ev_l4 hU] at hsat_iff
    have heq_iff := eval_eqSetAt_any (ws_varAt (by omega)) (ws_liftBy (n := 4) hvm) (h := weq) A0
      (pushEnv ρ'r (pushEnv ar (pushEnv ρr (pushEnv z0r env))))
    rw [ev_v1, ev_l4 hvm, hvmEq] at heq_iff
    have hiff := hall (envOfTotEnv hρ) he ar.val ha
    refine (eval_c_any (impF_wellScoped ws weq) (impF_wellScoped weq ws) A0 _).mpr ⟨?_, ?_⟩
    · rw [eval_impF_iff_any ws weq A0 _]
      intro hsat
      exact heq_iff.mpr (hiff.mp (hsat_iff.mp hsat))
    · rw [eval_impF_iff_any weq ws A0 _]
      intro heq
      exact hsat_iff.mpr (hiff.mpr (heq_iff.mp heq))

/-! ## Section 3: Component 2 — Candidate Predicate (`origCandidateWOAt`) -/

/-- Pure-`{∈}` candidate predicate reflecting
`∃ m, vm = vnNat m ∧ m ∈ OrigCandidates_With h (thetaOfWellOrder h Rset) nn`.
Inside `exN 8`: `vi=7, vc=6, vα=5, vU=4, vuFn=3, vtFn=2, vpc=1, vmc=0`. -/
def origCandidateWOAt (H F_cnf R A vn vm : Var) : Formula :=
  .c (isFiniteOrdAt vm)
    (exN 8
      (.c (.m (varAt 7) (liftBy 8 vn))
        (.c (origCnfAt (varAt 7) (varAt 6))
          (.c (graphMapsAt (liftBy 8 F_cnf) (varAt 6) (varAt 5))
            (.c (isGardenLayerWithTowerAt (liftBy 8 H) (varAt 5) (varAt 4) (varAt 3))
              (.c (isThetaOfWOAt (liftBy 8 R) (liftBy 8 A) (varAt 4) (varAt 3) (varAt 2))
                (.c (.m (varAt 0) (liftBy 8 vn))
                  (.c (isOrigFormulaCodeWithMetaAt (varAt 1) (varAt 0))
                    (origDefInWithLayerAt (varAt 4) (varAt 3) (varAt 2) (varAt 1)
                      (liftBy 8 vm))))))))))

theorem origCandidateWOAt_wellScoped {d : ℕ} {H F_cnf R A vn vm : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hvn : WellScopedVar d vn = true) (hvm : WellScopedVar d vm = true) :
    WellScoped d (origCandidateWOAt H F_cnf R A vn vm) = true :=
  ws_c (isFiniteOrdAt_wellScoped hvm)
    (ws_exN (n := 8)
      (ws_c (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 8) hvn))
        (ws_c (origCnfAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (graphMapsAt_wellScoped (ws_liftBy (n := 8) hF)
              (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (isGardenLayerWithTowerAt_wellScoped (ws_liftBy (n := 8) hH)
                (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (isThetaOfWOAt_wellScoped (ws_liftBy (n := 8) hR) (ws_liftBy (n := 8) hA)
                  (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                (ws_c (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 8) hvn))
                  (ws_c (isOrigFormulaCodeWithMetaAt_wellScoped
                      (ws_varAt (by omega)) (ws_varAt (by omega)))
                    (origDefInWithLayerAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))
                      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 8) hvm))))))))))

theorem origCandidateWOAt_len_le {d : ℕ} {H F_cnf R A vn vm : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hvn : WellScopedVar d vn = true) (hvm : WellScopedVar d vm = true) :
    (origCandidateWOAt H F_cnf R A vn vm).len ≤ 16000000 + 280000 * d := by
  unfold origCandidateWOAt
  simp only [formula_len_c, exN_len, formula_len_m]
  have hf := isFiniteOrdAt_len_le hvm
  have hc := origCnfAt_len_le (d := d + 8) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega))
  have hgm := graphMapsAt_len_le (d := d + 8) (ws_liftBy (n := 8) hF)
    (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega))
  have hl := isGardenLayerWithTowerAt_len_le (d := d + 8) (ws_liftBy (n := 8) hH)
    (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
  have ht := isThetaOfWOAt_len_le (d := d + 8) (ws_liftBy (n := 8) hR) (ws_liftBy (n := 8) hA)
    (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have hm := isOrigFormulaCodeWithMetaAt_len_le (d := d + 8)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hd := origDefInWithLayerAt_len_le (d := d + 8)
    (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 8) hvm)
  have evn := encodeVar_liftBy_of_ws 8 hvn
  have ev0 := encodeVar_varAt_len 0
  have ev7 := encodeVar_varAt_len 7
  omega

theorem eval_origCandidateWOAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {Rset : ZFSet.{0}} (hWO : IsStrictWellOrderOn Rset (gardenAmbientU h))
    {d : ℕ} {H F_cnf R A vn vm : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hvn : WellScopedVar d vn = true) (hvm : WellScopedVar d vm = true)
    {hws : WellScoped d (origCandidateWOAt H F_cnf R A vn vm) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) (nn : ℕ)
    (hHeq : (EvalVar H hH A0 env).val = inaccTowerGraph h)
    (hFeq : (EvalVar F_cnf hF A0 env).val = cnfIsoGraph)
    (hReq : (EvalVar R hR A0 env).val = Rset)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h)
    (hvneq : (EvalVar vn hvn A0 env).val = vnNat.{0} nn) :
    Eval rankMem (origCandidateWOAt H F_cnf R A vn vm) hws A0 env ↔
      ∃ m : ℕ, (EvalVar vm hvm A0 env).val = vnNat.{0} m ∧
        m ∈ OrigCandidates_With h (thetaOfWellOrder h Rset) nn := by
  let _ := hAeq
  have hepsδ : eps0 < δ := lt_trans (eps0_lt_kappaEps0 h) hKδ
  have hωδ : Ordinal.omega0 < δ := lt_trans omega0_lt_eps0 hepsδ
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  unfold origCandidateWOAt at hws ⊢
  have wfin := isFiniteOrdAt_wellScoped hvm
  have w1 := ws_m (d := d + 8) (ws_varAt (k := 7) (by omega)) (ws_liftBy (n := 8) hvn)
  have w2 := origCnfAt_wellScoped (d := d + 8) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega))
  have w3 := graphMapsAt_wellScoped (d := d + 8) (ws_liftBy (n := 8) hF)
    (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega))
  have w4 := isGardenLayerWithTowerAt_wellScoped (d := d + 8) (ws_liftBy (n := 8) hH)
    (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
  have w5 := isThetaOfWOAt_wellScoped (d := d + 8) (ws_liftBy (n := 8) hR) (ws_liftBy (n := 8) hA)
    (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have w6 := ws_m (d := d + 8) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 8) hvn)
  have w7 := isOrigFormulaCodeWithMetaAt_wellScoped (d := d + 8)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have w8 := origDefInWithLayerAt_wellScoped (d := d + 8)
    (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 8) hvm)
  have wbody := ws_c w1 (ws_c w2 (ws_c w3 (ws_c w4 (ws_c w5 (ws_c w6 (ws_c w7 w8))))))
  rw [eval_c_any wfin (ws_exN (n := 8) wbody) A0 env, eval_exN8_any wbody A0 env]
  constructor
  · rintro ⟨hfin, vir, vcr, vαr, vUr, vuFnr, vtFnr, vpcr, vmcr, hbd⟩
    rcases (eval_isFiniteOrdAt_any hvm A0 env).mp hfin with ⟨m, hmEq⟩
    rcases (eval_c_any w1 (ws_c w2 (ws_c w3 (ws_c w4 (ws_c w5 (ws_c w6 (ws_c w7 w8)))))) A0 _).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any w2 (ws_c w3 (ws_c w4 (ws_c w5 (ws_c w6 (ws_c w7 w8))))) A0 _).mp hbd with ⟨e2, hbd⟩
    rcases (eval_c_any w3 (ws_c w4 (ws_c w5 (ws_c w6 (ws_c w7 w8)))) A0 _).mp hbd with ⟨e3, hbd⟩
    rcases (eval_c_any w4 (ws_c w5 (ws_c w6 (ws_c w7 w8))) A0 _).mp hbd with ⟨e4, hbd⟩
    rcases (eval_c_any w5 (ws_c w6 (ws_c w7 w8)) A0 _).mp hbd with ⟨e5, hbd⟩
    rcases (eval_c_any w6 (ws_c w7 w8) A0 _).mp hbd with ⟨e6, hbd⟩
    rcases (eval_c_any w7 w8 A0 _).mp hbd with ⟨e7, e8⟩
    rcases (eval_origCnfAt_any hδlim hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp e2
      with ⟨vi, hviEq, hvcEq⟩
    rw [ev_v7] at hviEq; rw [ev_v6] at hvcEq
    have hilt : vi < nn := by
      have hm := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 8) hvn) A0 _).mp e1
      change (EvalVar (varAt 7) _ A0 _).val ∈ (EvalVar (liftBy 8 vn) _ A0 _).val at hm
      rw [ev_v7, ev_l8 hvn, hviEq, hvneq, vnNat_mem_vnNat_iff_loc] at hm
      exact hm
    have hgm := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 8) hF)
      (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp e3
    rw [ev_l8 hF, ev_v6, ev_v5, hFeq, hvcEq] at hgm
    rcases pair_mem_cnfIsoGraph_iff.mp (graphMaps_iff_pair_mem.mp hgm) with ⟨xc, hxcEq, hαEq⟩
    have hxc : xc = origCnf vi := Subtype.ext (PreCNF.encode_injective (vnNat_injective hxcEq).symm)
    subst hxc
    set α := (origCnf vi).val.toOrdinal
    have hαeps : α < eps0 := origCnf_lt_eps0 vi
    have hαTI : α < leastTI h := origCnf_lt_leastTI h vi
    rcases (eval_isGardenLayerWithTowerAt_any h hδlim hKδ (ws_liftBy (n := 8) hH)
      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
      (by rw [ev_l8 hH]; exact hHeq)).mp e4 with ⟨γ, _, hγEq, hUEq, huEq⟩
    rw [ev_v5, hαEq] at hγEq; rw [ev_v4] at hUEq; rw [ev_v3] at huEq
    have hγα : γ = α := toZFSet_inj_loc hγEq.symm
    subst hγα
    have htEq := (eval_isThetaOfWOAt_any h hδlim hKδ hαeps hWO
      (ws_liftBy (n := 8) hR) (ws_liftBy (n := 8) hA)
      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
      (by rw [ev_l8 hR]; exact hReq) (by rw [ev_v4]; exact hUEq) (by rw [ev_v3]; exact huEq)).mp e5
    rw [ev_v2] at htEq
    rcases (eval_isOrigFormulaCodeWithMetaAt_any hωδ
      (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp e7 with ⟨P, hpcEq, hmcEq⟩
    rw [ev_v1] at hpcEq; rw [ev_v0] at hmcEq
    have hmlt : origMetaCode P < nn := by
      have hm := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 8) hvn) A0 _).mp e6
      change (EvalVar (varAt 0) _ A0 _).val ∈ (EvalVar (liftBy 8 vn) _ A0 _).val at hm
      rw [ev_v0, ev_l8 hvn, hmcEq, hvneq, vnNat_mem_vnNat_iff_loc] at hm
      exact hm
    have hdef := (eval_origDefInWithLayerAt_any hδlim hωδ
      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_liftBy (n := 8) hvm) A0 _
      (by rw [ev_v4, hUEq]; exact gardenU_rank_lt_ambient h hKδ hαeps)
      (by rw [ev_v4, hUEq]; exact empty_mem_gardenU h hαTI)
      (by rw [ev_v4, hUEq]; exact fun z _ => gardenUFnAt_mem_gardenU h hαTI z)
      (by rw [ev_v4, hUEq]; exact fun z _ => thetaOfWellOrder_mem_gardenU h hWO hαeps z)
      (by rw [ev_v3, ev_v4, huEq, hUEq]; rfl)
      (by rw [ev_v2, ev_v4, htEq, hUEq]; rfl)
      P m (by rw [ev_v1]; exact hpcEq) (by rw [ev_l8 hvm]; exact hmEq)).mp e8
    rw [ev_v4, hUEq] at hdef
    refine ⟨m, hmEq, vi, hilt, P, hmlt, (origDefIn_With_iff h (thetaOfWellOrder h Rset) vi P m).mpr hdef⟩
  · rintro ⟨m, hmEq, vi, hilt, P, hmlt, hdef⟩
    set α := (origCnf vi).val.toOrdinal
    have hαeps : α < eps0 := origCnf_lt_eps0 vi
    have hαle : α ≤ eps0 := le_of_lt hαeps
    have hαTI : α < leastTI h := origCnf_lt_leastTI h vi
    let vir : RankModel δ := ⟨vnNat.{0} vi, vnNat_mem_vonNeumann_of_omega0_le hωle vi⟩
    let vcr : RankModel δ := ⟨vnNat.{0} (origCnf vi).val.encode,
      vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let vαr : RankModel δ := ⟨α.toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact lt_trans hαeps hepsδ⟩
    let vUr : RankModel δ := ⟨gardenU h α, gardenU_mem_ambient_loc h hKδ hαeps⟩
    let vuFnr : RankModel δ := ⟨gardenUFnGraph h α, gardenUFnGraph_mem_ambient h hαle hδlim hKδ⟩
    let vtFnr : RankModel δ := ⟨thetaOfWOGraph h Rset α,
      thetaOfWOGraph_mem_ambient h hδlim hKδ hαeps Rset⟩
    let vpcr : RankModel δ := ⟨vnNat.{0} (origFormulaCode P), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let vmcr : RankModel δ := ⟨vnNat.{0} (origMetaCode P), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    refine ⟨(eval_isFiniteOrdAt_any hvm A0 env).mpr ⟨m, hmEq⟩,
      vir, vcr, vαr, vUr, vuFnr, vtFnr, vpcr, vmcr, ?_⟩
    have c7 := ws_c w7 w8
    have c6 := ws_c w6 c7
    have c5 := ws_c w5 c6
    have c4 := ws_c w4 c5
    have c3 := ws_c w3 c4
    have c2 := ws_c w2 c3
    refine (eval_c_any w1 c2 A0 _).mpr ⟨
      (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 8) hvn) A0 _).mpr
        (by
          change (EvalVar (varAt 7) _ A0 _).val ∈ (EvalVar (liftBy 8 vn) _ A0 _).val
          rw [ev_v7, ev_l8 hvn, hvneq, vnNat_mem_vnNat_iff_loc]; exact hilt), ?_⟩
    refine (eval_c_any w2 c3 A0 _).mpr ⟨
      (eval_origCnfAt_any hδlim hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
        ⟨vi, by rw [ev_v7], by rw [ev_v6]⟩, ?_⟩
    refine (eval_c_any w3 c4 A0 _).mpr ⟨
      (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 8) hF)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
        (by
          rw [ev_l8 hF, ev_v6, ev_v5, hFeq]
          exact graphMaps_iff_pair_mem.mpr (pair_mem_cnfIsoGraph_iff.mpr ⟨origCnf vi, rfl, rfl⟩)), ?_⟩
    refine (eval_c_any w4 c5 A0 _).mpr ⟨
      (eval_isGardenLayerWithTowerAt_any h hδlim hKδ (ws_liftBy (n := 8) hH)
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
        (by rw [ev_l8 hH]; exact hHeq)).mpr
        ⟨α, hαle, by rw [ev_v5], by rw [ev_v4], by rw [ev_v3]⟩, ?_⟩
    refine (eval_c_any w5 c6 A0 _).mpr ⟨
      (eval_isThetaOfWOAt_any h hδlim hKδ hαeps hWO
        (ws_liftBy (n := 8) hR) (ws_liftBy (n := 8) hA)
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
        (by rw [ev_l8 hR]; exact hReq) (by rw [ev_v4]) (by rw [ev_v3])).mpr
        (by rw [ev_v2]), ?_⟩
    refine (eval_c_any w6 c7 A0 _).mpr ⟨
      (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 8) hvn) A0 _).mpr
        (by
          change (EvalVar (varAt 0) _ A0 _).val ∈ (EvalVar (liftBy 8 vn) _ A0 _).val
          rw [ev_v0, ev_l8 hvn, hvneq, vnNat_mem_vnNat_iff_loc]; exact hmlt), ?_⟩
    refine (eval_c_any w7 w8 A0 _).mpr ⟨
      (eval_isOrigFormulaCodeWithMetaAt_any hωδ
        (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
        ⟨P, by rw [ev_v1], by rw [ev_v0]⟩, ?_⟩
    exact (eval_origDefInWithLayerAt_any hδlim hωδ
      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_liftBy (n := 8) hvm) A0 _
      (by rw [ev_v4]; exact gardenU_rank_lt_ambient h hKδ hαeps)
      (by rw [ev_v4]; exact empty_mem_gardenU h hαTI)
      (by rw [ev_v4]; exact fun z _ => gardenUFnAt_mem_gardenU h hαTI z)
      (by rw [ev_v4]; exact fun z _ => thetaOfWellOrder_mem_gardenU h hWO hαeps z)
      (by rw [ev_v3, ev_v4]; rfl)
      (by rw [ev_v2, ev_v4]; rfl)
      P m (by rw [ev_v1]) (by rw [ev_l8 hvm]; exact hmEq)).mpr
      (by
        rw [ev_v4]
        exact (origDefIn_With_iff h (thetaOfWellOrder h Rset) vi P m).mp hdef)

/-! ## Section 4: Component 3 — Candidate Set & Step Sum (`isCandSetWOAt`, `origStepSumWOAt`) -/

/-- Pure-`{∈}` recognizer asserting that `vS` is exactly the finite set of candidates at `vn`. -/
def isCandSetWOAt (H F_cnf R A vn vS : Var) : Formula :=
  allF (.c
    (impF (.m (varAt 0) (liftVar vS))
      (origCandidateWOAt (liftVar H) (liftVar F_cnf) (liftVar R) (liftVar A)
        (liftVar vn) (varAt 0)))
    (impF
      (origCandidateWOAt (liftVar H) (liftVar F_cnf) (liftVar R) (liftVar A)
        (liftVar vn) (varAt 0))
      (.m (varAt 0) (liftVar vS))))

theorem isCandSetWOAt_wellScoped {d : ℕ} {H F_cnf R A vn vS : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hvn : WellScopedVar d vn = true) (hS : WellScopedVar d vS = true) :
    WellScoped d (isCandSetWOAt H F_cnf R A vn vS) = true :=
  allF_wellScoped (ws_c
    (impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hS))
      (origCandidateWOAt_wellScoped (liftVar_wellScoped hH) (liftVar_wellScoped hF)
        (liftVar_wellScoped hR) (liftVar_wellScoped hA) (liftVar_wellScoped hvn)
        (ws_varAt (by omega))))
    (impF_wellScoped
      (origCandidateWOAt_wellScoped (liftVar_wellScoped hH) (liftVar_wellScoped hF)
        (liftVar_wellScoped hR) (liftVar_wellScoped hA) (liftVar_wellScoped hvn)
        (ws_varAt (by omega)))
      (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hS))))

theorem isCandSetWOAt_len_le {d : ℕ} {H F_cnf R A vn vS : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hvn : WellScopedVar d vn = true) (hS : WellScopedVar d vS = true) :
    (isCandSetWOAt H F_cnf R A vn vS).len ≤ 33000000 + 570000 * d := by
  unfold isCandSetWOAt
  simp only [allF_len, formula_len_c, impF_len, formula_len_m]
  have hc := origCandidateWOAt_len_le (d := d + 1)
    (liftVar_wellScoped hH) (liftVar_wellScoped hF)
    (liftVar_wellScoped hR) (liftVar_wellScoped hA)
    (liftVar_wellScoped hvn) (ws_varAt (k := 0) (by omega))
  have eS := encodeVar_liftVar_of_ws hS
  have ev0 := encodeVar_varAt_len 0
  omega

theorem eval_isCandSetWOAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {Rset : ZFSet.{0}} (hWO : IsStrictWellOrderOn Rset (gardenAmbientU h))
    {d : ℕ} {H F_cnf R A vn vS : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hvn : WellScopedVar d vn = true) (hS : WellScopedVar d vS = true)
    {hws : WellScoped d (isCandSetWOAt H F_cnf R A vn vS) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) (nn : ℕ)
    (hHeq : (EvalVar H hH A0 env).val = inaccTowerGraph h)
    (hFeq : (EvalVar F_cnf hF A0 env).val = cnfIsoGraph)
    (hReq : (EvalVar R hR A0 env).val = Rset)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h)
    (hvneq : (EvalVar vn hvn A0 env).val = vnNat.{0} nn) :
    Eval rankMem (isCandSetWOAt H F_cnf R A vn vS) hws A0 env ↔
      (EvalVar vS hS A0 env).val =
        finsetToZFSet (finite_origCandidates_With h (thetaOfWellOrder h Rset) nn).toFinset := by
  have hωle : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hδlim
  set T := (finite_origCandidates_With h (thetaOfWellOrder h Rset) nn).toFinset
  unfold isCandSetWOAt at hws ⊢
  have wm := ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hS)
  have wc := origCandidateWOAt_wellScoped (d := d + 1)
    (liftVar_wellScoped hH) (liftVar_wellScoped hF)
    (liftVar_wellScoped hR) (liftVar_wellScoped hA)
    (liftVar_wellScoped hvn) (ws_varAt (k := 0) (by omega))
  rw [eval_allF_iff_any (ws_c (impF_wellScoped wm wc) (impF_wellScoped wc wm)) A0 env]
  constructor
  · intro hall
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzV : z ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar vS hS A0 env).property hz
      let zr : RankModel δ := ⟨z, hzV⟩
      have hmp := ((eval_c_any (impF_wellScoped wm wc) (impF_wellScoped wc wm) A0 (pushEnv zr env)).mp (hall zr)).1
      have hcand := (eval_impF_iff_any wm wc A0 (pushEnv zr env)).mp hmp
        ((eval_m_any (ws_varAt (by omega)) (liftVar_wellScoped hS) A0 _).mpr
          (by rw [ev_v0, ev_l1 hS]; exact hz))
      rcases (eval_origCandidateWOAt_any h hδlim hKδ hWO
        (liftVar_wellScoped hH) (liftVar_wellScoped hF)
        (liftVar_wellScoped hR) (liftVar_wellScoped hA)
        (liftVar_wellScoped hvn) (ws_varAt (by omega)) A0 (pushEnv zr env) nn
        (by rw [ev_l1 hH]; exact hHeq) (by rw [ev_l1 hF]; exact hFeq)
        (by rw [ev_l1 hR]; exact hReq) (by rw [ev_l1 hA]; exact hAeq)
        (by rw [ev_l1 hvn]; exact hvneq)).mp hcand with ⟨m, hmEq, hmMem⟩
      rw [ev_v0] at hmEq
      exact mem_finsetToZFSet_iff.mpr ⟨m, (Set.Finite.mem_toFinset _).mpr hmMem, hmEq⟩
    · intro hz
      rcases mem_finsetToZFSet_iff.mp hz with ⟨m, hmT, rfl⟩
      let zr : RankModel δ := ⟨vnNat.{0} m, vnNat_mem_vonNeumann_of_omega0_le hωle m⟩
      have hmpr := ((eval_c_any (impF_wellScoped wm wc) (impF_wellScoped wc wm) A0 (pushEnv zr env)).mp (hall zr)).2
      have hcand := (eval_origCandidateWOAt_any h hδlim hKδ hWO
        (liftVar_wellScoped hH) (liftVar_wellScoped hF)
        (liftVar_wellScoped hR) (liftVar_wellScoped hA)
        (liftVar_wellScoped hvn) (ws_varAt (d := d + 1) (k := 0) (by omega)) (hws := wc)
        A0 (pushEnv zr env) nn
        (by rw [ev_l1 hH]; exact hHeq) (by rw [ev_l1 hF]; exact hFeq)
        (by rw [ev_l1 hR]; exact hReq) (by rw [ev_l1 hA]; exact hAeq)
        (by rw [ev_l1 hvn]; exact hvneq)).mpr
        ⟨m, by rw [ev_v0], (Set.Finite.mem_toFinset _).mp hmT⟩
      have hm := (eval_impF_iff_any wc wm A0 (pushEnv zr env)).mp hmpr hcand
      have hm' := (eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hS) A0 _).mp hm
      change (EvalVar (varAt 0) _ A0 _).val ∈ (EvalVar (liftVar vS) _ A0 _).val at hm'
      rwa [ev_v0, ev_l1 hS] at hm'
  · intro hSeq zr
    have hcand_iff := eval_origCandidateWOAt_any h hδlim hKδ hWO
      (liftVar_wellScoped hH) (liftVar_wellScoped hF)
      (liftVar_wellScoped hR) (liftVar_wellScoped hA)
      (liftVar_wellScoped hvn) (ws_varAt (by omega)) (hws := wc) A0 (pushEnv zr env) nn
      (by rw [ev_l1 hH]; exact hHeq) (by rw [ev_l1 hF]; exact hFeq)
      (by rw [ev_l1 hR]; exact hReq) (by rw [ev_l1 hA]; exact hAeq)
      (by rw [ev_l1 hvn]; exact hvneq)
    rw [ev_v0] at hcand_iff
    refine (eval_c_any (impF_wellScoped wm wc) (impF_wellScoped wc wm) A0 (pushEnv zr env)).mpr ⟨?_, ?_⟩
    · rw [eval_impF_iff_any wm wc A0 (pushEnv zr env)]
      intro hm
      have hm' := (eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hS) A0 _).mp hm
      change (EvalVar (varAt 0) _ A0 _).val ∈ (EvalVar (liftVar vS) _ A0 _).val at hm'
      rw [ev_v0, ev_l1 hS, hSeq] at hm'
      rcases mem_finsetToZFSet_iff.mp hm' with ⟨m, hmT, hmEq⟩
      exact hcand_iff.mpr ⟨m, hmEq, (Set.Finite.mem_toFinset _).mp hmT⟩
    · rw [eval_impF_iff_any wc wm A0 (pushEnv zr env)]
      intro hcand
      rcases hcand_iff.mp hcand with ⟨m, hmEq, hmMem⟩
      exact (eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hS) A0 _).mpr
        (by
          change (EvalVar (varAt 0) _ A0 _).val ∈ (EvalVar (liftVar vS) _ A0 _).val
          rw [ev_v0, ev_l1 hS, hSeq]
          exact mem_finsetToZFSet_iff.mpr ⟨m, (Set.Finite.mem_toFinset _).mpr hmMem, hmEq⟩)

/-- Pure-`{∈}` step sum predicate reflecting
`vout = vnNat (OrigStepSum_With h (thetaOfWellOrder h Rset) nn)`. -/
def origStepSumWOAt (H F_cnf R A vn vout : Var) : Formula :=
  .q (.c (isCandSetWOAt (liftVar H) (liftVar F_cnf) (liftVar R) (liftVar A)
            (liftVar vn) (varAt 0))
         (finSumAt (varAt 0) (liftVar vout)))

theorem origStepSumWOAt_wellScoped {d : ℕ} {H F_cnf R A vn vout : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hvn : WellScopedVar d vn = true) (hvout : WellScopedVar d vout = true) :
    WellScoped d (origStepSumWOAt H F_cnf R A vn vout) = true :=
  ws_q (ws_c
    (isCandSetWOAt_wellScoped (liftVar_wellScoped hH) (liftVar_wellScoped hF)
      (liftVar_wellScoped hR) (liftVar_wellScoped hA) (liftVar_wellScoped hvn)
      (ws_varAt (by omega)))
    (finSumAt_wellScoped (ws_varAt (by omega)) (liftVar_wellScoped hvout)))

theorem origStepSumWOAt_len_le {d : ℕ} {H F_cnf R A vn vout : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hvn : WellScopedVar d vn = true) (hvout : WellScopedVar d vout = true) :
    (origStepSumWOAt H F_cnf R A vn vout).len ≤ 34000000 + 580000 * d := by
  unfold origStepSumWOAt
  rw [formula_len_q, formula_len_c]
  have h1 := isCandSetWOAt_len_le (d := d + 1)
    (liftVar_wellScoped hH) (liftVar_wellScoped hF)
    (liftVar_wellScoped hR) (liftVar_wellScoped hA)
    (liftVar_wellScoped hvn) (ws_varAt (k := 0) (by omega))
  have h2 := finSumAt_len_le (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hvout)
  omega

theorem eval_origStepSumWOAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {Rset : ZFSet.{0}} (hWO : IsStrictWellOrderOn Rset (gardenAmbientU h))
    {d : ℕ} {H F_cnf R A vn vout : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hvn : WellScopedVar d vn = true) (hvout : WellScopedVar d vout = true)
    {hws : WellScoped d (origStepSumWOAt H F_cnf R A vn vout) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) (nn : ℕ)
    (hHeq : (EvalVar H hH A0 env).val = inaccTowerGraph h)
    (hFeq : (EvalVar F_cnf hF A0 env).val = cnfIsoGraph)
    (hReq : (EvalVar R hR A0 env).val = Rset)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h)
    (hvneq : (EvalVar vn hvn A0 env).val = vnNat.{0} nn) :
    Eval rankMem (origStepSumWOAt H F_cnf R A vn vout) hws A0 env ↔
      (EvalVar vout hvout A0 env).val =
        vnNat.{0} (OrigStepSum_With h (thetaOfWellOrder h Rset) nn) := by
  have hωle : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hδlim
  set T := (finite_origCandidates_With h (thetaOfWellOrder h Rset) nn).toFinset
  unfold origStepSumWOAt at hws ⊢
  have wc := isCandSetWOAt_wellScoped (d := d + 1)
    (liftVar_wellScoped hH) (liftVar_wellScoped hF)
    (liftVar_wellScoped hR) (liftVar_wellScoped hA)
    (liftVar_wellScoped hvn) (ws_varAt (k := 0) (by omega))
  have wf := finSumAt_wellScoped (d := d + 1) (ws_varAt (k := 0) (by omega))
    (liftVar_wellScoped hvout)
  rw [eval_q_any (ws_c wc wf) A0 env]
  constructor
  · rintro ⟨Sr, hbd⟩
    rcases (eval_c_any wc wf A0 _).mp hbd with ⟨hcand, hsum⟩
    have hSeq := (eval_isCandSetWOAt_any h hδlim hKδ hWO
      (liftVar_wellScoped hH) (liftVar_wellScoped hF)
      (liftVar_wellScoped hR) (liftVar_wellScoped hA)
      (liftVar_wellScoped hvn) (ws_varAt (by omega)) A0 (pushEnv Sr env) nn
      (by rw [ev_l1 hH]; exact hHeq) (by rw [ev_l1 hF]; exact hFeq)
      (by rw [ev_l1 hR]; exact hReq) (by rw [ev_l1 hA]; exact hAeq)
      (by rw [ev_l1 hvn]; exact hvneq)).mp hcand
    rw [ev_v0] at hSeq
    have ho := (eval_finSumAt_finset_any hωle (ws_varAt (by omega)) (liftVar_wellScoped hvout)
      A0 (pushEnv Sr env) T (by rw [ev_v0]; exact hSeq)).mp hsum
    rw [ev_l1 hvout] at ho
    exact ho
  · intro hoVal
    let Sr : RankModel δ := ⟨finsetToZFSet T, finsetToZFSet_mem_vonNeumann hωle T⟩
    refine ⟨Sr, (eval_c_any wc wf A0 (pushEnv Sr env)).mpr ⟨?_, ?_⟩⟩
    · exact (eval_isCandSetWOAt_any h hδlim hKδ hWO
        (liftVar_wellScoped hH) (liftVar_wellScoped hF)
        (liftVar_wellScoped hR) (liftVar_wellScoped hA)
        (liftVar_wellScoped hvn) (ws_varAt (by omega)) A0 (pushEnv Sr env) nn
        (by rw [ev_l1 hH]; exact hHeq) (by rw [ev_l1 hF]; exact hFeq)
        (by rw [ev_l1 hR]; exact hReq) (by rw [ev_l1 hA]; exact hAeq)
        (by rw [ev_l1 hvn]; exact hvneq)).mpr (by rw [ev_v0])
    · exact (eval_finSumAt_finset_any hωle (ws_varAt (by omega)) (liftVar_wellScoped hvout)
        A0 (pushEnv Sr env) T (by rw [ev_v0])).mpr (by rw [ev_l1 hvout]; exact hoVal)

/-! ## Section 5: Component 4 — 10-Step Iteration (`orig10WithWOAt`) -/

/-- Pure-`{∈}` 10-step iteration of `OrigStepSum_With h (thetaOfWellOrder h Rset)` using a single
11-element sequence graph `S : 11 → ω` (instantiating `origStepSumWOAt` only ONCE). -/
def orig10WithWOAt (H F_cnf R A s0 vout : Var) : Formula :=
  exN 3 -- n10 = 2, n11 = 1, S = 0
    (.c (smallNatAt 10 (varAt 2))
      (.c (smallNatAt 11 (varAt 1))
        (.c (funcGraphAt (varAt 0) (varAt 1))
          (.c (.q (.c (zeroAt (varAt 0))
                    (graphMapsAt (varAt 1) (varAt 0) (liftBy 4 s0))))
            (.c (allF (impF (.m (varAt 0) (varAt 3))
                  (allN 3 (impF (succAt (varAt 3) (varAt 2))
                    (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
                      (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
                        (origStepSumWOAt (liftBy 7 H) (liftBy 7 F_cnf)
                          (liftBy 7 R) (liftBy 7 A) (varAt 1) (varAt 0))))))))
              (graphMapsAt (varAt 0) (varAt 2) (liftBy 3 vout)))))))

theorem orig10WithWOAt_wellScoped {d : ℕ} {H F_cnf R A s0 vout : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hs0 : WellScopedVar d s0 = true) (hvout : WellScopedVar d vout = true) :
    WellScoped d (orig10WithWOAt H F_cnf R A s0 vout) = true :=
  ws_exN (n := 3)
    (ws_c (smallNatAt_wellScoped 10 (ws_varAt (by omega)))
      (ws_c (smallNatAt_wellScoped 11 (ws_varAt (by omega)))
        (ws_c (funcGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (ws_q (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
              (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))
                (ws_liftBy (n := 4) hs0))))
            (ws_c (allF_wellScoped (impF_wellScoped
                (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
                (ws_allN (n := 3) (impF_wellScoped
                  (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
                  (impF_wellScoped
                    (graphMapsAt_wellScoped (ws_varAt (by omega))
                      (ws_varAt (by omega)) (ws_varAt (by omega)))
                    (impF_wellScoped
                      (graphMapsAt_wellScoped (ws_varAt (by omega))
                        (ws_varAt (by omega)) (ws_varAt (by omega)))
                      (origStepSumWOAt_wellScoped
                        (ws_liftBy (n := 7) hH) (ws_liftBy (n := 7) hF)
                        (ws_liftBy (n := 7) hR) (ws_liftBy (n := 7) hA)
                        (ws_varAt (by omega)) (ws_varAt (by omega)))))))))
              (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))
                (ws_liftBy (n := 3) hvout)))))))

theorem orig10WithWOAt_len_le {d : ℕ} {H F_cnf R A s0 vout : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hs0 : WellScopedVar d s0 = true) (hvout : WellScopedVar d vout = true) :
    (orig10WithWOAt H F_cnf R A s0 vout).len ≤ 40000000 + 600000 * d := by
  unfold orig10WithWOAt
  simp only [exN_len, allN_len, allF_len, impF_len, formula_len_c, formula_len_q, formula_len_m]
  have h1 := smallNatAt_len_le 10 (ws_varAt (d := d + 3) (k := 2) (by omega))
  have h2 := smallNatAt_len_le 11 (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h3 := funcGraphAt_len_le (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h4 := zeroAt_len_le (ws_varAt (d := d + 4) (k := 0) (by omega))
  have h5 := graphMapsAt_len_le (ws_varAt (d := d + 4) (k := 1) (by omega))
    (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) hs0)
  have h6 := succAt_len_le (ws_varAt (d := d + 7) (k := 3) (by omega))
    (ws_varAt (d := d + 7) (k := 2) (by omega))
  have h7 := graphMapsAt_len_le (ws_varAt (d := d + 7) (k := 4) (by omega))
    (ws_varAt (d := d + 7) (k := 3) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega))
  have h8 := graphMapsAt_len_le (ws_varAt (d := d + 7) (k := 4) (by omega))
    (ws_varAt (d := d + 7) (k := 2) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega))
  have h9 := origStepSumWOAt_len_le (d := d + 7)
    (ws_liftBy (n := 7) hH) (ws_liftBy (n := 7) hF)
    (ws_liftBy (n := 7) hR) (ws_liftBy (n := 7) hA)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h10 := graphMapsAt_len_le (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hvout)
  have ev0 := encodeVar_varAt_len 0
  have ev3 := encodeVar_varAt_len 3
  omega

private theorem orig10_seq_induction (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hωle : Ordinal.omega0 ≤ δ) (Rset : ZFSet.{0})
    (Sr : RankModel δ) (base : ℕ)
    (hfg' : IsFuncGraph Sr.val (vnNat.{0} 11))
    (hgm0' : GraphMaps Sr.val (vnNat.{0} 0) (vnNat.{0} base))
    (hstep' : ∀ (ir i1r sir si1r : RankModel δ), ir.val ∈ vnNat.{0} 10 →
      i1r.val = insert ir.val ir.val →
      GraphMaps Sr.val ir.val sir.val → GraphMaps Sr.val i1r.val si1r.val →
      ∀ nn : ℕ, sir.val = vnNat.{0} nn →
        si1r.val = vnNat.{0} (OrigStepSum_With h (thetaOfWellOrder h Rset) nn)) :
    ∀ k ≤ 10, GraphMaps Sr.val (vnNat.{0} k)
      (vnNat.{0} ((OrigStepSum_With h (thetaOfWellOrder h Rset))^[k] base)) := by
  intro k hk
  induction k with
  | zero =>
      rw [Function.iterate_zero_apply]
      exact hgm0'
  | succ k ih =>
      have hprev := ih (by omega)
      rcases hfg'.2 (vnNat.{0} (k + 1)) (vnNat_mem_vnNat_iff_loc.mpr (by omega))
        with ⟨si1, hsi1, _⟩
      let ir : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hωle k⟩
      let i1r : RankModel δ := ⟨vnNat.{0} (k + 1), vnNat_mem_vonNeumann_of_omega0_le hωle (k + 1)⟩
      let sir : RankModel δ := ⟨vnNat.{0} ((OrigStepSum_With h (thetaOfWellOrder h Rset))^[k] base),
        vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let si1r : RankModel δ := ⟨si1, mem_ambient_of_graphMaps_loc hsi1⟩
      have hsi1eq := hstep' ir i1r sir si1r (vnNat_mem_vnNat_iff_loc.mpr (by omega))
        (vnNat_succ_eq_insert k) hprev hsi1
        ((OrigStepSum_With h (thetaOfWellOrder h Rset))^[k] base) rfl
      rw [Function.iterate_succ_apply']
      rwa [← hsi1eq]

private theorem eval_orig10StepLoop_mp (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hK : kappaEps0 h < δ)
    {Rset : ZFSet.{0}} (hWO : IsStrictWellOrderOn Rset (gardenAmbientU h))
    {d : ℕ} {H F_cnf R A : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (n10r n11r Sr : RankModel δ)
    (hwStep : WellScoped (d + 3) (allF (impF (.m (varAt 0) (varAt 3))
      (allN 3 (impF (succAt (varAt 3) (varAt 2))
        (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
          (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
            (origStepSumWOAt (liftBy 7 H) (liftBy 7 F_cnf)
              (liftBy 7 R) (liftBy 7 A) (varAt 1) (varAt 0)))))))) = true)
    (hHeq : (EvalVar H hH A0 env).val = inaccTowerGraph h)
    (hFeq : (EvalVar F_cnf hF A0 env).val = cnfIsoGraph)
    (hReq : (EvalVar R hR A0 env).val = Rset)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h)
    (hn10eq : n10r.val = vnNat.{0} 10)
    (hall : Eval rankMem (allF (impF (.m (varAt 0) (varAt 3))
      (allN 3 (impF (succAt (varAt 3) (varAt 2))
        (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
          (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
            (origStepSumWOAt (liftBy 7 H) (liftBy 7 F_cnf)
              (liftBy 7 R) (liftBy 7 A) (varAt 1) (varAt 0))))))))
      hwStep A0 (pushEnv Sr (pushEnv n11r (pushEnv n10r env)))) :
    ∀ (ir i1r sir si1r : RankModel δ), ir.val ∈ vnNat.{0} 10 →
      i1r.val = insert ir.val ir.val →
      GraphMaps Sr.val ir.val sir.val → GraphMaps Sr.val i1r.val si1r.val →
      ∀ nn : ℕ, sir.val = vnNat.{0} nn →
        si1r.val = vnNat.{0} (OrigStepSum_With h (thetaOfWellOrder h Rset) nn) := by
  have hwMi := ws_m (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_varAt (d := d + 4) (k := 3) (by omega))
  have hwSc := succAt_wellScoped (ws_varAt (d := d + 7) (k := 3) (by omega))
    (ws_varAt (d := d + 7) (k := 2) (by omega))
  have hwGM1 := graphMapsAt_wellScoped (ws_varAt (d := d + 7) (k := 4) (by omega))
    (ws_varAt (d := d + 7) (k := 3) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega))
  have hwGM2 := graphMapsAt_wellScoped (ws_varAt (d := d + 7) (k := 4) (by omega))
    (ws_varAt (d := d + 7) (k := 2) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega))
  have hwSt := origStepSumWOAt_wellScoped (d := d + 7)
    (ws_liftBy (n := 7) hH) (ws_liftBy (n := 7) hF)
    (ws_liftBy (n := 7) hR) (ws_liftBy (n := 7) hA)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hwI1 := impF_wellScoped hwGM2 hwSt
  have hwI2 := impF_wellScoped hwGM1 hwI1
  have hwI3 := impF_wellScoped hwSc hwI2
  have hwA1 := allF_wellScoped hwI3
  have hwA2 := allF_wellScoped hwA1
  have hwStepBody : WellScoped (d + 4) (allN 3 (impF (succAt (varAt 3) (varAt 2))
    (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
      (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
        (origStepSumWOAt (liftBy 7 H) (liftBy 7 F_cnf)
          (liftBy 7 R) (liftBy 7 A) (varAt 1) (varAt 0)))))) = true := allF_wellScoped hwA2
  intro ir i1r sir si1r him hsc hgm1 hgm2 nn hsi
  let E3 := pushEnv Sr (pushEnv n11r (pushEnv n10r env))
  have h1 := (eval_impF_iff_any hwMi hwStepBody A0 (pushEnv ir E3)).mp
    ((eval_allF_iff_any (impF_wellScoped hwMi hwStepBody) A0 E3).mp hall ir)
    ((eval_m_any (ws_varAt (d := d + 4) (k := 0) (by omega))
      (ws_varAt (d := d + 4) (k := 3) (by omega)) A0 _).mpr
      (by
        change (EvalVar (varAt 0) _ A0 _).val ∈ (EvalVar (varAt 3) _ A0 _).val
        rw [ev_v0, ev_v3, hn10eq]; exact him))
  have h2 := (eval_allF_iff_any hwA2 A0 (pushEnv ir E3)).mp h1 i1r
  have h3 := (eval_allF_iff_any hwA1 A0 (pushEnv i1r (pushEnv ir E3))).mp h2 sir
  have h4 := (eval_allF_iff_any hwI3 A0 (pushEnv sir (pushEnv i1r (pushEnv ir E3)))).mp h3 si1r
  have h5 := (eval_impF_iff_any hwSc hwI2 A0 _).mp h4
    ((eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
      (by rw [ev_v3, ev_v2]; exact hsc))
  have h6 := (eval_impF_iff_any hwGM1 hwI1 A0 _).mp h5
    ((eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v4, ev_v3, ev_v1]; exact hgm1))
  have h7 := (eval_impF_iff_any hwGM2 hwSt A0 _).mp h6
    ((eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v4, ev_v2, ev_v0]; exact hgm2))
  have hst := (eval_origStepSumWOAt_any h hlim hK hWO
    (ws_liftBy (n := 7) hH) (ws_liftBy (n := 7) hF)
    (ws_liftBy (n := 7) hR) (ws_liftBy (n := 7) hA)
    (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ nn
    (by rw [ev_l7 hH]; exact hHeq) (by rw [ev_l7 hF]; exact hFeq)
    (by rw [ev_l7 hR]; exact hReq) (by rw [ev_l7 hA]; exact hAeq)
    (by rw [ev_v1]; exact hsi)).mp h7
  rwa [ev_v0] at hst

private theorem eval_orig10StepLoop_mpr (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hK : kappaEps0 h < δ)
    {Rset : ZFSet.{0}} (hWO : IsStrictWellOrderOn Rset (gardenAmbientU h))
    (base : ℕ) {d : ℕ} {H F_cnf R A : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (n10r n11r Sr : RankModel δ)
    (hwStep : WellScoped (d + 3) (allF (impF (.m (varAt 0) (varAt 3))
      (allN 3 (impF (succAt (varAt 3) (varAt 2))
        (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
          (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
            (origStepSumWOAt (liftBy 7 H) (liftBy 7 F_cnf)
              (liftBy 7 R) (liftBy 7 A) (varAt 1) (varAt 0)))))))) = true)
    (hHeq : (EvalVar H hH A0 env).val = inaccTowerGraph h)
    (hFeq : (EvalVar F_cnf hF A0 env).val = cnfIsoGraph)
    (hReq : (EvalVar R hR A0 env).val = Rset)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h)
    (hn10eq : n10r.val = vnNat.{0} 10)
    (hSreq : Sr.val = natSeqGraph 11
      (fun k => (OrigStepSum_With h (thetaOfWellOrder h Rset))^[k] base)) :
    Eval rankMem (allF (impF (.m (varAt 0) (varAt 3))
      (allN 3 (impF (succAt (varAt 3) (varAt 2))
        (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
          (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
            (origStepSumWOAt (liftBy 7 H) (liftBy 7 F_cnf)
              (liftBy 7 R) (liftBy 7 A) (varAt 1) (varAt 0))))))))
      hwStep A0 (pushEnv Sr (pushEnv n11r (pushEnv n10r env))) := by
  let seq : ℕ → ℕ := fun k => (OrigStepSum_With h (thetaOfWellOrder h Rset))^[k] base
  have hwMi := ws_m (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_varAt (d := d + 4) (k := 3) (by omega))
  have hwSc := succAt_wellScoped (ws_varAt (d := d + 7) (k := 3) (by omega))
    (ws_varAt (d := d + 7) (k := 2) (by omega))
  have hwGM1 := graphMapsAt_wellScoped (ws_varAt (d := d + 7) (k := 4) (by omega))
    (ws_varAt (d := d + 7) (k := 3) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega))
  have hwGM2 := graphMapsAt_wellScoped (ws_varAt (d := d + 7) (k := 4) (by omega))
    (ws_varAt (d := d + 7) (k := 2) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega))
  have hwSt := origStepSumWOAt_wellScoped (d := d + 7)
    (ws_liftBy (n := 7) hH) (ws_liftBy (n := 7) hF)
    (ws_liftBy (n := 7) hR) (ws_liftBy (n := 7) hA)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hwI1 := impF_wellScoped hwGM2 hwSt
  have hwI2 := impF_wellScoped hwGM1 hwI1
  have hwI3 := impF_wellScoped hwSc hwI2
  have hwA1 := allF_wellScoped hwI3
  have hwA2 := allF_wellScoped hwA1
  have hwStepBody : WellScoped (d + 4) (allN 3 (impF (succAt (varAt 3) (varAt 2))
    (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
      (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
        (origStepSumWOAt (liftBy 7 H) (liftBy 7 F_cnf)
          (liftBy 7 R) (liftBy 7 A) (varAt 1) (varAt 0)))))) = true := allF_wellScoped hwA2
  let E3 := pushEnv Sr (pushEnv n11r (pushEnv n10r env))
  apply (eval_allF_iff_any (impF_wellScoped hwMi hwStepBody) A0 E3).mpr; intro ir
  apply (eval_impF_iff_any hwMi hwStepBody A0 (pushEnv ir E3)).mpr; intro him
  have him' := (eval_m_any (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_varAt (d := d + 4) (k := 3) (by omega)) A0 _).mp him
  change (EvalVar (varAt 0) _ A0 _).val ∈ (EvalVar (varAt 3) _ A0 _).val at him'
  rw [ev_v0, ev_v3, hn10eq] at him'
  rcases mem_vnNat_iff.mp him' with ⟨k, hk, hkEq⟩
  apply (eval_allF_iff_any hwA2 A0 (pushEnv ir E3)).mpr; intro i1r
  apply (eval_allF_iff_any hwA1 A0 (pushEnv i1r (pushEnv ir E3))).mpr; intro sir
  apply (eval_allF_iff_any hwI3 A0 (pushEnv sir (pushEnv i1r (pushEnv ir E3)))).mpr; intro si1r
  apply (eval_impF_iff_any hwSc hwI2 A0 _).mpr; intro hsc
  apply (eval_impF_iff_any hwGM1 hwI1 A0 _).mpr; intro hgm1
  apply (eval_impF_iff_any hwGM2 hwSt A0 _).mpr; intro hgm2
  have hk1Eq : i1r.val = vnNat.{0} (k + 1) := by
    have hs := (eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hsc
    rw [ev_v3, ev_v2, hkEq, ← vnNat_succ_eq_insert k] at hs; exact hs
  have hskEq : sir.val = vnNat.{0} (seq k) := by
    rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) A0 _, ev_v4, ev_v3, ev_v1, hSreq, hkEq] at hgm1
    exact (graphMaps_natSeqGraph_vnNat_iff (n := 11) (i := k) (f := seq) (by omega)).mp hgm1
  have hsk1Eq : si1r.val = vnNat.{0} (seq (k + 1)) := by
    rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) A0 _, ev_v4, ev_v2, ev_v0, hSreq, hk1Eq] at hgm2
    exact (graphMaps_natSeqGraph_vnNat_iff (n := 11) (i := k + 1) (f := seq) (by omega)).mp hgm2
  exact (eval_origStepSumWOAt_any h hlim hK hWO
    (ws_liftBy (n := 7) hH) (ws_liftBy (n := 7) hF)
    (ws_liftBy (n := 7) hR) (ws_liftBy (n := 7) hA)
    (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (seq k)
    (by rw [ev_l7 hH]; exact hHeq) (by rw [ev_l7 hF]; exact hFeq)
    (by rw [ev_l7 hR]; exact hReq) (by rw [ev_l7 hA]; exact hAeq)
    (by rw [ev_v1, hskEq])).mpr
    (by rw [ev_v0, hsk1Eq]; simp only [seq, Function.iterate_succ_apply'])

theorem eval_orig10WithWOAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hK : kappaEps0 h < δ)
    {Rset : ZFSet.{0}} (hWO : IsStrictWellOrderOn Rset (gardenAmbientU h))
    (base : ℕ) {d : ℕ} {H F_cnf R A s0 vout : Var}
    (hH : WellScopedVar d H = true) (hF : WellScopedVar d F_cnf = true)
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hs0 : WellScopedVar d s0 = true) (hvout : WellScopedVar d vout = true)
    {hws : WellScoped d (orig10WithWOAt H F_cnf R A s0 vout) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hHeq : (EvalVar H hH A0 env).val = inaccTowerGraph h)
    (hFeq : (EvalVar F_cnf hF A0 env).val = cnfIsoGraph)
    (hReq : (EvalVar R hR A0 env).val = Rset)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h)
    (hs0eq : (EvalVar s0 hs0 A0 env).val = vnNat.{0} base) :
    Eval rankMem (orig10WithWOAt H F_cnf R A s0 vout) hws A0 env ↔
      (EvalVar vout hvout A0 env).val =
        vnNat.{0} ((OrigStepSum_With h (thetaOfWellOrder h Rset))^[10] base) := by
  have hωle : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hlim
  unfold orig10WithWOAt at hws ⊢
  have hwN10 := smallNatAt_wellScoped 10 (ws_varAt (d := d + 3) (k := 2) (by omega))
  have hwN11 := smallNatAt_wellScoped 11 (ws_varAt (d := d + 3) (k := 1) (by omega))
  have hwFG := funcGraphAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
  have hwZ0 := zeroAt_wellScoped (ws_varAt (d := d + 4) (k := 0) (by omega))
  have hwGM0 := graphMapsAt_wellScoped (ws_varAt (d := d + 4) (k := 1) (by omega))
    (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) hs0)
  have hwBase := ws_q (ws_c hwZ0 hwGM0)
  have hwMi := ws_m (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_varAt (d := d + 4) (k := 3) (by omega))
  have hwSc := succAt_wellScoped (ws_varAt (d := d + 7) (k := 3) (by omega))
    (ws_varAt (d := d + 7) (k := 2) (by omega))
  have hwGM1 := graphMapsAt_wellScoped (ws_varAt (d := d + 7) (k := 4) (by omega))
    (ws_varAt (d := d + 7) (k := 3) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega))
  have hwGM2 := graphMapsAt_wellScoped (ws_varAt (d := d + 7) (k := 4) (by omega))
    (ws_varAt (d := d + 7) (k := 2) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega))
  have hwSt := origStepSumWOAt_wellScoped (d := d + 7)
    (ws_liftBy (n := 7) hH) (ws_liftBy (n := 7) hF)
    (ws_liftBy (n := 7) hR) (ws_liftBy (n := 7) hA)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hwStepBody : WellScoped (d + 4) (allN 3 (impF (succAt (varAt 3) (varAt 2))
    (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
      (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
        (origStepSumWOAt (liftBy 7 H) (liftBy 7 F_cnf)
          (liftBy 7 R) (liftBy 7 A) (varAt 1) (varAt 0)))))) = true :=
    ws_allN (n := 3) (impF_wellScoped hwSc (impF_wellScoped hwGM1 (impF_wellScoped hwGM2 hwSt)))
  have hwStep := allF_wellScoped (impF_wellScoped hwMi hwStepBody)
  have hwOut := graphMapsAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hvout)
  have hwBody := ws_c hwN10 (ws_c hwN11 (ws_c hwFG (ws_c hwBase (ws_c hwStep hwOut))))
  rw [eval_exN3_any hwBody A0 env]
  constructor
  · rintro ⟨n10r, n11r, Sr, hbd⟩
    rcases (eval_c_any hwN10 (ws_c hwN11 (ws_c hwFG (ws_c hwBase (ws_c hwStep hwOut)))) A0 _).mp hbd
      with ⟨hn10, hr1⟩
    rcases (eval_c_any hwN11 (ws_c hwFG (ws_c hwBase (ws_c hwStep hwOut))) A0 _).mp hr1
      with ⟨hn11, hr2⟩
    rcases (eval_c_any hwFG (ws_c hwBase (ws_c hwStep hwOut)) A0 _).mp hr2
      with ⟨hfg, hr3⟩
    rcases (eval_c_any hwBase (ws_c hwStep hwOut) A0 _).mp hr3
      with ⟨hbase, hr4⟩
    rcases (eval_c_any hwStep hwOut A0 _).mp hr4
      with ⟨hstep, hgmOut⟩
    have hn10eq := (eval_smallNatAt_rankMem_iff hωle 10 (ws_varAt (by omega)) A0 _).mp hn10
    rw [ev_v2] at hn10eq
    have hn11eq := (eval_smallNatAt_rankMem_iff hωle 11 (ws_varAt (by omega)) A0 _).mp hn11
    rw [ev_v1] at hn11eq
    have hfg' := (eval_funcGraphAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hfg
    rw [ev_v0, ev_v1, hn11eq] at hfg'
    rcases (eval_q_any (ws_c hwZ0 hwGM0) A0 _).mp hbase with ⟨z0r, hb0⟩
    rcases (eval_c_any hwZ0 hwGM0 A0 _).mp hb0 with ⟨hz0, hgm0⟩
    rw [eval_zeroAt_any (ws_varAt (by omega)), ev_v0] at hz0
    have hgm0' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_liftBy (n := 4) hs0) A0 _).mp hgm0
    rw [ev_v1, ev_v0, ev_l4 hs0, hz0, hs0eq, ← vnNat_zero] at hgm0'
    have hstep' := eval_orig10StepLoop_mp h hlim hK hWO hH hF hR hA A0 env
      n10r n11r Sr hwStep hHeq hFeq hReq hAeq hn10eq hstep
    have h10 := orig10_seq_induction h hωle Rset Sr base hfg' hgm0' hstep' 10 le_rfl
    have hgmOut' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_liftBy (n := 3) hvout) A0 _).mp hgmOut
    rw [ev_v0, ev_v2, ev_l3 hvout, hn10eq] at hgmOut'
    rcases hfg'.2 (vnNat.{0} 10) (vnNat_mem_vnNat_iff_loc.mpr (by omega)) with ⟨w, _, huniq⟩
    exact (huniq _ hgmOut').trans (huniq _ h10).symm
  · intro hvoutEq
    let seq : ℕ → ℕ := fun k => (OrigStepSum_With h (thetaOfWellOrder h Rset))^[k] base
    let n10r : RankModel δ := ⟨vnNat.{0} 10, vnNat_mem_vonNeumann_of_omega0_le hωle 10⟩
    let n11r : RankModel δ := ⟨vnNat.{0} 11, vnNat_mem_vonNeumann_of_omega0_le hωle 11⟩
    let Sr : RankModel δ := ⟨natSeqGraph 11 seq, natSeqGraph_mem_vonNeumann hωle 11 seq⟩
    refine ⟨n10r, n11r, Sr, ?_⟩
    refine (eval_c_any hwN10 (ws_c hwN11 (ws_c hwFG (ws_c hwBase (ws_c hwStep hwOut)))) A0 _).mpr
      ⟨(eval_smallNatAt_rankMem_iff hωle 10 (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v2]), ?_⟩
    refine (eval_c_any hwN11 (ws_c hwFG (ws_c hwBase (ws_c hwStep hwOut))) A0 _).mpr
      ⟨(eval_smallNatAt_rankMem_iff hωle 11 (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v1]), ?_⟩
    refine (eval_c_any hwFG (ws_c hwBase (ws_c hwStep hwOut)) A0 _).mpr
      ⟨(eval_funcGraphAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
        (by rw [ev_v0, ev_v1]; exact isFuncGraph_natSeqGraph 11 seq), ?_⟩
    refine (eval_c_any hwBase (ws_c hwStep hwOut) A0 _).mpr ⟨?_, ?_⟩
    · refine (eval_q_any (ws_c hwZ0 hwGM0) A0 _).mpr ?_
      let z0r : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωle 0⟩
      refine ⟨z0r, (eval_c_any hwZ0 hwGM0 A0 _).mpr
        ⟨(eval_zeroAt_any (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v0]; exact vnNat_zero),
         (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega))
           (ws_liftBy (n := 4) hs0) A0 _).mpr (by
             rw [ev_v1, ev_v0, ev_l4 hs0, hs0eq]
             exact (graphMaps_natSeqGraph_vnNat_iff (n := 11) (i := 0) (f := seq) (by omega)).mpr
               (by change vnNat.{0} base = vnNat.{0} ((OrigStepSum_With h (thetaOfWellOrder h Rset))^[0] base)
                   rw [Function.iterate_zero_apply]))⟩⟩
    · refine (eval_c_any hwStep hwOut A0 _).mpr
        ⟨eval_orig10StepLoop_mpr h hlim hK hWO base hH hF hR hA A0 env
          n10r n11r Sr hwStep hHeq hFeq hReq hAeq rfl rfl, ?_⟩
      exact (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 3) hvout) A0 _).mpr (by
          rw [ev_v0, ev_v2, ev_l3 hvout, hvoutEq]
          exact (graphMaps_natSeqGraph_vnNat_iff (n := 11) (i := 10) (f := seq) (by omega)).mpr rfl)

/-! ## Section 6: Component 5 — Closed Naming Formula `origLngnWOInfFormula` (Theorem E) -/

/-- Closed parameter-free pure-`{∈}` formula naming `OrigLNGN_WOInf h` in every limit rank model
`V_δ` with `kappaEps0 h < δ`.
Shared ambient variables under `exN 7`:
`ve=6, vF_cnf=5, ve1=4, vH=3, vK=2, vA=1, vs0=0`. -/
def origLngnWOInfFormula : Formula :=
  exN 7
    (.c (isCNFIsoAt (varAt 5) (varAt 6))
      (.c (succAt (varAt 6) (varAt 4))
        (.c (isInaccTowerGraphAt (varAt 3) (varAt 4))
          (.c (graphMapsAt (varAt 3) (varAt 6) (varAt 2))
            (.c (isVonNeumannAt (varAt 2) (varAt 1))
              (.c (hyper10At (varAt 0))
                (.c (isFiniteOrdAt .x)
                  (.c (.q (.c (isStrictWellOrderOnAt (varAt 0) (varAt 2))
                            (orig10WithWOAt (varAt 4) (varAt 6) (varAt 0)
                              (varAt 2) (varAt 1) .x)))
                    (allN 2 (impF (isStrictWellOrderOnAt (varAt 1) (varAt 3))
                      (impF (orig10WithWOAt (varAt 5) (varAt 7) (varAt 1)
                               (varAt 3) (varAt 2) (varAt 0))
                        (.n (.m (varAt 0) .x)))))))))))))

/-- `origLngnWOInfFormula` is closed at binding depth `0` (only free variable `.x`). -/
theorem origLngnWOInfFormula_valid : WellScoped 0 origLngnWOInfFormula = true := by
  unfold origLngnWOInfFormula
  exact ws_exN (n := 7)
    (ws_c (isCNFIsoAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (isInaccTowerGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (graphMapsAt_wellScoped (ws_varAt (by omega))
              (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (isVonNeumannAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (hyper10At_wellScoped (ws_varAt (by omega)))
                (ws_c (isFiniteOrdAt_wellScoped (ws_x 7))
                  (ws_c (ws_q (ws_c
                      (isStrictWellOrderOnAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
                      (orig10WithWOAt_wellScoped
                        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_x 8))))
                    (ws_allN (n := 2) (impF_wellScoped
                      (isStrictWellOrderOnAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
                      (impF_wellScoped
                        (orig10WithWOAt_wellScoped
                          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                        (ws_n (ws_m (ws_varAt (by omega)) (ws_x 9))))))))))))))

/-- Explicit symbol-length upper bound `origLngnWOInfFormula.len ≤ 96000000`. -/
theorem origLngnWOInfFormula_len_le : origLngnWOInfFormula.len ≤ 96000000 := by
  unfold origLngnWOInfFormula
  simp only [exN_len, allN_len, impF_len, formula_len_c, formula_len_q, formula_len_n, formula_len_m]
  have h1 := isCNFIsoAt_len_le (ws_varAt (d := 7) (k := 5) (by omega))
    (ws_varAt (d := 7) (k := 6) (by omega))
  have h2 := succAt_len_le (ws_varAt (d := 7) (k := 6) (by omega))
    (ws_varAt (d := 7) (k := 4) (by omega))
  have h3 := isInaccTowerGraphAt_len_le (ws_varAt (d := 7) (k := 3) (by omega))
    (ws_varAt (d := 7) (k := 4) (by omega))
  have h4 := graphMapsAt_len_le (ws_varAt (d := 7) (k := 3) (by omega))
    (ws_varAt (d := 7) (k := 6) (by omega)) (ws_varAt (d := 7) (k := 2) (by omega))
  have h5 := isVonNeumannAt_len_le (ws_varAt (d := 7) (k := 2) (by omega))
    (ws_varAt (d := 7) (k := 1) (by omega))
  have h6 := hyper10At_len_le (ws_varAt (d := 7) (k := 0) (by omega))
  have h7 := isFiniteOrdAt_len_le (ws_x 7)
  have h8 := isStrictWellOrderOnAt_len_le (ws_varAt (d := 8) (k := 0) (by omega))
    (ws_varAt (d := 8) (k := 2) (by omega))
  have h9 := orig10WithWOAt_len_le (d := 8)
    (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 0) (by omega))
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_x 8)
  have h10 := isStrictWellOrderOnAt_len_le (ws_varAt (d := 9) (k := 1) (by omega))
    (ws_varAt (d := 9) (k := 3) (by omega))
  have h11 := orig10WithWOAt_len_le (d := 9)
    (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 1) (by omega))
    (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have ev0 := encodeVar_varAt_len 0
  have hxlen : (encodeVar .x).length = 1 := rfl
  omega

/-- `origLngnWOInfFormula` fits far inside the googol symbol budget `10^100`. -/
theorem origLngnWOInfFormula_len_lt : origLngnWOInfFormula.len < googol := by
  have h1 := origLngnWOInfFormula_len_le
  have h2 : 96000000 < 10 ^ 8 := by norm_num
  have h3 : 10 ^ 8 ≤ googol := Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 8 ≤ 100)
  omega

private theorem eval_origLngnWOInfFormula_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hK : kappaEps0 h < δ)
    (vx : RankModel δ) (hws : WellScoped 0 origLngnWOInfFormula = true) :
    Eval rankMem origLngnWOInfFormula hws vx Fin.elim0 ↔
      vx.val = vnNat.{0} (OrigLNGN_WOInf h) := by
  have hepsδ : eps0 < δ := lt_trans (eps0_lt_kappaEps0 h) hK
  have hωle : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hlim
  unfold origLngnWOInfFormula at hws ⊢
  have hwIso := isCNFIsoAt_wellScoped (ws_varAt (d := 7) (k := 5) (by omega))
    (ws_varAt (d := 7) (k := 6) (by omega))
  have hwSc := succAt_wellScoped (ws_varAt (d := 7) (k := 6) (by omega))
    (ws_varAt (d := 7) (k := 4) (by omega))
  have hwTow := isInaccTowerGraphAt_wellScoped (ws_varAt (d := 7) (k := 3) (by omega))
    (ws_varAt (d := 7) (k := 4) (by omega))
  have hwGM := graphMapsAt_wellScoped (ws_varAt (d := 7) (k := 3) (by omega))
    (ws_varAt (d := 7) (k := 6) (by omega)) (ws_varAt (d := 7) (k := 2) (by omega))
  have hwVN := isVonNeumannAt_wellScoped (ws_varAt (d := 7) (k := 2) (by omega))
    (ws_varAt (d := 7) (k := 1) (by omega))
  have hwH10 := hyper10At_wellScoped (ws_varAt (d := 7) (k := 0) (by omega))
  have hwFin := isFiniteOrdAt_wellScoped (ws_x 7)
  have hwWO1 := isStrictWellOrderOnAt_wellScoped (ws_varAt (d := 8) (k := 0) (by omega))
    (ws_varAt (d := 8) (k := 2) (by omega))
  have hw101 := orig10WithWOAt_wellScoped (d := 8)
    (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 0) (by omega))
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_x 8)
  have hwEx := ws_q (ws_c hwWO1 hw101)
  have hwWO2 := isStrictWellOrderOnAt_wellScoped (ws_varAt (d := 9) (k := 1) (by omega))
    (ws_varAt (d := 9) (k := 3) (by omega))
  have hw102 := orig10WithWOAt_wellScoped (d := 9)
    (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 1) (by omega))
    (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have hwNmem := ws_n (ws_m (ws_varAt (d := 9) (k := 0) (by omega)) (ws_x 9))
  have hwAll := ws_allN (n := 2) (impF_wellScoped hwWO2 (impF_wellScoped hw102 hwNmem))
  have hwInner := ws_c hwIso (ws_c hwSc (ws_c hwTow (ws_c hwGM
    (ws_c hwVN (ws_c hwH10 (ws_c hwFin (ws_c hwEx hwAll)))))))
  rw [eval_exN7_any hwInner (h := hws) vx Fin.elim0]
  constructor
  · rintro ⟨er, Fr, e1r, Hr, Kr, Ar, s0r, hbd⟩
    rcases (eval_c_any hwIso (ws_c hwSc (ws_c hwTow (ws_c hwGM
      (ws_c hwVN (ws_c hwH10 (ws_c hwFin (ws_c hwEx hwAll))))))) vx _).mp hbd with ⟨hiso, hbd⟩
    rcases (eval_c_any hwSc (ws_c hwTow (ws_c hwGM
      (ws_c hwVN (ws_c hwH10 (ws_c hwFin (ws_c hwEx hwAll)))))) vx _).mp hbd with ⟨hsc, hbd⟩
    rcases (eval_c_any hwTow (ws_c hwGM
      (ws_c hwVN (ws_c hwH10 (ws_c hwFin (ws_c hwEx hwAll))))) vx _).mp hbd with ⟨htow, hbd⟩
    rcases (eval_c_any hwGM
      (ws_c hwVN (ws_c hwH10 (ws_c hwFin (ws_c hwEx hwAll)))) vx _).mp hbd with ⟨hgm, hbd⟩
    rcases (eval_c_any hwVN (ws_c hwH10 (ws_c hwFin (ws_c hwEx hwAll))) vx _).mp hbd
      with ⟨hvn, hbd⟩
    rcases (eval_c_any hwH10 (ws_c hwFin (ws_c hwEx hwAll)) vx _).mp hbd with ⟨hh10, hbd⟩
    rcases (eval_c_any hwFin (ws_c hwEx hwAll) vx _).mp hbd with ⟨hfin, hbd⟩
    rcases (eval_c_any hwEx hwAll vx _).mp hbd with ⟨hex, hall⟩
    rcases (eval_isCNFIsoAt_any hlim hepsδ (ws_varAt (by omega)) (ws_varAt (by omega)) vx _).mp hiso
      with ⟨heeq, hFeq⟩
    rw [ev_v6] at heeq; rw [ev_v5] at hFeq
    have he1eq : e1r.val = (eps0 + 1).toZFSet := by
      have hs := (eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) vx _).mp hsc
      rw [ev_v6, ev_v4, heeq, ← toZFSet_add_one_eq_insert_loc] at hs
      exact hs
    have hHeq := (eval_isInaccTowerGraphAt_any h hlim hK
      (ws_varAt (by omega)) (ws_varAt (by omega)) vx _ (by rw [ev_v4]; exact he1eq)).mp htow
    rw [ev_v3] at hHeq
    have hgm' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_varAt (by omega)) vx _).mp hgm
    rw [ev_v3, ev_v6, ev_v2, hHeq, heeq] at hgm'
    have hKeq : Kr.val = (kappaEps0 h).toZFSet := by
      rcases (graphMaps_inaccTowerGraph_iff h).mp hgm' with ⟨γ, _, hγeq, hKval⟩
      have hgeps : γ = eps0 := toZFSet_inj_loc hγeq.symm
      subst hgeps
      rwa [inaccOrd_eps0_eq_kappaEps0] at hKval
    have hAeq : Ar.val = gardenAmbientU h := by
      have h1 := (eval_isVonNeumannAt_any (ordinal_add_four_le_of_lt_limit_loc hlim hK)
        (ws_varAt (by omega)) (ws_varAt (by omega)) vx _ (by rw [ev_v2]; exact hKeq)).mp hvn
      rwa [ev_v1] at h1
    have hs0eq := (eval_hyper10At_rankMem_iff hωle (ws_varAt (by omega)) vx _).mp hh10
    rw [ev_v0] at hs0eq
    rcases (eval_isFiniteOrdAt_any (ws_x 7) vx _).mp hfin with ⟨m, hmEq⟩
    rw [ev_x] at hmEq
    rcases (eval_q_any (ws_c hwWO1 hw101) vx _).mp hex with ⟨Rr, hRbd⟩
    rcases (eval_c_any hwWO1 hw101 vx _).mp hRbd with ⟨hWO1, h101⟩
    have hWOset := (eval_isStrictWellOrderOnAt_any (ws_varAt (by omega))
      (ws_varAt (by omega)) vx _).mp hWO1
    rw [ev_v0, ev_v2, hAeq] at hWOset
    have hmeq := (eval_orig10WithWOAt_any h hlim hK hWOset hyper10
      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_x 8) vx _
      (by rw [ev_v4]; exact hHeq) (by rw [ev_v6]; exact hFeq) (by rw [ev_v0])
      (by rw [ev_v2]; exact hAeq) (by rw [ev_v1]; exact hs0eq)).mp h101
    rw [ev_x, hmEq] at hmeq
    have hm_eq_wo : m = OrigLNGN_With h (thetaOfWellOrder h Rr.val) := vnNat_injective hmeq
    have hge : OrigLNGN_WOInf h ≤ m := by
      rw [hm_eq_wo]
      exact origLNGN_WOInf_le_of_wo h hWOset
    have hle : m ≤ OrigLNGN_WOInf h := by
      rcases exists_wo_realizing_origLNGN_WOInf h with ⟨Rmin, hWOmin, hvalmin⟩
      let R'r : RankModel δ := ⟨Rmin, isStrictWellOrderOn_mem_ambient h hlim hK hWOmin⟩
      let vyr : RankModel δ := ⟨vnNat.{0} (OrigLNGN_WOInf h),
        vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      have s1 := (eval_impF_iff_any hwWO2 (impF_wellScoped hw102 hwNmem) vx _).mp
        ((eval_allN2_any (impF_wellScoped hwWO2 (impF_wellScoped hw102 hwNmem)) vx _).mp hall R'r vyr)
        ((eval_isStrictWellOrderOnAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) vx _).mpr
          (by rw [ev_v1, ev_v3, hAeq]; exact hWOmin))
      have s2 := (eval_impF_iff_any hw102 hwNmem vx _).mp s1
        ((eval_orig10WithWOAt_any h hlim hK hWOmin hyper10
          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) vx _
          (by rw [ev_v5]; exact hHeq) (by rw [ev_v7]; exact hFeq) (by rw [ev_v1])
          (by rw [ev_v3]; exact hAeq) (by rw [ev_v2]; exact hs0eq)).mpr
          (by rw [ev_v0]; exact congrArg vnNat.{0} hvalmin.symm))
      have hnmem := (eval_n_any (ws_m (ws_varAt (d := 9) (k := 0) (by omega)) (ws_x 9)) vx _).mp s2
      by_contra hlt
      exact hnmem ((eval_m_any (ws_varAt (d := 9) (k := 0) (by omega)) (ws_x 9) vx _).mpr
        (by
          change (EvalVar (varAt 0) _ vx _).val ∈ (EvalVar .x _ vx _).val
          rw [ev_v0, ev_x, hmEq, vnNat_mem_vnNat_iff_loc]
          exact lt_of_not_ge hlt))
    rw [hmEq, le_antisymm hle hge]
  · intro hvx
    let er : RankModel δ := ⟨eps0.toZFSet, eps0_toZFSet_mem_ambient hepsδ⟩
    let Fr : RankModel δ := ⟨cnfIsoGraph, cnfIsoGraph_mem_ambient hlim hepsδ⟩
    let e1r : RankModel δ := ⟨(eps0 + 1).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet, ← Order.succ_eq_add_one]
      exact hlim.succ_lt hepsδ⟩
    let Hr : RankModel δ := ⟨inaccTowerGraph h, inaccTowerGraph_mem_ambient h hlim hK⟩
    let Kr : RankModel δ := ⟨(kappaEps0 h).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact hK⟩
    let Ar : RankModel δ := ⟨gardenAmbientU h, gardenAmbientU_mem_ambient h hK⟩
    let s0r : RankModel δ := ⟨vnNat.{0} hyper10, vnNat_mem_vonNeumann_of_omega0_le hωle hyper10⟩
    refine ⟨er, Fr, e1r, Hr, Kr, Ar, s0r, ?_⟩
    have c7 := ws_c hwEx hwAll
    have c6 := ws_c hwFin c7
    have c5 := ws_c hwH10 c6
    have c4 := ws_c hwVN c5
    have c3 := ws_c hwGM c4
    have c2 := ws_c hwTow c3
    have c1 := ws_c hwSc c2
    refine (eval_c_any hwIso c1 vx _).mpr
      ⟨(eval_isCNFIsoAt_any hlim hepsδ (ws_varAt (by omega)) (ws_varAt (by omega)) vx _).mpr
        ⟨by rw [ev_v6], by rw [ev_v5]⟩, ?_⟩
    refine (eval_c_any hwSc c2 vx _).mpr
      ⟨(eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) vx _).mpr
        (by rw [ev_v6, ev_v4]; exact toZFSet_add_one_eq_insert_loc eps0), ?_⟩
    refine (eval_c_any hwTow c3 vx _).mpr
      ⟨(eval_isInaccTowerGraphAt_any h hlim hK
        (ws_varAt (by omega)) (ws_varAt (by omega)) vx _ (by rw [ev_v4])).mpr (by rw [ev_v3]), ?_⟩
    refine (eval_c_any hwGM c4 vx _).mpr
      ⟨(eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
        (ws_varAt (by omega)) (ws_varAt (by omega)) vx _).mpr
        (by
          rw [ev_v3, ev_v6, ev_v2]
          exact (graphMaps_inaccTowerGraph_iff h).mpr
            ⟨eps0, le_rfl, rfl, by rw [inaccOrd_eps0_eq_kappaEps0]⟩), ?_⟩
    refine (eval_c_any hwVN c5 vx _).mpr
      ⟨(eval_isVonNeumannAt_any (ordinal_add_four_le_of_lt_limit_loc hlim hK)
        (ws_varAt (by omega)) (ws_varAt (by omega)) vx _ (by rw [ev_v2])).mpr (by rw [ev_v1]; rfl), ?_⟩
    refine (eval_c_any hwH10 c6 vx _).mpr
      ⟨(eval_hyper10At_rankMem_iff hωle (ws_varAt (by omega)) vx _).mpr (by rw [ev_v0]), ?_⟩
    refine (eval_c_any hwFin c7 vx _).mpr
      ⟨(eval_isFiniteOrdAt_any (ws_x 7) vx _).mpr ⟨OrigLNGN_WOInf h, by rw [ev_x]; exact hvx⟩, ?_⟩
    refine (eval_c_any hwEx hwAll vx _).mpr ⟨?_, ?_⟩
    · rcases exists_wo_realizing_origLNGN_WOInf h with ⟨Rmin, hWOmin, hvalmin⟩
      let Rr : RankModel δ := ⟨Rmin, isStrictWellOrderOn_mem_ambient h hlim hK hWOmin⟩
      refine (eval_q_any (ws_c hwWO1 hw101) vx _).mpr ⟨Rr,
        (eval_c_any hwWO1 hw101 vx _).mpr
          ⟨(eval_isStrictWellOrderOnAt_any (ws_varAt (by omega))
              (ws_varAt (by omega)) vx _).mpr (by rw [ev_v0, ev_v2]; exact hWOmin),
           (eval_orig10WithWOAt_any h hlim hK hWOmin hyper10
              (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
              (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_x 8) vx _
              (by rw [ev_v4]) (by rw [ev_v6]) (by rw [ev_v0]) (by rw [ev_v2]) (by rw [ev_v1])).mpr
              (by rw [ev_x, hvx]; exact congrArg vnNat.{0} hvalmin.symm)⟩⟩
    · refine (eval_allN2_any (impF_wellScoped hwWO2 (impF_wellScoped hw102 hwNmem)) vx _).mpr ?_
      intro R'r vyr
      refine (eval_impF_iff_any hwWO2 (impF_wellScoped hw102 hwNmem) vx _).mpr ?_
      intro hWO'
      refine (eval_impF_iff_any hw102 hwNmem vx _).mpr ?_
      intro h10'
      have hWOset' := (eval_isStrictWellOrderOnAt_any (ws_varAt (by omega))
        (ws_varAt (by omega)) vx _).mp hWO'
      rw [ev_v1, ev_v3] at hWOset'
      have hyeq := (eval_orig10WithWOAt_any h hlim hK hWOset' hyper10
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) vx _
        (by rw [ev_v5]) (by rw [ev_v7]) (by rw [ev_v1]) (by rw [ev_v3]) (by rw [ev_v2])).mp h10'
      rw [ev_v0] at hyeq
      refine (eval_n_any (ws_m (ws_varAt (by omega)) (ws_x 9)) vx _).mpr ?_
      intro hmem
      have hmem' := (eval_m_any (ws_varAt (d := 9) (k := 0) (by omega)) (ws_x 9) vx _).mp hmem
      change (EvalVar (varAt 0) _ vx _).val ∈ (EvalVar .x _ vx _).val at hmem'
      rw [ev_v0, ev_x, hyeq, hvx, vnNat_mem_vnNat_iff_loc] at hmem'
      exact not_lt_of_ge (origLNGN_WOInf_le_of_wo h hWOset') hmem'

/-- **Theorem E (`LEVEL4_SPEC §3`)**: The closed, parameter-free pure-`{∈}` formula
`origLngnWOInfFormula` names `OrigLNGN_WOInf h` in every limit rank model `V_δ`
with `kappaEps0 h < δ`. -/
theorem origLngnWOInfFormula_names (h : ∃ κ : Ordinal.{0}, TI κ)
    (δ : Ordinal.{0}) (hlim : Order.IsSuccLimit δ) (hK : kappaEps0 h < δ) :
    Name δ (Ordinal.omega0_le_of_isSuccLimit hlim) origLngnWOInfFormula (OrigLNGN_WOInf h) :=
  ⟨origLngnWOInfFormula_valid,
    fun vx => eval_origLngnWOInfFormula_any h hlim hK vx origLngnWOInfFormula_valid⟩

/-! ## Section 7: Flagship Domination Theorems (Theorems F & G + Corollaries) -/

/-- `OrigLNGN_WOInf h` is strictly dominated by `K_0(googol)`, `ketherMirrorNumber h`,
and `ketherNumber h`. -/
theorem origLngnWOInf_concrete_domination (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigLNGN_WOInf h <
      min (KetherHier h 0 googol) (min (ketherMirrorNumber h) (ketherNumber h)) :=
  garden_uniform_domination_bridge (le_of_lt origLngnWOInfFormula_len_lt)
    origLngnWOInfFormula_names h

/-- **Theorem F (`LEVEL4_SPEC §3`)**: Simultaneous concrete domination of both
`FOU10_NoTheta h` and `OrigLNGN_WOInf h` strictly below `K_0(googol)`,
`ketherMirrorNumber h`, and `ketherNumber h`. -/
theorem garden_concrete_simultaneous_domination (h : ∃ κ : Ordinal.{0}, TI κ) :
    max (FOU10_NoTheta h) (OrigLNGN_WOInf h) <
      min (KetherHier h 0 googol) (min (ketherMirrorNumber h) (ketherNumber h)) :=
  max_lt (fou10_noTheta_concrete_domination h) (origLngnWOInf_concrete_domination h)

/-- Transitivity corollary via Theorem D: `OrigLNGN_Inf h` is strictly dominated by Kether. -/
theorem origLngnInf_concrete_domination (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigLNGN_Inf h <
      min (KetherHier h 0 googol) (min (ketherMirrorNumber h) (ketherNumber h)) :=
  lt_of_le_of_lt (garden_five_term_chain h).2.2.1 (origLngnWOInf_concrete_domination h)

/-- Transitivity corollary via Theorem D: `OrigLNGN_Valid h` is strictly dominated by Kether. -/
theorem origLngnValid_concrete_domination (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigLNGN_Valid h <
      min (KetherHier h 0 googol) (min (ketherMirrorNumber h) (ketherNumber h)) :=
  lt_of_le_of_lt (garden_five_term_chain h).2.1 (origLngnInf_concrete_domination h)

/-- Transitivity corollary via Theorem D: `GardenCanonical h` is strictly dominated by Kether. -/
theorem gardenCanonical_concrete_domination (h : ∃ κ : Ordinal.{0}, TI κ) :
    GardenCanonical h <
      min (KetherHier h 0 googol) (min (ketherMirrorNumber h) (ketherNumber h)) :=
  lt_of_le_of_lt (garden_five_term_chain h).1 (origLngnValid_concrete_domination h)

/-- **Theorem G1 (`LEVEL4_SPEC §3`)**: There exists a strict well-order `R` on
`gardenAmbientU h = V_K` whose coherent 10-step LNGN value is strictly dominated by Kether. -/
theorem exists_wo_model_dominated_by_kether (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∃ R : ZFSet.{0}, IsStrictWellOrderOn R (gardenAmbientU h) ∧
      OrigLNGN_With h (thetaOfWellOrder h R) <
        min (KetherHier h 0 googol) (min (ketherMirrorNumber h) (ketherNumber h)) := by
  rcases exists_wo_realizing_origLNGN_WOInf h with ⟨R, hR, hval⟩
  exact ⟨R, hR, by rw [hval]; exact origLngnWOInf_concrete_domination h⟩

/-- **Theorem G2 (`LEVEL4_SPEC §3`)**: There exists a valid `Henkin₁` family `Θ_fam`
whose 10-step LNGN value is strictly dominated by Kether. -/
theorem exists_henkin1_model_dominated_by_kether (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∃ Θ_fam : Ordinal.{0} → ZFSet.{0} → ZFSet.{0}, IsHenkin1ValidFamily h Θ_fam ∧
      OrigLNGN_With h Θ_fam <
        min (KetherHier h 0 googol) (min (ketherMirrorNumber h) (ketherNumber h)) := by
  rcases exists_wo_model_dominated_by_kether h with ⟨R, hR, hlt⟩
  exact ⟨thetaOfWellOrder h R, thetaOfWellOrder_validFamily h hR, hlt⟩

end Kether.Garden
