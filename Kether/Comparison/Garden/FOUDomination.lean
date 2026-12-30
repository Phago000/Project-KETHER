/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.KetherNumber
public import Kether.BinaryDiagonal
public import Kether.Comparison.Garden.FOU10NoTheta
public import Kether.Comparison.Garden.Hyper10Formula
public import Kether.Comparison.Garden.GardenTowerAt
public import Kether.Comparison.Garden.SignedSatCore
public import Kether.Comparison.Garden.NatArithAt

/-!
# Milestone M3B: Pure-`{∈}` Naming and Concrete Domination of `FOU10_NoTheta`

Constructs the closed pure-`{∈}` (equality-free, `iffF`-free) formula
`fou10NoThetaFormula : Kether.Formula` naming `FOU10_NoTheta h` in every limit
rank model `V_δ` with `kappaEps0 h < δ`, together with the shared uniform
domination bridge `garden_uniform_domination_bridge` (reused by M4B) and
concrete domination strictly below `K_0(10^100)`, `ketherMirrorNumber`, and
`ketherNumber`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

namespace Kether.Garden

open Ordinal Kether

universe u

/-! ## Section 1: Local O(1) Evaluation & Variable-Lookup Combinators -/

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
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) = y6 :=
  (evalVar_varAt_succ (k := 5) (by omega) a y0 _).trans (ev_v5 a y6 y5 y4 y3 y2 y1 env)

private theorem ev_v7 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 8) (varAt 7) = true}
    (a y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 7) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 env)))))))) = y7 :=
  (evalVar_varAt_succ (k := 6) (by omega) a y0 _).trans (ev_v6 a y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_v8 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 9) (varAt 8) = true}
    (a y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 8) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 env))))))))) = y8 :=
  (evalVar_varAt_succ (k := 7) (by omega) a y0 _).trans (ev_v7 a y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_v9 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 10) (varAt 9) = true}
    (a y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 9) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 env)))))))))) = y9 :=
  (evalVar_varAt_succ (k := 8) (by omega) a y0 _).trans (ev_v8 a y9 y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_v10 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 11) (varAt 10) = true}
    (a y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 10) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 env))))))))))) = y10 :=
  (evalVar_varAt_succ (k := 9) (by omega) a y0 _).trans (ev_v9 a y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 env)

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
    EvalVar (liftBy 3 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 env))) = EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l2 hv a y2 y1 env)

private theorem ev_l4 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 4) (liftBy 4 v) = true}
    (a y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 4 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) = EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l3 hv a y3 y2 y1 env)

private theorem ev_l5 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 5) (liftBy 5 v) = true}
    (a y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 5 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) = EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l4 hv a y4 y3 y2 y1 env)

private theorem ev_l6 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 6) (liftBy 6 v) = true}
    (a y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 6 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) = EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l5 hv a y5 y4 y3 y2 y1 env)

private theorem ev_l7 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 7) (liftBy 7 v) = true}
    (a y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 7 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) = EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l6 hv a y6 y5 y4 y3 y2 y1 env)

private theorem ev_l11 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 11) (liftBy 11 v) = true}
    (a y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 11 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 env))))))))))) = EvalVar v hv a env := by
  iterate 4 rw [ev_lstep hv a]
  exact ev_l7 hv a y10 y9 y8 y7 y6 y5 y4 env

private theorem ev_x {M : Type u} {d : ℕ} {h : WellScopedVar d .x = true}
    (a : M) (env : Fin d → M) : EvalVar .x h a env = a := rfl

private theorem encodeVar_varAt_len (k : ℕ) : (encodeVar (varAt k)).length = k + 2 := by
  rw [← varCost, varCost_varAt]

private theorem nat_pair_inj_loc {a b c d : ℕ} (h : Nat.pair a b = Nat.pair c d) :
    a = c ∧ b = d := by
  have hu := congrArg Nat.unpair h
  simpa [Nat.unpair_pair] using hu

private theorem vnNat_mem_vnNat_iff_loc {i j : ℕ} :
    vnNat.{0} i ∈ vnNat.{0} j ↔ i < j := by
  rw [mem_vnNat_iff]
  constructor
  · rintro ⟨k, hk, heq⟩
    have := vnNat_injective heq
    omega
  · intro hij
    exact ⟨i, hij, rfl⟩

private theorem insert_self_inj_loc {vx vy : ZFSet.{0}} (h : insert vx vx = insert vy vy) :
    vx = vy := by
  have hx : vx ∈ vy ∨ vx = vy := (ZFSet.mem_insert_iff.mp (h ▸ ZFSet.mem_insert vx vx)).symm
  have hy : vy ∈ vx ∨ vy = vx := (ZFSet.mem_insert_iff.mp (h.symm ▸ ZFSet.mem_insert vy vy)).symm
  rcases hx with hxy | hxy
  · rcases hy with hyx | hyx
    · exact False.elim (lt_asymm (ZFSet.rank_lt_of_mem hxy) (ZFSet.rank_lt_of_mem hyx))
    · exact hyx.symm
  · exact hxy

private theorem rank_vnNat_lt_omega0_loc (n : ℕ) : (vnNat.{0} n).rank < Ordinal.omega0 := by
  rw [rank_vnNat]
  exact Ordinal.lt_omega0.mpr ⟨n, rfl⟩

private theorem rank_kpair_lt_omega0_loc {vx vy : ZFSet.{0}}
    (hx : vx.rank < Ordinal.omega0) (hy : vy.rank < Ordinal.omega0) :
    (ZFSet.pair vx vy).rank < Ordinal.omega0 := by
  rcases Ordinal.lt_omega0.mp hx with ⟨m, hm⟩
  rcases Ordinal.lt_omega0.mp hy with ⟨n, hn⟩
  have hlt := rank_kpair_lt_of_lt (x := vx) (y := vy) (α := ((max m n + 1 : ℕ) : Ordinal.{0}))
    (by rw [hm]; exact Nat.cast_lt.mpr (by omega))
    (by rw [hn]; exact Nat.cast_lt.mpr (by omega))
  exact lt_of_lt_of_le hlt (by
    rw [← Nat.cast_add]
    exact le_of_lt (Ordinal.lt_omega0.mpr ⟨max m n + 1 + 3, rfl⟩))

private theorem mem_ambient_of_pair_mem {δ : Ordinal.{0}} {vx vy : ZFSet.{0}}
    (hp : ZFSet.pair vx vy ∈ ZFSet.vonNeumann δ) : vy ∈ ZFSet.vonNeumann δ := by
  have hs := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hp (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hs (ZFSet.mem_pair.mpr (Or.inr rfl))

private theorem mem_ambient_of_graphMaps_loc {δ : Ordinal.{0}} {F : RankModel δ} {vx vy : ZFSet.{0}}
    (h : GraphMaps F.val vx vy) : vy ∈ ZFSet.vonNeumann δ :=
  mem_ambient_of_pair_mem ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem F.property
    (graphMaps_iff_pair_mem.mp h))

private theorem gardenAmbientU_rank_eq (h : ∃ κ : Ordinal.{0}, TI κ) :
    (gardenAmbientU h).rank = kappaEps0 h := by
  rw [gardenAmbientU, ZFSet.rank_vonNeumann]

private theorem max_omega_gardenAmbientU_eq (h : ∃ κ : Ordinal.{0}, TI κ) :
    max Ordinal.omega0 (gardenAmbientU h).rank = kappaEps0 h := by
  rw [gardenAmbientU_rank_eq]
  exact max_eq_right (le_of_lt (omega0_lt_kappaEps0 h))

private theorem empty_mem_gardenAmbientU (h : ∃ κ : Ordinal.{0}, TI κ) :
    (∅ : ZFSet.{0}) ∈ gardenAmbientU h := by
  rw [← vnNat_zero]
  exact vnNat_mem_gardenAmbientU h 0

/-! ## Section 2: Component 1 — Shared Uniform Concrete Domination Bridge (reused by M4B) -/

private theorem bindPotential_oneFormula_le : bindPotential oneFormula ≤ 100 := by
  have : bindPotential oneFormula = 24 := by decide
  omega

private theorem binary_budget_le_max (k : ℕ) :
    24 + 336 * k ≤ max 10000 (2 ^ k) := by
  by_cases hk : k < 14
  · exact le_trans (by omega) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hge : 14 ≤ k := by omega
    induction k, hge using Nat.le_induction with
    | base => norm_num
    | succ m _ ih =>
        have hstep : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
        omega

private theorem lt_ketherDiagFn_of_ge (h : ∃ κ : Ordinal.{0}, TI κ) {n : ℕ} (hn : 10000 ≤ n) :
    n < ketherDiagFn h n := by
  have hlog : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hbud : bindPotential oneFormula + 336 * Nat.log2 n ≤ n := by
    have h1 : bindPotential oneFormula = 24 := by decide
    rw [h1]
    exact le_trans (binary_budget_le_max (Nat.log2 n)) (max_le hn hlog)
  have hω : Ordinal.omega0 ≤ leastTI h + Ordinal.omega0 * (n : Ordinal.{0}) :=
    omega0_le_leastTI_add_omega0_mul h (n : Ordinal.{0})
  have hlt := D_gt_binary_log_budget hω n (by omega)
  exact lt_of_lt_of_le hlt (D_mono _ hω hbud)

private theorem ten_thousand_le_googol : 10000 ≤ googol := by
  have h1 : 10000 = 10 ^ 4 := by norm_num
  rw [h1, googol]
  exact Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 4 ≤ 100)

private theorem ketherDiagFn_iter_ge (h : ∃ κ : Ordinal.{0}, TI κ) (j : ℕ) :
    10000 ≤ (ketherDiagFn h)^[j] googol := by
  induction j with
  | zero => exact ten_thousand_le_googol
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact le_of_lt (lt_of_le_of_lt ih (lt_ketherDiagFn_of_ge h ih))

private theorem ketherDiagFn_one_le_iter (h : ∃ κ : Ordinal.{0}, TI κ) (j : ℕ) :
    ketherDiagFn h googol ≤ (ketherDiagFn h)^[1 + j] googol := by
  induction j with
  | zero => simp [Function.iterate_one]
  | succ j ih =>
      have hidx : 1 + (j + 1) = (1 + j) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply']
      exact le_trans ih (le_of_lt (lt_ketherDiagFn_of_ge h (ketherDiagFn_iter_ge h (1 + j))))

/-- Shared uniform domination bridge (reused by M4B): any closed formula of
symbol length at most `googol` naming `T h` in every limit rank model `V_δ`
with `kappaEps0 h < δ` satisfies `T h < min (K_0(googol)) (min J(googol) Keth^[10](googol))`. -/
theorem garden_uniform_domination_bridge
    {T : (∃ κ : Ordinal.{0}, TI κ) → ℕ} {φ : Formula}
    (hlen : φ.len ≤ googol)
    (hnames : ∀ (h : ∃ κ : Ordinal.{0}, TI κ) (δ : Ordinal.{0})
      (hlim : Order.IsSuccLimit δ), kappaEps0 h < δ →
      Name δ (Ordinal.omega0_le_of_isSuccLimit hlim) φ (T h))
    (h : ∃ κ : Ordinal.{0}, TI κ) :
    T h < min (KetherHier h 0 googol) (min (ketherMirrorNumber h) (ketherNumber h)) := by
  have h1 : T h < KetherHier h 0 googol := by
    have hlim0 : Order.IsSuccLimit (leastTI h + Ordinal.omega0 * (0 : Ordinal.{0})) := by
      simpa using leastTI_isSuccLimit h
    have hK0 : kappaEps0 h < leastTI h + Ordinal.omega0 * (0 : Ordinal.{0}) := by
      simpa using kappaEps0_lt_leastTI h
    exact lt_D_of_name hlen (hnames h _ hlim0 hK0)
  have h2 : T h < ketherMirrorNumber h := by
    rw [ketherMirrorNumber, ketherMirrorFn_eq_D h googol]
    have hlim1 : Order.IsSuccLimit (leastTI h + Ordinal.omega0) := isSuccLimit_add_omega0 (leastTI h)
    have hK1 : kappaEps0 h < leastTI h + Ordinal.omega0 :=
      lt_of_lt_of_le (kappaEps0_lt_leastTI h) (le_self_add (a := leastTI h) (b := Ordinal.omega0))
    exact lt_D_of_name hlen (hnames h _ hlim1 hK1)
  have h3 : T h < ketherNumber h := by
    have hlimG : Order.IsSuccLimit (leastTI h + Ordinal.omega0 * (googol : Ordinal.{0})) :=
      isSuccLimit_leastTI_add_omega0_mul_nat h googol
    have hKG : kappaEps0 h < leastTI h + Ordinal.omega0 * (googol : Ordinal.{0}) :=
      lt_of_lt_of_le (kappaEps0_lt_leastTI h)
        (le_self_add (a := leastTI h) (b := Ordinal.omega0 * (googol : Ordinal.{0})))
    have hstep : T h < ketherDiagFn h googol :=
      lt_D_of_name hlen (hnames h _ hlimG hKG)
    exact lt_of_lt_of_le hstep (by
      simpa only [ketherNumber, show 1 + 9 = 10 from rfl] using ketherDiagFn_one_le_iter h 9)
  exact lt_min h1 (lt_min h2 h3)

/-! ## Section 3: Small Pure-`{∈}` Logic, Tuple, Tag, and Arithmetic Helpers -/

def disjF (φ ψ : Formula) : Formula := .n (.c (.n φ) (.n ψ))

private theorem disjF_ws {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (disjF φ ψ) = true :=
  ws_n (ws_c (ws_n hφ) (ws_n hψ))

private theorem disjF_len (φ ψ : Formula) :
    (disjF φ ψ).len = 4 + φ.len + ψ.len := by
  unfold disjF
  simp only [formula_len_n, formula_len_c]
  omega

private theorem eval_disjF_iff_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    {h : WellScoped d (disjF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (disjF φ ψ) h a env ↔ Eval E φ hφ a env ∨ Eval E ψ hψ a env := by
  unfold disjF at h ⊢
  rw [eval_n_any (ws_c (ws_n hφ) (ws_n hψ)) a env,
    eval_c_any (ws_n hφ) (ws_n hψ) a env,
    eval_n_any hφ a env, eval_n_any hψ a env]
  tauto

def fouEqSetAt (vx vy : Var) : Formula :=
  allF (.c (impF (.m (.b .z) (liftVar vx)) (.m (.b .z) (liftVar vy)))
    (impF (.m (.b .z) (liftVar vy)) (.m (.b .z) (liftVar vx))))

private theorem fouEqSetAt_ws {d : ℕ} {vx vy : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d vy = true) :
    WellScoped d (fouEqSetAt vx vy) = true :=
  allF_wellScoped (ws_c
    (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hx)) (ws_m (ws_b0 d) (liftVar_wellScoped hy)))
    (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hy)) (ws_m (ws_b0 d) (liftVar_wellScoped hx))))

private theorem fouEqSetAt_len_le {d : ℕ} {vx vy : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d vy = true) :
    (fouEqSetAt vx vy).len ≤ 40 + 4 * d := by
  unfold fouEqSetAt
  simp only [allF_len, formula_len_c, impF_len, formula_len_m]
  have ex := encodeVar_liftVar_of_ws hx
  have ey := encodeVar_liftVar_of_ws hy
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

private theorem eval_fouEqSetAt_any {δ : Ordinal.{0}} {d : ℕ} {vx vy : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d vy = true)
    {h : WellScoped d (fouEqSetAt vx vy) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (fouEqSetAt vx vy) h A env ↔
      (EvalVar vx hx A env).val = (EvalVar vy hy A env).val := by
  unfold fouEqSetAt at h ⊢
  have hm1 := ws_m (ws_b0 d) (liftVar_wellScoped hx)
  have hm2 := ws_m (ws_b0 d) (liftVar_wellScoped hy)
  rw [eval_allF_iff_any (ws_c (impF_wellScoped hm1 hm2) (impF_wellScoped hm2 hm1)) A env]
  constructor
  · intro hall
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzV : z ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar vx hx A env).property hz
      let zr : RankModel δ := ⟨z, hzV⟩
      have h1 := ((eval_c_any (impF_wellScoped hm1 hm2) (impF_wellScoped hm2 hm1) A (pushEnv zr env)).mp (hall zr)).1
      have h12 := (eval_impF_iff_any hm1 hm2 A (pushEnv zr env)).mp h1
      have := h12 (by change zr.val ∈ _; rw [ev_l1 hx]; exact hz)
      change zr.val ∈ _ at this
      rwa [ev_l1 hy] at this
    · intro hz
      have hzV : z ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar vy hy A env).property hz
      let zr : RankModel δ := ⟨z, hzV⟩
      have h2 := ((eval_c_any (impF_wellScoped hm1 hm2) (impF_wellScoped hm2 hm1) A (pushEnv zr env)).mp (hall zr)).2
      have h21 := (eval_impF_iff_any hm2 hm1 A (pushEnv zr env)).mp h2
      have := h21 (by change zr.val ∈ _; rw [ev_l1 hy]; exact hz)
      change zr.val ∈ _ at this
      rwa [ev_l1 hx] at this
  · intro heq zr
    rw [eval_c_any (impF_wellScoped hm1 hm2) (impF_wellScoped hm2 hm1) A (pushEnv zr env),
      eval_impF_iff_any hm1 hm2 A (pushEnv zr env),
      eval_impF_iff_any hm2 hm1 A (pushEnv zr env)]
    constructor
    · intro h1; change zr.val ∈ _ at h1 ⊢; rwa [ev_l1 hx, heq, ← ev_l1 hy A zr env] at h1
    · intro h2; change zr.val ∈ _ at h2 ⊢; rwa [ev_l1 hy, ← heq, ← ev_l1 hx A zr env] at h2

def fourAt (v : Var) : Formula := .q (.c (threeAt (.b .z)) (succAt (.b .z) (liftVar v)))

private theorem fourAt_ws {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    WellScoped d (fourAt v) = true :=
  ws_q (ws_c (threeAt_ws (ws_b0 d)) (succAt_wellScoped (ws_b0 d) (liftVar_wellScoped hv)))

private theorem fourAt_len_le {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (fourAt v).len ≤ 350 + 25 * d := by
  unfold fourAt threeAt twoAt
  simp only [formula_len_q, formula_len_c]
  have h1 := oneAt_len_le (ws_b0 (d + 2))
  have h2 := succAt_len_le (ws_b0 (d + 2)) (liftVar_wellScoped (ws_b0 (d + 1)))
  have h3 := succAt_len_le (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d))
  have h4 := succAt_len_le (ws_b0 d) (liftVar_wellScoped hv)
  omega

private theorem eval_fourAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ) {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (fourAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (fourAt v) h A env ↔ (EvalVar v hv A env).val = vnNat.{0} 4 := by
  unfold fourAt at h ⊢
  rw [eval_q_any (ws_c (threeAt_ws (ws_b0 d)) (succAt_wellScoped (ws_b0 d) (liftVar_wellScoped hv))) A env]
  constructor
  · rintro ⟨u, hcu⟩
    rcases (eval_c_any (threeAt_ws (ws_b0 d)) (succAt_wellScoped (ws_b0 d) (liftVar_wellScoped hv)) A _).mp hcu with ⟨hu3, hsc⟩
    rw [eval_threeAt_any hωδ (ws_b0 d), evalVar_b0_eq] at hu3
    rw [eval_succAt_any (ws_b0 d) (liftVar_wellScoped hv), evalVar_b0_eq,
      ev_l1 hv, hu3, ← vnNat_succ_eq_insert 3] at hsc
    exact hsc
  · intro heq
    let u3 : RankModel δ := ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le hωδ 3⟩
    refine ⟨u3, (eval_c_any (threeAt_ws (ws_b0 d)) (succAt_wellScoped (ws_b0 d) (liftVar_wellScoped hv)) A _).mpr ⟨?_, ?_⟩⟩
    · rw [eval_threeAt_any hωδ (ws_b0 d), evalVar_b0_eq]
    · rw [eval_succAt_any (ws_b0 d) (liftVar_wellScoped hv), evalVar_b0_eq,
        ev_l1 hv, heq, vnNat_succ_eq_insert 3]

def fouSmallTagAt (t : ℕ) (v : Var) : Formula :=
  match t with
  | 0 => zeroAt v
  | 1 => oneAt v
  | 2 => twoAt v
  | 3 => threeAt v
  | _ => fourAt v

private theorem fouSmallTagAt_ws (t : ℕ) {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    WellScoped d (fouSmallTagAt t v) = true := by
  rcases t with _ | _ | _ | _ | _
  · exact zeroAt_wellScoped hv
  · exact oneAt_wellScoped hv
  · exact twoAt_ws hv
  · exact threeAt_ws hv
  · exact fourAt_ws hv

private theorem fouSmallTagAt_len_le (t : ℕ) {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (fouSmallTagAt t v).len ≤ 350 + 25 * d := by
  rcases t with _ | _ | _ | _ | _
  · have := zeroAt_len_le hv; simp only [fouSmallTagAt]; omega
  · have := oneAt_len_le hv; simp only [fouSmallTagAt]; omega
  · have := smallTagAt_len_le 2 hv; change (twoAt v).len ≤ _ at this ⊢; omega
  · have := smallTagAt_len_le 3 hv; change (threeAt v).len ≤ _ at this ⊢; omega
  · exact fourAt_len_le hv

private theorem eval_fouSmallTagAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (t : ℕ) (ht : t ≤ 4) {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScoped d (fouSmallTagAt t v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (fouSmallTagAt t v) h A env ↔ (EvalVar v hv A env).val = vnNat.{0} t := by
  rcases t with _ | _ | _ | _ | _ | t'
  · simp only [fouSmallTagAt] at h ⊢; rw [eval_zeroAt_any hv, vnNat_zero]
  · simp only [fouSmallTagAt] at h ⊢
    have h1eq : vnNat.{0} 1 = ({∅} : ZFSet.{0}) := by rw [vnNat_succ, vnNat_zero]; ext z; simp
    rw [eval_oneAt_any hv, h1eq]
  · simp only [fouSmallTagAt] at h ⊢; exact eval_twoAt_any hωδ hv A env
  · simp only [fouSmallTagAt] at h ⊢; exact eval_threeAt_any hωδ hv A env
  · simp only [fouSmallTagAt] at h ⊢; exact eval_fourAt_any hωδ hv A env
  · omega

def fouTagAt (t : ℕ) (payload out : Var) : Formula :=
  .q (.c (fouSmallTagAt t (.b .z)) (natPairAt (.b .z) (liftVar payload) (liftVar out)))

private theorem fouTagAt_ws (t : ℕ) {d : ℕ} {p o : Var}
    (hp : WellScopedVar d p = true) (ho : WellScopedVar d o = true) :
    WellScoped d (fouTagAt t p o) = true :=
  ws_q (ws_c (fouSmallTagAt_ws t (ws_b0 d))
    (natPairAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho)))

private theorem fouTagAt_len_le (t : ℕ) {d : ℕ} {p o : Var}
    (hp : WellScopedVar d p = true) (ho : WellScopedVar d o = true) :
    (fouTagAt t p o).len ≤ 18000 + 500 * d := by
  unfold fouTagAt
  rw [formula_len_q, formula_len_c]
  have h1 := fouSmallTagAt_len_le t (ws_b0 d)
  have h2 := natPairAt_len_le (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho)
  omega

private theorem eval_fouTagAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (t : ℕ) (ht : t ≤ 4) {d : ℕ} {p o : Var}
    (hp : WellScopedVar d p = true) (ho : WellScopedVar d o = true)
    {h : WellScoped d (fouTagAt t p o) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) {pn : ℕ}
    (hpn : (EvalVar p hp A env).val = vnNat.{0} pn) :
    Eval rankMem (fouTagAt t p o) h A env ↔
      (EvalVar o ho A env).val = vnNat.{0} (Nat.pair t pn) := by
  unfold fouTagAt at h ⊢
  rw [eval_q_any (ws_c (fouSmallTagAt_ws t (ws_b0 d))
    (natPairAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho))) A env]
  constructor
  · rintro ⟨u, hcu⟩
    rcases (eval_c_any (fouSmallTagAt_ws t (ws_b0 d))
      (natPairAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho)) A _).mp hcu with ⟨hu, hnp⟩
    have hueq : u.val = vnNat.{0} t := by
      have := (eval_fouSmallTagAt_any hωδ t ht (ws_b0 d) A (pushEnv u env)).mp hu
      rwa [evalVar_b0_eq] at this
    have h1 := (eval_natPairAt_any hωδ (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho)
      A (pushEnv u env) t pn (by rw [evalVar_b0_eq]; exact hueq)
      (by rw [ev_l1 hp]; exact hpn)).mp hnp
    rwa [ev_l1 ho] at h1
  · intro hoeq
    let ur : RankModel δ := ⟨vnNat.{0} t, vnNat_mem_vonNeumann_of_omega0_le hωδ t⟩
    refine ⟨ur, (eval_c_any (fouSmallTagAt_ws t (ws_b0 d))
      (natPairAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho)) A _).mpr ⟨?_, ?_⟩⟩
    · exact (eval_fouSmallTagAt_any hωδ t ht (ws_b0 d) A (pushEnv ur env)).mpr (by rw [evalVar_b0_eq])
    · apply (eval_natPairAt_any hωδ (ws_b0 d) (liftVar_wellScoped hp) (liftVar_wellScoped ho)
        A (pushEnv ur env) t pn (by rw [evalVar_b0_eq]) (by rw [ev_l1 hp]; exact hpn)).mpr
      rw [ev_l1 ho]; exact hoeq

def hasTripleAt (a b c T : Var) : Formula :=
  .q (.c (kpairAt (.b .z) (liftVar b) (liftVar c))
    (hasPairAt (liftVar a) (.b .z) (liftVar T)))

private theorem hasTripleAt_ws {d : ℕ} {a b c T : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (hc : WellScopedVar d c = true) (hT : WellScopedVar d T = true) :
    WellScoped d (hasTripleAt a b c T) = true :=
  ws_q (ws_c
    (kpairAt_wellScoped (ws_b0 d) (liftVar_wellScoped hb) (liftVar_wellScoped hc))
    (hasPairAt_wellScoped (liftVar_wellScoped ha) (ws_b0 d) (liftVar_wellScoped hT)))

private theorem hasTripleAt_len_le {d : ℕ} {a b c T : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (hc : WellScopedVar d c = true) (hT : WellScopedVar d T = true) :
    (hasTripleAt a b c T).len ≤ 400 + 20 * d := by
  unfold hasTripleAt
  rw [formula_len_q, formula_len_c]
  have h1 := kpairAt_len_le (ws_b0 d) (liftVar_wellScoped hb) (liftVar_wellScoped hc)
  have h2 := hasPairAt_len_le (liftVar_wellScoped ha) (ws_b0 d) (liftVar_wellScoped hT)
  omega

private theorem eval_hasTripleAt_any {δ : Ordinal.{0}} {d : ℕ} {a b c T : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (hc : WellScopedVar d c = true) (hT : WellScopedVar d T = true)
    {h : WellScoped d (hasTripleAt a b c T) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (hasTripleAt a b c T) h A env ↔
      ZFSet.pair (EvalVar a ha A env).val
        (ZFSet.pair (EvalVar b hb A env).val (EvalVar c hc A env).val) ∈
        (EvalVar T hT A env).val := by
  unfold hasTripleAt at h ⊢
  rw [eval_q_any (ws_c (kpairAt_wellScoped (ws_b0 d) (liftVar_wellScoped hb) (liftVar_wellScoped hc))
    (hasPairAt_wellScoped (liftVar_wellScoped ha) (ws_b0 d) (liftVar_wellScoped hT))) A env]
  constructor
  · rintro ⟨p, hcp⟩
    rcases (eval_c_any (kpairAt_wellScoped (ws_b0 d) (liftVar_wellScoped hb) (liftVar_wellScoped hc))
      (hasPairAt_wellScoped (liftVar_wellScoped ha) (ws_b0 d) (liftVar_wellScoped hT)) A _).mp hcp with ⟨hkp, hhp⟩
    rw [eval_kpairAt_any (ws_b0 d) (liftVar_wellScoped hb) (liftVar_wellScoped hc),
      evalVar_b0_eq, ev_l1 hb, ev_l1 hc] at hkp
    rw [eval_hasPairAt_any (liftVar_wellScoped ha) (ws_b0 d) (liftVar_wellScoped hT),
      ev_l1 ha, evalVar_b0_eq, ev_l1 hT, hkp] at hhp
    exact hhp
  · intro hmem
    have hp1 := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar T hT A env).property hmem
    have hpV := mem_ambient_of_pair_mem hp1
    let p : RankModel δ := ⟨ZFSet.pair (EvalVar b hb A env).val (EvalVar c hc A env).val, hpV⟩
    refine ⟨p, (eval_c_any (kpairAt_wellScoped (ws_b0 d) (liftVar_wellScoped hb) (liftVar_wellScoped hc))
      (hasPairAt_wellScoped (liftVar_wellScoped ha) (ws_b0 d) (liftVar_wellScoped hT)) A _).mpr ⟨?_, ?_⟩⟩
    · rw [eval_kpairAt_any (ws_b0 d) (liftVar_wellScoped hb) (liftVar_wellScoped hc),
        evalVar_b0_eq, ev_l1 hb, ev_l1 hc]
    · rw [eval_hasPairAt_any (liftVar_wellScoped ha) (ws_b0 d) (liftVar_wellScoped hT),
        ev_l1 ha, evalVar_b0_eq, ev_l1 hT]
      exact hmem

def maxOrdAt (a b o : Var) : Formula :=
  .c (impF (.m a b) (fouEqSetAt o b)) (impF (.n (.m a b)) (fouEqSetAt o a))

private theorem maxOrdAt_ws {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true) (ho : WellScopedVar d o = true) :
    WellScoped d (maxOrdAt a b o) = true :=
  ws_c (impF_wellScoped (ws_m ha hb) (fouEqSetAt_ws ho hb))
    (impF_wellScoped (ws_n (ws_m ha hb)) (fouEqSetAt_ws ho ha))

private theorem maxOrdAt_len_le {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true) (ho : WellScopedVar d o = true) :
    (maxOrdAt a b o).len ≤ 120 + 16 * d := by
  unfold maxOrdAt
  simp only [formula_len_c, impF_len, formula_len_m, formula_len_n]
  have h1 := fouEqSetAt_len_le ho hb
  have h2 := fouEqSetAt_len_le ho ha
  have ea := encodeVar_len_of_ws ha
  have eb := encodeVar_len_of_ws hb
  omega

private theorem eval_maxOrdAt_any {δ : Ordinal.{0}} {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true) (ho : WellScopedVar d o = true)
    {h : WellScoped d (maxOrdAt a b o) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (an bn : ℕ)
    (haval : (EvalVar a ha A env).val = vnNat.{0} an)
    (hbval : (EvalVar b hb A env).val = vnNat.{0} bn) :
    Eval rankMem (maxOrdAt a b o) h A env ↔ (EvalVar o ho A env).val = vnNat.{0} (max an bn) := by
  unfold maxOrdAt at h ⊢
  rw [eval_c_any (impF_wellScoped (ws_m ha hb) (fouEqSetAt_ws ho hb))
      (impF_wellScoped (ws_n (ws_m ha hb)) (fouEqSetAt_ws ho ha)) A env,
    eval_impF_iff_any (ws_m ha hb) (fouEqSetAt_ws ho hb) A env,
    eval_impF_iff_any (ws_n (ws_m ha hb)) (fouEqSetAt_ws ho ha) A env,
    eval_n_any (ws_m ha hb) A env,
    eval_fouEqSetAt_any ho hb A env,
    eval_fouEqSetAt_any ho ha A env]
  change ((EvalVar a ha A env).val ∈ (EvalVar b hb A env).val → (EvalVar o ho A env).val = (EvalVar b hb A env).val) ∧
      (¬ (EvalVar a ha A env).val ∈ (EvalVar b hb A env).val → (EvalVar o ho A env).val = (EvalVar a ha A env).val) ↔
    (EvalVar o ho A env).val = vnNat.{0} (max an bn)
  rw [haval, hbval, vnNat_mem_vnNat_iff_loc]
  by_cases hlt : an < bn
  · simp [hlt, max_eq_right (le_of_lt hlt)]
  · simp [hlt, max_eq_left (le_of_not_gt hlt)]

def predNatAt (a o : Var) : Formula :=
  .c (impF (zeroAt a) (zeroAt o)) (impF (.n (zeroAt a)) (succAt o a))

private theorem predNatAt_ws {d : ℕ} {a o : Var}
    (ha : WellScopedVar d a = true) (ho : WellScopedVar d o = true) :
    WellScoped d (predNatAt a o) = true :=
  ws_c (impF_wellScoped (zeroAt_wellScoped ha) (zeroAt_wellScoped ho))
    (impF_wellScoped (ws_n (zeroAt_wellScoped ha)) (succAt_wellScoped ho ha))

private theorem predNatAt_len_le {d : ℕ} {a o : Var}
    (ha : WellScopedVar d a = true) (ho : WellScopedVar d o = true) :
    (predNatAt a o).len ≤ 200 + 25 * d := by
  unfold predNatAt
  simp only [formula_len_c, impF_len, formula_len_n]
  have h1 := zeroAt_len_le ha
  have h2 := zeroAt_len_le ho
  have h3 := succAt_len_le ho ha
  omega

private theorem eval_predNatAt_any {δ : Ordinal.{0}} {d : ℕ} {a o : Var}
    (ha : WellScopedVar d a = true) (ho : WellScopedVar d o = true)
    {h : WellScoped d (predNatAt a o) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (an : ℕ)
    (haval : (EvalVar a ha A env).val = vnNat.{0} an) :
    Eval rankMem (predNatAt a o) h A env ↔ (EvalVar o ho A env).val = vnNat.{0} (an - 1) := by
  unfold predNatAt at h ⊢
  rw [eval_c_any (impF_wellScoped (zeroAt_wellScoped ha) (zeroAt_wellScoped ho))
      (impF_wellScoped (ws_n (zeroAt_wellScoped ha)) (succAt_wellScoped ho ha)) A env,
    eval_impF_iff_any (zeroAt_wellScoped ha) (zeroAt_wellScoped ho) A env,
    eval_impF_iff_any (ws_n (zeroAt_wellScoped ha)) (succAt_wellScoped ho ha) A env,
    eval_n_any (zeroAt_wellScoped ha) A env,
    eval_zeroAt_any ha A env, eval_zeroAt_any ho A env, eval_succAt_any ho ha A env, haval]
  cases an with
  | zero =>
      simp only [vnNat_zero, Nat.zero_sub, true_implies, not_true_eq_false, false_implies, and_true]
  | succ k =>
      have hne : vnNat.{0} (k + 1) ≠ ∅ := by
        rw [← vnNat_zero]; intro heq; exact Nat.succ_ne_zero k (vnNat_injective heq)
      simp only [hne, false_implies, true_and, not_false_eq_true, true_implies, Nat.add_sub_cancel]
      constructor
      · intro hs
        rw [vnNat_succ_eq_insert k] at hs
        exact insert_self_inj_loc hs.symm
      · intro heq
        rw [heq, vnNat_succ_eq_insert k]

/-! ## Section 4: Component 2 — `FOUTerm` & `FOUFormula` Coding, `maxBound`, and Syntax Closure -/

/-- Injective `Nat.pair` code for `FOUTerm`. -/
def fouTermCode : FOUTerm → ℕ
  | .x => Nat.pair 0 0
  | .b i => Nat.pair 1 i.toNat
  | .u t => Nat.pair 2 (fouTermCode t)

/-- Injective `Nat.pair` code for `FOUFormula`. -/
def fouFormulaCode : FOUFormula → ℕ
  | .e t₁ t₂ => Nat.pair 0 (Nat.pair (fouTermCode t₁) (fouTermCode t₂))
  | .m t₁ t₂ => Nat.pair 1 (Nat.pair (fouTermCode t₁) (fouTermCode t₂))
  | .n φ => Nat.pair 2 (fouFormulaCode φ)
  | .c φ ψ => Nat.pair 3 (Nat.pair (fouFormulaCode φ) (fouFormulaCode ψ))
  | .q φ => Nat.pair 4 (fouFormulaCode φ)

private theorem fouIndex_toNat_inj : ∀ {i j : FOUIndex}, i.toNat = j.toNat → i = j
  | .z, .z, _ => rfl
  | .z, .s _, h => by simp [FOUIndex.toNat] at h
  | .s _, .z, h => by simp [FOUIndex.toNat] at h
  | .s i, .s j, h => congrArg FOUIndex.s (fouIndex_toNat_inj (by simpa [FOUIndex.toNat] using h))

private def fouIndexOfNat : ℕ → FOUIndex
  | 0 => .z
  | k + 1 => .s (fouIndexOfNat k)

private theorem fouIndexOfNat_toNat (k : ℕ) : (fouIndexOfNat k).toNat = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fouIndexOfNat, FOUIndex.toNat, ih]

private theorem encodeFOUIdx_len (i : FOUIndex) : (encodeFOUIdx i).length = i.toNat + 1 := by
  induction i with
  | z => rfl
  | s i ih => simp [encodeFOUIdx, FOUIndex.toNat, ih]

private theorem encodeFOUTerm_len_b (i : FOUIndex) :
    (encodeFOUTerm (.b i)).length = i.toNat + 2 := by
  simp [encodeFOUTerm, encodeFOUIdx_len]

theorem fouTermCode_injective : Function.Injective fouTermCode := by
  intro t₁ t₂
  induction t₁ generalizing t₂ with
  | x =>
      cases t₂ with
      | x => intro _; rfl
      | b _ | u _ => intro h; have := (nat_pair_inj_loc h).1; omega
  | b i =>
      cases t₂ with
      | b j => intro h; exact congrArg FOUTerm.b (fouIndex_toNat_inj (nat_pair_inj_loc h).2)
      | x | u _ => intro h; have := (nat_pair_inj_loc h).1; omega
  | u t ih =>
      cases t₂ with
      | u s => intro h; exact congrArg FOUTerm.u (ih (nat_pair_inj_loc h).2)
      | x | b _ => intro h; have := (nat_pair_inj_loc h).1; omega

theorem fouFormulaCode_injective : Function.Injective fouFormulaCode := by
  intro φ ψ
  induction φ generalizing ψ with
  | e t₁ t₂ =>
      cases ψ with
      | e s₁ s₂ =>
          intro h
          rcases nat_pair_inj_loc (nat_pair_inj_loc h).2 with ⟨h1, h2⟩
          rw [fouTermCode_injective h1, fouTermCode_injective h2]
      | m _ _ | n _ | c _ _ | q _ => intro h; have := (nat_pair_inj_loc h).1; omega
  | m t₁ t₂ =>
      cases ψ with
      | m s₁ s₂ =>
          intro h
          rcases nat_pair_inj_loc (nat_pair_inj_loc h).2 with ⟨h1, h2⟩
          rw [fouTermCode_injective h1, fouTermCode_injective h2]
      | e _ _ | n _ | c _ _ | q _ => intro h; have := (nat_pair_inj_loc h).1; omega
  | n p ih =>
      cases ψ with
      | n q => intro h; exact congrArg FOUFormula.n (ih (nat_pair_inj_loc h).2)
      | e _ _ | m _ _ | c _ _ | q _ => intro h; have := (nat_pair_inj_loc h).1; omega
  | c p₁ p₂ ih₁ ih₂ =>
      cases ψ with
      | c q₁ q₂ =>
          intro h
          rcases nat_pair_inj_loc (nat_pair_inj_loc h).2 with ⟨h1, h2⟩
          rw [ih₁ h1, ih₂ h2]
      | e _ _ | m _ _ | n _ | q _ => intro h; have := (nat_pair_inj_loc h).1; omega
  | q p ih =>
      cases ψ with
      | q r => intro h; exact congrArg FOUFormula.q (ih (nat_pair_inj_loc h).2)
      | e _ _ | m _ _ | n _ | c _ _ => intro h; have := (nat_pair_inj_loc h).1; omega

/-- Minimum binding depth making a `FOUTerm` well-scoped. -/
def fouMaxBoundTerm : FOUTerm → ℕ
  | .x => 0
  | .b i => i.toNat + 1
  | .u t => fouMaxBoundTerm t

/-- Minimum binding depth making a `FOUFormula` well-scoped. -/
def fouMaxBound : FOUFormula → ℕ
  | .e t₁ t₂ => max (fouMaxBoundTerm t₁) (fouMaxBoundTerm t₂)
  | .m t₁ t₂ => max (fouMaxBoundTerm t₁) (fouMaxBoundTerm t₂)
  | .n φ => fouMaxBound φ
  | .c φ ψ => max (fouMaxBound φ) (fouMaxBound ψ)
  | .q φ => fouMaxBound φ - 1

theorem wellScopedFOUTerm_iff_maxBound_le (d : ℕ) (t : FOUTerm) :
    WellScopedFOUTerm d t = true ↔ fouMaxBoundTerm t ≤ d := by
  induction t with
  | x => simp [WellScopedFOUTerm, fouMaxBoundTerm]
  | b i => simp [WellScopedFOUTerm, fouMaxBoundTerm]
  | u t ih => exact ih

theorem wellScopedFOU_iff_maxBound_le (d : ℕ) (φ : FOUFormula) :
    WellScopedFOU d φ = true ↔ fouMaxBound φ ≤ d := by
  induction φ generalizing d with
  | e t₁ t₂ =>
      simp only [WellScopedFOU, Bool.and_eq_true, fouMaxBound, max_le_iff,
        wellScopedFOUTerm_iff_maxBound_le]
  | m t₁ t₂ =>
      simp only [WellScopedFOU, Bool.and_eq_true, fouMaxBound, max_le_iff,
        wellScopedFOUTerm_iff_maxBound_le]
  | n φ ih => exact ih d
  | c φ ψ ih₁ ih₂ =>
      simp only [WellScopedFOU, Bool.and_eq_true, fouMaxBound, max_le_iff, ih₁, ih₂]
  | q φ ih =>
      simp only [WellScopedFOU, fouMaxBound, ih (d + 1)]
      omega

private noncomputable def fouTermSynTable : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ t : FOUTerm,
      p = ZFSet.pair (vnNat.{0} (fouTermCode t))
        (ZFSet.pair (vnNat.{0} (encodeFOUTerm t).length) (vnNat.{0} (fouMaxBoundTerm t))))
    (ZFSet.vonNeumann Ordinal.omega0)

private theorem mem_fouTermSynTable_iff {c l m : ℕ} :
    ZFSet.pair (vnNat.{0} c) (ZFSet.pair (vnNat.{0} l) (vnNat.{0} m)) ∈ fouTermSynTable ↔
      ∃ t : FOUTerm, c = fouTermCode t ∧ l = (encodeFOUTerm t).length ∧ m = fouMaxBoundTerm t := by
  unfold fouTermSynTable
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, t, heq⟩
    rcases ZFSet.pair_inj.mp heq with ⟨hc, hlm⟩
    rcases ZFSet.pair_inj.mp hlm with ⟨hl, hm⟩
    exact ⟨t, vnNat_injective hc, vnNat_injective hl, vnNat_injective hm⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨?_, t, rfl⟩
    rw [ZFSet.mem_vonNeumann]
    exact rank_kpair_lt_omega0_loc (rank_vnNat_lt_omega0_loc _)
      (rank_kpair_lt_omega0_loc (rank_vnNat_lt_omega0_loc _) (rank_vnNat_lt_omega0_loc _))

private theorem mem_fouTermSynTable_any {cv lv mv : ZFSet.{0}} :
    ZFSet.pair cv (ZFSet.pair lv mv) ∈ fouTermSynTable ↔
      ∃ t : FOUTerm, cv = vnNat.{0} (fouTermCode t) ∧
        lv = vnNat.{0} (encodeFOUTerm t).length ∧ mv = vnNat.{0} (fouMaxBoundTerm t) := by
  unfold fouTermSynTable
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, t, heq⟩
    rcases ZFSet.pair_inj.mp heq with ⟨hc, hlm⟩
    rcases ZFSet.pair_inj.mp hlm with ⟨hl, hm⟩
    exact ⟨t, hc, hl, hm⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨?_, t, rfl⟩
    rw [ZFSet.mem_vonNeumann]
    exact rank_kpair_lt_omega0_loc (rank_vnNat_lt_omega0_loc _)
      (rank_kpair_lt_omega0_loc (rank_vnNat_lt_omega0_loc _) (rank_vnNat_lt_omega0_loc _))

private theorem fouTermSynTable_mem_ambient {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ) :
    fouTermSynTable ∈ ZFSet.vonNeumann δ := by
  rw [ZFSet.mem_vonNeumann]
  have hle : fouTermSynTable.rank ≤ Ordinal.omega0 := by
    rw [ZFSet.rank_le_iff]
    intro p hp
    exact ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1
  exact lt_of_le_of_lt hle hωδ

private noncomputable def fouFormSynTable : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ φ : FOUFormula,
      p = ZFSet.pair (vnNat.{0} (fouFormulaCode φ))
        (ZFSet.pair (vnNat.{0} φ.len) (vnNat.{0} (fouMaxBound φ))))
    (ZFSet.vonNeumann Ordinal.omega0)

private theorem mem_fouFormSynTable_any {cv lv mv : ZFSet.{0}} :
    ZFSet.pair cv (ZFSet.pair lv mv) ∈ fouFormSynTable ↔
      ∃ φ : FOUFormula, cv = vnNat.{0} (fouFormulaCode φ) ∧
        lv = vnNat.{0} φ.len ∧ mv = vnNat.{0} (fouMaxBound φ) := by
  unfold fouFormSynTable
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, φ, heq⟩
    rcases ZFSet.pair_inj.mp heq with ⟨hc, hlm⟩
    rcases ZFSet.pair_inj.mp hlm with ⟨hl, hm⟩
    exact ⟨φ, hc, hl, hm⟩
  · rintro ⟨φ, rfl, rfl, rfl⟩
    refine ⟨?_, φ, rfl⟩
    rw [ZFSet.mem_vonNeumann]
    exact rank_kpair_lt_omega0_loc (rank_vnNat_lt_omega0_loc _)
      (rank_kpair_lt_omega0_loc (rank_vnNat_lt_omega0_loc _) (rank_vnNat_lt_omega0_loc _))

private theorem fouFormSynTable_mem_ambient {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ) :
    fouFormSynTable ∈ ZFSet.vonNeumann δ := by
  rw [ZFSet.mem_vonNeumann]
  have hle : fouFormSynTable.rank ≤ Ordinal.omega0 := by
    rw [ZFSet.rank_le_iff]
    intro p hp
    exact ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1
  exact lt_of_le_of_lt hle hωδ

private def FOUTermSynClosed (Tt : ZFSet.{0}) : Prop :=
  ZFSet.pair (vnNat.{0} 0) (ZFSet.pair (vnNat.{0} 1) (vnNat.{0} 0)) ∈ Tt ∧
  (∀ k : ℕ, ZFSet.pair (vnNat.{0} (Nat.pair 1 k))
      (ZFSet.pair (vnNat.{0} (k + 2)) (vnNat.{0} (k + 1))) ∈ Tt) ∧
  (∀ tc tl tm : ℕ,
    ZFSet.pair (vnNat.{0} tc) (ZFSet.pair (vnNat.{0} tl) (vnNat.{0} tm)) ∈ Tt →
    ZFSet.pair (vnNat.{0} (Nat.pair 2 tc)) (ZFSet.pair (vnNat.{0} (tl + 1)) (vnNat.{0} tm)) ∈ Tt)

private def FOUFormSynClosed (Tt Tf : ZFSet.{0}) : Prop :=
  (∀ tc₁ tl₁ tm₁ tc₂ tl₂ tm₂ : ℕ,
    ZFSet.pair (vnNat.{0} tc₁) (ZFSet.pair (vnNat.{0} tl₁) (vnNat.{0} tm₁)) ∈ Tt →
    ZFSet.pair (vnNat.{0} tc₂) (ZFSet.pair (vnNat.{0} tl₂) (vnNat.{0} tm₂)) ∈ Tt →
    ZFSet.pair (vnNat.{0} (Nat.pair 0 (Nat.pair tc₁ tc₂)))
      (ZFSet.pair (vnNat.{0} (tl₁ + tl₂ + 1)) (vnNat.{0} (max tm₁ tm₂))) ∈ Tf) ∧
  (∀ tc₁ tl₁ tm₁ tc₂ tl₂ tm₂ : ℕ,
    ZFSet.pair (vnNat.{0} tc₁) (ZFSet.pair (vnNat.{0} tl₁) (vnNat.{0} tm₁)) ∈ Tt →
    ZFSet.pair (vnNat.{0} tc₂) (ZFSet.pair (vnNat.{0} tl₂) (vnNat.{0} tm₂)) ∈ Tt →
    ZFSet.pair (vnNat.{0} (Nat.pair 1 (Nat.pair tc₁ tc₂)))
      (ZFSet.pair (vnNat.{0} (tl₁ + tl₂ + 1)) (vnNat.{0} (max tm₁ tm₂))) ∈ Tf) ∧
  (∀ fc fl fm : ℕ,
    ZFSet.pair (vnNat.{0} fc) (ZFSet.pair (vnNat.{0} fl) (vnNat.{0} fm)) ∈ Tf →
    ZFSet.pair (vnNat.{0} (Nat.pair 2 fc)) (ZFSet.pair (vnNat.{0} (fl + 1)) (vnNat.{0} fm)) ∈ Tf) ∧
  (∀ fc₁ fl₁ fm₁ fc₂ fl₂ fm₂ : ℕ,
    ZFSet.pair (vnNat.{0} fc₁) (ZFSet.pair (vnNat.{0} fl₁) (vnNat.{0} fm₁)) ∈ Tf →
    ZFSet.pair (vnNat.{0} fc₂) (ZFSet.pair (vnNat.{0} fl₂) (vnNat.{0} fm₂)) ∈ Tf →
    ZFSet.pair (vnNat.{0} (Nat.pair 3 (Nat.pair fc₁ fc₂)))
      (ZFSet.pair (vnNat.{0} (fl₁ + fl₂ + 1)) (vnNat.{0} (max fm₁ fm₂))) ∈ Tf) ∧
  (∀ fc fl fm : ℕ,
    ZFSet.pair (vnNat.{0} fc) (ZFSet.pair (vnNat.{0} fl) (vnNat.{0} fm)) ∈ Tf →
    ZFSet.pair (vnNat.{0} (Nat.pair 4 fc)) (ZFSet.pair (vnNat.{0} (fl + 1)) (vnNat.{0} (fm - 1))) ∈ Tf)

private theorem fouTermSynClosed_table : FOUTermSynClosed fouTermSynTable := by
  refine ⟨?_, ?_, ?_⟩
  · exact mem_fouTermSynTable_any.mpr ⟨.x, by simp only [fouTermCode]; exact congrArg vnNat.{0} (by decide : 0 = Nat.pair 0 0), rfl, rfl⟩
  · intro k
    exact mem_fouTermSynTable_any.mpr ⟨.b (fouIndexOfNat k),
      by simp [fouTermCode, fouIndexOfNat_toNat],
      by simp [encodeFOUTerm_len_b, fouIndexOfNat_toNat],
      by simp [fouMaxBoundTerm, fouIndexOfNat_toNat]⟩
  · intro tc tl tm hmem
    rcases mem_fouTermSynTable_any.mp hmem with ⟨t, hc, hl, hm⟩
    have hc' : tc = fouTermCode t := vnNat_injective hc
    have hl' : tl = (encodeFOUTerm t).length := vnNat_injective hl
    have hm' : tm = fouMaxBoundTerm t := vnNat_injective hm
    subst hc'; subst hl'; subst hm'
    exact mem_fouTermSynTable_any.mpr ⟨.u t, rfl, by simp [encodeFOUTerm], rfl⟩

private theorem fouFormSynClosed_table : FOUFormSynClosed fouTermSynTable fouFormSynTable := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro tc₁ tl₁ tm₁ tc₂ tl₂ tm₂ h1 h2
    rcases mem_fouTermSynTable_any.mp h1 with ⟨t₁, hc1, hl1, hm1⟩
    rcases mem_fouTermSynTable_any.mp h2 with ⟨t₂, hc2, hl2, hm2⟩
    have := vnNat_injective hc1; have := vnNat_injective hl1; have := vnNat_injective hm1
    have := vnNat_injective hc2; have := vnNat_injective hl2; have := vnNat_injective hm2
    subst_vars
    exact mem_fouFormSynTable_any.mpr ⟨.e t₁ t₂, rfl,
      by simp [FOUFormula.len, FOUFormula.encode], rfl⟩
  · intro tc₁ tl₁ tm₁ tc₂ tl₂ tm₂ h1 h2
    rcases mem_fouTermSynTable_any.mp h1 with ⟨t₁, hc1, hl1, hm1⟩
    rcases mem_fouTermSynTable_any.mp h2 with ⟨t₂, hc2, hl2, hm2⟩
    have := vnNat_injective hc1; have := vnNat_injective hl1; have := vnNat_injective hm1
    have := vnNat_injective hc2; have := vnNat_injective hl2; have := vnNat_injective hm2
    subst_vars
    exact mem_fouFormSynTable_any.mpr ⟨.m t₁ t₂, rfl,
      by simp [FOUFormula.len, FOUFormula.encode], rfl⟩
  · intro fc fl fm h1
    rcases mem_fouFormSynTable_any.mp h1 with ⟨φ, hc, hl, hm⟩
    have := vnNat_injective hc; have := vnNat_injective hl; have := vnNat_injective hm
    subst_vars
    exact mem_fouFormSynTable_any.mpr ⟨.n φ, rfl, by simp [FOUFormula.len, FOUFormula.encode], rfl⟩
  · intro fc₁ fl₁ fm₁ fc₂ fl₂ fm₂ h1 h2
    rcases mem_fouFormSynTable_any.mp h1 with ⟨φ, hc1, hl1, hm1⟩
    rcases mem_fouFormSynTable_any.mp h2 with ⟨ψ, hc2, hl2, hm2⟩
    have := vnNat_injective hc1; have := vnNat_injective hl1; have := vnNat_injective hm1
    have := vnNat_injective hc2; have := vnNat_injective hl2; have := vnNat_injective hm2
    subst_vars
    exact mem_fouFormSynTable_any.mpr ⟨.c φ ψ, rfl,
      by simp [FOUFormula.len, FOUFormula.encode], rfl⟩
  · intro fc fl fm h1
    rcases mem_fouFormSynTable_any.mp h1 with ⟨φ, hc, hl, hm⟩
    have := vnNat_injective hc; have := vnNat_injective hl; have := vnNat_injective hm
    subst_vars
    exact mem_fouFormSynTable_any.mpr ⟨.q φ, rfl, by simp [FOUFormula.len, FOUFormula.encode], rfl⟩

private theorem fouTermSynClosed_contains {Tt : ZFSet.{0}} (hT : FOUTermSynClosed Tt) :
    ∀ t : FOUTerm, ZFSet.pair (vnNat.{0} (fouTermCode t))
      (ZFSet.pair (vnNat.{0} (encodeFOUTerm t).length) (vnNat.{0} (fouMaxBoundTerm t))) ∈ Tt := by
  intro t
  induction t with
  | x =>
      have h0 : Nat.pair 0 0 = 0 := by decide
      simpa only [fouTermCode, h0, encodeFOUTerm, List.length_singleton, fouMaxBoundTerm] using hT.1
  | b i =>
      simpa only [fouTermCode, encodeFOUTerm_len_b, fouMaxBoundTerm] using hT.2.1 i.toNat
  | u t ih =>
      simpa only [fouTermCode, encodeFOUTerm, List.length_cons, fouMaxBoundTerm] using
        hT.2.2 _ _ _ ih

private theorem fouFormSynClosed_contains {Tt Tf : ZFSet.{0}}
    (hTt : FOUTermSynClosed Tt) (hTf : FOUFormSynClosed Tt Tf) :
    ∀ φ : FOUFormula, ZFSet.pair (vnNat.{0} (fouFormulaCode φ))
      (ZFSet.pair (vnNat.{0} φ.len) (vnNat.{0} (fouMaxBound φ))) ∈ Tf := by
  intro φ
  induction φ with
  | e t₁ t₂ =>
      have hlen : (FOUFormula.e t₁ t₂).len = (encodeFOUTerm t₁).length + (encodeFOUTerm t₂).length + 1 := by
        simp [FOUFormula.len, FOUFormula.encode]
      rw [hlen]
      exact hTf.1 _ _ _ _ _ _ (fouTermSynClosed_contains hTt t₁) (fouTermSynClosed_contains hTt t₂)
  | m t₁ t₂ =>
      have hlen : (FOUFormula.m t₁ t₂).len = (encodeFOUTerm t₁).length + (encodeFOUTerm t₂).length + 1 := by
        simp [FOUFormula.len, FOUFormula.encode]
      rw [hlen]
      exact hTf.2.1 _ _ _ _ _ _ (fouTermSynClosed_contains hTt t₁) (fouTermSynClosed_contains hTt t₂)
  | n φ ih =>
      simpa only [fouFormulaCode, FOUFormula.len, FOUFormula.encode, List.length_cons, fouMaxBound] using
        hTf.2.2.1 _ _ _ ih
  | c φ ψ ih₁ ih₂ =>
      have hlen : (FOUFormula.c φ ψ).len = φ.len + ψ.len + 1 := by
        simp [FOUFormula.len, FOUFormula.encode]
      rw [hlen]
      exact hTf.2.2.2.1 _ _ _ _ _ _ ih₁ ih₂
  | q φ ih =>
      simpa only [fouFormulaCode, FOUFormula.len, FOUFormula.encode, List.length_cons, fouMaxBound] using
        hTf.2.2.2.2 _ _ _ ih

def fouTermSynClosedAt (Tt : Var) : Formula :=
  .c (.q (.c (zeroAt (varAt 0)) (.q (.c (oneAt (varAt 0))
        (hasTripleAt (varAt 1) (varAt 0) (varAt 1) (liftBy 2 Tt))))))
    (.c (allF (impF (isFiniteOrdAt (varAt 0))
          (exN 3 (.c (fouTagAt 1 (varAt 3) (varAt 2))
            (.c (succAt (varAt 3) (varAt 1))
              (.c (succAt (varAt 1) (varAt 0))
                (hasTripleAt (varAt 2) (varAt 0) (varAt 1) (liftBy 4 Tt))))))))
      (allN 3 (impF
        (.c (isFiniteOrdAt (varAt 2))
          (.c (isFiniteOrdAt (varAt 1))
            (.c (isFiniteOrdAt (varAt 0))
              (hasTripleAt (varAt 2) (varAt 1) (varAt 0) (liftBy 3 Tt)))))
        (exN 2 (.c (fouTagAt 2 (varAt 4) (varAt 1))
          (.c (succAt (varAt 3) (varAt 0))
            (hasTripleAt (varAt 1) (varAt 0) (varAt 2) (liftBy 5 Tt))))))))

def fouFormBinClause (tag : ℕ) (Ts Tf : Var) : Formula :=
  allN 6 (impF
    (.c (isFiniteOrdAt (varAt 5))
      (.c (isFiniteOrdAt (varAt 4))
        (.c (isFiniteOrdAt (varAt 3))
          (.c (isFiniteOrdAt (varAt 2))
            (.c (isFiniteOrdAt (varAt 1))
              (.c (isFiniteOrdAt (varAt 0))
                (.c (hasTripleAt (varAt 5) (varAt 4) (varAt 3) (liftBy 6 Ts))
                  (hasTripleAt (varAt 2) (varAt 1) (varAt 0) (liftBy 6 Ts)))))))))
    (exN 5 (.c (natPairAt (varAt 10) (varAt 7) (varAt 4))
      (.c (fouTagAt tag (varAt 4) (varAt 3))
        (.c (addAt (varAt 9) (varAt 6) (varAt 2))
          (.c (succAt (varAt 2) (varAt 1))
            (.c (maxOrdAt (varAt 8) (varAt 5) (varAt 0))
              (hasTripleAt (varAt 3) (varAt 1) (varAt 0) (liftBy 11 Tf)))))))))

def fouFormUnClause (tag : ℕ) (isQ : Bool) (Tf : Var) : Formula :=
  allN 3 (impF
    (.c (isFiniteOrdAt (varAt 2))
      (.c (isFiniteOrdAt (varAt 1))
        (.c (isFiniteOrdAt (varAt 0))
          (hasTripleAt (varAt 2) (varAt 1) (varAt 0) (liftBy 3 Tf)))))
    (exN 3 (.c (fouTagAt tag (varAt 5) (varAt 2))
      (.c (succAt (varAt 4) (varAt 1))
        (.c (if isQ then predNatAt (varAt 3) (varAt 0) else fouEqSetAt (varAt 0) (varAt 3))
          (hasTripleAt (varAt 2) (varAt 1) (varAt 0) (liftBy 6 Tf)))))))

def fouFormSynClosedAt (Tt Tf : Var) : Formula :=
  .c (fouFormBinClause 0 Tt Tf)
    (.c (fouFormBinClause 1 Tt Tf)
      (.c (fouFormUnClause 2 false Tf)
        (.c (fouFormBinClause 3 Tf Tf)
          (fouFormUnClause 4 true Tf))))

/-- Pure-`{∈}` minimal-closure syntax specification reflecting
`∃ φ : FOUFormula, fc = vnNat (fouFormulaCode φ) ∧ flen = vnNat φ.len ∧ mb = vnNat (fouMaxBound φ)`. -/
def fouSyntaxSpecAt (fc flen mb : Var) : Formula :=
  allF (allF (impF
    (.c (fouTermSynClosedAt (varAt 1)) (fouFormSynClosedAt (varAt 1) (varAt 0)))
    (hasTripleAt (liftBy 2 fc) (liftBy 2 flen) (liftBy 2 mb) (varAt 0))))

private theorem fouTermSynClosedAt_ws {d : ℕ} {Tt : Var} (hTt : WellScopedVar d Tt = true) :
    WellScoped d (fouTermSynClosedAt Tt) = true := by
  unfold fouTermSynClosedAt
  refine ws_c ?_ (ws_c ?_ ?_)
  · exact ws_q (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
      (ws_q (ws_c (oneAt_wellScoped (ws_varAt (by omega)))
        (hasTripleAt_ws (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_liftBy (n := 2) hTt)))))
  · exact allF_wellScoped (impF_wellScoped (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_exN (n := 3) (ws_c (fouTagAt_ws 1 (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
            (hasTripleAt_ws (ws_varAt (by omega)) (ws_varAt (by omega))
              (ws_varAt (by omega)) (ws_liftBy (n := 4) hTt)))))))
  · exact ws_allN (n := 3) (impF_wellScoped
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
            (hasTripleAt_ws (ws_varAt (by omega)) (ws_varAt (by omega))
              (ws_varAt (by omega)) (ws_liftBy (n := 3) hTt)))))
      (ws_exN (n := 2) (ws_c (fouTagAt_ws 2 (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
          (hasTripleAt_ws (ws_varAt (by omega)) (ws_varAt (by omega))
            (ws_varAt (by omega)) (ws_liftBy (n := 5) hTt))))))

private theorem fouFormBinClause_ws (tag : ℕ) {d : ℕ} {Ts Tf : Var}
    (hTs : WellScopedVar d Ts = true) (hTf : WellScopedVar d Tf = true) :
    WellScoped d (fouFormBinClause tag Ts Tf) = true := by
  unfold fouFormBinClause
  exact ws_allN (n := 6) (impF_wellScoped
    (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
            (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
              (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
                (ws_c (hasTripleAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hTs))
                  (hasTripleAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hTs)))))))))
    (ws_exN (n := 5)
      (ws_c (natPairAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (fouTagAt_ws tag (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (addAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (maxOrdAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                (hasTripleAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                  (ws_liftBy (n := 11) hTf)))))))))

private theorem fouFormUnClause_ws (tag : ℕ) (isQ : Bool) {d : ℕ} {Tf : Var}
    (hTf : WellScopedVar d Tf = true) :
    WellScoped d (fouFormUnClause tag isQ Tf) = true := by
  unfold fouFormUnClause
  refine ws_allN (n := 3) (impF_wellScoped
    (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (hasTripleAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hTf)))))
    (ws_exN (n := 3) (ws_c (fouTagAt_ws tag (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c ?_ (hasTripleAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_liftBy (n := 6) hTf)))))))
  cases isQ
  · exact fouEqSetAt_ws (ws_varAt (by omega)) (ws_varAt (by omega))
  · exact predNatAt_ws (ws_varAt (by omega)) (ws_varAt (by omega))

private theorem fouFormSynClosedAt_ws {d : ℕ} {Tt Tf : Var}
    (hTt : WellScopedVar d Tt = true) (hTf : WellScopedVar d Tf = true) :
    WellScoped d (fouFormSynClosedAt Tt Tf) = true :=
  ws_c (fouFormBinClause_ws 0 hTt hTf)
    (ws_c (fouFormBinClause_ws 1 hTt hTf)
      (ws_c (fouFormUnClause_ws 2 false hTf)
        (ws_c (fouFormBinClause_ws 3 hTf hTf)
          (fouFormUnClause_ws 4 true hTf))))

theorem fouSyntaxSpecAt_wellScoped {d : ℕ} {fc flen mb : Var}
    (hfc : WellScopedVar d fc = true) (hfl : WellScopedVar d flen = true)
    (hmb : WellScopedVar d mb = true) :
    WellScoped d (fouSyntaxSpecAt fc flen mb) = true :=
  allF_wellScoped (allF_wellScoped (impF_wellScoped
    (ws_c (fouTermSynClosedAt_ws (ws_varAt (d := d + 2) (k := 1) (by omega)))
      (fouFormSynClosedAt_ws (ws_varAt (d := d + 2) (k := 1) (by omega))
        (ws_varAt (d := d + 2) (k := 0) (by omega))))
    (hasTripleAt_ws (ws_liftBy (n := 2) hfc) (ws_liftBy (n := 2) hfl)
      (ws_liftBy (n := 2) hmb) (ws_varAt (d := d + 2) (k := 0) (by omega)))))

private theorem fouTermSynClosedAt_len_le {d : ℕ} {Tt : Var} (hTt : WellScopedVar d Tt = true) :
    (fouTermSynClosedAt Tt).len ≤ 45000 + 1500 * d := by
  unfold fouTermSynClosedAt
  simp only [formula_len_c, formula_len_q, allF_len, allN_len, exN_len, impF_len]
  have h1 := zeroAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega))
  have h2 := oneAt_len_le (ws_varAt (d := d + 2) (k := 0) (by omega))
  have h3 := hasTripleAt_len_le (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_liftBy (n := 2) hTt)
  have h4 := isFiniteOrdAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega))
  have h5 := fouTagAt_len_le 1 (ws_varAt (d := d + 4) (k := 3) (by omega))
    (ws_varAt (d := d + 4) (k := 2) (by omega))
  have h6 := succAt_len_le (ws_varAt (d := d + 4) (k := 3) (by omega))
    (ws_varAt (d := d + 4) (k := 1) (by omega))
  have h7 := succAt_len_le (ws_varAt (d := d + 4) (k := 1) (by omega))
    (ws_varAt (d := d + 4) (k := 0) (by omega))
  have h8 := hasTripleAt_len_le (ws_varAt (d := d + 4) (k := 2) (by omega))
    (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_varAt (d := d + 4) (k := 1) (by omega))
    (ws_liftBy (n := 4) hTt)
  have hf2 := isFiniteOrdAt_len_le (ws_varAt (d := d + 3) (k := 2) (by omega))
  have hf1 := isFiniteOrdAt_len_le (ws_varAt (d := d + 3) (k := 1) (by omega))
  have hf0 := isFiniteOrdAt_len_le (ws_varAt (d := d + 3) (k := 0) (by omega))
  have h9 := hasTripleAt_len_le (ws_varAt (d := d + 3) (k := 2) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_liftBy (n := 3) hTt)
  have h10 := fouTagAt_len_le 2 (ws_varAt (d := d + 5) (k := 4) (by omega))
    (ws_varAt (d := d + 5) (k := 1) (by omega))
  have h11 := succAt_len_le (ws_varAt (d := d + 5) (k := 3) (by omega))
    (ws_varAt (d := d + 5) (k := 0) (by omega))
  have h12 := hasTripleAt_len_le (ws_varAt (d := d + 5) (k := 1) (by omega))
    (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega))
    (ws_liftBy (n := 5) hTt)
  omega

private theorem fouFormBinClause_len_le (tag : ℕ) {d : ℕ} {Ts Tf : Var}
    (hTs : WellScopedVar d Ts = true) (hTf : WellScopedVar d Tf = true) :
    (fouFormBinClause tag Ts Tf).len ≤ 60000 + 2000 * d := by
  unfold fouFormBinClause
  simp only [allN_len, exN_len, impF_len, formula_len_c]
  have hf5 := isFiniteOrdAt_len_le (ws_varAt (d := d + 6) (k := 5) (by omega))
  have hf4 := isFiniteOrdAt_len_le (ws_varAt (d := d + 6) (k := 4) (by omega))
  have hf3 := isFiniteOrdAt_len_le (ws_varAt (d := d + 6) (k := 3) (by omega))
  have hf2 := isFiniteOrdAt_len_le (ws_varAt (d := d + 6) (k := 2) (by omega))
  have hf1 := isFiniteOrdAt_len_le (ws_varAt (d := d + 6) (k := 1) (by omega))
  have hf0 := isFiniteOrdAt_len_le (ws_varAt (d := d + 6) (k := 0) (by omega))
  have h1 := hasTripleAt_len_le (ws_varAt (d := d + 6) (k := 5) (by omega))
    (ws_varAt (d := d + 6) (k := 4) (by omega)) (ws_varAt (d := d + 6) (k := 3) (by omega))
    (ws_liftBy (n := 6) hTs)
  have h2 := hasTripleAt_len_le (ws_varAt (d := d + 6) (k := 2) (by omega))
    (ws_varAt (d := d + 6) (k := 1) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega))
    (ws_liftBy (n := 6) hTs)
  have h3 := natPairAt_len_le (ws_varAt (d := d + 11) (k := 10) (by omega))
    (ws_varAt (d := d + 11) (k := 7) (by omega)) (ws_varAt (d := d + 11) (k := 4) (by omega))
  have h4 := fouTagAt_len_le tag (ws_varAt (d := d + 11) (k := 4) (by omega))
    (ws_varAt (d := d + 11) (k := 3) (by omega))
  have h5 := addAt_len_le (ws_varAt (d := d + 11) (k := 9) (by omega))
    (ws_varAt (d := d + 11) (k := 6) (by omega)) (ws_varAt (d := d + 11) (k := 2) (by omega))
  have h6 := succAt_len_le (ws_varAt (d := d + 11) (k := 2) (by omega))
    (ws_varAt (d := d + 11) (k := 1) (by omega))
  have h7 := maxOrdAt_len_le (ws_varAt (d := d + 11) (k := 8) (by omega))
    (ws_varAt (d := d + 11) (k := 5) (by omega)) (ws_varAt (d := d + 11) (k := 0) (by omega))
  have h8 := hasTripleAt_len_le (ws_varAt (d := d + 11) (k := 3) (by omega))
    (ws_varAt (d := d + 11) (k := 1) (by omega)) (ws_varAt (d := d + 11) (k := 0) (by omega))
    (ws_liftBy (n := 11) hTf)
  omega

private theorem fouFormUnClause_len_le (tag : ℕ) (isQ : Bool) {d : ℕ} {Tf : Var}
    (hTf : WellScopedVar d Tf = true) :
    (fouFormUnClause tag isQ Tf).len ≤ 28000 + 800 * d := by
  unfold fouFormUnClause
  simp only [allN_len, exN_len, impF_len, formula_len_c]
  have hf2 := isFiniteOrdAt_len_le (ws_varAt (d := d + 3) (k := 2) (by omega))
  have hf1 := isFiniteOrdAt_len_le (ws_varAt (d := d + 3) (k := 1) (by omega))
  have hf0 := isFiniteOrdAt_len_le (ws_varAt (d := d + 3) (k := 0) (by omega))
  have h1 := hasTripleAt_len_le (ws_varAt (d := d + 3) (k := 2) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_liftBy (n := 3) hTf)
  have h2 := fouTagAt_len_le tag (ws_varAt (d := d + 6) (k := 5) (by omega))
    (ws_varAt (d := d + 6) (k := 2) (by omega))
  have h3 := succAt_len_le (ws_varAt (d := d + 6) (k := 4) (by omega))
    (ws_varAt (d := d + 6) (k := 1) (by omega))
  have h4 := hasTripleAt_len_le (ws_varAt (d := d + 6) (k := 2) (by omega))
    (ws_varAt (d := d + 6) (k := 1) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega))
    (ws_liftBy (n := 6) hTf)
  cases isQ
  · have h5 := fouEqSetAt_len_le (ws_varAt (d := d + 6) (k := 0) (by omega))
      (ws_varAt (d := d + 6) (k := 3) (by omega))
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have h5 := predNatAt_len_le (ws_varAt (d := d + 6) (k := 3) (by omega))
      (ws_varAt (d := d + 6) (k := 0) (by omega))
    simp only [↓reduceIte]; omega

theorem fouSyntaxSpecAt_len_le {d : ℕ} {fc flen mb : Var}
    (hfc : WellScopedVar d fc = true) (hfl : WellScopedVar d flen = true)
    (hmb : WellScopedVar d mb = true) :
    (fouSyntaxSpecAt fc flen mb).len ≤ 300000 + 10000 * d := by
  unfold fouSyntaxSpecAt fouFormSynClosedAt
  simp only [allF_len, impF_len, formula_len_c]
  have hTt := ws_varAt (d := d + 2) (k := 1) (by omega)
  have hTf := ws_varAt (d := d + 2) (k := 0) (by omega)
  have ht := fouTermSynClosedAt_len_le hTt
  have hb0 := fouFormBinClause_len_le 0 hTt hTf
  have hb1 := fouFormBinClause_len_le 1 hTt hTf
  have hu2 := fouFormUnClause_len_le 2 false hTf
  have hb3 := fouFormBinClause_len_le 3 hTf hTf
  have hu4 := fouFormUnClause_len_le 4 true hTf
  have ho := hasTripleAt_len_le (ws_liftBy (n := 2) hfc) (ws_liftBy (n := 2) hfl)
    (ws_liftBy (n := 2) hmb) hTf
  omega

private theorem eval_fouTermSynClosedAt_iff {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {Tt : Var} (hTt : WellScopedVar d Tt = true)
    {hws : WellScoped d (fouTermSynClosedAt Tt) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (fouTermSynClosedAt Tt) hws A env ↔ FOUTermSynClosed (EvalVar Tt hTt A env).val := by
  unfold fouTermSynClosedAt at hws ⊢
  have hwX := ws_q (ws_c (zeroAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega)))
    (ws_q (ws_c (oneAt_wellScoped (ws_varAt (d := d + 2) (k := 0) (by omega)))
      (hasTripleAt_ws (ws_varAt (d := d + 2) (k := 1) (by omega))
        (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega))
        (ws_liftBy (n := 2) hTt)))))
  have hwB := allF_wellScoped (impF_wellScoped (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega)))
    (ws_exN (n := 3) (ws_c (fouTagAt_ws 1 (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega)))
      (ws_c (succAt_wellScoped (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 1) (by omega)))
        (ws_c (succAt_wellScoped (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega)))
          (hasTripleAt_ws (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
            (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_liftBy (n := 4) hTt)))))))
  have hwU := ws_allN (n := 3) (impF_wellScoped
    (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 3) (k := 1) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega)))
          (hasTripleAt_ws (ws_varAt (d := d + 3) (k := 2) (by omega))
            (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
            (ws_liftBy (n := 3) hTt)))))
    (ws_exN (n := 2) (ws_c (fouTagAt_ws 2 (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_varAt (d := d + 5) (k := 1) (by omega)))
      (ws_c (succAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)))
        (hasTripleAt_ws (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega))
          (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_liftBy (n := 5) hTt))))))
  rw [eval_c_any hwX (ws_c hwB hwU) A env, eval_c_any hwB hwU A env]
  have h1eq : vnNat.{0} 1 = ({∅} : ZFSet.{0}) := by rw [vnNat_succ, vnNat_zero]; ext z; simp
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [Eval]
    constructor
    · rintro ⟨z0, hz0, z1, hz1, ht⟩
      rw [eval_zeroAt_any (ws_varAt (by omega)), ev_v0, ← vnNat_zero] at hz0
      rw [eval_oneAt_any (ws_varAt (by omega)), ev_v0, ← h1eq] at hz1
      rw [eval_hasTripleAt_any (ws_varAt (d := d + 2) (k := 1) (by omega))
        (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega))
        (ws_liftBy (n := 2) hTt), ev_v1, ev_v0, ev_l2 hTt, hz0, hz1] at ht
      exact ht
    · intro hmem
      let z0 : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωδ 0⟩
      let z1 : RankModel δ := ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le hωδ 1⟩
      refine ⟨z0, ?_, z1, ?_, ?_⟩
      · rw [eval_zeroAt_any (ws_varAt (by omega)), ev_v0]; exact vnNat_zero
      · rw [eval_oneAt_any (ws_varAt (by omega)), ev_v0]; exact h1eq
      · rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_liftBy (n := 2) hTt), ev_v1, ev_v0, ev_l2 hTt]
        exact hmem
  · simp only [eval_allF_iff', eval_impF_iff', eval_exN_succ', eval_exN_zero', eval_c_iff']
    constructor
    · intro hall k
      let kr : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hωδ k⟩
      rcases hall kr ((eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨k, by rw [ev_v0]⟩)
        with ⟨cr, mr, lr, htag, hsm, hsl, ht⟩
      have hcr := (eval_fouTagAt_any hωδ 1 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega))
        A _ (by rw [ev_v3])).mp htag
      rw [ev_v2] at hcr
      have hmr := (eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hsm
      rw [ev_v3, ev_v1, ← vnNat_succ_eq_insert k] at hmr
      have hlr := (eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hsl
      rw [ev_v1, ev_v0, hmr, ← vnNat_succ_eq_insert (k + 1)] at hlr
      rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 4) hTt), ev_v2, ev_v0, ev_v1, ev_l4 hTt, hcr, hlr, hmr] at ht
      exact ht
    · intro hall kr hk
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hk with ⟨k, hkEq⟩
      rw [ev_v0] at hkEq
      let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 1 k), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
      let mr : RankModel δ := ⟨vnNat.{0} (k + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
      let lr : RankModel δ := ⟨vnNat.{0} (k + 2), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
      refine ⟨cr, mr, lr, ?_, ?_, ?_, ?_⟩
      · exact (eval_fouTagAt_any hωδ 1 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega))
          A _ (by rw [ev_v3, hkEq])).mpr (by rw [ev_v2])
      · rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)), ev_v3, ev_v1, hkEq]
        exact vnNat_succ_eq_insert k
      · rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)), ev_v1, ev_v0]
        exact vnNat_succ_eq_insert (k + 1)
      · rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_liftBy (n := 4) hTt), ev_v2, ev_v0, ev_v1, ev_l4 hTt]
        exact hall k
  · simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_exN_succ', eval_exN_zero', eval_c_iff']
    constructor
    · intro hall tc tl tm hmem
      let tcr : RankModel δ := ⟨vnNat.{0} tc, vnNat_mem_vonNeumann_of_omega0_le hωδ tc⟩
      let tlr : RankModel δ := ⟨vnNat.{0} tl, vnNat_mem_vonNeumann_of_omega0_le hωδ tl⟩
      let tmr : RankModel δ := ⟨vnNat.{0} tm, vnNat_mem_vonNeumann_of_omega0_le hωδ tm⟩
      rcases hall tcr tlr tmr
        ⟨(eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨tc, by rw [ev_v2]⟩,
         (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨tl, by rw [ev_v1]⟩,
         (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨tm, by rw [ev_v0]⟩,
         (eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega))
            (ws_varAt (by omega)) (ws_liftBy (n := 3) hTt) A _).mpr
          (by rw [ev_v2, ev_v1, ev_v0, ev_l3 hTt]; exact hmem)⟩
        with ⟨cr, lr, htag, hsl, ht⟩
      have hcr := (eval_fouTagAt_any hωδ 2 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega))
        A _ (by rw [ev_v4])).mp htag
      rw [ev_v1] at hcr
      have hlr := (eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hsl
      rw [ev_v3, ev_v0, ← vnNat_succ_eq_insert tl] at hlr
      rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 5) hTt), ev_v1, ev_v0, ev_v2, ev_l5 hTt, hcr, hlr] at ht
      exact ht
    · intro hall tcr tlr tmr ⟨hfc, hfl, hfm, hmem⟩
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hfc with ⟨tc, htc⟩
      rw [ev_v2] at htc
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hfl with ⟨tl, htl⟩
      rw [ev_v1] at htl
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hfm with ⟨tm, htm⟩
      rw [ev_v0] at htm
      rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 3) hTt), ev_v2, ev_v1, ev_v0, ev_l3 hTt, htc, htl, htm] at hmem
      let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 2 tc), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
      let lr : RankModel δ := ⟨vnNat.{0} (tl + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
      refine ⟨cr, lr, ?_, ?_, ?_⟩
      · exact (eval_fouTagAt_any hωδ 2 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega))
          A _ (by rw [ev_v4, htc])).mpr (by rw [ev_v1])
      · rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)), ev_v3, ev_v0, htl]
        exact vnNat_succ_eq_insert tl
      · rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_liftBy (n := 5) hTt), ev_v1, ev_v0, ev_v2, ev_l5 hTt, htm]
        exact hall tc tl tm hmem

private theorem eval_fouFormBinClause_iff {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (tag : ℕ) (htag : tag ≤ 4) {d : ℕ} {Ts Tf : Var}
    (hTs : WellScopedVar d Ts = true) (hTf : WellScopedVar d Tf = true)
    {hws : WellScoped d (fouFormBinClause tag Ts Tf) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (fouFormBinClause tag Ts Tf) hws A env ↔
      ∀ c₁ l₁ m₁ c₂ l₂ m₂ : ℕ,
        ZFSet.pair (vnNat.{0} c₁) (ZFSet.pair (vnNat.{0} l₁) (vnNat.{0} m₁)) ∈ (EvalVar Ts hTs A env).val →
        ZFSet.pair (vnNat.{0} c₂) (ZFSet.pair (vnNat.{0} l₂) (vnNat.{0} m₂)) ∈ (EvalVar Ts hTs A env).val →
        ZFSet.pair (vnNat.{0} (Nat.pair tag (Nat.pair c₁ c₂)))
          (ZFSet.pair (vnNat.{0} (l₁ + l₂ + 1)) (vnNat.{0} (max m₁ m₂))) ∈ (EvalVar Tf hTf A env).val := by
  unfold fouFormBinClause at hws ⊢
  simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_exN_succ', eval_exN_zero', eval_c_iff']
  constructor
  · intro hall c₁ l₁ m₁ c₂ l₂ m₂ h1 h2
    let r1 : RankModel δ := ⟨vnNat.{0} c₁, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let r2 : RankModel δ := ⟨vnNat.{0} l₁, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let r3 : RankModel δ := ⟨vnNat.{0} m₁, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let r4 : RankModel δ := ⟨vnNat.{0} c₂, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let r5 : RankModel δ := ⟨vnNat.{0} l₂, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let r6 : RankModel δ := ⟨vnNat.{0} m₂, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    rcases hall r1 r2 r3 r4 r5 r6
      ⟨(eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨c₁, by rw [ev_v5]⟩,
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨l₁, by rw [ev_v4]⟩,
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨m₁, by rw [ev_v3]⟩,
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨c₂, by rw [ev_v2]⟩,
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨l₂, by rw [ev_v1]⟩,
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨m₂, by rw [ev_v0]⟩,
       (eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_liftBy (n := 6) hTs) A _).mpr (by rw [ev_v5, ev_v4, ev_v3, ev_l6 hTs]; exact h1),
       (eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_liftBy (n := 6) hTs) A _).mpr (by rw [ev_v2, ev_v1, ev_v0, ev_l6 hTs]; exact h2)⟩
      with ⟨sr, cr, lsr, lr, mr, hnp, htg, hadd, hsc, hmx, htr⟩
    have hsr := (eval_natPairAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) A _ c₁ c₂ (by rw [ev_v10]) (by rw [ev_v7])).mp hnp
    rw [ev_v4] at hsr
    have hcr := (eval_fouTagAt_any hωδ tag htag (ws_varAt (by omega)) (ws_varAt (by omega))
      A _ (by rw [ev_v4]; exact hsr)).mp htg
    rw [ev_v3] at hcr
    have hlsr := (eval_addAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) A _ l₁ l₂ (by rw [ev_v9]) (by rw [ev_v6])).mp hadd
    rw [ev_v2] at hlsr
    have hlr := (eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hsc
    rw [ev_v2, ev_v1, hlsr, ← vnNat_succ_eq_insert (l₁ + l₂)] at hlr
    have hmr := (eval_maxOrdAt_any (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) A _ m₁ m₂ (by rw [ev_v8]) (by rw [ev_v5])).mp hmx
    rw [ev_v0] at hmr
    rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_liftBy (n := 11) hTf), ev_v3, ev_v1, ev_v0, ev_l11 hTf, hcr, hlr, hmr] at htr
    exact htr
  · intro hall r1 r2 r3 r4 r5 r6 ⟨hf1, hf2, hf3, hf4, hf5, hf6, h1, h2⟩
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hf1 with ⟨c₁, hc1⟩
    rw [ev_v5] at hc1
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hf2 with ⟨l₁, hl1⟩
    rw [ev_v4] at hl1
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hf3 with ⟨m₁, hm1⟩
    rw [ev_v3] at hm1
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hf4 with ⟨c₂, hc2⟩
    rw [ev_v2] at hc2
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hf5 with ⟨l₂, hl2⟩
    rw [ev_v1] at hl2
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hf6 with ⟨m₂, hm2⟩
    rw [ev_v0] at hm2
    rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_liftBy (n := 6) hTs), ev_v5, ev_v4, ev_v3, ev_l6 hTs, hc1, hl1, hm1] at h1
    rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_liftBy (n := 6) hTs), ev_v2, ev_v1, ev_v0, ev_l6 hTs, hc2, hl2, hm2] at h2
    let sr : RankModel δ := ⟨vnNat.{0} (Nat.pair c₁ c₂), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair tag (Nat.pair c₁ c₂)), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let lsr : RankModel δ := ⟨vnNat.{0} (l₁ + l₂), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let lr : RankModel δ := ⟨vnNat.{0} (l₁ + l₂ + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let mr : RankModel δ := ⟨vnNat.{0} (max m₁ m₂), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    refine ⟨sr, cr, lsr, lr, mr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (eval_natPairAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) A _ c₁ c₂ (by rw [ev_v10, hc1]) (by rw [ev_v7, hc2])).mpr (by rw [ev_v4])
    · exact (eval_fouTagAt_any hωδ tag htag (ws_varAt (by omega)) (ws_varAt (by omega))
        A _ (by rw [ev_v4])).mpr (by rw [ev_v3])
    · exact (eval_addAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) A _ l₁ l₂ (by rw [ev_v9, hl1]) (by rw [ev_v6, hl2])).mpr (by rw [ev_v2])
    · rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)), ev_v2, ev_v1]
      exact vnNat_succ_eq_insert (l₁ + l₂)
    · exact (eval_maxOrdAt_any (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) A _ m₁ m₂ (by rw [ev_v8, hm1]) (by rw [ev_v5, hm2])).mpr (by rw [ev_v0])
    · rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 11) hTf), ev_v3, ev_v1, ev_v0, ev_l11 hTf]
      exact hall c₁ l₁ m₁ c₂ l₂ m₂ h1 h2

private theorem eval_fouFormUnClause_iff {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (tag : ℕ) (htag : tag ≤ 4) (isQ : Bool) {d : ℕ} {Tf : Var}
    (hTf : WellScopedVar d Tf = true)
    {hws : WellScoped d (fouFormUnClause tag isQ Tf) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (fouFormUnClause tag isQ Tf) hws A env ↔
      ∀ c l m : ℕ,
        ZFSet.pair (vnNat.{0} c) (ZFSet.pair (vnNat.{0} l) (vnNat.{0} m)) ∈ (EvalVar Tf hTf A env).val →
        ZFSet.pair (vnNat.{0} (Nat.pair tag c))
          (ZFSet.pair (vnNat.{0} (l + 1)) (vnNat.{0} (if isQ then m - 1 else m))) ∈ (EvalVar Tf hTf A env).val := by
  unfold fouFormUnClause at hws ⊢
  simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_exN_succ', eval_exN_zero', eval_c_iff']
  constructor
  · intro hall c l m hmem
    let r1 : RankModel δ := ⟨vnNat.{0} c, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let r2 : RankModel δ := ⟨vnNat.{0} l, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let r3 : RankModel δ := ⟨vnNat.{0} m, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    rcases hall r1 r2 r3
      ⟨(eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨c, by rw [ev_v2]⟩,
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨l, by rw [ev_v1]⟩,
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨m, by rw [ev_v0]⟩,
       (eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_liftBy (n := 3) hTf) A _).mpr
        (by rw [ev_v2, ev_v1, ev_v0, ev_l3 hTf]; exact hmem)⟩
      with ⟨cr, lr, mr, htg, hsc, hmb, htr⟩
    have hcr := (eval_fouTagAt_any hωδ tag htag (ws_varAt (by omega)) (ws_varAt (by omega))
      A _ (by rw [ev_v5])).mp htg
    rw [ev_v2] at hcr
    have hlr := (eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hsc
    rw [ev_v4, ev_v1, ← vnNat_succ_eq_insert l] at hlr
    have hmr : mr.val = vnNat.{0} (if isQ then m - 1 else m) := by
      cases isQ
      · simp only [Bool.false_eq_true, ↓reduceIte] at hmb ⊢
        have := (eval_fouEqSetAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hmb
        rwa [ev_v0, ev_v3] at this
      · simp only [↓reduceIte] at hmb ⊢
        have := (eval_predNatAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _ m (by rw [ev_v3])).mp hmb
        rwa [ev_v0] at this
    rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_liftBy (n := 6) hTf), ev_v2, ev_v1, ev_v0, ev_l6 hTf, hcr, hlr, hmr] at htr
    exact htr
  · intro hall r1 r2 r3 ⟨hfc, hfl, hfm, hmem⟩
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hfc with ⟨c, hc⟩
    rw [ev_v2] at hc
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hfl with ⟨l, hl⟩
    rw [ev_v1] at hl
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hfm with ⟨m, hm⟩
    rw [ev_v0] at hm
    rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_liftBy (n := 3) hTf), ev_v2, ev_v1, ev_v0, ev_l3 hTf, hc, hl, hm] at hmem
    let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair tag c), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let lr : RankModel δ := ⟨vnNat.{0} (l + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let mr : RankModel δ := ⟨vnNat.{0} (if isQ then m - 1 else m), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    refine ⟨cr, lr, mr, ?_, ?_, ?_, ?_⟩
    · exact (eval_fouTagAt_any hωδ tag htag (ws_varAt (by omega)) (ws_varAt (by omega))
        A _ (by rw [ev_v5, hc])).mpr (by rw [ev_v2])
    · rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)), ev_v4, ev_v1, hl]
      exact vnNat_succ_eq_insert l
    · cases isQ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval_fouEqSetAt_any (ws_varAt (d := d + 6) (k := 0) (by omega))
          (ws_varAt (d := d + 6) (k := 3) (by omega)), ev_v0, ev_v3, hm]
        simp [mr]
      · simp only [↓reduceIte]
        exact (eval_predNatAt_any (ws_varAt (d := d + 6) (k := 3) (by omega))
          (ws_varAt (d := d + 6) (k := 0) (by omega)) A _ m (by rw [ev_v3, hm])).mpr
          (by rw [ev_v0]; simp [mr])
    · rw [eval_hasTripleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 6) hTf), ev_v2, ev_v1, ev_v0, ev_l6 hTf]
      exact hall c l m hmem

/-- Semantic reflection of `fouSyntaxSpecAt` in every rank model `V_δ` with `ω < δ`. -/
theorem eval_fouSyntaxSpecAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ)
    {d : ℕ} {fc flen mb : Var}
    (hfc : WellScopedVar d fc = true) (hfl : WellScopedVar d flen = true)
    (hmb : WellScopedVar d mb = true)
    {hws : WellScoped d (fouSyntaxSpecAt fc flen mb) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (fouSyntaxSpecAt fc flen mb) hws A env ↔
      ∃ φ : FOUFormula,
        (EvalVar fc hfc A env).val = vnNat.{0} (fouFormulaCode φ) ∧
        (EvalVar flen hfl A env).val = vnNat.{0} φ.len ∧
        (EvalVar mb hmb A env).val = vnNat.{0} (fouMaxBound φ) := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  unfold fouSyntaxSpecAt at hws ⊢
  have hTt := ws_varAt (d := d + 2) (k := 1) (by omega)
  have hTf := ws_varAt (d := d + 2) (k := 0) (by omega)
  have hwTC := fouTermSynClosedAt_ws hTt
  have hwFC := fouFormSynClosedAt_ws hTt hTf
  have hwO := hasTripleAt_ws (ws_liftBy (n := 2) hfc) (ws_liftBy (n := 2) hfl)
    (ws_liftBy (n := 2) hmb) hTf
  rw [eval_allF_iff_any (allF_wellScoped (impF_wellScoped (ws_c hwTC hwFC) hwO)) A env]
  have hFC_iff : ∀ (Ttr Tfr : RankModel δ),
      Eval rankMem (fouFormSynClosedAt (varAt 1) (varAt 0)) hwFC A (pushEnv Tfr (pushEnv Ttr env)) ↔
        FOUFormSynClosed Ttr.val Tfr.val := by
    intro Ttr Tfr
    have hb0 := fouFormBinClause_ws 0 hTt hTf
    have hb1 := fouFormBinClause_ws 1 hTt hTf
    have hu2 := fouFormUnClause_ws 2 false hTf
    have hb3 := fouFormBinClause_ws 3 hTf hTf
    have hu4 := fouFormUnClause_ws 4 true hTf
    have hEqFC : hwFC = ws_c hb0 (ws_c hb1 (ws_c hu2 (ws_c hb3 hu4))) := Subsingleton.elim _ _
    rw [hEqFC]
    unfold fouFormSynClosedAt
    rw [eval_c_any hb0 (ws_c hb1 (ws_c hu2 (ws_c hb3 hu4))) A _,
      eval_c_any hb1 (ws_c hu2 (ws_c hb3 hu4)) A _,
      eval_c_any hu2 (ws_c hb3 hu4) A _,
      eval_c_any hb3 hu4 A _,
      eval_fouFormBinClause_iff hωle 0 (by decide) hTt hTf A _,
      eval_fouFormBinClause_iff hωle 1 (by decide) hTt hTf A _,
      eval_fouFormUnClause_iff hωle 2 (by decide) false hTf A _,
      eval_fouFormBinClause_iff hωle 3 (by decide) hTf hTf A _,
      eval_fouFormUnClause_iff hωle 4 (by decide) true hTf A _]
    simp only [ev_v1, ev_v0, Bool.false_eq_true, ↓reduceIte, FOUFormSynClosed]
  constructor
  · intro hall
    let Ttr : RankModel δ := ⟨fouTermSynTable, fouTermSynTable_mem_ambient hωδ⟩
    let Tfr : RankModel δ := ⟨fouFormSynTable, fouFormSynTable_mem_ambient hωδ⟩
    have h1 := (eval_allF_iff_any (impF_wellScoped (ws_c hwTC hwFC) hwO) A (pushEnv Ttr env)).mp (hall Ttr) Tfr
    have h2 := (eval_impF_iff_any (ws_c hwTC hwFC) hwO A (pushEnv Tfr (pushEnv Ttr env))).mp h1
      ((eval_c_any hwTC hwFC A _).mpr
        ⟨(eval_fouTermSynClosedAt_iff hωle hTt A _).mpr (by rw [ev_v1]; exact fouTermSynClosed_table),
         (hFC_iff Ttr Tfr).mpr fouFormSynClosed_table⟩)
    rw [eval_hasTripleAt_any (ws_liftBy (n := 2) hfc) (ws_liftBy (n := 2) hfl)
      (ws_liftBy (n := 2) hmb) hTf, ev_l2 hfc, ev_l2 hfl, ev_l2 hmb, ev_v0] at h2
    exact mem_fouFormSynTable_any.mp h2
  · rintro ⟨φ, hceq, hleq, hmeq⟩ Ttr
    rw [eval_allF_iff_any (impF_wellScoped (ws_c hwTC hwFC) hwO) A (pushEnv Ttr env)]
    intro Tfr
    rw [eval_impF_iff_any (ws_c hwTC hwFC) hwO A (pushEnv Tfr (pushEnv Ttr env))]
    intro hcl
    rcases (eval_c_any hwTC hwFC A _).mp hcl with ⟨hTC, hFC⟩
    have hTC' := (eval_fouTermSynClosedAt_iff hωle hTt A _).mp hTC
    rw [ev_v1] at hTC'
    have hFC' := (hFC_iff Ttr Tfr).mp hFC
    rw [eval_hasTripleAt_any (ws_liftBy (n := 2) hfc) (ws_liftBy (n := 2) hfl)
      (ws_liftBy (n := 2) hmb) hTf, ev_l2 hfc, ev_l2 hfl, ev_l2 hmb, ev_v0, hceq, hleq, hmeq]
    exact fouFormSynClosed_contains hTC' hFC' φ

/-! ## Section 5: Component 3 — Pure-`{∈}` `FOUTerm` Evaluation (`fouTermEvalAt`) -/

/-- Total evaluation of `FOUTerm` over `(gardenAmbientU h, ∈, gardenUFnAt h eps0)`. -/
noncomputable def FOUEvalTermTot (h : ∃ κ : Ordinal.{0}, TI κ) (va : ZFSet.{0})
    (e : ℕ → ZFSet.{0}) : FOUTerm → ZFSet.{0}
  | .x => va
  | .b i => e i.toNat
  | .u t => gardenUFnAt h eps0 (FOUEvalTermTot h va e t)

/-- Total evaluation of `FOUFormula` over `(gardenAmbientU h, ∈, gardenUFnAt h eps0)`. -/
noncomputable def FOUEvalTot (h : ∃ κ : Ordinal.{0}, TI κ) (va : ZFSet.{0}) :
    FOUFormula → (ℕ → ZFSet.{0}) → Prop
  | .e t₁ t₂, e => FOUEvalTermTot h va e t₁ = FOUEvalTermTot h va e t₂
  | .m t₁ t₂, e => FOUEvalTermTot h va e t₁ ∈ FOUEvalTermTot h va e t₂
  | .n φ, e => ¬ FOUEvalTot h va φ e
  | .c φ ψ, e => FOUEvalTot h va φ e ∧ FOUEvalTot h va ψ e
  | .q φ, e => ∃ y ∈ gardenAmbientU h, FOUEvalTot h va φ (pushNatEnv y e)

theorem fouEvalTermTot_mem (h : ∃ κ : Ordinal.{0}, TI κ) {va : ZFSet.{0}}
    (hva : va ∈ gardenAmbientU h) {e : ℕ → ZFSet.{0}} (he : ∀ k, e k ∈ gardenAmbientU h) :
    ∀ t : FOUTerm, FOUEvalTermTot h va e t ∈ gardenAmbientU h
  | .x => hva
  | .b i => he i.toNat
  | .u _ => gardenUFnAt_mem_ambient h _

theorem fouEvalTermTot_eq (h : ∃ κ : Ordinal.{0}, TI κ) {d : ℕ} (t : FOUTerm)
    (ht : WellScopedFOUTerm d t = true) (va : ZFSet.{0})
    {e : ℕ → ZFSet.{0}} {env : Fin d → ZFSet.{0}}
    (hagree : ∀ i : Fin d, e i.val = env i) :
    FOUEvalTermTot h va e t = FOUNoThetaEvalTerm h t ht va env := by
  induction t with
  | x => rfl
  | b i => exact hagree ⟨i.toNat, of_decide_eq_true ht⟩
  | u t ih => exact congrArg (gardenUFnAt h eps0) (ih ht)

theorem fouEvalTot_iff (h : ∃ κ : Ordinal.{0}, TI κ) {d : ℕ} (φ : FOUFormula)
    (hws : WellScopedFOU d φ = true) (va : ZFSet.{0})
    {e : ℕ → ZFSet.{0}} {env : Fin d → ZFSet.{0}}
    (hagree : ∀ i : Fin d, e i.val = env i) :
    FOUEvalTot h va φ e ↔ FOUNoThetaEval h φ hws va env := by
  induction φ generalizing d e env with
  | e t₁ t₂ =>
      simp only [FOUEvalTot, FOUNoThetaEval]
      rw [fouEvalTermTot_eq h t₁ ((Bool.and_eq_true _ _).mp hws).1 va hagree,
        fouEvalTermTot_eq h t₂ ((Bool.and_eq_true _ _).mp hws).2 va hagree]
  | m t₁ t₂ =>
      simp only [FOUEvalTot, FOUNoThetaEval]
      rw [fouEvalTermTot_eq h t₁ ((Bool.and_eq_true _ _).mp hws).1 va hagree,
        fouEvalTermTot_eq h t₂ ((Bool.and_eq_true _ _).mp hws).2 va hagree]
  | n φ ih =>
      simp only [FOUEvalTot, FOUNoThetaEval]
      exact not_congr (ih hws hagree)
  | c φ ψ ih₁ ih₂ =>
      simp only [FOUEvalTot, FOUNoThetaEval]
      exact and_congr (ih₁ ((Bool.and_eq_true _ _).mp hws).1 hagree)
        (ih₂ ((Bool.and_eq_true _ _).mp hws).2 hagree)
  | q φ ih =>
      simp only [FOUEvalTot, FOUNoThetaEval]
      refine exists_congr fun y => and_congr_right fun _ => ih hws ?_
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact hagree j

private noncomputable def termEvalTable (h : ∃ κ : Ordinal.{0}, TI κ) (va : ZFSet.{0})
    (e : ℕ → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ t : FOUTerm,
      p = ZFSet.pair (vnNat.{0} (fouTermCode t)) (FOUEvalTermTot h va e t))
    (ZFSet.vonNeumann (kappaEps0 h + ((3 : ℕ) : Ordinal.{0})))

private theorem mem_termEvalTable_iff (h : ∃ κ : Ordinal.{0}, TI κ) {va : ZFSet.{0}}
    (hva : va ∈ gardenAmbientU h) {e : ℕ → ZFSet.{0}} (he : ∀ k, e k ∈ gardenAmbientU h)
    {tcv outv : ZFSet.{0}} :
    ZFSet.pair tcv outv ∈ termEvalTable h va e ↔
      ∃ t : FOUTerm, tcv = vnNat.{0} (fouTermCode t) ∧ outv = FOUEvalTermTot h va e t := by
  unfold termEvalTable
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, t, heq⟩
    rcases ZFSet.pair_inj.mp heq with ⟨ht, ho⟩
    exact ⟨t, ht, ho⟩
  · rintro ⟨t, rfl, rfl⟩
    refine ⟨?_, t, rfl⟩
    rw [ZFSet.mem_vonNeumann]
    have ht1 : (vnNat.{0} (fouTermCode t)).rank < kappaEps0 h :=
      lt_trans (rank_vnNat_lt_omega0_loc _) (omega0_lt_kappaEps0 h)
    have ht2 : (FOUEvalTermTot h va e t).rank < kappaEps0 h :=
      ZFSet.mem_vonNeumann.mp (fouEvalTermTot_mem h hva he t)
    exact rank_kpair_lt_of_lt ht1 ht2

private theorem termEvalTable_mem_ambient (h : ∃ κ : Ordinal.{0}, TI κ) {δ : Ordinal.{0}}
    (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ) (va : ZFSet.{0}) (e : ℕ → ZFSet.{0}) :
    termEvalTable h va e ∈ ZFSet.vonNeumann δ := by
  apply mem_ambient_of_rank_le_add_nat hlim hKδ (c := 3)
  rw [ZFSet.rank_le_iff]
  intro p hp
  exact ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1

private def TermEvalClosed (uFn va ρ T : ZFSet.{0}) : Prop :=
  ZFSet.pair (vnNat.{0} 0) va ∈ T ∧
  (∀ (i : ℕ) (v : ZFSet.{0}), GraphMaps ρ (vnNat.{0} i) v →
    ZFSet.pair (vnNat.{0} (Nat.pair 1 i)) v ∈ T) ∧
  (∀ (t : ℕ) (v w : ZFSet.{0}), ZFSet.pair (vnNat.{0} t) v ∈ T →
    GraphMaps uFn v w → ZFSet.pair (vnNat.{0} (Nat.pair 2 t)) w ∈ T)

private theorem termEvalClosed_table (h : ∃ κ : Ordinal.{0}, TI κ) {va : ZFSet.{0}}
    (hva : va ∈ gardenAmbientU h) {e : ℕ → ZFSet.{0}} (he : ∀ k, e k ∈ gardenAmbientU h) :
    TermEvalClosed (gardenUFnGraph h eps0) va (totEnvGraph (gardenAmbientU h) e)
      (termEvalTable h va e) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (mem_termEvalTable_iff h hva he).mpr ⟨.x, by simp only [fouTermCode]; exact congrArg vnNat.{0} (by decide : 0 = Nat.pair 0 0), rfl⟩
  · intro i v hgv
    have hv := (graphMaps_totEnvGraph_vnNat_iff he i v).mp hgv
    subst hv
    exact (mem_termEvalTable_iff h hva he).mpr
      ⟨.b (fouIndexOfNat i), by simp [fouTermCode, fouIndexOfNat_toNat],
        by simp [FOUEvalTermTot, fouIndexOfNat_toNat]⟩
  · intro t v w hmem hgu
    rcases (mem_termEvalTable_iff h hva he).mp hmem with ⟨tm, ht, hv⟩
    have ht' : t = fouTermCode tm := vnNat_injective ht
    subst ht'; subst hv
    have hw := ((graphMaps_gardenUFnGraph_iff h le_rfl).mp hgu).2
    subst hw
    exact (mem_termEvalTable_iff h hva he).mpr ⟨.u tm, rfl, rfl⟩

def termEvalClosedAt (uFn va ρ T : Var) : Formula :=
  .c (.q (.c (zeroAt (varAt 0)) (hasPairAt (varAt 0) (liftVar va) (liftVar T))))
    (.c (allN 3 (impF
          (.c (isFiniteOrdAt (varAt 2))
            (.c (fouTagAt 1 (varAt 2) (varAt 1))
              (graphMapsAt (liftBy 3 ρ) (varAt 2) (varAt 0))))
          (hasPairAt (varAt 1) (varAt 0) (liftBy 3 T))))
      (allN 4 (impF
        (.c (isFiniteOrdAt (varAt 3))
          (.c (hasPairAt (varAt 3) (varAt 1) (liftBy 4 T))
            (.c (fouTagAt 2 (varAt 3) (varAt 2))
              (graphMapsAt (liftBy 4 uFn) (varAt 1) (varAt 0)))))
        (hasPairAt (varAt 2) (varAt 0) (liftBy 4 T)))))

/-- Pure-`{∈}` minimal-closure `FOUTerm` evaluator. -/
def fouTermEvalAt (uFn va tc ρ out : Var) : Formula :=
  allF (impF
    (termEvalClosedAt (liftVar uFn) (liftVar va) (liftVar ρ) (varAt 0))
    (hasPairAt (liftVar tc) (liftVar out) (varAt 0)))

private theorem termEvalClosedAt_ws {d : ℕ} {uFn va ρ T : Var}
    (hu : WellScopedVar d uFn = true) (hva : WellScopedVar d va = true)
    (hρ : WellScopedVar d ρ = true) (hT : WellScopedVar d T = true) :
    WellScoped d (termEvalClosedAt uFn va ρ T) = true := by
  unfold termEvalClosedAt
  refine ws_c ?_ (ws_c ?_ ?_)
  · exact ws_q (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
      (hasPairAt_wellScoped (ws_varAt (by omega)) (liftVar_wellScoped hva) (liftVar_wellScoped hT)))
  · exact ws_allN (n := 3) (impF_wellScoped
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (fouTagAt_ws 1 (ws_varAt (by omega)) (ws_varAt (by omega)))
          (graphMapsAt_wellScoped (ws_liftBy (n := 3) hρ) (ws_varAt (by omega)) (ws_varAt (by omega)))))
      (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hT)))
  · exact ws_allN (n := 4) (impF_wellScoped
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT))
          (ws_c (fouTagAt_ws 2 (ws_varAt (by omega)) (ws_varAt (by omega)))
            (graphMapsAt_wellScoped (ws_liftBy (n := 4) hu) (ws_varAt (by omega)) (ws_varAt (by omega))))))
      (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT)))

theorem fouTermEvalAt_wellScoped {d : ℕ} {uFn va tc ρ out : Var}
    (hu : WellScopedVar d uFn = true) (hva : WellScopedVar d va = true)
    (htc : WellScopedVar d tc = true) (hρ : WellScopedVar d ρ = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (fouTermEvalAt uFn va tc ρ out) = true :=
  allF_wellScoped (impF_wellScoped
    (termEvalClosedAt_ws (liftVar_wellScoped hu) (liftVar_wellScoped hva)
      (liftVar_wellScoped hρ) (ws_varAt (d := d + 1) (k := 0) (by omega)))
    (hasPairAt_wellScoped (liftVar_wellScoped htc) (liftVar_wellScoped ho)
      (ws_varAt (d := d + 1) (k := 0) (by omega))))

theorem fouTermEvalAt_len_le {d : ℕ} {uFn va tc ρ out : Var}
    (hu : WellScopedVar d uFn = true) (hva : WellScopedVar d va = true)
    (htc : WellScopedVar d tc = true) (hρ : WellScopedVar d ρ = true)
    (ho : WellScopedVar d out = true) :
    (fouTermEvalAt uFn va tc ρ out).len ≤ 45000 + 1500 * d := by
  unfold fouTermEvalAt termEvalClosedAt
  simp only [allF_len, allN_len, impF_len, formula_len_q, formula_len_c]
  have h1 := zeroAt_len_le (ws_varAt (d := d + 2) (k := 0) (by omega))
  have h2 := hasPairAt_len_le (ws_varAt (d := d + 2) (k := 0) (by omega))
    (liftVar_wellScoped (liftVar_wellScoped hva)) (liftVar_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega)))
  have h3 := isFiniteOrdAt_len_le (ws_varAt (d := d + 4) (k := 2) (by omega))
  have h4 := fouTagAt_len_le 1 (ws_varAt (d := d + 4) (k := 2) (by omega))
    (ws_varAt (d := d + 4) (k := 1) (by omega))
  have h5 := graphMapsAt_len_le (ws_liftBy (n := 3) (liftVar_wellScoped hρ))
    (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have h6 := hasPairAt_len_le (ws_varAt (d := d + 4) (k := 1) (by omega))
    (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_liftBy (n := 3) (ws_varAt (d := d + 1) (k := 0) (by omega)))
  have h7 := isFiniteOrdAt_len_le (ws_varAt (d := d + 5) (k := 3) (by omega))
  have h8 := hasPairAt_len_le (ws_varAt (d := d + 5) (k := 3) (by omega))
    (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_liftBy (n := 4) (ws_varAt (d := d + 1) (k := 0) (by omega)))
  have h9 := fouTagAt_len_le 2 (ws_varAt (d := d + 5) (k := 3) (by omega))
    (ws_varAt (d := d + 5) (k := 2) (by omega))
  have h10 := graphMapsAt_len_le (ws_liftBy (n := 4) (liftVar_wellScoped hu))
    (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega))
  have h11 := hasPairAt_len_le (ws_varAt (d := d + 5) (k := 2) (by omega))
    (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_liftBy (n := 4) (ws_varAt (d := d + 1) (k := 0) (by omega)))
  have h12 := hasPairAt_len_le (liftVar_wellScoped htc) (liftVar_wellScoped ho)
    (ws_varAt (d := d + 1) (k := 0) (by omega))
  omega

private theorem eval_termEvalClosedAt_iff {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {uFn va ρ T : Var}
    (hu : WellScopedVar d uFn = true) (hva : WellScopedVar d va = true)
    (hρ : WellScopedVar d ρ = true) (hT : WellScopedVar d T = true)
    {hws : WellScoped d (termEvalClosedAt uFn va ρ T) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (termEvalClosedAt uFn va ρ T) hws A env ↔
      TermEvalClosed (EvalVar uFn hu A env).val (EvalVar va hva A env).val
        (EvalVar ρ hρ A env).val (EvalVar T hT A env).val := by
  unfold termEvalClosedAt at hws ⊢
  have hwX := ws_q (ws_c (zeroAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega)))
    (hasPairAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega))
      (liftVar_wellScoped hva) (liftVar_wellScoped hT)))
  have hwB := ws_allN (n := 3) (impF_wellScoped
    (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega)))
      (ws_c (fouTagAt_ws 1 (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega)))
        (graphMapsAt_wellScoped (ws_liftBy (n := 3) hρ) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega)))))
    (hasPairAt_wellScoped (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_liftBy (n := 3) hT)))
  have hwU := ws_allN (n := 4) (impF_wellScoped
    (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 4) (k := 3) (by omega)))
      (ws_c (hasPairAt_wellScoped (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_liftBy (n := 4) hT))
        (ws_c (fouTagAt_ws 2 (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega)))
          (graphMapsAt_wellScoped (ws_liftBy (n := 4) hu) (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))))))
    (hasPairAt_wellScoped (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) hT)))
  rw [eval_c_any hwX (ws_c hwB hwU) A env, eval_c_any hwB hwU A env]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [Eval]
    constructor
    · rintro ⟨z0, hz0, hp⟩
      rw [eval_zeroAt_any (ws_varAt (by omega)), ev_v0] at hz0
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (liftVar_wellScoped hva) (liftVar_wellScoped hT),
        ev_v0, ev_l1 hva, ev_l1 hT, hz0, ← vnNat_zero] at hp
      exact hp
    · intro hp
      let z0 : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωδ 0⟩
      refine ⟨z0, ?_, ?_⟩
      · rw [eval_zeroAt_any (ws_varAt (by omega)), ev_v0]; exact vnNat_zero
      · rw [eval_hasPairAt_any (ws_varAt (by omega)) (liftVar_wellScoped hva) (liftVar_wellScoped hT),
          ev_v0, ev_l1 hva, ev_l1 hT]
        exact hp
  · simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_c_iff']
    constructor
    · intro hall i v hgv
      let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωδ i⟩
      let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 1 i), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
      let vr : RankModel δ := ⟨v, mem_ambient_of_graphMaps_loc hgv⟩
      have hr := hall ir cr vr
        ⟨(eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨i, by rw [ev_v2]⟩,
         (eval_fouTagAt_any hωδ 1 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega))
           A _ (by rw [ev_v2])).mpr (by rw [ev_v1]),
         (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hρ) (ws_varAt (by omega))
           (ws_varAt (by omega)) A _).mpr (by rw [ev_l3 hρ, ev_v2, ev_v0]; exact hgv)⟩
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hT),
        ev_v1, ev_v0, ev_l3 hT] at hr
      exact hr
    · intro hall ir cr vr ⟨hfi, htg, hgv⟩
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hfi with ⟨i, hi⟩
      rw [ev_v2] at hi
      have hc := (eval_fouTagAt_any hωδ 1 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega))
        A _ (by rw [ev_v2, hi])).mp htg
      rw [ev_v1] at hc
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hρ) (ws_varAt (by omega))
        (ws_varAt (by omega)), ev_l3 hρ, ev_v2, ev_v0, hi] at hgv
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hT),
        ev_v1, ev_v0, ev_l3 hT, hc]
      exact hall i vr.val hgv
  · simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_c_iff']
    constructor
    · intro hall t v w hmem hgu
      let tr : RankModel δ := ⟨vnNat.{0} t, vnNat_mem_vonNeumann_of_omega0_le hωδ t⟩
      let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 2 t), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
      let vr : RankModel δ := ⟨v, mem_ambient_of_pair_mem
        ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar T hT A env).property hmem)⟩
      let wr : RankModel δ := ⟨w, mem_ambient_of_graphMaps_loc hgu⟩
      have hr := hall tr cr vr wr
        ⟨(eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨t, by rw [ev_v3]⟩,
         (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT) A _).mpr
           (by rw [ev_v3, ev_v1, ev_l4 hT]; exact hmem),
         (eval_fouTagAt_any hωδ 2 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega))
           A _ (by rw [ev_v3])).mpr (by rw [ev_v2]),
         (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 4) hu) (ws_varAt (by omega))
           (ws_varAt (by omega)) A _).mpr (by rw [ev_l4 hu, ev_v1, ev_v0]; exact hgu)⟩
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT),
        ev_v2, ev_v0, ev_l4 hT] at hr
      exact hr
    · intro hall tr cr vr wr ⟨hft, hmem, htg, hgu⟩
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hft with ⟨t, ht⟩
      rw [ev_v3] at ht
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT),
        ev_v3, ev_v1, ev_l4 hT, ht] at hmem
      have hc := (eval_fouTagAt_any hωδ 2 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega))
        A _ (by rw [ev_v3, ht])).mp htg
      rw [ev_v2] at hc
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 4) hu) (ws_varAt (by omega))
        (ws_varAt (by omega)), ev_l4 hu, ev_v1, ev_v0] at hgu
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT),
        ev_v2, ev_v0, ev_l4 hT, hc]
      exact hall t vr.val wr.val hmem hgu

private theorem eval_fouTermEvalAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {uFn va tc ρ out : Var}
    (hu : WellScopedVar d uFn = true) (hva : WellScopedVar d va = true)
    (htc : WellScopedVar d tc = true) (hρ : WellScopedVar d ρ = true)
    (ho : WellScopedVar d out = true)
    {hws : WellScoped d (fouTermEvalAt uFn va tc ρ out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (huEq : (EvalVar uFn hu A env).val = gardenUFnGraph h eps0)
    (hvaMem : (EvalVar va hva A env).val ∈ gardenAmbientU h)
    {e : ℕ → ZFSet.{0}} (he : ∀ k, e k ∈ gardenAmbientU h)
    (hρEq : (EvalVar ρ hρ A env).val = totEnvGraph (gardenAmbientU h) e) :
    Eval rankMem (fouTermEvalAt uFn va tc ρ out) hws A env ↔
      ∃ t : FOUTerm,
        (EvalVar tc htc A env).val = vnNat.{0} (fouTermCode t) ∧
        (EvalVar out ho A env).val = FOUEvalTermTot h (EvalVar va hva A env).val e t := by
  have hωle : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hlim
  unfold fouTermEvalAt at hws ⊢
  have hwC := termEvalClosedAt_ws (liftVar_wellScoped hu) (liftVar_wellScoped hva)
    (liftVar_wellScoped hρ) (ws_varAt (d := d + 1) (k := 0) (by omega))
  have hwO := hasPairAt_wellScoped (liftVar_wellScoped htc) (liftVar_wellScoped ho)
    (ws_varAt (d := d + 1) (k := 0) (by omega))
  rw [eval_allF_iff_any (impF_wellScoped hwC hwO) A env]
  constructor
  · intro hall
    let Tr : RankModel δ := ⟨termEvalTable h (EvalVar va hva A env).val e,
      termEvalTable_mem_ambient h hlim hKδ _ e⟩
    have h1 := (eval_impF_iff_any hwC hwO A (pushEnv Tr env)).mp (hall Tr)
      ((eval_termEvalClosedAt_iff hωle (liftVar_wellScoped hu) (liftVar_wellScoped hva)
        (liftVar_wellScoped hρ) (ws_varAt (by omega)) A _).mpr (by
          rw [ev_l1 hu, ev_l1 hva, ev_l1 hρ, ev_v0, huEq, hρEq]
          exact termEvalClosed_table h hvaMem he))
    rw [eval_hasPairAt_any (liftVar_wellScoped htc) (liftVar_wellScoped ho) (ws_varAt (by omega)),
      ev_l1 htc, ev_l1 ho, ev_v0] at h1
    exact (mem_termEvalTable_iff h hvaMem he).mp h1
  · rintro ⟨t, htEq, hoEq⟩ Tr
    rw [eval_impF_iff_any hwC hwO A (pushEnv Tr env)]
    intro hcl
    have hcl' := (eval_termEvalClosedAt_iff hωle (liftVar_wellScoped hu) (liftVar_wellScoped hva)
      (liftVar_wellScoped hρ) (ws_varAt (by omega)) A _).mp hcl
    rw [ev_l1 hu, ev_l1 hva, ev_l1 hρ, ev_v0, huEq, hρEq] at hcl'
    rw [eval_hasPairAt_any (liftVar_wellScoped htc) (liftVar_wellScoped ho) (ws_varAt (by omega)),
      ev_l1 htc, ev_l1 ho, ev_v0, htEq, hoEq]
    have hU : gardenU h eps0 = gardenAmbientU h := by
      rw [gardenU, gardenAmbientU, inaccOrd_eps0_eq_kappaEps0]
    have hcl_contains : ∀ tm : FOUTerm,
        ZFSet.pair (vnNat.{0} (fouTermCode tm)) (FOUEvalTermTot h (EvalVar va hva A env).val e tm) ∈ Tr.val := by
      intro tm
      induction tm with
      | x =>
          have h0 : Nat.pair 0 0 = 0 := by decide
          simpa only [fouTermCode, h0, FOUEvalTermTot] using hcl'.1
      | b i =>
          exact hcl'.2.1 i.toNat (e i.toNat) ((graphMaps_totEnvGraph_vnNat_iff he i.toNat _).mpr rfl)
      | u s ih =>
          have hgu : GraphMaps (gardenUFnGraph h eps0) (FOUEvalTermTot h (EvalVar va hva A env).val e s)
              (gardenUFnAt h eps0 (FOUEvalTermTot h (EvalVar va hva A env).val e s)) := by
            apply (graphMaps_gardenUFnGraph_iff h le_rfl).mpr
            exact ⟨by rw [hU]; exact fouEvalTermTot_mem h hvaMem he s, rfl⟩
          exact hcl'.2.2 (fouTermCode s) _ _ ih hgu
    exact hcl_contains t

/-! ## Section 6: Component 4 — Pure-`{∈}` Signed Minimal-Closure Satisfaction (`fouSatAt`) -/

private def FOUTermValidCode (c : ℕ) : Prop := ∃ t : FOUTerm, c = fouTermCode t
private def FOUValidCode (c : ℕ) : Prop := ∃ φ : FOUFormula, c = fouFormulaCode φ

private theorem fouValid_e_iff {t₁ t₂ : ℕ} :
    FOUValidCode (Nat.pair 0 (Nat.pair t₁ t₂)) ↔ FOUTermValidCode t₁ ∧ FOUTermValidCode t₂ := by
  constructor
  · rintro ⟨φ, hφ⟩
    cases φ with
    | e s₁ s₂ =>
        rcases nat_pair_inj_loc (nat_pair_inj_loc hφ).2 with ⟨h1, h2⟩
        exact ⟨⟨s₁, h1⟩, ⟨s₂, h2⟩⟩
    | m _ _ | n _ | c _ _ | q _ => have := (nat_pair_inj_loc hφ).1; omega
  · rintro ⟨⟨s₁, rfl⟩, ⟨s₂, rfl⟩⟩; exact ⟨.e s₁ s₂, rfl⟩

private theorem fouValid_m_iff {t₁ t₂ : ℕ} :
    FOUValidCode (Nat.pair 1 (Nat.pair t₁ t₂)) ↔ FOUTermValidCode t₁ ∧ FOUTermValidCode t₂ := by
  constructor
  · rintro ⟨φ, hφ⟩
    cases φ with
    | m s₁ s₂ =>
        rcases nat_pair_inj_loc (nat_pair_inj_loc hφ).2 with ⟨h1, h2⟩
        exact ⟨⟨s₁, h1⟩, ⟨s₂, h2⟩⟩
    | e _ _ | n _ | c _ _ | q _ => have := (nat_pair_inj_loc hφ).1; omega
  · rintro ⟨⟨s₁, rfl⟩, ⟨s₂, rfl⟩⟩; exact ⟨.m s₁ s₂, rfl⟩

private theorem fouValid_n_iff {p : ℕ} :
    FOUValidCode (Nat.pair 2 p) ↔ FOUValidCode p := by
  constructor
  · rintro ⟨φ, hφ⟩
    cases φ with
    | n ψ => exact ⟨ψ, (nat_pair_inj_loc hφ).2⟩
    | e _ _ | m _ _ | c _ _ | q _ => have := (nat_pair_inj_loc hφ).1; omega
  · rintro ⟨ψ, rfl⟩; exact ⟨.n ψ, rfl⟩

private theorem fouValid_c_iff {p q : ℕ} :
    FOUValidCode (Nat.pair 3 (Nat.pair p q)) ↔ FOUValidCode p ∧ FOUValidCode q := by
  constructor
  · rintro ⟨φ, hφ⟩
    cases φ with
    | c ψ₁ ψ₂ =>
        rcases nat_pair_inj_loc (nat_pair_inj_loc hφ).2 with ⟨h1, h2⟩
        exact ⟨⟨ψ₁, h1⟩, ⟨ψ₂, h2⟩⟩
    | e _ _ | m _ _ | n _ | q _ => have := (nat_pair_inj_loc hφ).1; omega
  · rintro ⟨⟨ψ₁, rfl⟩, ⟨ψ₂, rfl⟩⟩; exact ⟨.c ψ₁ ψ₂, rfl⟩

private theorem fouValid_q_iff {p : ℕ} :
    FOUValidCode (Nat.pair 4 p) ↔ FOUValidCode p := by
  constructor
  · rintro ⟨φ, hφ⟩
    cases φ with
    | q ψ => exact ⟨ψ, (nat_pair_inj_loc hφ).2⟩
    | e _ _ | m _ _ | n _ | c _ _ => have := (nat_pair_inj_loc hφ).1; omega
  · rintro ⟨ψ, rfl⟩; exact ⟨.q ψ, rfl⟩

private def FOUEvalCode (h : ∃ κ : Ordinal.{0}, TI κ) (va : ZFSet.{0})
    (c : ℕ) (ρ : ZFSet.{0}) : Prop :=
  ∃ (φ : FOUFormula) (e : ℕ → ZFSet.{0}),
    (∀ k, e k ∈ gardenAmbientU h) ∧
    c = fouFormulaCode φ ∧
    ρ = totEnvGraph (gardenAmbientU h) e ∧
    FOUEvalTot h va φ e

private theorem fouEvalCode_iff (h : ∃ κ : Ordinal.{0}, TI κ) {va : ZFSet.{0}}
    {φ : FOUFormula} {e : ℕ → ZFSet.{0}} (he : ∀ k, e k ∈ gardenAmbientU h) :
    FOUEvalCode h va (fouFormulaCode φ) (totEnvGraph (gardenAmbientU h) e) ↔
      FOUEvalTot h va φ e := by
  constructor
  · rintro ⟨φ', e', he', hc, hρ, hev⟩
    have hφ : φ' = φ := fouFormulaCode_injective hc.symm
    subst hφ
    have heeq : e' = e := by
      funext k
      have h1 : GraphMaps (totEnvGraph (gardenAmbientU h) e') (vnNat.{0} k) (e' k) :=
        (graphMaps_totEnvGraph_vnNat_iff he' k (e' k)).mpr rfl
      rw [← hρ] at h1
      exact (graphMaps_totEnvGraph_vnNat_iff he k (e' k)).mp h1
    rwa [← heeq]
  · intro hev; exact ⟨φ, e, he, rfl, rfl, hev⟩

private def FOUClosed (h : ∃ κ : Ordinal.{0}, TI κ) (va G : ZFSet.{0}) : Prop :=
  (∀ (t₁ t₂ : FOUTerm) (e : ℕ → ZFSet.{0}), (∀ k, e k ∈ gardenAmbientU h) →
    let ρ := totEnvGraph (gardenAmbientU h) e
    let c := Nat.pair 0 (Nat.pair (fouTermCode t₁) (fouTermCode t₂))
    (FOUEvalTermTot h va e t₁ = FOUEvalTermTot h va e t₂ → signedEntry 1 c ρ ∈ G) ∧
    (FOUEvalTermTot h va e t₁ ≠ FOUEvalTermTot h va e t₂ → signedEntry 0 c ρ ∈ G)) ∧
  (∀ (t₁ t₂ : FOUTerm) (e : ℕ → ZFSet.{0}), (∀ k, e k ∈ gardenAmbientU h) →
    let ρ := totEnvGraph (gardenAmbientU h) e
    let c := Nat.pair 1 (Nat.pair (fouTermCode t₁) (fouTermCode t₂))
    (FOUEvalTermTot h va e t₁ ∈ FOUEvalTermTot h va e t₂ → signedEntry 1 c ρ ∈ G) ∧
    (FOUEvalTermTot h va e t₁ ∉ FOUEvalTermTot h va e t₂ → signedEntry 0 c ρ ∈ G)) ∧
  (∀ (p : ℕ) (ρ : ZFSet.{0}), IsTotEnv (gardenAmbientU h) ρ →
    (signedEntry 0 p ρ ∈ G → signedEntry 1 (Nat.pair 2 p) ρ ∈ G) ∧
    (signedEntry 1 p ρ ∈ G → signedEntry 0 (Nat.pair 2 p) ρ ∈ G)) ∧
  (∀ (p q : ℕ) (ρ : ZFSet.{0}), IsTotEnv (gardenAmbientU h) ρ →
    (signedEntry 1 p ρ ∈ G → signedEntry 1 q ρ ∈ G →
      signedEntry 1 (Nat.pair 3 (Nat.pair p q)) ρ ∈ G) ∧
    (signedEntry 0 p ρ ∈ G → signedEntry 0 (Nat.pair 3 (Nat.pair p q)) ρ ∈ G) ∧
    (signedEntry 0 q ρ ∈ G → signedEntry 0 (Nat.pair 3 (Nat.pair p q)) ρ ∈ G)) ∧
  (∀ (p : ℕ) (ρ : ZFSet.{0}), IsTotEnv (gardenAmbientU h) ρ →
    ((∃ y ρ', IsTotEnvPush (gardenAmbientU h) ρ y ρ' ∧ signedEntry 1 p ρ' ∈ G) →
      signedEntry 1 (Nat.pair 4 p) ρ ∈ G) ∧
    ((∀ y ρ', IsTotEnvPush (gardenAmbientU h) ρ y ρ' → signedEntry 0 p ρ' ∈ G) →
      signedEntry 0 (Nat.pair 4 p) ρ ∈ G))

private theorem fouClosed_contains_signed (h : ∃ κ : Ordinal.{0}, TI κ) {va G : ZFSet.{0}}
    (hG : FOUClosed h va G) :
    ∀ (φ : FOUFormula) (e : ℕ → ZFSet.{0}), (∀ k, e k ∈ gardenAmbientU h) →
      (FOUEvalTot h va φ e → signedEntry 1 (fouFormulaCode φ) (totEnvGraph (gardenAmbientU h) e) ∈ G) ∧
      (¬ FOUEvalTot h va φ e → signedEntry 0 (fouFormulaCode φ) (totEnvGraph (gardenAmbientU h) e) ∈ G) := by
  intro φ
  induction φ with
  | e t₁ t₂ => intro e he; exact hG.1 t₁ t₂ e he
  | m t₁ t₂ => intro e he; exact hG.2.1 t₁ t₂ e he
  | n p ih =>
      intro e he
      have hcl := hG.2.2.1 (fouFormulaCode p) (totEnvGraph (gardenAmbientU h) e) (isTotEnv_totEnvGraph he)
      have hih := ih e he
      exact ⟨fun hnp => hcl.1 (hih.2 hnp), fun hnnp => hcl.2 (hih.1 (Classical.not_not.mp hnnp))⟩
  | c p q ihp ihq =>
      intro e he
      have hcl := hG.2.2.2.1 (fouFormulaCode p) (fouFormulaCode q) (totEnvGraph (gardenAmbientU h) e) (isTotEnv_totEnvGraph he)
      have hp := ihp e he
      have hq := ihq e he
      refine ⟨fun ⟨hpe, hqe⟩ => hcl.1 (hp.1 hpe) (hq.1 hqe), fun hn => ?_⟩
      by_cases hpe : FOUEvalTot h va p e
      · exact hcl.2.2 (hq.2 (fun hqe => hn ⟨hpe, hqe⟩))
      · exact hcl.2.1 (hp.2 hpe)
  | q p ih =>
      intro e he
      have hcl := hG.2.2.2.2 (fouFormulaCode p) (totEnvGraph (gardenAmbientU h) e) (isTotEnv_totEnvGraph he)
      constructor
      · rintro ⟨y, hyA, hp⟩
        exact hcl.1 ⟨y, totEnvGraph (gardenAmbientU h) (pushNatEnv y e),
          (isTotEnvPush_totEnvGraph_iff he hyA).mpr rfl,
          (ih (pushNatEnv y e) (fun k => by cases k <;> simp [pushNatEnv, hyA, he])).1 hp⟩
      · intro hnex
        refine hcl.2 fun y ρ' hpush => ?_
        have hyA : y ∈ gardenAmbientU h := hpush.2.1
        rw [(isTotEnvPush_totEnvGraph_iff he hyA).mp hpush]
        exact (ih (pushNatEnv y e) (fun k => by cases k <;> simp [pushNatEnv, hyA, he])).2
          (fun hp => hnex ⟨y, hyA, hp⟩)

private theorem fouClosed_signedTableValid (h : ∃ κ : Ordinal.{0}, TI κ) (va : ZFSet.{0}) :
    FOUClosed h va (signedTableValid (gardenAmbientU h) FOUValidCode (FOUEvalCode h va)) := by
  set A := gardenAmbientU h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ e he
    have hρ : IsTotEnv A (totEnvGraph A e) := isTotEnv_totEnvGraph he
    constructor
    · intro heq
      rw [signedEntry_mem_signedTableValid_iff hρ]
      exact Or.inl ⟨⟨.e t₁ t₂, rfl⟩, Or.inl ⟨rfl, (fouEvalCode_iff h (φ := .e t₁ t₂) he).mpr heq⟩⟩
    · intro hne
      rw [signedEntry_mem_signedTableValid_iff hρ]
      exact Or.inl ⟨⟨.e t₁ t₂, rfl⟩, Or.inr ⟨rfl, fun hc => hne ((fouEvalCode_iff h (φ := .e t₁ t₂) he).mp hc)⟩⟩
  · intro t₁ t₂ e he
    have hρ : IsTotEnv A (totEnvGraph A e) := isTotEnv_totEnvGraph he
    constructor
    · intro hm
      rw [signedEntry_mem_signedTableValid_iff hρ]
      exact Or.inl ⟨⟨.m t₁ t₂, rfl⟩, Or.inl ⟨rfl, (fouEvalCode_iff h (φ := .m t₁ t₂) he).mpr hm⟩⟩
    · intro hnm
      rw [signedEntry_mem_signedTableValid_iff hρ]
      exact Or.inl ⟨⟨.m t₁ t₂, rfl⟩, Or.inr ⟨rfl, fun hc => hnm ((fouEvalCode_iff h (φ := .m t₁ t₂) he).mp hc)⟩⟩
  · intro p ρ hρ
    have he : ∀ k, envOfTotEnv hρ k ∈ A := fun k => (envOfTotEnv_spec hρ k).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    by_cases hv : FOUValidCode p
    · rcases hv with ⟨φ, rfl⟩
      constructor
      · intro h0
        rw [signedEntry_mem_signedTableValid_iff hρ] at h0 ⊢
        rcases h0 with ⟨_, ⟨h10, _⟩ | ⟨_, hnp⟩⟩ | ⟨hnv, _⟩
        · omega
        · left; refine ⟨⟨.n φ, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [hρeq] at hnp ⊢
          exact (fouEvalCode_iff h (φ := .n φ) he).mpr (fun hp => hnp ((fouEvalCode_iff h he).mpr hp))
        · exact (hnv ⟨φ, rfl⟩).elim
      · intro h1
        rw [signedEntry_mem_signedTableValid_iff hρ] at h1 ⊢
        rcases h1 with ⟨_, ⟨_, hp⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
        · left; refine ⟨⟨.n φ, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [hρeq] at hp ⊢
          intro hneg
          exact ((fouEvalCode_iff h (φ := .n φ) he).mp hneg) ((fouEvalCode_iff h he).mp hp)
        · omega
        · exact (hnv ⟨φ, rfl⟩).elim
    · have hnv : ¬ FOUValidCode (Nat.pair 2 p) := fun hv' => hv (fouValid_n_iff.mp hv')
      constructor <;> intro _ <;> rw [signedEntry_mem_signedTableValid_iff hρ]
      · exact Or.inr ⟨hnv, Or.inr rfl⟩
      · exact Or.inr ⟨hnv, Or.inl rfl⟩
  · intro p q ρ hρ
    have he : ∀ k, envOfTotEnv hρ k ∈ A := fun k => (envOfTotEnv_spec hρ k).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    by_cases hv : FOUValidCode p ∧ FOUValidCode q
    · rcases hv with ⟨⟨φ, rfl⟩, ⟨ψ, rfl⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro h1 h2
        rw [signedEntry_mem_signedTableValid_iff hρ] at h1 h2 ⊢
        rcases h1 with ⟨_, ⟨_, hp⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
        · rcases h2 with ⟨_, ⟨_, hq⟩ | ⟨h02, _⟩⟩ | ⟨hnv2, _⟩
          · left; refine ⟨⟨.c φ ψ, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
            rw [hρeq] at hp hq ⊢
            exact (fouEvalCode_iff h (φ := .c φ ψ) he).mpr
              ⟨(fouEvalCode_iff h he).mp hp, (fouEvalCode_iff h he).mp hq⟩
          · omega
          · exact (hnv2 ⟨ψ, rfl⟩).elim
        · omega
        · exact (hnv ⟨φ, rfl⟩).elim
      · intro h0
        rw [signedEntry_mem_signedTableValid_iff hρ] at h0 ⊢
        rcases h0 with ⟨_, ⟨h10, _⟩ | ⟨_, hnp⟩⟩ | ⟨hnv, _⟩
        · omega
        · left; refine ⟨⟨.c φ ψ, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [hρeq] at hnp ⊢
          intro hc; exact hnp ((fouEvalCode_iff h he).mpr ((fouEvalCode_iff h (φ := .c φ ψ) he).mp hc).1)
        · exact (hnv ⟨φ, rfl⟩).elim
      · intro h0
        rw [signedEntry_mem_signedTableValid_iff hρ] at h0 ⊢
        rcases h0 with ⟨_, ⟨h10, _⟩ | ⟨_, hnq⟩⟩ | ⟨hnv, _⟩
        · omega
        · left; refine ⟨⟨.c φ ψ, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [hρeq] at hnq ⊢
          intro hc; exact hnq ((fouEvalCode_iff h he).mpr ((fouEvalCode_iff h (φ := .c φ ψ) he).mp hc).2)
        · exact (hnv ⟨ψ, rfl⟩).elim
    · have hnv : ¬ FOUValidCode (Nat.pair 3 (Nat.pair p q)) := fun hv' => hv (fouValid_c_iff.mp hv')
      refine ⟨fun _ _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> rw [signedEntry_mem_signedTableValid_iff hρ]
      · exact Or.inr ⟨hnv, Or.inr rfl⟩
      · exact Or.inr ⟨hnv, Or.inl rfl⟩
      · exact Or.inr ⟨hnv, Or.inl rfl⟩
  · intro p ρ hρ
    have he : ∀ k, envOfTotEnv hρ k ∈ A := fun k => (envOfTotEnv_spec hρ k).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    by_cases hv : FOUValidCode p
    · rcases hv with ⟨φ, rfl⟩
      constructor
      · rintro ⟨y, ρ', hpush, h1⟩
        have hyA : y ∈ A := hpush.2.1
        have hρ' : IsTotEnv A ρ' := hpush.2.2.1
        rw [hρeq] at hpush
        have hρ'eq := (isTotEnvPush_totEnvGraph_iff he hyA).mp hpush
        have he' : ∀ k, pushNatEnv y (envOfTotEnv hρ) k ∈ A := fun k => by
          cases k with
          | zero => exact hyA
          | succ j => exact he j
        rw [signedEntry_mem_signedTableValid_iff hρ'] at h1
        rw [signedEntry_mem_signedTableValid_iff hρ]
        rcases h1 with ⟨_, ⟨_, hp⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
        · left; refine ⟨⟨.q φ, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [hρ'eq] at hp; rw [hρeq]
          exact (fouEvalCode_iff h (φ := .q φ) he).mpr ⟨y, hyA, (fouEvalCode_iff h he').mp hp⟩
        · omega
        · exact (hnv ⟨φ, rfl⟩).elim
      · intro hall
        rw [signedEntry_mem_signedTableValid_iff hρ]
        left; refine ⟨⟨.q φ, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
        rw [hρeq]
        intro hex
        rcases (fouEvalCode_iff h (φ := .q φ) he).mp hex with ⟨y, hyA, hpy⟩
        have he' : ∀ k, pushNatEnv y (envOfTotEnv hρ) k ∈ A := fun k => by
          cases k with
          | zero => exact hyA
          | succ j => exact he j
        have hpush : IsTotEnvPush A ρ y (totEnvGraph A (pushNatEnv y (envOfTotEnv hρ))) := by
          have h1 := (isTotEnvPush_totEnvGraph_iff he hyA).mpr rfl
          rwa [← hρeq] at h1
        have h0 := hall y (totEnvGraph A (pushNatEnv y (envOfTotEnv hρ))) hpush
        rw [signedEntry_mem_signedTableValid_iff (isTotEnv_totEnvGraph (A := A) he')] at h0
        rcases h0 with ⟨_, ⟨h10, _⟩ | ⟨_, hnp⟩⟩ | ⟨hnv, _⟩
        · omega
        · exact hnp ((fouEvalCode_iff h he').mpr hpy)
        · exact (hnv ⟨φ, rfl⟩).elim
    · have hnv : ¬ FOUValidCode (Nat.pair 4 p) := fun hv' => hv (fouValid_q_iff.mp hv')
      constructor <;> intro _ <;> rw [signedEntry_mem_signedTableValid_iff hρ]
      · exact Or.inr ⟨hnv, Or.inr rfl⟩
      · exact Or.inr ⟨hnv, Or.inl rfl⟩

def fouClauseAtomAt (tag : ℕ) (isEq : Bool) (A uFn va G : Var) : Formula :=
  let atom := if isEq then fouEqSetAt (varAt 1) (varAt 0) else .m (varAt 1) (varAt 0)
  allN 7 (impF
    (.c (isTotEnvAt (liftBy 7 A) (varAt 6))
      (.c (isFiniteOrdAt (varAt 5))
        (.c (isFiniteOrdAt (varAt 4))
          (.c (natPairAt (varAt 5) (varAt 4) (varAt 3))
            (.c (fouTagAt tag (varAt 3) (varAt 2))
              (.c (fouTermEvalAt (liftBy 7 uFn) (liftBy 7 va) (varAt 5) (varAt 6) (varAt 1))
                (fouTermEvalAt (liftBy 7 uFn) (liftBy 7 va) (varAt 4) (varAt 6) (varAt 0))))))))
    (.c (impF atom (hasSignedBitAt true (varAt 2) (varAt 6) (liftBy 7 G)))
      (impF (.n atom) (hasSignedBitAt false (varAt 2) (varAt 6) (liftBy 7 G)))))

def fouClauseNegAt (A G : Var) : Formula :=
  allN 3 (impF
    (.c (isTotEnvAt (liftBy 3 A) (varAt 2))
      (.c (isFiniteOrdAt (varAt 1)) (fouTagAt 2 (varAt 1) (varAt 0))))
    (.c (impF (hasSignedBitAt false (varAt 1) (varAt 2) (liftBy 3 G))
          (hasSignedBitAt true (varAt 0) (varAt 2) (liftBy 3 G)))
      (impF (hasSignedBitAt true (varAt 1) (varAt 2) (liftBy 3 G))
          (hasSignedBitAt false (varAt 0) (varAt 2) (liftBy 3 G)))))

def fouClauseConjAt (A G : Var) : Formula :=
  allN 5 (impF
    (.c (isTotEnvAt (liftBy 5 A) (varAt 4))
      (.c (isFiniteOrdAt (varAt 3))
        (.c (isFiniteOrdAt (varAt 2))
          (.c (natPairAt (varAt 3) (varAt 2) (varAt 1))
            (fouTagAt 3 (varAt 1) (varAt 0))))))
    (.c (impF (.c (hasSignedBitAt true (varAt 3) (varAt 4) (liftBy 5 G))
                (hasSignedBitAt true (varAt 2) (varAt 4) (liftBy 5 G)))
          (hasSignedBitAt true (varAt 0) (varAt 4) (liftBy 5 G)))
      (.c (impF (hasSignedBitAt false (varAt 3) (varAt 4) (liftBy 5 G))
            (hasSignedBitAt false (varAt 0) (varAt 4) (liftBy 5 G)))
        (impF (hasSignedBitAt false (varAt 2) (varAt 4) (liftBy 5 G))
            (hasSignedBitAt false (varAt 0) (varAt 4) (liftBy 5 G))))))

def fouClauseQAt (A G : Var) : Formula :=
  allN 3 (impF
    (.c (isTotEnvAt (liftBy 3 A) (varAt 2))
      (.c (isFiniteOrdAt (varAt 1)) (fouTagAt 4 (varAt 1) (varAt 0))))
    (.c
      (impF
        (exN 2 (.c (isTotEnvPushAt (liftBy 5 A) (varAt 4) (varAt 1) (varAt 0))
          (hasSignedBitAt true (varAt 3) (varAt 0) (liftBy 5 G))))
        (hasSignedBitAt true (varAt 0) (varAt 2) (liftBy 3 G)))
      (impF
        (allN 2 (impF (isTotEnvPushAt (liftBy 5 A) (varAt 4) (varAt 1) (varAt 0))
          (hasSignedBitAt false (varAt 3) (varAt 0) (liftBy 5 G))))
        (hasSignedBitAt false (varAt 0) (varAt 2) (liftBy 3 G)))))

def fouClosedAt (A uFn va G : Var) : Formula :=
  .c (fouClauseAtomAt 0 true A uFn va G)
    (.c (fouClauseAtomAt 1 false A uFn va G)
      (.c (fouClauseNegAt A G)
        (.c (fouClauseConjAt A G)
          (fouClauseQAt A G))))

/-- Pure-`{∈}` signed minimal-closure satisfaction formula for `FOUFormula`. -/
def fouSatAt (A uFn va fc ρ : Var) : Formula :=
  allF (impF (fouClosedAt (liftVar A) (liftVar uFn) (liftVar va) (varAt 0))
    (hasSignedBitAt true (liftVar fc) (liftVar ρ) (varAt 0)))

private theorem fouClauseAtomAt_ws (tag : ℕ) (isEq : Bool) {d : ℕ} {A uFn va G : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hva : WellScopedVar d va = true) (hG : WellScopedVar d G = true) :
    WellScoped d (fouClauseAtomAt tag isEq A uFn va G) = true := by
  unfold fouClauseAtomAt
  have hatom : WellScoped (d + 7) (if isEq then fouEqSetAt (varAt 1) (varAt 0) else .m (varAt 1) (varAt 0)) = true := by
    cases isEq
    · exact ws_m (ws_varAt (by omega)) (ws_varAt (by omega))
    · exact fouEqSetAt_ws (ws_varAt (by omega)) (ws_varAt (by omega))
  exact ws_allN (n := 7) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 7) hA) (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (fouTagAt_ws tag (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (fouTermEvalAt_wellScoped (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) hva)
                  (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                (fouTermEvalAt_wellScoped (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) hva)
                  (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))))))))
    (ws_c (impF_wellScoped hatom (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG)))
      (impF_wellScoped (ws_n hatom) (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG)))))

private theorem fouClauseNegAt_ws {d : ℕ} {A G : Var}
    (hA : WellScopedVar d A = true) (hG : WellScopedVar d G = true) :
    WellScoped d (fouClauseNegAt A G) = true := by
  unfold fouClauseNegAt
  exact ws_allN (n := 3) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 3) hA) (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (fouTagAt_ws 2 (ws_varAt (by omega)) (ws_varAt (by omega)))))
    (ws_c (impF_wellScoped
        (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG))
        (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG)))
      (impF_wellScoped
        (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG))
        (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG)))))

private theorem fouClauseConjAt_ws {d : ℕ} {A G : Var}
    (hA : WellScopedVar d A = true) (hG : WellScopedVar d G = true) :
    WellScoped d (fouClauseConjAt A G) = true := by
  unfold fouClauseConjAt
  exact ws_allN (n := 5) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hA) (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (fouTagAt_ws 3 (ws_varAt (by omega)) (ws_varAt (by omega)))))))
    (ws_c (impF_wellScoped
        (ws_c (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG))
          (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG)))
        (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG)))
      (ws_c (impF_wellScoped
          (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG))
          (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG)))
        (impF_wellScoped
          (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG))
          (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG))))))

private theorem fouClauseQAt_ws {d : ℕ} {A G : Var}
    (hA : WellScopedVar d A = true) (hG : WellScopedVar d G = true) :
    WellScoped d (fouClauseQAt A G) = true := by
  unfold fouClauseQAt
  exact ws_allN (n := 3) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 3) hA) (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (fouTagAt_ws 4 (ws_varAt (by omega)) (ws_varAt (by omega)))))
    (ws_c (impF_wellScoped
        (ws_exN (n := 2) (ws_c (isTotEnvPushAt_wellScoped (ws_liftBy (n := 5) hA)
            (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG))))
        (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG)))
      (impF_wellScoped
        (ws_allN (n := 2) (impF_wellScoped
          (isTotEnvPushAt_wellScoped (ws_liftBy (n := 5) hA)
            (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG))))
        (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG)))))

private theorem fouClosedAt_ws {d : ℕ} {A uFn va G : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hva : WellScopedVar d va = true) (hG : WellScopedVar d G = true) :
    WellScoped d (fouClosedAt A uFn va G) = true :=
  ws_c (fouClauseAtomAt_ws 0 true hA hu hva hG)
    (ws_c (fouClauseAtomAt_ws 1 false hA hu hva hG)
      (ws_c (fouClauseNegAt_ws hA hG)
        (ws_c (fouClauseConjAt_ws hA hG)
          (fouClauseQAt_ws hA hG))))

theorem fouSatAt_wellScoped {d : ℕ} {A uFn va fc ρ : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hva : WellScopedVar d va = true) (hfc : WellScopedVar d fc = true)
    (hρ : WellScopedVar d ρ = true) :
    WellScoped d (fouSatAt A uFn va fc ρ) = true :=
  allF_wellScoped (impF_wellScoped
    (fouClosedAt_ws (liftVar_wellScoped hA) (liftVar_wellScoped hu)
      (liftVar_wellScoped hva) (ws_varAt (d := d + 1) (k := 0) (by omega)))
    (hasSignedBitAt_wellScoped true (liftVar_wellScoped hfc) (liftVar_wellScoped hρ)
      (ws_varAt (d := d + 1) (k := 0) (by omega))))

private theorem fouClauseAtomAt_len_le (tag : ℕ) (isEq : Bool) {d : ℕ} {A uFn va G : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hva : WellScopedVar d va = true) (hG : WellScopedVar d G = true) :
    (fouClauseAtomAt tag isEq A uFn va G).len ≤ 180000 + 5000 * d := by
  unfold fouClauseAtomAt
  simp only [allN_len, impF_len, formula_len_c, formula_len_n]
  have h1 := isTotEnvAt_len_le (ws_liftBy (n := 7) hA) (ws_varAt (d := d + 7) (k := 6) (by omega))
  have h2 := isFiniteOrdAt_len_le (ws_varAt (d := d + 7) (k := 5) (by omega))
  have h3 := isFiniteOrdAt_len_le (ws_varAt (d := d + 7) (k := 4) (by omega))
  have h4 := natPairAt_len_le (ws_varAt (d := d + 7) (k := 5) (by omega))
    (ws_varAt (d := d + 7) (k := 4) (by omega)) (ws_varAt (d := d + 7) (k := 3) (by omega))
  have h5 := fouTagAt_len_le tag (ws_varAt (d := d + 7) (k := 3) (by omega))
    (ws_varAt (d := d + 7) (k := 2) (by omega))
  have h6 := fouTermEvalAt_len_le (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) hva)
    (ws_varAt (d := d + 7) (k := 5) (by omega)) (ws_varAt (d := d + 7) (k := 6) (by omega))
    (ws_varAt (d := d + 7) (k := 1) (by omega))
  have h7 := fouTermEvalAt_len_le (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) hva)
    (ws_varAt (d := d + 7) (k := 4) (by omega)) (ws_varAt (d := d + 7) (k := 6) (by omega))
    (ws_varAt (d := d + 7) (k := 0) (by omega))
  have hb1 := hasSignedBitAt_len_le true (ws_varAt (d := d + 7) (k := 2) (by omega))
    (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_liftBy (n := 7) hG)
  have hb2 := hasSignedBitAt_len_le false (ws_varAt (d := d + 7) (k := 2) (by omega))
    (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_liftBy (n := 7) hG)
  cases isEq
  · simp only [Bool.false_eq_true, ↓reduceIte, formula_len_m]
    have ev1 : (encodeVar (varAt 1)).length = 3 := encodeVar_varAt_len 1
    have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
    omega
  · simp only [↓reduceIte]
    have heq := fouEqSetAt_len_le (ws_varAt (d := d + 7) (k := 1) (by omega))
      (ws_varAt (d := d + 7) (k := 0) (by omega))
    omega

theorem fouSatAt_len_le {d : ℕ} {A uFn va fc ρ : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hva : WellScopedVar d va = true) (hfc : WellScopedVar d fc = true)
    (hρ : WellScopedVar d ρ = true) :
    (fouSatAt A uFn va fc ρ).len ≤ 500000 + 13000 * d := by
  unfold fouSatAt fouClosedAt fouClauseNegAt fouClauseConjAt fouClauseQAt
  simp only [allF_len, allN_len, exN_len, impF_len, formula_len_c]
  have hA1 := liftVar_wellScoped hA
  have hG0 := ws_varAt (d := d + 1) (k := 0) (by omega)
  have ha0 := fouClauseAtomAt_len_le 0 true hA1 (liftVar_wellScoped hu) (liftVar_wellScoped hva) hG0
  have ha1 := fouClauseAtomAt_len_le 1 false hA1 (liftVar_wellScoped hu) (liftVar_wellScoped hva) hG0
  have hnE := isTotEnvAt_len_le (ws_liftBy (n := 3) hA1) (ws_varAt (d := d + 4) (k := 2) (by omega))
  have hnF := isFiniteOrdAt_len_le (ws_varAt (d := d + 4) (k := 1) (by omega))
  have hnT := fouTagAt_len_le 2 (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have hnB1 := hasSignedBitAt_len_le false (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_liftBy (n := 3) hG0)
  have hnB2 := hasSignedBitAt_len_le true (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_liftBy (n := 3) hG0)
  have hnB3 := hasSignedBitAt_len_le true (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_liftBy (n := 3) hG0)
  have hnB4 := hasSignedBitAt_len_le false (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_liftBy (n := 3) hG0)
  have hcE := isTotEnvAt_len_le (ws_liftBy (n := 5) hA1) (ws_varAt (d := d + 6) (k := 4) (by omega))
  have hcF1 := isFiniteOrdAt_len_le (ws_varAt (d := d + 6) (k := 3) (by omega))
  have hcF2 := isFiniteOrdAt_len_le (ws_varAt (d := d + 6) (k := 2) (by omega))
  have hcNP := natPairAt_len_le (ws_varAt (d := d + 6) (k := 3) (by omega)) (ws_varAt (d := d + 6) (k := 2) (by omega)) (ws_varAt (d := d + 6) (k := 1) (by omega))
  have hcT := fouTagAt_len_le 3 (ws_varAt (d := d + 6) (k := 1) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega))
  have hcB1 := hasSignedBitAt_len_le true (ws_varAt (d := d + 6) (k := 3) (by omega)) (ws_varAt (d := d + 6) (k := 4) (by omega)) (ws_liftBy (n := 5) hG0)
  have hcB2 := hasSignedBitAt_len_le true (ws_varAt (d := d + 6) (k := 2) (by omega)) (ws_varAt (d := d + 6) (k := 4) (by omega)) (ws_liftBy (n := 5) hG0)
  have hcB3 := hasSignedBitAt_len_le true (ws_varAt (d := d + 6) (k := 0) (by omega)) (ws_varAt (d := d + 6) (k := 4) (by omega)) (ws_liftBy (n := 5) hG0)
  have hcB4 := hasSignedBitAt_len_le false (ws_varAt (d := d + 6) (k := 3) (by omega)) (ws_varAt (d := d + 6) (k := 4) (by omega)) (ws_liftBy (n := 5) hG0)
  have hcB5 := hasSignedBitAt_len_le false (ws_varAt (d := d + 6) (k := 0) (by omega)) (ws_varAt (d := d + 6) (k := 4) (by omega)) (ws_liftBy (n := 5) hG0)
  have hcB6 := hasSignedBitAt_len_le false (ws_varAt (d := d + 6) (k := 2) (by omega)) (ws_varAt (d := d + 6) (k := 4) (by omega)) (ws_liftBy (n := 5) hG0)
  have hqT := fouTagAt_len_le 4 (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have hqP := isTotEnvPushAt_len_le (ws_liftBy (n := 5) hA1) (ws_varAt (d := d + 6) (k := 4) (by omega)) (ws_varAt (d := d + 6) (k := 1) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega))
  have hqB1 := hasSignedBitAt_len_le true (ws_varAt (d := d + 6) (k := 3) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega)) (ws_liftBy (n := 5) hG0)
  have hqB2 := hasSignedBitAt_len_le false (ws_varAt (d := d + 6) (k := 3) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega)) (ws_liftBy (n := 5) hG0)
  have hoB := hasSignedBitAt_len_le true (liftVar_wellScoped hfc) (liftVar_wellScoped hρ) hG0
  omega

private theorem eval_fouClauseAtomAt_iff (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    (tag : ℕ) (htag : tag ≤ 4) (isEq : Bool) {d : ℕ} {A uFn va G : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hva : WellScopedVar d va = true) (hG : WellScopedVar d G = true)
    {hws : WellScoped d (fouClauseAtomAt tag isEq A uFn va G) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h)
    (hueq : (EvalVar uFn hu A0 env).val = gardenUFnGraph h eps0)
    (hvaMem : (EvalVar va hva A0 env).val ∈ gardenAmbientU h) :
    Eval rankMem (fouClauseAtomAt tag isEq A uFn va G) hws A0 env ↔
      ∀ (t₁ t₂ : FOUTerm) (e : ℕ → ZFSet.{0}), (∀ k, e k ∈ gardenAmbientU h) →
        let ρ := totEnvGraph (gardenAmbientU h) e
        let c := Nat.pair tag (Nat.pair (fouTermCode t₁) (fouTermCode t₂))
        let v₁ := FOUEvalTermTot h (EvalVar va hva A0 env).val e t₁
        let v₂ := FOUEvalTermTot h (EvalVar va hva A0 env).val e t₂
        ((if isEq then v₁ = v₂ else v₁ ∈ v₂) → signedEntry 1 c ρ ∈ (EvalVar G hG A0 env).val) ∧
        (¬ (if isEq then v₁ = v₂ else v₁ ∈ v₂) → signedEntry 0 c ρ ∈ (EvalVar G hG A0 env).val) := by
  have hωδ : Ordinal.omega0 < δ := lt_trans (omega0_lt_kappaEps0 h) hKδ
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  have hρV : ∀ {ρ : ZFSet.{0}}, IsTotEnv (gardenAmbientU h) ρ → ρ ∈ ZFSet.vonNeumann δ := fun hρ =>
    mem_ambient_of_rank_le_add_nat hlim hKδ (c := 3)
      (by simpa [max_omega_gardenAmbientU_eq h] using isTotEnv_rank_le hρ)
  have hatom_iff : ∀ (E7 : Fin (d + 7) → RankModel δ),
      let hw1 := ws_varAt (d := d + 7) (k := 1) (by omega)
      let hw0 := ws_varAt (d := d + 7) (k := 0) (by omega)
      let hwa : WellScoped (d + 7) (if isEq then fouEqSetAt (varAt 1) (varAt 0) else .m (varAt 1) (varAt 0)) = true :=
        by cases isEq; exact ws_m hw1 hw0; exact fouEqSetAt_ws hw1 hw0
      Eval rankMem (if isEq then fouEqSetAt (varAt 1) (varAt 0) else .m (varAt 1) (varAt 0)) hwa A0 E7 ↔
        if isEq then (EvalVar (varAt 1) hw1 A0 E7).val = (EvalVar (varAt 0) hw0 A0 E7).val
        else (EvalVar (varAt 1) hw1 A0 E7).val ∈ (EvalVar (varAt 0) hw0 A0 E7).val := by
    intro E7; cases isEq
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]; exact eval_fouEqSetAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 E7
  unfold fouClauseAtomAt at hws ⊢
  simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_c_iff']
  constructor
  · intro hall t₁ t₂ e he
    let ρ := totEnvGraph (gardenAmbientU h) e
    have hρ : IsTotEnv (gardenAmbientU h) ρ := isTotEnv_totEnvGraph he
    let v₁ := FOUEvalTermTot h (EvalVar va hva A0 env).val e t₁
    let v₂ := FOUEvalTermTot h (EvalVar va hva A0 env).val e t₂
    let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
    let t1r : RankModel δ := ⟨vnNat.{0} (fouTermCode t₁), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let t2r : RankModel δ := ⟨vnNat.{0} (fouTermCode t₂), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let sr : RankModel δ := ⟨vnNat.{0} (Nat.pair (fouTermCode t₁) (fouTermCode t₂)), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair tag (Nat.pair (fouTermCode t₁) (fouTermCode t₂))), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let v1r : RankModel δ := ⟨v₁, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (by rw [← hAeq]; exact (EvalVar A hA A0 env).property) (fouEvalTermTot_mem h hvaMem he t₁)⟩
    let v2r : RankModel δ := ⟨v₂, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (by rw [← hAeq]; exact (EvalVar A hA A0 env).property) (fouEvalTermTot_mem h hvaMem he t₂)⟩
    have hr := hall ρr t1r t2r sr cr v1r v2r
      ⟨(eval_isTotEnvAt_any hωδ (ws_liftBy (n := 7) hA) (ws_varAt (by omega)) A0 _).mpr
         (by rw [ev_l7 hA, ev_v6, hAeq]; exact hρ),
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨fouTermCode t₁, by rw [ev_v5]⟩,
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨fouTermCode t₂, by rw [ev_v4]⟩,
       (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
         (fouTermCode t₁) (fouTermCode t₂) (by rw [ev_v5]) (by rw [ev_v4])).mpr (by rw [ev_v3]),
       (eval_fouTagAt_any hωle tag htag (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
         (by rw [ev_v3])).mpr (by rw [ev_v2]),
       (eval_fouTermEvalAt_any h hlim hKδ (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) hva)
         (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
         (by rw [ev_l7 hu, hueq]) (by rw [ev_l7 hva]; exact hvaMem) he (by rw [ev_v6])).mpr
         ⟨t₁, by rw [ev_v5], by rw [ev_v1, ev_l7 hva]⟩,
       (eval_fouTermEvalAt_any h hlim hKδ (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) hva)
         (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
         (by rw [ev_l7 hu, hueq]) (by rw [ev_l7 hva]; exact hvaMem) he (by rw [ev_v6])).mpr
         ⟨t₂, by rw [ev_v4], by rw [ev_v0, ev_l7 hva]⟩⟩
    constructor
    · intro hp
      have h1 := hr.1 ((hatom_iff _).mpr (by rw [ev_v1, ev_v0]; exact hp))
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG),
        ev_v2, ev_v6, ev_l7 hG] at h1
      simpa only [signedEntry, ↓reduceIte] using h1
    · intro hnp
      have h0 := hr.2 ((eval_n_any _ A0 _).mpr (fun hp => hnp (by have := (hatom_iff _).mp hp; rwa [ev_v1, ev_v0] at this)))
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG),
        ev_v2, ev_v6, ev_l7 hG] at h0
      simpa only [signedEntry, Bool.false_eq_true, ↓reduceIte] using h0
  · intro hall ρr t1r t2r sr cr v1r v2r ⟨hEρ, hf1, hf2, hnp, htg, hv1, hv2⟩
    rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 7) hA) (ws_varAt (by omega)), ev_l7 hA, ev_v6, hAeq] at hEρ
    have he : ∀ k, envOfTotEnv hEρ k ∈ gardenAmbientU h := fun k => (envOfTotEnv_spec hEρ k).2
    have hρeq : ρr.val = totEnvGraph (gardenAmbientU h) (envOfTotEnv hEρ) := totEnv_eq_envOfTotEnv hEρ
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp hf1 with ⟨t1n, ht1n⟩
    rw [ev_v5] at ht1n
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp hf2 with ⟨t2n, ht2n⟩
    rw [ev_v4] at ht2n
    have hsr := (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) A0 _ t1n t2n (by rw [ev_v5, ht1n]) (by rw [ev_v4, ht2n])).mp hnp
    rw [ev_v3] at hsr
    have hcr := (eval_fouTagAt_any hωle tag htag (ws_varAt (by omega)) (ws_varAt (by omega))
      A0 _ (by rw [ev_v3, hsr])).mp htg
    rw [ev_v2] at hcr
    rcases (eval_fouTermEvalAt_any h hlim hKδ (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) hva)
      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
      (by rw [ev_l7 hu, hueq]) (by rw [ev_l7 hva]; exact hvaMem) he (by rw [ev_v6]; exact hρeq)).mp hv1
      with ⟨t₁, ht1c, hv1e⟩
    rcases (eval_fouTermEvalAt_any h hlim hKδ (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) hva)
      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
      (by rw [ev_l7 hu, hueq]) (by rw [ev_l7 hva]; exact hvaMem) he (by rw [ev_v6]; exact hρeq)).mp hv2
      with ⟨t₂, ht2c, hv2e⟩
    rw [ev_v5, ht1n] at ht1c
    rw [ev_v4, ht2n] at ht2c
    rw [ev_v1, ev_l7 hva] at hv1e
    rw [ev_v0, ev_l7 hva] at hv2e
    have ht1eq : t1n = fouTermCode t₁ := vnNat_injective ht1c
    have ht2eq : t2n = fouTermCode t₂ := vnNat_injective ht2c
    subst ht1eq; subst ht2eq
    have hres := hall t₁ t₂ (envOfTotEnv hEρ) he
    constructor
    · intro hp
      have hp' := (hatom_iff _).mp hp
      rw [ev_v1, ev_v0, hv1e, hv2e] at hp'
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG),
        ev_v2, ev_v6, ev_l7 hG, hcr, hρeq]
      simpa only [signedEntry, ↓reduceIte] using hres.1 hp'
    · intro hnp'
      have hnp'' : ¬ (if isEq then FOUEvalTermTot h (EvalVar va hva A0 env).val (envOfTotEnv hEρ) t₁ =
            FOUEvalTermTot h (EvalVar va hva A0 env).val (envOfTotEnv hEρ) t₂
          else FOUEvalTermTot h (EvalVar va hva A0 env).val (envOfTotEnv hEρ) t₁ ∈
            FOUEvalTermTot h (EvalVar va hva A0 env).val (envOfTotEnv hEρ) t₂) := by
        intro hp; apply (eval_n_any _ A0 _).mp hnp'
        exact (hatom_iff _).mpr (by rw [ev_v1, ev_v0, hv1e, hv2e]; exact hp)
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG),
        ev_v2, ev_v6, ev_l7 hG, hcr, hρeq]
      simpa only [signedEntry, Bool.false_eq_true, ↓reduceIte] using hres.2 hnp''

private theorem eval_fouClauseNegAt_iff (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {A G : Var} (hA : WellScopedVar d A = true) (hG : WellScopedVar d G = true)
    {hws : WellScoped d (fouClauseNegAt A G) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h) :
    Eval rankMem (fouClauseNegAt A G) hws A0 env ↔
      ∀ (p : ℕ) (ρ : ZFSet.{0}), IsTotEnv (gardenAmbientU h) ρ →
        (signedEntry 0 p ρ ∈ (EvalVar G hG A0 env).val →
          signedEntry 1 (Nat.pair 2 p) ρ ∈ (EvalVar G hG A0 env).val) ∧
        (signedEntry 1 p ρ ∈ (EvalVar G hG A0 env).val →
          signedEntry 0 (Nat.pair 2 p) ρ ∈ (EvalVar G hG A0 env).val) := by
  have hωδ : Ordinal.omega0 < δ := lt_trans (omega0_lt_kappaEps0 h) hKδ
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  have hρV : ∀ {ρ : ZFSet.{0}}, IsTotEnv (gardenAmbientU h) ρ → ρ ∈ ZFSet.vonNeumann δ := fun hρ =>
    mem_ambient_of_rank_le_add_nat hlim hKδ (c := 3)
      (by simpa [max_omega_gardenAmbientU_eq h] using isTotEnv_rank_le hρ)
  unfold fouClauseNegAt at hws ⊢
  simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_c_iff']
  constructor
  · intro hall p ρ hρ
    let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
    let pr : RankModel δ := ⟨vnNat.{0} p, vnNat_mem_vonNeumann_of_omega0_le hωle p⟩
    let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 2 p), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    have hr := hall ρr pr cr
      ⟨(eval_isTotEnvAt_any hωδ (ws_liftBy (n := 3) hA) (ws_varAt (by omega)) A0 _).mpr
         (by rw [ev_l3 hA, ev_v2, hAeq]; exact hρ),
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨p, by rw [ev_v1]⟩,
       (eval_fouTagAt_any hωle 2 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
         (by rw [ev_v1])).mpr (by rw [ev_v0])⟩
    constructor
    · intro h0
      have h1 := hr.1 ((eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 3) hG) A0 _).mpr (by rw [ev_v1, ev_v2, ev_l3 hG]; simpa [signedEntry] using h0))
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG),
        ev_v0, ev_v2, ev_l3 hG] at h1
      simpa [signedEntry] using h1
    · intro h1
      have h0 := hr.2 ((eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 3) hG) A0 _).mpr (by rw [ev_v1, ev_v2, ev_l3 hG]; simpa [signedEntry] using h1))
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG),
        ev_v0, ev_v2, ev_l3 hG] at h0
      simpa [signedEntry] using h0
  · intro hall ρr pr cr ⟨hEρ, hpF, htg⟩
    rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 3) hA) (ws_varAt (by omega)), ev_l3 hA, ev_v2, hAeq] at hEρ
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp hpF with ⟨p, hp⟩
    rw [ev_v1] at hp
    have hc := (eval_fouTagAt_any hωle 2 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
      (by rw [ev_v1, hp])).mp htg
    rw [ev_v0] at hc
    have hres := hall p ρr.val hEρ
    constructor
    · intro h0
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG),
        ev_v1, ev_v2, ev_l3 hG, hp] at h0
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG),
        ev_v0, ev_v2, ev_l3 hG, hc]
      simpa [signedEntry] using hres.1 (by simpa [signedEntry] using h0)
    · intro h1
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG),
        ev_v1, ev_v2, ev_l3 hG, hp] at h1
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG),
        ev_v0, ev_v2, ev_l3 hG, hc]
      simpa [signedEntry] using hres.2 (by simpa [signedEntry] using h1)

private theorem eval_fouClauseConjAt_iff (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {A G : Var} (hA : WellScopedVar d A = true) (hG : WellScopedVar d G = true)
    {hws : WellScoped d (fouClauseConjAt A G) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h) :
    Eval rankMem (fouClauseConjAt A G) hws A0 env ↔
      ∀ (p q : ℕ) (ρ : ZFSet.{0}), IsTotEnv (gardenAmbientU h) ρ →
        (signedEntry 1 p ρ ∈ (EvalVar G hG A0 env).val →
          signedEntry 1 q ρ ∈ (EvalVar G hG A0 env).val →
          signedEntry 1 (Nat.pair 3 (Nat.pair p q)) ρ ∈ (EvalVar G hG A0 env).val) ∧
        (signedEntry 0 p ρ ∈ (EvalVar G hG A0 env).val →
          signedEntry 0 (Nat.pair 3 (Nat.pair p q)) ρ ∈ (EvalVar G hG A0 env).val) ∧
        (signedEntry 0 q ρ ∈ (EvalVar G hG A0 env).val →
          signedEntry 0 (Nat.pair 3 (Nat.pair p q)) ρ ∈ (EvalVar G hG A0 env).val) := by
  have hωδ : Ordinal.omega0 < δ := lt_trans (omega0_lt_kappaEps0 h) hKδ
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  have hρV : ∀ {ρ : ZFSet.{0}}, IsTotEnv (gardenAmbientU h) ρ → ρ ∈ ZFSet.vonNeumann δ := fun hρ =>
    mem_ambient_of_rank_le_add_nat hlim hKδ (c := 3)
      (by simpa [max_omega_gardenAmbientU_eq h] using isTotEnv_rank_le hρ)
  unfold fouClauseConjAt at hws ⊢
  simp only [eval_allN_succ', eval_allN_zero', eval_impF_iff', eval_c_iff']
  constructor
  · intro hall p q ρ hρ
    let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
    let pr : RankModel δ := ⟨vnNat.{0} p, vnNat_mem_vonNeumann_of_omega0_le hωle p⟩
    let qr : RankModel δ := ⟨vnNat.{0} q, vnNat_mem_vonNeumann_of_omega0_le hωle q⟩
    let pqr : RankModel δ := ⟨vnNat.{0} (Nat.pair p q), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 3 (Nat.pair p q)), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    have hr := hall ρr pr qr pqr cr
      ⟨(eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (by omega)) A0 _).mpr
         (by rw [ev_l5 hA, ev_v4, hAeq]; exact hρ),
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨p, by rw [ev_v3]⟩,
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨q, by rw [ev_v2]⟩,
       (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
         p q (by rw [ev_v3]) (by rw [ev_v2])).mpr (by rw [ev_v1]),
       (eval_fouTagAt_any hωle 3 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
         (by rw [ev_v1])).mpr (by rw [ev_v0])⟩
    refine ⟨fun h1 h2 => ?_, fun h0 => ?_, fun h0 => ?_⟩
    · have ho := hr.1 ⟨(eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG) A0 _).mpr
          (by rw [ev_v3, ev_v4, ev_l5 hG]; simpa [signedEntry] using h1),
        (eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG) A0 _).mpr
          (by rw [ev_v2, ev_v4, ev_l5 hG]; simpa [signedEntry] using h2)⟩
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v0, ev_v4, ev_l5 hG] at ho
      simpa [signedEntry] using ho
    · have ho := hr.2.1 ((eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG) A0 _).mpr
        (by rw [ev_v3, ev_v4, ev_l5 hG]; simpa [signedEntry] using h0))
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v0, ev_v4, ev_l5 hG] at ho
      simpa [signedEntry] using ho
    · have ho := hr.2.2 ((eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG) A0 _).mpr
        (by rw [ev_v2, ev_v4, ev_l5 hG]; simpa [signedEntry] using h0))
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v0, ev_v4, ev_l5 hG] at ho
      simpa [signedEntry] using ho
  · intro hall ρr pr qr pqr cr ⟨hEρ, hpF, hqF, hnp, htg⟩
    rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (by omega)), ev_l5 hA, ev_v4, hAeq] at hEρ
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp hpF with ⟨p, hp⟩
    rw [ev_v3] at hp
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp hqF with ⟨q, hq⟩
    rw [ev_v2] at hq
    have hpq := (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) A0 _ p q (by rw [ev_v3, hp]) (by rw [ev_v2, hq])).mp hnp
    rw [ev_v1] at hpq
    have hc := (eval_fouTagAt_any hωle 3 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
      (by rw [ev_v1, hpq])).mp htg
    rw [ev_v0] at hc
    have hres := hall p q ρr.val hEρ
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h0 => ?_, fun h0 => ?_⟩
    · rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v3, ev_v4, ev_l5 hG, hp] at h1
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v2, ev_v4, ev_l5 hG, hq] at h2
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v0, ev_v4, ev_l5 hG, hc]
      simpa [signedEntry] using hres.1 (by simpa [signedEntry] using h1) (by simpa [signedEntry] using h2)
    · rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v3, ev_v4, ev_l5 hG, hp] at h0
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v0, ev_v4, ev_l5 hG, hc]
      simpa [signedEntry] using hres.2.1 (by simpa [signedEntry] using h0)
    · rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v2, ev_v4, ev_l5 hG, hq] at h0
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v0, ev_v4, ev_l5 hG, hc]
      simpa [signedEntry] using hres.2.2 (by simpa [signedEntry] using h0)

private theorem eval_fouClauseQAt_iff (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {A G : Var} (hA : WellScopedVar d A = true) (hG : WellScopedVar d G = true)
    {hws : WellScoped d (fouClauseQAt A G) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h) :
    Eval rankMem (fouClauseQAt A G) hws A0 env ↔
      ∀ (p : ℕ) (ρ : ZFSet.{0}), IsTotEnv (gardenAmbientU h) ρ →
        ((∃ y ρ', IsTotEnvPush (gardenAmbientU h) ρ y ρ' ∧
            signedEntry 1 p ρ' ∈ (EvalVar G hG A0 env).val) →
          signedEntry 1 (Nat.pair 4 p) ρ ∈ (EvalVar G hG A0 env).val) ∧
        ((∀ y ρ', IsTotEnvPush (gardenAmbientU h) ρ y ρ' →
            signedEntry 0 p ρ' ∈ (EvalVar G hG A0 env).val) →
          signedEntry 0 (Nat.pair 4 p) ρ ∈ (EvalVar G hG A0 env).val) := by
  have hωδ : Ordinal.omega0 < δ := lt_trans (omega0_lt_kappaEps0 h) hKδ
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  have hρV : ∀ {ρ : ZFSet.{0}}, IsTotEnv (gardenAmbientU h) ρ → ρ ∈ ZFSet.vonNeumann δ := fun hρ =>
    mem_ambient_of_rank_le_add_nat hlim hKδ (c := 3)
      (by simpa [max_omega_gardenAmbientU_eq h] using isTotEnv_rank_le hρ)
  unfold fouClauseQAt at hws ⊢
  simp only [eval_allN_succ', eval_allN_zero', eval_exN_succ', eval_exN_zero', eval_impF_iff', eval_c_iff']
  constructor
  · intro hall p ρ hρ
    let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
    let pr : RankModel δ := ⟨vnNat.{0} p, vnNat_mem_vonNeumann_of_omega0_le hωle p⟩
    let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 4 p), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    have hr := hall ρr pr cr
      ⟨(eval_isTotEnvAt_any hωδ (ws_liftBy (n := 3) hA) (ws_varAt (by omega)) A0 _).mpr
         (by rw [ev_l3 hA, ev_v2, hAeq]; exact hρ),
       (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨p, by rw [ev_v1]⟩,
       (eval_fouTagAt_any hωle 4 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
         (by rw [ev_v1])).mpr (by rw [ev_v0])⟩
    constructor
    · rintro ⟨y, ρ', hpush, h1⟩
      let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (by rw [← hAeq]; exact (EvalVar A hA A0 env).property) hpush.2.1⟩
      let ρ'r : RankModel δ := ⟨ρ', hρV hpush.2.2.1⟩
      have ho := hr.1 ⟨yr, ρ'r,
        (eval_isTotEnvPushAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
          (by rw [ev_l5 hA, ev_v4, ev_v1, ev_v0, hAeq]; exact hpush),
        (eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG) A0 _).mpr
          (by rw [ev_v3, ev_v0, ev_l5 hG]; simpa [signedEntry] using h1)⟩
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG),
        ev_v0, ev_v2, ev_l3 hG] at ho
      simpa [signedEntry] using ho
    · intro hall0
      have ho := hr.2 (fun yr ρ'r hpushE => by
        rw [eval_isTotEnvPushAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
          ev_l5 hA, ev_v4, ev_v1, ev_v0, hAeq] at hpushE
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
          ev_v3, ev_v0, ev_l5 hG]
        simpa [signedEntry] using hall0 yr.val ρ'r.val hpushE)
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG),
        ev_v0, ev_v2, ev_l3 hG] at ho
      simpa [signedEntry] using ho
  · intro hall ρr pr cr ⟨hEρ, hpF, htg⟩
    rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 3) hA) (ws_varAt (by omega)), ev_l3 hA, ev_v2, hAeq] at hEρ
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp hpF with ⟨p, hp⟩
    rw [ev_v1] at hp
    have hc := (eval_fouTagAt_any hωle 4 (by decide) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
      (by rw [ev_v1, hp])).mp htg
    rw [ev_v0] at hc
    have hres := hall p ρr.val hEρ
    constructor
    · rintro ⟨yr, ρ'r, hpushE, h1E⟩
      rw [eval_isTotEnvPushAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
        ev_l5 hA, ev_v4, ev_v1, ev_v0, hAeq] at hpushE
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v3, ev_v0, ev_l5 hG, hp] at h1E
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG),
        ev_v0, ev_v2, ev_l3 hG, hc]
      simpa [signedEntry] using hres.1 ⟨yr.val, ρ'r.val, hpushE, by simpa [signedEntry] using h1E⟩
    · intro hall0
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG),
        ev_v0, ev_v2, ev_l3 hG, hc]
      refine hres.2 fun y ρ' hpush => ?_
      let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (by rw [← hAeq]; exact (EvalVar A hA A0 env).property) hpush.2.1⟩
      let ρ'r : RankModel δ := ⟨ρ', hρV hpush.2.2.1⟩
      have h0E := hall0 yr ρ'r ((eval_isTotEnvPushAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
        (by rw [ev_l5 hA, ev_v4, ev_v1, ev_v0, hAeq]; exact hpush))
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
        ev_v3, ev_v0, ev_l5 hG, hp] at h0E
      simpa [signedEntry] using h0E

/-- Semantic reflection of `fouSatAt` in every limit rank model `V_δ` with `kappaEps0 h < δ`. -/
theorem eval_fouSatAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {A uFn va fc ρ : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hva : WellScopedVar d va = true) (hfc : WellScopedVar d fc = true)
    (hρ : WellScopedVar d ρ = true)
    {hws : WellScoped d (fouSatAt A uFn va fc ρ) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h)
    (hueq : (EvalVar uFn hu A0 env).val = gardenUFnGraph h eps0)
    (hvaMem : (EvalVar va hva A0 env).val ∈ gardenAmbientU h)
    (φ : FOUFormula) (e : ℕ → ZFSet.{0}) (he : ∀ k, e k ∈ gardenAmbientU h)
    (hceq : (EvalVar fc hfc A0 env).val = vnNat.{0} (fouFormulaCode φ))
    (hρeq : (EvalVar ρ hρ A0 env).val = totEnvGraph (gardenAmbientU h) e) :
    Eval rankMem (fouSatAt A uFn va fc ρ) hws A0 env ↔
      FOUEvalTot h (EvalVar va hva A0 env).val φ e := by
  have hωle : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hcl_iff : ∀ Gr : RankModel δ,
      Eval rankMem (fouClosedAt (liftVar A) (liftVar uFn) (liftVar va) (varAt 0))
        (fouClosedAt_ws (liftVar_wellScoped hA) (liftVar_wellScoped hu)
          (liftVar_wellScoped hva) (ws_varAt (by omega)))
        A0 (pushEnv Gr env) ↔
      FOUClosed h (EvalVar va hva A0 env).val Gr.val := by
    intro Gr
    unfold fouClosedAt
    have hA1 := liftVar_wellScoped hA
    have hu1 := liftVar_wellScoped hu
    have hva1 := liftVar_wellScoped hva
    have hG0 := ws_varAt (d := d + 1) (k := 0) (by omega)
    have hwa0 := fouClauseAtomAt_ws 0 true hA1 hu1 hva1 hG0
    have hwa1 := fouClauseAtomAt_ws 1 false hA1 hu1 hva1 hG0
    have hwn := fouClauseNegAt_ws hA1 hG0
    have hwc := fouClauseConjAt_ws hA1 hG0
    have hwq := fouClauseQAt_ws hA1 hG0
    have hEqCl : fouClosedAt_ws hA1 hu1 hva1 hG0 =
        ws_c hwa0 (ws_c hwa1 (ws_c hwn (ws_c hwc hwq))) := Subsingleton.elim _ _
    rw [hEqCl]
    rw [eval_c_any hwa0 (ws_c hwa1 (ws_c hwn (ws_c hwc hwq))) A0 _,
      eval_c_any hwa1 (ws_c hwn (ws_c hwc hwq)) A0 _,
      eval_c_any hwn (ws_c hwc hwq) A0 _,
      eval_c_any hwc hwq A0 _,
      eval_fouClauseAtomAt_iff h hlim hKδ 0 (by decide) true hA1 hu1 hva1 hG0 A0 _
        (by rw [ev_l1 hA, hAeq]) (by rw [ev_l1 hu, hueq]) (by rw [ev_l1 hva]; exact hvaMem),
      eval_fouClauseAtomAt_iff h hlim hKδ 1 (by decide) false hA1 hu1 hva1 hG0 A0 _
        (by rw [ev_l1 hA, hAeq]) (by rw [ev_l1 hu, hueq]) (by rw [ev_l1 hva]; exact hvaMem),
      eval_fouClauseNegAt_iff h hlim hKδ hA1 hG0 A0 _ (by rw [ev_l1 hA, hAeq]),
      eval_fouClauseConjAt_iff h hlim hKδ hA1 hG0 A0 _ (by rw [ev_l1 hA, hAeq]),
      eval_fouClauseQAt_iff h hlim hKδ hA1 hG0 A0 _ (by rw [ev_l1 hA, hAeq])]
    simp only [ev_l1 hva, ev_v0, ↓reduceIte, Bool.false_eq_true, FOUClosed]
  unfold fouSatAt at hws ⊢
  have hwC := fouClosedAt_ws (liftVar_wellScoped hA) (liftVar_wellScoped hu)
    (liftVar_wellScoped hva) (ws_varAt (d := d + 1) (k := 0) (by omega))
  have hwB := hasSignedBitAt_wellScoped true (liftVar_wellScoped hfc) (liftVar_wellScoped hρ)
    (ws_varAt (d := d + 1) (k := 0) (by omega))
  rw [eval_allF_iff_any (impF_wellScoped hwC hwB) A0 env]
  constructor
  · intro hall
    let Gset := signedTableValid (gardenAmbientU h) FOUValidCode (FOUEvalCode h (EvalVar va hva A0 env).val)
    have hGV : Gset ∈ ZFSet.vonNeumann δ :=
      signedTableValid_mem_ambient hlim hKδ (le_of_lt (omega0_lt_kappaEps0 h))
        (by rw [gardenAmbientU_rank_eq]) FOUValidCode (FOUEvalCode h (EvalVar va hva A0 env).val)
    let Gr : RankModel δ := ⟨Gset, hGV⟩
    have h1 := (eval_impF_iff_any hwC hwB A0 (pushEnv Gr env)).mp (hall Gr)
      ((hcl_iff Gr).mpr (fouClosed_signedTableValid h _))
    rw [eval_hasSignedBitAt_any hωle true (liftVar_wellScoped hfc) (liftVar_wellScoped hρ)
      (ws_varAt (by omega)), ev_l1 hfc, ev_l1 hρ, ev_v0, hceq, hρeq] at h1
    have hmem : signedEntry 1 (fouFormulaCode φ) (totEnvGraph (gardenAmbientU h) e) ∈ Gset := by
      simpa [signedEntry] using h1
    rw [signedEntry_mem_signedTableValid_iff (isTotEnv_totEnvGraph he)] at hmem
    rcases hmem with ⟨_, ⟨_, hcode⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
    · exact (fouEvalCode_iff h he).mp hcode
    · omega
    · exact (hnv ⟨φ, rfl⟩).elim
  · intro hev Gr
    rw [eval_impF_iff_any hwC hwB A0 (pushEnv Gr env)]
    intro hcl
    have hmem := (fouClosed_contains_signed h ((hcl_iff Gr).mp hcl) φ e he).1 hev
    rw [eval_hasSignedBitAt_any hωle true (liftVar_wellScoped hfc) (liftVar_wellScoped hρ)
      (ws_varAt (by omega)), ev_l1 hfc, ev_l1 hρ, ev_v0, hceq, hρeq]
    simpa [signedEntry] using hmem

/-! ## Section 7: Component 5 — `fouCandidateAt`, `fouStepAt`, `fou10NoThetaFormula`, and Domination -/

/-- Pure-`{∈}` candidate predicate reflecting `vk ∈ FOUNoThetaCandidates h vn`. -/
def fouCandidateAt (A uFn vn vk : Var) : Formula :=
  exN 3
    (.c (fouSyntaxSpecAt (varAt 2) (varAt 1) (varAt 0))
      (.c (disjF (.m (varAt 1) (liftBy 3 vn)) (eqOrdAt (varAt 1) (liftBy 3 vn)))
        (.c (zeroAt (varAt 0))
          (.c (isFiniteOrdAt (liftBy 3 vk))
            (allF (impF (.m (varAt 0) (liftBy 4 A))
              (allF (impF (isTotEnvAt (liftBy 5 A) (varAt 0))
                (.c (impF (fouSatAt (liftBy 5 A) (liftBy 5 uFn) (varAt 1) (varAt 4) (varAt 0))
                      (fouEqSetAt (varAt 1) (liftBy 5 vk)))
                  (impF (fouEqSetAt (varAt 1) (liftBy 5 vk))
                      (fouSatAt (liftBy 5 A) (liftBy 5 uFn) (varAt 1) (varAt 4) (varAt 0))))))))))))

theorem fouCandidateAt_wellScoped {d : ℕ} {A uFn vn vk : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hvn : WellScopedVar d vn = true) (hvk : WellScopedVar d vk = true) :
    WellScoped d (fouCandidateAt A uFn vn vk) = true := by
  unfold fouCandidateAt
  exact ws_exN (n := 3)
    (ws_c (fouSyntaxSpecAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (disjF_ws (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hvn))
          (eqOrdAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 3) hvn)))
        (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_liftBy (n := 3) hvk))
            (allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 4) hA))
              (allF_wellScoped (impF_wellScoped (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hA) (ws_varAt (by omega)))
                (ws_c (impF_wellScoped
                    (fouSatAt_wellScoped (ws_liftBy (n := 5) hA) (ws_liftBy (n := 5) hu)
                      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                    (fouEqSetAt_ws (ws_varAt (by omega)) (ws_liftBy (n := 5) hvk)))
                  (impF_wellScoped
                    (fouEqSetAt_ws (ws_varAt (by omega)) (ws_liftBy (n := 5) hvk))
                    (fouSatAt_wellScoped (ws_liftBy (n := 5) hA) (ws_liftBy (n := 5) hu)
                      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))))))))))))

theorem fouCandidateAt_len_le {d : ℕ} {A uFn vn vk : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hvn : WellScopedVar d vn = true) (hvk : WellScopedVar d vk = true) :
    (fouCandidateAt A uFn vn vk).len ≤ 1500000 + 40000 * d := by
  unfold fouCandidateAt
  simp only [exN_len, allF_len, impF_len, formula_len_c, formula_len_m, disjF_len]
  have hs := fouSyntaxSpecAt_len_le (ws_varAt (d := d + 3) (k := 2) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have heq := eqOrdAt_len_le (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_liftBy (n := 3) hvn)
  have hz := zeroAt_len_le (ws_varAt (d := d + 3) (k := 0) (by omega))
  have hf := isFiniteOrdAt_len_le (ws_liftBy (n := 3) hvk)
  have hte := isTotEnvAt_len_le (ws_liftBy (n := 5) hA) (ws_varAt (d := d + 5) (k := 0) (by omega))
  have hsat := fouSatAt_len_le (ws_liftBy (n := 5) hA) (ws_liftBy (n := 5) hu)
    (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega))
    (ws_varAt (d := d + 5) (k := 0) (by omega))
  have hse := fouEqSetAt_len_le (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_liftBy (n := 5) hvk)
  have ev0 := encodeVar_varAt_len 0
  have ev1 := encodeVar_varAt_len 1
  have eA4 := encodeVar_liftBy_of_ws 4 hA
  have evn3 := encodeVar_liftBy_of_ws 3 hvn
  omega

theorem eval_fouCandidateAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {A uFn vn vk : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hvn : WellScopedVar d vn = true) (hvk : WellScopedVar d vk = true)
    {hws : WellScoped d (fouCandidateAt A uFn vn vk) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) (nn : ℕ)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h)
    (hueq : (EvalVar uFn hu A0 env).val = gardenUFnGraph h eps0)
    (hvneq : (EvalVar vn hvn A0 env).val = vnNat.{0} nn) :
    Eval rankMem (fouCandidateAt A uFn vn vk) hws A0 env ↔
      ∃ k : ℕ, (EvalVar vk hvk A0 env).val = vnNat.{0} k ∧ k ∈ FOUNoThetaCandidates h nn := by
  have hωδ : Ordinal.omega0 < δ := lt_trans (omega0_lt_kappaEps0 h) hKδ
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  unfold fouCandidateAt at hws ⊢
  simp only [eval_exN_succ', eval_exN_zero', eval_c_iff', eval_allF_iff', eval_impF_iff']
  constructor
  · rintro ⟨fcr, flr, mbr, hsyn, hle, hz0, hfk, hall⟩
    rcases (eval_fouSyntaxSpecAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) A0 _).mp hsyn with ⟨φ, hceq, hleq, hmeq⟩
    rw [ev_v2] at hceq; rw [ev_v1] at hleq; rw [ev_v0] at hmeq
    have hmb0 : fouMaxBound φ = 0 := by
      have := (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mp hz0
      rw [ev_v0, hmeq, ← vnNat_zero] at this
      exact vnNat_injective this
    have hφws : WellScopedFOU 0 φ = true := (wellScopedFOU_iff_maxBound_le 0 φ).mpr (by omega)
    have hlen : φ.len ≤ nn := by
      rcases (eval_disjF_iff_any (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hvn))
        (eqOrdAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 3) hvn)) A0 _).mp hle with hm | heq
      · change (EvalVar (varAt 1) _ A0 _).val ∈ (EvalVar (liftBy 3 vn) _ A0 _).val at hm
        rw [ev_v1, ev_l3 hvn, hleq, hvneq, vnNat_mem_vnNat_iff_loc] at hm
        omega
      · have := (eval_eqOrdAt_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hvn) A0 _ φ.len nn
          (by rw [ev_v1, hleq]) (by rw [ev_l3 hvn, hvneq])).mp heq
        omega
    rcases (eval_isFiniteOrdAt_any (ws_liftBy (n := 3) hvk) A0 _).mp hfk with ⟨k, hkEq⟩
    rw [ev_l3 hvk] at hkEq
    refine ⟨k, hkEq, φ, hlen, hφws, ?_⟩
    intro va hva
    let e0 : ℕ → ZFSet.{0} := fun _ => ∅
    have he0 : ∀ j, e0 j ∈ gardenAmbientU h := fun _ => empty_mem_gardenAmbientU h
    let ρ0 := totEnvGraph (gardenAmbientU h) e0
    have hρ0 : IsTotEnv (gardenAmbientU h) ρ0 := isTotEnv_totEnvGraph he0
    have hρ0V : ρ0 ∈ ZFSet.vonNeumann δ :=
      mem_ambient_of_rank_le_add_nat hlim hKδ (c := 3)
        (by simpa [max_omega_gardenAmbientU_eq h] using isTotEnv_rank_le hρ0)
    let var : RankModel δ := ⟨va, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
      (by rw [← hAeq]; exact (EvalVar A hA A0 env).property) hva⟩
    let ρ0r : RankModel δ := ⟨ρ0, hρ0V⟩
    have hr := hall var
      (by change var.val ∈ _; rw [ev_l4 hA, hAeq]; exact hva)
      ρ0r
      ((eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (by omega)) A0 _).mpr
        (by rw [ev_l5 hA, ev_v0, hAeq]; exact hρ0))
    have hsat_iff := eval_fouSatAt_any h hlim hKδ (ws_liftBy (n := 5) hA) (ws_liftBy (n := 5) hu)
      (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega))
      (ws_varAt (d := d + 5) (k := 0) (by omega))
      (hws := fouSatAt_wellScoped (ws_liftBy (n := 5) hA) (ws_liftBy (n := 5) hu)
        (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega))
        (ws_varAt (d := d + 5) (k := 0) (by omega))) A0
      (pushEnv ρ0r (pushEnv var (pushEnv mbr (pushEnv flr (pushEnv fcr env)))))
      (by rw [ev_l5 hA, hAeq]) (by rw [ev_l5 hu, hueq]) (by rw [ev_v1]; exact hva)
      φ e0 he0 (by rw [ev_v4, hceq]) (by rw [ev_v0])
    have hev_iff := fouEvalTot_iff h φ hφws va (e := e0) (env := Fin.elim0) (fun i => i.elim0)
    rw [ev_v1] at hsat_iff
    constructor
    · intro hev
      have h1 := hr.1 (hsat_iff.mpr (hev_iff.mpr hev))
      rw [eval_fouEqSetAt_any (ws_varAt (by omega)) (ws_liftBy (n := 5) hvk), ev_v1, ev_l5 hvk, hkEq] at h1
      exact h1
    · intro hvak
      have h1 := hr.2 ((eval_fouEqSetAt_any (ws_varAt (by omega)) (ws_liftBy (n := 5) hvk) A0 _).mpr
        (by rw [ev_v1, ev_l5 hvk, hkEq]; exact hvak))
      exact hev_iff.mp (hsat_iff.mp h1)
  · rintro ⟨k, hkEq, φ, hlen, hφws, hname⟩
    have hmb0 : fouMaxBound φ = 0 :=
      Nat.eq_zero_of_le_zero ((wellScopedFOU_iff_maxBound_le 0 φ).mp hφws)
    let fcr : RankModel δ := ⟨vnNat.{0} (fouFormulaCode φ), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let flr : RankModel δ := ⟨vnNat.{0} φ.len, vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let mbr : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωle 0⟩
    refine ⟨fcr, flr, mbr, ?_, ?_, ?_, ?_, ?_⟩
    · exact (eval_fouSyntaxSpecAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) A0 _).mpr ⟨φ, by rw [ev_v2], by rw [ev_v1], by rw [ev_v0, hmb0]⟩
    · rw [eval_disjF_iff_any (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hvn))
        (eqOrdAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 3) hvn)) A0 _]
      rcases lt_or_eq_of_le hlen with hlt | heq
      · left
        change (EvalVar (varAt 1) _ A0 _).val ∈ (EvalVar (liftBy 3 vn) _ A0 _).val
        rw [ev_v1, ev_l3 hvn, hvneq, vnNat_mem_vnNat_iff_loc]; exact hlt
      · right
        exact (eval_eqOrdAt_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hvn) A0 _ φ.len nn
          (by rw [ev_v1]) (by rw [ev_l3 hvn, hvneq])).mpr heq
    · rw [eval_zeroAt_any (ws_varAt (by omega)), ev_v0]; exact vnNat_zero
    · rw [eval_isFiniteOrdAt_any (ws_liftBy (n := 3) hvk), ev_l3 hvk]; exact ⟨k, hkEq⟩
    · intro var hvm ρr hEρ
      change var.val ∈ _ at hvm; rw [ev_l4 hA, hAeq] at hvm
      rw [eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hA) (ws_varAt (by omega)), ev_l5 hA, ev_v0, hAeq] at hEρ
      have he : ∀ j, envOfTotEnv hEρ j ∈ gardenAmbientU h := fun j => (envOfTotEnv_spec hEρ j).2
      have hρeq : ρr.val = totEnvGraph (gardenAmbientU h) (envOfTotEnv hEρ) := totEnv_eq_envOfTotEnv hEρ
      have hsat_iff := eval_fouSatAt_any h hlim hKδ (ws_liftBy (n := 5) hA) (ws_liftBy (n := 5) hu)
        (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega))
        (ws_varAt (d := d + 5) (k := 0) (by omega))
        (hws := fouSatAt_wellScoped (ws_liftBy (n := 5) hA) (ws_liftBy (n := 5) hu)
          (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega))
          (ws_varAt (d := d + 5) (k := 0) (by omega))) A0
        (pushEnv ρr (pushEnv var (pushEnv mbr (pushEnv flr (pushEnv fcr env)))))
        (by rw [ev_l5 hA, hAeq]) (by rw [ev_l5 hu, hueq]) (by rw [ev_v1]; exact hvm)
        φ (envOfTotEnv hEρ) he (by rw [ev_v4]) (by rw [ev_v0]; exact hρeq)
      have hev_iff := fouEvalTot_iff h φ hφws var.val (e := envOfTotEnv hEρ) (env := Fin.elim0) (fun i => i.elim0)
      rw [ev_v1] at hsat_iff
      constructor
      · intro hsat
        rw [eval_fouEqSetAt_any (ws_varAt (by omega)) (ws_liftBy (n := 5) hvk), ev_v1, ev_l5 hvk, hkEq]
        exact (hname var.val hvm).mp (hev_iff.mp (hsat_iff.mp hsat))
      · intro hvak
        rw [eval_fouEqSetAt_any (ws_varAt (by omega)) (ws_liftBy (n := 5) hvk), ev_v1, ev_l5 hvk, hkEq] at hvak
        exact hsat_iff.mpr (hev_iff.mpr ((hname var.val hvm).mpr hvak))

/-- Pure-`{∈}` step predicate reflecting `vout = vnNat (FOUNoThetaStep h vn)`. -/
def fouStepAt (A uFn vn vout : Var) : Formula :=
  .c (isFiniteOrdAt vout)
    (.c (.q (.c (isFiniteOrdAt (varAt 0))
          (.c (succAt (varAt 0) (liftVar vout))
            (disjF (zeroAt (varAt 0))
              (fouCandidateAt (liftVar A) (liftVar uFn) (liftVar vn) (varAt 0))))))
      (allF (impF (fouCandidateAt (liftVar A) (liftVar uFn) (liftVar vn) (varAt 0))
        (.m (varAt 0) (liftVar vout)))))

theorem fouStepAt_wellScoped {d : ℕ} {A uFn vn vout : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hvn : WellScopedVar d vn = true) (hvout : WellScopedVar d vout = true) :
    WellScoped d (fouStepAt A uFn vn vout) = true :=
  ws_c (isFiniteOrdAt_wellScoped hvout)
    (ws_c (ws_q (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (succAt_wellScoped (ws_varAt (by omega)) (liftVar_wellScoped hvout))
          (disjF_ws (zeroAt_wellScoped (ws_varAt (by omega)))
            (fouCandidateAt_wellScoped (liftVar_wellScoped hA) (liftVar_wellScoped hu)
              (liftVar_wellScoped hvn) (ws_varAt (by omega)))))))
      (allF_wellScoped (impF_wellScoped
        (fouCandidateAt_wellScoped (liftVar_wellScoped hA) (liftVar_wellScoped hu)
          (liftVar_wellScoped hvn) (ws_varAt (by omega)))
        (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hvout)))))

theorem fouStepAt_len_le {d : ℕ} {A uFn vn vout : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hvn : WellScopedVar d vn = true) (hvout : WellScopedVar d vout = true) :
    (fouStepAt A uFn vn vout).len ≤ 3100000 + 85000 * d := by
  unfold fouStepAt
  simp only [formula_len_c, formula_len_q, allF_len, impF_len, disjF_len, formula_len_m]
  have h1 := isFiniteOrdAt_len_le hvout
  have h2 := isFiniteOrdAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega))
  have h3 := succAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hvout)
  have h4 := zeroAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega))
  have h5 := fouCandidateAt_len_le (liftVar_wellScoped hA) (liftVar_wellScoped hu)
    (liftVar_wellScoped hvn) (ws_varAt (d := d + 1) (k := 0) (by omega))
  have evout := encodeVar_liftVar_of_ws hvout
  have ev0 := encodeVar_varAt_len 0
  omega

theorem eval_fouStepAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {A uFn vn vout : Var}
    (hA : WellScopedVar d A = true) (hu : WellScopedVar d uFn = true)
    (hvn : WellScopedVar d vn = true) (hvout : WellScopedVar d vout = true)
    {hws : WellScoped d (fouStepAt A uFn vn vout) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) (nn : ℕ)
    (hAeq : (EvalVar A hA A0 env).val = gardenAmbientU h)
    (hueq : (EvalVar uFn hu A0 env).val = gardenUFnGraph h eps0)
    (hvneq : (EvalVar vn hvn A0 env).val = vnNat.{0} nn) :
    Eval rankMem (fouStepAt A uFn vn vout) hws A0 env ↔
      (EvalVar vout hvout A0 env).val = vnNat.{0} (FOUNoThetaStep h nn) := by
  have hωle : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hlim
  unfold fouStepAt at hws ⊢
  have hwF := isFiniteOrdAt_wellScoped hvout
  have hA1 := liftVar_wellScoped hA
  have hu1 := liftVar_wellScoped hu
  have hvn1 := liftVar_wellScoped hvn
  have hvout1 := liftVar_wellScoped hvout
  have h0 := ws_varAt (d := d + 1) (k := 0) (by omega)
  have hwFP := isFiniteOrdAt_wellScoped h0
  have hwSc := succAt_wellScoped h0 hvout1
  have hwZ := zeroAt_wellScoped h0
  have hwCand := fouCandidateAt_wellScoped hA1 hu1 hvn1 h0
  have hwDisj := disjF_ws hwZ hwCand
  have hwMem := ws_m h0 hvout1
  have hwP := ws_q (ws_c hwFP (ws_c hwSc hwDisj))
  have hwH := allF_wellScoped (impF_wellScoped hwCand hwMem)
  rw [eval_c_any hwF (ws_c hwP hwH) A0 env, eval_c_any hwP hwH A0 env]
  constructor
  · rintro ⟨hfin, ⟨pr, hcp⟩, hub⟩
    rcases (eval_isFiniteOrdAt_any hvout A0 env).mp hfin with ⟨mm, hmm⟩
    rcases (eval_c_any hwFP (ws_c hwSc hwDisj) A0 _).mp hcp with ⟨hfp, hcp2⟩
    rcases (eval_c_any hwSc hwDisj A0 _).mp hcp2 with ⟨hsc, hd⟩
    rcases (eval_isFiniteOrdAt_any h0 A0 _).mp hfp with ⟨pn, hpn⟩
    rw [ev_v0] at hpn
    have hsucc : mm = pn + 1 := by
      have hs := (eval_succAt_any h0 hvout1 A0 _).mp hsc
      rw [ev_v0, ev_l1 hvout, hmm, hpn, ← vnNat_succ_eq_insert pn] at hs
      exact vnNat_injective hs
    have hge : FOUNoThetaStep h nn ≤ mm := by
      rw [fouNoThetaStep_le_iff]
      intro k hk
      rcases hk with rfl | hk
      · omega
      · let kr : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hωle k⟩
        have hcand : Eval rankMem (fouCandidateAt (liftVar A) (liftVar uFn) (liftVar vn) (varAt 0))
            hwCand A0 (pushEnv kr env) :=
          (eval_fouCandidateAt_any h hlim hKδ hA1 hu1 hvn1 h0 A0 (pushEnv kr env) nn
            (by rw [ev_l1 hA, hAeq]) (by rw [ev_l1 hu, hueq]) (by rw [ev_l1 hvn, hvneq])).mpr
            ⟨k, by rw [ev_v0], hk⟩
        have hm := (eval_impF_iff_any hwCand hwMem A0 (pushEnv kr env)).mp
          ((eval_allF_iff_any (impF_wellScoped hwCand hwMem) A0 env).mp hub kr) hcand
        change (EvalVar (varAt 0) h0 A0 (pushEnv kr env)).val ∈
          (EvalVar (liftVar vout) hvout1 A0 (pushEnv kr env)).val at hm
        rw [ev_v0, ev_l1 hvout, hmm, vnNat_mem_vnNat_iff_loc] at hm
        exact hm
    have hle : mm ≤ FOUNoThetaStep h nn := by
      rcases (eval_disjF_iff_any hwZ hwCand A0 _).mp hd with hz | hc
      · have hp0 : pn = 0 := by
          have := (eval_zeroAt_any h0 A0 _).mp hz
          rw [ev_v0, hpn, ← vnNat_zero] at this; exact vnNat_injective this
        have := one_le_fouNoThetaStep h nn
        omega
      · rcases (eval_fouCandidateAt_any h hlim hKδ hA1 hu1 hvn1 h0 A0 (pushEnv pr env) nn
            (by rw [ev_l1 hA, hAeq]) (by rw [ev_l1 hu, hueq]) (by rw [ev_l1 hvn, hvneq])).mp hc
          with ⟨k, hk, hmem⟩
        rw [ev_v0, hpn] at hk
        have hpk : pn = k := vnNat_injective hk
        subst hpk
        rcases hmem with ⟨φ, hflen, hfname⟩
        have hlt := lt_fouNoThetaStep_of_name h φ hflen hfname
        omega
    rw [hmm, le_antisymm hle hge]
  · intro heq
    set mm := FOUNoThetaStep h nn
    have h1m : 1 ≤ mm := one_le_fouNoThetaStep h nn
    let pr : RankModel δ := ⟨vnNat.{0} (mm - 1), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    refine ⟨(eval_isFiniteOrdAt_any hvout A0 env).mpr ⟨mm, heq⟩, ?_, ?_⟩
    · rw [eval_q_any (ws_c hwFP (ws_c hwSc hwDisj)) A0 env]
      refine ⟨pr, (eval_c_any hwFP (ws_c hwSc hwDisj) A0 (pushEnv pr env)).mpr
        ⟨(eval_isFiniteOrdAt_any h0 A0 _).mpr ⟨mm - 1, by rw [ev_v0]⟩,
         (eval_c_any hwSc hwDisj A0 (pushEnv pr env)).mpr
           ⟨(eval_succAt_any h0 hvout1 A0 _).mpr
              (by
                have hsucc_m : mm - 1 + 1 = mm := by omega
                rw [ev_v0, ev_l1 hvout, heq, ← hsucc_m, vnNat_succ_eq_insert]), ?_⟩⟩⟩
      rw [eval_disjF_iff_any hwZ hwCand A0 (pushEnv pr env)]
      rcases pred_fouNoThetaStep_eq_zero_or_mem h nn with h0eq | hmem
      · left; rw [eval_zeroAt_any h0 A0 _, ev_v0]
        change vnNat.{0} (mm - 1) = ∅; rw [h0eq, vnNat_zero]
      · right
        exact (eval_fouCandidateAt_any h hlim hKδ hA1 hu1 hvn1 h0 A0 (pushEnv pr env) nn
          (by rw [ev_l1 hA, hAeq]) (by rw [ev_l1 hu, hueq]) (by rw [ev_l1 hvn, hvneq])).mpr
          ⟨mm - 1, by rw [ev_v0], hmem⟩
    · rw [eval_allF_iff_any (impF_wellScoped hwCand hwMem) A0 env]
      intro kr
      rw [eval_impF_iff_any hwCand hwMem A0 (pushEnv kr env)]
      intro hcand
      rcases (eval_fouCandidateAt_any h hlim hKδ hA1 hu1 hvn1 h0 A0 (pushEnv kr env) nn
          (by rw [ev_l1 hA, hAeq]) (by rw [ev_l1 hu, hueq]) (by rw [ev_l1 hvn, hvneq])).mp hcand
        with ⟨k, hk, hmem⟩
      have hlt : k < mm := (fouNoThetaStep_le_iff h nn mm).mp le_rfl k (Or.inr hmem)
      change (EvalVar (varAt 0) h0 A0 (pushEnv kr env)).val ∈
        (EvalVar (liftVar vout) hvout1 A0 (pushEnv kr env)).val
      rw [ev_v0] at hk ⊢
      rw [ev_l1 hvout, heq, hk, vnNat_mem_vnNat_iff_loc]
      exact hlt

/-- Closed pure-`{∈}` formula naming `FOU10_NoTheta h` in every limit rank model
`V_δ` with `kappaEps0 h < δ`. Instantiates `isGardenAmbientModelAt`, `hyper10At`,
and `fouStepAt` only ONCE. -/
def fou10NoThetaFormula : Formula :=
  exN 5
    (.c (isGardenAmbientModelAt (varAt 4) (varAt 3))
      (.c (hyper10At (varAt 2))
        (.c (smallNatAt 10 (varAt 1))
          (.c (smallNatAt 11 (varAt 0))
            (.q
              (.c (funcGraphAt (varAt 0) (varAt 1))
                (.c (.q (.c (zeroAt (varAt 0))
                          (graphMapsAt (varAt 1) (varAt 0) (varAt 4))))
                  (.c (allF (impF (.m (varAt 0) (varAt 3))
                        (allN 3 (impF (succAt (varAt 3) (varAt 2))
                          (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
                            (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
                              (fouStepAt (varAt 9) (varAt 8) (varAt 1) (varAt 0))))))))
                    (graphMapsAt (varAt 0) (varAt 2) .x)))))))))

/-- `fou10NoThetaFormula` is well-scoped at binding depth `0`. -/
theorem fou10NoThetaFormula_valid : WellScoped 0 fou10NoThetaFormula = true := by
  unfold fou10NoThetaFormula
  exact ws_exN (n := 5)
    (ws_c (isGardenAmbientModelAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (hyper10At_wellScoped (ws_varAt (by omega)))
        (ws_c (smallNatAt_wellScoped 10 (ws_varAt (by omega)))
          (ws_c (smallNatAt_wellScoped 11 (ws_varAt (by omega)))
            (ws_q (ws_c (funcGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (ws_q (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
                  (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))))
                (ws_c (allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
                    (ws_allN (n := 3) (impF_wellScoped (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
                      (impF_wellScoped (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                        (impF_wellScoped (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                          (fouStepAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))
                            (ws_varAt (by omega)) (ws_varAt (by omega)))))))))
                  (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_x 6))))))))))

/-- Explicit symbol-length upper bound proving `fou10NoThetaFormula.len ≤ 6500000`. -/
theorem fou10NoThetaFormula_len_le : fou10NoThetaFormula.len ≤ 6500000 := by
  unfold fou10NoThetaFormula
  simp only [exN_len, allN_len, allF_len, impF_len, formula_len_c, formula_len_q, formula_len_m]
  have h1 := isGardenAmbientModelAt_len_le (ws_varAt (d := 5) (k := 4) (by omega)) (ws_varAt (d := 5) (k := 3) (by omega))
  have h2 := hyper10At_len_le (ws_varAt (d := 5) (k := 2) (by omega))
  have h3 := smallNatAt_len_le 10 (ws_varAt (d := 5) (k := 1) (by omega))
  have h4 := smallNatAt_len_le 11 (ws_varAt (d := 5) (k := 0) (by omega))
  have h5 := funcGraphAt_len_le (ws_varAt (d := 6) (k := 0) (by omega)) (ws_varAt (d := 6) (k := 1) (by omega))
  have h6 := zeroAt_len_le (ws_varAt (d := 7) (k := 0) (by omega))
  have h7 := graphMapsAt_len_le (ws_varAt (d := 7) (k := 1) (by omega)) (ws_varAt (d := 7) (k := 0) (by omega)) (ws_varAt (d := 7) (k := 4) (by omega))
  have h8 := succAt_len_le (ws_varAt (d := 10) (k := 3) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega))
  have h9 := graphMapsAt_len_le (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 3) (by omega)) (ws_varAt (d := 10) (k := 1) (by omega))
  have h10 := graphMapsAt_len_le (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega)) (ws_varAt (d := 10) (k := 0) (by omega))
  have h11 := fouStepAt_len_le (ws_varAt (d := 10) (k := 9) (by omega)) (ws_varAt (d := 10) (k := 8) (by omega))
    (ws_varAt (d := 10) (k := 1) (by omega)) (ws_varAt (d := 10) (k := 0) (by omega))
  have h12 := graphMapsAt_len_le (ws_varAt (d := 6) (k := 0) (by omega)) (ws_varAt (d := 6) (k := 2) (by omega)) (ws_x 6)
  have ev0 := encodeVar_varAt_len 0
  have ev3 := encodeVar_varAt_len 3
  omega

/-- `fou10NoThetaFormula` fits far inside the googol symbol budget `10^100`. -/
theorem fou10NoThetaFormula_len_lt : fou10NoThetaFormula.len < googol := by
  have h1 := fou10NoThetaFormula_len_le
  have h2 : 6500000 < 10 ^ 7 := by norm_num
  have h3 : 10 ^ 7 ≤ googol := Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 7 ≤ 100)
  omega

private theorem eval_exN5_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 5) φ = true)
    {h : WellScoped d (exN 5 φ) = true} (a : M) (env : Fin d → M) :
    Eval E (exN 5 φ) h a env ↔
      ∃ y0 y1 y2 y3 y4 : M,
        Eval E φ hφ a (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 (pushEnv y0 env))))) := by
  have hEq : h = ws_exN (n := 5) hφ := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_fou10StepLoop_mp (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hK : kappaEps0 h < δ)
    (vx : RankModel δ) (Ar uFnr s0r n10r n11r Sr : RankModel δ)
    (hwStep : WellScoped 6 (allF (impF (.m (varAt 0) (varAt 3))
      (allN 3 (impF (succAt (varAt 3) (varAt 2))
        (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
          (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
            (fouStepAt (varAt 9) (varAt 8) (varAt 1) (varAt 0)))))))) = true)
    (hAeq : Ar.val = gardenAmbientU h) (hueq : uFnr.val = gardenUFnGraph h eps0)
    (hn10eq : n10r.val = vnNat.{0} 10)
    (hall : Eval rankMem (allF (impF (.m (varAt 0) (varAt 3))
      (allN 3 (impF (succAt (varAt 3) (varAt 2))
        (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
          (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
            (fouStepAt (varAt 9) (varAt 8) (varAt 1) (varAt 0))))))))
      hwStep vx (pushEnv Sr (pushEnv n11r (pushEnv n10r (pushEnv s0r (pushEnv uFnr (pushEnv Ar Fin.elim0))))))) :
    ∀ (ir i1r sir si1r : RankModel δ), ir.val ∈ vnNat.{0} 10 →
      i1r.val = insert ir.val ir.val → GraphMaps Sr.val ir.val sir.val → GraphMaps Sr.val i1r.val si1r.val →
      ∀ nn : ℕ, sir.val = vnNat.{0} nn → si1r.val = vnNat.{0} (FOUNoThetaStep h nn) := by
  have hwMi := ws_m (ws_varAt (d := 7) (k := 0) (by omega)) (ws_varAt (d := 7) (k := 3) (by omega))
  have hwSc := succAt_wellScoped (ws_varAt (d := 10) (k := 3) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega))
  have hwGM1 := graphMapsAt_wellScoped (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 3) (by omega)) (ws_varAt (d := 10) (k := 1) (by omega))
  have hwGM2 := graphMapsAt_wellScoped (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega)) (ws_varAt (d := 10) (k := 0) (by omega))
  have hwSt := fouStepAt_wellScoped (ws_varAt (d := 10) (k := 9) (by omega)) (ws_varAt (d := 10) (k := 8) (by omega))
    (ws_varAt (d := 10) (k := 1) (by omega)) (ws_varAt (d := 10) (k := 0) (by omega))
  have hwI1 := impF_wellScoped hwGM2 hwSt
  have hwI2 := impF_wellScoped hwGM1 hwI1
  have hwI3 := impF_wellScoped hwSc hwI2
  have hwA1 := allF_wellScoped hwI3
  have hwA2 := allF_wellScoped hwA1
  have hwStepBody : WellScoped 7 (allN 3 (impF (succAt (varAt 3) (varAt 2))
    (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
      (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
        (fouStepAt (varAt 9) (varAt 8) (varAt 1) (varAt 0)))))) = true := allF_wellScoped hwA2
  intro ir i1r sir si1r him hsc hgm1 hgm2 nn hsi
  let E6 := pushEnv Sr (pushEnv n11r (pushEnv n10r (pushEnv s0r (pushEnv uFnr (pushEnv Ar Fin.elim0)))))
  have h1 := (eval_impF_iff_any hwMi hwStepBody vx (pushEnv ir E6)).mp
    ((eval_allF_iff_any (impF_wellScoped hwMi hwStepBody) vx E6).mp hall ir)
    (by change (EvalVar (varAt 0) _ vx _).val ∈ (EvalVar (varAt 3) _ vx _).val
        rw [ev_v0, ev_v3, hn10eq]; exact him)
  have h2 := (eval_allF_iff_any hwA2 vx (pushEnv ir E6)).mp h1 i1r
  have h3 := (eval_allF_iff_any hwA1 vx (pushEnv i1r (pushEnv ir E6))).mp h2 sir
  have h4 := (eval_allF_iff_any hwI3 vx (pushEnv sir (pushEnv i1r (pushEnv ir E6)))).mp h3 si1r
  have h5 := (eval_impF_iff_any hwSc hwI2 vx _).mp h4
    ((eval_succAt_any (ws_varAt (d := 10) (k := 3) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega)) vx _).mpr
      (by rw [ev_v3, ev_v2]; exact hsc))
  have h6 := (eval_impF_iff_any hwGM1 hwI1 vx _).mp h5
    ((eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 3) (by omega))
      (ws_varAt (d := 10) (k := 1) (by omega)) vx _).mpr (by rw [ev_v4, ev_v3, ev_v1]; exact hgm1))
  have h7 := (eval_impF_iff_any hwGM2 hwSt vx _).mp h6
    ((eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega))
      (ws_varAt (d := 10) (k := 0) (by omega)) vx _).mpr (by rw [ev_v4, ev_v2, ev_v0]; exact hgm2))
  have hst := (eval_fouStepAt_any h hlim hK (ws_varAt (d := 10) (k := 9) (by omega))
    (ws_varAt (d := 10) (k := 8) (by omega)) (ws_varAt (d := 10) (k := 1) (by omega))
    (ws_varAt (d := 10) (k := 0) (by omega)) vx _ nn
    (by rw [ev_v9]; exact hAeq) (by rw [ev_v8]; exact hueq) (by rw [ev_v1]; exact hsi)).mp h7
  rwa [ev_v0] at hst

private theorem fou10_seq_induction (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hωle : Ordinal.omega0 ≤ δ) (Sr : RankModel δ) (base : ℕ)
    (hfg' : IsFuncGraph Sr.val (vnNat.{0} 11))
    (hgm0' : GraphMaps Sr.val (vnNat.{0} 0) (vnNat.{0} base))
    (hstep' : ∀ (ir i1r sir si1r : RankModel δ), ir.val ∈ vnNat.{0} 10 →
      i1r.val = insert ir.val ir.val → GraphMaps Sr.val ir.val sir.val → GraphMaps Sr.val i1r.val si1r.val →
      ∀ nn : ℕ, sir.val = vnNat.{0} nn → si1r.val = vnNat.{0} (FOUNoThetaStep h nn)) :
    ∀ i ≤ 10, GraphMaps Sr.val (vnNat.{0} i) (vnNat.{0} ((FOUNoThetaStep h)^[i] base)) := by
  intro i hi
  induction i with
  | zero =>
      rw [Function.iterate_zero_apply]
      exact hgm0'
  | succ i ih =>
      have hprev := ih (by omega)
      rcases hfg'.2 (vnNat.{0} (i + 1)) (vnNat_mem_vnNat_iff_loc.mpr (by omega)) with ⟨si1, hsi1, _⟩
      let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωle i⟩
      let i1r : RankModel δ := ⟨vnNat.{0} (i + 1), vnNat_mem_vonNeumann_of_omega0_le hωle (i + 1)⟩
      let sir : RankModel δ := ⟨vnNat.{0} ((FOUNoThetaStep h)^[i] base), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let si1r : RankModel δ := ⟨si1, mem_ambient_of_graphMaps_loc hsi1⟩
      have hsi1eq := hstep' ir i1r sir si1r (vnNat_mem_vnNat_iff_loc.mpr (by omega))
        (vnNat_succ_eq_insert i) hprev hsi1 ((FOUNoThetaStep h)^[i] base) rfl
      rw [Function.iterate_succ_apply']
      rwa [← hsi1eq]

private theorem eval_fou10StepLoop_mpr (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hK : kappaEps0 h < δ)
    (vx : RankModel δ) (base : ℕ)
    (Ar uFnr s0r n10r n11r Sr : RankModel δ)
    (hwStep : WellScoped 6 (allF (impF (.m (varAt 0) (varAt 3))
      (allN 3 (impF (succAt (varAt 3) (varAt 2))
        (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
          (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
            (fouStepAt (varAt 9) (varAt 8) (varAt 1) (varAt 0)))))))) = true)
    (hAeq : Ar.val = gardenAmbientU h) (hueq : uFnr.val = gardenUFnGraph h eps0)
    (hn10eq : n10r.val = vnNat.{0} 10)
    (hSreq : Sr.val = natSeqGraph 11 (fun i => (FOUNoThetaStep h)^[i] base)) :
    Eval rankMem (allF (impF (.m (varAt 0) (varAt 3))
      (allN 3 (impF (succAt (varAt 3) (varAt 2))
        (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
          (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
            (fouStepAt (varAt 9) (varAt 8) (varAt 1) (varAt 0))))))))
      hwStep vx (pushEnv Sr (pushEnv n11r (pushEnv n10r (pushEnv s0r (pushEnv uFnr (pushEnv Ar Fin.elim0)))))) := by
  let seq : ℕ → ℕ := fun i => (FOUNoThetaStep h)^[i] base
  have hwMi := ws_m (ws_varAt (d := 7) (k := 0) (by omega)) (ws_varAt (d := 7) (k := 3) (by omega))
  have hwSc := succAt_wellScoped (ws_varAt (d := 10) (k := 3) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega))
  have hwGM1 := graphMapsAt_wellScoped (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 3) (by omega)) (ws_varAt (d := 10) (k := 1) (by omega))
  have hwGM2 := graphMapsAt_wellScoped (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega)) (ws_varAt (d := 10) (k := 0) (by omega))
  have hwSt := fouStepAt_wellScoped (ws_varAt (d := 10) (k := 9) (by omega)) (ws_varAt (d := 10) (k := 8) (by omega))
    (ws_varAt (d := 10) (k := 1) (by omega)) (ws_varAt (d := 10) (k := 0) (by omega))
  have hwI1 := impF_wellScoped hwGM2 hwSt
  have hwI2 := impF_wellScoped hwGM1 hwI1
  have hwI3 := impF_wellScoped hwSc hwI2
  have hwA1 := allF_wellScoped hwI3
  have hwA2 := allF_wellScoped hwA1
  have hwStepBody : WellScoped 7 (allN 3 (impF (succAt (varAt 3) (varAt 2))
    (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
      (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
        (fouStepAt (varAt 9) (varAt 8) (varAt 1) (varAt 0)))))) = true := allF_wellScoped hwA2
  let E6 := pushEnv Sr (pushEnv n11r (pushEnv n10r (pushEnv s0r (pushEnv uFnr (pushEnv Ar Fin.elim0)))))
  apply (eval_allF_iff_any (impF_wellScoped hwMi hwStepBody) vx E6).mpr; intro ir
  apply (eval_impF_iff_any hwMi hwStepBody vx (pushEnv ir E6)).mpr; intro him
  change (EvalVar (varAt 0) _ vx _).val ∈ (EvalVar (varAt 3) _ vx _).val at him
  rw [ev_v0, ev_v3, hn10eq] at him
  rcases mem_vnNat_iff.mp him with ⟨i, hi, hiEq⟩
  apply (eval_allF_iff_any hwA2 vx (pushEnv ir E6)).mpr; intro i1r
  apply (eval_allF_iff_any hwA1 vx (pushEnv i1r (pushEnv ir E6))).mpr; intro sir
  apply (eval_allF_iff_any hwI3 vx (pushEnv sir (pushEnv i1r (pushEnv ir E6)))).mpr; intro si1r
  apply (eval_impF_iff_any hwSc hwI2 vx _).mpr; intro hsc
  apply (eval_impF_iff_any hwGM1 hwI1 vx _).mpr; intro hgm1
  apply (eval_impF_iff_any hwGM2 hwSt vx _).mpr; intro hgm2
  have hi1Eq : i1r.val = vnNat.{0} (i + 1) := by
    have hs := (eval_succAt_any (ws_varAt (d := 10) (k := 3) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega)) vx _).mp hsc
    rw [ev_v3, ev_v2, hiEq, ← vnNat_succ_eq_insert i] at hs; exact hs
  have hsiEq : sir.val = vnNat.{0} (seq i) := by
    rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 3) (by omega))
      (ws_varAt (d := 10) (k := 1) (by omega)) vx _, ev_v4, ev_v3, ev_v1, hSreq, hiEq] at hgm1
    exact (graphMaps_natSeqGraph_vnNat_iff (n := 11) (i := i) (f := seq) (by omega)).mp hgm1
  have hsi1Eq : si1r.val = vnNat.{0} (seq (i + 1)) := by
    rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega))
      (ws_varAt (d := 10) (k := 0) (by omega)) vx _, ev_v4, ev_v2, ev_v0, hSreq, hi1Eq] at hgm2
    exact (graphMaps_natSeqGraph_vnNat_iff (n := 11) (i := i + 1) (f := seq) (by omega)).mp hgm2
  exact (eval_fouStepAt_any h hlim hK (ws_varAt (d := 10) (k := 9) (by omega))
    (ws_varAt (d := 10) (k := 8) (by omega)) (ws_varAt (d := 10) (k := 1) (by omega))
    (ws_varAt (d := 10) (k := 0) (by omega)) vx _ (seq i)
    (by rw [ev_v9]; exact hAeq) (by rw [ev_v8]; exact hueq) (by rw [ev_v1, hsiEq])).mpr
    (by rw [ev_v0, hsi1Eq]; simp only [seq, Function.iterate_succ_apply'])

private theorem eval_fou10NoThetaFormula_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hK : kappaEps0 h < δ)
    (vx : RankModel δ) (hws : WellScoped 0 fou10NoThetaFormula = true) :
    Eval rankMem fou10NoThetaFormula hws vx Fin.elim0 ↔
      vx.val = vnNat.{0} (FOU10_NoTheta h) := by
  have hωle : Ordinal.omega0 ≤ δ := Ordinal.omega0_le_of_isSuccLimit hlim
  unfold fou10NoThetaFormula at hws ⊢
  have hwMod := isGardenAmbientModelAt_wellScoped (ws_varAt (d := 5) (k := 4) (by omega)) (ws_varAt (d := 5) (k := 3) (by omega))
  have hwH10 := hyper10At_wellScoped (ws_varAt (d := 5) (k := 2) (by omega))
  have hwN10 := smallNatAt_wellScoped 10 (ws_varAt (d := 5) (k := 1) (by omega))
  have hwN11 := smallNatAt_wellScoped 11 (ws_varAt (d := 5) (k := 0) (by omega))
  have hwFG := funcGraphAt_wellScoped (ws_varAt (d := 6) (k := 0) (by omega)) (ws_varAt (d := 6) (k := 1) (by omega))
  have hwZ0 := zeroAt_wellScoped (ws_varAt (d := 7) (k := 0) (by omega))
  have hwGM0 := graphMapsAt_wellScoped (ws_varAt (d := 7) (k := 1) (by omega)) (ws_varAt (d := 7) (k := 0) (by omega)) (ws_varAt (d := 7) (k := 4) (by omega))
  have hwBase := ws_q (ws_c hwZ0 hwGM0)
  have hwMi := ws_m (ws_varAt (d := 7) (k := 0) (by omega)) (ws_varAt (d := 7) (k := 3) (by omega))
  have hwSc := succAt_wellScoped (ws_varAt (d := 10) (k := 3) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega))
  have hwGM1 := graphMapsAt_wellScoped (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 3) (by omega)) (ws_varAt (d := 10) (k := 1) (by omega))
  have hwGM2 := graphMapsAt_wellScoped (ws_varAt (d := 10) (k := 4) (by omega)) (ws_varAt (d := 10) (k := 2) (by omega)) (ws_varAt (d := 10) (k := 0) (by omega))
  have hwSt := fouStepAt_wellScoped (ws_varAt (d := 10) (k := 9) (by omega)) (ws_varAt (d := 10) (k := 8) (by omega))
    (ws_varAt (d := 10) (k := 1) (by omega)) (ws_varAt (d := 10) (k := 0) (by omega))
  have hwI1 := impF_wellScoped hwGM2 hwSt
  have hwI2 := impF_wellScoped hwGM1 hwI1
  have hwI3 := impF_wellScoped hwSc hwI2
  have hwA1 := allF_wellScoped hwI3
  have hwA2 := allF_wellScoped hwA1
  have hwStepBody : WellScoped 7 (allN 3 (impF (succAt (varAt 3) (varAt 2))
    (impF (graphMapsAt (varAt 4) (varAt 3) (varAt 1))
      (impF (graphMapsAt (varAt 4) (varAt 2) (varAt 0))
        (fouStepAt (varAt 9) (varAt 8) (varAt 1) (varAt 0)))))) = true := allF_wellScoped hwA2
  have hwStep := allF_wellScoped (impF_wellScoped hwMi hwStepBody)
  have hwOut := graphMapsAt_wellScoped (ws_varAt (d := 6) (k := 0) (by omega)) (ws_varAt (d := 6) (k := 2) (by omega)) (ws_x 6)
  have hwS := ws_q (ws_c hwFG (ws_c hwBase (ws_c hwStep hwOut)))
  have hwInner := ws_c hwMod (ws_c hwH10 (ws_c hwN10 (ws_c hwN11 hwS)))
  rw [eval_exN5_any hwInner (h := hws) vx Fin.elim0]
  constructor
  · rintro ⟨Ar, uFnr, s0r, n10r, n11r, hrest⟩
    rcases (eval_c_any hwMod (ws_c hwH10 (ws_c hwN10 (ws_c hwN11 hwS))) (h := hwInner) vx _).mp hrest with ⟨hmod, hr1⟩
    rcases (eval_c_any hwH10 (ws_c hwN10 (ws_c hwN11 hwS)) vx _).mp hr1 with ⟨hs0, hr2⟩
    rcases (eval_c_any hwN10 (ws_c hwN11 hwS) vx _).mp hr2 with ⟨hn10, hr3⟩
    rcases (eval_c_any hwN11 hwS vx _).mp hr3 with ⟨hn11, hSv⟩
    rcases (eval_isGardenAmbientModelAt_any h hlim hK (ws_varAt (d := 5) (k := 4) (by omega))
      (ws_varAt (d := 5) (k := 3) (by omega)) vx _).mp hmod with ⟨hAeq, hueq⟩
    rw [ev_v4] at hAeq; rw [ev_v3] at hueq
    have hs0eq := (eval_hyper10At_rankMem_iff hωle (ws_varAt (d := 5) (k := 2) (by omega)) vx _).mp hs0
    rw [ev_v2] at hs0eq
    have hn10eq := (eval_smallNatAt_rankMem_iff hωle 10 (ws_varAt (d := 5) (k := 1) (by omega)) vx _).mp hn10
    rw [ev_v1] at hn10eq
    have hn11eq := (eval_smallNatAt_rankMem_iff hωle 11 (ws_varAt (d := 5) (k := 0) (by omega)) vx _).mp hn11
    rw [ev_v0] at hn11eq
    rcases (eval_q_any (ws_c hwFG (ws_c hwBase (ws_c hwStep hwOut))) vx _).mp hSv with ⟨Sr, hSbody⟩
    rcases (eval_c_any hwFG (ws_c hwBase (ws_c hwStep hwOut)) vx _).mp hSbody with ⟨hfg, hs1⟩
    rcases (eval_c_any hwBase (ws_c hwStep hwOut) vx _).mp hs1 with ⟨hbase, hs2⟩
    rcases (eval_c_any hwStep hwOut vx _).mp hs2 with ⟨hstep, hgmOut⟩
    have hfg' := (eval_funcGraphAt_rankMem_iff_any (ws_varAt (d := 6) (k := 0) (by omega))
      (ws_varAt (d := 6) (k := 1) (by omega)) vx _).mp hfg
    rw [ev_v0, ev_v1, hn11eq] at hfg'
    rcases (eval_q_any (ws_c hwZ0 hwGM0) vx _).mp hbase with ⟨z0r, hb0⟩
    rcases (eval_c_any hwZ0 hwGM0 vx _).mp hb0 with ⟨hz0, hgm0⟩
    rw [eval_zeroAt_any (ws_varAt (d := 7) (k := 0) (by omega)), ev_v0] at hz0
    have hgm0' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := 7) (k := 1) (by omega))
      (ws_varAt (d := 7) (k := 0) (by omega)) (ws_varAt (d := 7) (k := 4) (by omega)) vx _).mp hgm0
    rw [ev_v1, ev_v0, ev_v4, hz0, hs0eq, ← vnNat_zero] at hgm0'
    have hstep' := eval_fou10StepLoop_mp h hlim hK vx Ar uFnr s0r n10r n11r Sr hwStep hAeq hueq hn10eq hstep
    have h10 := fou10_seq_induction h hωle Sr hyper10 hfg' hgm0' hstep' 10 le_rfl
    have hgmOut' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := 6) (k := 0) (by omega))
      (ws_varAt (d := 6) (k := 2) (by omega)) (ws_x 6) vx _).mp hgmOut
    rw [ev_v0, ev_v2, ev_x, hn10eq] at hgmOut'
    rcases hfg'.2 (vnNat.{0} 10) (vnNat_mem_vnNat_iff_loc.mpr (by omega)) with ⟨w, _, huniq⟩
    exact (huniq _ hgmOut').trans (huniq _ h10).symm
  · intro hvx
    let seq : ℕ → ℕ := fun i => (FOUNoThetaStep h)^[i] hyper10
    let Ar : RankModel δ := ⟨gardenAmbientU h, ZFSet.mem_vonNeumann.mpr (by rw [gardenAmbientU_rank_eq]; exact hK)⟩
    let uFnr : RankModel δ := ⟨gardenUFnGraph h eps0, gardenUFnGraph_mem_ambient h le_rfl hlim hK⟩
    let s0r : RankModel δ := ⟨vnNat.{0} hyper10, vnNat_mem_vonNeumann_of_omega0_le hωle hyper10⟩
    let n10r : RankModel δ := ⟨vnNat.{0} 10, vnNat_mem_vonNeumann_of_omega0_le hωle 10⟩
    let n11r : RankModel δ := ⟨vnNat.{0} 11, vnNat_mem_vonNeumann_of_omega0_le hωle 11⟩
    let Sr : RankModel δ := ⟨natSeqGraph 11 seq, natSeqGraph_mem_vonNeumann hωle 11 seq⟩
    refine ⟨Ar, uFnr, s0r, n10r, n11r, (eval_c_any hwMod (ws_c hwH10 (ws_c hwN10 (ws_c hwN11 hwS))) (h := hwInner) vx _).mpr ?_⟩
    refine ⟨(eval_isGardenAmbientModelAt_any h hlim hK (ws_varAt (d := 5) (k := 4) (by omega))
        (ws_varAt (d := 5) (k := 3) (by omega)) vx _).mpr ⟨by rw [ev_v4], by rw [ev_v3]⟩, ?_⟩
    apply (eval_c_any hwH10 (ws_c hwN10 (ws_c hwN11 hwS)) vx _).mpr
    refine ⟨(eval_hyper10At_rankMem_iff hωle (ws_varAt (d := 5) (k := 2) (by omega)) vx _).mpr (by rw [ev_v2]), ?_⟩
    apply (eval_c_any hwN10 (ws_c hwN11 hwS) vx _).mpr
    refine ⟨(eval_smallNatAt_rankMem_iff hωle 10 (ws_varAt (d := 5) (k := 1) (by omega)) vx _).mpr (by rw [ev_v1]), ?_⟩
    apply (eval_c_any hwN11 hwS vx _).mpr
    refine ⟨(eval_smallNatAt_rankMem_iff hωle 11 (ws_varAt (d := 5) (k := 0) (by omega)) vx _).mpr (by rw [ev_v0]), ?_⟩
    apply (eval_q_any (ws_c hwFG (ws_c hwBase (ws_c hwStep hwOut))) vx _).mpr
    refine ⟨Sr, (eval_c_any hwFG (ws_c hwBase (ws_c hwStep hwOut)) vx _).mpr
      ⟨(eval_funcGraphAt_rankMem_iff_any (ws_varAt (d := 6) (k := 0) (by omega))
          (ws_varAt (d := 6) (k := 1) (by omega)) vx _).mpr
          (by rw [ev_v0, ev_v1]; exact isFuncGraph_natSeqGraph 11 seq),
       (eval_c_any hwBase (ws_c hwStep hwOut) vx _).mpr ⟨?_, (eval_c_any hwStep hwOut vx _).mpr ⟨?_, ?_⟩⟩⟩⟩
    · apply (eval_q_any (ws_c hwZ0 hwGM0) vx _).mpr
      let z0r : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωle 0⟩
      refine ⟨z0r, (eval_c_any hwZ0 hwGM0 vx _).mpr
        ⟨(eval_zeroAt_any (ws_varAt (d := 7) (k := 0) (by omega)) vx _).mpr (by rw [ev_v0]; exact vnNat_zero),
         (eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := 7) (k := 1) (by omega))
           (ws_varAt (d := 7) (k := 0) (by omega)) (ws_varAt (d := 7) (k := 4) (by omega)) vx _).mpr
           (by
             rw [ev_v1, ev_v0, ev_v4]
             exact (graphMaps_natSeqGraph_vnNat_iff (n := 11) (i := 0) (f := seq) (by omega)).mpr
               (by
                 change vnNat.{0} hyper10 = vnNat.{0} ((FOUNoThetaStep h)^[0] hyper10)
                 rw [Function.iterate_zero_apply]))⟩⟩
    · exact eval_fou10StepLoop_mpr h hlim hK vx hyper10 Ar uFnr s0r n10r n11r Sr hwStep rfl rfl rfl rfl
    · exact (eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := 6) (k := 0) (by omega))
        (ws_varAt (d := 6) (k := 2) (by omega)) (ws_x 6) vx _).mpr
        (by
          rw [ev_v0, ev_v2, ev_x, hvx]
          exact (graphMaps_natSeqGraph_vnNat_iff (n := 11) (i := 10) (f := seq) (by omega)).mpr
            (by
              change vnNat.{0} (FOU10_NoTheta h) = vnNat.{0} ((FOUNoThetaStep h)^[10] hyper10)
              rfl))

/-- `fou10NoThetaFormula` names `FOU10_NoTheta h` in every limit rank model
`V_δ` with `kappaEps0 h < δ`. -/
theorem fou10NoThetaFormula_names (h : ∃ κ : Ordinal.{0}, TI κ)
    (δ : Ordinal.{0}) (hlim : Order.IsSuccLimit δ) (hK : kappaEps0 h < δ) :
    Name δ (Ordinal.omega0_le_of_isSuccLimit hlim) fou10NoThetaFormula (FOU10_NoTheta h) :=
  ⟨fou10NoThetaFormula_valid, fun vx => eval_fou10NoThetaFormula_any h hlim hK vx fou10NoThetaFormula_valid⟩

/-- **Milestone M3B Flagship Theorem**: `FOU10_NoTheta h` is strictly dominated by
`K_0(10^100)`, `ketherMirrorNumber h`, and `ketherNumber h`. -/
theorem fou10_noTheta_concrete_domination (h : ∃ κ : Ordinal.{0}, TI κ) :
    FOU10_NoTheta h < min (KetherHier h 0 googol) (min (ketherMirrorNumber h) (ketherNumber h)) :=
  garden_uniform_domination_bridge (le_of_lt fou10NoThetaFormula_len_lt) fou10NoThetaFormula_names h

end Kether.Garden


