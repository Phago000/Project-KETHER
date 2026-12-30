/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.OrigCnfAndSeqAt

/-!
# M2C (Part 2): Unified Syntax-Semantics Table and Formula Recognizers

Re-exports `OrigCnfAndSeqAt` (AST coding, `origCnfAt`, `sym4CodeAt`, and `V_ω`
sequence/finset combinators) and implements the strictly positive minimal-closure
syntax-semantics table `origSyntaxClosedAt`, yielding `origFormulaInfoAt`,
`isHenkinEligibleAt`, and `isOrigFormulaCodeWithMetaAt`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

namespace Kether.Garden

open Ordinal Kether

universe u
/-! ## Section 1: `O(1)` Evaluation Combinators and Finite-Set Helpers -/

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
  exact eval_impF_iff (E := E) hφ hψ a env

private theorem eval_orF_iff_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    {h : WellScoped d (orF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (orF φ ψ) h a env ↔ (Eval E φ hφ a env ∨ Eval E ψ hψ a env) := by
  have hEq : h = orF_wellScoped hφ hψ := Subsingleton.elim _ _
  rw [hEq]
  exact eval_orF_iff (E := E) hφ hψ a env

private theorem eval_m_any {M : Type u} {E : M → M → Prop} {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (.m u v) = true} (a : M) (env : Fin d → M) :
    Eval E (.m u v) h a env ↔ E (EvalVar u hu a env) (EvalVar v hv a env) := by
  have hEq : h = ws_m hu hv := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_exN2_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 2) φ = true) {h : WellScoped d (exN 2 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (exN 2 φ) h a env ↔
      ∃ y1 y0 : M, Eval E φ hφ a (pushEnv y0 (pushEnv y1 env)) :=
  (eval_q_any (ws_q hφ) a env).trans (exists_congr fun _ => eval_q_any hφ a _)

private theorem eval_exN3_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 3) φ = true) {h : WellScoped d (exN 3 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (exN 3 φ) h a env ↔
      ∃ y2 y1 y0 : M, Eval E φ hφ a (pushEnv y0 (pushEnv y1 (pushEnv y2 env))) :=
  (eval_q_any (ws_q (ws_q hφ)) a env).trans (exists_congr fun _ => eval_exN2_any hφ a _)

private theorem eval_exN4_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 4) φ = true) {h : WellScoped d (exN 4 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (exN 4 φ) h a env ↔
      ∃ y3 y2 y1 y0 : M,
        Eval E φ hφ a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) :=
  (eval_q_any (ws_q (ws_q (ws_q hφ))) a env).trans (exists_congr fun _ => eval_exN3_any hφ a _)

private theorem eval_exN5_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 5) φ = true) {h : WellScoped d (exN 5 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (exN 5 φ) h a env ↔
      ∃ y4 y3 y2 y1 y0 : M,
        Eval E φ hφ a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) :=
  (eval_q_any (ws_q (ws_q (ws_q (ws_q hφ)))) a env).trans (exists_congr fun _ => eval_exN4_any hφ a _)

private theorem eval_allN2_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 2) φ = true) {h : WellScoped d (allN 2 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (allN 2 φ) h a env ↔
      ∀ y1 y0 : M, Eval E φ hφ a (pushEnv y0 (pushEnv y1 env)) :=
  (eval_allF_iff_any (allF_wellScoped hφ) a env).trans
    (forall_congr' fun _ => eval_allF_iff_any hφ a _)

private theorem eval_allN3_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 3) φ = true) {h : WellScoped d (allN 3 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (allN 3 φ) h a env ↔
      ∀ y2 y1 y0 : M, Eval E φ hφ a (pushEnv y0 (pushEnv y1 (pushEnv y2 env))) :=
  (eval_allF_iff_any (allF_wellScoped (allF_wellScoped hφ)) a env).trans
    (forall_congr' fun _ => eval_allN2_any hφ a _)

private theorem eval_allN4_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 4) φ = true) {h : WellScoped d (allN 4 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (allN 4 φ) h a env ↔
      ∀ y3 y2 y1 y0 : M,
        Eval E φ hφ a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) :=
  (eval_allF_iff_any (allF_wellScoped (allF_wellScoped (allF_wellScoped hφ))) a env).trans
    (forall_congr' fun _ => eval_allN3_any hφ a _)

private theorem eval_allN5_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 5) φ = true) {h : WellScoped d (allN 5 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (allN 5 φ) h a env ↔
      ∀ y4 y3 y2 y1 y0 : M,
        Eval E φ hφ a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) :=
  (eval_allF_iff_any (allF_wellScoped (allF_wellScoped (allF_wellScoped (allF_wellScoped hφ)))) a env).trans
    (forall_congr' fun _ => eval_allN4_any hφ a _)

private theorem eval_allN6_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 6) φ = true) {h : WellScoped d (allN 6 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (allN 6 φ) h a env ↔
      ∀ y5 y4 y3 y2 y1 y0 : M,
        Eval E φ hφ a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) :=
  (eval_allF_iff_any (allF_wellScoped (allF_wellScoped (allF_wellScoped (allF_wellScoped (allF_wellScoped hφ))))) a env).trans
    (forall_congr' fun _ => eval_allN5_any hφ a _)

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

private theorem ev_lstep {M : Type u} {d n : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + (n + 1)) (liftBy (n + 1) v) = true}
    (a y : M) (env : Fin (d + n) → M) :
    EvalVar (liftBy (n + 1) v) h a (pushEnv y env) =
      EvalVar (liftBy n v) (ws_liftBy (n := n) hv) a env :=
  evalVar_liftBy_succ (ws_liftBy (n := n) hv) a y env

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
    EvalVar (liftBy 4 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l3 hv a y3 y2 y1 env)

private theorem ev_l5 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 5) (liftBy 5 v) = true}
    (a y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 5 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l4 hv a y4 y3 y2 y1 env)

private theorem ev_l6 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 6) (liftBy 6 v) = true}
    (a y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 6 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l5 hv a y5 y4 y3 y2 y1 env)

private theorem ev_l10 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 10) (liftBy 10 v) = true}
    (a y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 10 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4
        (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 env)))))))))) =
      EvalVar v hv a env := by
  rw [ev_lstep hv a y0, ev_lstep hv a y1, ev_lstep hv a y2, ev_lstep hv a y3,
    ev_l6 hv a y9 y8 y7 y6 y5 y4 env]

private theorem encodeVar_varAt_len (k : ℕ) : (encodeVar (varAt k)).length = k + 2 := by
  rw [← varCost, varCost_varAt]

private theorem rank_vnNat_lt_ω (n : ℕ) : (vnNat.{0} n).rank < Ordinal.omega0 := by
  rw [rank_vnNat]
  exact Ordinal.lt_omega0.mpr ⟨n, rfl⟩

private theorem rank_kpair_lt_ω {x y : ZFSet.{0}}
    (hx : x.rank < Ordinal.omega0) (hy : y.rank < Ordinal.omega0) :
    (ZFSet.pair x y).rank < Ordinal.omega0 := by
  rcases Ordinal.lt_omega0.mp hx with ⟨m, hm⟩
  rcases Ordinal.lt_omega0.mp hy with ⟨n, hn⟩
  have hlt := rank_kpair_lt_of_lt (x := x) (y := y) (α := ((max m n + 1 : ℕ) : Ordinal.{0}))
    (by rw [hm]; exact Nat.cast_lt.mpr (by omega))
    (by rw [hn]; exact Nat.cast_lt.mpr (by omega))
  exact lt_of_lt_of_le hlt (by
    rw [← Nat.cast_add]
    exact le_of_lt (Ordinal.lt_omega0.mpr ⟨max m n + 1 + 3, rfl⟩))

/-! ## Section 6: Component 5 — Unified Syntax-Semantics Table `origSyntaxClosedAt` -/

/-- Entry tuple for `(kind, code, n, L, hasTh, fvSet, listLen)` in `V_ω`. -/
noncomputable def syntaxEntry (kind code n : ℕ) (L : ZFSet.{0}) (hasTh : ℕ)
    (fvSet : ZFSet.{0}) (listLen : ℕ) : ZFSet.{0} :=
  ZFSet.pair (vnNat.{0} kind)
    (ZFSet.pair (vnNat.{0} code)
      (ZFSet.pair (ZFSet.pair (vnNat.{0} n) L)
        (ZFSet.pair (ZFSet.pair (vnNat.{0} hasTh) fvSet) (vnNat.{0} listLen))))

theorem syntaxEntry_inj {k1 c1 n1 h1 l1 k2 c2 n2 h2 l2 : ℕ} {L1 fv1 L2 fv2 : ZFSet.{0}}
    (heq : syntaxEntry k1 c1 n1 L1 h1 fv1 l1 = syntaxEntry k2 c2 n2 L2 h2 fv2 l2) :
    k1 = k2 ∧ c1 = c2 ∧ n1 = n2 ∧ L1 = L2 ∧ h1 = h2 ∧ fv1 = fv2 ∧ l1 = l2 := by
  rcases ZFSet.pair_inj.mp heq with ⟨hk, r1⟩
  rcases ZFSet.pair_inj.mp r1 with ⟨hc, r2⟩
  rcases ZFSet.pair_inj.mp r2 with ⟨r3, r4⟩
  rcases ZFSet.pair_inj.mp r3 with ⟨hn, hL⟩
  rcases ZFSet.pair_inj.mp r4 with ⟨r5, hl⟩
  rcases ZFSet.pair_inj.mp r5 with ⟨hh, hfv⟩
  exact ⟨vnNat_injective hk, vnNat_injective hc, vnNat_injective hn, hL,
    vnNat_injective hh, hfv, vnNat_injective hl⟩

private theorem rank_syntaxEntry_lt_ω {kind code n hasTh listLen : ℕ} {L fvSet : ZFSet.{0}}
    (hL : L.rank < Ordinal.omega0) (hfv : fvSet.rank < Ordinal.omega0) :
    (syntaxEntry kind code n L hasTh fvSet listLen).rank < Ordinal.omega0 :=
  rank_kpair_lt_ω (rank_vnNat_lt_ω _)
    (rank_kpair_lt_ω (rank_vnNat_lt_ω _)
      (rank_kpair_lt_ω (rank_kpair_lt_ω (rank_vnNat_lt_ω _) hL)
        (rank_kpair_lt_ω (rank_kpair_lt_ω (rank_vnNat_lt_ω _) hfv) (rank_vnNat_lt_ω _))))

/-- Canonical `V_ω`-bounded table of all valid `(OrigTerm, OrigTermList, OrigFormula)` entries. -/
noncomputable def origSyntaxTable : ZFSet.{0} :=
  ZFSet.sep (fun p =>
    (∃ t : OrigTerm, p = syntaxEntry 0 (origTermCode t) ((toTokensTerm t).map symCode).length
        (listToSeqGraph ((toTokensTerm t).map symCode)) (if hasThetaTerm t then 1 else 0)
        (finsetToZFSet (freeVarsTerm t)) 0) ∨
    (∃ ts : OrigTermList, p = syntaxEntry 1 (origTermListCode ts) ((toTokensTermList ts).map symCode).length
        (listToSeqGraph ((toTokensTermList ts).map symCode)) (if hasThetaTermList ts then 1 else 0)
        (finsetToZFSet (freeVarsTermList ts)) ts.len) ∨
    (∃ P : OrigFormula, p = syntaxEntry 2 (origFormulaCode P) ((toTokens P).map symCode).length
        (listToSeqGraph ((toTokens P).map symCode)) (if hasTheta P then 1 else 0)
        (finsetToZFSet (freeVars P)) 0))
    (ZFSet.vonNeumann Ordinal.omega0)

theorem origSyntaxTable_rank_le : origSyntaxTable.rank ≤ Ordinal.omega0 := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  exact ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1

theorem origSyntaxTable_mem_ambient {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ) :
    origSyntaxTable ∈ ZFSet.vonNeumann δ :=
  ZFSet.mem_vonNeumann.mpr (lt_of_le_of_lt origSyntaxTable_rank_le hωδ)

private theorem pair_eq_pair_iff {a b c d : ZFSet.{0}} :
    ZFSet.pair a b = ZFSet.pair c d ↔ a = c ∧ b = d :=
  ⟨ZFSet.pair_inj.mp, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

private theorem raw_mem_origSyntaxTable_k0 {c n L hT fv : ZFSet.{0}}
    (h : (vnNat.{0} 0).pair (c.pair ((n.pair L).pair ((hT.pair fv).pair (vnNat.{0} 0)))) ∈ origSyntaxTable) :
    ∃ t : OrigTerm, c = vnNat.{0} (origTermCode t) ∧ n = vnNat.{0} ((toTokensTerm t).map symCode).length ∧
      L = listToSeqGraph ((toTokensTerm t).map symCode) ∧ hT = vnNat.{0} (if hasThetaTerm t then 1 else 0) ∧
      fv = finsetToZFSet (freeVarsTerm t) := by
  rcases (ZFSet.mem_sep.mp h).2 with (⟨t, ht⟩ | ⟨ts, hts⟩ | ⟨P, hP⟩)
  · simp only [syntaxEntry, pair_eq_pair_iff] at ht
    exact ⟨t, ht.2.1, ht.2.2.1.1, ht.2.2.1.2, ht.2.2.2.1.1, ht.2.2.2.1.2⟩
  · simp only [syntaxEntry, pair_eq_pair_iff] at hts
    have := vnNat_injective hts.1; omega
  · simp only [syntaxEntry, pair_eq_pair_iff] at hP
    have := vnNat_injective hP.1; omega

private theorem raw_mem_origSyntaxTable_k1 {c n L hT fv l : ZFSet.{0}}
    (h : (vnNat.{0} 1).pair (c.pair ((n.pair L).pair ((hT.pair fv).pair l))) ∈ origSyntaxTable) :
    ∃ ts : OrigTermList, c = vnNat.{0} (origTermListCode ts) ∧ n = vnNat.{0} ((toTokensTermList ts).map symCode).length ∧
      L = listToSeqGraph ((toTokensTermList ts).map symCode) ∧ hT = vnNat.{0} (if hasThetaTermList ts then 1 else 0) ∧
      fv = finsetToZFSet (freeVarsTermList ts) ∧ l = vnNat.{0} ts.len := by
  rcases (ZFSet.mem_sep.mp h).2 with (⟨t, ht⟩ | ⟨ts, hts⟩ | ⟨P, hP⟩)
  · simp only [syntaxEntry, pair_eq_pair_iff] at ht
    have := vnNat_injective ht.1; omega
  · simp only [syntaxEntry, pair_eq_pair_iff] at hts
    exact ⟨ts, hts.2.1, hts.2.2.1.1, hts.2.2.1.2, hts.2.2.2.1.1, hts.2.2.2.1.2, hts.2.2.2.2⟩
  · simp only [syntaxEntry, pair_eq_pair_iff] at hP
    have := vnNat_injective hP.1; omega

private theorem raw_mem_origSyntaxTable_k2 {c n L hT fv : ZFSet.{0}}
    (h : (vnNat.{0} 2).pair (c.pair ((n.pair L).pair ((hT.pair fv).pair (vnNat.{0} 0)))) ∈ origSyntaxTable) :
    ∃ P : OrigFormula, c = vnNat.{0} (origFormulaCode P) ∧ n = vnNat.{0} ((toTokens P).map symCode).length ∧
      L = listToSeqGraph ((toTokens P).map symCode) ∧ hT = vnNat.{0} (if hasTheta P then 1 else 0) ∧
      fv = finsetToZFSet (freeVars P) := by
  rcases (ZFSet.mem_sep.mp h).2 with (⟨t, ht⟩ | ⟨ts, hts⟩ | ⟨P, hP⟩)
  · simp only [syntaxEntry, pair_eq_pair_iff] at ht
    have := vnNat_injective ht.1; omega
  · simp only [syntaxEntry, pair_eq_pair_iff] at hts
    have := vnNat_injective hts.1; omega
  · simp only [syntaxEntry, pair_eq_pair_iff] at hP
    exact ⟨P, hP.2.1, hP.2.2.1.1, hP.2.2.1.2, hP.2.2.2.1.1, hP.2.2.2.1.2⟩

theorem entry_mem_origSyntaxTable_iff {k c n hT l : ℕ} {L fv : ZFSet.{0}} :
    syntaxEntry k c n L hT fv l ∈ origSyntaxTable ↔
      (k = 0 ∧ ∃ t : OrigTerm, c = origTermCode t ∧ n = ((toTokensTerm t).map symCode).length ∧
        L = listToSeqGraph ((toTokensTerm t).map symCode) ∧ hT = (if hasThetaTerm t then 1 else 0) ∧
        fv = finsetToZFSet (freeVarsTerm t) ∧ l = 0) ∨
      (k = 1 ∧ ∃ ts : OrigTermList, c = origTermListCode ts ∧ n = ((toTokensTermList ts).map symCode).length ∧
        L = listToSeqGraph ((toTokensTermList ts).map symCode) ∧ hT = (if hasThetaTermList ts then 1 else 0) ∧
        fv = finsetToZFSet (freeVarsTermList ts) ∧ l = ts.len) ∨
      (k = 2 ∧ ∃ P : OrigFormula, c = origFormulaCode P ∧ n = ((toTokens P).map symCode).length ∧
        L = listToSeqGraph ((toTokens P).map symCode) ∧ hT = (if hasTheta P then 1 else 0) ∧
        fv = finsetToZFSet (freeVars P) ∧ l = 0) := by
  unfold origSyntaxTable
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, (⟨t, ht⟩ | ⟨ts, hts⟩ | ⟨P, hP⟩)⟩
    · rcases syntaxEntry_inj ht with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inl ⟨rfl, t, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases syntaxEntry_inj hts with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inr (Or.inl ⟨rfl, ts, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · rcases syntaxEntry_inj hP with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact Or.inr (Or.inr ⟨rfl, P, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · rintro (⟨rfl, t, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, ts, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, P, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · exact ⟨ZFSet.mem_vonNeumann.mpr (rank_syntaxEntry_lt_ω
        (listToSeqGraph_rank_lt_omega0 _) (finsetToZFSet_rank_lt_omega0 _)), Or.inl ⟨t, rfl⟩⟩
    · exact ⟨ZFSet.mem_vonNeumann.mpr (rank_syntaxEntry_lt_ω
        (listToSeqGraph_rank_lt_omega0 _) (finsetToZFSet_rank_lt_omega0 _)), Or.inr (Or.inl ⟨ts, rfl⟩)⟩
    · exact ⟨ZFSet.mem_vonNeumann.mpr (rank_syntaxEntry_lt_ω
        (listToSeqGraph_rank_lt_omega0 _) (finsetToZFSet_rank_lt_omega0 _)), Or.inr (Or.inr ⟨P, rfl⟩)⟩

/-- Pure-`{∈}` membership test for `syntaxEntry kind code n L hasTh fvSet listLen ∈ T`. -/
def hasSyntaxEntryAt (kind code n L hasTh fvSet listLen T : Var) : Formula :=
  exN 5 -- p1=4 (⟨n,L⟩), p2=3 (⟨hasTh,fvSet⟩), p3=2 (⟨p2,listLen⟩), p4=1 (⟨p1,p3⟩), p5=0 (⟨code,p4⟩)
    (.c (kpairAt (varAt 4) (liftBy 5 n) (liftBy 5 L))
      (.c (kpairAt (varAt 3) (liftBy 5 hasTh) (liftBy 5 fvSet))
        (.c (kpairAt (varAt 2) (varAt 3) (liftBy 5 listLen))
          (.c (kpairAt (varAt 1) (varAt 4) (varAt 2))
            (.c (kpairAt (varAt 0) (liftBy 5 code) (varAt 1))
              (hasPairAt (liftBy 5 kind) (varAt 0) (liftBy 5 T)))))))

theorem hasSyntaxEntryAt_wellScoped {d : ℕ} {kind code n L hasTh fvSet listLen T : Var}
    (hk : WellScopedVar d kind = true) (hc : WellScopedVar d code = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true)
    (hh : WellScopedVar d hasTh = true) (hfv : WellScopedVar d fvSet = true)
    (hl : WellScopedVar d listLen = true) (hT : WellScopedVar d T = true) :
    WellScoped d (hasSyntaxEntryAt kind code n L hasTh fvSet listLen T) = true :=
  ws_exN (n := 5)
    (ws_c (kpairAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 5) hn) (ws_liftBy (n := 5) hL))
      (ws_c (kpairAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 5) hh) (ws_liftBy (n := 5) hfv))
        (ws_c (kpairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hl))
          (ws_c (kpairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (kpairAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 5) hc) (ws_varAt (by omega)))
              (hasPairAt_wellScoped (ws_liftBy (n := 5) hk) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT)))))))

theorem hasSyntaxEntryAt_len_le {d : ℕ} {kind code n L hasTh fvSet listLen T : Var}
    (hk : WellScopedVar d kind = true) (hc : WellScopedVar d code = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true)
    (hh : WellScopedVar d hasTh = true) (hfv : WellScopedVar d fvSet = true)
    (hl : WellScopedVar d listLen = true) (hT : WellScopedVar d T = true) :
    (hasSyntaxEntryAt kind code n L hasTh fvSet listLen T).len ≤ 1300 + 60 * d := by
  unfold hasSyntaxEntryAt; simp only [exN_len, formula_len_c]
  have h1 := kpairAt_len_le (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hn) (ws_liftBy (n := 5) hL)
  have h2 := kpairAt_len_le (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_liftBy (n := 5) hh) (ws_liftBy (n := 5) hfv)
  have h3 := kpairAt_len_le (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_liftBy (n := 5) hl)
  have h4 := kpairAt_len_le (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega))
  have h5 := kpairAt_len_le (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_liftBy (n := 5) hc) (ws_varAt (d := d + 5) (k := 1) (by omega))
  have h6 := hasPairAt_len_le (ws_liftBy (n := 5) hk) (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
  omega

theorem eval_hasSyntaxEntryAt_any {δ : Ordinal.{0}} {d : ℕ}
    {kind code n L hasTh fvSet listLen T : Var}
    (hk : WellScopedVar d kind = true) (hc : WellScopedVar d code = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true)
    (hh : WellScopedVar d hasTh = true) (hfv : WellScopedVar d fvSet = true)
    (hl : WellScopedVar d listLen = true) (hT : WellScopedVar d T = true)
    {h : WellScoped d (hasSyntaxEntryAt kind code n L hasTh fvSet listLen T) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (hasSyntaxEntryAt kind code n L hasTh fvSet listLen T) h A env ↔
      ZFSet.pair (EvalVar kind hk A env).val
        (ZFSet.pair (EvalVar code hc A env).val
          (ZFSet.pair (ZFSet.pair (EvalVar n hn A env).val (EvalVar L hL A env).val)
            (ZFSet.pair (ZFSet.pair (EvalVar hasTh hh A env).val (EvalVar fvSet hfv A env).val)
              (EvalVar listLen hl A env).val))) ∈
        (EvalVar T hT A env).val := by
  unfold hasSyntaxEntryAt at h ⊢
  have w1 := kpairAt_wellScoped (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hn) (ws_liftBy (n := 5) hL)
  have w2 := kpairAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_liftBy (n := 5) hh) (ws_liftBy (n := 5) hfv)
  have w3 := kpairAt_wellScoped (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_liftBy (n := 5) hl)
  have w4 := kpairAt_wellScoped (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega))
  have w5 := kpairAt_wellScoped (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_liftBy (n := 5) hc) (ws_varAt (d := d + 5) (k := 1) (by omega))
  have w6 := hasPairAt_wellScoped (ws_liftBy (n := 5) hk) (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
  have hbd_ws := ws_c w1 (ws_c w2 (ws_c w3 (ws_c w4 (ws_c w5 w6))))
  rw [eval_exN5_any hbd_ws A env]
  constructor
  · rintro ⟨p1, p2, p3, p4, p5, hbd⟩
    let env5 := pushEnv p5 (pushEnv p4 (pushEnv p3 (pushEnv p2 (pushEnv p1 env))))
    rw [eval_c_any w1 (ws_c w2 (ws_c w3 (ws_c w4 (ws_c w5 w6)))) A env5] at hbd; rcases hbd with ⟨e1, hbd⟩
    rw [eval_c_any w2 (ws_c w3 (ws_c w4 (ws_c w5 w6))) A env5] at hbd; rcases hbd with ⟨e2, hbd⟩
    rw [eval_c_any w3 (ws_c w4 (ws_c w5 w6)) A env5] at hbd; rcases hbd with ⟨e3, hbd⟩
    rw [eval_c_any w4 (ws_c w5 w6) A env5] at hbd; rcases hbd with ⟨e4, hbd⟩
    rw [eval_c_any w5 w6 A env5] at hbd; rcases hbd with ⟨e5, e6⟩
    have hp1 := (eval_kpairAt_any (ws_varAt (by omega)) (ws_liftBy (n := 5) hn) (ws_liftBy (n := 5) hL) A env5).mp e1
    rw [ev_v4, ev_l5 hn, ev_l5 hL] at hp1
    have hp2 := (eval_kpairAt_any (ws_varAt (by omega)) (ws_liftBy (n := 5) hh) (ws_liftBy (n := 5) hfv) A env5).mp e2
    rw [ev_v3, ev_l5 hh, ev_l5 hfv] at hp2
    have hp3 := (eval_kpairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hl) A env5).mp e3
    rw [ev_v2, ev_v3, ev_l5 hl, hp2] at hp3
    have hp4 := (eval_kpairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A env5).mp e4
    rw [ev_v1, ev_v4, ev_v2, hp1, hp3] at hp4
    have hp5 := (eval_kpairAt_any (ws_varAt (by omega)) (ws_liftBy (n := 5) hc) (ws_varAt (by omega)) A env5).mp e5
    rw [ev_v0, ev_l5 hc, ev_v1, hp4] at hp5
    have hmem := (eval_hasPairAt_any (ws_liftBy (n := 5) hk) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT) A env5).mp e6
    rwa [ev_l5 hk, ev_v0, ev_l5 hT, hp5] at hmem
  · intro hmem
    have hV5 := mem_ambient_pair_right (EvalVar T hT A env).property hmem
    have hV4 := (mem_ambient_of_kpair_mem hV5).2
    have ⟨hV1, hV3⟩ := mem_ambient_of_kpair_mem hV4
    have hV2 := (mem_ambient_of_kpair_mem hV3).1
    let p1 : RankModel δ := ⟨ZFSet.pair (EvalVar n hn A env).val (EvalVar L hL A env).val, hV1⟩
    let p2 : RankModel δ := ⟨ZFSet.pair (EvalVar hasTh hh A env).val (EvalVar fvSet hfv A env).val, hV2⟩
    let p3 : RankModel δ := ⟨ZFSet.pair p2.val (EvalVar listLen hl A env).val, hV3⟩
    let p4 : RankModel δ := ⟨ZFSet.pair p1.val p3.val, hV4⟩
    let p5 : RankModel δ := ⟨ZFSet.pair (EvalVar code hc A env).val p4.val, hV5⟩
    let env5 := pushEnv p5 (pushEnv p4 (pushEnv p3 (pushEnv p2 (pushEnv p1 env))))
    refine ⟨p1, p2, p3, p4, p5, ?_⟩
    refine (eval_c_any w1 (ws_c w2 (ws_c w3 (ws_c w4 (ws_c w5 w6)))) A env5).mpr ⟨
      (eval_kpairAt_any (ws_varAt (by omega)) (ws_liftBy (n := 5) hn) (ws_liftBy (n := 5) hL) A env5).mpr
        (by rw [ev_v4, ev_l5 hn, ev_l5 hL]), ?_⟩
    refine (eval_c_any w2 (ws_c w3 (ws_c w4 (ws_c w5 w6))) A env5).mpr ⟨
      (eval_kpairAt_any (ws_varAt (by omega)) (ws_liftBy (n := 5) hh) (ws_liftBy (n := 5) hfv) A env5).mpr
        (by rw [ev_v3, ev_l5 hh, ev_l5 hfv]), ?_⟩
    refine (eval_c_any w3 (ws_c w4 (ws_c w5 w6)) A env5).mpr ⟨
      (eval_kpairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hl) A env5).mpr
        (by rw [ev_v2, ev_v3, ev_l5 hl]), ?_⟩
    refine (eval_c_any w4 (ws_c w5 w6) A env5).mpr ⟨
      (eval_kpairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A env5).mpr
        (by rw [ev_v1, ev_v4, ev_v2]), ?_⟩
    refine (eval_c_any w5 w6 A env5).mpr ⟨
      (eval_kpairAt_any (ws_varAt (by omega)) (ws_liftBy (n := 5) hc) (ws_varAt (by omega)) A env5).mpr
        (by rw [ev_v0, ev_l5 hc, ev_v1]),
      (eval_hasPairAt_any (ws_liftBy (n := 5) hk) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT) A env5).mpr
        (by rw [ev_l5 hk, ev_v0, ev_l5 hT]; exact hmem)⟩

/-! ### Reusable Code, Entry, and Sequence Builders for the 13 Syntax Clauses -/

/-- `out = Nat.pair tag vx`. -/
def natPairTagAt (tag : ℕ) (vx out : Var) : Formula :=
  .q (.c (smallNatAt tag (.b .z)) (natPairAt (.b .z) (liftVar vx) (liftVar out)))

private theorem natPairTagAt_ws (tag : ℕ) {d : ℕ} {vx out : Var}
    (hx : WellScopedVar d vx = true) (ho : WellScopedVar d out = true) :
    WellScoped d (natPairTagAt tag vx out) = true :=
  ws_q (ws_c (smallNatAt_wellScoped tag (ws_b0 d))
    (natPairAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)))

private theorem natPairTagAt_len_le (tag : ℕ) {d : ℕ} {vx out : Var}
    (hx : WellScopedVar d vx = true) (ho : WellScopedVar d out = true) :
    (natPairTagAt tag vx out).len ≤ 16600 + 65 * tag + 470 * d := by
  unfold natPairTagAt; rw [formula_len_q, formula_len_c]
  have h1 := smallNatAt_len_le tag (ws_b0 d)
  have h2 := natPairAt_len_le (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)
  omega

private theorem eval_natPairTagAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (tag : ℕ) {d : ℕ} {vx out : Var}
    {hx : WellScopedVar d vx = true} {ho : WellScopedVar d out = true}
    {h : WellScoped d (natPairTagAt tag vx out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (xn : ℕ)
    (hxval : (EvalVar vx hx A env).val = vnNat.{0} xn) :
    Eval rankMem (natPairTagAt tag vx out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (Nat.pair tag xn) := by
  unfold natPairTagAt at h ⊢
  have h1 := smallNatAt_wellScoped tag (ws_b0 d)
  have h2 := natPairAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)
  rw [eval_q_any (ws_c h1 h2) A env]
  constructor
  · rintro ⟨tr, hbd⟩
    rcases (eval_c_any h1 h2 A (pushEnv tr env)).mp hbd with ⟨ht, hp⟩
    have hteq := (eval_smallNatAt_rankMem_iff hωδ tag (ws_b0 d) A _).mp ht
    rw [evalVar_b0_eq] at hteq
    have hpeq := (eval_natPairAt_any hωδ (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)
      A _ tag xn (by rw [evalVar_b0_eq, hteq]) (by rw [evalVar_liftVar_eq hx, hxval])).mp hp
    rwa [evalVar_liftVar_eq ho] at hpeq
  · intro hoVal
    let tr : RankModel δ := ⟨vnNat.{0} tag, vnNat_mem_vonNeumann_of_omega0_le hωδ tag⟩
    refine ⟨tr, (eval_c_any h1 h2 A (pushEnv tr env)).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ tag (ws_b0 d) A _).mpr (by rw [evalVar_b0_eq]),
      (eval_natPairAt_any hωδ (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)
        A _ tag xn (by rw [evalVar_b0_eq]) (by rw [evalVar_liftVar_eq hx, hxval])).mpr
        (by rw [evalVar_liftVar_eq ho, hoVal])⟩⟩

/-- `out = Nat.pair tag (Nat.pair vx y)`. -/
def natPairTag2At (tag : ℕ) (vx y out : Var) : Formula :=
  .q (.c (natPairAt (liftVar vx) (liftVar y) (.b .z))
    (natPairTagAt tag (.b .z) (liftVar out)))

private theorem natPairTag2At_ws (tag : ℕ) {d : ℕ} {vx y out : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d y = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (natPairTag2At tag vx y out) = true :=
  ws_q (ws_c (natPairAt_relWellScoped2 (liftVar_wellScoped hx) (liftVar_wellScoped hy) (ws_b0 d))
    (natPairTagAt_ws tag (ws_b0 d) (liftVar_wellScoped ho)))

private theorem natPairTag2At_len_le (tag : ℕ) {d : ℕ} {vx y out : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d y = true)
    (ho : WellScopedVar d out = true) :
    (natPairTag2At tag vx y out).len ≤ 33600 + 65 * tag + 950 * d := by
  unfold natPairTag2At; rw [formula_len_q, formula_len_c]
  have h1 := natPairAt_len_le (liftVar_wellScoped hx) (liftVar_wellScoped hy) (ws_b0 d)
  have h2 := natPairTagAt_len_le tag (ws_b0 d) (liftVar_wellScoped ho)
  omega

private theorem eval_natPairTag2At_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (tag : ℕ) {d : ℕ} {vx y out : Var}
    {hx : WellScopedVar d vx = true} {hy : WellScopedVar d y = true}
    {ho : WellScopedVar d out = true}
    {h : WellScoped d (natPairTag2At tag vx y out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (xn yn : ℕ)
    (hxval : (EvalVar vx hx A env).val = vnNat.{0} xn)
    (hyval : (EvalVar y hy A env).val = vnNat.{0} yn) :
    Eval rankMem (natPairTag2At tag vx y out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (Nat.pair tag (Nat.pair xn yn)) := by
  unfold natPairTag2At at h ⊢
  have h1 := natPairAt_relWellScoped2 (liftVar_wellScoped hx) (liftVar_wellScoped hy) (ws_b0 d)
  have h2 := natPairTagAt_ws tag (ws_b0 d) (liftVar_wellScoped ho)
  rw [eval_q_any (ws_c h1 h2) A env]
  constructor
  · rintro ⟨pr, hbd⟩
    rcases (eval_c_any h1 h2 A (pushEnv pr env)).mp hbd with ⟨hp, ht⟩
    have hpeq := (eval_natPairAt_any hωδ (liftVar_wellScoped hx) (liftVar_wellScoped hy) (ws_b0 d)
      A _ xn yn (by rw [evalVar_liftVar_eq hx, hxval]) (by rw [evalVar_liftVar_eq hy, hyval])).mp hp
    rw [evalVar_b0_eq] at hpeq
    have hteq := (eval_natPairTagAt_any hωδ tag (hx := ws_b0 d) (ho := liftVar_wellScoped ho) A _ (Nat.pair xn yn)
      (by rw [evalVar_b0_eq, hpeq])).mp ht
    rwa [evalVar_liftVar_eq ho] at hteq
  · intro hoVal
    let pr : RankModel δ := ⟨vnNat.{0} (Nat.pair xn yn), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    refine ⟨pr, (eval_c_any h1 h2 A (pushEnv pr env)).mpr ⟨
      (eval_natPairAt_any hωδ (liftVar_wellScoped hx) (liftVar_wellScoped hy) (ws_b0 d)
        A _ xn yn (by rw [evalVar_liftVar_eq hx, hxval]) (by rw [evalVar_liftVar_eq hy, hyval])).mpr
        (by rw [evalVar_b0_eq]),
    (eval_natPairTagAt_any hωδ tag (hx := ws_b0 d) (ho := liftVar_wellScoped ho) A _ (Nat.pair xn yn)
        (by rw [evalVar_b0_eq])).mpr (by rw [evalVar_liftVar_eq ho, hoVal])⟩⟩

private theorem eval_exN6_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 6) φ = true) {h : WellScoped d (exN 6 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (exN 6 φ) h a env ↔
      ∃ y5 y4 y3 y2 y1 y0 : M,
        Eval E φ hφ a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) :=
  (eval_q_any (ws_q (ws_q (ws_q (ws_q (ws_q hφ))))) a env).trans
    (exists_congr fun _ => eval_exN5_any hφ a _)

/-- Helper: `syntaxEntry kind cv nv Lv hTv fvv listLen ∈ Tv` for constant `kind, listLen`. -/
def hasSynConstAt (kind listLen : ℕ) (c n L hTh fv T : Var) : Formula :=
  exN 2 (.c (smallNatAt kind (varAt 1))
    (.c (smallNatAt listLen (varAt 0))
      (hasSyntaxEntryAt (varAt 1) (liftBy 2 c) (liftBy 2 n) (liftBy 2 L)
        (liftBy 2 hTh) (liftBy 2 fv) (varAt 0) (liftBy 2 T))))

private theorem hasSynConstAt_ws (kind listLen : ℕ) {d : ℕ} {c n L hTh fv T : Var}
    (hc : WellScopedVar d c = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) (hh : WellScopedVar d hTh = true)
    (hfv : WellScopedVar d fv = true) (hT : WellScopedVar d T = true) :
    WellScoped d (hasSynConstAt kind listLen c n L hTh fv T) = true :=
  ws_exN (n := 2) (ws_c (smallNatAt_wellScoped kind (ws_varAt (by omega)))
    (ws_c (smallNatAt_wellScoped listLen (ws_varAt (by omega)))
      (hasSyntaxEntryAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 2) hc)
        (ws_liftBy (n := 2) hn) (ws_liftBy (n := 2) hL) (ws_liftBy (n := 2) hh)
        (ws_liftBy (n := 2) hfv) (ws_varAt (by omega)) (ws_liftBy (n := 2) hT))))

private theorem hasSynConstAt_len_le (kind listLen : ℕ) {d : ℕ} {c n L hTh fv T : Var}
    (hc : WellScopedVar d c = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) (hh : WellScopedVar d hTh = true)
    (hfv : WellScopedVar d fv = true) (hT : WellScopedVar d T = true) :
    (hasSynConstAt kind listLen c n L hTh fv T).len ≤ 1550 + 65 * (kind + listLen) + 75 * d := by
  unfold hasSynConstAt; simp only [exN_len, formula_len_c]
  have h1 := smallNatAt_len_le kind (ws_varAt (d := d + 2) (k := 1) (by omega))
  have h2 := smallNatAt_len_le listLen (ws_varAt (d := d + 2) (k := 0) (by omega))
  have h3 := hasSyntaxEntryAt_len_le (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_liftBy (n := 2) hc) (ws_liftBy (n := 2) hn) (ws_liftBy (n := 2) hL)
    (ws_liftBy (n := 2) hh) (ws_liftBy (n := 2) hfv) (ws_varAt (d := d + 2) (k := 0) (by omega))
    (ws_liftBy (n := 2) hT)
  omega

private theorem eval_hasSynConstAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (kind listLen : ℕ) {d : ℕ} {c n L hTh fv T : Var}
    {hc : WellScopedVar d c = true} {hn : WellScopedVar d n = true}
    {hL : WellScopedVar d L = true} {hh : WellScopedVar d hTh = true}
    {hfv : WellScopedVar d fv = true} {hT : WellScopedVar d T = true}
    {h : WellScoped d (hasSynConstAt kind listLen c n L hTh fv T) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (hasSynConstAt kind listLen c n L hTh fv T) h A env ↔
      ZFSet.pair (vnNat.{0} kind)
        (ZFSet.pair (EvalVar c hc A env).val
          (ZFSet.pair (ZFSet.pair (EvalVar n hn A env).val (EvalVar L hL A env).val)
            (ZFSet.pair (ZFSet.pair (EvalVar hTh hh A env).val (EvalVar fv hfv A env).val)
              (vnNat.{0} listLen)))) ∈ (EvalVar T hT A env).val := by
  unfold hasSynConstAt at h ⊢
  have w1 := smallNatAt_wellScoped kind (ws_varAt (d := d + 2) (k := 1) (by omega))
  have w2 := smallNatAt_wellScoped listLen (ws_varAt (d := d + 2) (k := 0) (by omega))
  have w3 := hasSyntaxEntryAt_wellScoped (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_liftBy (n := 2) hc) (ws_liftBy (n := 2) hn) (ws_liftBy (n := 2) hL)
    (ws_liftBy (n := 2) hh) (ws_liftBy (n := 2) hfv) (ws_varAt (d := d + 2) (k := 0) (by omega))
    (ws_liftBy (n := 2) hT)
  rw [eval_exN2_any (ws_c w1 (ws_c w2 w3)) A env]
  constructor
  · rintro ⟨kr, lr, hbd⟩
    rcases (eval_c_any w1 (ws_c w2 w3) A _).mp hbd with ⟨ek, hbd⟩
    rcases (eval_c_any w2 w3 A _).mp hbd with ⟨el, e3⟩
    have hkeq := (eval_smallNatAt_rankMem_iff hωδ kind (ws_varAt (by omega)) A _).mp ek; rw [ev_v1] at hkeq
    have hleq := (eval_smallNatAt_rankMem_iff hωδ listLen (ws_varAt (by omega)) A _).mp el; rw [ev_v0] at hleq
    have e3' := (eval_hasSyntaxEntryAt_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hc)
      (ws_liftBy (n := 2) hn) (ws_liftBy (n := 2) hL) (ws_liftBy (n := 2) hh)
      (ws_liftBy (n := 2) hfv) (ws_varAt (by omega)) (ws_liftBy (n := 2) hT) A _).mp e3
    rwa [ev_v1, ev_v0, ev_l2 hc, ev_l2 hn, ev_l2 hL, ev_l2 hh, ev_l2 hfv, ev_l2 hT, hkeq, hleq] at e3'
  · intro hmem
    let kr : RankModel δ := ⟨vnNat.{0} kind, vnNat_mem_vonNeumann_of_omega0_le hωδ kind⟩
    let lr : RankModel δ := ⟨vnNat.{0} listLen, vnNat_mem_vonNeumann_of_omega0_le hωδ listLen⟩
    refine ⟨kr, lr, (eval_c_any w1 (ws_c w2 w3) A _).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ kind (ws_varAt (by omega)) A _).mpr (by rw [ev_v1]),
      (eval_c_any w2 w3 A _).mpr ⟨
        (eval_smallNatAt_rankMem_iff hωδ listLen (ws_varAt (by omega)) A _).mpr (by rw [ev_v0]),
        (eval_hasSyntaxEntryAt_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hc)
          (ws_liftBy (n := 2) hn) (ws_liftBy (n := 2) hL) (ws_liftBy (n := 2) hh)
          (ws_liftBy (n := 2) hfv) (ws_varAt (by omega)) (ws_liftBy (n := 2) hT) A _).mpr
          (by rw [ev_v1, ev_v0, ev_l2 hc, ev_l2 hn, ev_l2 hL, ev_l2 hh, ev_l2 hfv, ev_l2 hT]; exact hmem)⟩⟩⟩

/-- Helper: `syntaxEntry 1 cv nv Lv hTv fvv listLenv ∈ Tv`. -/
def hasSynListAt (c n L hTh fv listLen T : Var) : Formula :=
  .q (.c (oneAt (.b .z))
    (hasSyntaxEntryAt (.b .z) (liftVar c) (liftVar n) (liftVar L)
      (liftVar hTh) (liftVar fv) (liftVar listLen) (liftVar T)))

private theorem hasSynListAt_ws {d : ℕ} {c n L hTh fv listLen T : Var}
    (hc : WellScopedVar d c = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) (hh : WellScopedVar d hTh = true)
    (hfv : WellScopedVar d fv = true) (hl : WellScopedVar d listLen = true)
    (hT : WellScopedVar d T = true) :
    WellScoped d (hasSynListAt c n L hTh fv listLen T) = true :=
  ws_q (ws_c (oneAt_wellScoped (ws_b0 d))
    (hasSyntaxEntryAt_wellScoped (ws_b0 d) (liftVar_wellScoped hc)
      (liftVar_wellScoped hn) (liftVar_wellScoped hL) (liftVar_wellScoped hh)
      (liftVar_wellScoped hfv) (liftVar_wellScoped hl) (liftVar_wellScoped hT)))

private theorem hasSynListAt_len_le {d : ℕ} {c n L hTh fv listLen T : Var}
    (hc : WellScopedVar d c = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) (hh : WellScopedVar d hTh = true)
    (hfv : WellScopedVar d fv = true) (hl : WellScopedVar d listLen = true)
    (hT : WellScopedVar d T = true) :
    (hasSynListAt c n L hTh fv listLen T).len ≤ 1500 + 70 * d := by
  unfold hasSynListAt; rw [formula_len_q, formula_len_c]
  have h1 := oneAt_len_le (ws_b0 d)
  have h2 := hasSyntaxEntryAt_len_le (ws_b0 d) (liftVar_wellScoped hc)
    (liftVar_wellScoped hn) (liftVar_wellScoped hL) (liftVar_wellScoped hh)
    (liftVar_wellScoped hfv) (liftVar_wellScoped hl) (liftVar_wellScoped hT)
  omega

private theorem eval_hasSynListAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {c n L hTh fv listLen T : Var}
    {hc : WellScopedVar d c = true} {hn : WellScopedVar d n = true}
    {hL : WellScopedVar d L = true} {hh : WellScopedVar d hTh = true}
    {hfv : WellScopedVar d fv = true} {hl : WellScopedVar d listLen = true}
    {hT : WellScopedVar d T = true}
    {h : WellScoped d (hasSynListAt c n L hTh fv listLen T) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (hasSynListAt c n L hTh fv listLen T) h A env ↔
      ZFSet.pair (vnNat.{0} 1)
        (ZFSet.pair (EvalVar c hc A env).val
          (ZFSet.pair (ZFSet.pair (EvalVar n hn A env).val (EvalVar L hL A env).val)
            (ZFSet.pair (ZFSet.pair (EvalVar hTh hh A env).val (EvalVar fv hfv A env).val)
              (EvalVar listLen hl A env).val))) ∈ (EvalVar T hT A env).val := by
  unfold hasSynListAt at h ⊢
  have w1 := oneAt_wellScoped (ws_b0 d)
  have w2 := hasSyntaxEntryAt_wellScoped (ws_b0 d) (liftVar_wellScoped hc)
    (liftVar_wellScoped hn) (liftVar_wellScoped hL) (liftVar_wellScoped hh)
    (liftVar_wellScoped hfv) (liftVar_wellScoped hl) (liftVar_wellScoped hT)
  rw [eval_q_any (ws_c w1 w2) A env]
  constructor
  · rintro ⟨kr, hbd⟩
    rcases (eval_c_any w1 w2 A _).mp hbd with ⟨ek, e2⟩
    have hkeq := (eval_oneAt_any (ws_b0 d) A _).mp ek
    rw [evalVar_b0_eq, ← vnNat_one_eq_singleton] at hkeq
    have e2' := (eval_hasSyntaxEntryAt_any (ws_b0 d) (liftVar_wellScoped hc)
      (liftVar_wellScoped hn) (liftVar_wellScoped hL) (liftVar_wellScoped hh)
      (liftVar_wellScoped hfv) (liftVar_wellScoped hl) (liftVar_wellScoped hT) A _).mp e2
    rwa [evalVar_b0_eq, evalVar_liftVar_eq hc, evalVar_liftVar_eq hn, evalVar_liftVar_eq hL,
      evalVar_liftVar_eq hh, evalVar_liftVar_eq hfv, evalVar_liftVar_eq hl, evalVar_liftVar_eq hT, hkeq] at e2'
  · intro hmem
    let kr : RankModel δ := ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le hωδ 1⟩
    refine ⟨kr, (eval_c_any w1 w2 A _).mpr ⟨
      (eval_oneAt_any (ws_b0 d) A _).mpr (by rw [evalVar_b0_eq]; exact vnNat_one_eq_singleton),
      (eval_hasSyntaxEntryAt_any (ws_b0 d) (liftVar_wellScoped hc)
        (liftVar_wellScoped hn) (liftVar_wellScoped hL) (liftVar_wellScoped hh)
        (liftVar_wellScoped hfv) (liftVar_wellScoped hl) (liftVar_wellScoped hT) A _).mpr
        (by rw [evalVar_b0_eq, evalVar_liftVar_eq hc, evalVar_liftVar_eq hn, evalVar_liftVar_eq hL,
              evalVar_liftVar_eq hh, evalVar_liftVar_eq hfv, evalVar_liftVar_eq hl, evalVar_liftVar_eq hT]
            exact hmem)⟩⟩

/-! ### Token-List Builders for the 13 Syntax Rules -/

/-- `[sym [a, b, c, d]]`. -/
def tokSymAt (a b c d : ℕ) (n L : Var) : Formula :=
  .q (.c (symConstCodeAt a b c d (.b .z)) (seqSingleAt (.b .z) (liftVar n) (liftVar L)))

private theorem tokSymAt_ws (a b c d_ : ℕ) {d : ℕ} {n L : Var}
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    WellScoped d (tokSymAt a b c d_ n L) = true :=
  ws_q (ws_c (symConstCodeAt_wellScoped a b c d_ (ws_b0 d))
    (seqSingleAt_wellScoped (ws_b0 d) (liftVar_wellScoped hn) (liftVar_wellScoped hL)))

private theorem tokSymAt_len_le (a b c d_ : ℕ) {d : ℕ} {n L : Var}
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    (tokSymAt a b c d_ n L).len ≤ 68000 + 65 * (a + b + c + d_) + 1600 * d := by
  unfold tokSymAt; rw [formula_len_q, formula_len_c]
  have h1 := symConstCodeAt_len_le a b c d_ (ws_b0 d)
  have h2 := seqSingleAt_len_le (ws_b0 d) (liftVar_wellScoped hn) (liftVar_wellScoped hL)
  omega

private theorem eval_tokSymAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (a b c d : ℕ) {dp : ℕ} {n L : Var}
    {hn : WellScopedVar dp n = true} {hL : WellScopedVar dp L = true}
    {h : WellScoped dp (tokSymAt a b c d n L) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) :
    Eval rankMem (tokSymAt a b c d n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0} 1 ∧
        (EvalVar L hL A env).val = listToSeqGraph [origEncode [a, b, c, d]] := by
  unfold tokSymAt at h ⊢
  have w1 := symConstCodeAt_wellScoped a b c d (ws_b0 dp)
  have w2 := seqSingleAt_wellScoped (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL)
  rw [eval_q_any (ws_c w1 w2) A env]
  constructor
  · rintro ⟨sr, hbd⟩
    rcases (eval_c_any w1 w2 A _).mp hbd with ⟨es, eq⟩
    have hseq := (eval_symConstCodeAt_any hωδ a b c d (ws_b0 dp) A _).mp es
    rw [evalVar_b0_eq] at hseq
    have eq' := (eval_seqSingleAt_any hωδ (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL)
      A _ (origEncode [a, b, c, d]) (by rw [evalVar_b0_eq, hseq])).mp eq
    rwa [evalVar_liftVar_eq hn, evalVar_liftVar_eq hL] at eq'
  · rintro ⟨hnv, hLv⟩
    let sr : RankModel δ := ⟨vnNat.{0} (origEncode [a, b, c, d]), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    refine ⟨sr, (eval_c_any w1 w2 A _).mpr ⟨
      (eval_symConstCodeAt_any hωδ a b c d (ws_b0 dp) A _).mpr (by rw [evalVar_b0_eq]),
      (eval_seqSingleAt_any hωδ (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL)
        A _ (origEncode [a, b, c, d]) (by rw [evalVar_b0_eq])).mpr
        ⟨by rw [evalVar_liftVar_eq hn, hnv], by rw [evalVar_liftVar_eq hL, hLv]⟩⟩⟩

/-- `[sym [a, b, i, 0]]`. -/
def tokSym1VarAt (a b : ℕ) (i n L : Var) : Formula :=
  .q (.c (symTag1CodeAt a b (liftVar i) (.b .z))
    (seqSingleAt (.b .z) (liftVar n) (liftVar L)))

private theorem tokSym1VarAt_ws (a b : ℕ) {d : ℕ} {i n L : Var}
    (hi : WellScopedVar d i = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) :
    WellScoped d (tokSym1VarAt a b i n L) = true :=
  ws_q (ws_c (symTag1CodeAt_ws a b (liftVar_wellScoped hi) (ws_b0 d))
    (seqSingleAt_wellScoped (ws_b0 d) (liftVar_wellScoped hn) (liftVar_wellScoped hL)))

private theorem tokSym1VarAt_len_le (a b : ℕ) {d : ℕ} {i n L : Var}
    (hi : WellScopedVar d i = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) :
    (tokSym1VarAt a b i n L).len ≤ 67000 + 65 * (a + b) + 1600 * d := by
  unfold tokSym1VarAt; rw [formula_len_q, formula_len_c]
  have h1 := symTag1CodeAt_len_le a b (liftVar_wellScoped hi) (ws_b0 d)
  have h2 := seqSingleAt_len_le (ws_b0 d) (liftVar_wellScoped hn) (liftVar_wellScoped hL)
  omega

private theorem eval_tokSym1VarAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (a b : ℕ) {dp : ℕ} {i n L : Var}
    {hi : WellScopedVar dp i = true} {hn : WellScopedVar dp n = true}
    {hL : WellScopedVar dp L = true} {h : WellScoped dp (tokSym1VarAt a b i n L) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) (in_ : ℕ)
    (hival : (EvalVar i hi A env).val = vnNat.{0} in_) :
    Eval rankMem (tokSym1VarAt a b i n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0} 1 ∧
        (EvalVar L hL A env).val = listToSeqGraph [origEncode [a, b, in_, 0]] := by
  unfold tokSym1VarAt at h ⊢
  have w1 := symTag1CodeAt_ws a b (liftVar_wellScoped hi) (ws_b0 dp)
  have w2 := seqSingleAt_wellScoped (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL)
  rw [eval_q_any (ws_c w1 w2) A env]
  constructor
  · rintro ⟨sr, hbd⟩
    rcases (eval_c_any w1 w2 A _).mp hbd with ⟨es, eq⟩
    have hseq := (eval_symTag1CodeAt_any hωδ a b (liftVar_wellScoped hi) (ws_b0 dp) A _ in_
      (by rw [evalVar_liftVar_eq hi, hival])).mp es
    rw [evalVar_b0_eq] at hseq
    have eq' := (eval_seqSingleAt_any hωδ (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL)
      A _ (origEncode [a, b, in_, 0]) (by rw [evalVar_b0_eq, hseq])).mp eq
    rwa [evalVar_liftVar_eq hn, evalVar_liftVar_eq hL] at eq'
  · rintro ⟨hnv, hLv⟩
    let sr : RankModel δ := ⟨vnNat.{0} (origEncode [a, b, in_, 0]), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    refine ⟨sr, (eval_c_any w1 w2 A _).mpr ⟨
      (eval_symTag1CodeAt_any hωδ a b (liftVar_wellScoped hi) (ws_b0 dp) A _ in_
        (by rw [evalVar_liftVar_eq hi, hival])).mpr (by rw [evalVar_b0_eq]),
      (eval_seqSingleAt_any hωδ (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL)
        A _ (origEncode [a, b, in_, 0]) (by rw [evalVar_b0_eq])).mpr
        ⟨by rw [evalVar_liftVar_eq hn, hnv], by rw [evalVar_liftVar_eq hL, hLv]⟩⟩⟩

/-- `[s1] ++ L1`. -/
def tokConsSymAt (a b c d : ℕ) (n1 L1 n L : Var) : Formula :=
  .q (.c (symConstCodeAt a b c d (.b .z))
    (seqConsAt (.b .z) (liftVar n1) (liftVar L1) (liftVar n) (liftVar L)))

private theorem tokConsSymAt_ws (a b c d : ℕ) {dp : ℕ} {n1 L1 n L : Var}
    (hn1 : WellScopedVar dp n1 = true) (hL1 : WellScopedVar dp L1 = true)
    (hn : WellScopedVar dp n = true) (hL : WellScopedVar dp L = true) :
    WellScoped dp (tokConsSymAt a b c d n1 L1 n L) = true :=
  ws_q (ws_c (symConstCodeAt_wellScoped a b c d (ws_b0 dp))
    (seqConsAt_wellScoped (ws_b0 dp) (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
      (liftVar_wellScoped hn) (liftVar_wellScoped hL)))

private theorem tokConsSymAt_len_le (a b c d : ℕ) {dp : ℕ} {n1 L1 n L : Var}
    (hn1 : WellScopedVar dp n1 = true) (hL1 : WellScopedVar dp L1 = true)
    (hn : WellScopedVar dp n = true) (hL : WellScopedVar dp L = true) :
    (tokConsSymAt a b c d n1 L1 n L).len ≤ 69000 + 65 * (a + b + c + d) + 1650 * dp := by
  unfold tokConsSymAt; rw [formula_len_q, formula_len_c]
  have h1 := symConstCodeAt_len_le a b c d (ws_b0 dp)
  have h2 := seqConsAt_len_le (ws_b0 dp) (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
    (liftVar_wellScoped hn) (liftVar_wellScoped hL)
  omega

private theorem eval_tokConsSymAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (a b c d : ℕ) {dp : ℕ} {n1 L1 n L : Var}
    {hn1 : WellScopedVar dp n1 = true} {hL1 : WellScopedVar dp L1 = true}
    {hn : WellScopedVar dp n = true} {hL : WellScopedVar dp L = true}
    {h : WellScoped dp (tokConsSymAt a b c d n1 L1 n L) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) (xs : List ℕ)
    (hn1v : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1v : (EvalVar L1 hL1 A env).val = listToSeqGraph xs) :
    Eval rankMem (tokConsSymAt a b c d n1 L1 n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0} (origEncode [a, b, c, d] :: xs).length ∧
        (EvalVar L hL A env).val = listToSeqGraph (origEncode [a, b, c, d] :: xs) := by
  unfold tokConsSymAt at h ⊢
  have w1 := symConstCodeAt_wellScoped a b c d (ws_b0 dp)
  have w2 := seqConsAt_wellScoped (ws_b0 dp) (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
    (liftVar_wellScoped hn) (liftVar_wellScoped hL)
  rw [eval_q_any (ws_c w1 w2) A env]
  constructor
  · rintro ⟨sr, hbd⟩
    rcases (eval_c_any w1 w2 A _).mp hbd with ⟨es, eq⟩
    have hseq := (eval_symConstCodeAt_any hωδ a b c d (ws_b0 dp) A _).mp es
    rw [evalVar_b0_eq] at hseq
    have eq' := (eval_seqConsAt_any hωδ (ws_b0 dp) (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
      (liftVar_wellScoped hn) (liftVar_wellScoped hL) A _ (origEncode [a, b, c, d]) xs
      (by rw [evalVar_b0_eq, hseq]) (by rw [evalVar_liftVar_eq hn1, hn1v])
      (by rw [evalVar_liftVar_eq hL1, hL1v])).mp eq
    rwa [evalVar_liftVar_eq hn, evalVar_liftVar_eq hL] at eq'
  · rintro ⟨hnv, hLv⟩
    let sr : RankModel δ := ⟨vnNat.{0} (origEncode [a, b, c, d]), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    refine ⟨sr, (eval_c_any w1 w2 A _).mpr ⟨
      (eval_symConstCodeAt_any hωδ a b c d (ws_b0 dp) A _).mpr (by rw [evalVar_b0_eq]),
      (eval_seqConsAt_any hωδ (ws_b0 dp) (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
        (liftVar_wellScoped hn) (liftVar_wellScoped hL) A _ (origEncode [a, b, c, d]) xs
        (by rw [evalVar_b0_eq]) (by rw [evalVar_liftVar_eq hn1, hn1v])
        (by rw [evalVar_liftVar_eq hL1, hL1v])).mpr
        ⟨by rw [evalVar_liftVar_eq hn, hnv], by rw [evalVar_liftVar_eq hL, hLv]⟩⟩⟩

/-- `L1 ++ [s]`. -/
def tokSnocSymAt (a b c d : ℕ) (n1 L1 n L : Var) : Formula :=
  .q (.c (symConstCodeAt a b c d (.b .z))
    (seqSnocAt (liftVar n1) (liftVar L1) (.b .z) (liftVar n) (liftVar L)))

private theorem tokSnocSymAt_ws (a b c d : ℕ) {dp : ℕ} {n1 L1 n L : Var}
    (hn1 : WellScopedVar dp n1 = true) (hL1 : WellScopedVar dp L1 = true)
    (hn : WellScopedVar dp n = true) (hL : WellScopedVar dp L = true) :
    WellScoped dp (tokSnocSymAt a b c d n1 L1 n L) = true :=
  ws_q (ws_c (symConstCodeAt_wellScoped a b c d (ws_b0 dp))
    (seqSnocAt_wellScoped (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
      (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL)))

private theorem tokSnocSymAt_len_le (a b c d : ℕ) {dp : ℕ} {n1 L1 n L : Var}
    (hn1 : WellScopedVar dp n1 = true) (hL1 : WellScopedVar dp L1 = true)
    (hn : WellScopedVar dp n = true) (hL : WellScopedVar dp L = true) :
    (tokSnocSymAt a b c d n1 L1 n L).len ≤ 69000 + 65 * (a + b + c + d) + 1650 * dp := by
  unfold tokSnocSymAt; rw [formula_len_q, formula_len_c]
  have h1 := symConstCodeAt_len_le a b c d (ws_b0 dp)
  have h2 := seqSnocAt_len_le (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
    (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL)
  omega

private theorem eval_tokSnocSymAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (a b c d : ℕ) {dp : ℕ} {n1 L1 n L : Var}
    {hn1 : WellScopedVar dp n1 = true} {hL1 : WellScopedVar dp L1 = true}
    {hn : WellScopedVar dp n = true} {hL : WellScopedVar dp L = true}
    {h : WellScoped dp (tokSnocSymAt a b c d n1 L1 n L) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) (xs : List ℕ)
    (hn1v : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1v : (EvalVar L1 hL1 A env).val = listToSeqGraph xs) :
    Eval rankMem (tokSnocSymAt a b c d n1 L1 n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0} (xs ++ [origEncode [a, b, c, d]]).length ∧
        (EvalVar L hL A env).val = listToSeqGraph (xs ++ [origEncode [a, b, c, d]]) := by
  unfold tokSnocSymAt at h ⊢
  have w1 := symConstCodeAt_wellScoped a b c d (ws_b0 dp)
  have w2 := seqSnocAt_wellScoped (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
    (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL)
  rw [eval_q_any (ws_c w1 w2) A env]
  constructor
  · rintro ⟨sr, hbd⟩
    rcases (eval_c_any w1 w2 A _).mp hbd with ⟨es, eq⟩
    have hseq := (eval_symConstCodeAt_any hωδ a b c d (ws_b0 dp) A _).mp es
    rw [evalVar_b0_eq] at hseq
    have eq' := (eval_seqSnocAt_any hωδ (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
      (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL) A _ xs (origEncode [a, b, c, d])
      (by rw [evalVar_liftVar_eq hn1, hn1v]) (by rw [evalVar_liftVar_eq hL1, hL1v])
      (by rw [evalVar_b0_eq, hseq])).mp eq
    rwa [evalVar_liftVar_eq hn, evalVar_liftVar_eq hL] at eq'
  · rintro ⟨hnv, hLv⟩
    let sr : RankModel δ := ⟨vnNat.{0} (origEncode [a, b, c, d]), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    refine ⟨sr, (eval_c_any w1 w2 A _).mpr ⟨
      (eval_symConstCodeAt_any hωδ a b c d (ws_b0 dp) A _).mpr (by rw [evalVar_b0_eq]),
      (eval_seqSnocAt_any hωδ (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
        (ws_b0 dp) (liftVar_wellScoped hn) (liftVar_wellScoped hL) A _ xs (origEncode [a, b, c, d])
        (by rw [evalVar_liftVar_eq hn1, hn1v]) (by rw [evalVar_liftVar_eq hL1, hL1v])
        (by rw [evalVar_b0_eq])).mpr
        ⟨by rw [evalVar_liftVar_eq hn, hnv], by rw [evalVar_liftVar_eq hL, hLv]⟩⟩⟩

/-- `[s1, s2] ++ L1 ++ [s3]`. -/
def tokWrap21At (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : ℕ)
    (n1 L1 n L : Var) : Formula :=
  exN 4 (.c (tokConsSymAt a2 b2 c2 d2 (liftBy 4 n1) (liftBy 4 L1) (varAt 3) (varAt 2))
    (.c (tokConsSymAt a1 b1 c1 d1 (varAt 3) (varAt 2) (varAt 1) (varAt 0))
      (tokSnocSymAt a3 b3 c3 d3 (varAt 1) (varAt 0) (liftBy 4 n) (liftBy 4 L))))

private theorem tokWrap21At_ws (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : ℕ)
    {d : ℕ} {n1 L1 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    WellScoped d (tokWrap21At a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 n1 L1 n L) = true :=
  ws_exN (n := 4)
    (ws_c (tokConsSymAt_ws a2 b2 c2 d2 (ws_liftBy (n := 4) hn1) (ws_liftBy (n := 4) hL1) (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (tokConsSymAt_ws a1 b1 c1 d1 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
        (tokSnocSymAt_ws a3 b3 c3 d3 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hn) (ws_liftBy (n := 4) hL))))

private theorem tokWrap21At_len_le (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : ℕ)
    {d : ℕ} {n1 L1 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    (tokWrap21At a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 n1 L1 n L).len ≤
      228000 + 65 * (a1 + b1 + c1 + d1 + a2 + b2 + c2 + d2 + a3 + b3 + c3 + d3) + 5200 * d := by
  unfold tokWrap21At; simp only [exN_len, formula_len_c]
  have h1 := tokConsSymAt_len_le a2 b2 c2 d2 (ws_liftBy (n := 4) hn1) (ws_liftBy (n := 4) hL1)
    (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega))
  have h2 := tokConsSymAt_len_le a1 b1 c1 d1
    (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega))
    (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have h3 := tokSnocSymAt_len_le a3 b3 c3 d3
    (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_liftBy (n := 4) hn) (ws_liftBy (n := 4) hL)
  omega

private theorem eval_tokWrap21At_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 : ℕ) {dp : ℕ} {n1 L1 n L : Var}
    {hn1 : WellScopedVar dp n1 = true} {hL1 : WellScopedVar dp L1 = true}
    {hn : WellScopedVar dp n = true} {hL : WellScopedVar dp L = true}
    {h : WellScoped dp (tokWrap21At a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 n1 L1 n L) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) (xs : List ℕ)
    (hn1v : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1v : (EvalVar L1 hL1 A env).val = listToSeqGraph xs) :
    Eval rankMem (tokWrap21At a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3 n1 L1 n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0}
        ([origEncode [a1, b1, c1, d1], origEncode [a2, b2, c2, d2]] ++ xs ++
          [origEncode [a3, b3, c3, d3]]).length ∧
      (EvalVar L hL A env).val = listToSeqGraph
        ([origEncode [a1, b1, c1, d1], origEncode [a2, b2, c2, d2]] ++ xs ++
          [origEncode [a3, b3, c3, d3]]) := by
  unfold tokWrap21At at h ⊢
  have w1 := tokConsSymAt_ws a2 b2 c2 d2 (ws_liftBy (n := 4) hn1) (ws_liftBy (n := 4) hL1) (ws_varAt (d := dp + 4) (k := 3) (by omega)) (ws_varAt (d := dp + 4) (k := 2) (by omega))
  have w2 := tokConsSymAt_ws a1 b1 c1 d1 (ws_varAt (d := dp + 4) (k := 3) (by omega)) (ws_varAt (d := dp + 4) (k := 2) (by omega)) (ws_varAt (d := dp + 4) (k := 1) (by omega)) (ws_varAt (d := dp + 4) (k := 0) (by omega))
  have w3 := tokSnocSymAt_ws a3 b3 c3 d3 (ws_varAt (d := dp + 4) (k := 1) (by omega)) (ws_varAt (d := dp + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) hn) (ws_liftBy (n := 4) hL)
  rw [eval_exN4_any (ws_c w1 (ws_c w2 w3)) A env]
  let s1 := origEncode [a1, b1, c1, d1]
  let s2 := origEncode [a2, b2, c2, d2]
  let s3 := origEncode [a3, b3, c3, d3]
  constructor
  · rintro ⟨na, La, nb, Lb, hbd⟩
    let env4 := pushEnv Lb (pushEnv nb (pushEnv La (pushEnv na env)))
    rcases (eval_c_any w1 (ws_c w2 w3) A env4).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any w2 w3 A env4).mp hbd with ⟨e2, e3⟩
    have ⟨hna, hLa⟩ := (eval_tokConsSymAt_any hωδ a2 b2 c2 d2
      (hn1 := ws_liftBy (n := 4) hn1) (hL1 := ws_liftBy (n := 4) hL1)
      (hn := ws_varAt (d := dp + 4) (k := 3) (by omega)) (hL := ws_varAt (d := dp + 4) (k := 2) (by omega))
      (h := w1) A env4 xs
      (by rw [ev_l4 hn1, hn1v]) (by rw [ev_l4 hL1, hL1v])).mp e1
    rw [ev_v3] at hna; rw [ev_v2] at hLa
    have ⟨hnb, hLb⟩ := (eval_tokConsSymAt_any hωδ a1 b1 c1 d1
      (hn1 := ws_varAt (d := dp + 4) (k := 3) (by omega)) (hL1 := ws_varAt (d := dp + 4) (k := 2) (by omega))
      (hn := ws_varAt (d := dp + 4) (k := 1) (by omega)) (hL := ws_varAt (d := dp + 4) (k := 0) (by omega))
      (h := w2) A env4 (s2 :: xs)
      (by rw [ev_v3]; exact hna) (by rw [ev_v2]; exact hLa)).mp e2
    rw [ev_v1] at hnb; rw [ev_v0] at hLb
    have e3' := (eval_tokSnocSymAt_any hωδ a3 b3 c3 d3
      (hn1 := ws_varAt (d := dp + 4) (k := 1) (by omega)) (hL1 := ws_varAt (d := dp + 4) (k := 0) (by omega))
      (hn := ws_liftBy (n := 4) hn) (hL := ws_liftBy (n := 4) hL)
      (h := w3) A env4 (s1 :: s2 :: xs)
      (by rw [ev_v1]; exact hnb) (by rw [ev_v0]; exact hLb)).mp e3
    rw [ev_l4 hn, ev_l4 hL] at e3'
    simpa [s1, s2, s3, List.cons_append] using e3'
  · rintro ⟨hnv, hLv⟩
    let na : RankModel δ := ⟨vnNat.{0} (s2 :: xs).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let La : RankModel δ := ⟨listToSeqGraph (s2 :: xs), listToSeqGraph_mem_ambient hωδ _⟩
    let nb : RankModel δ := ⟨vnNat.{0} (s1 :: s2 :: xs).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let Lb : RankModel δ := ⟨listToSeqGraph (s1 :: s2 :: xs), listToSeqGraph_mem_ambient hωδ _⟩
    let env4 := pushEnv Lb (pushEnv nb (pushEnv La (pushEnv na env)))
    refine ⟨na, La, nb, Lb, (eval_c_any w1 (ws_c w2 w3) A env4).mpr ⟨
      (eval_tokConsSymAt_any hωδ a2 b2 c2 d2
        (hn1 := ws_liftBy (n := 4) hn1) (hL1 := ws_liftBy (n := 4) hL1)
        (hn := ws_varAt (d := dp + 4) (k := 3) (by omega)) (hL := ws_varAt (d := dp + 4) (k := 2) (by omega))
        (h := w1) A env4 xs
        (by rw [ev_l4 hn1, hn1v]) (by rw [ev_l4 hL1, hL1v])).mpr ⟨by rw [ev_v3], by rw [ev_v2]⟩,
      (eval_c_any w2 w3 A env4).mpr ⟨
        (eval_tokConsSymAt_any hωδ a1 b1 c1 d1
          (hn1 := ws_varAt (d := dp + 4) (k := 3) (by omega)) (hL1 := ws_varAt (d := dp + 4) (k := 2) (by omega))
          (hn := ws_varAt (d := dp + 4) (k := 1) (by omega)) (hL := ws_varAt (d := dp + 4) (k := 0) (by omega))
          (h := w2) A env4 (s2 :: xs)
          (by rw [ev_v3]) (by rw [ev_v2])).mpr ⟨by rw [ev_v1], by rw [ev_v0]⟩,
        (eval_tokSnocSymAt_any hωδ a3 b3 c3 d3
          (hn1 := ws_varAt (d := dp + 4) (k := 1) (by omega)) (hL1 := ws_varAt (d := dp + 4) (k := 0) (by omega))
          (hn := ws_liftBy (n := 4) hn) (hL := ws_liftBy (n := 4) hL)
          (h := w3) A env4 (s1 :: s2 :: xs)
          (by rw [ev_v1]) (by rw [ev_v0])).mpr
          ⟨by rw [ev_l4 hn, hnv]; simp [s1, s2, s3], by rw [ev_l4 hL, hLv]; rfl⟩⟩⟩⟩

/-- `[.lp] ++ L1 ++ [mid] ++ L2 ++ [.rp]`. -/
def tokWrapBinAt (sa sb sc sd : ℕ) (n1 L1 n2 L2 n L : Var) : Formula :=
  exN 6 (.c (tokConsSymAt 4 0 0 0 (liftBy 6 n1) (liftBy 6 L1) (varAt 5) (varAt 4))
    (.c (tokSnocSymAt sa sb sc sd (varAt 5) (varAt 4) (varAt 3) (varAt 2))
      (.c (tokSnocSymAt 5 0 0 0 (liftBy 6 n2) (liftBy 6 L2) (varAt 1) (varAt 0))
        (seqAppendAt (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 6 n) (liftBy 6 L)))))

private theorem tokWrapBinAt_ws (sa sb sc sd : ℕ) {d : ℕ} {n1 L1 n2 L2 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn2 : WellScopedVar d n2 = true) (hL2 : WellScopedVar d L2 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    WellScoped d (tokWrapBinAt sa sb sc sd n1 L1 n2 L2 n L) = true :=
  ws_exN (n := 6)
    (ws_c (tokConsSymAt_ws 4 0 0 0 (ws_liftBy (n := 6) hn1) (ws_liftBy (n := 6) hL1) (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (tokSnocSymAt_ws sa sb sc sd (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (tokSnocSymAt_ws 5 0 0 0 (ws_liftBy (n := 6) hn2) (ws_liftBy (n := 6) hL2) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (seqAppendAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))
            (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hn) (ws_liftBy (n := 6) hL)))))

private theorem tokWrapBinAt_len_le (sa sb sc sd : ℕ) {d : ℕ} {n1 L1 n2 L2 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn2 : WellScopedVar d n2 = true) (hL2 : WellScopedVar d L2 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    (tokWrapBinAt sa sb sc sd n1 L1 n2 L2 n L).len ≤
      245000 + 65 * (sa + sb + sc + sd) + 5500 * d := by
  unfold tokWrapBinAt; simp only [exN_len, formula_len_c]
  have h1 := tokConsSymAt_len_le 4 0 0 0 (ws_liftBy (n := 6) hn1) (ws_liftBy (n := 6) hL1)
    (ws_varAt (d := d + 6) (k := 5) (by omega)) (ws_varAt (d := d + 6) (k := 4) (by omega))
  have h2 := tokSnocSymAt_len_le sa sb sc sd
    (ws_varAt (d := d + 6) (k := 5) (by omega)) (ws_varAt (d := d + 6) (k := 4) (by omega))
    (ws_varAt (d := d + 6) (k := 3) (by omega)) (ws_varAt (d := d + 6) (k := 2) (by omega))
  have h3 := tokSnocSymAt_len_le 5 0 0 0 (ws_liftBy (n := 6) hn2) (ws_liftBy (n := 6) hL2)
    (ws_varAt (d := d + 6) (k := 1) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega))
  have h4 := seqAppendAt_len_le
    (ws_varAt (d := d + 6) (k := 3) (by omega)) (ws_varAt (d := d + 6) (k := 2) (by omega))
    (ws_varAt (d := d + 6) (k := 1) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega))
    (ws_liftBy (n := 6) hn) (ws_liftBy (n := 6) hL)
  omega

private theorem eval_tokWrapBinAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (sa sb sc sd : ℕ) {dp : ℕ} {n1 L1 n2 L2 n L : Var}
    {hn1 : WellScopedVar dp n1 = true} {hL1 : WellScopedVar dp L1 = true}
    {hn2 : WellScopedVar dp n2 = true} {hL2 : WellScopedVar dp L2 = true}
    {hn : WellScopedVar dp n = true} {hL : WellScopedVar dp L = true}
    {h : WellScoped dp (tokWrapBinAt sa sb sc sd n1 L1 n2 L2 n L) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) (xs ys : List ℕ)
    (hn1v : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1v : (EvalVar L1 hL1 A env).val = listToSeqGraph xs)
    (hn2v : (EvalVar n2 hn2 A env).val = vnNat.{0} ys.length)
    (hL2v : (EvalVar L2 hL2 A env).val = listToSeqGraph ys) :
    Eval rankMem (tokWrapBinAt sa sb sc sd n1 L1 n2 L2 n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0}
        ([origEncode [4, 0, 0, 0]] ++ xs ++ [origEncode [sa, sb, sc, sd]] ++ ys ++
          [origEncode [5, 0, 0, 0]]).length ∧
      (EvalVar L hL A env).val = listToSeqGraph
        ([origEncode [4, 0, 0, 0]] ++ xs ++ [origEncode [sa, sb, sc, sd]] ++ ys ++
          [origEncode [5, 0, 0, 0]]) := by
  unfold tokWrapBinAt at h ⊢
  have w1 := tokConsSymAt_ws 4 0 0 0 (ws_liftBy (n := 6) hn1) (ws_liftBy (n := 6) hL1) (ws_varAt (d := dp + 6) (k := 5) (by omega)) (ws_varAt (d := dp + 6) (k := 4) (by omega))
  have w2 := tokSnocSymAt_ws sa sb sc sd (ws_varAt (d := dp + 6) (k := 5) (by omega)) (ws_varAt (d := dp + 6) (k := 4) (by omega)) (ws_varAt (d := dp + 6) (k := 3) (by omega)) (ws_varAt (d := dp + 6) (k := 2) (by omega))
  have w3 := tokSnocSymAt_ws 5 0 0 0 (ws_liftBy (n := 6) hn2) (ws_liftBy (n := 6) hL2) (ws_varAt (d := dp + 6) (k := 1) (by omega)) (ws_varAt (d := dp + 6) (k := 0) (by omega))
  have w4 := seqAppendAt_wellScoped (ws_varAt (d := dp + 6) (k := 3) (by omega)) (ws_varAt (d := dp + 6) (k := 2) (by omega)) (ws_varAt (d := dp + 6) (k := 1) (by omega)) (ws_varAt (d := dp + 6) (k := 0) (by omega)) (ws_liftBy (n := 6) hn) (ws_liftBy (n := 6) hL)
  rw [eval_exN6_any (ws_c w1 (ws_c w2 (ws_c w3 w4))) A env]
  let sl := origEncode [4, 0, 0, 0]
  let sm := origEncode [sa, sb, sc, sd]
  let sr := origEncode [5, 0, 0, 0]
  have hlist : (sl :: xs ++ [sm]) ++ (ys ++ [sr]) = [sl] ++ xs ++ [sm] ++ ys ++ [sr] := by simp
  constructor
  · rintro ⟨na, La, nb, Lb, nc, Lc, hbd⟩
    let env6 := pushEnv Lc (pushEnv nc (pushEnv Lb (pushEnv nb (pushEnv La (pushEnv na env)))))
    rcases (eval_c_any w1 (ws_c w2 (ws_c w3 w4)) A env6).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any w2 (ws_c w3 w4) A env6).mp hbd with ⟨e2, hbd⟩
    rcases (eval_c_any w3 w4 A env6).mp hbd with ⟨e3, e4⟩
    have ⟨hna, hLa⟩ := (eval_tokConsSymAt_any hωδ 4 0 0 0
      (hn1 := ws_liftBy (n := 6) hn1) (hL1 := ws_liftBy (n := 6) hL1)
      (hn := ws_varAt (d := dp + 6) (k := 5) (by omega)) (hL := ws_varAt (d := dp + 6) (k := 4) (by omega))
      (h := w1) A env6 xs
      (by rw [ev_l6 hn1, hn1v]) (by rw [ev_l6 hL1, hL1v])).mp e1
    rw [ev_v5] at hna; rw [ev_v4] at hLa
    have ⟨hnb, hLb⟩ := (eval_tokSnocSymAt_any hωδ sa sb sc sd
      (hn1 := ws_varAt (d := dp + 6) (k := 5) (by omega)) (hL1 := ws_varAt (d := dp + 6) (k := 4) (by omega))
      (hn := ws_varAt (d := dp + 6) (k := 3) (by omega)) (hL := ws_varAt (d := dp + 6) (k := 2) (by omega))
      (h := w2) A env6 (sl :: xs)
      (by rw [ev_v5]; exact hna) (by rw [ev_v4]; exact hLa)).mp e2
    rw [ev_v3] at hnb; rw [ev_v2] at hLb
    have ⟨hnc, hLc⟩ := (eval_tokSnocSymAt_any hωδ 5 0 0 0
      (hn1 := ws_liftBy (n := 6) hn2) (hL1 := ws_liftBy (n := 6) hL2)
      (hn := ws_varAt (d := dp + 6) (k := 1) (by omega)) (hL := ws_varAt (d := dp + 6) (k := 0) (by omega))
      (h := w3) A env6 ys
      (by rw [ev_l6 hn2, hn2v]) (by rw [ev_l6 hL2, hL2v])).mp e3
    rw [ev_v1] at hnc; rw [ev_v0] at hLc
    have e4' := (eval_seqAppendAt_any hωδ
      (ws_varAt (d := dp + 6) (k := 3) (by omega)) (ws_varAt (d := dp + 6) (k := 2) (by omega))
      (ws_varAt (d := dp + 6) (k := 1) (by omega)) (ws_varAt (d := dp + 6) (k := 0) (by omega))
      (ws_liftBy (n := 6) hn) (ws_liftBy (n := 6) hL) A env6 (sl :: xs ++ [sm]) (ys ++ [sr])
      (by rw [ev_v3]; exact hnb) (by rw [ev_v2]; exact hLb)
      (by rw [ev_v1]; exact hnc) (by rw [ev_v0]; exact hLc)).mp e4
    rw [ev_l6 hn, ev_l6 hL, hlist] at e4'
    exact e4'
  · rintro ⟨hnv, hLv⟩
    let na : RankModel δ := ⟨vnNat.{0} (sl :: xs).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let La : RankModel δ := ⟨listToSeqGraph (sl :: xs), listToSeqGraph_mem_ambient hωδ _⟩
    let nb : RankModel δ := ⟨vnNat.{0} (sl :: xs ++ [sm]).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let Lb : RankModel δ := ⟨listToSeqGraph (sl :: xs ++ [sm]), listToSeqGraph_mem_ambient hωδ _⟩
    let nc : RankModel δ := ⟨vnNat.{0} (ys ++ [sr]).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let Lc : RankModel δ := ⟨listToSeqGraph (ys ++ [sr]), listToSeqGraph_mem_ambient hωδ _⟩
    let env6 := pushEnv Lc (pushEnv nc (pushEnv Lb (pushEnv nb (pushEnv La (pushEnv na env)))))
    refine ⟨na, La, nb, Lb, nc, Lc, (eval_c_any w1 (ws_c w2 (ws_c w3 w4)) A env6).mpr ⟨
      (eval_tokConsSymAt_any hωδ 4 0 0 0
        (hn1 := ws_liftBy (n := 6) hn1) (hL1 := ws_liftBy (n := 6) hL1)
        (hn := ws_varAt (d := dp + 6) (k := 5) (by omega)) (hL := ws_varAt (d := dp + 6) (k := 4) (by omega))
        (h := w1) A env6 xs
        (by rw [ev_l6 hn1, hn1v]) (by rw [ev_l6 hL1, hL1v])).mpr ⟨by rw [ev_v5], by rw [ev_v4]⟩,
      (eval_c_any w2 (ws_c w3 w4) A env6).mpr ⟨
        (eval_tokSnocSymAt_any hωδ sa sb sc sd
          (hn1 := ws_varAt (d := dp + 6) (k := 5) (by omega)) (hL1 := ws_varAt (d := dp + 6) (k := 4) (by omega))
          (hn := ws_varAt (d := dp + 6) (k := 3) (by omega)) (hL := ws_varAt (d := dp + 6) (k := 2) (by omega))
          (h := w2) A env6 (sl :: xs)
          (by rw [ev_v5]) (by rw [ev_v4])).mpr ⟨by rw [ev_v3], by rw [ev_v2]⟩,
        (eval_c_any w3 w4 A env6).mpr ⟨
          (eval_tokSnocSymAt_any hωδ 5 0 0 0
            (hn1 := ws_liftBy (n := 6) hn2) (hL1 := ws_liftBy (n := 6) hL2)
            (hn := ws_varAt (d := dp + 6) (k := 1) (by omega)) (hL := ws_varAt (d := dp + 6) (k := 0) (by omega))
            (h := w3) A env6 ys
            (by rw [ev_l6 hn2, hn2v]) (by rw [ev_l6 hL2, hL2v])).mpr ⟨by rw [ev_v1], by rw [ev_v0]⟩,
          (eval_seqAppendAt_any hωδ
            (ws_varAt (d := dp + 6) (k := 3) (by omega)) (ws_varAt (d := dp + 6) (k := 2) (by omega))
            (ws_varAt (d := dp + 6) (k := 1) (by omega)) (ws_varAt (d := dp + 6) (k := 0) (by omega))
            (ws_liftBy (n := 6) hn) (ws_liftBy (n := 6) hL) A env6 (sl :: xs ++ [sm]) (ys ++ [sr])
            (by rw [ev_v3]) (by rw [ev_v2]) (by rw [ev_v1]) (by rw [ev_v0])).mpr
            ⟨by rw [ev_l6 hn, hnv, hlist], by rw [ev_l6 hL, hLv, hlist]⟩⟩⟩⟩⟩

/-- `L1 ++ [mid] ++ L2` (unparenthesized infix binary token list, e.g. `t₁ ∈ t₂`). -/
def tokInfixBinAt (sa sb sc sd : ℕ) (n1 L1 n2 L2 n L : Var) : Formula :=
  exN 2 (.c (tokSnocSymAt sa sb sc sd (liftBy 2 n1) (liftBy 2 L1) (varAt 1) (varAt 0))
    (seqAppendAt (varAt 1) (varAt 0) (liftBy 2 n2) (liftBy 2 L2) (liftBy 2 n) (liftBy 2 L)))

private theorem tokInfixBinAt_ws (sa sb sc sd : ℕ) {d : ℕ} {n1 L1 n2 L2 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn2 : WellScopedVar d n2 = true) (hL2 : WellScopedVar d L2 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    WellScoped d (tokInfixBinAt sa sb sc sd n1 L1 n2 L2 n L) = true :=
  ws_exN (n := 2)
    (ws_c (tokSnocSymAt_ws sa sb sc sd (ws_liftBy (n := 2) hn1) (ws_liftBy (n := 2) hL1) (ws_varAt (by omega)) (ws_varAt (by omega)))
      (seqAppendAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 2) hn2) (ws_liftBy (n := 2) hL2) (ws_liftBy (n := 2) hn) (ws_liftBy (n := 2) hL)))

private theorem tokInfixBinAt_len_le (sa sb sc sd : ℕ) {d : ℕ} {n1 L1 n2 L2 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn2 : WellScopedVar d n2 = true) (hL2 : WellScopedVar d L2 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    (tokInfixBinAt sa sb sc sd n1 L1 n2 L2 n L).len ≤
      245000 + 65 * (sa + sb + sc + sd) + 5500 * d := by
  unfold tokInfixBinAt; simp only [exN_len, formula_len_c]
  have h1 := tokSnocSymAt_len_le sa sb sc sd (ws_liftBy (n := 2) hn1) (ws_liftBy (n := 2) hL1)
    (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have h2 := seqAppendAt_len_le
    (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
    (ws_liftBy (n := 2) hn2) (ws_liftBy (n := 2) hL2)
    (ws_liftBy (n := 2) hn) (ws_liftBy (n := 2) hL)
  omega

private theorem eval_tokInfixBinAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (sa sb sc sd : ℕ) {dp : ℕ} {n1 L1 n2 L2 n L : Var}
    {hn1 : WellScopedVar dp n1 = true} {hL1 : WellScopedVar dp L1 = true}
    {hn2 : WellScopedVar dp n2 = true} {hL2 : WellScopedVar dp L2 = true}
    {hn : WellScopedVar dp n = true} {hL : WellScopedVar dp L = true}
    {h : WellScoped dp (tokInfixBinAt sa sb sc sd n1 L1 n2 L2 n L) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) (xs ys : List ℕ)
    (hn1v : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1v : (EvalVar L1 hL1 A env).val = listToSeqGraph xs)
    (hn2v : (EvalVar n2 hn2 A env).val = vnNat.{0} ys.length)
    (hL2v : (EvalVar L2 hL2 A env).val = listToSeqGraph ys) :
    Eval rankMem (tokInfixBinAt sa sb sc sd n1 L1 n2 L2 n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0}
        (xs ++ [origEncode [sa, sb, sc, sd]] ++ ys).length ∧
      (EvalVar L hL A env).val = listToSeqGraph
        (xs ++ [origEncode [sa, sb, sc, sd]] ++ ys) := by
  unfold tokInfixBinAt at h ⊢
  have w1 := tokSnocSymAt_ws sa sb sc sd (ws_liftBy (n := 2) hn1) (ws_liftBy (n := 2) hL1) (ws_varAt (d := dp + 2) (k := 1) (by omega)) (ws_varAt (d := dp + 2) (k := 0) (by omega))
  have w2 := seqAppendAt_wellScoped (ws_varAt (d := dp + 2) (k := 1) (by omega)) (ws_varAt (d := dp + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hn2) (ws_liftBy (n := 2) hL2) (ws_liftBy (n := 2) hn) (ws_liftBy (n := 2) hL)
  rw [eval_exN2_any (ws_c w1 w2) A env]
  let sm := origEncode [sa, sb, sc, sd]
  constructor
  · rintro ⟨na, La, hbd⟩
    let env2 := pushEnv La (pushEnv na env)
    rcases (eval_c_any w1 w2 A env2).mp hbd with ⟨e1, e2⟩
    have ⟨hna, hLa⟩ := (eval_tokSnocSymAt_any hωδ sa sb sc sd
      (hn1 := ws_liftBy (n := 2) hn1) (hL1 := ws_liftBy (n := 2) hL1)
      (hn := ws_varAt (d := dp + 2) (k := 1) (by omega)) (hL := ws_varAt (d := dp + 2) (k := 0) (by omega))
      (h := w1) A env2 xs
      (by rw [ev_l2 hn1, hn1v]) (by rw [ev_l2 hL1, hL1v])).mp e1
    rw [ev_v1] at hna; rw [ev_v0] at hLa
    have e2' := (eval_seqAppendAt_any hωδ
      (ws_varAt (d := dp + 2) (k := 1) (by omega)) (ws_varAt (d := dp + 2) (k := 0) (by omega))
      (ws_liftBy (n := 2) hn2) (ws_liftBy (n := 2) hL2)
      (ws_liftBy (n := 2) hn) (ws_liftBy (n := 2) hL) A env2 (xs ++ [sm]) ys
      (by rw [ev_v1]; exact hna) (by rw [ev_v0]; exact hLa)
      (by rw [ev_l2 hn2, hn2v]) (by rw [ev_l2 hL2, hL2v])).mp e2
    rw [ev_l2 hn, ev_l2 hL] at e2'
    exact e2'
  · rintro ⟨hnv, hLv⟩
    let na : RankModel δ := ⟨vnNat.{0} (xs ++ [sm]).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let La : RankModel δ := ⟨listToSeqGraph (xs ++ [sm]), listToSeqGraph_mem_ambient hωδ _⟩
    let env2 := pushEnv La (pushEnv na env)
    refine ⟨na, La, (eval_c_any w1 w2 A env2).mpr ⟨
      (eval_tokSnocSymAt_any hωδ sa sb sc sd
        (hn1 := ws_liftBy (n := 2) hn1) (hL1 := ws_liftBy (n := 2) hL1)
        (hn := ws_varAt (d := dp + 2) (k := 1) (by omega)) (hL := ws_varAt (d := dp + 2) (k := 0) (by omega))
        (h := w1) A env2 xs
        (by rw [ev_l2 hn1, hn1v]) (by rw [ev_l2 hL1, hL1v])).mpr ⟨by rw [ev_v1], by rw [ev_v0]⟩,
      (eval_seqAppendAt_any hωδ
        (ws_varAt (d := dp + 2) (k := 1) (by omega)) (ws_varAt (d := dp + 2) (k := 0) (by omega))
        (ws_liftBy (n := 2) hn2) (ws_liftBy (n := 2) hL2)
        (ws_liftBy (n := 2) hn) (ws_liftBy (n := 2) hL) A env2 (xs ++ [sm]) ys
        (by rw [ev_v1]) (by rw [ev_v0])
        (by rw [ev_l2 hn2, hn2v]) (by rw [ev_l2 hL2, hL2v])).mpr
        ⟨by rw [ev_l2 hn, hnv], by rw [ev_l2 hL, hLv]⟩⟩⟩

/-- `[.lp] ++ L1 ++ [.rp] ++ L2`. -/
def tokConsListAt (n1 L1 n2 L2 n L : Var) : Formula :=
  exN 4 (.c (tokConsSymAt 4 0 0 0 (liftBy 4 n1) (liftBy 4 L1) (varAt 3) (varAt 2))
    (.c (tokSnocSymAt 5 0 0 0 (varAt 3) (varAt 2) (varAt 1) (varAt 0))
      (seqAppendAt (varAt 1) (varAt 0) (liftBy 4 n2) (liftBy 4 L2) (liftBy 4 n) (liftBy 4 L))))

private theorem tokConsListAt_ws {d : ℕ} {n1 L1 n2 L2 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn2 : WellScopedVar d n2 = true) (hL2 : WellScopedVar d L2 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    WellScoped d (tokConsListAt n1 L1 n2 L2 n L) = true :=
  ws_exN (n := 4)
    (ws_c (tokConsSymAt_ws 4 0 0 0 (ws_liftBy (n := 4) hn1) (ws_liftBy (n := 4) hL1) (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (tokSnocSymAt_ws 5 0 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
        (seqAppendAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_liftBy (n := 4) hn2) (ws_liftBy (n := 4) hL2) (ws_liftBy (n := 4) hn) (ws_liftBy (n := 4) hL))))

private theorem tokConsListAt_len_le {d : ℕ} {n1 L1 n2 L2 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn2 : WellScopedVar d n2 = true) (hL2 : WellScopedVar d L2 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    (tokConsListAt n1 L1 n2 L2 n L).len ≤ 160000 + 3800 * d := by
  unfold tokConsListAt; simp only [exN_len, formula_len_c]
  have h1 := tokConsSymAt_len_le 4 0 0 0 (ws_liftBy (n := 4) hn1) (ws_liftBy (n := 4) hL1)
    (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega))
  have h2 := tokSnocSymAt_len_le 5 0 0 0
    (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega))
    (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have h3 := seqAppendAt_len_le
    (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_liftBy (n := 4) hn2) (ws_liftBy (n := 4) hL2)
    (ws_liftBy (n := 4) hn) (ws_liftBy (n := 4) hL)
  omega

private theorem eval_tokConsListAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {dp : ℕ} {n1 L1 n2 L2 n L : Var}
    {hn1 : WellScopedVar dp n1 = true} {hL1 : WellScopedVar dp L1 = true}
    {hn2 : WellScopedVar dp n2 = true} {hL2 : WellScopedVar dp L2 = true}
    {hn : WellScopedVar dp n = true} {hL : WellScopedVar dp L = true}
    {h : WellScoped dp (tokConsListAt n1 L1 n2 L2 n L) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) (xs ys : List ℕ)
    (hn1v : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1v : (EvalVar L1 hL1 A env).val = listToSeqGraph xs)
    (hn2v : (EvalVar n2 hn2 A env).val = vnNat.{0} ys.length)
    (hL2v : (EvalVar L2 hL2 A env).val = listToSeqGraph ys) :
    Eval rankMem (tokConsListAt n1 L1 n2 L2 n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0}
        ([origEncode [4, 0, 0, 0]] ++ xs ++ [origEncode [5, 0, 0, 0]] ++ ys).length ∧
      (EvalVar L hL A env).val = listToSeqGraph
        ([origEncode [4, 0, 0, 0]] ++ xs ++ [origEncode [5, 0, 0, 0]] ++ ys) := by
  unfold tokConsListAt at h ⊢
  have w1 := tokConsSymAt_ws 4 0 0 0 (ws_liftBy (n := 4) hn1) (ws_liftBy (n := 4) hL1) (ws_varAt (d := dp + 4) (k := 3) (by omega)) (ws_varAt (d := dp + 4) (k := 2) (by omega))
  have w2 := tokSnocSymAt_ws 5 0 0 0 (ws_varAt (d := dp + 4) (k := 3) (by omega)) (ws_varAt (d := dp + 4) (k := 2) (by omega)) (ws_varAt (d := dp + 4) (k := 1) (by omega)) (ws_varAt (d := dp + 4) (k := 0) (by omega))
  have w3 := seqAppendAt_wellScoped (ws_varAt (d := dp + 4) (k := 1) (by omega)) (ws_varAt (d := dp + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) hn2) (ws_liftBy (n := 4) hL2) (ws_liftBy (n := 4) hn) (ws_liftBy (n := 4) hL)
  rw [eval_exN4_any (ws_c w1 (ws_c w2 w3)) A env]
  let sl := origEncode [4, 0, 0, 0]
  let sr := origEncode [5, 0, 0, 0]
  have hlist : (sl :: xs ++ [sr]) ++ ys = [sl] ++ xs ++ [sr] ++ ys := by simp
  constructor
  · rintro ⟨na, La, nb, Lb, hbd⟩
    let env4 := pushEnv Lb (pushEnv nb (pushEnv La (pushEnv na env)))
    rcases (eval_c_any w1 (ws_c w2 w3) A env4).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any w2 w3 A env4).mp hbd with ⟨e2, e3⟩
    have ⟨hna, hLa⟩ := (eval_tokConsSymAt_any hωδ 4 0 0 0
      (hn1 := ws_liftBy (n := 4) hn1) (hL1 := ws_liftBy (n := 4) hL1)
      (hn := ws_varAt (d := dp + 4) (k := 3) (by omega)) (hL := ws_varAt (d := dp + 4) (k := 2) (by omega))
      (h := w1) A env4 xs
      (by rw [ev_l4 hn1, hn1v]) (by rw [ev_l4 hL1, hL1v])).mp e1
    rw [ev_v3] at hna; rw [ev_v2] at hLa
    have ⟨hnb, hLb⟩ := (eval_tokSnocSymAt_any hωδ 5 0 0 0
      (hn1 := ws_varAt (d := dp + 4) (k := 3) (by omega)) (hL1 := ws_varAt (d := dp + 4) (k := 2) (by omega))
      (hn := ws_varAt (d := dp + 4) (k := 1) (by omega)) (hL := ws_varAt (d := dp + 4) (k := 0) (by omega))
      (h := w2) A env4 (sl :: xs)
      (by rw [ev_v3]; exact hna) (by rw [ev_v2]; exact hLa)).mp e2
    rw [ev_v1] at hnb; rw [ev_v0] at hLb
    have e3' := (eval_seqAppendAt_any hωδ
      (ws_varAt (d := dp + 4) (k := 1) (by omega)) (ws_varAt (d := dp + 4) (k := 0) (by omega))
      (ws_liftBy (n := 4) hn2) (ws_liftBy (n := 4) hL2)
      (ws_liftBy (n := 4) hn) (ws_liftBy (n := 4) hL) A env4 (sl :: xs ++ [sr]) ys
      (by rw [ev_v1]; exact hnb) (by rw [ev_v0]; exact hLb)
      (by rw [ev_l4 hn2, hn2v]) (by rw [ev_l4 hL2, hL2v])).mp e3
    rw [ev_l4 hn, ev_l4 hL, hlist] at e3'
    exact e3'
  · rintro ⟨hnv, hLv⟩
    let na : RankModel δ := ⟨vnNat.{0} (sl :: xs).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let La : RankModel δ := ⟨listToSeqGraph (sl :: xs), listToSeqGraph_mem_ambient hωδ _⟩
    let nb : RankModel δ := ⟨vnNat.{0} (sl :: xs ++ [sr]).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let Lb : RankModel δ := ⟨listToSeqGraph (sl :: xs ++ [sr]), listToSeqGraph_mem_ambient hωδ _⟩
    let env4 := pushEnv Lb (pushEnv nb (pushEnv La (pushEnv na env)))
    refine ⟨na, La, nb, Lb, (eval_c_any w1 (ws_c w2 w3) A env4).mpr ⟨
      (eval_tokConsSymAt_any hωδ 4 0 0 0
        (hn1 := ws_liftBy (n := 4) hn1) (hL1 := ws_liftBy (n := 4) hL1)
        (hn := ws_varAt (d := dp + 4) (k := 3) (by omega)) (hL := ws_varAt (d := dp + 4) (k := 2) (by omega))
        (h := w1) A env4 xs
        (by rw [ev_l4 hn1, hn1v]) (by rw [ev_l4 hL1, hL1v])).mpr ⟨by rw [ev_v3], by rw [ev_v2]⟩,
      (eval_c_any w2 w3 A env4).mpr ⟨
        (eval_tokSnocSymAt_any hωδ 5 0 0 0
          (hn1 := ws_varAt (d := dp + 4) (k := 3) (by omega)) (hL1 := ws_varAt (d := dp + 4) (k := 2) (by omega))
          (hn := ws_varAt (d := dp + 4) (k := 1) (by omega)) (hL := ws_varAt (d := dp + 4) (k := 0) (by omega))
          (h := w2) A env4 (sl :: xs)
          (by rw [ev_v3]) (by rw [ev_v2])).mpr ⟨by rw [ev_v1], by rw [ev_v0]⟩,
        (eval_seqAppendAt_any hωδ
          (ws_varAt (d := dp + 4) (k := 1) (by omega)) (ws_varAt (d := dp + 4) (k := 0) (by omega))
          (ws_liftBy (n := 4) hn2) (ws_liftBy (n := 4) hL2)
          (ws_liftBy (n := 4) hn) (ws_liftBy (n := 4) hL) A env4 (sl :: xs ++ [sr]) ys
          (by rw [ev_v1]) (by rw [ev_v0]) (by rw [ev_l4 hn2, hn2v]) (by rw [ev_l4 hL2, hL2v])).mpr
          ⟨by rw [ev_l4 hn, hnv, hlist], by rw [ev_l4 hL, hLv, hlist]⟩⟩⟩⟩

/-- `[sym [a, b, i, ar]] ++ L1`. -/
def tokFuncRelAt (a b : ℕ) (i ar n1 L1 n L : Var) : Formula :=
  .q (.c (symTag2CodeAt a b (liftVar i) (liftVar ar) (.b .z))
    (seqConsAt (.b .z) (liftVar n1) (liftVar L1) (liftVar n) (liftVar L)))

private theorem tokFuncRelAt_ws (a b : ℕ) {d : ℕ} {i ar n1 L1 n L : Var}
    (hi : WellScopedVar d i = true) (har : WellScopedVar d ar = true)
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    WellScoped d (tokFuncRelAt a b i ar n1 L1 n L) = true :=
  ws_q (ws_c (symTag2CodeAt_ws a b (liftVar_wellScoped hi) (liftVar_wellScoped har) (ws_b0 d))
    (seqConsAt_wellScoped (ws_b0 d) (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
      (liftVar_wellScoped hn) (liftVar_wellScoped hL)))

private theorem tokFuncRelAt_len_le (a b : ℕ) {d : ℕ} {i ar n1 L1 n L : Var}
    (hi : WellScopedVar d i = true) (har : WellScopedVar d ar = true)
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    (tokFuncRelAt a b i ar n1 L1 n L).len ≤ 67000 + 65 * (a + b) + 1650 * d := by
  unfold tokFuncRelAt; rw [formula_len_q, formula_len_c]
  have h1 := symTag2CodeAt_len_le a b (liftVar_wellScoped hi) (liftVar_wellScoped har) (ws_b0 d)
  have h2 := seqConsAt_len_le (ws_b0 d) (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
    (liftVar_wellScoped hn) (liftVar_wellScoped hL)
  omega

private theorem eval_tokFuncRelAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (a b : ℕ) {dp : ℕ} {i ar n1 L1 n L : Var}
    {hi : WellScopedVar dp i = true} {har : WellScopedVar dp ar = true}
    {hn1 : WellScopedVar dp n1 = true} {hL1 : WellScopedVar dp L1 = true}
    {hn : WellScopedVar dp n = true} {hL : WellScopedVar dp L = true}
    {h : WellScoped dp (tokFuncRelAt a b i ar n1 L1 n L) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) (in_ arn : ℕ) (xs : List ℕ)
    (hiv : (EvalVar i hi A env).val = vnNat.{0} in_)
    (harv : (EvalVar ar har A env).val = vnNat.{0} arn)
    (hn1v : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1v : (EvalVar L1 hL1 A env).val = listToSeqGraph xs) :
    Eval rankMem (tokFuncRelAt a b i ar n1 L1 n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0} (origEncode [a, b, in_, arn] :: xs).length ∧
        (EvalVar L hL A env).val = listToSeqGraph (origEncode [a, b, in_, arn] :: xs) := by
  unfold tokFuncRelAt at h ⊢
  have w1 := symTag2CodeAt_ws a b (liftVar_wellScoped hi) (liftVar_wellScoped har) (ws_b0 dp)
  have w2 := seqConsAt_wellScoped (ws_b0 dp) (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
    (liftVar_wellScoped hn) (liftVar_wellScoped hL)
  rw [eval_q_any (ws_c w1 w2) A env]
  constructor
  · rintro ⟨sr, hbd⟩
    rcases (eval_c_any w1 w2 A _).mp hbd with ⟨es, eq⟩
    have hseq := (eval_symTag2CodeAt_any hωδ a b (liftVar_wellScoped hi) (liftVar_wellScoped har)
      (ws_b0 dp) A _ in_ arn (by rw [evalVar_liftVar_eq hi, hiv]) (by rw [evalVar_liftVar_eq har, harv])).mp es
    rw [evalVar_b0_eq] at hseq
    have eq' := (eval_seqConsAt_any hωδ (ws_b0 dp) (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
      (liftVar_wellScoped hn) (liftVar_wellScoped hL) A _ (origEncode [a, b, in_, arn]) xs
      (by rw [evalVar_b0_eq, hseq]) (by rw [evalVar_liftVar_eq hn1, hn1v])
      (by rw [evalVar_liftVar_eq hL1, hL1v])).mp eq
    rwa [evalVar_liftVar_eq hn, evalVar_liftVar_eq hL] at eq'
  · rintro ⟨hnv, hLv⟩
    let sr : RankModel δ := ⟨vnNat.{0} (origEncode [a, b, in_, arn]), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    refine ⟨sr, (eval_c_any w1 w2 A _).mpr ⟨
      (eval_symTag2CodeAt_any hωδ a b (liftVar_wellScoped hi) (liftVar_wellScoped har)
        (ws_b0 dp) A _ in_ arn (by rw [evalVar_liftVar_eq hi, hiv]) (by rw [evalVar_liftVar_eq har, harv])).mpr
        (by rw [evalVar_b0_eq]),
      (eval_seqConsAt_any hωδ (ws_b0 dp) (liftVar_wellScoped hn1) (liftVar_wellScoped hL1)
        (liftVar_wellScoped hn) (liftVar_wellScoped hL) A _ (origEncode [a, b, in_, arn]) xs
        (by rw [evalVar_b0_eq]) (by rw [evalVar_liftVar_eq hn1, hn1v])
        (by rw [evalVar_liftVar_eq hL1, hL1v])).mpr
        ⟨by rw [evalVar_liftVar_eq hn, hnv], by rw [evalVar_liftVar_eq hL, hLv]⟩⟩⟩

/-- `[.ex, .var i, .lp] ++ L1 ++ [.rp]`. -/
def tokExAt (i n1 L1 n L : Var) : Formula :=
  exN 5 -- sv=4 (var i), na=3, La=2, nb=1, Lb=0
    (.c (symTag1CodeAt 7 1 (liftBy 5 i) (varAt 4))
      (.c (tokConsSymAt 4 0 0 0 (liftBy 5 n1) (liftBy 5 L1) (varAt 3) (varAt 2))
        (.c (seqConsAt (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0))
          (exN 2 (.c (tokConsSymAt 3 0 0 0 (varAt 3) (varAt 2) (varAt 1) (varAt 0))
            (tokSnocSymAt 5 0 0 0 (varAt 1) (varAt 0) (liftBy 7 n) (liftBy 7 L)))))))

private theorem tokExAt_ws {d : ℕ} {i n1 L1 n L : Var}
    (hi : WellScopedVar d i = true) (hn1 : WellScopedVar d n1 = true)
    (hL1 : WellScopedVar d L1 = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) :
    WellScoped d (tokExAt i n1 L1 n L) = true :=
  ws_exN (n := 5)
    (ws_c (symTag1CodeAt_ws 7 1 (ws_liftBy (n := 5) hi) (ws_varAt (by omega)))
      (ws_c (tokConsSymAt_ws 4 0 0 0 (ws_liftBy (n := 5) hn1) (ws_liftBy (n := 5) hL1) (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (seqConsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_exN (n := 2) (ws_c (tokConsSymAt_ws 3 0 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (tokSnocSymAt_ws 5 0 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hn) (ws_liftBy (n := 7) hL)))))))

private theorem tokExAt_len_le {d : ℕ} {i n1 L1 n L : Var}
    (hi : WellScopedVar d i = true) (hn1 : WellScopedVar d n1 = true)
    (hL1 : WellScopedVar d L1 = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) :
    (tokExAt i n1 L1 n L).len ≤ 320000 + 7200 * d := by
  unfold tokExAt; simp only [exN_len, formula_len_c]
  have h1 := symTag1CodeAt_len_le 7 1 (ws_liftBy (n := 5) hi) (ws_varAt (d := d + 5) (k := 4) (by omega))
  have h2 := tokConsSymAt_len_le 4 0 0 0 (ws_liftBy (n := 5) hn1) (ws_liftBy (n := 5) hL1)
    (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega))
  have h3 := seqConsAt_len_le (ws_varAt (d := d + 5) (k := 4) (by omega))
    (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega))
    (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega))
  have h4 := tokConsSymAt_len_le 3 0 0 0 (ws_varAt (d := d + 7) (k := 3) (by omega))
    (ws_varAt (d := d + 7) (k := 2) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega))
    (ws_varAt (d := d + 7) (k := 0) (by omega))
  have h5 := tokSnocSymAt_len_le 5 0 0 0 (ws_varAt (d := d + 7) (k := 1) (by omega))
    (ws_varAt (d := d + 7) (k := 0) (by omega)) (ws_liftBy (n := 7) hn) (ws_liftBy (n := 7) hL)
  omega

private theorem ev_l7 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 7) (liftBy 7 v) = true}
    (a y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 7 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l6 hv a y6 y5 y4 y3 y2 y1 env)

private theorem eval_tokExAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {dp : ℕ} {i n1 L1 n L : Var}
    {hi : WellScopedVar dp i = true} {hn1 : WellScopedVar dp n1 = true}
    {hL1 : WellScopedVar dp L1 = true} {hn : WellScopedVar dp n = true}
    {hL : WellScopedVar dp L = true} {h : WellScoped dp (tokExAt i n1 L1 n L) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) (in_ : ℕ) (xs : List ℕ)
    (hiv : (EvalVar i hi A env).val = vnNat.{0} in_)
    (hn1v : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1v : (EvalVar L1 hL1 A env).val = listToSeqGraph xs) :
    Eval rankMem (tokExAt i n1 L1 n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0}
        ([origEncode [3, 0, 0, 0], origEncode [7, 1, in_, 0], origEncode [4, 0, 0, 0]] ++ xs ++
          [origEncode [5, 0, 0, 0]]).length ∧
      (EvalVar L hL A env).val = listToSeqGraph
        ([origEncode [3, 0, 0, 0], origEncode [7, 1, in_, 0], origEncode [4, 0, 0, 0]] ++ xs ++
          [origEncode [5, 0, 0, 0]]) := by
  unfold tokExAt at h ⊢
  have w1 := symTag1CodeAt_ws 7 1 (ws_liftBy (n := 5) hi) (ws_varAt (d := dp + 5) (k := 4) (by omega))
  have w2 := tokConsSymAt_ws 4 0 0 0 (ws_liftBy (n := 5) hn1) (ws_liftBy (n := 5) hL1) (ws_varAt (d := dp + 5) (k := 3) (by omega)) (ws_varAt (d := dp + 5) (k := 2) (by omega))
  have w3 := seqConsAt_wellScoped (ws_varAt (d := dp + 5) (k := 4) (by omega)) (ws_varAt (d := dp + 5) (k := 3) (by omega)) (ws_varAt (d := dp + 5) (k := 2) (by omega)) (ws_varAt (d := dp + 5) (k := 1) (by omega)) (ws_varAt (d := dp + 5) (k := 0) (by omega))
  have w4 := tokConsSymAt_ws 3 0 0 0 (ws_varAt (d := dp + 7) (k := 3) (by omega)) (ws_varAt (d := dp + 7) (k := 2) (by omega)) (ws_varAt (d := dp + 7) (k := 1) (by omega)) (ws_varAt (d := dp + 7) (k := 0) (by omega))
  have w5 := tokSnocSymAt_ws 5 0 0 0 (ws_varAt (d := dp + 7) (k := 1) (by omega)) (ws_varAt (d := dp + 7) (k := 0) (by omega)) (ws_liftBy (n := 7) hn) (ws_liftBy (n := 7) hL)
  rw [eval_exN5_any (ws_c w1 (ws_c w2 (ws_c w3 (ws_exN (n := 2) (ws_c w4 w5))))) A env]
  let sex := origEncode [3, 0, 0, 0]
  let sv := origEncode [7, 1, in_, 0]
  let sl := origEncode [4, 0, 0, 0]
  let sr := origEncode [5, 0, 0, 0]
  constructor
  · rintro ⟨svr, na, La, nb, Lb, hbd⟩
    let env5 := pushEnv Lb (pushEnv nb (pushEnv La (pushEnv na (pushEnv svr env))))
    rcases (eval_c_any w1 (ws_c w2 (ws_c w3 (ws_exN (n := 2) (ws_c w4 w5)))) A env5).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any w2 (ws_c w3 (ws_exN (n := 2) (ws_c w4 w5))) A env5).mp hbd with ⟨e2, hbd⟩
    rcases (eval_c_any w3 (ws_exN (n := 2) (ws_c w4 w5)) A env5).mp hbd with ⟨e3, hex⟩
    have hsv := (eval_symTag1CodeAt_any hωδ 7 1 (ws_liftBy (n := 5) hi) (ws_varAt (d := dp + 5) (k := 4) (by omega)) A env5 in_ (by rw [ev_l5 hi, hiv])).mp e1
    rw [ev_v4] at hsv
    have ⟨hna, hLa⟩ := (eval_tokConsSymAt_any hωδ 4 0 0 0
      (hn1 := ws_liftBy (n := 5) hn1) (hL1 := ws_liftBy (n := 5) hL1)
      (hn := ws_varAt (d := dp + 5) (k := 3) (by omega)) (hL := ws_varAt (d := dp + 5) (k := 2) (by omega))
      (h := w2) A env5 xs
      (by rw [ev_l5 hn1, hn1v]) (by rw [ev_l5 hL1, hL1v])).mp e2
    rw [ev_v3] at hna; rw [ev_v2] at hLa
    have ⟨hnb, hLb⟩ := (eval_seqConsAt_any hωδ
      (ws_varAt (d := dp + 5) (k := 4) (by omega)) (ws_varAt (d := dp + 5) (k := 3) (by omega))
      (ws_varAt (d := dp + 5) (k := 2) (by omega)) (ws_varAt (d := dp + 5) (k := 1) (by omega))
      (ws_varAt (d := dp + 5) (k := 0) (by omega)) A env5 sv (sl :: xs)
      (by rw [ev_v4]; exact hsv) (by rw [ev_v3]; exact hna) (by rw [ev_v2]; exact hLa)).mp e3
    rw [ev_v1] at hnb; rw [ev_v0] at hLb
    rcases (eval_exN2_any (ws_c w4 w5) A env5).mp hex with ⟨nc, Lc, hbd2⟩
    let env7 := pushEnv Lc (pushEnv nc env5)
    rcases (eval_c_any w4 w5 A env7).mp hbd2 with ⟨e4, e5⟩
    have ⟨hnc, hLc⟩ := (eval_tokConsSymAt_any hωδ 3 0 0 0
      (hn1 := ws_varAt (d := dp + 7) (k := 3) (by omega)) (hL1 := ws_varAt (d := dp + 7) (k := 2) (by omega))
      (hn := ws_varAt (d := dp + 7) (k := 1) (by omega)) (hL := ws_varAt (d := dp + 7) (k := 0) (by omega))
      (h := w4) A env7 (sv :: sl :: xs)
      (by rw [ev_v3]; exact hnb) (by rw [ev_v2]; exact hLb)).mp e4
    rw [ev_v1] at hnc; rw [ev_v0] at hLc
    have e5' := (eval_tokSnocSymAt_any hωδ 5 0 0 0
      (hn1 := ws_varAt (d := dp + 7) (k := 1) (by omega)) (hL1 := ws_varAt (d := dp + 7) (k := 0) (by omega))
      (hn := ws_liftBy (n := 7) hn) (hL := ws_liftBy (n := 7) hL)
      (h := w5) A env7 (sex :: sv :: sl :: xs)
      (by rw [ev_v1]; exact hnc) (by rw [ev_v0]; exact hLc)).mp e5
    rw [ev_l7 hn, ev_l7 hL] at e5'
    simpa [sex, sv, sl, sr, List.cons_append] using e5'
  · rintro ⟨hnv, hLv⟩
    let svr : RankModel δ := ⟨vnNat.{0} sv, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let na : RankModel δ := ⟨vnNat.{0} (sl :: xs).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let La : RankModel δ := ⟨listToSeqGraph (sl :: xs), listToSeqGraph_mem_ambient hωδ _⟩
    let nb : RankModel δ := ⟨vnNat.{0} (sv :: sl :: xs).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let Lb : RankModel δ := ⟨listToSeqGraph (sv :: sl :: xs), listToSeqGraph_mem_ambient hωδ _⟩
    let nc : RankModel δ := ⟨vnNat.{0} (sex :: sv :: sl :: xs).length, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let Lc : RankModel δ := ⟨listToSeqGraph (sex :: sv :: sl :: xs), listToSeqGraph_mem_ambient hωδ _⟩
    let env5 := pushEnv Lb (pushEnv nb (pushEnv La (pushEnv na (pushEnv svr env))))
    let env7 := pushEnv Lc (pushEnv nc env5)
    refine ⟨svr, na, La, nb, Lb, (eval_c_any w1 (ws_c w2 (ws_c w3 (ws_exN (n := 2) (ws_c w4 w5)))) A env5).mpr ⟨
      (eval_symTag1CodeAt_any hωδ 7 1 (ws_liftBy (n := 5) hi) (ws_varAt (d := dp + 5) (k := 4) (by omega)) A env5 in_ (by rw [ev_l5 hi, hiv])).mpr (by rw [ev_v4]),
      (eval_c_any w2 (ws_c w3 (ws_exN (n := 2) (ws_c w4 w5))) A env5).mpr ⟨
        (eval_tokConsSymAt_any hωδ 4 0 0 0
          (hn1 := ws_liftBy (n := 5) hn1) (hL1 := ws_liftBy (n := 5) hL1)
          (hn := ws_varAt (d := dp + 5) (k := 3) (by omega)) (hL := ws_varAt (d := dp + 5) (k := 2) (by omega))
          (h := w2) A env5 xs
          (by rw [ev_l5 hn1, hn1v]) (by rw [ev_l5 hL1, hL1v])).mpr ⟨by rw [ev_v3], by rw [ev_v2]⟩,
        (eval_c_any w3 (ws_exN (n := 2) (ws_c w4 w5)) A env5).mpr ⟨
          (eval_seqConsAt_any hωδ
            (ws_varAt (d := dp + 5) (k := 4) (by omega)) (ws_varAt (d := dp + 5) (k := 3) (by omega))
            (ws_varAt (d := dp + 5) (k := 2) (by omega)) (ws_varAt (d := dp + 5) (k := 1) (by omega))
            (ws_varAt (d := dp + 5) (k := 0) (by omega)) A env5 sv (sl :: xs)
            (by rw [ev_v4]) (by rw [ev_v3]) (by rw [ev_v2])).mpr ⟨by rw [ev_v1], by rw [ev_v0]⟩,
          (eval_exN2_any (ws_c w4 w5) A env5).mpr ⟨nc, Lc, (eval_c_any w4 w5 A env7).mpr ⟨
            (eval_tokConsSymAt_any hωδ 3 0 0 0
              (hn1 := ws_varAt (d := dp + 7) (k := 3) (by omega)) (hL1 := ws_varAt (d := dp + 7) (k := 2) (by omega))
              (hn := ws_varAt (d := dp + 7) (k := 1) (by omega)) (hL := ws_varAt (d := dp + 7) (k := 0) (by omega))
              (h := w4) A env7 (sv :: sl :: xs)
              (by rw [ev_v3]) (by rw [ev_v2])).mpr ⟨by rw [ev_v1], by rw [ev_v0]⟩,
            (eval_tokSnocSymAt_any hωδ 5 0 0 0
              (hn1 := ws_varAt (d := dp + 7) (k := 1) (by omega)) (hL1 := ws_varAt (d := dp + 7) (k := 0) (by omega))
              (hn := ws_liftBy (n := 7) hn) (hL := ws_liftBy (n := 7) hL)
              (h := w5) A env7 (sex :: sv :: sl :: xs)
              (by rw [ev_v1]) (by rw [ev_v0])).mpr
              ⟨by rw [ev_l7 hn, hnv]; simp [sex, sv, sl, sr],
               by rw [ev_l7 hL, hLv]; rfl⟩⟩⟩⟩⟩⟩⟩

/-! ### The 13 Strictly Positive Syntax-Table Closure Clauses -/

/-- Clause 1: `OrigTerm.var i`. -/
def synClause_var (T : Var) : Formula :=
  allF (impF (isFiniteOrdAt (varAt 0))
    (exN 5 (.c (natPairTagAt 0 (varAt 5) (varAt 4))
      (.c (tokSym1VarAt 7 1 (varAt 5) (varAt 3) (varAt 2))
        (.c (zeroAt (varAt 1))
          (.c (setSingleAt (varAt 5) (varAt 0))
            (hasSynConstAt 0 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 6 T))))))))

/-- Clause 2: `OrigTerm.const i`. -/
def synClause_const (T : Var) : Formula :=
  allF (impF (isFiniteOrdAt (varAt 0))
    (exN 5 (.c (natPairTagAt 1 (varAt 5) (varAt 4))
      (.c (tokSym1VarAt 6 0 (varAt 5) (varAt 3) (varAt 2))
        (.c (zeroAt (varAt 1))
          (.c (setEmptyAt (varAt 0))
            (hasSynConstAt 0 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 6 T))))))))

/-- Clause 3: `OrigTerm.univ t`. -/
def synClause_univ (T : Var) : Formula :=
  allN 5 (impF (hasSynConstAt 0 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 5 T))
    (exN 3 (.c (natPairTagAt 2 (varAt 7) (varAt 2))
      (.c (tokWrap21At 8 2 0 1 4 0 0 0 5 0 0 0 (varAt 6) (varAt 5) (varAt 1) (varAt 0))
        (hasSynConstAt 0 0 (varAt 2) (varAt 1) (varAt 0) (varAt 4) (varAt 3) (liftBy 8 T))))))

/-- Clause 4: `OrigTerm.theta t`. -/
def synClause_theta (T : Var) : Formula :=
  allN 5 (impF (hasSynConstAt 0 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 5 T))
    (exN 4 (.c (natPairTagAt 3 (varAt 8) (varAt 3))
      (.c (tokWrap21At 8 3 0 1 4 0 0 0 5 0 0 0 (varAt 7) (varAt 6) (varAt 2) (varAt 1))
        (.c (oneAt (varAt 0))
          (hasSynConstAt 0 0 (varAt 3) (varAt 2) (varAt 1) (varAt 0) (varAt 4) (liftBy 9 T)))))))

/-- Clause 5: `OrigTerm.func i args`. -/
def synClause_func (T : Var) : Formula :=
  allF (impF (isFiniteOrdAt (varAt 0))
    (allN 6 (impF (hasSynListAt (varAt 5) (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 7 T))
      (exN 3 (.c (natPairTag2At 4 (varAt 9) (varAt 8) (varAt 2))
        (.c (tokFuncRelAt 8 4 (varAt 9) (varAt 3) (varAt 7) (varAt 6) (varAt 1) (varAt 0))
          (hasSynConstAt 0 0 (varAt 2) (varAt 1) (varAt 0) (varAt 5) (varAt 4) (liftBy 10 T))))))))

/-- Clause 6: `OrigTermList.nil`. -/
def synClause_nil (T : Var) : Formula :=
  exN 6 (.c (zeroAt (varAt 5))
    (.c (seqEmptyAt (varAt 4) (varAt 3))
      (.c (zeroAt (varAt 2))
        (.c (setEmptyAt (varAt 1))
          (.c (zeroAt (varAt 0))
            (hasSynListAt (varAt 5) (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 6 T)))))))

/-- Clause 7: `OrigTermList.cons t ts`. -/
def synClause_cons (T : Var) : Formula :=
  allN 5 (impF (hasSynConstAt 0 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 5 T))
    (allN 6 (impF (hasSynListAt (varAt 5) (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 11 T))
      (exN 6 (.c (preCNFAddCodeAt (varAt 16) (varAt 11) (varAt 5))
        (.c (tokConsListAt (varAt 15) (varAt 14) (varAt 10) (varAt 9) (varAt 4) (varAt 3))
          (.c (bitOrAt (varAt 13) (varAt 8) (varAt 2))
            (.c (setUnionAt (varAt 12) (varAt 7) (varAt 1))
              (.c (succAt (varAt 6) (varAt 0))
                (hasSynListAt (varAt 5) (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 17 T)))))))))))

/-- Clause 8: `OrigFormula.bot`. -/
def synClause_bot (T : Var) : Formula :=
  exN 5 (.c (zeroAt (varAt 4))
    (.c (tokSymAt 0 0 0 0 (varAt 3) (varAt 2))
      (.c (zeroAt (varAt 1))
        (.c (setEmptyAt (varAt 0))
          (hasSynConstAt 2 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 5 T))))))

/-- Clause 9: `OrigFormula.mem t₁ t₂`. -/
def synClause_mem (T : Var) : Formula :=
  allN 5 (impF (hasSynConstAt 0 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 5 T))
    (allN 5 (impF (hasSynConstAt 0 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 10 T))
      (exN 5 (.c (natPairTag2At 1 (varAt 14) (varAt 9) (varAt 4))
        (.c (tokInfixBinAt 9 5 0 2 (varAt 13) (varAt 12) (varAt 8) (varAt 7) (varAt 3) (varAt 2))
          (.c (bitOrAt (varAt 11) (varAt 6) (varAt 1))
            (.c (setUnionAt (varAt 10) (varAt 5) (varAt 0))
              (hasSynConstAt 2 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 15 T))))))))))

/-- Clause 10: `OrigFormula.rel i args`. -/
def synClause_rel (T : Var) : Formula :=
  allF (impF (isFiniteOrdAt (varAt 0))
    (allN 6 (impF (hasSynListAt (varAt 5) (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 7 T))
      (exN 3 (.c (natPairTag2At 2 (varAt 9) (varAt 8) (varAt 2))
        (.c (tokFuncRelAt 9 6 (varAt 9) (varAt 3) (varAt 7) (varAt 6) (varAt 1) (varAt 0))
          (hasSynConstAt 2 0 (varAt 2) (varAt 1) (varAt 0) (varAt 5) (varAt 4) (liftBy 10 T))))))))

/-- Clause 11: `OrigFormula.neg P`. -/
def synClause_neg (T : Var) : Formula :=
  allN 5 (impF (hasSynConstAt 2 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 5 T))
    (exN 3 (.c (natPairTagAt 3 (varAt 7) (varAt 2))
      (.c (tokWrap21At 2 0 0 0 4 0 0 0 5 0 0 0 (varAt 6) (varAt 5) (varAt 1) (varAt 0))
        (hasSynConstAt 2 0 (varAt 2) (varAt 1) (varAt 0) (varAt 4) (varAt 3) (liftBy 8 T))))))

/-- Clause 12: `OrigFormula.imp P Q`. -/
def synClause_imp (T : Var) : Formula :=
  allN 5 (impF (hasSynConstAt 2 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 5 T))
    (allN 5 (impF (hasSynConstAt 2 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 10 T))
      (exN 5 (.c (natPairTag2At 4 (varAt 14) (varAt 9) (varAt 4))
        (.c (tokWrapBinAt 1 0 0 0 (varAt 13) (varAt 12) (varAt 8) (varAt 7) (varAt 3) (varAt 2))
          (.c (bitOrAt (varAt 11) (varAt 6) (varAt 1))
            (.c (setUnionAt (varAt 10) (varAt 5) (varAt 0))
              (hasSynConstAt 2 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 15 T))))))))))

/-- Clause 13: `OrigFormula.ex i P`. -/
def synClause_ex (T : Var) : Formula :=
  allF (impF (isFiniteOrdAt (varAt 0))
    (allN 5 (impF (hasSynConstAt 2 0 (varAt 4) (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 6 T))
      (exN 4 (.c (natPairTag2At 5 (varAt 9) (varAt 8) (varAt 3))
        (.c (tokExAt (varAt 9) (varAt 7) (varAt 6) (varAt 2) (varAt 1))
          (.c (setEraseAt (varAt 4) (varAt 9) (varAt 0))
            (hasSynConstAt 2 0 (varAt 3) (varAt 2) (varAt 1) (varAt 5) (varAt 0) (liftBy 10 T)))))))))

/-- Unified strictly positive closure predicate for the `(OrigTerm, OrigTermList, OrigFormula)` table. -/
def origSyntaxClosedAt (T : Var) : Formula :=
  .c (synClause_var T) (.c (synClause_const T) (.c (synClause_univ T)
  (.c (synClause_theta T) (.c (synClause_func T) (.c (synClause_nil T)
  (.c (synClause_cons T) (.c (synClause_bot T) (.c (synClause_mem T)
  (.c (synClause_rel T) (.c (synClause_neg T) (.c (synClause_imp T)
  (synClause_ex T))))))))))))

private theorem ev_v10 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 11) (varAt 10) = true}
    (a y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 10) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4
      (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 env))))))))))) = y10 :=
  (evalVar_varAt_succ (k := 9) (by omega) a y0 _).trans (ev_v9 a y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_v11 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 12) (varAt 11) = true}
    (a y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 11) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4
      (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 (pushEnv y11 env)))))))))))) = y11 :=
  (evalVar_varAt_succ (k := 10) (by omega) a y0 _).trans (ev_v10 a y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_v12 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 13) (varAt 12) = true}
    (a y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 12) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4
      (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 (pushEnv y11 (pushEnv y12 env))))))))))))) = y12 :=
  (evalVar_varAt_succ (k := 11) (by omega) a y0 _).trans (ev_v11 a y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_v13 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 14) (varAt 13) = true}
    (a y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 13) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4
      (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 (pushEnv y11 (pushEnv y12 (pushEnv y13 env)))))))))))))) = y13 :=
  (evalVar_varAt_succ (k := 12) (by omega) a y0 _).trans (ev_v12 a y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_v14 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 15) (varAt 14) = true}
    (a y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 14) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4
      (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 (pushEnv y11 (pushEnv y12 (pushEnv y13 (pushEnv y14 env))))))))))))))) = y14 :=
  (evalVar_varAt_succ (k := 13) (by omega) a y0 _).trans (ev_v13 a y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_v15 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 16) (varAt 15) = true}
    (a y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 15) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4
      (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 (pushEnv y11 (pushEnv y12 (pushEnv y13 (pushEnv y14 (pushEnv y15 env)))))))))))))))) = y15 :=
  (evalVar_varAt_succ (k := 14) (by omega) a y0 _).trans (ev_v14 a y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_v16 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 17) (varAt 16) = true}
    (a y16 y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 16) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4
      (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 (pushEnv y11 (pushEnv y12 (pushEnv y13 (pushEnv y14 (pushEnv y15 (pushEnv y16 env))))))))))))))))) = y16 :=
  (evalVar_varAt_succ (k := 15) (by omega) a y0 _).trans (ev_v15 a y16 y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_l8 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 8) (liftBy 8 v) = true}
    (a y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 8 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 env)))))))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l7 hv a y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_l9 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 9) (liftBy 9 v) = true}
    (a y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 9 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 env))))))))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l8 hv a y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_l11 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 11) (liftBy 11 v) = true}
    (a y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 11 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 env))))))))))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans (ev_l10 hv a y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 env)

private theorem ev_l15 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 15) (liftBy 15 v) = true}
    (a y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 15 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 (pushEnv y11 (pushEnv y12 (pushEnv y13 (pushEnv y14 env))))))))))))))) =
      EvalVar v hv a env := by
  rw [ev_lstep hv a y0, ev_lstep hv a y1, ev_lstep hv a y2, ev_lstep hv a y3,
    ev_l11 hv a y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 env]

private theorem ev_l17 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 17) (liftBy 17 v) = true}
    (a y16 y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 17 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 (pushEnv y10 (pushEnv y11 (pushEnv y12 (pushEnv y13 (pushEnv y14 (pushEnv y15 (pushEnv y16 env))))))))))))))))) =
      EvalVar v hv a env := by
  rw [ev_lstep hv a y0, ev_lstep hv a y1, ev_l15 hv a y16 y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 env]

/-- Well-scopedness of all 13 syntax clauses and `origSyntaxClosedAt`. -/
theorem origSyntaxClosedAt_wellScoped {d : ℕ} {T : Var} (hT : WellScopedVar d T = true) :
    WellScoped d (origSyntaxClosedAt T) = true := by
  unfold origSyntaxClosedAt
  refine ws_c ?_ (ws_c ?_ (ws_c ?_ (ws_c ?_ (ws_c ?_ (ws_c ?_
    (ws_c ?_ (ws_c ?_ (ws_c ?_ (ws_c ?_ (ws_c ?_ (ws_c ?_ ?_)))))))))))
  · exact allF_wellScoped (impF_wellScoped (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_exN (n := 5) (ws_c (natPairTagAt_ws 0 (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (tokSym1VarAt_ws 7 1 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
            (ws_c (setSingleAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
              (hasSynConstAt_ws 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hT))))))))
  · exact allF_wellScoped (impF_wellScoped (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_exN (n := 5) (ws_c (natPairTagAt_ws 1 (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (tokSym1VarAt_ws 6 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
            (ws_c (setEmptyAt_wellScoped (ws_varAt (by omega)))
              (hasSynConstAt_ws 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hT))))))))
  · exact ws_allN (n := 5) (impF_wellScoped
      (hasSynConstAt_ws 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT))
      (ws_exN (n := 3) (ws_c (natPairTagAt_ws 2 (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (tokWrap21At_ws 8 2 0 1 4 0 0 0 5 0 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (hasSynConstAt_ws 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
            (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 8) hT))))))
  · exact ws_allN (n := 5) (impF_wellScoped
      (hasSynConstAt_ws 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT))
      (ws_exN (n := 4) (ws_c (natPairTagAt_ws 3 (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (tokWrap21At_ws 8 3 0 1 4 0 0 0 5 0 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (oneAt_wellScoped (ws_varAt (by omega)))
            (hasSynConstAt_ws 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
              (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 9) hT)))))))
  · exact allF_wellScoped (impF_wellScoped (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_allN (n := 6) (impF_wellScoped
        (hasSynListAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hT))
        (ws_exN (n := 3) (ws_c (natPairTag2At_ws 4 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (tokFuncRelAt_ws 8 4 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (hasSynConstAt_ws 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
              (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 10) hT))))))))
  · exact ws_exN (n := 6) (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
      (ws_c (seqEmptyAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
          (ws_c (setEmptyAt_wellScoped (ws_varAt (by omega)))
            (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
              (hasSynListAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hT)))))))
  · exact ws_allN (n := 5) (impF_wellScoped
      (hasSynConstAt_ws 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT))
      (ws_allN (n := 6) (impF_wellScoped
        (hasSynListAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 11) hT))
        (ws_exN (n := 6) (ws_c (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (tokConsListAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (bitOrAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (setUnionAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
                  (hasSynListAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                    (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 17) hT)))))))))))
  · exact ws_exN (n := 5) (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
      (ws_c (tokSymAt_ws 0 0 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
          (ws_c (setEmptyAt_wellScoped (ws_varAt (by omega)))
            (hasSynConstAt_ws 2 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
              (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT))))))
  · exact ws_allN (n := 5) (impF_wellScoped
      (hasSynConstAt_ws 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT))
      (ws_allN (n := 5) (impF_wellScoped
        (hasSynConstAt_ws 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 10) hT))
        (ws_exN (n := 5) (ws_c (natPairTag2At_ws 1 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (tokInfixBinAt_ws 9 5 0 2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (bitOrAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (setUnionAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                (hasSynConstAt_ws 2 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                  (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 15) hT))))))))))
  · exact allF_wellScoped (impF_wellScoped (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_allN (n := 6) (impF_wellScoped
        (hasSynListAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hT))
        (ws_exN (n := 3) (ws_c (natPairTag2At_ws 2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (tokFuncRelAt_ws 9 6 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (hasSynConstAt_ws 2 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
              (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 10) hT))))))))
  · exact ws_allN (n := 5) (impF_wellScoped
      (hasSynConstAt_ws 2 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT))
      (ws_exN (n := 3) (ws_c (natPairTagAt_ws 3 (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (tokWrap21At_ws 2 0 0 0 4 0 0 0 5 0 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (hasSynConstAt_ws 2 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
            (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 8) hT))))))
  · exact ws_allN (n := 5) (impF_wellScoped
      (hasSynConstAt_ws 2 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT))
      (ws_allN (n := 5) (impF_wellScoped
        (hasSynConstAt_ws 2 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 10) hT))
        (ws_exN (n := 5) (ws_c (natPairTag2At_ws 4 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (tokWrapBinAt_ws 1 0 0 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (bitOrAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (setUnionAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                (hasSynConstAt_ws 2 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                  (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 15) hT))))))))))
  · exact allF_wellScoped (impF_wellScoped (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_allN (n := 5) (impF_wellScoped
        (hasSynConstAt_ws 2 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hT))
        (ws_exN (n := 4) (ws_c (natPairTag2At_ws 5 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (tokExAt_ws (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (setEraseAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (hasSynConstAt_ws 2 0 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 10) hT)))))))))

theorem origSyntaxClosedAt_len_le {d : ℕ} {T : Var} (hT : WellScopedVar d T = true) :
    (origSyntaxClosedAt T).len ≤ 2910000 + 56000 * d := by
  unfold origSyntaxClosedAt
  unfold synClause_var synClause_const synClause_univ synClause_theta synClause_func
    synClause_nil synClause_cons synClause_bot synClause_mem synClause_rel
    synClause_neg synClause_imp synClause_ex
  simp only [formula_len_c, allF_len, allN_len, exN_len, impF_len]
  -- Bound each of the 13 clauses via our certified affine bounds
  have hv_f := isFiniteOrdAt_len_le (d := d + 1) (ws_varAt (k := 0) (by omega))
  have hv_p := natPairTagAt_len_le 0 (d := d + 6) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega))
  have hv_t := tokSym1VarAt_len_le 7 1 (d := d + 6) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have hv_z := zeroAt_len_le (d := d + 6) (ws_varAt (k := 1) (by omega))
  have hv_s := setSingleAt_len_le (d := d + 6) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega))
  have hv_e := hasSynConstAt_len_le 0 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
  have hc_p := natPairTagAt_len_le 1 (d := d + 6) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega))
  have hc_t := tokSym1VarAt_len_le 6 0 (d := d + 6) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have hc_s := setEmptyAt_len_le (d := d + 6) (ws_varAt (k := 0) (by omega))
  have hu_e1 := hasSynConstAt_len_le 0 0 (d := d + 5) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
  have hu_p := natPairTagAt_len_le 2 (d := d + 8) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 2) (by omega))
  have hu_t := tokWrap21At_len_le 8 2 0 1 4 0 0 0 5 0 0 0 (d := d + 8) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hu_e2 := hasSynConstAt_len_le 0 0 (d := d + 8) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_liftBy (n := 8) hT)
  have hth_p := natPairTagAt_len_le 3 (d := d + 9) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 3) (by omega))
  have hth_t := tokWrap21At_len_le 8 3 0 1 4 0 0 0 5 0 0 0 (d := d + 9) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have hth_o := oneAt_len_le (d := d + 9) (ws_varAt (k := 0) (by omega))
  have hth_e2 := hasSynConstAt_len_le 0 0 (d := d + 9) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 9) hT)
  have hf_l1 := hasSynListAt_len_le (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hT)
  have hf_p := natPairTag2At_len_le 4 (d := d + 10) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 2) (by omega))
  have hf_t := tokFuncRelAt_len_le 8 4 (d := d + 10) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hf_e2 := hasSynConstAt_len_le 0 0 (d := d + 10) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 10) hT)
  have hn_z1 := zeroAt_len_le (d := d + 6) (ws_varAt (k := 5) (by omega))
  have hn_sq := seqEmptyAt_len_le (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
  have hn_z2 := zeroAt_len_le (d := d + 6) (ws_varAt (k := 2) (by omega))
  have hn_se := setEmptyAt_len_le (d := d + 6) (ws_varAt (k := 1) (by omega))
  have hn_z3 := zeroAt_len_le (d := d + 6) (ws_varAt (k := 0) (by omega))
  have hn_l := hasSynListAt_len_le (d := d + 6) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
  have hco_l1 := hasSynListAt_len_le (d := d + 11) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 11) hT)
  have hco_p := preCNFAddCodeAt_len_le (d := d + 17) (ws_varAt (k := 16) (by omega)) (ws_varAt (k := 11) (by omega)) (ws_varAt (k := 5) (by omega))
  have hco_t := tokConsListAt_len_le (d := d + 17) (ws_varAt (k := 15) (by omega)) (ws_varAt (k := 14) (by omega)) (ws_varAt (k := 10) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
  have hco_b := bitOrAt_len_le (d := d + 17) (ws_varAt (k := 13) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 2) (by omega))
  have hco_u := setUnionAt_len_le (d := d + 17) (ws_varAt (k := 12) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 1) (by omega))
  have hco_s := succAt_len_le (d := d + 17) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 0) (by omega))
  have hco_l2 := hasSynListAt_len_le (d := d + 17) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 17) hT)
  have hb_z1 := zeroAt_len_le (d := d + 5) (ws_varAt (k := 4) (by omega))
  have hb_t := tokSymAt_len_le 0 0 0 0 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have hb_z2 := zeroAt_len_le (d := d + 5) (ws_varAt (k := 1) (by omega))
  have hb_se := setEmptyAt_len_le (d := d + 5) (ws_varAt (k := 0) (by omega))
  have hb_e := hasSynConstAt_len_le 2 0 (d := d + 5) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
  have hm_e1 := hasSynConstAt_len_le 0 0 (d := d + 10) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 10) hT)
  have hm_p := natPairTag2At_len_le 1 (d := d + 15) (ws_varAt (k := 14) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 4) (by omega))
  have hm_t := tokInfixBinAt_len_le 9 5 0 2 (d := d + 15) (ws_varAt (k := 13) (by omega)) (ws_varAt (k := 12) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have hm_b := bitOrAt_len_le (d := d + 15) (ws_varAt (k := 11) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega))
  have hm_u := setUnionAt_len_le (d := d + 15) (ws_varAt (k := 10) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega))
  have hm_e2 := hasSynConstAt_len_le 2 0 (d := d + 15) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 15) hT)
  have hr_p := natPairTag2At_len_le 2 (d := d + 10) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 2) (by omega))
  have hr_t := tokFuncRelAt_len_le 9 6 (d := d + 10) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hr_e2 := hasSynConstAt_len_le 2 0 (d := d + 10) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 10) hT)
  have hng_e1 := hasSynConstAt_len_le 2 0 (d := d + 5) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
  have hng_p := natPairTagAt_len_le 3 (d := d + 8) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 2) (by omega))
  have hng_t := tokWrap21At_len_le 2 0 0 0 4 0 0 0 5 0 0 0 (d := d + 8) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hng_e2 := hasSynConstAt_len_le 2 0 (d := d + 8) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_liftBy (n := 8) hT)
  have him_e1 := hasSynConstAt_len_le 2 0 (d := d + 10) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 10) hT)
  have him_p := natPairTag2At_len_le 4 (d := d + 15) (ws_varAt (k := 14) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 4) (by omega))
  have him_t := tokWrapBinAt_len_le 1 0 0 0 (d := d + 15) (ws_varAt (k := 13) (by omega)) (ws_varAt (k := 12) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have hex_e1 := hasSynConstAt_len_le 2 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
  have hex_p := natPairTag2At_len_le 5 (d := d + 10) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 3) (by omega))
  have hex_t := tokExAt_len_le (d := d + 10) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have hex_er := setEraseAt_len_le (d := d + 10) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 0) (by omega))
  have hex_e2 := hasSynConstAt_len_le 2 0 (d := d + 10) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 10) hT)
  omega

/-- Semantic closure predicate corresponding to `origSyntaxClosedAt`. -/
private def OrigSyntaxClosed (T : ZFSet.{0}) : Prop :=
  (∀ i : ℕ, syntaxEntry 0 (origTermCode (.var i)) ((toTokensTerm (.var i)).map symCode).length
      (listToSeqGraph ((toTokensTerm (.var i)).map symCode)) 0 (finsetToZFSet {i}) 0 ∈ T) ∧
  (∀ i : ℕ, syntaxEntry 0 (origTermCode (.const i)) ((toTokensTerm (.const i)).map symCode).length
      (listToSeqGraph ((toTokensTerm (.const i)).map symCode)) 0 (finsetToZFSet ∅) 0 ∈ T) ∧
  (∀ t : OrigTerm,
      syntaxEntry 0 (origTermCode t) ((toTokensTerm t).map symCode).length
        (listToSeqGraph ((toTokensTerm t).map symCode)) (if hasThetaTerm t then 1 else 0)
        (finsetToZFSet (freeVarsTerm t)) 0 ∈ T →
      syntaxEntry 0 (origTermCode (.univ t)) ((toTokensTerm (.univ t)).map symCode).length
        (listToSeqGraph ((toTokensTerm (.univ t)).map symCode)) (if hasThetaTerm (.univ t) then 1 else 0)
        (finsetToZFSet (freeVarsTerm (.univ t))) 0 ∈ T) ∧
  (∀ t : OrigTerm,
      syntaxEntry 0 (origTermCode t) ((toTokensTerm t).map symCode).length
        (listToSeqGraph ((toTokensTerm t).map symCode)) (if hasThetaTerm t then 1 else 0)
        (finsetToZFSet (freeVarsTerm t)) 0 ∈ T →
      syntaxEntry 0 (origTermCode (.theta t)) ((toTokensTerm (.theta t)).map symCode).length
        (listToSeqGraph ((toTokensTerm (.theta t)).map symCode)) (if hasThetaTerm (.theta t) then 1 else 0)
        (finsetToZFSet (freeVarsTerm (.theta t))) 0 ∈ T) ∧
  (∀ (i : ℕ) (args : OrigTermList),
      syntaxEntry 1 (origTermListCode args) ((toTokensTermList args).map symCode).length
        (listToSeqGraph ((toTokensTermList args).map symCode)) (if hasThetaTermList args then 1 else 0)
        (finsetToZFSet (freeVarsTermList args)) args.len ∈ T →
      syntaxEntry 0 (origTermCode (.func i args)) ((toTokensTerm (.func i args)).map symCode).length
        (listToSeqGraph ((toTokensTerm (.func i args)).map symCode)) (if hasThetaTerm (.func i args) then 1 else 0)
        (finsetToZFSet (freeVarsTerm (.func i args))) 0 ∈ T) ∧
  (syntaxEntry 1 (origTermListCode .nil) ((toTokensTermList .nil).map symCode).length
      (listToSeqGraph ((toTokensTermList .nil).map symCode)) 0 (finsetToZFSet ∅) 0 ∈ T) ∧
  (∀ (t : OrigTerm) (ts : OrigTermList),
      syntaxEntry 0 (origTermCode t) ((toTokensTerm t).map symCode).length
        (listToSeqGraph ((toTokensTerm t).map symCode)) (if hasThetaTerm t then 1 else 0)
        (finsetToZFSet (freeVarsTerm t)) 0 ∈ T →
      syntaxEntry 1 (origTermListCode ts) ((toTokensTermList ts).map symCode).length
        (listToSeqGraph ((toTokensTermList ts).map symCode)) (if hasThetaTermList ts then 1 else 0)
        (finsetToZFSet (freeVarsTermList ts)) ts.len ∈ T →
      syntaxEntry 1 (origTermListCode (.cons t ts)) ((toTokensTermList (.cons t ts)).map symCode).length
        (listToSeqGraph ((toTokensTermList (.cons t ts)).map symCode)) (if hasThetaTermList (.cons t ts) then 1 else 0)
        (finsetToZFSet (freeVarsTermList (.cons t ts))) (OrigTermList.cons t ts).len ∈ T) ∧
  (syntaxEntry 2 (origFormulaCode .bot) ((toTokens .bot).map symCode).length
      (listToSeqGraph ((toTokens .bot).map symCode)) 0 (finsetToZFSet ∅) 0 ∈ T) ∧
  (∀ (t1 t2 : OrigTerm),
      syntaxEntry 0 (origTermCode t1) ((toTokensTerm t1).map symCode).length
        (listToSeqGraph ((toTokensTerm t1).map symCode)) (if hasThetaTerm t1 then 1 else 0)
        (finsetToZFSet (freeVarsTerm t1)) 0 ∈ T →
      syntaxEntry 0 (origTermCode t2) ((toTokensTerm t2).map symCode).length
        (listToSeqGraph ((toTokensTerm t2).map symCode)) (if hasThetaTerm t2 then 1 else 0)
        (finsetToZFSet (freeVarsTerm t2)) 0 ∈ T →
      syntaxEntry 2 (origFormulaCode (.mem t1 t2)) ((toTokens (.mem t1 t2)).map symCode).length
        (listToSeqGraph ((toTokens (.mem t1 t2)).map symCode)) (if hasTheta (.mem t1 t2) then 1 else 0)
        (finsetToZFSet (freeVars (.mem t1 t2))) 0 ∈ T) ∧
  (∀ (i : ℕ) (args : OrigTermList),
      syntaxEntry 1 (origTermListCode args) ((toTokensTermList args).map symCode).length
        (listToSeqGraph ((toTokensTermList args).map symCode)) (if hasThetaTermList args then 1 else 0)
        (finsetToZFSet (freeVarsTermList args)) args.len ∈ T →
      syntaxEntry 2 (origFormulaCode (.rel i args)) ((toTokens (.rel i args)).map symCode).length
        (listToSeqGraph ((toTokens (.rel i args)).map symCode)) (if hasTheta (.rel i args) then 1 else 0)
        (finsetToZFSet (freeVars (.rel i args))) 0 ∈ T) ∧
  (∀ P : OrigFormula,
      syntaxEntry 2 (origFormulaCode P) ((toTokens P).map symCode).length
        (listToSeqGraph ((toTokens P).map symCode)) (if hasTheta P then 1 else 0)
        (finsetToZFSet (freeVars P)) 0 ∈ T →
      syntaxEntry 2 (origFormulaCode (.neg P)) ((toTokens (.neg P)).map symCode).length
        (listToSeqGraph ((toTokens (.neg P)).map symCode)) (if hasTheta (.neg P) then 1 else 0)
        (finsetToZFSet (freeVars (.neg P))) 0 ∈ T) ∧
  (∀ P Q : OrigFormula,
      syntaxEntry 2 (origFormulaCode P) ((toTokens P).map symCode).length
        (listToSeqGraph ((toTokens P).map symCode)) (if hasTheta P then 1 else 0)
        (finsetToZFSet (freeVars P)) 0 ∈ T →
      syntaxEntry 2 (origFormulaCode Q) ((toTokens Q).map symCode).length
        (listToSeqGraph ((toTokens Q).map symCode)) (if hasTheta Q then 1 else 0)
        (finsetToZFSet (freeVars Q)) 0 ∈ T →
      syntaxEntry 2 (origFormulaCode (.imp P Q)) ((toTokens (.imp P Q)).map symCode).length
        (listToSeqGraph ((toTokens (.imp P Q)).map symCode)) (if hasTheta (.imp P Q) then 1 else 0)
        (finsetToZFSet (freeVars (.imp P Q))) 0 ∈ T) ∧
  (∀ (i : ℕ) (P : OrigFormula),
      syntaxEntry 2 (origFormulaCode P) ((toTokens P).map symCode).length
        (listToSeqGraph ((toTokens P).map symCode)) (if hasTheta P then 1 else 0)
        (finsetToZFSet (freeVars P)) 0 ∈ T →
      syntaxEntry 2 (origFormulaCode (.ex i P)) ((toTokens (.ex i P)).map symCode).length
        (listToSeqGraph ((toTokens (.ex i P)).map symCode)) (if hasTheta (.ex i P) then 1 else 0)
        (finsetToZFSet (freeVars (.ex i P))) 0 ∈ T)

private theorem ws_c_left {d : ℕ} {φ ψ : Formula} (h : WellScoped d (.c φ ψ) = true) :
    WellScoped d φ = true := (Bool.and_eq_true _ _ |>.mp h).1

private theorem ws_c_right {d : ℕ} {φ ψ : Formula} (h : WellScoped d (.c φ ψ) = true) :
    WellScoped d ψ = true := (Bool.and_eq_true _ _ |>.mp h).2

private theorem origSyntaxClosed_of_eval {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} (A : RankModel δ) (env : Fin d → RankModel δ) (T : RankModel δ)
    (hcl : Eval rankMem (origSyntaxClosedAt (.b .z)) (origSyntaxClosedAt_wellScoped (ws_b0 d)) A
      (pushEnv T env)) : OrigSyntaxClosed T.val := by
  have hT := ws_b0 d
  let envT := pushEnv T env
  unfold origSyntaxClosedAt at hcl
  have hws := origSyntaxClosedAt_wellScoped hT
  unfold origSyntaxClosedAt at hws
  have hw1 := ws_c_left hws; have hws := ws_c_right hws
  have hw2 := ws_c_left hws; have hws := ws_c_right hws
  have hw3 := ws_c_left hws; have hws := ws_c_right hws
  have hw4 := ws_c_left hws; have hws := ws_c_right hws
  have hw5 := ws_c_left hws; have hws := ws_c_right hws
  have hw6 := ws_c_left hws; have hws := ws_c_right hws
  have hw7 := ws_c_left hws; have hws := ws_c_right hws
  have hw8 := ws_c_left hws; have hws := ws_c_right hws
  have hw9 := ws_c_left hws; have hws := ws_c_right hws
  have hw10 := ws_c_left hws; have hws := ws_c_right hws
  have hw11 := ws_c_left hws; have hws := ws_c_right hws
  have hw12 := ws_c_left hws; have hw13 := ws_c_right hws
  rcases (eval_c_any hw1 (ws_c hw2 (ws_c hw3 (ws_c hw4 (ws_c hw5 (ws_c hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13))))))))))) A envT).mp hcl with ⟨c1, hcl⟩
  rcases (eval_c_any hw2 (ws_c hw3 (ws_c hw4 (ws_c hw5 (ws_c hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13)))))))))) A envT).mp hcl with ⟨c2, hcl⟩
  rcases (eval_c_any hw3 (ws_c hw4 (ws_c hw5 (ws_c hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13))))))))) A envT).mp hcl with ⟨c3, hcl⟩
  rcases (eval_c_any hw4 (ws_c hw5 (ws_c hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13)))))))) A envT).mp hcl with ⟨c4, hcl⟩
  rcases (eval_c_any hw5 (ws_c hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13))))))) A envT).mp hcl with ⟨c5, hcl⟩
  rcases (eval_c_any hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13)))))) A envT).mp hcl with ⟨c6, hcl⟩
  rcases (eval_c_any hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13))))) A envT).mp hcl with ⟨c7, hcl⟩
  rcases (eval_c_any hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13)))) A envT).mp hcl with ⟨c8, hcl⟩
  rcases (eval_c_any hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13))) A envT).mp hcl with ⟨c9, hcl⟩
  rcases (eval_c_any hw10 (ws_c hw11 (ws_c hw12 hw13)) A envT).mp hcl with ⟨c10, hcl⟩
  rcases (eval_c_any hw11 (ws_c hw12 hw13) A envT).mp hcl with ⟨c11, hcl⟩
  rcases (eval_c_any hw12 hw13 A envT).mp hcl with ⟨c12, c13⟩
  let mk (k : ℕ) : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hωδ k⟩
  let mkS (xs : List ℕ) : RankModel δ := ⟨listToSeqGraph xs, listToSeqGraph_mem_ambient hωδ xs⟩
  let mkF (S : Finset ℕ) : RankModel δ := ⟨finsetToZFSet S, finsetToZFSet_mem_vonNeumann hωδ S⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- var
    intro i
    have w_fin := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have w_p := natPairTagAt_ws 0 (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega))
    have w_t := tokSym1VarAt_ws 7 1 (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_z := zeroAt_wellScoped (d := d + 7) (ws_varAt (k := 1) (by omega))
    have w_s := setSingleAt_wellScoped (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e := hasSynConstAt_ws 0 0 (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_z (ws_c w_s w_e)))
    have s1 := (eval_allF_iff_any (impF_wellScoped w_fin (ws_exN (n := 5) w_body)) A envT).mp c1 (mk i)
    have s2 := (eval_impF_iff_any w_fin (ws_exN (n := 5) w_body) A _).mp s1
      ((eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A _).mpr ⟨i, by rw [ev_v0]⟩)
    rcases (eval_exN5_any w_body A _).mp s2 with ⟨cr, nr, Lr, hr, fvr, hbd⟩
    let env7 := pushEnv fvr (pushEnv hr (pushEnv Lr (pushEnv nr (pushEnv cr (pushEnv (mk i) envT)))))
    rcases (eval_c_any w_p (ws_c w_t (ws_c w_z (ws_c w_s w_e))) A env7).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t (ws_c w_z (ws_c w_s w_e)) A env7).mp hbd with ⟨et, hbd⟩
    rcases (eval_c_any w_z (ws_c w_s w_e) A env7).mp hbd with ⟨ez, hbd⟩
    rcases (eval_c_any w_s w_e A env7).mp hbd with ⟨es, ee⟩
    have hcr := (eval_natPairTagAt_any hωδ 0 (hx := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A env7 i (by rw [ev_v5])).mp ep; rw [ev_v4] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokSym1VarAt_any hωδ 7 1 (hi := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env7 i (by rw [ev_v5])).mp et
    rw [ev_v3] at hnr; rw [ev_v2] at hLr
    have hhr := (eval_zeroAt_any (ws_varAt (by omega)) A env7).mp ez; rw [ev_v1, ← vnNat_zero] at hhr
    have hfvr := (eval_setSingleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A env7).mp es; rw [ev_v0, ev_v5, ← finsetToZFSet_singleton] at hfvr
    have hee := (eval_hasSynConstAt_any hωδ 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 6) hT) A env7).mp ee
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l6 hT, evalVar_b0_eq, hcr, hnr, hLr, hhr, hfvr] at hee
    simpa [origTermCode, toTokensTerm, symCode, symTuple, syntaxEntry] using hee
  · -- const
    intro i
    have w_fin := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have w_p := natPairTagAt_ws 1 (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega))
    have w_t := tokSym1VarAt_ws 6 0 (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_z := zeroAt_wellScoped (d := d + 7) (ws_varAt (k := 1) (by omega))
    have w_s := setEmptyAt_wellScoped (d := d + 7) (ws_varAt (k := 0) (by omega))
    have w_e := hasSynConstAt_ws 0 0 (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_z (ws_c w_s w_e)))
    have s1 := (eval_allF_iff_any (impF_wellScoped w_fin (ws_exN (n := 5) w_body)) A envT).mp c2 (mk i)
    have s2 := (eval_impF_iff_any w_fin (ws_exN (n := 5) w_body) A _).mp s1
      ((eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A _).mpr ⟨i, by rw [ev_v0]⟩)
    rcases (eval_exN5_any w_body A _).mp s2 with ⟨cr, nr, Lr, hr, fvr, hbd⟩
    let env7 := pushEnv fvr (pushEnv hr (pushEnv Lr (pushEnv nr (pushEnv cr (pushEnv (mk i) envT)))))
    rcases (eval_c_any w_p (ws_c w_t (ws_c w_z (ws_c w_s w_e))) A env7).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t (ws_c w_z (ws_c w_s w_e)) A env7).mp hbd with ⟨et, hbd⟩
    rcases (eval_c_any w_z (ws_c w_s w_e) A env7).mp hbd with ⟨ez, hbd⟩
    rcases (eval_c_any w_s w_e A env7).mp hbd with ⟨es, ee⟩
    have hcr := (eval_natPairTagAt_any hωδ 1 (hx := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A env7 i (by rw [ev_v5])).mp ep; rw [ev_v4] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokSym1VarAt_any hωδ 6 0 (hi := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env7 i (by rw [ev_v5])).mp et
    rw [ev_v3] at hnr; rw [ev_v2] at hLr
    have hhr := (eval_zeroAt_any (ws_varAt (by omega)) A env7).mp ez; rw [ev_v1, ← vnNat_zero] at hhr
    have hfvr := (eval_setEmptyAt_any (ws_varAt (by omega)) A env7).mp es; rw [ev_v0] at hfvr
    have hee := (eval_hasSynConstAt_any hωδ 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 6) hT) A env7).mp ee
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l6 hT, evalVar_b0_eq, hcr, hnr, hLr, hhr, hfvr] at hee
    simpa [origTermCode, toTokensTerm, symCode, symTuple, syntaxEntry] using hee
  · -- univ
    intro t ht
    let xs := (toTokensTerm t).map symCode
    have w_e1 := hasSynConstAt_ws 0 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_p := natPairTagAt_ws 2 (d := d + 9) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_t := tokWrap21At_ws 8 2 0 1 4 0 0 0 5 0 0 0 (d := d + 9) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 0 0 (d := d + 9) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_liftBy (n := 8) hT)
    have w_ex := ws_exN (n := 3) (ws_c w_p (ws_c w_t w_e2))
    have s1 := (eval_allN5_any (impF_wellScoped w_e1 w_ex) A envT).mp c3
      (mk (origTermCode t)) (mk xs.length) (mkS xs) (mk (if hasThetaTerm t then 1 else 0)) (mkF (freeVarsTerm t))
    let env6 := pushEnv (mkF (freeVarsTerm t)) (pushEnv (mk (if hasThetaTerm t then 1 else 0)) (pushEnv (mkS xs) (pushEnv (mk xs.length) (pushEnv (mk (origTermCode t)) envT))))
    have s2 := (eval_impF_iff_any w_e1 w_ex A env6).mp s1
      ((eval_hasSynConstAt_any hωδ 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A env6).mpr
        (by rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq]; exact ht))
    rcases (eval_exN3_any (ws_c w_p (ws_c w_t w_e2)) A env6).mp s2 with ⟨cr, nr, Lr, hbd⟩
    let env9 := pushEnv Lr (pushEnv nr (pushEnv cr env6))
    rcases (eval_c_any w_p (ws_c w_t w_e2) A env9).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t w_e2 A env9).mp hbd with ⟨et, ee⟩
    have hcr := (eval_natPairTagAt_any hωδ 2 (hx := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A env9 (origTermCode t) (by rw [ev_v7])).mp ep; rw [ev_v2] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokWrap21At_any hωδ 8 2 0 1 4 0 0 0 5 0 0 0 (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env9 xs (by rw [ev_v6]) (by rw [ev_v5])).mp et
    rw [ev_v1] at hnr; rw [ev_v0] at hLr
    have hee := (eval_hasSynConstAt_any hωδ 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 8) hT) A env9).mp ee
    rw [ev_v2, ev_v1, ev_v0, ev_v4, ev_v3, ev_l8 hT, evalVar_b0_eq, hcr, hnr, hLr] at hee
    dsimp only [mk, mkF] at hee
    rw [origTermCode, toTokensTerm, freeVarsTerm, hasThetaTerm]
    simpa [xs, symCode, symTuple, syntaxEntry] using hee
  · -- theta
    intro t ht
    let xs := (toTokensTerm t).map symCode
    have w_e1 := hasSynConstAt_ws 0 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_p := natPairTagAt_ws 3 (d := d + 10) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 3) (by omega))
    have w_t := tokWrap21At_ws 8 3 0 1 4 0 0 0 5 0 0 0 (d := d + 10) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have w_o := oneAt_wellScoped (d := d + 10) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 0 0 (d := d + 10) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 9) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_o w_e2))
    have s1 := (eval_allN5_any (impF_wellScoped w_e1 (ws_exN (n := 4) w_body)) A envT).mp c4
      (mk (origTermCode t)) (mk xs.length) (mkS xs) (mk (if hasThetaTerm t then 1 else 0)) (mkF (freeVarsTerm t))
    let env6 := pushEnv (mkF (freeVarsTerm t)) (pushEnv (mk (if hasThetaTerm t then 1 else 0)) (pushEnv (mkS xs) (pushEnv (mk xs.length) (pushEnv (mk (origTermCode t)) envT))))
    have s2 := (eval_impF_iff_any w_e1 (ws_exN (n := 4) w_body) A env6).mp s1
      ((eval_hasSynConstAt_any hωδ 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A env6).mpr
        (by rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq]; exact ht))
    rcases (eval_exN4_any w_body A env6).mp s2 with ⟨cr, nr, Lr, hr, hbd⟩
    let env10 := pushEnv hr (pushEnv Lr (pushEnv nr (pushEnv cr env6)))
    rcases (eval_c_any w_p (ws_c w_t (ws_c w_o w_e2)) A env10).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t (ws_c w_o w_e2) A env10).mp hbd with ⟨et, hbd⟩
    rcases (eval_c_any w_o w_e2 A env10).mp hbd with ⟨eo, ee⟩
    have hcr := (eval_natPairTagAt_any hωδ 3 (hx := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A env10 (origTermCode t) (by rw [ev_v8])).mp ep; rw [ev_v3] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokWrap21At_any hωδ 8 3 0 1 4 0 0 0 5 0 0 0 (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env10 xs (by rw [ev_v7]) (by rw [ev_v6])).mp et
    rw [ev_v2] at hnr; rw [ev_v1] at hLr
    have hhr := (eval_oneAt_any (ws_varAt (by omega)) A env10).mp eo; rw [ev_v0, ← vnNat_one_eq_singleton] at hhr
    have hee := (eval_hasSynConstAt_any hωδ 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 9) hT) A env10).mp ee
    rw [ev_v3, ev_v2, ev_v1, ev_v0, ev_v4, ev_l9 hT, evalVar_b0_eq, hcr, hnr, hLr, hhr] at hee
    dsimp only [mk, mkF] at hee
    rw [origTermCode, toTokensTerm, freeVarsTerm, hasThetaTerm]
    simpa [xs, symCode, symTuple, syntaxEntry] using hee
  · -- func
    intro i args hargs
    let xs := (toTokensTermList args).map symCode
    have w_fin := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have w_l1 := hasSynListAt_ws (d := d + 8) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hT)
    have w_p := natPairTag2At_ws 4 (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_t := tokFuncRelAt_ws 8 4 (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 0 0 (d := d + 11) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 10) hT)
    have w_ex := ws_exN (n := 3) (ws_c w_p (ws_c w_t w_e2))
    have w_all6 := ws_allN (n := 6) (impF_wellScoped w_l1 w_ex)
    have s1 := (eval_allF_iff_any (impF_wellScoped w_fin w_all6) A envT).mp c5 (mk i)
    have s2 := (eval_impF_iff_any w_fin w_all6 A _).mp s1
      ((eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A _).mpr ⟨i, by rw [ev_v0]⟩)
    have s3 := (eval_allN6_any (impF_wellScoped w_l1 w_ex) A _).mp s2
      (mk (origTermListCode args)) (mk xs.length) (mkS xs) (mk (if hasThetaTermList args then 1 else 0)) (mkF (freeVarsTermList args)) (mk args.len)
    let env8 := pushEnv (mk args.len) (pushEnv (mkF (freeVarsTermList args)) (pushEnv (mk (if hasThetaTermList args then 1 else 0)) (pushEnv (mkS xs) (pushEnv (mk xs.length) (pushEnv (mk (origTermListCode args)) (pushEnv (mk i) envT))))))
    have s4 := (eval_impF_iff_any w_l1 w_ex A env8).mp s3
      ((eval_hasSynListAt_any hωδ (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hl := ws_varAt (by omega)) (hT := ws_liftBy (n := 7) hT) A env8).mpr
        (by rw [ev_v5, ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l7 hT, evalVar_b0_eq]; exact hargs))
    rcases (eval_exN3_any (ws_c w_p (ws_c w_t w_e2)) A env8).mp s4 with ⟨cr, nr, Lr, hbd⟩
    let env11 := pushEnv Lr (pushEnv nr (pushEnv cr env8))
    rcases (eval_c_any w_p (ws_c w_t w_e2) A env11).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t w_e2 A env11).mp hbd with ⟨et, ee⟩
    have hcr := (eval_natPairTag2At_any hωδ 4 (hx := ws_varAt (by omega)) (hy := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A env11 i (origTermListCode args) (by rw [ev_v9]) (by rw [ev_v8])).mp ep; rw [ev_v2] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokFuncRelAt_any hωδ 8 4 (hi := ws_varAt (by omega)) (har := ws_varAt (by omega)) (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env11 i args.len xs (by rw [ev_v9]) (by rw [ev_v3]) (by rw [ev_v7]) (by rw [ev_v6])).mp et
    rw [ev_v1] at hnr; rw [ev_v0] at hLr
    have hee := (eval_hasSynConstAt_any hωδ 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 10) hT) A env11).mp ee
    rw [ev_v2, ev_v1, ev_v0, ev_v5, ev_v4, ev_l10 hT, evalVar_b0_eq, hcr, hnr, hLr] at hee
    dsimp only [mk, mkF] at hee
    rw [origTermCode, toTokensTerm, freeVarsTerm, hasThetaTerm]
    simpa [xs, symCode, symTuple, syntaxEntry] using hee
  · -- nil
    have w1 := zeroAt_wellScoped (d := d + 7) (ws_varAt (k := 5) (by omega))
    have w2 := seqEmptyAt_wellScoped (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
    have w3 := zeroAt_wellScoped (d := d + 7) (ws_varAt (k := 2) (by omega))
    have w4 := setEmptyAt_wellScoped (d := d + 7) (ws_varAt (k := 1) (by omega))
    have w5 := zeroAt_wellScoped (d := d + 7) (ws_varAt (k := 0) (by omega))
    have w6 := hasSynListAt_ws (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
    rcases (eval_exN6_any (ws_c w1 (ws_c w2 (ws_c w3 (ws_c w4 (ws_c w5 w6))))) A envT).mp c6 with ⟨cr, nr, Lr, hr, fvr, lr, hbd⟩
    let env7 := pushEnv lr (pushEnv fvr (pushEnv hr (pushEnv Lr (pushEnv nr (pushEnv cr envT)))))
    rcases (eval_c_any w1 (ws_c w2 (ws_c w3 (ws_c w4 (ws_c w5 w6)))) A env7).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any w2 (ws_c w3 (ws_c w4 (ws_c w5 w6))) A env7).mp hbd with ⟨e2, hbd⟩
    rcases (eval_c_any w3 (ws_c w4 (ws_c w5 w6)) A env7).mp hbd with ⟨e3, hbd⟩
    rcases (eval_c_any w4 (ws_c w5 w6) A env7).mp hbd with ⟨e4, hbd⟩
    rcases (eval_c_any w5 w6 A env7).mp hbd with ⟨e5, e6⟩
    have hcr := (eval_zeroAt_any (ws_varAt (by omega)) A env7).mp e1; rw [ev_v5, ← vnNat_zero] at hcr
    have ⟨hnr, hLr⟩ := (eval_seqEmptyAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A env7).mp e2; rw [ev_v4] at hnr; rw [ev_v3] at hLr
    have hhr := (eval_zeroAt_any (ws_varAt (by omega)) A env7).mp e3; rw [ev_v2, ← vnNat_zero] at hhr
    have hfvr := (eval_setEmptyAt_any (ws_varAt (by omega)) A env7).mp e4; rw [ev_v1] at hfvr
    have hlr := (eval_zeroAt_any (ws_varAt (by omega)) A env7).mp e5; rw [ev_v0, ← vnNat_zero] at hlr
    have ee := (eval_hasSynListAt_any hωδ (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hl := ws_varAt (by omega)) (hT := ws_liftBy (n := 6) hT) A env7).mp e6
    rw [ev_v5, ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l6 hT, evalVar_b0_eq, hcr, hnr, hLr, hhr, hfvr, hlr] at ee
    simpa [origTermListCode, toTokensTermList, syntaxEntry] using ee
  · -- cons
    intro t ts ht hts
    let xs := (toTokensTerm t).map symCode
    let ys := (toTokensTermList ts).map symCode
    have w_e1 := hasSynConstAt_ws 0 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_l1 := hasSynListAt_ws (d := d + 12) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 11) hT)
    have w_p := preCNFAddCodeAt_wellScoped (d := d + 18) (ws_varAt (k := 16) (by omega)) (ws_varAt (k := 11) (by omega)) (ws_varAt (k := 5) (by omega))
    have w_t := tokConsListAt_ws (d := d + 18) (ws_varAt (k := 15) (by omega)) (ws_varAt (k := 14) (by omega)) (ws_varAt (k := 10) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
    have w_b := bitOrAt_wellScoped (d := d + 18) (ws_varAt (k := 13) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_u := setUnionAt_wellScoped (d := d + 18) (ws_varAt (k := 12) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 1) (by omega))
    have w_s := succAt_wellScoped (d := d + 18) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_l2 := hasSynListAt_ws (d := d + 18) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 17) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_b (ws_c w_u (ws_c w_s w_l2))))
    have w_all6 := ws_allN (n := 6) (impF_wellScoped w_l1 (ws_exN (n := 6) w_body))
    have s1 := (eval_allN5_any (impF_wellScoped w_e1 w_all6) A envT).mp c7
      (mk (origTermCode t)) (mk xs.length) (mkS xs) (mk (if hasThetaTerm t then 1 else 0)) (mkF (freeVarsTerm t))
    let env6 := pushEnv (mkF (freeVarsTerm t)) (pushEnv (mk (if hasThetaTerm t then 1 else 0)) (pushEnv (mkS xs) (pushEnv (mk xs.length) (pushEnv (mk (origTermCode t)) envT))))
    have s2 := (eval_impF_iff_any w_e1 w_all6 A env6).mp s1
      ((eval_hasSynConstAt_any hωδ 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A env6).mpr
        (by rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq]; exact ht))
    have s3 := (eval_allN6_any (impF_wellScoped w_l1 (ws_exN (n := 6) w_body)) A env6).mp s2
      (mk (origTermListCode ts)) (mk ys.length) (mkS ys) (mk (if hasThetaTermList ts then 1 else 0)) (mkF (freeVarsTermList ts)) (mk ts.len)
    let env12 := pushEnv (mk ts.len) (pushEnv (mkF (freeVarsTermList ts)) (pushEnv (mk (if hasThetaTermList ts then 1 else 0)) (pushEnv (mkS ys) (pushEnv (mk ys.length) (pushEnv (mk (origTermListCode ts)) env6)))))
    have s4 := (eval_impF_iff_any w_l1 (ws_exN (n := 6) w_body) A env12).mp s3
      ((eval_hasSynListAt_any hωδ (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hl := ws_varAt (by omega)) (hT := ws_liftBy (n := 11) hT) A env12).mpr
        (by rw [ev_v5, ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l11 hT, evalVar_b0_eq]; exact hts))
    rcases (eval_exN6_any w_body A env12).mp s4 with ⟨cr, nr, Lr, hr, fvr, lr, hbd⟩
    let env18 := pushEnv lr (pushEnv fvr (pushEnv hr (pushEnv Lr (pushEnv nr (pushEnv cr env12)))))
    rcases (eval_c_any w_p (ws_c w_t (ws_c w_b (ws_c w_u (ws_c w_s w_l2)))) A env18).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t (ws_c w_b (ws_c w_u (ws_c w_s w_l2))) A env18).mp hbd with ⟨et, hbd⟩
    rcases (eval_c_any w_b (ws_c w_u (ws_c w_s w_l2)) A env18).mp hbd with ⟨eb, hbd⟩
    rcases (eval_c_any w_u (ws_c w_s w_l2) A env18).mp hbd with ⟨eu, hbd⟩
    rcases (eval_c_any w_s w_l2 A env18).mp hbd with ⟨es, el2⟩
    have hcr := (eval_preCNFAddCodeAt_any hωδ
      (ws_varAt (d := d + 18) (k := 16) (by omega))
      (ws_varAt (d := d + 18) (k := 11) (by omega))
      (ws_varAt (d := d + 18) (k := 5) (by omega))
      A env18 (by rw [ev_v16]) (by rw [ev_v11])).mp ep; rw [ev_v5] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokConsListAt_any hωδ (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn2 := ws_varAt (by omega)) (hL2 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env18 xs ys (by rw [ev_v15]) (by rw [ev_v14]) (by rw [ev_v10]) (by rw [ev_v9])).mp et
    rw [ev_v4] at hnr; rw [ev_v3] at hLr
    have hhr := (eval_bitOrAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A env18 (hasThetaTerm t) (hasThetaTermList ts) (by rw [ev_v13]) (by rw [ev_v8])).mp eb; rw [ev_v2] at hhr
    have hfvr := (eval_setUnionAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A env18).mp eu; rw [ev_v1, ev_v12, ev_v7, ← finsetToZFSet_union] at hfvr
    have hlr := (eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A env18).mp es; rw [ev_v0, ev_v6, ← vnNat_succ_eq_insert ts.len] at hlr
    have ee := (eval_hasSynListAt_any hωδ (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hl := ws_varAt (by omega)) (hT := ws_liftBy (n := 17) hT) A env18).mp el2
    rw [ev_v5, ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l17 hT, evalVar_b0_eq, hcr, hnr, hLr, hhr, hfvr, hlr] at ee
    simpa [origTermListCode, toTokensTermList, symCode, symTuple, hasThetaTermList, freeVarsTermList, OrigTermList.len, xs, ys, syntaxEntry] using ee
  · -- bot
    have w1 := zeroAt_wellScoped (d := d + 6) (ws_varAt (k := 4) (by omega))
    have w2 := tokSymAt_ws 0 0 0 0 (d := d + 6) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have w3 := zeroAt_wellScoped (d := d + 6) (ws_varAt (k := 1) (by omega))
    have w4 := setEmptyAt_wellScoped (d := d + 6) (ws_varAt (k := 0) (by omega))
    have w5 := hasSynConstAt_ws 2 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    rcases (eval_exN5_any (ws_c w1 (ws_c w2 (ws_c w3 (ws_c w4 w5)))) A envT).mp c8 with ⟨cr, nr, Lr, hr, fvr, hbd⟩
    let env6 := pushEnv fvr (pushEnv hr (pushEnv Lr (pushEnv nr (pushEnv cr envT))))
    rcases (eval_c_any w1 (ws_c w2 (ws_c w3 (ws_c w4 w5))) A env6).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any w2 (ws_c w3 (ws_c w4 w5)) A env6).mp hbd with ⟨e2, hbd⟩
    rcases (eval_c_any w3 (ws_c w4 w5) A env6).mp hbd with ⟨e3, hbd⟩
    rcases (eval_c_any w4 w5 A env6).mp hbd with ⟨e4, e5⟩
    have hcr := (eval_zeroAt_any (ws_varAt (by omega)) A env6).mp e1; rw [ev_v4, ← vnNat_zero] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokSymAt_any hωδ 0 0 0 0 (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env6).mp e2; rw [ev_v3] at hnr; rw [ev_v2] at hLr
    have hhr := (eval_zeroAt_any (ws_varAt (by omega)) A env6).mp e3; rw [ev_v1, ← vnNat_zero] at hhr
    have hfvr := (eval_setEmptyAt_any (ws_varAt (by omega)) A env6).mp e4; rw [ev_v0] at hfvr
    have ee := (eval_hasSynConstAt_any hωδ 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A env6).mp e5
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq, hcr, hnr, hLr, hhr, hfvr] at ee
    have hp00 : Nat.pair 0 0 = 0 := rfl
    simpa [origFormulaCode, hp00, toTokens, symCode, symTuple, syntaxEntry] using ee
  · -- mem
    intro t1 t2 ht1 ht2
    let xs := (toTokensTerm t1).map symCode
    let ys := (toTokensTerm t2).map symCode
    have w_e1 := hasSynConstAt_ws 0 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_e2 := hasSynConstAt_ws 0 0 (d := d + 11) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 10) hT)
    have w_p := natPairTag2At_ws 1 (d := d + 16) (ws_varAt (k := 14) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 4) (by omega))
    have w_t := tokInfixBinAt_ws 9 5 0 2 (d := d + 16) (ws_varAt (k := 13) (by omega)) (ws_varAt (k := 12) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_b := bitOrAt_wellScoped (d := d + 16) (ws_varAt (k := 11) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega))
    have w_u := setUnionAt_wellScoped (d := d + 16) (ws_varAt (k := 10) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e3 := hasSynConstAt_ws 2 0 (d := d + 16) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 15) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_b (ws_c w_u w_e3)))
    have w_all5 := ws_allN (n := 5) (impF_wellScoped w_e2 (ws_exN (n := 5) w_body))
    have s1 := (eval_allN5_any (impF_wellScoped w_e1 w_all5) A envT).mp c9
      (mk (origTermCode t1)) (mk xs.length) (mkS xs) (mk (if hasThetaTerm t1 then 1 else 0)) (mkF (freeVarsTerm t1))
    let env6 := pushEnv (mkF (freeVarsTerm t1)) (pushEnv (mk (if hasThetaTerm t1 then 1 else 0)) (pushEnv (mkS xs) (pushEnv (mk xs.length) (pushEnv (mk (origTermCode t1)) envT))))
    have s2 := (eval_impF_iff_any w_e1 w_all5 A env6).mp s1
      ((eval_hasSynConstAt_any hωδ 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A env6).mpr
        (by rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq]; exact ht1))
    have s3 := (eval_allN5_any (impF_wellScoped w_e2 (ws_exN (n := 5) w_body)) A env6).mp s2
      (mk (origTermCode t2)) (mk ys.length) (mkS ys) (mk (if hasThetaTerm t2 then 1 else 0)) (mkF (freeVarsTerm t2))
    let env11 := pushEnv (mkF (freeVarsTerm t2)) (pushEnv (mk (if hasThetaTerm t2 then 1 else 0)) (pushEnv (mkS ys) (pushEnv (mk ys.length) (pushEnv (mk (origTermCode t2)) env6))))
    have s4 := (eval_impF_iff_any w_e2 (ws_exN (n := 5) w_body) A env11).mp s3
      ((eval_hasSynConstAt_any hωδ 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 10) hT) A env11).mpr
        (by rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l10 hT, evalVar_b0_eq]; exact ht2))
    rcases (eval_exN5_any w_body A env11).mp s4 with ⟨cr, nr, Lr, hr, fvr, hbd⟩
    let env16 := pushEnv fvr (pushEnv hr (pushEnv Lr (pushEnv nr (pushEnv cr env11))))
    rcases (eval_c_any w_p (ws_c w_t (ws_c w_b (ws_c w_u w_e3))) A env16).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t (ws_c w_b (ws_c w_u w_e3)) A env16).mp hbd with ⟨et, hbd⟩
    rcases (eval_c_any w_b (ws_c w_u w_e3) A env16).mp hbd with ⟨eb, hbd⟩
    rcases (eval_c_any w_u w_e3 A env16).mp hbd with ⟨eu, ee⟩
    have hcr := (eval_natPairTag2At_any hωδ 1 (hx := ws_varAt (by omega)) (hy := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A env16 (origTermCode t1) (origTermCode t2) (by rw [ev_v14]) (by rw [ev_v9])).mp ep; rw [ev_v4] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokInfixBinAt_any hωδ 9 5 0 2 (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn2 := ws_varAt (by omega)) (hL2 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env16 xs ys (by rw [ev_v13]) (by rw [ev_v12]) (by rw [ev_v8]) (by rw [ev_v7])).mp et
    rw [ev_v3] at hnr; rw [ev_v2] at hLr
    have hhr := (eval_bitOrAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A env16 (hasThetaTerm t1) (hasThetaTerm t2) (by rw [ev_v11]) (by rw [ev_v6])).mp eb; rw [ev_v1] at hhr
    have hfvr := (eval_setUnionAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A env16).mp eu; rw [ev_v0, ev_v10, ev_v5, ← finsetToZFSet_union] at hfvr
    have hee := (eval_hasSynConstAt_any hωδ 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 15) hT) A env16).mp ee
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l15 hT, evalVar_b0_eq, hcr, hnr, hLr, hhr, hfvr] at hee
    simpa [origFormulaCode, toTokens, symCode, symTuple, hasTheta, freeVars, xs, ys, syntaxEntry] using hee
  · -- rel
    intro i args hargs
    let xs := (toTokensTermList args).map symCode
    have w_fin := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have w_l1 := hasSynListAt_ws (d := d + 8) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hT)
    have w_p := natPairTag2At_ws 2 (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_t := tokFuncRelAt_ws 9 6 (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 2 0 (d := d + 11) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 10) hT)
    have w_ex := ws_exN (n := 3) (ws_c w_p (ws_c w_t w_e2))
    have w_all6 := ws_allN (n := 6) (impF_wellScoped w_l1 w_ex)
    have s1 := (eval_allF_iff_any (impF_wellScoped w_fin w_all6) A envT).mp c10 (mk i)
    have s2 := (eval_impF_iff_any w_fin w_all6 A _).mp s1
      ((eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A _).mpr ⟨i, by rw [ev_v0]⟩)
    have s3 := (eval_allN6_any (impF_wellScoped w_l1 w_ex) A _).mp s2
      (mk (origTermListCode args)) (mk xs.length) (mkS xs) (mk (if hasThetaTermList args then 1 else 0)) (mkF (freeVarsTermList args)) (mk args.len)
    let env8 := pushEnv (mk args.len) (pushEnv (mkF (freeVarsTermList args)) (pushEnv (mk (if hasThetaTermList args then 1 else 0)) (pushEnv (mkS xs) (pushEnv (mk xs.length) (pushEnv (mk (origTermListCode args)) (pushEnv (mk i) envT))))))
    have s4 := (eval_impF_iff_any w_l1 w_ex A env8).mp s3
      ((eval_hasSynListAt_any hωδ (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hl := ws_varAt (by omega)) (hT := ws_liftBy (n := 7) hT) A env8).mpr
        (by rw [ev_v5, ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l7 hT, evalVar_b0_eq]; exact hargs))
    rcases (eval_exN3_any (ws_c w_p (ws_c w_t w_e2)) A env8).mp s4 with ⟨cr, nr, Lr, hbd⟩
    let env11 := pushEnv Lr (pushEnv nr (pushEnv cr env8))
    rcases (eval_c_any w_p (ws_c w_t w_e2) A env11).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t w_e2 A env11).mp hbd with ⟨et, ee⟩
    have hcr := (eval_natPairTag2At_any hωδ 2 (hx := ws_varAt (by omega)) (hy := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A env11 i (origTermListCode args) (by rw [ev_v9]) (by rw [ev_v8])).mp ep; rw [ev_v2] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokFuncRelAt_any hωδ 9 6 (hi := ws_varAt (by omega)) (har := ws_varAt (by omega)) (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env11 i args.len xs (by rw [ev_v9]) (by rw [ev_v3]) (by rw [ev_v7]) (by rw [ev_v6])).mp et
    rw [ev_v1] at hnr; rw [ev_v0] at hLr
    have hee := (eval_hasSynConstAt_any hωδ 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 10) hT) A env11).mp ee
    rw [ev_v2, ev_v1, ev_v0, ev_v5, ev_v4, ev_l10 hT, evalVar_b0_eq, hcr, hnr, hLr] at hee
    dsimp only [mk, mkF] at hee
    rw [origFormulaCode, toTokens, freeVars, hasTheta]
    simpa [xs, symCode, symTuple, syntaxEntry] using hee
  · -- neg
    intro P hP
    let xs := (toTokens P).map symCode
    have w_e1 := hasSynConstAt_ws 2 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_p := natPairTagAt_ws 3 (d := d + 9) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_t := tokWrap21At_ws 2 0 0 0 4 0 0 0 5 0 0 0 (d := d + 9) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 2 0 (d := d + 9) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_liftBy (n := 8) hT)
    have w_ex := ws_exN (n := 3) (ws_c w_p (ws_c w_t w_e2))
    have s1 := (eval_allN5_any (impF_wellScoped w_e1 w_ex) A envT).mp c11
      (mk (origFormulaCode P)) (mk xs.length) (mkS xs) (mk (if hasTheta P then 1 else 0)) (mkF (freeVars P))
    let env6 := pushEnv (mkF (freeVars P)) (pushEnv (mk (if hasTheta P then 1 else 0)) (pushEnv (mkS xs) (pushEnv (mk xs.length) (pushEnv (mk (origFormulaCode P)) envT))))
    have s2 := (eval_impF_iff_any w_e1 w_ex A env6).mp s1
      ((eval_hasSynConstAt_any hωδ 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A env6).mpr
        (by rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq]; exact hP))
    rcases (eval_exN3_any (ws_c w_p (ws_c w_t w_e2)) A env6).mp s2 with ⟨cr, nr, Lr, hbd⟩
    let env9 := pushEnv Lr (pushEnv nr (pushEnv cr env6))
    rcases (eval_c_any w_p (ws_c w_t w_e2) A env9).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t w_e2 A env9).mp hbd with ⟨et, ee⟩
    have hcr := (eval_natPairTagAt_any hωδ 3 (hx := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A env9 (origFormulaCode P) (by rw [ev_v7])).mp ep; rw [ev_v2] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokWrap21At_any hωδ 2 0 0 0 4 0 0 0 5 0 0 0 (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env9 xs (by rw [ev_v6]) (by rw [ev_v5])).mp et
    rw [ev_v1] at hnr; rw [ev_v0] at hLr
    have hee := (eval_hasSynConstAt_any hωδ 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 8) hT) A env9).mp ee
    rw [ev_v2, ev_v1, ev_v0, ev_v4, ev_v3, ev_l8 hT, evalVar_b0_eq, hcr, hnr, hLr] at hee
    dsimp only [mk, mkF] at hee
    rw [origFormulaCode, toTokens, freeVars, hasTheta]
    simpa [xs, symCode, symTuple, syntaxEntry] using hee
  · -- imp
    intro P Q hP hQ
    let xs := (toTokens P).map symCode
    let ys := (toTokens Q).map symCode
    have w_e1 := hasSynConstAt_ws 2 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_e2 := hasSynConstAt_ws 2 0 (d := d + 11) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 10) hT)
    have w_p := natPairTag2At_ws 4 (d := d + 16) (ws_varAt (k := 14) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 4) (by omega))
    have w_t := tokWrapBinAt_ws 1 0 0 0 (d := d + 16) (ws_varAt (k := 13) (by omega)) (ws_varAt (k := 12) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_b := bitOrAt_wellScoped (d := d + 16) (ws_varAt (k := 11) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega))
    have w_u := setUnionAt_wellScoped (d := d + 16) (ws_varAt (k := 10) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e3 := hasSynConstAt_ws 2 0 (d := d + 16) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 15) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_b (ws_c w_u w_e3)))
    have w_all5 := ws_allN (n := 5) (impF_wellScoped w_e2 (ws_exN (n := 5) w_body))
    have s1 := (eval_allN5_any (impF_wellScoped w_e1 w_all5) A envT).mp c12
      (mk (origFormulaCode P)) (mk xs.length) (mkS xs) (mk (if hasTheta P then 1 else 0)) (mkF (freeVars P))
    let env6 := pushEnv (mkF (freeVars P)) (pushEnv (mk (if hasTheta P then 1 else 0)) (pushEnv (mkS xs) (pushEnv (mk xs.length) (pushEnv (mk (origFormulaCode P)) envT))))
    have s2 := (eval_impF_iff_any w_e1 w_all5 A env6).mp s1
      ((eval_hasSynConstAt_any hωδ 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A env6).mpr
        (by rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq]; exact hP))
    have s3 := (eval_allN5_any (impF_wellScoped w_e2 (ws_exN (n := 5) w_body)) A env6).mp s2
      (mk (origFormulaCode Q)) (mk ys.length) (mkS ys) (mk (if hasTheta Q then 1 else 0)) (mkF (freeVars Q))
    let env11 := pushEnv (mkF (freeVars Q)) (pushEnv (mk (if hasTheta Q then 1 else 0)) (pushEnv (mkS ys) (pushEnv (mk ys.length) (pushEnv (mk (origFormulaCode Q)) env6))))
    have s4 := (eval_impF_iff_any w_e2 (ws_exN (n := 5) w_body) A env11).mp s3
      ((eval_hasSynConstAt_any hωδ 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 10) hT) A env11).mpr
        (by rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l10 hT, evalVar_b0_eq]; exact hQ))
    rcases (eval_exN5_any w_body A env11).mp s4 with ⟨cr, nr, Lr, hr, fvr, hbd⟩
    let env16 := pushEnv fvr (pushEnv hr (pushEnv Lr (pushEnv nr (pushEnv cr env11))))
    rcases (eval_c_any w_p (ws_c w_t (ws_c w_b (ws_c w_u w_e3))) A env16).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t (ws_c w_b (ws_c w_u w_e3)) A env16).mp hbd with ⟨et, hbd⟩
    rcases (eval_c_any w_b (ws_c w_u w_e3) A env16).mp hbd with ⟨eb, hbd⟩
    rcases (eval_c_any w_u w_e3 A env16).mp hbd with ⟨eu, ee⟩
    have hcr := (eval_natPairTag2At_any hωδ 4 (hx := ws_varAt (by omega)) (hy := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A env16 (origFormulaCode P) (origFormulaCode Q) (by rw [ev_v14]) (by rw [ev_v9])).mp ep; rw [ev_v4] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokWrapBinAt_any hωδ 1 0 0 0 (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn2 := ws_varAt (by omega)) (hL2 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env16 xs ys (by rw [ev_v13]) (by rw [ev_v12]) (by rw [ev_v8]) (by rw [ev_v7])).mp et
    rw [ev_v3] at hnr; rw [ev_v2] at hLr
    have hhr := (eval_bitOrAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A env16 (hasTheta P) (hasTheta Q) (by rw [ev_v11]) (by rw [ev_v6])).mp eb; rw [ev_v1] at hhr
    have hfvr := (eval_setUnionAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A env16).mp eu; rw [ev_v0, ev_v10, ev_v5, ← finsetToZFSet_union] at hfvr
    have hee := (eval_hasSynConstAt_any hωδ 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 15) hT) A env16).mp ee
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l15 hT, evalVar_b0_eq, hcr, hnr, hLr, hhr, hfvr] at hee
    simpa [origFormulaCode, toTokens, symCode, symTuple, hasTheta, freeVars, xs, ys, syntaxEntry] using hee
  · -- ex
    intro i P hP
    let xs := (toTokens P).map symCode
    have w_fin := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have w_e1 := hasSynConstAt_ws 2 0 (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
    have w_p := natPairTag2At_ws 5 (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 3) (by omega))
    have w_t := tokExAt_ws (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have w_er := setEraseAt_wellScoped (d := d + 11) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 2 0 (d := d + 11) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 10) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_er w_e2))
    have w_all5 := ws_allN (n := 5) (impF_wellScoped w_e1 (ws_exN (n := 4) w_body))
    have s1 := (eval_allF_iff_any (impF_wellScoped w_fin w_all5) A envT).mp c13 (mk i)
    have s2 := (eval_impF_iff_any w_fin w_all5 A _).mp s1
      ((eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A _).mpr ⟨i, by rw [ev_v0]⟩)
    have s3 := (eval_allN5_any (impF_wellScoped w_e1 (ws_exN (n := 4) w_body)) A _).mp s2
      (mk (origFormulaCode P)) (mk xs.length) (mkS xs) (mk (if hasTheta P then 1 else 0)) (mkF (freeVars P))
    let env7 := pushEnv (mkF (freeVars P)) (pushEnv (mk (if hasTheta P then 1 else 0)) (pushEnv (mkS xs) (pushEnv (mk xs.length) (pushEnv (mk (origFormulaCode P)) (pushEnv (mk i) envT)))))
    have s4 := (eval_impF_iff_any w_e1 (ws_exN (n := 4) w_body) A env7).mp s3
      ((eval_hasSynConstAt_any hωδ 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 6) hT) A env7).mpr
        (by rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l6 hT, evalVar_b0_eq]; exact hP))
    rcases (eval_exN4_any w_body A env7).mp s4 with ⟨cr, nr, Lr, fvr, hbd⟩
    let env11 := pushEnv fvr (pushEnv Lr (pushEnv nr (pushEnv cr env7)))
    rcases (eval_c_any w_p (ws_c w_t (ws_c w_er w_e2)) A env11).mp hbd with ⟨ep, hbd⟩
    rcases (eval_c_any w_t (ws_c w_er w_e2) A env11).mp hbd with ⟨et, hbd⟩
    rcases (eval_c_any w_er w_e2 A env11).mp hbd with ⟨eer, ee⟩
    have hcr := (eval_natPairTag2At_any hωδ 5 (hx := ws_varAt (by omega)) (hy := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A env11 i (origFormulaCode P) (by rw [ev_v9]) (by rw [ev_v8])).mp ep; rw [ev_v3] at hcr
    have ⟨hnr, hLr⟩ := (eval_tokExAt_any hωδ (hi := ws_varAt (by omega)) (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A env11 i xs (by rw [ev_v9]) (by rw [ev_v7]) (by rw [ev_v6])).mp et
    rw [ev_v2] at hnr; rw [ev_v1] at hLr
    have hfvr := (eval_setEraseAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A env11).mp eer; rw [ev_v0, ev_v4, ev_v9, ← finsetToZFSet_erase] at hfvr
    have hee := (eval_hasSynConstAt_any hωδ 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 10) hT) A env11).mp ee
    rw [ev_v3, ev_v2, ev_v1, ev_v5, ev_v0, ev_l10 hT, evalVar_b0_eq, hcr, hnr, hLr, hfvr] at hee
    dsimp only [mk, mkF] at hee
    rw [origFormulaCode, toTokens, freeVars, hasTheta]
    simpa [xs, symCode, symTuple, syntaxEntry] using hee

private theorem origSyntaxTable_eval_closed {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ)
    {d : ℕ} (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (origSyntaxClosedAt (.b .z)) (origSyntaxClosedAt_wellScoped (ws_b0 d)) A
      (pushEnv ⟨origSyntaxTable, origSyntaxTable_mem_ambient hωδ⟩ env) := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  have hT := ws_b0 d
  let Tr : RankModel δ := ⟨origSyntaxTable, origSyntaxTable_mem_ambient hωδ⟩
  let envT := pushEnv Tr env
  let mk (k : ℕ) : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hωle k⟩
  let mkS (xs : List ℕ) : RankModel δ := ⟨listToSeqGraph xs, listToSeqGraph_mem_ambient hωle xs⟩
  let mkF (S : Finset ℕ) : RankModel δ := ⟨finsetToZFSet S, finsetToZFSet_mem_vonNeumann hωle S⟩
  unfold origSyntaxClosedAt
  have hws := origSyntaxClosedAt_wellScoped hT
  unfold origSyntaxClosedAt at hws
  have hw1 := ws_c_left hws; have hws := ws_c_right hws
  have hw2 := ws_c_left hws; have hws := ws_c_right hws
  have hw3 := ws_c_left hws; have hws := ws_c_right hws
  have hw4 := ws_c_left hws; have hws := ws_c_right hws
  have hw5 := ws_c_left hws; have hws := ws_c_right hws
  have hw6 := ws_c_left hws; have hws := ws_c_right hws
  have hw7 := ws_c_left hws; have hws := ws_c_right hws
  have hw8 := ws_c_left hws; have hws := ws_c_right hws
  have hw9 := ws_c_left hws; have hws := ws_c_right hws
  have hw10 := ws_c_left hws; have hws := ws_c_right hws
  have hw11 := ws_c_left hws; have hws := ws_c_right hws
  have hw12 := ws_c_left hws; have hw13 := ws_c_right hws
  refine (eval_c_any hw1 (ws_c hw2 (ws_c hw3 (ws_c hw4 (ws_c hw5 (ws_c hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13))))))))))) A envT).mpr ⟨?_,
    (eval_c_any hw2 (ws_c hw3 (ws_c hw4 (ws_c hw5 (ws_c hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13)))))))))) A envT).mpr ⟨?_,
    (eval_c_any hw3 (ws_c hw4 (ws_c hw5 (ws_c hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13))))))))) A envT).mpr ⟨?_,
    (eval_c_any hw4 (ws_c hw5 (ws_c hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13)))))))) A envT).mpr ⟨?_,
    (eval_c_any hw5 (ws_c hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13))))))) A envT).mpr ⟨?_,
    (eval_c_any hw6 (ws_c hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13)))))) A envT).mpr ⟨?_,
    (eval_c_any hw7 (ws_c hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13))))) A envT).mpr ⟨?_,
    (eval_c_any hw8 (ws_c hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13)))) A envT).mpr ⟨?_,
    (eval_c_any hw9 (ws_c hw10 (ws_c hw11 (ws_c hw12 hw13))) A envT).mpr ⟨?_,
    (eval_c_any hw10 (ws_c hw11 (ws_c hw12 hw13)) A envT).mpr ⟨?_,
    (eval_c_any hw11 (ws_c hw12 hw13) A envT).mpr ⟨?_,
    (eval_c_any hw12 hw13 A envT).mpr ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · -- var
    unfold synClause_var at hw1 ⊢
    have w_fin := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have w_p := natPairTagAt_ws 0 (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega))
    have w_t := tokSym1VarAt_ws 7 1 (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_z := zeroAt_wellScoped (d := d + 7) (ws_varAt (k := 1) (by omega))
    have w_s := setSingleAt_wellScoped (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e := hasSynConstAt_ws 0 0 (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_z (ws_c w_s w_e)))
    rw [eval_allF_iff_any (impF_wellScoped w_fin (ws_exN (n := 5) w_body)) A envT]; intro ir
    rw [eval_impF_iff_any w_fin (ws_exN (n := 5) w_body) A _]; intro hfin
    rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A _).mp hfin with ⟨i, hi⟩
    rw [ev_v0] at hi
    let xs := (toTokensTerm (.var i)).map symCode
    rw [eval_exN5_any w_body A _]
    refine ⟨mk (origTermCode (.var i)), mk xs.length, mkS xs, mk 0, mkF {i}, ?_⟩
    refine (eval_c_any w_p (ws_c w_t (ws_c w_z (ws_c w_s w_e))) A _).mpr ⟨(eval_natPairTagAt_any hωle 0 (hx := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A _ i (by rw [ev_v5, hi])).mpr (by rw [ev_v4]; rfl), ?_⟩
    refine (eval_c_any w_t (ws_c w_z (ws_c w_s w_e)) A _).mpr ⟨(eval_tokSym1VarAt_any hωle 7 1 (hi := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ i (by rw [ev_v5, hi])).mpr ⟨by rw [ev_v3]; rfl, by rw [ev_v2]; rfl⟩, ?_⟩
    refine (eval_c_any w_z (ws_c w_s w_e) A _).mpr ⟨(eval_zeroAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v1]; exact vnNat_zero), ?_⟩
    refine (eval_c_any w_s w_e A _).mpr ⟨(eval_setSingleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr (by rw [ev_v0, ev_v5, hi]; exact finsetToZFSet_singleton i),
      (eval_hasSynConstAt_any hωle 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 6) hT) A _).mpr (by
        rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l6 hT, evalVar_b0_eq]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inl ⟨rfl, .var i, rfl, rfl, rfl, rfl, rfl, rfl⟩))⟩
  · -- const
    unfold synClause_const at hw2 ⊢
    have w_fin := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have w_p := natPairTagAt_ws 1 (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega))
    have w_t := tokSym1VarAt_ws 6 0 (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_z := zeroAt_wellScoped (d := d + 7) (ws_varAt (k := 1) (by omega))
    have w_s := setEmptyAt_wellScoped (d := d + 7) (ws_varAt (k := 0) (by omega))
    have w_e := hasSynConstAt_ws 0 0 (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_z (ws_c w_s w_e)))
    rw [eval_allF_iff_any (impF_wellScoped w_fin (ws_exN (n := 5) w_body)) A envT]; intro ir
    rw [eval_impF_iff_any w_fin (ws_exN (n := 5) w_body) A _]; intro hfin
    rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A _).mp hfin with ⟨i, hi⟩
    rw [ev_v0] at hi
    let xs := (toTokensTerm (.const i)).map symCode
    rw [eval_exN5_any w_body A _]
    refine ⟨mk (origTermCode (.const i)), mk xs.length, mkS xs, mk 0, mkF ∅, ?_⟩
    refine (eval_c_any w_p (ws_c w_t (ws_c w_z (ws_c w_s w_e))) A _).mpr ⟨(eval_natPairTagAt_any hωle 1 (hx := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A _ i (by rw [ev_v5, hi])).mpr (by rw [ev_v4]; rfl), ?_⟩
    refine (eval_c_any w_t (ws_c w_z (ws_c w_s w_e)) A _).mpr ⟨(eval_tokSym1VarAt_any hωle 6 0 (hi := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ i (by rw [ev_v5, hi])).mpr ⟨by rw [ev_v3]; rfl, by rw [ev_v2]; rfl⟩, ?_⟩
    refine (eval_c_any w_z (ws_c w_s w_e) A _).mpr ⟨(eval_zeroAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v1]; exact vnNat_zero), ?_⟩
    refine (eval_c_any w_s w_e A _).mpr ⟨(eval_setEmptyAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v0]),
      (eval_hasSynConstAt_any hωle 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 6) hT) A _).mpr (by
        rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l6 hT, evalVar_b0_eq]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inl ⟨rfl, .const i, rfl, rfl, rfl, rfl, rfl, rfl⟩))⟩
  · -- univ
    unfold synClause_univ at hw3 ⊢
    have w_e1 := hasSynConstAt_ws 0 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_p := natPairTagAt_ws 2 (d := d + 9) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_t := tokWrap21At_ws 8 2 0 1 4 0 0 0 5 0 0 0 (d := d + 9) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 0 0 (d := d + 9) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_liftBy (n := 8) hT)
    have w_body := ws_c w_p (ws_c w_t w_e2)
    rw [eval_allN5_any (impF_wellScoped w_e1 (ws_exN (n := 3) w_body)) A envT]; intro tc n1 L1 h1 fv1
    rw [eval_impF_iff_any w_e1 (ws_exN (n := 3) w_body) A _]; intro he1
    have he1' := (eval_hasSynConstAt_any hωle 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A _).mp he1
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq] at he1'
    rcases raw_mem_origSyntaxTable_k0 he1' with ⟨t, htc, hn1, hL1, hh1, hfv1⟩
    let xs := (toTokensTerm t).map symCode
    let ys := (toTokensTerm (.univ t)).map symCode
    rw [eval_exN3_any w_body A _]
    refine ⟨mk (origTermCode (.univ t)), mk ys.length, mkS ys, ?_⟩
    refine (eval_c_any w_p (ws_c w_t w_e2) A _).mpr ⟨(eval_natPairTagAt_any hωle 2 (hx := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A _ (origTermCode t) (by rw [ev_v7, htc])).mpr (by rw [ev_v2]; rfl), ?_⟩
    refine (eval_c_any w_t w_e2 A _).mpr ⟨(eval_tokWrap21At_any hωle 8 2 0 1 4 0 0 0 5 0 0 0 (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ xs (by rw [ev_v6, hn1]) (by rw [ev_v5, hL1])).mpr
      ⟨by rw [ev_v1]; dsimp only [mk]; simp [ys, xs, toTokensTerm, symCode, symTuple],
       by rw [ev_v0]; dsimp only [mkS]; simp [ys, xs, toTokensTerm, symCode, symTuple]⟩,
      (eval_hasSynConstAt_any hωle 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 8) hT) A _).mpr (by
        rw [ev_v2, ev_v1, ev_v0, ev_v4, ev_v3, ev_l8 hT, evalVar_b0_eq, hh1, hfv1]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inl ⟨rfl, .univ t, rfl, rfl, rfl, rfl, rfl, rfl⟩))⟩
  · -- theta
    unfold synClause_theta at hw4 ⊢
    have w_e1 := hasSynConstAt_ws 0 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_p := natPairTagAt_ws 3 (d := d + 10) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 3) (by omega))
    have w_t := tokWrap21At_ws 8 3 0 1 4 0 0 0 5 0 0 0 (d := d + 10) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have w_o := oneAt_wellScoped (d := d + 10) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 0 0 (d := d + 10) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 9) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_o w_e2))
    rw [eval_allN5_any (impF_wellScoped w_e1 (ws_exN (n := 4) w_body)) A envT]; intro tc n1 L1 h1 fv1
    rw [eval_impF_iff_any w_e1 (ws_exN (n := 4) w_body) A _]; intro he1
    have he1' := (eval_hasSynConstAt_any hωle 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A _).mp he1
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq] at he1'
    rcases raw_mem_origSyntaxTable_k0 he1' with ⟨t, htc, hn1, hL1, _, hfv1⟩
    let xs := (toTokensTerm t).map symCode
    let ys := (toTokensTerm (.theta t)).map symCode
    rw [eval_exN4_any w_body A _]
    refine ⟨mk (origTermCode (.theta t)), mk ys.length, mkS ys, mk 1, ?_⟩
    refine (eval_c_any w_p (ws_c w_t (ws_c w_o w_e2)) A _).mpr ⟨(eval_natPairTagAt_any hωle 3 (hx := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A _ (origTermCode t) (by rw [ev_v8, htc])).mpr (by rw [ev_v3]; rfl), ?_⟩
    refine (eval_c_any w_t (ws_c w_o w_e2) A _).mpr ⟨(eval_tokWrap21At_any hωle 8 3 0 1 4 0 0 0 5 0 0 0 (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ xs (by rw [ev_v7, hn1]) (by rw [ev_v6, hL1])).mpr
      ⟨by rw [ev_v2]; dsimp only [mk]; simp [ys, xs, toTokensTerm, symCode, symTuple],
       by rw [ev_v1]; dsimp only [mkS]; simp [ys, xs, toTokensTerm, symCode, symTuple]⟩, ?_⟩
    refine (eval_c_any w_o w_e2 A _).mpr ⟨(eval_oneAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v0]; exact vnNat_one_eq_singleton),
      (eval_hasSynConstAt_any hωle 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 9) hT) A _).mpr (by
        rw [ev_v3, ev_v2, ev_v1, ev_v0, ev_v4, ev_l9 hT, evalVar_b0_eq, hfv1]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inl ⟨rfl, .theta t, rfl, rfl, rfl, rfl, rfl, rfl⟩))⟩
  · -- func
    unfold synClause_func at hw5 ⊢
    have w_fin := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have w_l1 := hasSynListAt_ws (d := d + 8) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hT)
    have w_p := natPairTag2At_ws 4 (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_t := tokFuncRelAt_ws 8 4 (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 0 0 (d := d + 11) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 10) hT)
    have w_body := ws_c w_p (ws_c w_t w_e2)
    have w_all6 := ws_allN (n := 6) (impF_wellScoped w_l1 (ws_exN (n := 3) w_body))
    rw [eval_allF_iff_any (impF_wellScoped w_fin w_all6) A envT]; intro ir
    rw [eval_impF_iff_any w_fin w_all6 A _]; intro hfin
    rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A _).mp hfin with ⟨i, hi⟩
    rw [ev_v0] at hi
    rw [eval_allN6_any (impF_wellScoped w_l1 (ws_exN (n := 3) w_body)) A _]; intro ac n1 L1 h1 fv1 ar
    rw [eval_impF_iff_any w_l1 (ws_exN (n := 3) w_body) A _]; intro hl1
    have hl1' := (eval_hasSynListAt_any hωle (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hl := ws_varAt (by omega)) (hT := ws_liftBy (n := 7) hT) A _).mp hl1
    rw [ev_v5, ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l7 hT, evalVar_b0_eq] at hl1'
    rcases raw_mem_origSyntaxTable_k1 hl1' with ⟨args, hac, hn1, hL1, hh1, hfv1, har⟩
    let xs := (toTokensTermList args).map symCode
    let ys := (toTokensTerm (.func i args)).map symCode
    rw [eval_exN3_any w_body A _]
    refine ⟨mk (origTermCode (.func i args)), mk ys.length, mkS ys, ?_⟩
    refine (eval_c_any w_p (ws_c w_t w_e2) A _).mpr ⟨(eval_natPairTag2At_any hωle 4 (hx := ws_varAt (by omega)) (hy := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A _ i (origTermListCode args) (by rw [ev_v9, hi]) (by rw [ev_v8, hac])).mpr (by rw [ev_v2]; rfl), ?_⟩
    refine (eval_c_any w_t w_e2 A _).mpr ⟨(eval_tokFuncRelAt_any hωle 8 4 (hi := ws_varAt (by omega)) (har := ws_varAt (by omega)) (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ i args.len xs (by rw [ev_v9, hi]) (by rw [ev_v3, har]) (by rw [ev_v7, hn1]) (by rw [ev_v6, hL1])).mpr
      ⟨by rw [ev_v1]; dsimp only [mk]; simp [ys, xs, toTokensTerm, symCode, symTuple],
       by rw [ev_v0]; dsimp only [mkS]; simp [ys, xs, toTokensTerm, symCode, symTuple]⟩,
      (eval_hasSynConstAt_any hωle 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 10) hT) A _).mpr (by
        rw [ev_v2, ev_v1, ev_v0, ev_v5, ev_v4, ev_l10 hT, evalVar_b0_eq, hh1, hfv1]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inl ⟨rfl, .func i args, rfl, rfl, rfl, rfl, rfl, rfl⟩))⟩
  · -- nil
    unfold synClause_nil at hw6 ⊢
    have w1 := zeroAt_wellScoped (d := d + 7) (ws_varAt (k := 5) (by omega))
    have w2 := seqEmptyAt_wellScoped (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
    have w3 := zeroAt_wellScoped (d := d + 7) (ws_varAt (k := 2) (by omega))
    have w4 := setEmptyAt_wellScoped (d := d + 7) (ws_varAt (k := 1) (by omega))
    have w5 := zeroAt_wellScoped (d := d + 7) (ws_varAt (k := 0) (by omega))
    have w6 := hasSynListAt_ws (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
    rw [eval_exN6_any (ws_c w1 (ws_c w2 (ws_c w3 (ws_c w4 (ws_c w5 w6))))) A envT]
    refine ⟨mk 0, mk 0, mkS [], mk 0, mkF ∅, mk 0, ?_⟩
    refine (eval_c_any w1 (ws_c w2 (ws_c w3 (ws_c w4 (ws_c w5 w6)))) A _).mpr ⟨(eval_zeroAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v5]; exact vnNat_zero), ?_⟩
    refine (eval_c_any w2 (ws_c w3 (ws_c w4 (ws_c w5 w6))) A _).mpr ⟨(eval_seqEmptyAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr ⟨by rw [ev_v4], by rw [ev_v3]⟩, ?_⟩
    refine (eval_c_any w3 (ws_c w4 (ws_c w5 w6)) A _).mpr ⟨(eval_zeroAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v2]; exact vnNat_zero), ?_⟩
    refine (eval_c_any w4 (ws_c w5 w6) A _).mpr ⟨(eval_setEmptyAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v1]), ?_⟩
    refine (eval_c_any w5 w6 A _).mpr ⟨(eval_zeroAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v0]; exact vnNat_zero),
      (eval_hasSynListAt_any hωle (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hl := ws_varAt (by omega)) (hT := ws_liftBy (n := 6) hT) A _).mpr (by
        rw [ev_v5, ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l6 hT, evalVar_b0_eq]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inr (Or.inl ⟨rfl, .nil, rfl, rfl, rfl, rfl, rfl, rfl⟩)))⟩
  · -- cons
    unfold synClause_cons at hw7 ⊢
    have w_e1 := hasSynConstAt_ws 0 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_l1 := hasSynListAt_ws (d := d + 12) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 11) hT)
    have w_p := preCNFAddCodeAt_wellScoped (d := d + 18) (ws_varAt (k := 16) (by omega)) (ws_varAt (k := 11) (by omega)) (ws_varAt (k := 5) (by omega))
    have w_t := tokConsListAt_ws (d := d + 18) (ws_varAt (k := 15) (by omega)) (ws_varAt (k := 14) (by omega)) (ws_varAt (k := 10) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
    have w_b := bitOrAt_wellScoped (d := d + 18) (ws_varAt (k := 13) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_u := setUnionAt_wellScoped (d := d + 18) (ws_varAt (k := 12) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 1) (by omega))
    have w_s := succAt_wellScoped (d := d + 18) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_l2 := hasSynListAt_ws (d := d + 18) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 17) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_b (ws_c w_u (ws_c w_s w_l2))))
    have w_all6 := ws_allN (n := 6) (impF_wellScoped w_l1 (ws_exN (n := 6) w_body))
    rw [eval_allN5_any (impF_wellScoped w_e1 w_all6) A envT]; intro tc n1 L1 h1 fv1
    rw [eval_impF_iff_any w_e1 w_all6 A _]; intro he1
    have he1' := (eval_hasSynConstAt_any hωle 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A _).mp he1
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq] at he1'
    rcases raw_mem_origSyntaxTable_k0 he1' with ⟨t, htc, hn1, hL1, hh1, hfv1⟩
    rw [eval_allN6_any (impF_wellScoped w_l1 (ws_exN (n := 6) w_body)) A _]; intro tsc n2 L2 h2 fv2 l2
    rw [eval_impF_iff_any w_l1 (ws_exN (n := 6) w_body) A _]; intro hl1
    have hl1' := (eval_hasSynListAt_any hωle (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hl := ws_varAt (by omega)) (hT := ws_liftBy (n := 11) hT) A _).mp hl1
    rw [ev_v5, ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l11 hT, evalVar_b0_eq] at hl1'
    rcases raw_mem_origSyntaxTable_k1 hl1' with ⟨ts, htsc, hn2, hL2, hh2, hfv2, hl2⟩
    let xs := (toTokensTerm t).map symCode
    let ys := (toTokensTermList ts).map symCode
    let zs := (toTokensTermList (.cons t ts)).map symCode
    rw [eval_exN6_any w_body A _]
    refine ⟨mk (origTermListCode (.cons t ts)), mk zs.length, mkS zs,
      mk (if hasThetaTermList (.cons t ts) then 1 else 0),
      mkF (freeVarsTermList (.cons t ts)), mk (OrigTermList.cons t ts).len, ?_⟩
    refine (eval_c_any w_p (ws_c w_t (ws_c w_b (ws_c w_u (ws_c w_s w_l2)))) A _).mpr ⟨(eval_preCNFAddCodeAt_any hωle
      (ws_varAt (d := d + 18) (k := 16) (by omega))
      (ws_varAt (d := d + 18) (k := 11) (by omega))
      (ws_varAt (d := d + 18) (k := 5) (by omega))
      A _ (by rw [ev_v16, htc]) (by rw [ev_v11, htsc])).mpr (by rw [ev_v5]; rfl), ?_⟩
    refine (eval_c_any w_t (ws_c w_b (ws_c w_u (ws_c w_s w_l2))) A _).mpr ⟨(eval_tokConsListAt_any hωle (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn2 := ws_varAt (by omega)) (hL2 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ xs ys (by rw [ev_v15, hn1]) (by rw [ev_v14, hL1]) (by rw [ev_v10, hn2]) (by rw [ev_v9, hL2])).mpr
      ⟨by rw [ev_v4]; dsimp only [mk]; simp [zs, xs, ys, toTokensTermList, symCode, symTuple],
       by rw [ev_v3]; dsimp only [mkS]; simp [zs, xs, ys, toTokensTermList, symCode, symTuple]⟩, ?_⟩
    refine (eval_c_any w_b (ws_c w_u (ws_c w_s w_l2)) A _).mpr ⟨(eval_bitOrAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A _ (hasThetaTerm t) (hasThetaTermList ts) (by rw [ev_v13, hh1]) (by rw [ev_v8, hh2])).mpr (by rw [ev_v2]; rfl), ?_⟩
    refine (eval_c_any w_u (ws_c w_s w_l2) A _).mpr ⟨(eval_setUnionAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr (by rw [ev_v1, ev_v12, ev_v7, hfv1, hfv2]; exact finsetToZFSet_union _ _), ?_⟩
    refine (eval_c_any w_s w_l2 A _).mpr ⟨(eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr (by rw [ev_v0, ev_v6, hl2]; exact vnNat_succ_eq_insert ts.len),
      (eval_hasSynListAt_any hωle (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hl := ws_varAt (by omega)) (hT := ws_liftBy (n := 17) hT) A _).mpr (by
        rw [ev_v5, ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l17 hT, evalVar_b0_eq]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inr (Or.inl ⟨rfl, .cons t ts, rfl, rfl, rfl, rfl, rfl, rfl⟩)))⟩
  · -- bot
    unfold synClause_bot at hw8 ⊢
    have w1 := zeroAt_wellScoped (d := d + 6) (ws_varAt (k := 4) (by omega))
    have w2 := tokSymAt_ws 0 0 0 0 (d := d + 6) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have w3 := zeroAt_wellScoped (d := d + 6) (ws_varAt (k := 1) (by omega))
    have w4 := setEmptyAt_wellScoped (d := d + 6) (ws_varAt (k := 0) (by omega))
    have w5 := hasSynConstAt_ws 2 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    let xs := (toTokens .bot).map symCode
    rw [eval_exN5_any (ws_c w1 (ws_c w2 (ws_c w3 (ws_c w4 w5)))) A envT]
    refine ⟨mk 0, mk xs.length, mkS xs, mk 0, mkF ∅, ?_⟩
    refine (eval_c_any w1 (ws_c w2 (ws_c w3 (ws_c w4 w5))) A _).mpr ⟨(eval_zeroAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v4]; exact vnNat_zero), ?_⟩
    refine (eval_c_any w2 (ws_c w3 (ws_c w4 w5)) A _).mpr ⟨(eval_tokSymAt_any hωle 0 0 0 0 (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _).mpr ⟨by rw [ev_v3]; rfl, by rw [ev_v2]; rfl⟩, ?_⟩
    refine (eval_c_any w3 (ws_c w4 w5) A _).mpr ⟨(eval_zeroAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v1]; exact vnNat_zero), ?_⟩
    refine (eval_c_any w4 w5 A _).mpr ⟨(eval_setEmptyAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v0]),
      (eval_hasSynConstAt_any hωle 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A _).mpr (by
        rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inr (Or.inr ⟨rfl, .bot, rfl, rfl, rfl, rfl, rfl, rfl⟩)))⟩
  · -- mem
    unfold synClause_mem at hw9 ⊢
    have w_e1 := hasSynConstAt_ws 0 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_e2 := hasSynConstAt_ws 0 0 (d := d + 11) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 10) hT)
    have w_p := natPairTag2At_ws 1 (d := d + 16) (ws_varAt (k := 14) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 4) (by omega))
    have w_t := tokInfixBinAt_ws 9 5 0 2 (d := d + 16) (ws_varAt (k := 13) (by omega)) (ws_varAt (k := 12) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_b := bitOrAt_wellScoped (d := d + 16) (ws_varAt (k := 11) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega))
    have w_u := setUnionAt_wellScoped (d := d + 16) (ws_varAt (k := 10) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e3 := hasSynConstAt_ws 2 0 (d := d + 16) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 15) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_b (ws_c w_u w_e3)))
    have w_all5 := ws_allN (n := 5) (impF_wellScoped w_e2 (ws_exN (n := 5) w_body))
    rw [eval_allN5_any (impF_wellScoped w_e1 w_all5) A envT]; intro tc1 n1 L1 h1 fv1
    rw [eval_impF_iff_any w_e1 w_all5 A _]; intro he1
    have he1' := (eval_hasSynConstAt_any hωle 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A _).mp he1
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq] at he1'
    rcases raw_mem_origSyntaxTable_k0 he1' with ⟨t1, htc1, hn1, hL1, hh1, hfv1⟩
    rw [eval_allN5_any (impF_wellScoped w_e2 (ws_exN (n := 5) w_body)) A _]; intro tc2 n2 L2 h2 fv2
    rw [eval_impF_iff_any w_e2 (ws_exN (n := 5) w_body) A _]; intro he2
    have he2' := (eval_hasSynConstAt_any hωle 0 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 10) hT) A _).mp he2
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l10 hT, evalVar_b0_eq] at he2'
    rcases raw_mem_origSyntaxTable_k0 he2' with ⟨t2, htc2, hn2, hL2, hh2, hfv2⟩
    let xs := (toTokensTerm t1).map symCode
    let ys := (toTokensTerm t2).map symCode
    let zs := (toTokens (.mem t1 t2)).map symCode
    rw [eval_exN5_any w_body A _]
    refine ⟨mk (origFormulaCode (.mem t1 t2)), mk zs.length, mkS zs,
      mk (if hasTheta (.mem t1 t2) then 1 else 0), mkF (freeVars (.mem t1 t2)), ?_⟩
    refine (eval_c_any w_p (ws_c w_t (ws_c w_b (ws_c w_u w_e3))) A _).mpr ⟨(eval_natPairTag2At_any hωle 1 (hx := ws_varAt (by omega)) (hy := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A _ (origTermCode t1) (origTermCode t2) (by rw [ev_v14, htc1]) (by rw [ev_v9, htc2])).mpr (by rw [ev_v4]; rfl), ?_⟩
    refine (eval_c_any w_t (ws_c w_b (ws_c w_u w_e3)) A _).mpr ⟨(eval_tokInfixBinAt_any hωle 9 5 0 2 (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn2 := ws_varAt (by omega)) (hL2 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ xs ys (by rw [ev_v13, hn1]) (by rw [ev_v12, hL1]) (by rw [ev_v8, hn2]) (by rw [ev_v7, hL2])).mpr
      ⟨by rw [ev_v3]; dsimp only [mk]; simp [zs, xs, ys, toTokens, symCode, symTuple],
       by rw [ev_v2]; dsimp only [mkS]; simp [zs, xs, ys, toTokens, symCode, symTuple]⟩, ?_⟩
    refine (eval_c_any w_b (ws_c w_u w_e3) A _).mpr ⟨(eval_bitOrAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A _ (hasThetaTerm t1) (hasThetaTerm t2) (by rw [ev_v11, hh1]) (by rw [ev_v6, hh2])).mpr (by rw [ev_v1]; rfl), ?_⟩
    refine (eval_c_any w_u w_e3 A _).mpr ⟨(eval_setUnionAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr (by rw [ev_v0, ev_v10, ev_v5, hfv1, hfv2]; exact finsetToZFSet_union _ _),
      (eval_hasSynConstAt_any hωle 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 15) hT) A _).mpr (by
        rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l15 hT, evalVar_b0_eq]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inr (Or.inr ⟨rfl, .mem t1 t2, rfl, rfl, rfl, rfl, rfl, rfl⟩)))⟩
  · -- rel
    unfold synClause_rel at hw10 ⊢
    have w_fin := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have w_l1 := hasSynListAt_ws (d := d + 8) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hT)
    have w_p := natPairTag2At_ws 2 (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_t := tokFuncRelAt_ws 9 6 (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 2 0 (d := d + 11) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 10) hT)
    have w_body := ws_c w_p (ws_c w_t w_e2)
    have w_all6 := ws_allN (n := 6) (impF_wellScoped w_l1 (ws_exN (n := 3) w_body))
    rw [eval_allF_iff_any (impF_wellScoped w_fin w_all6) A envT]; intro ir
    rw [eval_impF_iff_any w_fin w_all6 A _]; intro hfin
    rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A _).mp hfin with ⟨i, hi⟩
    rw [ev_v0] at hi
    rw [eval_allN6_any (impF_wellScoped w_l1 (ws_exN (n := 3) w_body)) A _]; intro ac n1 L1 h1 fv1 ar
    rw [eval_impF_iff_any w_l1 (ws_exN (n := 3) w_body) A _]; intro hl1
    have hl1' := (eval_hasSynListAt_any hωle (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hl := ws_varAt (by omega)) (hT := ws_liftBy (n := 7) hT) A _).mp hl1
    rw [ev_v5, ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l7 hT, evalVar_b0_eq] at hl1'
    rcases raw_mem_origSyntaxTable_k1 hl1' with ⟨args, hac, hn1, hL1, hh1, hfv1, har⟩
    let xs := (toTokensTermList args).map symCode
    let ys := (toTokens (.rel i args)).map symCode
    rw [eval_exN3_any w_body A _]
    refine ⟨mk (origFormulaCode (.rel i args)), mk ys.length, mkS ys, ?_⟩
    refine (eval_c_any w_p (ws_c w_t w_e2) A _).mpr ⟨(eval_natPairTag2At_any hωle 2 (hx := ws_varAt (by omega)) (hy := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A _ i (origTermListCode args) (by rw [ev_v9, hi]) (by rw [ev_v8, hac])).mpr (by rw [ev_v2]; rfl), ?_⟩
    refine (eval_c_any w_t w_e2 A _).mpr ⟨(eval_tokFuncRelAt_any hωle 9 6 (hi := ws_varAt (by omega)) (har := ws_varAt (by omega)) (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ i args.len xs (by rw [ev_v9, hi]) (by rw [ev_v3, har]) (by rw [ev_v7, hn1]) (by rw [ev_v6, hL1])).mpr
      ⟨by rw [ev_v1]; dsimp only [mk]; simp [ys, xs, toTokens, symCode, symTuple],
       by rw [ev_v0]; dsimp only [mkS]; simp [ys, xs, toTokens, symCode, symTuple]⟩,
      (eval_hasSynConstAt_any hωle 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 10) hT) A _).mpr (by
        rw [ev_v2, ev_v1, ev_v0, ev_v5, ev_v4, ev_l10 hT, evalVar_b0_eq, hh1, hfv1]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inr (Or.inr ⟨rfl, .rel i args, rfl, rfl, rfl, rfl, rfl, rfl⟩)))⟩
  · -- neg
    unfold synClause_neg at hw11 ⊢
    have w_e1 := hasSynConstAt_ws 2 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_p := natPairTagAt_ws 3 (d := d + 9) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_t := tokWrap21At_ws 2 0 0 0 4 0 0 0 5 0 0 0 (d := d + 9) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 2 0 (d := d + 9) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_liftBy (n := 8) hT)
    have w_body := ws_c w_p (ws_c w_t w_e2)
    rw [eval_allN5_any (impF_wellScoped w_e1 (ws_exN (n := 3) w_body)) A envT]; intro pc n1 L1 h1 fv1
    rw [eval_impF_iff_any w_e1 (ws_exN (n := 3) w_body) A _]; intro he1
    have he1' := (eval_hasSynConstAt_any hωle 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A _).mp he1
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq] at he1'
    rcases raw_mem_origSyntaxTable_k2 he1' with ⟨P, hpc, hn1, hL1, hh1, hfv1⟩
    let xs := (toTokens P).map symCode
    let ys := (toTokens (.neg P)).map symCode
    rw [eval_exN3_any w_body A _]
    refine ⟨mk (origFormulaCode (.neg P)), mk ys.length, mkS ys, ?_⟩
    refine (eval_c_any w_p (ws_c w_t w_e2) A _).mpr ⟨(eval_natPairTagAt_any hωle 3 (hx := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A _ (origFormulaCode P) (by rw [ev_v7, hpc])).mpr (by rw [ev_v2]; rfl), ?_⟩
    refine (eval_c_any w_t w_e2 A _).mpr ⟨(eval_tokWrap21At_any hωle 2 0 0 0 4 0 0 0 5 0 0 0 (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ xs (by rw [ev_v6, hn1]) (by rw [ev_v5, hL1])).mpr
      ⟨by rw [ev_v1]; dsimp only [mk]; simp [ys, xs, toTokens, symCode, symTuple],
       by rw [ev_v0]; dsimp only [mkS]; simp [ys, xs, toTokens, symCode, symTuple]⟩,
      (eval_hasSynConstAt_any hωle 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 8) hT) A _).mpr (by
        rw [ev_v2, ev_v1, ev_v0, ev_v4, ev_v3, ev_l8 hT, evalVar_b0_eq, hh1, hfv1]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inr (Or.inr ⟨rfl, .neg P, rfl, rfl, rfl, rfl, rfl, rfl⟩)))⟩
  · -- imp
    unfold synClause_imp at hw12 ⊢
    have w_e1 := hasSynConstAt_ws 2 0 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    have w_e2 := hasSynConstAt_ws 2 0 (d := d + 11) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 10) hT)
    have w_p := natPairTag2At_ws 4 (d := d + 16) (ws_varAt (k := 14) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 4) (by omega))
    have w_t := tokWrapBinAt_ws 1 0 0 0 (d := d + 16) (ws_varAt (k := 13) (by omega)) (ws_varAt (k := 12) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have w_b := bitOrAt_wellScoped (d := d + 16) (ws_varAt (k := 11) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega))
    have w_u := setUnionAt_wellScoped (d := d + 16) (ws_varAt (k := 10) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e3 := hasSynConstAt_ws 2 0 (d := d + 16) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 15) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_b (ws_c w_u w_e3)))
    have w_all5 := ws_allN (n := 5) (impF_wellScoped w_e2 (ws_exN (n := 5) w_body))
    rw [eval_allN5_any (impF_wellScoped w_e1 w_all5) A envT]; intro pc n1 L1 h1 fv1
    rw [eval_impF_iff_any w_e1 w_all5 A _]; intro he1
    have he1' := (eval_hasSynConstAt_any hωle 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 5) hT) A _).mp he1
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l5 hT, evalVar_b0_eq] at he1'
    rcases raw_mem_origSyntaxTable_k2 he1' with ⟨P, hpc, hn1, hL1, hh1, hfv1⟩
    rw [eval_allN5_any (impF_wellScoped w_e2 (ws_exN (n := 5) w_body)) A _]; intro qc n2 L2 h2 fv2
    rw [eval_impF_iff_any w_e2 (ws_exN (n := 5) w_body) A _]; intro he2
    have he2' := (eval_hasSynConstAt_any hωle 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 10) hT) A _).mp he2
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l10 hT, evalVar_b0_eq] at he2'
    rcases raw_mem_origSyntaxTable_k2 he2' with ⟨Q, hqc, hn2, hL2, hh2, hfv2⟩
    let xs := (toTokens P).map symCode
    let ys := (toTokens Q).map symCode
    let zs := (toTokens (.imp P Q)).map symCode
    rw [eval_exN5_any w_body A _]
    refine ⟨mk (origFormulaCode (.imp P Q)), mk zs.length, mkS zs,
      mk (if hasTheta (.imp P Q) then 1 else 0), mkF (freeVars (.imp P Q)), ?_⟩
    refine (eval_c_any w_p (ws_c w_t (ws_c w_b (ws_c w_u w_e3))) A _).mpr ⟨(eval_natPairTag2At_any hωle 4 (hx := ws_varAt (by omega)) (hy := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A _ (origFormulaCode P) (origFormulaCode Q) (by rw [ev_v14, hpc]) (by rw [ev_v9, hqc])).mpr (by rw [ev_v4]; rfl), ?_⟩
    refine (eval_c_any w_t (ws_c w_b (ws_c w_u w_e3)) A _).mpr ⟨(eval_tokWrapBinAt_any hωle 1 0 0 0 (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn2 := ws_varAt (by omega)) (hL2 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ xs ys (by rw [ev_v13, hn1]) (by rw [ev_v12, hL1]) (by rw [ev_v8, hn2]) (by rw [ev_v7, hL2])).mpr
      ⟨by rw [ev_v3]; dsimp only [mk]; simp [zs, xs, ys, toTokens, symCode, symTuple],
       by rw [ev_v2]; dsimp only [mkS]; simp [zs, xs, ys, toTokens, symCode, symTuple]⟩, ?_⟩
    refine (eval_c_any w_b (ws_c w_u w_e3) A _).mpr ⟨(eval_bitOrAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A _ (hasTheta P) (hasTheta Q) (by rw [ev_v11, hh1]) (by rw [ev_v6, hh2])).mpr (by rw [ev_v1]; rfl), ?_⟩
    refine (eval_c_any w_u w_e3 A _).mpr ⟨(eval_setUnionAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr (by rw [ev_v0, ev_v10, ev_v5, hfv1, hfv2]; exact finsetToZFSet_union _ _),
      (eval_hasSynConstAt_any hωle 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 15) hT) A _).mpr (by
        rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l15 hT, evalVar_b0_eq]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inr (Or.inr ⟨rfl, .imp P Q, rfl, rfl, rfl, rfl, rfl, rfl⟩)))⟩
  · -- ex
    unfold synClause_ex at hw13 ⊢
    have w_fin := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have w_e1 := hasSynConstAt_ws 2 0 (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
    have w_p := natPairTag2At_ws 5 (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 3) (by omega))
    have w_t := tokExAt_ws (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 7) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have w_er := setEraseAt_wellScoped (d := d + 11) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 0) (by omega))
    have w_e2 := hasSynConstAt_ws 2 0 (d := d + 11) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 10) hT)
    have w_body := ws_c w_p (ws_c w_t (ws_c w_er w_e2))
    have w_all5 := ws_allN (n := 5) (impF_wellScoped w_e1 (ws_exN (n := 4) w_body))
    rw [eval_allF_iff_any (impF_wellScoped w_fin w_all5) A envT]; intro ir
    rw [eval_impF_iff_any w_fin w_all5 A _]; intro hfin
    rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A _).mp hfin with ⟨i, hi⟩
    rw [ev_v0] at hi
    rw [eval_allN5_any (impF_wellScoped w_e1 (ws_exN (n := 4) w_body)) A _]; intro pc n1 L1 h1 fv1
    rw [eval_impF_iff_any w_e1 (ws_exN (n := 4) w_body) A _]; intro he1
    have he1' := (eval_hasSynConstAt_any hωle 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 6) hT) A _).mp he1
    rw [ev_v4, ev_v3, ev_v2, ev_v1, ev_v0, ev_l6 hT, evalVar_b0_eq] at he1'
    rcases raw_mem_origSyntaxTable_k2 he1' with ⟨P, hpc, hn1, hL1, hh1, hfv1⟩
    let xs := (toTokens P).map symCode
    let ys := (toTokens (.ex i P)).map symCode
    rw [eval_exN4_any w_body A _]
    refine ⟨mk (origFormulaCode (.ex i P)), mk ys.length, mkS ys, mkF (freeVars (.ex i P)), ?_⟩
    refine (eval_c_any w_p (ws_c w_t (ws_c w_er w_e2)) A _).mpr ⟨(eval_natPairTag2At_any hωle 5 (hx := ws_varAt (by omega)) (hy := ws_varAt (by omega)) (ho := ws_varAt (by omega)) A _ i (origFormulaCode P) (by rw [ev_v9, hi]) (by rw [ev_v8, hpc])).mpr (by rw [ev_v3]; rfl), ?_⟩
    refine (eval_c_any w_t (ws_c w_er w_e2) A _).mpr ⟨(eval_tokExAt_any hωle (hi := ws_varAt (by omega)) (hn1 := ws_varAt (by omega)) (hL1 := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) A _ i xs (by rw [ev_v9, hi]) (by rw [ev_v7, hn1]) (by rw [ev_v6, hL1])).mpr
      ⟨by rw [ev_v2]; dsimp only [mk]; simp [ys, xs, toTokens, symCode, symTuple],
       by rw [ev_v1]; dsimp only [mkS]; simp [ys, xs, toTokens, symCode, symTuple]⟩, ?_⟩
    refine (eval_c_any w_er w_e2 A _).mpr ⟨(eval_setEraseAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr (by rw [ev_v0, ev_v4, ev_v9, hfv1, hi]; exact finsetToZFSet_erase _ _),
      (eval_hasSynConstAt_any hωle 2 0 (hc := ws_varAt (by omega)) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_varAt (by omega)) (hfv := ws_varAt (by omega)) (hT := ws_liftBy (n := 10) hT) A _).mpr (by
        rw [ev_v3, ev_v2, ev_v1, ev_v5, ev_v0, ev_l10 hT, evalVar_b0_eq, hh1]
        exact entry_mem_origSyntaxTable_iff.mpr (Or.inr (Or.inr ⟨rfl, .ex i P, rfl, rfl, rfl, rfl, rfl, rfl⟩)))⟩

private theorem mem_of_origSyntaxClosed {T : ZFSet.{0}} (hT : OrigSyntaxClosed T) :
    (∀ t : OrigTerm, syntaxEntry 0 (origTermCode t) ((toTokensTerm t).map symCode).length
      (listToSeqGraph ((toTokensTerm t).map symCode)) (if hasThetaTerm t then 1 else 0)
      (finsetToZFSet (freeVarsTerm t)) 0 ∈ T) ∧
    (∀ ts : OrigTermList, syntaxEntry 1 (origTermListCode ts) ((toTokensTermList ts).map symCode).length
      (listToSeqGraph ((toTokensTermList ts).map symCode)) (if hasThetaTermList ts then 1 else 0)
      (finsetToZFSet (freeVarsTermList ts)) ts.len ∈ T) := by
  have hterm : ∀ t : OrigTerm, syntaxEntry 0 (origTermCode t) ((toTokensTerm t).map symCode).length
      (listToSeqGraph ((toTokensTerm t).map symCode)) (if hasThetaTerm t then 1 else 0)
      (finsetToZFSet (freeVarsTerm t)) 0 ∈ T :=
    @OrigTerm.rec
      (fun t => syntaxEntry 0 (origTermCode t) ((toTokensTerm t).map symCode).length
        (listToSeqGraph ((toTokensTerm t).map symCode)) (if hasThetaTerm t then 1 else 0)
        (finsetToZFSet (freeVarsTerm t)) 0 ∈ T)
      (fun ts => syntaxEntry 1 (origTermListCode ts) ((toTokensTermList ts).map symCode).length
        (listToSeqGraph ((toTokensTermList ts).map symCode)) (if hasThetaTermList ts then 1 else 0)
        (finsetToZFSet (freeVarsTermList ts)) ts.len ∈ T)
      (fun i => hT.1 i)
      (fun i => hT.2.1 i)
      (fun t ht => hT.2.2.1 t ht)
      (fun t ht => hT.2.2.2.1 t ht)
      (fun i args hargs => hT.2.2.2.2.1 i args hargs)
      hT.2.2.2.2.2.1
      (fun t ts ht hts => hT.2.2.2.2.2.2.1 t ts ht hts)
  have hlist : ∀ ts : OrigTermList, syntaxEntry 1 (origTermListCode ts) ((toTokensTermList ts).map symCode).length
      (listToSeqGraph ((toTokensTermList ts).map symCode)) (if hasThetaTermList ts then 1 else 0)
      (finsetToZFSet (freeVarsTermList ts)) ts.len ∈ T :=
    @OrigTermList.rec
      (fun t => syntaxEntry 0 (origTermCode t) ((toTokensTerm t).map symCode).length
        (listToSeqGraph ((toTokensTerm t).map symCode)) (if hasThetaTerm t then 1 else 0)
        (finsetToZFSet (freeVarsTerm t)) 0 ∈ T)
      (fun ts => syntaxEntry 1 (origTermListCode ts) ((toTokensTermList ts).map symCode).length
        (listToSeqGraph ((toTokensTermList ts).map symCode)) (if hasThetaTermList ts then 1 else 0)
        (finsetToZFSet (freeVarsTermList ts)) ts.len ∈ T)
      (fun i => hT.1 i)
      (fun i => hT.2.1 i)
      (fun t ht => hT.2.2.1 t ht)
      (fun t ht => hT.2.2.2.1 t ht)
      (fun i args hargs => hT.2.2.2.2.1 i args hargs)
      hT.2.2.2.2.2.1
      (fun t ts ht hts => hT.2.2.2.2.2.2.1 t ts ht hts)
  exact ⟨hterm, hlist⟩

private theorem formula_mem_of_origSyntaxClosed {T : ZFSet.{0}} (hT : OrigSyntaxClosed T)
    (P : OrigFormula) :
    syntaxEntry 2 (origFormulaCode P) ((toTokens P).map symCode).length
      (listToSeqGraph ((toTokens P).map symCode)) (if hasTheta P then 1 else 0)
      (finsetToZFSet (freeVars P)) 0 ∈ T := by
  have ⟨hterm, hlist⟩ := mem_of_origSyntaxClosed hT
  induction P with
  | bot => exact hT.2.2.2.2.2.2.2.1
  | mem t1 t2 => exact hT.2.2.2.2.2.2.2.2.1 t1 t2 (hterm t1) (hterm t2)
  | rel i args => exact hT.2.2.2.2.2.2.2.2.2.1 i args (hlist args)
  | neg P ih => exact hT.2.2.2.2.2.2.2.2.2.2.1 P ih
  | imp P Q ihP ihQ => exact hT.2.2.2.2.2.2.2.2.2.2.2.1 P Q ihP ihQ
  | ex i P ih => exact hT.2.2.2.2.2.2.2.2.2.2.2.2 i P ih

/-! ### Exported Formula Recognizers -/

/-- Pure-`{∈}` relation extracting `(origFormulaCode P, origMetaCode P, hasTheta P, freeVars P)`. -/
def origFormulaInfoAt (pc mc hasTh fvSet : Var) : Formula :=
  exN 2 -- varAt 1 = n, varAt 0 = L
    (.c (allF (impF (origSyntaxClosedAt (.b .z))
          (hasSynConstAt 2 0 (liftBy 3 pc) (varAt 2) (varAt 1)
            (liftBy 3 hasTh) (liftBy 3 fvSet) (.b .z))))
      (origEncodeGraphAt (varAt 1) (varAt 0) (liftBy 2 mc)))

theorem origFormulaInfoAt_wellScoped {d : ℕ} {pc mc hasTh fvSet : Var}
    (hpc : WellScopedVar d pc = true) (hmc : WellScopedVar d mc = true)
    (hh : WellScopedVar d hasTh = true) (hfv : WellScopedVar d fvSet = true) :
    WellScoped d (origFormulaInfoAt pc mc hasTh fvSet) = true :=
  ws_exN (n := 2)
    (ws_c (allF_wellScoped (impF_wellScoped (origSyntaxClosedAt_wellScoped (ws_b0 (d + 2)))
        (hasSynConstAt_ws 2 0 (ws_liftBy (n := 3) hpc) (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_liftBy (n := 3) hh) (ws_liftBy (n := 3) hfv) (ws_b0 (d + 2)))))
      (origEncodeGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hmc)))

theorem origFormulaInfoAt_len_le {d : ℕ} {pc mc hasTh fvSet : Var}
    (hpc : WellScopedVar d pc = true) (hmc : WellScopedVar d mc = true)
    (hh : WellScopedVar d hasTh = true) (hfv : WellScopedVar d fvSet = true) :
    (origFormulaInfoAt pc mc hasTh fvSet).len ≤ 3130000 + 58000 * d := by
  unfold origFormulaInfoAt
  simp only [exN_len, formula_len_c, allF_len, impF_len]
  have hcl := origSyntaxClosedAt_len_le (ws_b0 (d + 2))
  have he := hasSynConstAt_len_le 2 0 (ws_liftBy (n := 3) hpc)
    (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
    (ws_liftBy (n := 3) hh) (ws_liftBy (n := 3) hfv) (ws_b0 (d + 2))
  have ho := origEncodeGraphAt_len_le (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hmc)
  omega

theorem eval_origFormulaInfoAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ)
    {d : ℕ} {pc mc hasTh fvSet : Var}
    (hpc : WellScopedVar d pc = true) (hmc : WellScopedVar d mc = true)
    (hh : WellScopedVar d hasTh = true) (hfv : WellScopedVar d fvSet = true)
    {h : WellScoped d (origFormulaInfoAt pc mc hasTh fvSet) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (origFormulaInfoAt pc mc hasTh fvSet) h A env ↔
      ∃ P : OrigFormula,
        (EvalVar pc hpc A env).val = vnNat.{0} (origFormulaCode P) ∧
        (EvalVar mc hmc A env).val = vnNat.{0} (origMetaCode P) ∧
        (EvalVar hasTh hh A env).val = vnNat.{0} (if hasTheta P then 1 else 0) ∧
        (EvalVar fvSet hfv A env).val = finsetToZFSet (freeVars P) := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  unfold origFormulaInfoAt at h ⊢
  have hcl_ws := origSyntaxClosedAt_wellScoped (ws_b0 (d + 2))
  have he_ws := hasSynConstAt_ws 2 0 (ws_liftBy (n := 3) hpc)
    (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
    (ws_liftBy (n := 3) hh) (ws_liftBy (n := 3) hfv) (ws_b0 (d + 2))
  have ho_ws := origEncodeGraphAt_wellScoped (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hmc)
  rw [eval_exN2_any (ws_c (allF_wellScoped (impF_wellScoped hcl_ws he_ws)) ho_ws) A env]
  constructor
  · rintro ⟨nr, Lr, hbd⟩
    rcases (eval_c_any (allF_wellScoped (impF_wellScoped hcl_ws he_ws)) ho_ws A _).mp hbd with ⟨hall, henc⟩
    let Tr : RankModel δ := ⟨origSyntaxTable, origSyntaxTable_mem_ambient hωδ⟩
    have hmem := (eval_impF_iff_any hcl_ws he_ws A _).mp
      ((eval_allF_iff_any (impF_wellScoped hcl_ws he_ws) A _).mp hall Tr)
      (origSyntaxTable_eval_closed hωδ A (pushEnv Lr (pushEnv nr env)))
    have hmem' := (eval_hasSynConstAt_any hωle 2 0 (hc := ws_liftBy (n := 3) hpc) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_liftBy (n := 3) hh) (hfv := ws_liftBy (n := 3) hfv) (hT := ws_b0 (d + 2)) A _).mp hmem
    rw [ev_l3 hpc, ev_v2, ev_v1, ev_l3 hh, ev_l3 hfv, evalVar_b0_eq] at hmem'
    dsimp only [Tr] at hmem'
    have hmem'' : (vnNat.{0} 2).pair
        (((EvalVar pc hpc A env).val).pair
          (((nr.val).pair Lr.val).pair
            (((EvalVar hasTh hh A env).val).pair ((EvalVar fvSet hfv A env).val) |>.pair (vnNat.{0} 0)))) ∈ origSyntaxTable := hmem'
    rcases raw_mem_origSyntaxTable_k2 hmem'' with ⟨P, hpcE, hnE, hLE, hhE, hfvE⟩
    have hmcE := (eval_origEncodeGraphAt_any hωle (ws_varAt (d := d + 2) (k := 1) (by omega))
      (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hmc) A _
      ((toTokens P).map symCode).length ((toTokens P).map symCode)
      (by rw [ev_v1]; exact hnE) (by rw [ev_v0, hLE]; exact isNatSeqGraph_listToSeqGraph _)).mp henc
    rw [ev_l2 hmc] at hmcE
    exact ⟨P, hpcE, hmcE, hhE, hfvE⟩
  · rintro ⟨P, hpcE, hmcE, hhE, hfvE⟩
    let xs := (toTokens P).map symCode
    let nr : RankModel δ := ⟨vnNat.{0} xs.length, vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let Lr : RankModel δ := ⟨listToSeqGraph xs, listToSeqGraph_mem_ambient hωle _⟩
    refine ⟨nr, Lr, (eval_c_any (allF_wellScoped (impF_wellScoped hcl_ws he_ws)) ho_ws A _).mpr ⟨?_, ?_⟩⟩
    · rw [eval_allF_iff_any (impF_wellScoped hcl_ws he_ws) A _]; intro Tr
      rw [eval_impF_iff_any hcl_ws he_ws A _]; intro hcl
      rw [eval_hasSynConstAt_any hωle 2 0 (hc := ws_liftBy (n := 3) hpc) (hn := ws_varAt (by omega)) (hL := ws_varAt (by omega)) (hh := ws_liftBy (n := 3) hh) (hfv := ws_liftBy (n := 3) hfv) (hT := ws_b0 (d + 2)) A _,
        ev_l3 hpc, ev_v2, ev_v1, ev_l3 hh, ev_l3 hfv, evalVar_b0_eq, hpcE, hhE, hfvE]
      exact formula_mem_of_origSyntaxClosed (origSyntaxClosed_of_eval hωle A _ Tr hcl) P
    · exact (eval_origEncodeGraphAt_any hωle (ws_varAt (d := d + 2) (k := 1) (by omega))
        (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hmc) A _
        xs.length xs (by rw [ev_v1]) (by rw [ev_v0]; exact isNatSeqGraph_listToSeqGraph _)).mpr
        (by rw [ev_l2 hmc, hmcE]; rfl)

/-- Pure-`{∈}` recognizer for Henkin-eligible formulas (`¬hasTheta P ∧ freeVars P = {i}`). -/
def isHenkinEligibleAt (pc mc : Var) : Formula :=
  exN 3 -- varAt 2 = hasTh (=0), varAt 1 = fvSet, varAt 0 = i
    (.c (zeroAt (varAt 2))
      (.c (isFiniteOrdAt (varAt 0))
        (.c (setSingleAt (varAt 0) (varAt 1))
          (origFormulaInfoAt (liftBy 3 pc) (liftBy 3 mc) (varAt 2) (varAt 1)))))

theorem isHenkinEligibleAt_wellScoped {d : ℕ} {pc mc : Var}
    (hpc : WellScopedVar d pc = true) (hmc : WellScopedVar d mc = true) :
    WellScoped d (isHenkinEligibleAt pc mc) = true :=
  ws_exN (n := 3) (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
    (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_c (setSingleAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
        (origFormulaInfoAt_wellScoped (ws_liftBy (n := 3) hpc) (ws_liftBy (n := 3) hmc)
          (ws_varAt (by omega)) (ws_varAt (by omega))))))

theorem isHenkinEligibleAt_len_le {d : ℕ} {pc mc : Var}
    (hpc : WellScopedVar d pc = true) (hmc : WellScopedVar d mc = true) :
    (isHenkinEligibleAt pc mc).len ≤ 3310000 + 58200 * d := by
  unfold isHenkinEligibleAt; simp only [exN_len, formula_len_c]
  have hz := zeroAt_len_le (d := d + 3) (ws_varAt (k := 2) (by omega))
  have hf := isFiniteOrdAt_len_le (d := d + 3) (ws_varAt (k := 0) (by omega))
  have hs := setSingleAt_len_le (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega))
  have hi := origFormulaInfoAt_len_le (d := d + 3) (ws_liftBy (n := 3) hpc) (ws_liftBy (n := 3) hmc)
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  omega

theorem eval_isHenkinEligibleAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ)
    {d : ℕ} {pc mc : Var}
    (hpc : WellScopedVar d pc = true) (hmc : WellScopedVar d mc = true)
    {h : WellScoped d (isHenkinEligibleAt pc mc) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isHenkinEligibleAt pc mc) h A env ↔
      ∃ (P : OrigFormula) (i : ℕ),
        (EvalVar pc hpc A env).val = vnNat.{0} (origFormulaCode P) ∧
        (EvalVar mc hmc A env).val = vnNat.{0} (origMetaCode P) ∧
        hasTheta P = false ∧ freeVars P = {i} := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  unfold isHenkinEligibleAt at h ⊢
  have w1 := zeroAt_wellScoped (d := d + 3) (ws_varAt (k := 2) (by omega))
  have w2 := isFiniteOrdAt_wellScoped (d := d + 3) (ws_varAt (k := 0) (by omega))
  have w3 := setSingleAt_wellScoped (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega))
  have w4 := origFormulaInfoAt_wellScoped (d := d + 3) (ws_liftBy (n := 3) hpc) (ws_liftBy (n := 3) hmc)
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  rw [eval_exN3_any (ws_c w1 (ws_c w2 (ws_c w3 w4))) A env]
  constructor
  · rintro ⟨hr, fvr, ir, hbd⟩
    rcases (eval_c_any w1 (ws_c w2 (ws_c w3 w4)) A _).mp hbd with ⟨ez, hbd⟩
    rcases (eval_c_any w2 (ws_c w3 w4) A _).mp hbd with ⟨ef, hbd⟩
    rcases (eval_c_any w3 w4 A _).mp hbd with ⟨es, ei⟩
    have hhv := (eval_zeroAt_any (ws_varAt (by omega)) A _).mp ez; rw [ev_v2, ← vnNat_zero] at hhv
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp ef with ⟨i, hi⟩; rw [ev_v0] at hi
    have hfv := (eval_setSingleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp es; rw [ev_v1, ev_v0, hi, ← finsetToZFSet_singleton] at hfv
    rcases (eval_origFormulaInfoAt_any hωδ (ws_liftBy (n := 3) hpc) (ws_liftBy (n := 3) hmc) (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp ei with ⟨P, hpcE, hmcE, hhE, hfvE⟩
    rw [ev_l3 hpc] at hpcE; rw [ev_l3 hmc] at hmcE
    rw [ev_v2, hhv] at hhE; rw [ev_v1, hfv] at hfvE
    have hth : hasTheta P = false := by
      cases hb : hasTheta P
      · rfl
      · rw [hb] at hhE
        change vnNat.{0} 0 = vnNat.{0} 1 at hhE
        have := vnNat_injective hhE; omega
    exact ⟨P, i, hpcE, hmcE, hth, finsetToZFSet_injective hfvE.symm⟩
  · rintro ⟨P, i, hpcE, hmcE, hth, hfvP⟩
    let hr : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωle 0⟩
    let fvr : RankModel δ := ⟨finsetToZFSet {i}, finsetToZFSet_mem_vonNeumann hωle {i}⟩
    let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωle i⟩
    refine ⟨hr, fvr, ir, (eval_c_any w1 (ws_c w2 (ws_c w3 w4)) A _).mpr ⟨
      (eval_zeroAt_any (ws_varAt (by omega)) A _).mpr (by rw [ev_v2]; exact vnNat_zero),
      (eval_c_any w2 (ws_c w3 w4) A _).mpr ⟨
        (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mpr ⟨i, by rw [ev_v0]⟩,
        (eval_c_any w3 w4 A _).mpr ⟨
          (eval_setSingleAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr (by rw [ev_v1, ev_v0]; exact finsetToZFSet_singleton i),
          (eval_origFormulaInfoAt_any hωδ (ws_liftBy (n := 3) hpc) (ws_liftBy (n := 3) hmc) (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr
            ⟨P, by rw [ev_l3 hpc, hpcE], by rw [ev_l3 hmc, hmcE],
             by rw [ev_v2, hth]; rfl, by rw [ev_v1, hfvP]⟩⟩⟩⟩⟩

/-- Pure-`{∈}` recognizer relating `origFormulaCode P` and `origMetaCode P`. -/
def isOrigFormulaCodeWithMetaAt (pc mc : Var) : Formula :=
  exN 2 (origFormulaInfoAt (liftBy 2 pc) (liftBy 2 mc) (varAt 1) (varAt 0))

theorem isOrigFormulaCodeWithMetaAt_wellScoped {d : ℕ} {pc mc : Var}
    (hpc : WellScopedVar d pc = true) (hmc : WellScopedVar d mc = true) :
    WellScoped d (isOrigFormulaCodeWithMetaAt pc mc) = true :=
  ws_exN (n := 2) (origFormulaInfoAt_wellScoped (ws_liftBy (n := 2) hpc) (ws_liftBy (n := 2) hmc)
    (ws_varAt (by omega)) (ws_varAt (by omega)))

theorem isOrigFormulaCodeWithMetaAt_len_le {d : ℕ} {pc mc : Var}
    (hpc : WellScopedVar d pc = true) (hmc : WellScopedVar d mc = true) :
    (isOrigFormulaCodeWithMetaAt pc mc).len ≤ 3250000 + 58000 * d := by
  unfold isOrigFormulaCodeWithMetaAt; rw [exN_len]
  have hi := origFormulaInfoAt_len_le (d := d + 2) (ws_liftBy (n := 2) hpc) (ws_liftBy (n := 2) hmc)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  omega

theorem eval_isOrigFormulaCodeWithMetaAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ)
    {d : ℕ} {pc mc : Var}
    (hpc : WellScopedVar d pc = true) (hmc : WellScopedVar d mc = true)
    {h : WellScoped d (isOrigFormulaCodeWithMetaAt pc mc) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isOrigFormulaCodeWithMetaAt pc mc) h A env ↔
      ∃ P : OrigFormula,
        (EvalVar pc hpc A env).val = vnNat.{0} (origFormulaCode P) ∧
        (EvalVar mc hmc A env).val = vnNat.{0} (origMetaCode P) := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  unfold isOrigFormulaCodeWithMetaAt at h ⊢
  have wi := origFormulaInfoAt_wellScoped (d := d + 2) (ws_liftBy (n := 2) hpc) (ws_liftBy (n := 2) hmc)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  rw [eval_exN2_any wi A env]
  constructor
  · rintro ⟨hr, fvr, ei⟩
    rcases (eval_origFormulaInfoAt_any hωδ (ws_liftBy (n := 2) hpc) (ws_liftBy (n := 2) hmc) (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp ei with ⟨P, hpcE, hmcE, _, _⟩
    rw [ev_l2 hpc] at hpcE; rw [ev_l2 hmc] at hmcE
    exact ⟨P, hpcE, hmcE⟩
  · rintro ⟨P, hpcE, hmcE⟩
    let hr : RankModel δ := ⟨vnNat.{0} (if hasTheta P then 1 else 0),
      vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let fvr : RankModel δ := ⟨finsetToZFSet (freeVars P), finsetToZFSet_mem_vonNeumann hωle _⟩
    refine ⟨hr, fvr, (eval_origFormulaInfoAt_any hωδ (ws_liftBy (n := 2) hpc) (ws_liftBy (n := 2) hmc) (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr
      ⟨P, by rw [ev_l2 hpc, hpcE], by rw [ev_l2 hmc, hmcE], by rw [ev_v1], by rw [ev_v0]⟩⟩

end Kether.Garden
