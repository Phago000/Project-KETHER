/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.CNFOrderAt
public import Kether.Comparison.Garden.NatArithAt
public import Kether.Comparison.Garden.Hyper10Formula
public import Kether.Comparison.Garden.OrigMetaCode

/-!
# M2C (Part 1): Injectively Coded ASTs, CNF Sequence, Symbol Encoder, and `V_ω` Helpers

Implements and certifies five pure-`{∈}` (`Kether.Formula`) components for Level IV:
1. Injectively paired AST codes `origTermCode`, `origTermListCode`, `origFormulaCode`.
2. Strictly positive minimal-closure CNF sequence `origCnfAt` and ordinal image `origCnfOrdAt`.
3. Four-tuple symbol prime-factorization encoder `sym4CodeAt`.
4. Finite `V_ω` sequence-graph and finset-set combinators (`eqSetAt`, `seqEmptyAt`,
   `seqSingleAt`, `seqConsAt`, `seqSnocAt`, `seqAppendAt`, `setEmptyAt`, `setSingleAt`,
   `setUnionAt`, `setEraseAt`, `bitOrAt`).
5. Unified strictly positive minimal-closure syntax-semantics table `origSyntaxClosedAt`
   yielding `origFormulaInfoAt`, `isHenkinEligibleAt`, and `isOrigFormulaCodeWithMetaAt`.

Every formula is in Kether's pure 9-character `{∈}` language (no equality primitive,
no biconditional macro, zero sorry, zero custom axioms) with explicit `*_wellScoped`,
`*_len_le` (`≤ C + K * d`), and proof-irrelevant `eval_*_any` certificates.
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

private theorem nat_pair_inj {a b c d : ℕ} (h : Nat.pair a b = Nat.pair c d) :
    a = c ∧ b = d := by
  have hu := congrArg Nat.unpair h
  simpa [Nat.unpair_pair] using hu

private theorem vnNat_mem_vnNat_iff' {i j : ℕ} : vnNat.{0} i ∈ vnNat.{0} j ↔ i < j := by
  rw [mem_vnNat_iff]
  constructor
  · rintro ⟨k, hk, heq⟩
    have := vnNat_injective heq
    omega
  · intro hij
    exact ⟨i, hij, rfl⟩

theorem vnNat_one_eq_singleton : vnNat.{0} 1 = ({∅} : ZFSet.{0}) := by
  rw [vnNat_succ, vnNat_zero]
  ext z
  simp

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

theorem mem_ambient_pair_right {δ : Ordinal.{0}} {a b s : ZFSet.{0}}
    (hs : s ∈ ZFSet.vonNeumann δ) (hp : ZFSet.pair a b ∈ s) :
    b ∈ ZFSet.vonNeumann δ := by
  have hpV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hs hp
  have hsV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpV (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hsV (ZFSet.mem_pair.mpr (Or.inr rfl))

theorem mem_ambient_of_kpair_mem {δ : Ordinal.{0}} {a b : ZFSet.{0}}
    (hp : ZFSet.pair a b ∈ ZFSet.vonNeumann δ) :
    a ∈ ZFSet.vonNeumann δ ∧ b ∈ ZFSet.vonNeumann δ := by
  have ha := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hp (ZFSet.mem_pair.mpr (Or.inl rfl))
  have hb := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hp (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact ⟨(ZFSet.isTransitive_vonNeumann δ).subset_of_mem ha (ZFSet.mem_singleton.mpr rfl),
    (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hb (ZFSet.mem_pair.mpr (Or.inr rfl))⟩

private theorem mem_ambient_of_graphMaps' {δ : Ordinal.{0}} {F : RankModel δ} {x y : ZFSet.{0}}
    (h : GraphMaps F.val x y) : y ∈ ZFSet.vonNeumann δ :=
  mem_ambient_pair_right F.property (graphMaps_iff_pair_mem.mp h)

private theorem pair_mem_vonNeumann_of_lt_omega {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {a b : ZFSet.{0}} (ha : a.rank < Ordinal.omega0) (hb : b.rank < Ordinal.omega0) :
    ZFSet.pair a b ∈ ZFSet.vonNeumann δ :=
  ZFSet.mem_vonNeumann.mpr (lt_of_lt_of_le (rank_kpair_lt_ω ha hb) hωδ)

private theorem IsNatSeqGraph.eq_listToSeqGraph {n : ℕ} {L : ZFSet.{0}} {xs : List ℕ}
    (h : IsNatSeqGraph n L xs) : L = listToSeqGraph xs := by
  rcases h with ⟨hlen, hfg, hmaps⟩
  apply ZFSet.ext
  intro p
  constructor
  · intro hp
    rcases hfg.1 p hp with ⟨a, b, ha, hpair⟩
    rw [isKuratowskiPair_iff.mp hpair] at hp ⊢
    rcases mem_vnNat_iff.mp ha with ⟨i, hi, rfl⟩
    have hilt : i < xs.length := by omega
    have hgb : GraphMaps L (vnNat.{0} i) b := graphMaps_iff_pair_mem.mpr hp
    rcases hfg.2 (vnNat.{0} i) ha with ⟨_, _, huniq⟩
    have hb : b = vnNat.{0} (xs[i]'hilt) := (huniq b hgb).trans (huniq _ (hmaps i hilt)).symm
    rw [hb]
    dsimp only [listToSeqGraph]
    exact mem_natSeqGraph_iff.mpr ⟨i, hilt, by simp [List.getD_eq_getElem _ _ hilt, List.getElem?_eq_getElem hilt]⟩
  · intro hp
    dsimp only [listToSeqGraph] at hp
    rcases mem_natSeqGraph_iff.mp hp with ⟨i, hilt, rfl⟩
    rw [List.getD_eq_getElem _ _ hilt]
    exact graphMaps_iff_pair_mem.mp (hmaps i hilt)

private theorem listToSeqGraph_eq_of_spec {xs : List ℕ} {L : ZFSet.{0}}
    (hfg : IsFuncGraph L (vnNat.{0} xs.length))
    (hmaps : ∀ (i : ℕ) (hi : i < xs.length), GraphMaps L (vnNat.{0} i) (vnNat.{0} (xs[i]'hi))) :
    L = listToSeqGraph xs :=
  IsNatSeqGraph.eq_listToSeqGraph ⟨rfl, hfg, hmaps⟩

private theorem graphMaps_listToSeqGraph_iff {xs : List ℕ} {i : ℕ} (hi : i < xs.length)
    {y : ZFSet.{0}} :
    GraphMaps (listToSeqGraph xs) (vnNat.{0} i) y ↔ y = vnNat.{0} (xs[i]'hi) := by
  dsimp only [listToSeqGraph]
  rw [graphMaps_natSeqGraph_vnNat_iff hi, List.getD_eq_getElem _ _ hi]

private theorem graphMaps_listToSeqGraph_of_lt {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    GraphMaps (listToSeqGraph xs) (vnNat.{0} i) (vnNat.{0} (xs[i]'hi)) :=
  (graphMaps_listToSeqGraph_iff hi).mpr rfl

private theorem listToSeqGraph_nil : listToSeqGraph [] = (∅ : ZFSet.{0}) := rfl

theorem listToSeqGraph_mem_ambient {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (xs : List ℕ) : listToSeqGraph xs ∈ ZFSet.vonNeumann δ :=
  ZFSet.mem_vonNeumann.mpr (lt_of_lt_of_le (listToSeqGraph_rank_lt_omega0 xs) hωδ)

theorem finsetToZFSet_injective {S T : Finset ℕ}
    (h : finsetToZFSet S = finsetToZFSet T) : S = T := by
  ext k
  have hk : vnNat.{0} k ∈ finsetToZFSet S ↔ vnNat.{0} k ∈ finsetToZFSet T := by rw [h]
  simp only [mem_finsetToZFSet_iff] at hk
  constructor
  · intro hkS
    rcases hk.mp ⟨k, hkS, rfl⟩ with ⟨m, hmT, heq⟩
    have hkm : k = m := vnNat_injective heq
    subst hkm; exact hmT
  · intro hkT
    rcases hk.mpr ⟨k, hkT, rfl⟩ with ⟨m, hmS, heq⟩
    have hkm : k = m := vnNat_injective heq
    subst hkm; exact hmS

private theorem finsetToZFSet_empty : finsetToZFSet ∅ = (∅ : ZFSet.{0}) := by
  ext x; simp [mem_finsetToZFSet_iff]

theorem finsetToZFSet_singleton (i : ℕ) :
    finsetToZFSet {i} = ({vnNat.{0} i} : ZFSet.{0}) := by
  ext x; simp [mem_finsetToZFSet_iff]

theorem finsetToZFSet_union (S T : Finset ℕ) :
    finsetToZFSet (S ∪ T) = finsetToZFSet S ∪ finsetToZFSet T := by
  ext x
  simp only [mem_finsetToZFSet_iff, Finset.mem_union, ZFSet.mem_union]
  constructor
  · rintro ⟨k, hS | hT, rfl⟩
    · exact Or.inl ⟨k, hS, rfl⟩
    · exact Or.inr ⟨k, hT, rfl⟩
  · rintro (⟨k, hS, rfl⟩ | ⟨k, hT, rfl⟩)
    · exact ⟨k, Or.inl hS, rfl⟩
    · exact ⟨k, Or.inr hT, rfl⟩

theorem finsetToZFSet_erase (S : Finset ℕ) (i : ℕ) :
    finsetToZFSet (S.erase i) = finsetToZFSet S \ {vnNat.{0} i} := by
  ext x
  simp only [mem_finsetToZFSet_iff, Finset.mem_erase, ZFSet.mem_sdiff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨k, ⟨hne, hS⟩, rfl⟩
    exact ⟨⟨k, hS, rfl⟩, fun heq => hne (vnNat_injective heq)⟩
  · rintro ⟨⟨k, hS, rfl⟩, hne⟩
    exact ⟨k, ⟨fun hk => hne (by rw [hk]), hS⟩, rfl⟩

/-! ## Section 2: Component 1 — Injectively Coded ASTs -/

mutual
/-- `Nat.pair`-tagged injective Gödel code for `OrigTerm`. -/
def origTermCode : OrigTerm → ℕ
  | .var i => Nat.pair 0 i
  | .const i => Nat.pair 1 i
  | .univ t => Nat.pair 2 (origTermCode t)
  | .theta t => Nat.pair 3 (origTermCode t)
  | .func i args => Nat.pair 4 (Nat.pair i (origTermListCode args))

/-- `Nat.pair`-tagged injective Gödel code for `OrigTermList`. -/
def origTermListCode : OrigTermList → ℕ
  | .nil => 0
  | .cons t ts => Nat.pair (origTermCode t) (origTermListCode ts) + 1
end

/-- `Nat.pair`-tagged injective Gödel code for `OrigFormula`. -/
def origFormulaCode : OrigFormula → ℕ
  | .bot => Nat.pair 0 0
  | .mem t₁ t₂ => Nat.pair 1 (Nat.pair (origTermCode t₁) (origTermCode t₂))
  | .rel i args => Nat.pair 2 (Nat.pair i (origTermListCode args))
  | .neg P => Nat.pair 3 (origFormulaCode P)
  | .imp P Q => Nat.pair 4 (Nat.pair (origFormulaCode P) (origFormulaCode Q))
  | .ex i P => Nat.pair 5 (Nat.pair i (origFormulaCode P))

mutual
theorem origTermCode_injective : ∀ {t₁ t₂ : OrigTerm},
    origTermCode t₁ = origTermCode t₂ → t₁ = t₂
  | .var i, .var j, h => by
      have := (nat_pair_inj h).2; subst this; rfl
  | .const i, .const j, h => by
      have := (nat_pair_inj h).2; subst this; rfl
  | .univ t₁, .univ t₂, h => by
      rw [origTermCode_injective (nat_pair_inj h).2]
  | .theta t₁, .theta t₂, h => by
      rw [origTermCode_injective (nat_pair_inj h).2]
  | .func i₁ a₁, .func i₂ a₂, h => by
      have ⟨hi, ha⟩ := nat_pair_inj (nat_pair_inj h).2
      subst hi
      rw [origTermListCode_injective ha]
  | .var _, .const _, h | .var _, .univ _, h | .var _, .theta _, h | .var _, .func _ _, h
  | .const _, .var _, h | .const _, .univ _, h | .const _, .theta _, h | .const _, .func _ _, h
  | .univ _, .var _, h | .univ _, .const _, h | .univ _, .theta _, h | .univ _, .func _ _, h
  | .theta _, .var _, h | .theta _, .const _, h | .theta _, .univ _, h | .theta _, .func _ _, h
  | .func _ _, .var _, h | .func _ _, .const _, h | .func _ _, .univ _, h | .func _ _, .theta _, h => by
      have := (nat_pair_inj h).1; omega

theorem origTermListCode_injective : ∀ {l₁ l₂ : OrigTermList},
    origTermListCode l₁ = origTermListCode l₂ → l₁ = l₂
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => by simp [origTermListCode] at h
  | .cons _ _, .nil, h => by simp [origTermListCode] at h
  | .cons t₁ ts₁, .cons t₂ ts₂, h => by
      have h' : Nat.pair (origTermCode t₁) (origTermListCode ts₁) =
          Nat.pair (origTermCode t₂) (origTermListCode ts₂) := by
        simp only [origTermListCode] at h; omega
      have ⟨ht, hts⟩ := nat_pair_inj h'
      rw [origTermCode_injective ht, origTermListCode_injective hts]
end

theorem origFormulaCode_injective : Function.Injective origFormulaCode := by
  intro P
  induction P with
  | bot =>
      intro Q h
      cases Q <;> (dsimp only [origFormulaCode] at h; have h1 := (nat_pair_inj h).1; try omega)
      · rfl
  | mem t₁ t₂ =>
      intro Q h
      cases Q <;> (dsimp only [origFormulaCode] at h; have h1 := nat_pair_inj h; try omega)
      · have h2 := nat_pair_inj h1.2
        rw [origTermCode_injective h2.1, origTermCode_injective h2.2]
  | rel i a =>
      intro Q h
      cases Q <;> (dsimp only [origFormulaCode] at h; have h1 := nat_pair_inj h; try omega)
      · have h2 := nat_pair_inj h1.2
        rw [h2.1, origTermListCode_injective h2.2]
  | neg P ih =>
      intro Q h
      cases Q <;> (dsimp only [origFormulaCode] at h; have h1 := nat_pair_inj h; try omega)
      · rw [ih h1.2]
  | imp P Q ihP ihQ =>
      intro R h
      cases R <;> (dsimp only [origFormulaCode] at h; have h1 := nat_pair_inj h; try omega)
      · have h2 := nat_pair_inj h1.2
        rw [ihP h2.1, ihQ h2.2]
  | ex i P ih =>
      intro Q h
      cases Q <;> (dsimp only [origFormulaCode] at h; have h1 := nat_pair_inj h; try omega)
      · have h2 := nat_pair_inj h1.2
        rw [h2.1, ih h2.2]

/-! ## Section 3: Component 2 — `origCnfAt` and `origCnfOrdAt` -/

private theorem minFacSplit_bounds' (i : ℕ) :
    (minFacSplit (i + 2)).1 - 1 < i + 1 ∧ (minFacSplit (i + 2)).2 - 1 < i + 1 := by
  have hs := minFacSplit_spec (m := i + 2) (by omega)
  rcases hs with ⟨hm, _, hv1, hj1⟩
  have hp : Nat.Prime (i + 2).minFac := Nat.minFac_prime (by omega)
  have hbase : (i + 2).minFac ^ (minFacSplit (i + 2)).1 * (minFacSplit (i + 2)).2 = i + 2 := hm.symm
  have hmul : (i + 2).minFac ^ (minFacSplit (i + 2)).1 ≤ i + 2 :=
    (Nat.le_mul_of_pos_right _ hj1).trans_eq hbase
  have hpow2 : 2 ^ (minFacSplit (i + 2)).1 ≤ (i + 2).minFac ^ (minFacSplit (i + 2)).1 :=
    Nat.pow_le_pow_left hp.two_le _
  have hfst : (minFacSplit (i + 2)).1 < i + 2 :=
    lt_of_lt_of_le Nat.lt_two_pow_self (le_trans hpow2 hmul)
  have hpv2 : 2 ≤ (i + 2).minFac ^ (minFacSplit (i + 2)).1 := by
    obtain ⟨w, hw⟩ : ∃ w, (minFacSplit (i + 2)).1 = w + 1 :=
      ⟨(minFacSplit (i + 2)).1 - 1, by omega⟩
    rw [hw, pow_succ]
    exact Nat.mul_le_mul (Nat.one_le_pow _ _ hp.pos) hp.two_le
  have hmul2 : 2 * (minFacSplit (i + 2)).2 ≤ i + 2 :=
    (Nat.mul_le_mul_right _ hpv2).trans_eq hbase
  constructor <;> omega

/-- Canonical `ZFSet.{0}` graph of `i ↦ (origCnf i).val.encode`. -/
noncomputable def origCnfGraph : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ i : ℕ,
      p = ZFSet.pair (vnNat.{0} i) (vnNat.{0} (origCnf i).val.encode))
    (ZFSet.vonNeumann Ordinal.omega0)

theorem pair_mem_origCnfGraph_iff {a b : ZFSet.{0}} :
    ZFSet.pair a b ∈ origCnfGraph ↔
      ∃ i : ℕ, a = vnNat.{0} i ∧ b = vnNat.{0} (origCnf i).val.encode := by
  unfold origCnfGraph
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, i, heq⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨i, rfl, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨ZFSet.mem_vonNeumann.mpr
      (rank_kpair_lt_ω (rank_vnNat_lt_ω i) (rank_vnNat_lt_ω _)), i, rfl⟩

theorem origCnfGraph_rank_le : origCnfGraph.rank ≤ Ordinal.omega0 := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  exact ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1

theorem origCnfGraph_mem_ambient {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ) :
    origCnfGraph ∈ ZFSet.vonNeumann δ :=
  ZFSet.mem_vonNeumann.mpr (lt_of_le_of_lt origCnfGraph_rank_le hωδ)

/-- Step closure clause for `origCnf` on graph `G`. -/
def origCnfStepAt (G : Var) : Formula :=
  -- 10 bound vars: i0=9, i1=8, m=7, v=6, j=5, v0=4, j0=3, a=2, b=1, res=0
  allN 10 (impF
    (.c (isFiniteOrdAt (varAt 9))
      (.c (succAt (varAt 9) (varAt 8))
        (.c (succAt (varAt 8) (varAt 7))
          (.c (minFacSplitAt (varAt 7) (varAt 6) (varAt 5))
            (.c (isFiniteOrdAt (varAt 4))
              (.c (succAt (varAt 4) (varAt 6))
                (.c (isFiniteOrdAt (varAt 3))
                  (.c (succAt (varAt 3) (varAt 5))
                    (.c (hasPairAt (varAt 4) (varAt 2) (liftBy 10 G))
                      (.c (hasPairAt (varAt 3) (varAt 1) (liftBy 10 G))
                        (omegaPowAddAt (varAt 2) (varAt 1) (varAt 0))))))))))))
    (hasPairAt (varAt 8) (varAt 0) (liftBy 10 G)))

/-- Closure predicate for `origCnf` graph `G`. -/
def origCnfClosedAt (G : Var) : Formula :=
  .c (.q (.c (zeroAt (varAt 0)) (hasPairAt (varAt 0) (varAt 0) (liftVar G))))
    (origCnfStepAt G)

private theorem origCnfStepAt_wellScoped {d : ℕ} {G : Var} (hG : WellScopedVar d G = true) :
    WellScoped d (origCnfStepAt G) = true := by
  unfold origCnfStepAt
  apply ws_allN (n := 10)
  have hG10 := ws_liftBy (n := 10) hG
  refine impF_wellScoped ?_ (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) hG10)
  exact ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
    (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c (minFacSplitAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
            (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
                (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
                  (ws_c (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) hG10)
                    (ws_c (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) hG10)
                      (omegaPowAddAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))))))))))))

theorem origCnfClosedAt_wellScoped {d : ℕ} {G : Var} (hG : WellScopedVar d G = true) :
    WellScoped d (origCnfClosedAt G) = true :=
  ws_c (ws_q (ws_c (zeroAt_wellScoped (ws_b0 d))
    (hasPairAt_wellScoped (ws_b0 d) (ws_b0 d) (liftVar_wellScoped hG))))
    (origCnfStepAt_wellScoped hG)

private theorem origCnfStepAt_len_le {d : ℕ} {G : Var} (hG : WellScopedVar d G = true) :
    (origCnfStepAt G).len ≤ 440000 + 10000 * d := by
  unfold origCnfStepAt
  simp only [allN_len, impF_len, formula_len_c]
  have hG10 := ws_liftBy (n := 10) hG
  have hf1 := isFiniteOrdAt_len_le (d := d + 10) (ws_varAt (k := 9) (by omega))
  have hs1 := succAt_len_le (d := d + 10) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega))
  have hs2 := succAt_len_le (d := d + 10) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 7) (by omega))
  have hmfs := minFacSplitAt_len_le (d := d + 10) (ws_varAt (k := 7) (by omega))
    (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega))
  have hf2 := isFiniteOrdAt_len_le (d := d + 10) (ws_varAt (k := 4) (by omega))
  have hs3 := succAt_len_le (d := d + 10) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 6) (by omega))
  have hf3 := isFiniteOrdAt_len_le (d := d + 10) (ws_varAt (k := 3) (by omega))
  have hs4 := succAt_len_le (d := d + 10) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 5) (by omega))
  have hp1 := hasPairAt_len_le (d := d + 10) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 2) (by omega)) hG10
  have hp2 := hasPairAt_len_le (d := d + 10) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 1) (by omega)) hG10
  have hp3 := hasPairAt_len_le (d := d + 10) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 0) (by omega)) hG10
  have hop := omegaPowAddAt_len_le (d := d + 10) (ws_varAt (k := 2) (by omega))
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  omega

theorem origCnfClosedAt_len_le {d : ℕ} {G : Var} (hG : WellScopedVar d G = true) :
    (origCnfClosedAt G).len ≤ 441000 + 10020 * d := by
  unfold origCnfClosedAt
  rw [formula_len_c, formula_len_q, formula_len_c]
  have hz := zeroAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega))
  have hp := hasPairAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega))
    (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hG)
  have hs := origCnfStepAt_len_le hG
  omega

private theorem eval_allN10_iff_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 10) φ = true) {h : WellScoped d (allN 10 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (allN 10 φ) h a env ↔
      ∀ y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 : M,
        Eval E φ hφ a
          (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4
            (pushEnv y5 (pushEnv y6 (pushEnv y7 (pushEnv y8 (pushEnv y9 env)))))))))) := by
  have h1 := eval_allN5_any (E := E) (h := ws_allN (n := 5) (ws_allN (n := 5) hφ))
    (ws_allN (n := 5) hφ) a env
  refine h1.trans (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => eval_allN5_any (E := E) hφ a _)

private theorem origCnfGraph_closed {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (origCnfClosedAt (.b .z)) (origCnfClosedAt_wellScoped (ws_b0 d)) A
      (pushEnv ⟨origCnfGraph, origCnfGraph_mem_ambient hωδ⟩ env) := by
  let Gr : RankModel δ := ⟨origCnfGraph, origCnfGraph_mem_ambient hωδ⟩
  have hbase_ws : WellScoped (d + 1)
      (.q (.c (zeroAt (varAt 0)) (hasPairAt (varAt 0) (varAt 0) (liftVar (.b .z))))) = true :=
    ws_q (ws_c (zeroAt_wellScoped (ws_b0 (d + 1)))
      (hasPairAt_wellScoped (ws_b0 (d + 1)) (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d))))
  have hstep_ws := origCnfStepAt_wellScoped (ws_b0 d)
  refine (eval_c_any hbase_ws hstep_ws A (pushEnv Gr env)).mpr ?_
  constructor
  · let z0 : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) 0⟩
    refine (eval_q_any (ws_c (zeroAt_wellScoped (ws_b0 (d + 1)))
      (hasPairAt_wellScoped (ws_b0 (d + 1)) (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d)))) A _).mpr ⟨z0, ?_⟩
    rw [eval_c_any (zeroAt_wellScoped (ws_b0 (d + 1)))
      (hasPairAt_wellScoped (ws_b0 (d + 1)) (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d))) A _]
    refine ⟨(eval_zeroAt_any (ws_b0 (d + 1)) A _).mpr (by rw [evalVar_b0_eq]; exact vnNat_zero),
      (eval_hasPairAt_any (ws_b0 (d + 1)) (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d)) A _).mpr ?_⟩
    rw [evalVar_b0_eq, evalVar_liftVar_eq (ws_b0 d), evalVar_b0_eq]
    change (ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0)) ∈ origCnfGraph
    exact pair_mem_origCnfGraph_iff.mpr ⟨0, rfl, by simp [origCnf_zero, CNFOrd.zero, PreCNF.encode]⟩
  · have hG10 := ws_liftBy (n := 10) (ws_b0 d)
    have hf1 := isFiniteOrdAt_wellScoped (d := d + 11) (ws_varAt (k := 9) (by omega))
    have hs1 := succAt_wellScoped (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega))
    have hs2 := succAt_wellScoped (d := d + 11) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 7) (by omega))
    have hmfs := minFacSplitAt_wellScoped (d := d + 11) (ws_varAt (k := 7) (by omega))
      (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega))
    have hf2 := isFiniteOrdAt_wellScoped (d := d + 11) (ws_varAt (k := 4) (by omega))
    have hs3 := succAt_wellScoped (d := d + 11) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 6) (by omega))
    have hf3 := isFiniteOrdAt_wellScoped (d := d + 11) (ws_varAt (k := 3) (by omega))
    have hs4 := succAt_wellScoped (d := d + 11) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 5) (by omega))
    have hp1 := hasPairAt_wellScoped (d := d + 11) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 2) (by omega)) hG10
    have hp2 := hasPairAt_wellScoped (d := d + 11) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 1) (by omega)) hG10
    have hp3 := hasPairAt_wellScoped (d := d + 11) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 0) (by omega)) hG10
    have hop := omegaPowAddAt_wellScoped (d := d + 11) (ws_varAt (k := 2) (by omega))
      (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have hpre := ws_c hf1 (ws_c hs1 (ws_c hs2 (ws_c hmfs (ws_c hf2 (ws_c hs3 (ws_c hf3 (ws_c hs4 (ws_c hp1 (ws_c hp2 hop)))))))))
    have himp := impF_wellScoped hpre hp3
    refine (eval_allN10_iff_any himp A (pushEnv Gr env)).mpr ?_
    intro i0 i1 m v j v0 j0 a b res
    let env10 := pushEnv res (pushEnv b (pushEnv a (pushEnv j0 (pushEnv v0
      (pushEnv j (pushEnv v (pushEnv m (pushEnv i1 (pushEnv i0 (pushEnv Gr env))))))))))
    rw [eval_impF_iff_any hpre hp3 A env10]
    intro hcond
    rw [eval_c_any hf1 (ws_c hs1 (ws_c hs2 (ws_c hmfs (ws_c hf2 (ws_c hs3 (ws_c hf3 (ws_c hs4 (ws_c hp1 (ws_c hp2 hop))))))))) A env10] at hcond; rcases hcond with ⟨ef1, hcond⟩
    rw [eval_c_any hs1 (ws_c hs2 (ws_c hmfs (ws_c hf2 (ws_c hs3 (ws_c hf3 (ws_c hs4 (ws_c hp1 (ws_c hp2 hop)))))))) A env10] at hcond; rcases hcond with ⟨es1, hcond⟩
    rw [eval_c_any hs2 (ws_c hmfs (ws_c hf2 (ws_c hs3 (ws_c hf3 (ws_c hs4 (ws_c hp1 (ws_c hp2 hop))))))) A env10] at hcond; rcases hcond with ⟨es2, hcond⟩
    rw [eval_c_any hmfs (ws_c hf2 (ws_c hs3 (ws_c hf3 (ws_c hs4 (ws_c hp1 (ws_c hp2 hop)))))) A env10] at hcond; rcases hcond with ⟨emfs, hcond⟩
    rw [eval_c_any hf2 (ws_c hs3 (ws_c hf3 (ws_c hs4 (ws_c hp1 (ws_c hp2 hop))))) A env10] at hcond; rcases hcond with ⟨ef2, hcond⟩
    rw [eval_c_any hs3 (ws_c hf3 (ws_c hs4 (ws_c hp1 (ws_c hp2 hop)))) A env10] at hcond; rcases hcond with ⟨es3, hcond⟩
    rw [eval_c_any hf3 (ws_c hs4 (ws_c hp1 (ws_c hp2 hop))) A env10] at hcond; rcases hcond with ⟨ef3, hcond⟩
    rw [eval_c_any hs4 (ws_c hp1 (ws_c hp2 hop)) A env10] at hcond; rcases hcond with ⟨es4, hcond⟩
    rw [eval_c_any hp1 (ws_c hp2 hop) A env10] at hcond; rcases hcond with ⟨ep1, hcond⟩
    rw [eval_c_any hp2 hop A env10] at hcond; rcases hcond with ⟨ep2, eop⟩
    rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 11) (k := 9) (by omega)) A env10).mp ef1
      with ⟨i0n, hi0⟩
    rw [ev_v9] at hi0
    have hi1 : i1.val = vnNat.{0} (i0n + 1) := by
      have := (eval_succAt_any (ws_varAt (d := d + 11) (k := 9) (by omega))
        (ws_varAt (d := d + 11) (k := 8) (by omega)) A env10).mp es1
      rw [ev_v8, ev_v9, hi0, ← vnNat_succ_eq_insert i0n] at this; exact this
    have hm : m.val = vnNat.{0} (i0n + 2) := by
      have := (eval_succAt_any (ws_varAt (d := d + 11) (k := 8) (by omega))
        (ws_varAt (d := d + 11) (k := 7) (by omega)) A env10).mp es2
      rw [ev_v7, ev_v8, hi1, ← vnNat_succ_eq_insert (i0n + 1)] at this; exact this
    rcases (eval_minFacSplitAt_any (le_of_lt hωδ)
      (ws_varAt (d := d + 11) (k := 7) (by omega))
      (ws_varAt (d := d + 11) (k := 6) (by omega))
      (ws_varAt (d := d + 11) (k := 5) (by omega)) A env10 (i0n + 2) (by omega)
      (by rw [ev_v7]; exact hm)).mp emfs with ⟨hv, hj⟩
    rw [ev_v6] at hv; rw [ev_v5] at hj
    rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 11) (k := 4) (by omega)) A env10).mp ef2
      with ⟨v0n, hv0⟩
    rw [ev_v4] at hv0
    have hv0eq : v0n = (minFacSplit (i0n + 2)).1 - 1 := by
      have := (eval_succAt_any (ws_varAt (d := d + 11) (k := 4) (by omega))
        (ws_varAt (d := d + 11) (k := 6) (by omega)) A env10).mp es3
      rw [ev_v6, ev_v4, hv, hv0, ← vnNat_succ_eq_insert v0n] at this
      have := vnNat_injective this; omega
    rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 11) (k := 3) (by omega)) A env10).mp ef3
      with ⟨j0n, hj0⟩
    rw [ev_v3] at hj0
    have hj0eq : j0n = (minFacSplit (i0n + 2)).2 - 1 := by
      have := (eval_succAt_any (ws_varAt (d := d + 11) (k := 3) (by omega))
        (ws_varAt (d := d + 11) (k := 5) (by omega)) A env10).mp es4
      rw [ev_v5, ev_v3, hj, hj0, ← vnNat_succ_eq_insert j0n] at this
      have := vnNat_injective this; omega
    have hpa := (eval_hasPairAt_any (ws_varAt (d := d + 11) (k := 4) (by omega))
      (ws_varAt (d := d + 11) (k := 2) (by omega)) hG10 A env10).mp ep1
    rw [ev_v4, ev_v2, ev_l10 (ws_b0 d), evalVar_b0_eq, hv0] at hpa
    rcases pair_mem_origCnfGraph_iff.mp hpa with ⟨k1, hk1, ha⟩
    have hv0k1 : v0n = k1 := vnNat_injective hk1
    subst hv0k1
    have hpb := (eval_hasPairAt_any (ws_varAt (d := d + 11) (k := 3) (by omega))
      (ws_varAt (d := d + 11) (k := 1) (by omega)) hG10 A env10).mp ep2
    rw [ev_v3, ev_v1, ev_l10 (ws_b0 d), evalVar_b0_eq, hj0] at hpb
    rcases pair_mem_origCnfGraph_iff.mp hpb with ⟨k2, hk2, hb⟩
    have hj0k2 : j0n = k2 := vnNat_injective hk2
    subst hj0k2
    have hres := (eval_omegaPowAddAt_any hδlim hωδ
      (ws_varAt (d := d + 11) (k := 2) (by omega))
      (ws_varAt (d := d + 11) (k := 1) (by omega))
      (ws_varAt (d := d + 11) (k := 0) (by omega)) A env10
      (origCnf v0n) (origCnf j0n) (by rw [ev_v2]; exact ha) (by rw [ev_v1]; exact hb)).mp eop
    rw [ev_v0] at hres
    rw [eval_hasPairAt_any (ws_varAt (d := d + 11) (k := 8) (by omega))
      (ws_varAt (d := d + 11) (k := 0) (by omega)) hG10 A env10]
    rw [ev_v8, ev_v0, ev_l10 (ws_b0 d), evalVar_b0_eq, hi1, hres]
    refine pair_mem_origCnfGraph_iff.mpr ⟨i0n + 1, rfl, ?_⟩
    rw [origCnf_pos i0n, hv0eq, hj0eq]

private theorem origCnf_mem_of_closed {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} (A : RankModel δ) (env : Fin d → RankModel δ)
    (G : RankModel δ)
    (hcl : Eval rankMem (origCnfClosedAt (.b .z)) (origCnfClosedAt_wellScoped (ws_b0 d)) A
      (pushEnv G env)) :
    ∀ n : ℕ, ZFSet.pair (vnNat.{0} n) (vnNat.{0} (origCnf n).val.encode) ∈ G.val := by
  have hbase_ws : WellScoped (d + 1)
      (.q (.c (zeroAt (varAt 0)) (hasPairAt (varAt 0) (varAt 0) (liftVar (.b .z))))) = true :=
    ws_q (ws_c (zeroAt_wellScoped (ws_b0 (d + 1)))
      (hasPairAt_wellScoped (ws_b0 (d + 1)) (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d))))
  have hstep_ws := origCnfStepAt_wellScoped (ws_b0 d)
  rcases (eval_c_any hbase_ws hstep_ws A (pushEnv G env)).mp hcl with ⟨hbase, hstep⟩
  have h0 : ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0) ∈ G.val := by
    rcases (eval_q_any (ws_c (zeroAt_wellScoped (ws_b0 (d + 1)))
      (hasPairAt_wellScoped (ws_b0 (d + 1)) (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d)))) A _).mp hbase
      with ⟨z0, hbd⟩
    rcases (eval_c_any (zeroAt_wellScoped (ws_b0 (d + 1)))
      (hasPairAt_wellScoped (ws_b0 (d + 1)) (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d))) A _).mp hbd
      with ⟨hz, hp⟩
    rw [eval_zeroAt_any (ws_b0 (d + 1)) A _, evalVar_b0_eq] at hz
    have hp' := (eval_hasPairAt_any (ws_b0 (d + 1)) (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d)) A _).mp hp
    rw [evalVar_b0_eq, evalVar_liftVar_eq (ws_b0 d), evalVar_b0_eq, hz] at hp'
    simpa [vnNat_zero] using hp'
  have hG10 := ws_liftBy (n := 10) (ws_b0 d)
  have hf1 := isFiniteOrdAt_wellScoped (d := d + 11) (ws_varAt (k := 9) (by omega))
  have hs1 := succAt_wellScoped (d := d + 11) (ws_varAt (k := 9) (by omega)) (ws_varAt (k := 8) (by omega))
  have hs2 := succAt_wellScoped (d := d + 11) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 7) (by omega))
  have hmfs := minFacSplitAt_wellScoped (d := d + 11) (ws_varAt (k := 7) (by omega))
    (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega))
  have hf2 := isFiniteOrdAt_wellScoped (d := d + 11) (ws_varAt (k := 4) (by omega))
  have hs3 := succAt_wellScoped (d := d + 11) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 6) (by omega))
  have hf3 := isFiniteOrdAt_wellScoped (d := d + 11) (ws_varAt (k := 3) (by omega))
  have hs4 := succAt_wellScoped (d := d + 11) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 5) (by omega))
  have hp1 := hasPairAt_wellScoped (d := d + 11) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 2) (by omega)) hG10
  have hp2 := hasPairAt_wellScoped (d := d + 11) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 1) (by omega)) hG10
  have hp3 := hasPairAt_wellScoped (d := d + 11) (ws_varAt (k := 8) (by omega)) (ws_varAt (k := 0) (by omega)) hG10
  have hop := omegaPowAddAt_wellScoped (d := d + 11) (ws_varAt (k := 2) (by omega))
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hpre := ws_c hf1 (ws_c hs1 (ws_c hs2 (ws_c hmfs (ws_c hf2 (ws_c hs3 (ws_c hf3 (ws_c hs4 (ws_c hp1 (ws_c hp2 hop)))))))))
  have himp := impF_wellScoped hpre hp3
  have hstep' := (eval_allN10_iff_any himp A (pushEnv G env)).mp hstep
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simpa [origCnf_zero, CNFOrd.zero, PreCNF.encode] using h0
      | succ i0 =>
          have hbd := minFacSplit_bounds' i0
          have hsp := minFacSplit_spec (m := i0 + 2) (by omega)
          let vn := (minFacSplit (i0 + 2)).1
          let jn := (minFacSplit (i0 + 2)).2
          let v0n := vn - 1
          let j0n := jn - 1
          have ihv := ih v0n hbd.1
          have ihj := ih j0n hbd.2
          let mk (k : ℕ) : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) k⟩
          let env10 := pushEnv (mk (origCnf (i0 + 1)).val.encode)
            (pushEnv (mk (origCnf j0n).val.encode)
              (pushEnv (mk (origCnf v0n).val.encode)
                (pushEnv (mk j0n) (pushEnv (mk v0n) (pushEnv (mk jn) (pushEnv (mk vn)
                  (pushEnv (mk (i0 + 2)) (pushEnv (mk (i0 + 1)) (pushEnv (mk i0) (pushEnv G env))))))))))
          have hres := (eval_impF_iff_any hpre hp3 A env10).mp
            (hstep' (mk i0) (mk (i0 + 1)) (mk (i0 + 2)) (mk vn) (mk jn)
              (mk v0n) (mk j0n) (mk (origCnf v0n).val.encode) (mk (origCnf j0n).val.encode)
              (mk (origCnf (i0 + 1)).val.encode))
            (by
              have c10 := ws_c hp2 hop
              have c9 := ws_c hp1 c10
              have c8 := ws_c hs4 c9
              have c7 := ws_c hf3 c8
              have c6 := ws_c hs3 c7
              have c5 := ws_c hf2 c6
              have c4 := ws_c hmfs c5
              have c3 := ws_c hs2 c4
              have c2 := ws_c hs1 c3
              refine (eval_c_any hf1 c2 A env10).mpr ⟨
                (eval_isFiniteOrdAt_any (ws_varAt (d := d + 11) (k := 9) (by omega)) A env10).mpr ⟨i0, by rw [ev_v9]⟩, ?_⟩
              refine (eval_c_any hs1 c3 A env10).mpr ⟨
                (eval_succAt_any (ws_varAt (d := d + 11) (k := 9) (by omega))
                  (ws_varAt (d := d + 11) (k := 8) (by omega)) A env10).mpr
                  (by rw [ev_v8, ev_v9]; exact vnNat_succ_eq_insert i0), ?_⟩
              refine (eval_c_any hs2 c4 A env10).mpr ⟨
                (eval_succAt_any (ws_varAt (d := d + 11) (k := 8) (by omega))
                  (ws_varAt (d := d + 11) (k := 7) (by omega)) A env10).mpr
                  (by rw [ev_v7, ev_v8]; exact vnNat_succ_eq_insert (i0 + 1)), ?_⟩
              refine (eval_c_any hmfs c5 A env10).mpr ⟨
                (eval_minFacSplitAt_any (le_of_lt hωδ)
                  (ws_varAt (d := d + 11) (k := 7) (by omega))
                  (ws_varAt (d := d + 11) (k := 6) (by omega))
                  (ws_varAt (d := d + 11) (k := 5) (by omega)) A env10 (i0 + 2) (by omega)
                  (by rw [ev_v7])).mpr ⟨by rw [ev_v6], by rw [ev_v5]⟩, ?_⟩
              refine (eval_c_any hf2 c6 A env10).mpr ⟨
                (eval_isFiniteOrdAt_any (ws_varAt (d := d + 11) (k := 4) (by omega)) A env10).mpr ⟨v0n, by rw [ev_v4]⟩, ?_⟩
              refine (eval_c_any hs3 c7 A env10).mpr ⟨
                (eval_succAt_any (ws_varAt (d := d + 11) (k := 4) (by omega))
                  (ws_varAt (d := d + 11) (k := 6) (by omega)) A env10).mpr
                  (by rw [ev_v6, ev_v4]; have hv : v0n + 1 = vn := by have := hsp.2.2.1; omega
                      rw [← hv]; exact vnNat_succ_eq_insert v0n), ?_⟩
              refine (eval_c_any hf3 c8 A env10).mpr ⟨
                (eval_isFiniteOrdAt_any (ws_varAt (d := d + 11) (k := 3) (by omega)) A env10).mpr ⟨j0n, by rw [ev_v3]⟩, ?_⟩
              refine (eval_c_any hs4 c9 A env10).mpr ⟨
                (eval_succAt_any (ws_varAt (d := d + 11) (k := 3) (by omega))
                  (ws_varAt (d := d + 11) (k := 5) (by omega)) A env10).mpr
                  (by rw [ev_v5, ev_v3]; have hj : j0n + 1 = jn := by have := hsp.2.2.2; omega
                      rw [← hj]; exact vnNat_succ_eq_insert j0n), ?_⟩
              refine (eval_c_any hp1 c10 A env10).mpr ⟨
                (eval_hasPairAt_any (ws_varAt (d := d + 11) (k := 4) (by omega))
                  (ws_varAt (d := d + 11) (k := 2) (by omega)) hG10 A env10).mpr
                  (by rw [ev_v4, ev_v2, ev_l10 (ws_b0 d), evalVar_b0_eq]; exact ihv), ?_⟩
              refine (eval_c_any hp2 hop A env10).mpr ⟨
                (eval_hasPairAt_any (ws_varAt (d := d + 11) (k := 3) (by omega))
                  (ws_varAt (d := d + 11) (k := 1) (by omega)) hG10 A env10).mpr
                  (by rw [ev_v3, ev_v1, ev_l10 (ws_b0 d), evalVar_b0_eq]; exact ihj),
                (eval_omegaPowAddAt_any hδlim hωδ
                  (ws_varAt (d := d + 11) (k := 2) (by omega))
                  (ws_varAt (d := d + 11) (k := 1) (by omega))
                  (ws_varAt (d := d + 11) (k := 0) (by omega)) A env10
                  (origCnf v0n) (origCnf j0n) (by rw [ev_v2]) (by rw [ev_v1])).mpr
                  (by rw [ev_v0]; change vnNat.{0} (origCnf (i0 + 1)).val.encode = _
                      rw [origCnf_pos i0])⟩)
          have hres' := (eval_hasPairAt_any (ws_varAt (d := d + 11) (k := 8) (by omega))
            (ws_varAt (d := d + 11) (k := 0) (by omega)) hG10 A env10).mp hres
          rw [ev_v8, ev_v0, ev_l10 (ws_b0 d), evalVar_b0_eq] at hres'
          exact hres'

/-- Pure-`{∈}` strictly positive minimal-closure recognizer for `origCnf i = c`. -/
def origCnfAt (i c : Var) : Formula :=
  .c (isFiniteOrdAt i)
    (allF (impF (origCnfClosedAt (.b .z)) (hasPairAt (liftVar i) (liftVar c) (.b .z))))

theorem origCnfAt_wellScoped {d : ℕ} {i c : Var}
    (hi : WellScopedVar d i = true) (hc : WellScopedVar d c = true) :
    WellScoped d (origCnfAt i c) = true :=
  ws_c (isFiniteOrdAt_wellScoped hi)
    (allF_wellScoped (impF_wellScoped (origCnfClosedAt_wellScoped (ws_b0 d))
      (hasPairAt_wellScoped (liftVar_wellScoped hi) (liftVar_wellScoped hc) (ws_b0 d))))

theorem origCnfAt_len_le {d : ℕ} {i c : Var}
    (hi : WellScopedVar d i = true) (hc : WellScopedVar d c = true) :
    (origCnfAt i c).len ≤ 452000 + 10100 * d := by
  unfold origCnfAt
  rw [formula_len_c, allF_len, impF_len]
  have hf := isFiniteOrdAt_len_le hi
  have hcl := origCnfClosedAt_len_le (ws_b0 d)
  have hp := hasPairAt_len_le (liftVar_wellScoped hi) (liftVar_wellScoped hc) (ws_b0 d)
  omega

theorem eval_origCnfAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {i c : Var}
    (hi : WellScopedVar d i = true) (hc : WellScopedVar d c = true)
    {h : WellScoped d (origCnfAt i c) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (origCnfAt i c) h A env ↔
      ∃ n : ℕ, (EvalVar i hi A env).val = vnNat.{0} n ∧
        (EvalVar c hc A env).val = vnNat.{0} (origCnf n).val.encode := by
  unfold origCnfAt at h ⊢
  have hf_ws := isFiniteOrdAt_wellScoped hi
  have hcl_ws := origCnfClosedAt_wellScoped (ws_b0 d)
  have hp_ws := hasPairAt_wellScoped (liftVar_wellScoped hi) (liftVar_wellScoped hc) (ws_b0 d)
  rw [eval_c_any hf_ws (allF_wellScoped (impF_wellScoped hcl_ws hp_ws)) A env,
    eval_allF_iff_any (impF_wellScoped hcl_ws hp_ws) A env]
  constructor
  · rintro ⟨hfin, hall⟩
    rcases (eval_isFiniteOrdAt_any hi A env).mp hfin with ⟨n, hn⟩
    let Gr : RankModel δ := ⟨origCnfGraph, origCnfGraph_mem_ambient hωδ⟩
    have hmem := (eval_impF_iff_any hcl_ws hp_ws A (pushEnv Gr env)).mp (hall Gr)
      (origCnfGraph_closed hδlim hωδ A env)
    have hmem' := (eval_hasPairAt_any (liftVar_wellScoped hi) (liftVar_wellScoped hc)
      (ws_b0 d) A (pushEnv Gr env)).mp hmem
    rw [evalVar_liftVar_eq hi, evalVar_liftVar_eq hc, evalVar_b0_eq, hn] at hmem'
    rcases pair_mem_origCnfGraph_iff.mp hmem' with ⟨k, hk, hck⟩
    have := vnNat_injective hk
    subst this
    exact ⟨n, hn, hck⟩
  · rintro ⟨n, hn, hcn⟩
    refine ⟨(eval_isFiniteOrdAt_any hi A env).mpr ⟨n, hn⟩, fun G => ?_⟩
    rw [eval_impF_iff_any hcl_ws hp_ws A (pushEnv G env)]
    intro hcl
    rw [eval_hasPairAt_any (liftVar_wellScoped hi) (liftVar_wellScoped hc) (ws_b0 d) A (pushEnv G env),
      evalVar_liftVar_eq hi, evalVar_liftVar_eq hc, evalVar_b0_eq, hn, hcn]
    exact origCnf_mem_of_closed hδlim hωδ A env G hcl n

/-- Pure-`{∈}` ordinal image relation `α = (origCnf i).val.toOrdinal.toZFSet`. -/
def origCnfOrdAt (i α : Var) : Formula :=
  .q (.c (origCnfAt (liftVar i) (.b .z)) (cnfToOrdAt (.b .z) (liftVar α)))

theorem origCnfOrdAt_wellScoped {d : ℕ} {i α : Var}
    (hi : WellScopedVar d i = true) (hα : WellScopedVar d α = true) :
    WellScoped d (origCnfOrdAt i α) = true :=
  ws_q (ws_c (origCnfAt_wellScoped (liftVar_wellScoped hi) (ws_b0 d))
    (cnfToOrdAt_wellScoped (ws_b0 d) (liftVar_wellScoped hα)))

theorem origCnfOrdAt_len_le {d : ℕ} {i α : Var}
    (hi : WellScopedVar d i = true) (hα : WellScopedVar d α = true) :
    (origCnfOrdAt i α).len ≤ 1880000 + 43000 * d := by
  unfold origCnfOrdAt
  rw [formula_len_q, formula_len_c]
  have h1 := origCnfAt_len_le (liftVar_wellScoped hi) (ws_b0 d)
  have h2 := cnfToOrdAt_len_le (ws_b0 d) (liftVar_wellScoped hα)
  omega

theorem eval_origCnfOrdAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (heps : eps0 < δ) {d : ℕ} {i α : Var}
    (hi : WellScopedVar d i = true) (hα : WellScopedVar d α = true)
    {h : WellScoped d (origCnfOrdAt i α) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (origCnfOrdAt i α) h A env ↔
      ∃ n : ℕ, (EvalVar i hi A env).val = vnNat.{0} n ∧
        (EvalVar α hα A env).val = (origCnf n).val.toOrdinal.toZFSet := by
  have hωδ : Ordinal.omega0 < δ := lt_trans omega0_lt_eps0 heps
  unfold origCnfOrdAt at h ⊢
  have h1_ws := origCnfAt_wellScoped (liftVar_wellScoped hi) (ws_b0 d)
  have h2_ws := cnfToOrdAt_wellScoped (ws_b0 d) (liftVar_wellScoped hα)
  rw [eval_q_any (ws_c h1_ws h2_ws) A env]
  constructor
  · rintro ⟨cr, hbd⟩
    rcases (eval_c_any h1_ws h2_ws A (pushEnv cr env)).mp hbd with ⟨h1, h2⟩
    rcases (eval_origCnfAt_any hδlim hωδ (liftVar_wellScoped hi) (ws_b0 d) A (pushEnv cr env)).mp h1
      with ⟨n, hn, hc⟩
    rw [evalVar_liftVar_eq hi] at hn
    rw [evalVar_b0_eq] at hc
    rcases (eval_cnfToOrdAt_any hδlim heps (ws_b0 d) (liftVar_wellScoped hα) A (pushEnv cr env)).mp h2
      with ⟨x, hx, hαx⟩
    rw [evalVar_b0_eq, hc] at hx
    rw [evalVar_liftVar_eq hα] at hαx
    have hxe : x = origCnf n := Subtype.ext (PreCNF.encode_injective (vnNat_injective hx).symm)
    subst hxe
    exact ⟨n, hn, hαx⟩
  · rintro ⟨n, hn, hαn⟩
    let cr : RankModel δ := ⟨vnNat.{0} (origCnf n).val.encode,
      vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) _⟩
    refine ⟨cr, (eval_c_any h1_ws h2_ws A (pushEnv cr env)).mpr ⟨?_, ?_⟩⟩
    · exact (eval_origCnfAt_any hδlim hωδ (liftVar_wellScoped hi) (ws_b0 d) A (pushEnv cr env)).mpr
        ⟨n, by rw [evalVar_liftVar_eq hi, hn], by rw [evalVar_b0_eq]⟩
    · exact (eval_cnfToOrdAt_any hδlim heps (ws_b0 d) (liftVar_wellScoped hα) A (pushEnv cr env)).mpr
        ⟨origCnf n, by rw [evalVar_b0_eq], by rw [evalVar_liftVar_eq hα, hαn]⟩

/-! ## Section 4: Component 3 — Four-Tuple Symbol Encoder `sym4CodeAt` -/

private theorem nthPrime_two : nthPrime 2 = 5 := by
  have h : Nat.count Nat.Prime 5 = 2 := by
    have h0 : ¬ Nat.Prime 0 := by decide
    have h1 : ¬ Nat.Prime 1 := by decide
    have h2 : Nat.Prime 2 := by decide
    have h3 : Nat.Prime 3 := by decide
    have h4 : ¬ Nat.Prime 4 := by decide
    simp [Nat.count_succ, Nat.count_zero, h0, h1, h2, h3, h4]
  have := Nat.nth_count (p := Nat.Prime) (n := 5) (by decide)
  rw [h] at this
  exact this

private theorem nthPrime_three : nthPrime 3 = 7 := by
  have h : Nat.count Nat.Prime 7 = 3 := by
    have h0 : ¬ Nat.Prime 0 := by decide
    have h1 : ¬ Nat.Prime 1 := by decide
    have h2 : Nat.Prime 2 := by decide
    have h3 : Nat.Prime 3 := by decide
    have h4 : ¬ Nat.Prime 4 := by decide
    have h5 : Nat.Prime 5 := by decide
    have h6 : ¬ Nat.Prime 6 := by decide
    simp [Nat.count_succ, Nat.count_zero, h0, h1, h2, h3, h4, h5, h6]
  have := Nat.nth_count (p := Nat.Prime) (n := 7) (by decide)
  rw [h] at this
  exact this

private theorem nthPrime_four : nthPrime 4 = 11 := by
  have h : Nat.count Nat.Prime 11 = 4 := by
    have h0 : ¬ Nat.Prime 0 := by decide
    have h1 : ¬ Nat.Prime 1 := by decide
    have h2 : Nat.Prime 2 := by decide
    have h3 : Nat.Prime 3 := by decide
    have h4 : ¬ Nat.Prime 4 := by decide
    have h5 : Nat.Prime 5 := by decide
    have h6 : ¬ Nat.Prime 6 := by decide
    have h7 : Nat.Prime 7 := by decide
    have h8 : ¬ Nat.Prime 8 := by decide
    have h9 : ¬ Nat.Prime 9 := by decide
    have h10 : ¬ Nat.Prime 10 := by decide
    simp [Nat.count_succ, Nat.count_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have := Nat.nth_count (p := Nat.Prime) (n := 11) (by decide)
  rw [h] at this
  exact this

theorem origEncode_four (a b c d : ℕ) :
    origEncode [a, b, c, d] + 1 = 16 * 3 ^ a * 5 ^ b * 7 ^ c * 11 ^ d := by
  rw [origEncode_succ]
  simp only [List.length_cons, List.length_nil, origEncodeProd, mul_one]
  rw [show (0 + 1 : ℕ) = 1 from rfl, show (1 + 1 : ℕ) = 2 from rfl,
    show (2 + 1 : ℕ) = 3 from rfl, show (3 + 1 : ℕ) = 4 from rfl,
    nthPrime_one, nthPrime_two, nthPrime_three, nthPrime_four]
  rw [show (2 : ℕ) ^ (0 + 1 + 1 + 1 + 1) = 16 by decide]
  simp only [mul_assoc]

def constPowAt (k : ℕ) (e out : Var) : Formula :=
  .q (.c (smallNatAt k (.b .z)) (powAt (.b .z) (liftVar e) (liftVar out)))

private theorem constPowAt_ws (k : ℕ) {d : ℕ} {e out : Var}
    (he : WellScopedVar d e = true) (ho : WellScopedVar d out = true) :
    WellScoped d (constPowAt k e out) = true :=
  ws_q (ws_c (smallNatAt_wellScoped k (ws_b0 d))
    (powAt_wellScoped (ws_b0 d) (liftVar_wellScoped he) (liftVar_wellScoped ho)))

private theorem constPowAt_len_le (k : ℕ) {d : ℕ} {e out : Var}
    (he : WellScopedVar d e = true) (ho : WellScopedVar d out = true) :
    (constPowAt k e out).len ≤ 7500 + 65 * k + 220 * d := by
  unfold constPowAt
  rw [formula_len_q, formula_len_c]
  have h1 := smallNatAt_len_le k (ws_b0 d)
  have h2 := powAt_len_le (ws_b0 d) (liftVar_wellScoped he) (liftVar_wellScoped ho)
  omega

private theorem eval_constPowAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (k : ℕ) {d : ℕ} {e out : Var}
    (he : WellScopedVar d e = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (constPowAt k e out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (en : ℕ)
    (heval : (EvalVar e he A env).val = vnNat.{0} en) :
    Eval rankMem (constPowAt k e out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (k ^ en) := by
  unfold constPowAt at h ⊢
  have h1_ws := smallNatAt_wellScoped k (ws_b0 d)
  have h2_ws := powAt_wellScoped (ws_b0 d) (liftVar_wellScoped he) (liftVar_wellScoped ho)
  rw [eval_q_any (ws_c h1_ws h2_ws) A env]
  constructor
  · rintro ⟨kr, hbd⟩
    rcases (eval_c_any h1_ws h2_ws A (pushEnv kr env)).mp hbd with ⟨hk, hp⟩
    have hkeq := (eval_smallNatAt_rankMem_iff hωδ k (ws_b0 d) A (pushEnv kr env)).mp hk
    rw [evalVar_b0_eq] at hkeq
    have hpeq := (eval_powAt_any hωδ (ws_b0 d) (liftVar_wellScoped he) (liftVar_wellScoped ho)
      A (pushEnv kr env) k en (by rw [evalVar_b0_eq, hkeq])
      (by rw [evalVar_liftVar_eq he, heval])).mp hp
    rwa [evalVar_liftVar_eq ho] at hpeq
  · intro hoVal
    let kr : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hωδ k⟩
    refine ⟨kr, (eval_c_any h1_ws h2_ws A (pushEnv kr env)).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ k (ws_b0 d) A (pushEnv kr env)).mpr (by rw [evalVar_b0_eq]),
      (eval_powAt_any hωδ (ws_b0 d) (liftVar_wellScoped he) (liftVar_wellScoped ho)
        A (pushEnv kr env) k en (by rw [evalVar_b0_eq])
        (by rw [evalVar_liftVar_eq he, heval])).mpr (by rw [evalVar_liftVar_eq ho, hoVal])⟩⟩

def mulConst16At (vx out : Var) : Formula :=
  .q (.c (smallNatAt 16 (.b .z)) (mulAt (.b .z) (liftVar vx) (liftVar out)))

private theorem mulConst16At_ws {d : ℕ} {vx out : Var}
    (hx : WellScopedVar d vx = true) (ho : WellScopedVar d out = true) :
    WellScoped d (mulConst16At vx out) = true :=
  ws_q (ws_c (smallNatAt_wellScoped 16 (ws_b0 d))
    (mulAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)))

private theorem mulConst16At_len_le {d : ℕ} {vx out : Var}
    (hx : WellScopedVar d vx = true) (ho : WellScopedVar d out = true) :
    (mulConst16At vx out).len ≤ 5300 + 130 * d := by
  unfold mulConst16At
  rw [formula_len_q, formula_len_c]
  have h1 := smallNatAt_len_le 16 (ws_b0 d)
  have h2 := mulAt_len_le (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)
  omega

private theorem eval_mulConst16At_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {vx out : Var}
    (hx : WellScopedVar d vx = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (mulConst16At vx out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (xn : ℕ)
    (hxval : (EvalVar vx hx A env).val = vnNat.{0} xn) :
    Eval rankMem (mulConst16At vx out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (16 * xn) := by
  unfold mulConst16At at h ⊢
  have h1_ws := smallNatAt_wellScoped 16 (ws_b0 d)
  have h2_ws := mulAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)
  rw [eval_q_any (ws_c h1_ws h2_ws) A env]
  constructor
  · rintro ⟨kr, hbd⟩
    rcases (eval_c_any h1_ws h2_ws A (pushEnv kr env)).mp hbd with ⟨hk, hm⟩
    have hkeq := (eval_smallNatAt_rankMem_iff hωδ 16 (ws_b0 d) A (pushEnv kr env)).mp hk
    rw [evalVar_b0_eq] at hkeq
    have hmeq := (eval_mulAt_any hωδ (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)
      A (pushEnv kr env) 16 xn (by rw [evalVar_b0_eq, hkeq])
      (by rw [evalVar_liftVar_eq hx, hxval])).mp hm
    rwa [evalVar_liftVar_eq ho] at hmeq
  · intro hoVal
    let kr : RankModel δ := ⟨vnNat.{0} 16, vnNat_mem_vonNeumann_of_omega0_le hωδ 16⟩
    refine ⟨kr, (eval_c_any h1_ws h2_ws A (pushEnv kr env)).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ 16 (ws_b0 d) A (pushEnv kr env)).mpr (by rw [evalVar_b0_eq]),
      (eval_mulAt_any hωδ (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)
        A (pushEnv kr env) 16 xn (by rw [evalVar_b0_eq])
        (by rw [evalVar_liftVar_eq hx, hxval])).mpr (by rw [evalVar_liftVar_eq ho, hoVal])⟩⟩

/-- Pure-`{∈}` four-tuple symbol encoder `out = origEncode [a, b, c, d]`. -/
def sym4CodeAt (a b c d out : Var) : Formula :=
  exN 5 -- t0=4 (3^a), t1=3 (5^b), t2=2 (7^c), t3=1 (11^d), t4=0 (out+1)
    (.c (constPowAt 3 (liftBy 5 a) (varAt 4))
      (.c (constPowAt 5 (liftBy 5 b) (varAt 3))
        (.c (constPowAt 7 (liftBy 5 c) (varAt 2))
          (.c (constPowAt 11 (liftBy 5 d) (varAt 1))
            (.c (succAt (liftBy 5 out) (varAt 0))
              (exN 3 -- u1=2 (16*t0), u2=1 (u1*t1), u3=0 (u2*t2)
                (.c (mulConst16At (varAt 7) (varAt 2))
                  (.c (mulAt (varAt 2) (varAt 6) (varAt 1))
                    (.c (mulAt (varAt 1) (varAt 5) (varAt 0))
                      (mulAt (varAt 0) (varAt 4) (varAt 3)))))))))))

theorem sym4CodeAt_wellScoped {d : ℕ} {a b c d' out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (hc : WellScopedVar d c = true) (hd : WellScopedVar d d' = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (sym4CodeAt a b c d' out) = true := by
  unfold sym4CodeAt
  apply ws_exN (n := 5)
  exact ws_c (constPowAt_ws 3 (ws_liftBy (n := 5) ha) (ws_varAt (by omega)))
    (ws_c (constPowAt_ws 5 (ws_liftBy (n := 5) hb) (ws_varAt (by omega)))
      (ws_c (constPowAt_ws 7 (ws_liftBy (n := 5) hc) (ws_varAt (by omega)))
        (ws_c (constPowAt_ws 11 (ws_liftBy (n := 5) hd) (ws_varAt (by omega)))
          (ws_c (succAt_wellScoped (ws_liftBy (n := 5) ho) (ws_varAt (by omega)))
            (ws_exN (n := 3)
              (ws_c (mulConst16At_ws (ws_varAt (by omega)) (ws_varAt (by omega)))
                (ws_c (mulAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                  (ws_c (mulAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                    (mulAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))))))))))

theorem sym4CodeAt_len_le {d : ℕ} {a b c d' out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (hc : WellScopedVar d c = true) (hd : WellScopedVar d d' = true)
    (ho : WellScopedVar d out = true) :
    (sym4CodeAt a b c d' out).len ≤ 58000 + 1450 * d := by
  unfold sym4CodeAt
  simp only [exN_len, formula_len_c]
  have hp3 := constPowAt_len_le 3 (ws_liftBy (n := 5) ha) (ws_varAt (d := d + 5) (k := 4) (by omega))
  have hp5 := constPowAt_len_le 5 (ws_liftBy (n := 5) hb) (ws_varAt (d := d + 5) (k := 3) (by omega))
  have hp7 := constPowAt_len_le 7 (ws_liftBy (n := 5) hc) (ws_varAt (d := d + 5) (k := 2) (by omega))
  have hp11 := constPowAt_len_le 11 (ws_liftBy (n := 5) hd) (ws_varAt (d := d + 5) (k := 1) (by omega))
  have hs := succAt_len_le (ws_liftBy (n := 5) ho) (ws_varAt (d := d + 5) (k := 0) (by omega))
  have hm16 := mulConst16At_len_le (ws_varAt (d := d + 8) (k := 7) (by omega)) (ws_varAt (d := d + 8) (k := 2) (by omega))
  have hm1 := mulAt_len_le (ws_varAt (d := d + 8) (k := 2) (by omega))
    (ws_varAt (d := d + 8) (k := 6) (by omega)) (ws_varAt (d := d + 8) (k := 1) (by omega))
  have hm2 := mulAt_len_le (ws_varAt (d := d + 8) (k := 1) (by omega))
    (ws_varAt (d := d + 8) (k := 5) (by omega)) (ws_varAt (d := d + 8) (k := 0) (by omega))
  have hm3 := mulAt_len_le (ws_varAt (d := d + 8) (k := 0) (by omega))
    (ws_varAt (d := d + 8) (k := 4) (by omega)) (ws_varAt (d := d + 8) (k := 3) (by omega))
  omega

theorem eval_sym4CodeAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {a b c d' out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (hc : WellScopedVar d c = true) (hd : WellScopedVar d d' = true)
    (ho : WellScopedVar d out = true) {h : WellScoped d (sym4CodeAt a b c d' out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (an bn cn dn : ℕ)
    (hav : (EvalVar a ha A env).val = vnNat.{0} an)
    (hbv : (EvalVar b hb A env).val = vnNat.{0} bn)
    (hcv : (EvalVar c hc A env).val = vnNat.{0} cn)
    (hdv : (EvalVar d' hd A env).val = vnNat.{0} dn) :
    Eval rankMem (sym4CodeAt a b c d' out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (origEncode [an, bn, cn, dn]) := by
  unfold sym4CodeAt at h ⊢
  have hp3_ws := constPowAt_ws 3 (ws_liftBy (n := 5) ha) (ws_varAt (d := d + 5) (k := 4) (by omega))
  have hp5_ws := constPowAt_ws 5 (ws_liftBy (n := 5) hb) (ws_varAt (d := d + 5) (k := 3) (by omega))
  have hp7_ws := constPowAt_ws 7 (ws_liftBy (n := 5) hc) (ws_varAt (d := d + 5) (k := 2) (by omega))
  have hp11_ws := constPowAt_ws 11 (ws_liftBy (n := 5) hd) (ws_varAt (d := d + 5) (k := 1) (by omega))
  have hs_ws := succAt_wellScoped (ws_liftBy (n := 5) ho) (ws_varAt (d := d + 5) (k := 0) (by omega))
  have hm16_ws := mulConst16At_ws (ws_varAt (d := d + 8) (k := 7) (by omega)) (ws_varAt (d := d + 8) (k := 2) (by omega))
  have hm1_ws := mulAt_relWellScoped2 (ws_varAt (d := d + 8) (k := 2) (by omega))
    (ws_varAt (d := d + 8) (k := 6) (by omega)) (ws_varAt (d := d + 8) (k := 1) (by omega))
  have hm2_ws := mulAt_relWellScoped2 (ws_varAt (d := d + 8) (k := 1) (by omega))
    (ws_varAt (d := d + 8) (k := 5) (by omega)) (ws_varAt (d := d + 8) (k := 0) (by omega))
  have hm3_ws := mulAt_relWellScoped2 (ws_varAt (d := d + 8) (k := 0) (by omega))
    (ws_varAt (d := d + 8) (k := 4) (by omega)) (ws_varAt (d := d + 8) (k := 3) (by omega))
  have hin_ws := ws_c hm16_ws (ws_c hm1_ws (ws_c hm2_ws hm3_ws))
  have hbody_ws := ws_c hp3_ws (ws_c hp5_ws (ws_c hp7_ws (ws_c hp11_ws (ws_c hs_ws (ws_exN (n := 3) hin_ws)))))
  rw [eval_exN5_any hbody_ws A env]
  constructor
  · rintro ⟨t0, t1, t2, t3, t4, hbd⟩
    let env5 := pushEnv t4 (pushEnv t3 (pushEnv t2 (pushEnv t1 (pushEnv t0 env))))
    rw [eval_c_any hp3_ws (ws_c hp5_ws (ws_c hp7_ws (ws_c hp11_ws (ws_c hs_ws (ws_exN (n := 3) hin_ws))))) A env5] at hbd; rcases hbd with ⟨ep3, hbd⟩
    rw [eval_c_any hp5_ws (ws_c hp7_ws (ws_c hp11_ws (ws_c hs_ws (ws_exN (n := 3) hin_ws)))) A env5] at hbd; rcases hbd with ⟨ep5, hbd⟩
    rw [eval_c_any hp7_ws (ws_c hp11_ws (ws_c hs_ws (ws_exN (n := 3) hin_ws))) A env5] at hbd; rcases hbd with ⟨ep7, hbd⟩
    rw [eval_c_any hp11_ws (ws_c hs_ws (ws_exN (n := 3) hin_ws)) A env5] at hbd; rcases hbd with ⟨ep11, hbd⟩
    rw [eval_c_any hs_ws (ws_exN (n := 3) hin_ws) A env5] at hbd; rcases hbd with ⟨es, hin⟩
    have ht0 := (eval_constPowAt_any hωδ 3 (ws_liftBy (n := 5) ha) (ws_varAt (by omega)) A env5 an
      (by rw [ev_l5 ha, hav])).mp ep3; rw [ev_v4] at ht0
    have ht1 := (eval_constPowAt_any hωδ 5 (ws_liftBy (n := 5) hb) (ws_varAt (by omega)) A env5 bn
      (by rw [ev_l5 hb, hbv])).mp ep5; rw [ev_v3] at ht1
    have ht2 := (eval_constPowAt_any hωδ 7 (ws_liftBy (n := 5) hc) (ws_varAt (by omega)) A env5 cn
      (by rw [ev_l5 hc, hcv])).mp ep7; rw [ev_v2] at ht2
    have ht3 := (eval_constPowAt_any hωδ 11 (ws_liftBy (n := 5) hd) (ws_varAt (by omega)) A env5 dn
      (by rw [ev_l5 hd, hdv])).mp ep11; rw [ev_v1] at ht3
    have hs' := (eval_succAt_any (ws_liftBy (n := 5) ho) (ws_varAt (by omega)) A env5).mp es
    rw [ev_v0, ev_l5 ho] at hs'
    rcases (eval_exN3_any hin_ws A env5).mp hin with ⟨u1, u2, u3, hmul⟩
    let env8 := pushEnv u3 (pushEnv u2 (pushEnv u1 env5))
    rw [eval_c_any hm16_ws (ws_c hm1_ws (ws_c hm2_ws hm3_ws)) A env8] at hmul; rcases hmul with ⟨em16, hmul⟩
    rw [eval_c_any hm1_ws (ws_c hm2_ws hm3_ws) A env8] at hmul; rcases hmul with ⟨em1, hmul⟩
    rw [eval_c_any hm2_ws hm3_ws A env8] at hmul; rcases hmul with ⟨em2, em3⟩
    have hu1 := (eval_mulConst16At_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) A env8 (3 ^ an)
      (by rw [ev_v7]; exact ht0)).mp em16; rw [ev_v2] at hu1
    have hu2 := (eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      A env8 (16 * 3 ^ an) (5 ^ bn) (by rw [ev_v2]; exact hu1) (by rw [ev_v6]; exact ht1)).mp em1
    rw [ev_v1] at hu2
    have hu3 := (eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      A env8 (16 * 3 ^ an * 5 ^ bn) (7 ^ cn) (by rw [ev_v1]; exact hu2) (by rw [ev_v5]; exact ht2)).mp em2
    rw [ev_v0] at hu3
    have ht4 := (eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
      A env8 (16 * 3 ^ an * 5 ^ bn * 7 ^ cn) (11 ^ dn) (by rw [ev_v0]; exact hu3) (by rw [ev_v4]; exact ht3)).mp em3
    rw [ev_v3] at ht4
    rw [← origEncode_four an bn cn dn, vnNat_succ_eq_insert (origEncode [an, bn, cn, dn])] at ht4
    have heq_ins : insert (EvalVar out ho A env).val (EvalVar out ho A env).val =
        insert (vnNat.{0} (origEncode [an, bn, cn, dn])) (vnNat.{0} (origEncode [an, bn, cn, dn])) :=
      hs'.symm.trans ht4
    have hx := insert_self_eq_vnNat_succ_inj heq_ins
    exact hx
  · intro hoVal
    let mk (k : ℕ) : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hωδ k⟩
    let t0 := mk (3 ^ an)
    let t1 := mk (5 ^ bn)
    let t2 := mk (7 ^ cn)
    let t3 := mk (11 ^ dn)
    let t4 := mk (origEncode [an, bn, cn, dn] + 1)
    let env5 := pushEnv t4 (pushEnv t3 (pushEnv t2 (pushEnv t1 (pushEnv t0 env))))
    refine ⟨t0, t1, t2, t3, t4, ?_⟩
    refine (eval_c_any hp3_ws (ws_c hp5_ws (ws_c hp7_ws (ws_c hp11_ws (ws_c hs_ws (ws_exN (n := 3) hin_ws))))) A env5).mpr ⟨
      (eval_constPowAt_any hωδ 3 (ws_liftBy (n := 5) ha) (ws_varAt (by omega)) A env5 an
        (by rw [ev_l5 ha, hav])).mpr (by rw [ev_v4]), ?_⟩
    refine (eval_c_any hp5_ws (ws_c hp7_ws (ws_c hp11_ws (ws_c hs_ws (ws_exN (n := 3) hin_ws)))) A env5).mpr ⟨
      (eval_constPowAt_any hωδ 5 (ws_liftBy (n := 5) hb) (ws_varAt (by omega)) A env5 bn
        (by rw [ev_l5 hb, hbv])).mpr (by rw [ev_v3]), ?_⟩
    refine (eval_c_any hp7_ws (ws_c hp11_ws (ws_c hs_ws (ws_exN (n := 3) hin_ws))) A env5).mpr ⟨
      (eval_constPowAt_any hωδ 7 (ws_liftBy (n := 5) hc) (ws_varAt (by omega)) A env5 cn
        (by rw [ev_l5 hc, hcv])).mpr (by rw [ev_v2]), ?_⟩
    refine (eval_c_any hp11_ws (ws_c hs_ws (ws_exN (n := 3) hin_ws)) A env5).mpr ⟨
      (eval_constPowAt_any hωδ 11 (ws_liftBy (n := 5) hd) (ws_varAt (by omega)) A env5 dn
        (by rw [ev_l5 hd, hdv])).mpr (by rw [ev_v1]), ?_⟩
    refine (eval_c_any hs_ws (ws_exN (n := 3) hin_ws) A env5).mpr ⟨
      (eval_succAt_any (ws_liftBy (n := 5) ho) (ws_varAt (by omega)) A env5).mpr
        (by rw [ev_v0, ev_l5 ho, hoVal]; exact vnNat_succ_eq_insert _), ?_⟩
    let u1 := mk (16 * 3 ^ an)
    let u2 := mk (16 * 3 ^ an * 5 ^ bn)
    let u3 := mk (16 * 3 ^ an * 5 ^ bn * 7 ^ cn)
    let env8 := pushEnv u3 (pushEnv u2 (pushEnv u1 env5))
    refine (eval_exN3_any hin_ws A env5).mpr ⟨u1, u2, u3, ?_⟩
    refine (eval_c_any hm16_ws (ws_c hm1_ws (ws_c hm2_ws hm3_ws)) A env8).mpr ⟨
      (eval_mulConst16At_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) A env8 (3 ^ an)
        (by rw [ev_v7])).mpr (by rw [ev_v2]), ?_⟩
    refine (eval_c_any hm1_ws (ws_c hm2_ws hm3_ws) A env8).mpr ⟨
      (eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        A env8 (16 * 3 ^ an) (5 ^ bn) (by rw [ev_v2]) (by rw [ev_v6])).mpr (by rw [ev_v1]), ?_⟩
    refine (eval_c_any hm2_ws hm3_ws A env8).mpr ⟨
      (eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        A env8 (16 * 3 ^ an * 5 ^ bn) (7 ^ cn) (by rw [ev_v1]) (by rw [ev_v5])).mpr (by rw [ev_v0]),
      (eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        A env8 (16 * 3 ^ an * 5 ^ bn * 7 ^ cn) (11 ^ dn) (by rw [ev_v0]) (by rw [ev_v4])).mpr
        (by rw [ev_v3]; exact congrArg vnNat.{0} (origEncode_four an bn cn dn))⟩
where
  insert_self_eq_vnNat_succ_inj {x y : ZFSet.{0}} (h : insert x x = insert y y) : x = y := by
    have hx : x ∈ y ∨ x = y := (ZFSet.mem_insert_iff.mp (h ▸ ZFSet.mem_insert x x)).symm
    have hy : y ∈ x ∨ y = x := (ZFSet.mem_insert_iff.mp (h.symm ▸ ZFSet.mem_insert y y)).symm
    rcases hx with hxy | hxy
    · rcases hy with hyx | hyx
      · exact False.elim (lt_asymm (ZFSet.rank_lt_of_mem hxy) (ZFSet.rank_lt_of_mem hyx))
      · exact hyx.symm
    · exact hxy

/-- Pure-`{∈}` encoder for a constant 4-tuple symbol code `origEncode [a, b, c, d]`. -/
def symConstCodeAt (a b c d : ℕ) (out : Var) : Formula :=
  exN 4 (.c (smallNatAt a (varAt 3))
    (.c (smallNatAt b (varAt 2))
      (.c (smallNatAt c (varAt 1))
        (.c (smallNatAt d (varAt 0))
          (sym4CodeAt (varAt 3) (varAt 2) (varAt 1) (varAt 0) (liftBy 4 out))))))

theorem symConstCodeAt_wellScoped (a b c d : ℕ) {dp : ℕ} {out : Var}
    (ho : WellScopedVar dp out = true) :
    WellScoped dp (symConstCodeAt a b c d out) = true :=
  ws_exN (n := 4) (ws_c (smallNatAt_wellScoped a (ws_varAt (by omega)))
    (ws_c (smallNatAt_wellScoped b (ws_varAt (by omega)))
      (ws_c (smallNatAt_wellScoped c (ws_varAt (by omega)))
        (ws_c (smallNatAt_wellScoped d (ws_varAt (by omega)))
          (sym4CodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))
            (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) ho))))))

theorem symConstCodeAt_len_le (a b c d : ℕ) {dp : ℕ} {out : Var}
    (ho : WellScopedVar dp out = true) :
    (symConstCodeAt a b c d out).len ≤ 65000 + 65 * (a + b + c + d) + 1500 * dp := by
  unfold symConstCodeAt
  simp only [exN_len, formula_len_c]
  have h1 := smallNatAt_len_le a (ws_varAt (d := dp + 4) (k := 3) (by omega))
  have h2 := smallNatAt_len_le b (ws_varAt (d := dp + 4) (k := 2) (by omega))
  have h3 := smallNatAt_len_le c (ws_varAt (d := dp + 4) (k := 1) (by omega))
  have h4 := smallNatAt_len_le d (ws_varAt (d := dp + 4) (k := 0) (by omega))
  have h5 := sym4CodeAt_len_le (ws_varAt (d := dp + 4) (k := 3) (by omega))
    (ws_varAt (d := dp + 4) (k := 2) (by omega))
    (ws_varAt (d := dp + 4) (k := 1) (by omega))
    (ws_varAt (d := dp + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) ho)
  omega

theorem eval_symConstCodeAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (a b c d : ℕ) {dp : ℕ} {out : Var} (ho : WellScopedVar dp out = true)
    {h : WellScoped dp (symConstCodeAt a b c d out) = true}
    (A : RankModel δ) (env : Fin dp → RankModel δ) :
    Eval rankMem (symConstCodeAt a b c d out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (origEncode [a, b, c, d]) := by
  unfold symConstCodeAt at h ⊢
  have h1 := smallNatAt_wellScoped a (ws_varAt (d := dp + 4) (k := 3) (by omega))
  have h2 := smallNatAt_wellScoped b (ws_varAt (d := dp + 4) (k := 2) (by omega))
  have h3 := smallNatAt_wellScoped c (ws_varAt (d := dp + 4) (k := 1) (by omega))
  have h4 := smallNatAt_wellScoped d (ws_varAt (d := dp + 4) (k := 0) (by omega))
  have h5 := sym4CodeAt_wellScoped (ws_varAt (d := dp + 4) (k := 3) (by omega))
    (ws_varAt (d := dp + 4) (k := 2) (by omega))
    (ws_varAt (d := dp + 4) (k := 1) (by omega))
    (ws_varAt (d := dp + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) ho)
  have hbd_ws := ws_c h1 (ws_c h2 (ws_c h3 (ws_c h4 h5)))
  rw [eval_exN4_any hbd_ws A env]
  constructor
  · rintro ⟨va, vb, vc, vd, hbd⟩
    let env4 := pushEnv vd (pushEnv vc (pushEnv vb (pushEnv va env)))
    rw [eval_c_any h1 (ws_c h2 (ws_c h3 (ws_c h4 h5))) A env4] at hbd; rcases hbd with ⟨ea, hbd⟩
    rw [eval_c_any h2 (ws_c h3 (ws_c h4 h5)) A env4] at hbd; rcases hbd with ⟨eb, hbd⟩
    rw [eval_c_any h3 (ws_c h4 h5) A env4] at hbd; rcases hbd with ⟨ec, hbd⟩
    rw [eval_c_any h4 h5 A env4] at hbd; rcases hbd with ⟨ed, e5⟩
    have ha' := (eval_smallNatAt_rankMem_iff hωδ a (ws_varAt (by omega)) A env4).mp ea; rw [ev_v3] at ha'
    have hb' := (eval_smallNatAt_rankMem_iff hωδ b (ws_varAt (by omega)) A env4).mp eb; rw [ev_v2] at hb'
    have hc' := (eval_smallNatAt_rankMem_iff hωδ c (ws_varAt (by omega)) A env4).mp ec; rw [ev_v1] at hc'
    have hd' := (eval_smallNatAt_rankMem_iff hωδ d (ws_varAt (by omega)) A env4).mp ed; rw [ev_v0] at hd'
    have hres := (eval_sym4CodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) ho) A env4 a b c d
      (by rw [ev_v3]; exact ha') (by rw [ev_v2]; exact hb')
      (by rw [ev_v1]; exact hc') (by rw [ev_v0]; exact hd')).mp e5
    rwa [ev_l4 ho] at hres
  · intro hoVal
    let mk (k : ℕ) : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hωδ k⟩
    let env4 := pushEnv (mk d) (pushEnv (mk c) (pushEnv (mk b) (pushEnv (mk a) env)))
    refine ⟨mk a, mk b, mk c, mk d, ?_⟩
    refine (eval_c_any h1 (ws_c h2 (ws_c h3 (ws_c h4 h5))) A env4).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ a (ws_varAt (by omega)) A env4).mpr (by rw [ev_v3]), ?_⟩
    refine (eval_c_any h2 (ws_c h3 (ws_c h4 h5)) A env4).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ b (ws_varAt (by omega)) A env4).mpr (by rw [ev_v2]), ?_⟩
    refine (eval_c_any h3 (ws_c h4 h5) A env4).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ c (ws_varAt (by omega)) A env4).mpr (by rw [ev_v1]), ?_⟩
    refine (eval_c_any h4 h5 A env4).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ d (ws_varAt (by omega)) A env4).mpr (by rw [ev_v0]),
      (eval_sym4CodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) ho) A env4 a b c d
        (by rw [ev_v3]) (by rw [ev_v2]) (by rw [ev_v1]) (by rw [ev_v0])).mpr
        (by rw [ev_l4 ho, hoVal])⟩

/-- Encoder for `origEncode [a, b, i, 0]` (used for `.const i` and `.var i`). -/
def symTag1CodeAt (a b : ℕ) (i out : Var) : Formula :=
  exN 3 (.c (smallNatAt a (varAt 2))
    (.c (smallNatAt b (varAt 1))
      (.c (zeroAt (varAt 0))
        (sym4CodeAt (varAt 2) (varAt 1) (liftBy 3 i) (varAt 0) (liftBy 3 out)))))

theorem symTag1CodeAt_ws (a b : ℕ) {d : ℕ} {i out : Var}
    (hi : WellScopedVar d i = true) (ho : WellScopedVar d out = true) :
    WellScoped d (symTag1CodeAt a b i out) = true :=
  ws_exN (n := 3) (ws_c (smallNatAt_wellScoped a (ws_varAt (by omega)))
    (ws_c (smallNatAt_wellScoped b (ws_varAt (by omega)))
      (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
        (sym4CodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_liftBy (n := 3) hi) (ws_varAt (by omega)) (ws_liftBy (n := 3) ho)))))

theorem symTag1CodeAt_len_le (a b : ℕ) {d : ℕ} {i out : Var}
    (hi : WellScopedVar d i = true) (ho : WellScopedVar d out = true) :
    (symTag1CodeAt a b i out).len ≤ 64000 + 65 * (a + b) + 1500 * d := by
  unfold symTag1CodeAt
  simp only [exN_len, formula_len_c]
  have h1 := smallNatAt_len_le a (ws_varAt (d := d + 3) (k := 2) (by omega))
  have h2 := smallNatAt_len_le b (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h3 := zeroAt_len_le (ws_varAt (d := d + 3) (k := 0) (by omega))
  have h4 := sym4CodeAt_len_le (ws_varAt (d := d + 3) (k := 2) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
    (ws_liftBy (n := 3) hi) (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_liftBy (n := 3) ho)
  omega

theorem eval_symTag1CodeAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (a b : ℕ) {d : ℕ} {i out : Var}
    (hi : WellScopedVar d i = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (symTag1CodeAt a b i out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (in_ : ℕ)
    (hival : (EvalVar i hi A env).val = vnNat.{0} in_) :
    Eval rankMem (symTag1CodeAt a b i out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (origEncode [a, b, in_, 0]) := by
  unfold symTag1CodeAt at h ⊢
  have h1 := smallNatAt_wellScoped a (ws_varAt (d := d + 3) (k := 2) (by omega))
  have h2 := smallNatAt_wellScoped b (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h3 := zeroAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))
  have h4 := sym4CodeAt_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
    (ws_liftBy (n := 3) hi) (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_liftBy (n := 3) ho)
  have hbd_ws := ws_c h1 (ws_c h2 (ws_c h3 h4))
  rw [eval_exN3_any hbd_ws A env]
  constructor
  · rintro ⟨va, vb, vz, hbd⟩
    let env3 := pushEnv vz (pushEnv vb (pushEnv va env))
    rw [eval_c_any h1 (ws_c h2 (ws_c h3 h4)) A env3] at hbd; rcases hbd with ⟨ea, hbd⟩
    rw [eval_c_any h2 (ws_c h3 h4) A env3] at hbd; rcases hbd with ⟨eb, hbd⟩
    rw [eval_c_any h3 h4 A env3] at hbd; rcases hbd with ⟨ez, e4⟩
    have ha' := (eval_smallNatAt_rankMem_iff hωδ a (ws_varAt (by omega)) A env3).mp ea; rw [ev_v2] at ha'
    have hb' := (eval_smallNatAt_rankMem_iff hωδ b (ws_varAt (by omega)) A env3).mp eb; rw [ev_v1] at hb'
    have hz' := (eval_zeroAt_any (ws_varAt (by omega)) A env3).mp ez; rw [ev_v0, ← vnNat_zero] at hz'
    have hres := (eval_sym4CodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_liftBy (n := 3) hi) (ws_varAt (by omega)) (ws_liftBy (n := 3) ho) A env3 a b in_ 0
      (by rw [ev_v2]; exact ha') (by rw [ev_v1]; exact hb')
      (by rw [ev_l3 hi, hival]) (by rw [ev_v0]; exact hz')).mp e4
    rwa [ev_l3 ho] at hres
  · intro hoVal
    let mk (k : ℕ) : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hωδ k⟩
    let env3 := pushEnv (mk 0) (pushEnv (mk b) (pushEnv (mk a) env))
    refine ⟨mk a, mk b, mk 0, ?_⟩
    refine (eval_c_any h1 (ws_c h2 (ws_c h3 h4)) A env3).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ a (ws_varAt (by omega)) A env3).mpr (by rw [ev_v2]), ?_⟩
    refine (eval_c_any h2 (ws_c h3 h4) A env3).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ b (ws_varAt (by omega)) A env3).mpr (by rw [ev_v1]), ?_⟩
    refine (eval_c_any h3 h4 A env3).mpr ⟨
      (eval_zeroAt_any (ws_varAt (by omega)) A env3).mpr (by rw [ev_v0]; exact vnNat_zero),
      (eval_sym4CodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 3) hi) (ws_varAt (by omega)) (ws_liftBy (n := 3) ho) A env3 a b in_ 0
        (by rw [ev_v2]) (by rw [ev_v1]) (by rw [ev_l3 hi, hival]) (by rw [ev_v0])).mpr
        (by rw [ev_l3 ho, hoVal])⟩

/-- Encoder for `origEncode [a, b, i, ar]` (used for `.func ar i` and `.rel ar i`). -/
def symTag2CodeAt (a b : ℕ) (i ar out : Var) : Formula :=
  exN 2 (.c (smallNatAt a (varAt 1))
    (.c (smallNatAt b (varAt 0))
      (sym4CodeAt (varAt 1) (varAt 0) (liftBy 2 i) (liftBy 2 ar) (liftBy 2 out))))

theorem symTag2CodeAt_ws (a b : ℕ) {d : ℕ} {i ar out : Var}
    (hi : WellScopedVar d i = true) (har : WellScopedVar d ar = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (symTag2CodeAt a b i ar out) = true :=
  ws_exN (n := 2) (ws_c (smallNatAt_wellScoped a (ws_varAt (by omega)))
    (ws_c (smallNatAt_wellScoped b (ws_varAt (by omega)))
      (sym4CodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 2) hi) (ws_liftBy (n := 2) har) (ws_liftBy (n := 2) ho))))

theorem symTag2CodeAt_len_le (a b : ℕ) {d : ℕ} {i ar out : Var}
    (hi : WellScopedVar d i = true) (har : WellScopedVar d ar = true)
    (ho : WellScopedVar d out = true) :
    (symTag2CodeAt a b i ar out).len ≤ 63000 + 65 * (a + b) + 1500 * d := by
  unfold symTag2CodeAt
  simp only [exN_len, formula_len_c]
  have h1 := smallNatAt_len_le a (ws_varAt (d := d + 2) (k := 1) (by omega))
  have h2 := smallNatAt_len_le b (ws_varAt (d := d + 2) (k := 0) (by omega))
  have h3 := sym4CodeAt_len_le (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_varAt (d := d + 2) (k := 0) (by omega))
    (ws_liftBy (n := 2) hi) (ws_liftBy (n := 2) har) (ws_liftBy (n := 2) ho)
  omega

theorem eval_symTag2CodeAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (a b : ℕ) {d : ℕ} {i ar out : Var}
    (hi : WellScopedVar d i = true) (har : WellScopedVar d ar = true)
    (ho : WellScopedVar d out = true) {h : WellScoped d (symTag2CodeAt a b i ar out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (in_ arn : ℕ)
    (hival : (EvalVar i hi A env).val = vnNat.{0} in_)
    (harval : (EvalVar ar har A env).val = vnNat.{0} arn) :
    Eval rankMem (symTag2CodeAt a b i ar out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (origEncode [a, b, in_, arn]) := by
  unfold symTag2CodeAt at h ⊢
  have h1 := smallNatAt_wellScoped a (ws_varAt (d := d + 2) (k := 1) (by omega))
  have h2 := smallNatAt_wellScoped b (ws_varAt (d := d + 2) (k := 0) (by omega))
  have h3 := sym4CodeAt_wellScoped (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_varAt (d := d + 2) (k := 0) (by omega))
    (ws_liftBy (n := 2) hi) (ws_liftBy (n := 2) har) (ws_liftBy (n := 2) ho)
  have hbd_ws := ws_c h1 (ws_c h2 h3)
  rw [eval_exN2_any hbd_ws A env]
  constructor
  · rintro ⟨va, vb, hbd⟩
    let env2 := pushEnv vb (pushEnv va env)
    rw [eval_c_any h1 (ws_c h2 h3) A env2] at hbd; rcases hbd with ⟨ea, hbd⟩
    rw [eval_c_any h2 h3 A env2] at hbd; rcases hbd with ⟨eb, e3⟩
    have ha' := (eval_smallNatAt_rankMem_iff hωδ a (ws_varAt (by omega)) A env2).mp ea; rw [ev_v1] at ha'
    have hb' := (eval_smallNatAt_rankMem_iff hωδ b (ws_varAt (by omega)) A env2).mp eb; rw [ev_v0] at hb'
    have hres := (eval_sym4CodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_liftBy (n := 2) hi) (ws_liftBy (n := 2) har) (ws_liftBy (n := 2) ho) A env2 a b in_ arn
      (by rw [ev_v1]; exact ha') (by rw [ev_v0]; exact hb')
      (by rw [ev_l2 hi, hival]) (by rw [ev_l2 har, harval])).mp e3
    rwa [ev_l2 ho] at hres
  · intro hoVal
    let mk (k : ℕ) : RankModel δ := ⟨vnNat.{0} k, vnNat_mem_vonNeumann_of_omega0_le hωδ k⟩
    let env2 := pushEnv (mk b) (pushEnv (mk a) env)
    refine ⟨mk a, mk b, ?_⟩
    refine (eval_c_any h1 (ws_c h2 h3) A env2).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ a (ws_varAt (by omega)) A env2).mpr (by rw [ev_v1]), ?_⟩
    refine (eval_c_any h2 h3 A env2).mpr ⟨
      (eval_smallNatAt_rankMem_iff hωδ b (ws_varAt (by omega)) A env2).mpr (by rw [ev_v0]),
      (eval_sym4CodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 2) hi) (ws_liftBy (n := 2) har) (ws_liftBy (n := 2) ho) A env2 a b in_ arn
        (by rw [ev_v1]) (by rw [ev_v0]) (by rw [ev_l2 hi, hival]) (by rw [ev_l2 har, harval])).mpr
        (by rw [ev_l2 ho, hoVal])⟩

/-! ## Section 5: Component 4 — Finite `V_ω` Sequence-Graph and Finset-Set Helpers -/

/-- Set extensionality equality `vx = vy` in pure `{∈}`. -/
def eqSetAt (vx y : Var) : Formula :=
  allF (.c (impF (.m (.b .z) (liftVar vx)) (.m (.b .z) (liftVar y)))
    (impF (.m (.b .z) (liftVar y)) (.m (.b .z) (liftVar vx))))

theorem eqSetAt_wellScoped {d : ℕ} {vx y : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d y = true) :
    WellScoped d (eqSetAt vx y) = true :=
  allF_wellScoped (ws_c
    (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hx)) (ws_m (ws_b0 d) (liftVar_wellScoped hy)))
    (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hy)) (ws_m (ws_b0 d) (liftVar_wellScoped hx))))

theorem eqSetAt_len_le {d : ℕ} {vx y : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d y = true) :
    (eqSetAt vx y).len ≤ 40 + 4 * d := by
  unfold eqSetAt
  simp only [allF_len, formula_len_c, impF_len, formula_len_m]
  have ex := encodeVar_liftVar_of_ws hx
  have ey := encodeVar_liftVar_of_ws hy
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem eval_eqSetAt_any {δ : Ordinal.{0}} {d : ℕ} {vx y : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d y = true)
    {h : WellScoped d (eqSetAt vx y) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (eqSetAt vx y) h A env ↔
      (EvalVar vx hx A env).val = (EvalVar y hy A env).val := by
  unfold eqSetAt at h ⊢
  have hm1 := ws_m (ws_b0 d) (liftVar_wellScoped hx)
  have hm2 := ws_m (ws_b0 d) (liftVar_wellScoped hy)
  rw [eval_allF_iff_any (ws_c (impF_wellScoped hm1 hm2) (impF_wellScoped hm2 hm1)) A env]
  constructor
  · intro hall
    apply ZFSet.ext
    intro z
    by_cases hz : z ∈ ZFSet.vonNeumann δ
    · let zr : RankModel δ := ⟨z, hz⟩
      have hz' := (eval_c_any (impF_wellScoped hm1 hm2) (impF_wellScoped hm2 hm1) A (pushEnv zr env)).mp (hall zr)
      have h12 := (eval_impF_iff_any hm1 hm2 A (pushEnv zr env)).mp hz'.1
      have h21 := (eval_impF_iff_any hm2 hm1 A (pushEnv zr env)).mp hz'.2
      constructor
      · intro hzx
        have := h12 ((eval_m_any (ws_b0 d) (liftVar_wellScoped hx) A _).mpr
          (by change z ∈ _; rw [evalVar_liftVar_eq hx]; exact hzx))
        have := (eval_m_any (ws_b0 d) (liftVar_wellScoped hy) A _).mp this
        change z ∈ _ at this; rwa [evalVar_liftVar_eq hy] at this
      · intro hzy
        have := h21 ((eval_m_any (ws_b0 d) (liftVar_wellScoped hy) A _).mpr
          (by change z ∈ _; rw [evalVar_liftVar_eq hy]; exact hzy))
        have := (eval_m_any (ws_b0 d) (liftVar_wellScoped hx) A _).mp this
        change z ∈ _ at this; rwa [evalVar_liftVar_eq hx] at this
    · exact iff_of_false
        (fun hm => hz ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar vx hx A env).property hm))
        (fun hm => hz ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar y hy A env).property hm))
  · intro heq zr
    refine (eval_c_any (impF_wellScoped hm1 hm2) (impF_wellScoped hm2 hm1) A (pushEnv zr env)).mpr ⟨?_, ?_⟩
    · rw [eval_impF_iff_any hm1 hm2 A _]; intro hzx
      rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hx) A _] at hzx
      rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hy) A _]
      change zr.val ∈ _ at hzx ⊢
      rw [evalVar_liftVar_eq hx] at hzx
      rw [evalVar_liftVar_eq hy, ← heq]; exact hzx
    · rw [eval_impF_iff_any hm2 hm1 A _]; intro hzy
      rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hy) A _] at hzy
      rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hx) A _]
      change zr.val ∈ _ at hzy ⊢
      rw [evalVar_liftVar_eq hy] at hzy
      rw [evalVar_liftVar_eq hx, heq]; exact hzy

/-- Empty sequence graph `[]` (`n = 0 ∧ L = ∅`). -/
def seqEmptyAt (n L : Var) : Formula := .c (zeroAt n) (zeroAt L)

theorem seqEmptyAt_wellScoped {d : ℕ} {n L : Var}
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    WellScoped d (seqEmptyAt n L) = true :=
  ws_c (zeroAt_wellScoped hn) (zeroAt_wellScoped hL)

theorem seqEmptyAt_len_le {d : ℕ} {n L : Var}
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    (seqEmptyAt n L).len ≤ 20 + 2 * d := by
  unfold seqEmptyAt; rw [formula_len_c]
  have h1 := zeroAt_len_le hn; have h2 := zeroAt_len_le hL; omega

theorem eval_seqEmptyAt_any {δ : Ordinal.{0}} {d : ℕ} {n L : Var}
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true)
    {h : WellScoped d (seqEmptyAt n L) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (seqEmptyAt n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0} 0 ∧ (EvalVar L hL A env).val = listToSeqGraph [] := by
  unfold seqEmptyAt at h ⊢
  rw [eval_c_any (zeroAt_wellScoped hn) (zeroAt_wellScoped hL) A env,
    eval_zeroAt_any hn A env, eval_zeroAt_any hL A env, vnNat_zero, listToSeqGraph_nil]

/-- Singleton sequence graph `[vx]` (`n = 1 ∧ funcGraphAt L n ∧ ∃ z0, z0=0 ∧ L(z0)=vx`). -/
def seqSingleAt (vx n L : Var) : Formula :=
  .c (oneAt n)
    (.c (funcGraphAt L n)
      (.q (.c (zeroAt (.b .z)) (graphMapsAt (liftVar L) (.b .z) (liftVar vx)))))

theorem seqSingleAt_wellScoped {d : ℕ} {vx n L : Var}
    (hx : WellScopedVar d vx = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) :
    WellScoped d (seqSingleAt vx n L) = true :=
  ws_c (oneAt_wellScoped hn)
    (ws_c (funcGraphAt_wellScoped hL hn)
      (ws_q (ws_c (zeroAt_wellScoped (ws_b0 d))
        (graphMapsAt_wellScoped (liftVar_wellScoped hL) (ws_b0 d) (liftVar_wellScoped hx)))))

theorem seqSingleAt_len_le {d : ℕ} {vx n L : Var}
    (hx : WellScopedVar d vx = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) :
    (seqSingleAt vx n L).len ≤ 870 + 25 * d := by
  unfold seqSingleAt; simp only [formula_len_c, formula_len_q]
  have h1 := oneAt_len_le hn
  have h2 := funcGraphAt_len_le hL hn
  have h3 := zeroAt_len_le (ws_b0 d)
  have h4 := graphMapsAt_len_le (liftVar_wellScoped hL) (ws_b0 d) (liftVar_wellScoped hx)
  omega

theorem eval_seqSingleAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {vx n L : Var}
    (hx : WellScopedVar d vx = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) {h : WellScoped d (seqSingleAt vx n L) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (xn : ℕ)
    (hxval : (EvalVar vx hx A env).val = vnNat.{0} xn) :
    Eval rankMem (seqSingleAt vx n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0} 1 ∧ (EvalVar L hL A env).val = listToSeqGraph [xn] := by
  unfold seqSingleAt at h ⊢
  have h1 := oneAt_wellScoped hn
  have h2 := funcGraphAt_wellScoped hL hn
  have h3 := zeroAt_wellScoped (ws_b0 d)
  have h4 := graphMapsAt_wellScoped (liftVar_wellScoped hL) (ws_b0 d) (liftVar_wellScoped hx)
  rw [eval_c_any h1 (ws_c h2 (ws_q (ws_c h3 h4))) A env,
    eval_c_any h2 (ws_q (ws_c h3 h4)) A env,
    eval_oneAt_any hn A env, ← vnNat_one_eq_singleton,
    eval_funcGraphAt_rankMem_iff_any hL hn A env, eval_q_any (ws_c h3 h4) A env]
  constructor
  · rintro ⟨hn1, hfg, z0, hbd⟩
    rcases (eval_c_any h3 h4 A (pushEnv z0 env)).mp hbd with ⟨hz, hgm⟩
    rw [eval_zeroAt_any (ws_b0 d), evalVar_b0_eq] at hz
    have hgm' := (eval_graphMapsAt_rankMem_iff_any (liftVar_wellScoped hL) (ws_b0 d)
      (liftVar_wellScoped hx) A (pushEnv z0 env)).mp hgm
    rw [evalVar_liftVar_eq hL, evalVar_b0_eq, evalVar_liftVar_eq hx, hz, ← vnNat_zero, hxval] at hgm'
    refine ⟨hn1, listToSeqGraph_eq_of_spec (by simpa [hn1] using hfg) ?_⟩
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simpa using hgm'
  · rintro ⟨hn1, hLeq⟩
    refine ⟨hn1, by rw [hn1, hLeq]; exact isFuncGraph_natSeqGraph 1 _, ?_⟩
    let z0 : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωδ 0⟩
    refine ⟨z0, (eval_c_any h3 h4 A (pushEnv z0 env)).mpr ⟨
      (eval_zeroAt_any (ws_b0 d) A _).mpr (by rw [evalVar_b0_eq]; exact vnNat_zero),
      (eval_graphMapsAt_rankMem_iff_any (liftVar_wellScoped hL) (ws_b0 d) (liftVar_wellScoped hx)
        A _).mpr (by rw [evalVar_liftVar_eq hL, evalVar_b0_eq, evalVar_liftVar_eq hx, hLeq, hxval]
                     exact graphMaps_listToSeqGraph_of_lt (xs := [xn]) (by simp))⟩⟩

/-- Prepend one symbol: `L = [vx] ++ L1`. -/
def seqConsAt (vx n1 L1 n L : Var) : Formula :=
  .c (succAt n1 n)
    (.c (funcGraphAt L n)
      (.c (.q (.c (zeroAt (.b .z)) (graphMapsAt (liftVar L) (.b .z) (liftVar vx))))
        (allF (impF (.m (.b .z) (liftVar n1))
          (allN 2 (impF (succAt (varAt 2) (varAt 1))
            (impF (graphMapsAt (liftBy 3 L1) (varAt 2) (varAt 0))
              (graphMapsAt (liftBy 3 L) (varAt 1) (varAt 0)))))))))

theorem seqConsAt_wellScoped {d : ℕ} {vx n1 L1 n L : Var}
    (hx : WellScopedVar d vx = true) (hn1 : WellScopedVar d n1 = true)
    (hL1 : WellScopedVar d L1 = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) :
    WellScoped d (seqConsAt vx n1 L1 n L) = true :=
  ws_c (succAt_wellScoped hn1 hn)
    (ws_c (funcGraphAt_wellScoped hL hn)
      (ws_c (ws_q (ws_c (zeroAt_wellScoped (ws_b0 d))
        (graphMapsAt_wellScoped (liftVar_wellScoped hL) (ws_b0 d) (liftVar_wellScoped hx))))
        (allF_wellScoped (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hn1))
          (ws_allN (n := 2) (impF_wellScoped (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
            (impF_wellScoped (graphMapsAt_wellScoped (ws_liftBy (n := 3) hL1) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (graphMapsAt_wellScoped (ws_liftBy (n := 3) hL) (ws_varAt (by omega)) (ws_varAt (by omega))))))))))

theorem seqConsAt_len_le {d : ℕ} {vx n1 L1 n L : Var}
    (hx : WellScopedVar d vx = true) (hn1 : WellScopedVar d n1 = true)
    (hL1 : WellScopedVar d L1 = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) :
    (seqConsAt vx n1 L1 n L).len ≤ 1800 + 60 * d := by
  unfold seqConsAt
  simp only [formula_len_c, formula_len_q, allF_len, allN_len, impF_len, formula_len_m]
  have h1 := succAt_len_le hn1 hn
  have h2 := funcGraphAt_len_le hL hn
  have h3 := zeroAt_len_le (ws_b0 d)
  have h4 := graphMapsAt_len_le (liftVar_wellScoped hL) (ws_b0 d) (liftVar_wellScoped hx)
  have h5 := succAt_len_le (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h6 := graphMapsAt_len_le (ws_liftBy (n := 3) hL1) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have h7 := graphMapsAt_len_le (ws_liftBy (n := 3) hL) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have en1 := encodeVar_liftVar_of_ws hn1
  have ez : (encodeVar (.b .z)).length = 2 := by decide
  have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
  omega

theorem eval_seqConsAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {vx n1 L1 n L : Var}
    (hx : WellScopedVar d vx = true) (hn1 : WellScopedVar d n1 = true)
    (hL1 : WellScopedVar d L1 = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) {h : WellScoped d (seqConsAt vx n1 L1 n L) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (xn : ℕ) (xs : List ℕ)
    (hxval : (EvalVar vx hx A env).val = vnNat.{0} xn)
    (hn1val : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1val : (EvalVar L1 hL1 A env).val = listToSeqGraph xs) :
    Eval rankMem (seqConsAt vx n1 L1 n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0} (xn :: xs).length ∧
        (EvalVar L hL A env).val = listToSeqGraph (xn :: xs) := by
  unfold seqConsAt at h ⊢
  have hs_ws := succAt_wellScoped hn1 hn
  have hfg_ws := funcGraphAt_wellScoped hL hn
  have hz_ws := zeroAt_wellScoped (ws_b0 d)
  have hgm0_ws := graphMapsAt_wellScoped (liftVar_wellScoped hL) (ws_b0 d) (liftVar_wellScoped hx)
  have hsc2_ws := succAt_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
  have hgm1_ws := graphMapsAt_wellScoped (ws_liftBy (n := 3) hL1) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have hgm2_ws := graphMapsAt_wellScoped (ws_liftBy (n := 3) hL) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have hm_ws := ws_m (ws_b0 d) (liftVar_wellScoped hn1)
  have hinner := ws_allN (n := 2) (impF_wellScoped hsc2_ws (impF_wellScoped hgm1_ws hgm2_ws))
  have hall_ws := allF_wellScoped (impF_wellScoped hm_ws hinner)
  rw [eval_c_any hs_ws (ws_c hfg_ws (ws_c (ws_q (ws_c hz_ws hgm0_ws)) hall_ws)) A env,
    eval_c_any hfg_ws (ws_c (ws_q (ws_c hz_ws hgm0_ws)) hall_ws) A env,
    eval_c_any (ws_q (ws_c hz_ws hgm0_ws)) hall_ws A env,
    eval_succAt_any hn1 hn A env, hn1val, ← vnNat_succ_eq_insert xs.length,
    eval_funcGraphAt_rankMem_iff_any hL hn A env,
    eval_q_any (ws_c hz_ws hgm0_ws) A env,
    eval_allF_iff_any (impF_wellScoped hm_ws hinner) A env]
  constructor
  · rintro ⟨hnval, hfg, ⟨z0, hbd0⟩, hall⟩
    rcases (eval_c_any hz_ws hgm0_ws A (pushEnv z0 env)).mp hbd0 with ⟨hz, hgm0⟩
    rw [eval_zeroAt_any (ws_b0 d), evalVar_b0_eq] at hz
    have hgm0' := (eval_graphMapsAt_rankMem_iff_any (liftVar_wellScoped hL) (ws_b0 d)
      (liftVar_wellScoped hx) A _).mp hgm0
    rw [evalVar_liftVar_eq hL, evalVar_b0_eq, evalVar_liftVar_eq hx, hz, ← vnNat_zero, hxval] at hgm0'
    refine ⟨hnval, listToSeqGraph_eq_of_spec (by simpa [hnval] using hfg) ?_⟩
    intro j hj
    cases j with
    | zero => simpa using hgm0'
    | succ i =>
        have hilt : i < xs.length := by simp at hj; omega
        let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωδ i⟩
        let kr : RankModel δ := ⟨vnNat.{0} (i + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ (i + 1)⟩
        let yr : RankModel δ := ⟨vnNat.{0} (xs[i]'hilt), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
        have s1 := (eval_impF_iff_any hm_ws hinner A (pushEnv ir env)).mp (hall ir)
          ((eval_m_any (ws_b0 d) (liftVar_wellScoped hn1) A _).mpr
            (by change ir.val ∈ _; rw [evalVar_liftVar_eq hn1, hn1val]
                exact vnNat_mem_vnNat_iff'.mpr hilt))
        have s2 := (eval_allN2_any (impF_wellScoped hsc2_ws (impF_wellScoped hgm1_ws hgm2_ws)) A _).mp s1 kr yr
        let env3 := pushEnv yr (pushEnv kr (pushEnv ir env))
        have s3 := (eval_impF_iff_any hsc2_ws (impF_wellScoped hgm1_ws hgm2_ws) A env3).mp s2
          ((eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A env3).mpr
            (by rw [ev_v2, ev_v1]; exact vnNat_succ_eq_insert i))
        have s4 := (eval_impF_iff_any hgm1_ws hgm2_ws A env3).mp s3
          ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hL1)
            (ws_varAt (by omega)) (ws_varAt (by omega)) A env3).mpr
            (by rw [ev_l3 hL1, ev_v2, ev_v0, hL1val]; exact graphMaps_listToSeqGraph_of_lt hilt))
        have s4' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hL)
          (ws_varAt (by omega)) (ws_varAt (by omega)) A env3).mp s4
        rw [ev_l3 hL, ev_v1, ev_v0] at s4'
        simpa using s4'
  · rintro ⟨hnval, hLval⟩
    refine ⟨hnval, by rw [hnval, hLval]; exact isFuncGraph_natSeqGraph (xn :: xs).length _, ?_, ?_⟩
    · let z0 : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωδ 0⟩
      refine ⟨z0, (eval_c_any hz_ws hgm0_ws A (pushEnv z0 env)).mpr ⟨
        (eval_zeroAt_any (ws_b0 d) A _).mpr (by rw [evalVar_b0_eq]; exact vnNat_zero),
        (eval_graphMapsAt_rankMem_iff_any (liftVar_wellScoped hL) (ws_b0 d) (liftVar_wellScoped hx)
          A _).mpr (by rw [evalVar_liftVar_eq hL, evalVar_b0_eq, evalVar_liftVar_eq hx, hLval, hxval]
                       exact graphMaps_listToSeqGraph_of_lt (xs := xn :: xs) (by simp))⟩⟩
    · intro ir
      rw [eval_impF_iff_any hm_ws hinner A (pushEnv ir env)]; intro hir
      rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hn1) A _] at hir
      change ir.val ∈ _ at hir; rw [evalVar_liftVar_eq hn1, hn1val] at hir
      rcases mem_vnNat_iff.mp hir with ⟨i, hi, hiEq⟩
      rw [eval_allN2_any (impF_wellScoped hsc2_ws (impF_wellScoped hgm1_ws hgm2_ws)) A _]
      intro kr yr
      let env3 := pushEnv yr (pushEnv kr (pushEnv ir env))
      rw [eval_impF_iff_any hsc2_ws (impF_wellScoped hgm1_ws hgm2_ws) A env3]; intro hsc
      rw [eval_impF_iff_any hgm1_ws hgm2_ws A env3]; intro hgm1
      have hsc' := (eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A env3).mp hsc
      rw [ev_v2, ev_v1, hiEq, ← vnNat_succ_eq_insert i] at hsc'
      have hgm1' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hL1)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A env3).mp hgm1
      rw [ev_l3 hL1, ev_v2, ev_v0, hL1val, hiEq] at hgm1'
      have hyEq := (graphMaps_listToSeqGraph_iff hi).mp hgm1'
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hL)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A env3, ev_l3 hL, ev_v1, ev_v0, hLval, hsc', hyEq]
      have hilt : i + 1 < (xn :: xs).length := by simp; omega
      simpa using graphMaps_listToSeqGraph_of_lt (xs := xn :: xs) hilt

/-- Append one symbol: `L = L1 ++ [vx]`. -/
def seqSnocAt (n1 L1 vx n L : Var) : Formula :=
  .c (succAt n1 n)
    (.c (funcGraphAt L n)
      (.c (graphMapsAt L n1 vx)
        (allF (impF (.m (.b .z) (liftVar n1))
          (allF (impF (graphMapsAt (liftBy 2 L1) (varAt 1) (varAt 0))
            (graphMapsAt (liftBy 2 L) (varAt 1) (varAt 0))))))))

theorem seqSnocAt_wellScoped {d : ℕ} {n1 L1 vx n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hx : WellScopedVar d vx = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) :
    WellScoped d (seqSnocAt n1 L1 vx n L) = true :=
  ws_c (succAt_wellScoped hn1 hn)
    (ws_c (funcGraphAt_wellScoped hL hn)
      (ws_c (graphMapsAt_wellScoped hL hn1 hx)
        (allF_wellScoped (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hn1))
          (allF_wellScoped (impF_wellScoped
            (graphMapsAt_wellScoped (ws_liftBy (n := 2) hL1) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (graphMapsAt_wellScoped (ws_liftBy (n := 2) hL) (ws_varAt (by omega)) (ws_varAt (by omega)))))))))

theorem seqSnocAt_len_le {d : ℕ} {n1 L1 vx n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hx : WellScopedVar d vx = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) :
    (seqSnocAt n1 L1 vx n L).len ≤ 1450 + 50 * d := by
  unfold seqSnocAt
  simp only [formula_len_c, allF_len, impF_len, formula_len_m]
  have h1 := succAt_len_le hn1 hn
  have h2 := funcGraphAt_len_le hL hn
  have h3 := graphMapsAt_len_le hL hn1 hx
  have h4 := graphMapsAt_len_le (ws_liftBy (n := 2) hL1) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have h5 := graphMapsAt_len_le (ws_liftBy (n := 2) hL) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have en1 := encodeVar_liftVar_of_ws hn1
  have ez : (encodeVar (.b .z)).length = 2 := by decide
  have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
  omega

theorem eval_seqSnocAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {n1 L1 vx n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hx : WellScopedVar d vx = true) (hn : WellScopedVar d n = true)
    (hL : WellScopedVar d L = true) {h : WellScoped d (seqSnocAt n1 L1 vx n L) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (xs : List ℕ) (xn : ℕ)
    (hn1val : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1val : (EvalVar L1 hL1 A env).val = listToSeqGraph xs)
    (hxval : (EvalVar vx hx A env).val = vnNat.{0} xn) :
    Eval rankMem (seqSnocAt n1 L1 vx n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0} (xs ++ [xn]).length ∧
        (EvalVar L hL A env).val = listToSeqGraph (xs ++ [xn]) := by
  unfold seqSnocAt at h ⊢
  have hs_ws := succAt_wellScoped hn1 hn
  have hfg_ws := funcGraphAt_wellScoped hL hn
  have hgm0_ws := graphMapsAt_wellScoped hL hn1 hx
  have hm_ws := ws_m (ws_b0 d) (liftVar_wellScoped hn1)
  have hgm1_ws := graphMapsAt_wellScoped (ws_liftBy (n := 2) hL1) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hgm2_ws := graphMapsAt_wellScoped (ws_liftBy (n := 2) hL) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hall_ws := allF_wellScoped (impF_wellScoped hm_ws (allF_wellScoped (impF_wellScoped hgm1_ws hgm2_ws)))
  rw [eval_c_any hs_ws (ws_c hfg_ws (ws_c hgm0_ws hall_ws)) A env,
    eval_c_any hfg_ws (ws_c hgm0_ws hall_ws) A env,
    eval_c_any hgm0_ws hall_ws A env,
    eval_succAt_any hn1 hn A env, hn1val, ← vnNat_succ_eq_insert xs.length,
    eval_funcGraphAt_rankMem_iff_any hL hn A env,
    eval_graphMapsAt_rankMem_iff_any hL hn1 hx A env, hn1val, hxval,
    eval_allF_iff_any (impF_wellScoped hm_ws (allF_wellScoped (impF_wellScoped hgm1_ws hgm2_ws))) A env]
  have hlen : (xs ++ [xn]).length = xs.length + 1 := by simp
  rw [hlen]
  constructor
  · rintro ⟨hnval, hfg, hgmLast, hall⟩
    refine ⟨hnval, listToSeqGraph_eq_of_spec (by simpa [hlen, hnval] using hfg) ?_⟩
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa [hlen] using hi)) with hilt | rfl
    · let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωδ i⟩
      let yr : RankModel δ := ⟨vnNat.{0} (xs[i]'hilt), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
      have s1 := (eval_impF_iff_any hm_ws (allF_wellScoped (impF_wellScoped hgm1_ws hgm2_ws)) A (pushEnv ir env)).mp (hall ir)
        ((eval_m_any (ws_b0 d) (liftVar_wellScoped hn1) A _).mpr
          (by change ir.val ∈ _; rw [evalVar_liftVar_eq hn1, hn1val]
              exact vnNat_mem_vnNat_iff'.mpr hilt))
      have s2 := (eval_allF_iff_any (impF_wellScoped hgm1_ws hgm2_ws) A _).mp s1 yr
      have s3 := (eval_impF_iff_any hgm1_ws hgm2_ws A _).mp s2
        ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hL1)
          (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr
          (by rw [ev_l2 hL1, ev_v1, ev_v0, hL1val]; exact graphMaps_listToSeqGraph_of_lt hilt))
      have s3' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hL)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp s3
      rw [ev_l2 hL, ev_v1, ev_v0] at s3'
      simpa [List.getElem_append_left hilt] using s3'
    · simpa [List.getElem_append_right (le_refl _)] using hgmLast
  · rintro ⟨hnval, hLval⟩
    refine ⟨hnval, by rw [hnval, hLval, ← hlen]; exact isFuncGraph_natSeqGraph (xs ++ [xn]).length _, ?_, ?_⟩
    · rw [hLval]
      simpa using graphMaps_listToSeqGraph_of_lt (xs := xs ++ [xn]) (i := xs.length) (by simp)
    · intro ir
      rw [eval_impF_iff_any hm_ws (allF_wellScoped (impF_wellScoped hgm1_ws hgm2_ws)) A (pushEnv ir env)]
      intro hir
      rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hn1) A _] at hir
      change ir.val ∈ _ at hir; rw [evalVar_liftVar_eq hn1, hn1val] at hir
      rcases mem_vnNat_iff.mp hir with ⟨i, hi, hiEq⟩
      rw [eval_allF_iff_any (impF_wellScoped hgm1_ws hgm2_ws) A _]
      intro yr
      rw [eval_impF_iff_any hgm1_ws hgm2_ws A _]; intro hgm1
      have hgm1' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hL1)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hgm1
      rw [ev_l2 hL1, ev_v1, ev_v0, hL1val, hiEq] at hgm1'
      have hyEq := (graphMaps_listToSeqGraph_iff hi).mp hgm1'
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hL)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A _, ev_l2 hL, ev_v1, ev_v0, hLval, hiEq, hyEq]
      exact (graphMaps_listToSeqGraph_iff (xs := xs ++ [xn]) (i := i) (by simp; omega)).mpr
        (by rw [List.getElem_append_left hi])

/-- Concatenate two sequence graphs: `L = L1 ++ L2`. -/
def seqAppendAt (n1 L1 n2 L2 n L : Var) : Formula :=
  .c (addAt n1 n2 n)
    (.c (funcGraphAt L n)
      (.c (allF (impF (.m (.b .z) (liftVar n1))
            (allF (impF (graphMapsAt (liftBy 2 L1) (varAt 1) (varAt 0))
              (graphMapsAt (liftBy 2 L) (varAt 1) (varAt 0))))))
        (allF (impF (.m (.b .z) (liftVar n2))
          (allN 2 (impF (addAt (liftBy 3 n1) (varAt 2) (varAt 1))
            (impF (graphMapsAt (liftBy 3 L2) (varAt 2) (varAt 0))
              (graphMapsAt (liftBy 3 L) (varAt 1) (varAt 0)))))))))

theorem seqAppendAt_wellScoped {d : ℕ} {n1 L1 n2 L2 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn2 : WellScopedVar d n2 = true) (hL2 : WellScopedVar d L2 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    WellScoped d (seqAppendAt n1 L1 n2 L2 n L) = true :=
  ws_c (addAt_relWellScoped2 hn1 hn2 hn)
    (ws_c (funcGraphAt_wellScoped hL hn)
      (ws_c (allF_wellScoped (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hn1))
          (allF_wellScoped (impF_wellScoped
            (graphMapsAt_wellScoped (ws_liftBy (n := 2) hL1) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (graphMapsAt_wellScoped (ws_liftBy (n := 2) hL) (ws_varAt (by omega)) (ws_varAt (by omega)))))))
        (allF_wellScoped (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hn2))
          (ws_allN (n := 2) (impF_wellScoped
            (addAt_relWellScoped2 (ws_liftBy (n := 3) hn1) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (impF_wellScoped
              (graphMapsAt_wellScoped (ws_liftBy (n := 3) hL2) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (graphMapsAt_wellScoped (ws_liftBy (n := 3) hL) (ws_varAt (by omega)) (ws_varAt (by omega))))))))))

theorem seqAppendAt_len_le {d : ℕ} {n1 L1 n2 L2 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn2 : WellScopedVar d n2 = true) (hL2 : WellScopedVar d L2 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true) :
    (seqAppendAt n1 L1 n2 L2 n L).len ≤ 5900 + 200 * d := by
  unfold seqAppendAt
  simp only [formula_len_c, allF_len, allN_len, impF_len, formula_len_m]
  have ha1 := addAt_len_le hn1 hn2 hn
  have hfg := funcGraphAt_len_le hL hn
  have hgm1 := graphMapsAt_len_le (ws_liftBy (n := 2) hL1) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hgm2 := graphMapsAt_len_le (ws_liftBy (n := 2) hL) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have ha2 := addAt_len_le (ws_liftBy (n := 3) hn1) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
  have hgm3 := graphMapsAt_len_le (ws_liftBy (n := 3) hL2) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have hgm4 := graphMapsAt_len_le (ws_liftBy (n := 3) hL) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have en1 := encodeVar_liftVar_of_ws hn1
  have en2 := encodeVar_liftVar_of_ws hn2
  have ez : (encodeVar (.b .z)).length = 2 := by decide
  have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
  omega

theorem eval_seqAppendAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {n1 L1 n2 L2 n L : Var}
    (hn1 : WellScopedVar d n1 = true) (hL1 : WellScopedVar d L1 = true)
    (hn2 : WellScopedVar d n2 = true) (hL2 : WellScopedVar d L2 = true)
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true)
    {h : WellScoped d (seqAppendAt n1 L1 n2 L2 n L) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (xs ys : List ℕ)
    (hn1val : (EvalVar n1 hn1 A env).val = vnNat.{0} xs.length)
    (hL1val : (EvalVar L1 hL1 A env).val = listToSeqGraph xs)
    (hn2val : (EvalVar n2 hn2 A env).val = vnNat.{0} ys.length)
    (hL2val : (EvalVar L2 hL2 A env).val = listToSeqGraph ys) :
    Eval rankMem (seqAppendAt n1 L1 n2 L2 n L) h A env ↔
      (EvalVar n hn A env).val = vnNat.{0} (xs ++ ys).length ∧
        (EvalVar L hL A env).val = listToSeqGraph (xs ++ ys) := by
  unfold seqAppendAt at h ⊢
  have ha1_ws := addAt_relWellScoped2 hn1 hn2 hn
  have hfg_ws := funcGraphAt_wellScoped hL hn
  have hm1_ws := ws_m (ws_b0 d) (liftVar_wellScoped hn1)
  have hgm1_ws := graphMapsAt_wellScoped (ws_liftBy (n := 2) hL1) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hgm2_ws := graphMapsAt_wellScoped (ws_liftBy (n := 2) hL) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have h1_ws := allF_wellScoped (impF_wellScoped hm1_ws (allF_wellScoped (impF_wellScoped hgm1_ws hgm2_ws)))
  have hm2_ws := ws_m (ws_b0 d) (liftVar_wellScoped hn2)
  have ha2_ws := addAt_relWellScoped2 (ws_liftBy (n := 3) hn1) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
  have hgm3_ws := graphMapsAt_wellScoped (ws_liftBy (n := 3) hL2) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have hgm4_ws := graphMapsAt_wellScoped (ws_liftBy (n := 3) hL) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have h2_ws := allF_wellScoped (impF_wellScoped hm2_ws (ws_allN (n := 2) (impF_wellScoped ha2_ws (impF_wellScoped hgm3_ws hgm4_ws))))
  rw [eval_c_any ha1_ws (ws_c hfg_ws (ws_c h1_ws h2_ws)) A env,
    eval_c_any hfg_ws (ws_c h1_ws h2_ws) A env,
    eval_c_any h1_ws h2_ws A env,
    eval_addAt_any hωδ hn1 hn2 hn A env xs.length ys.length hn1val hn2val,
    eval_funcGraphAt_rankMem_iff_any hL hn A env,
    eval_allF_iff_any (impF_wellScoped hm1_ws (allF_wellScoped (impF_wellScoped hgm1_ws hgm2_ws))) A env,
    eval_allF_iff_any (impF_wellScoped hm2_ws (ws_allN (n := 2) (impF_wellScoped ha2_ws (impF_wellScoped hgm3_ws hgm4_ws)))) A env]
  have hlen : (xs ++ ys).length = xs.length + ys.length := List.length_append
  rw [hlen]
  constructor
  · rintro ⟨hnval, hfg, hall1, hall2⟩
    refine ⟨hnval, listToSeqGraph_eq_of_spec (by simpa [hlen, hnval] using hfg) ?_⟩
    intro i hi
    by_cases hix : i < xs.length
    · let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωδ i⟩
      let yr : RankModel δ := ⟨vnNat.{0} (xs[i]'hix), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
      have s1 := (eval_impF_iff_any hm1_ws (allF_wellScoped (impF_wellScoped hgm1_ws hgm2_ws)) A (pushEnv ir env)).mp (hall1 ir)
        ((eval_m_any (ws_b0 d) (liftVar_wellScoped hn1) A _).mpr
          (by change ir.val ∈ _; rw [evalVar_liftVar_eq hn1, hn1val]
              exact vnNat_mem_vnNat_iff'.mpr hix))
      have s2 := (eval_allF_iff_any (impF_wellScoped hgm1_ws hgm2_ws) A _).mp s1 yr
      have s3 := (eval_impF_iff_any hgm1_ws hgm2_ws A _).mp s2
        ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hL1)
          (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mpr
          (by rw [ev_l2 hL1, ev_v1, ev_v0, hL1val]; exact graphMaps_listToSeqGraph_of_lt hix))
      have s3' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hL)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp s3
      rw [ev_l2 hL, ev_v1, ev_v0] at s3'
      simpa [List.getElem_append_left hix] using s3'
    · have hge : xs.length ≤ i := Nat.le_of_not_gt hix
      let j := i - xs.length
      have hjy : j < ys.length := by rw [hlen] at hi; omega
      have haddj : xs.length + j = i := by omega
      let jr : RankModel δ := ⟨vnNat.{0} j, vnNat_mem_vonNeumann_of_omega0_le hωδ j⟩
      let kr : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωδ i⟩
      let yr : RankModel δ := ⟨vnNat.{0} (ys[j]'hjy), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
      have s1 := (eval_impF_iff_any hm2_ws (ws_allN (n := 2) (impF_wellScoped ha2_ws (impF_wellScoped hgm3_ws hgm4_ws))) A (pushEnv jr env)).mp (hall2 jr)
        ((eval_m_any (ws_b0 d) (liftVar_wellScoped hn2) A _).mpr
          (by change jr.val ∈ _; rw [evalVar_liftVar_eq hn2, hn2val]
              exact vnNat_mem_vnNat_iff'.mpr hjy))
      have s2 := (eval_allN2_any (impF_wellScoped ha2_ws (impF_wellScoped hgm3_ws hgm4_ws)) A _).mp s1 kr yr
      let env3 := pushEnv yr (pushEnv kr (pushEnv jr env))
      have s3 := (eval_impF_iff_any ha2_ws (impF_wellScoped hgm3_ws hgm4_ws) A env3).mp s2
        ((eval_addAt_any hωδ (ws_liftBy (n := 3) hn1) (ws_varAt (by omega)) (ws_varAt (by omega))
          A env3 xs.length j (by rw [ev_l3 hn1, hn1val]) (by rw [ev_v2])).mpr
          (by rw [ev_v1, haddj]))
      have s4 := (eval_impF_iff_any hgm3_ws hgm4_ws A env3).mp s3
        ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hL2)
          (ws_varAt (by omega)) (ws_varAt (by omega)) A env3).mpr
          (by rw [ev_l3 hL2, ev_v2, ev_v0, hL2val]; exact graphMaps_listToSeqGraph_of_lt hjy))
      have s4' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hL)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A env3).mp s4
      rw [ev_l3 hL, ev_v1, ev_v0] at s4'
      simpa [List.getElem_append_right hge, j] using s4'
  · rintro ⟨hnval, hLval⟩
    refine ⟨hnval, by rw [hnval, hLval, ← hlen]; exact isFuncGraph_natSeqGraph (xs ++ ys).length _, ?_, ?_⟩
    · intro ir
      rw [eval_impF_iff_any hm1_ws (allF_wellScoped (impF_wellScoped hgm1_ws hgm2_ws)) A (pushEnv ir env)]; intro hir
      rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hn1) A _] at hir
      change ir.val ∈ _ at hir; rw [evalVar_liftVar_eq hn1, hn1val] at hir
      rcases mem_vnNat_iff.mp hir with ⟨i, hi, hiEq⟩
      rw [eval_allF_iff_any (impF_wellScoped hgm1_ws hgm2_ws) A _]; intro yr
      rw [eval_impF_iff_any hgm1_ws hgm2_ws A _]; intro hgm1
      have hgm1' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hL1)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hgm1
      rw [ev_l2 hL1, ev_v1, ev_v0, hL1val, hiEq] at hgm1'
      have hyEq := (graphMaps_listToSeqGraph_iff hi).mp hgm1'
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hL)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A _, ev_l2 hL, ev_v1, ev_v0, hLval, hiEq, hyEq]
      exact (graphMaps_listToSeqGraph_iff (xs := xs ++ ys) (i := i) (by rw [hlen]; omega)).mpr
        (by rw [List.getElem_append_left hi])
    · intro jr
      rw [eval_impF_iff_any hm2_ws (ws_allN (n := 2) (impF_wellScoped ha2_ws (impF_wellScoped hgm3_ws hgm4_ws))) A (pushEnv jr env)]; intro hjr
      rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hn2) A _] at hjr
      change jr.val ∈ _ at hjr; rw [evalVar_liftVar_eq hn2, hn2val] at hjr
      rcases mem_vnNat_iff.mp hjr with ⟨j, hj, hjEq⟩
      rw [eval_allN2_any (impF_wellScoped ha2_ws (impF_wellScoped hgm3_ws hgm4_ws)) A _]
      intro kr yr
      let env3 := pushEnv yr (pushEnv kr (pushEnv jr env))
      rw [eval_impF_iff_any ha2_ws (impF_wellScoped hgm3_ws hgm4_ws) A env3]; intro hadd
      rw [eval_impF_iff_any hgm3_ws hgm4_ws A env3]; intro hgm3
      have hadd' := (eval_addAt_any hωδ (ws_liftBy (n := 3) hn1) (ws_varAt (by omega)) (ws_varAt (by omega))
        A env3 xs.length j (by rw [ev_l3 hn1, hn1val]) (by rw [ev_v2]; exact hjEq)).mp hadd
      rw [ev_v1] at hadd'
      have hgm3' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hL2)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A env3).mp hgm3
      rw [ev_l3 hL2, ev_v2, ev_v0, hL2val, hjEq] at hgm3'
      have hyEq := (graphMaps_listToSeqGraph_iff hj).mp hgm3'
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hL)
        (ws_varAt (by omega)) (ws_varAt (by omega)) A env3, ev_l3 hL, ev_v1, ev_v0, hLval, hadd', hyEq]
      exact (graphMaps_listToSeqGraph_iff (xs := xs ++ ys) (i := xs.length + j) (by rw [hlen]; omega)).mpr
        (by rw [List.getElem_append_right (Nat.le_add_right xs.length j)]; simp)

/-- Empty finset `S = ∅`. -/
def setEmptyAt (S : Var) : Formula := zeroAt S

theorem setEmptyAt_wellScoped {d : ℕ} {S : Var} (hS : WellScopedVar d S = true) :
    WellScoped d (setEmptyAt S) = true := zeroAt_wellScoped hS

theorem setEmptyAt_len_le {d : ℕ} {S : Var} (hS : WellScopedVar d S = true) :
    (setEmptyAt S).len ≤ 9 + d := zeroAt_len_le hS

theorem eval_setEmptyAt_any {δ : Ordinal.{0}} {d : ℕ} {S : Var}
    (hS : WellScopedVar d S = true) {h : WellScoped d (setEmptyAt S) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (setEmptyAt S) h A env ↔ (EvalVar S hS A env).val = finsetToZFSet ∅ := by
  rw [finsetToZFSet_empty]; exact eval_zeroAt_any hS A env

/-- Singleton set `S = {vx}`. -/
def setSingleAt (vx S : Var) : Formula :=
  .c (.m vx S) (allF (impF (.m (.b .z) (liftVar S)) (eqSetAt (.b .z) (liftVar vx))))

theorem setSingleAt_wellScoped {d : ℕ} {vx S : Var}
    (hx : WellScopedVar d vx = true) (hS : WellScopedVar d S = true) :
    WellScoped d (setSingleAt vx S) = true :=
  ws_c (ws_m hx hS)
    (allF_wellScoped (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hS))
      (eqSetAt_wellScoped (ws_b0 d) (liftVar_wellScoped hx))))

theorem setSingleAt_len_le {d : ℕ} {vx S : Var}
    (hx : WellScopedVar d vx = true) (hS : WellScopedVar d S = true) :
    (setSingleAt vx S).len ≤ 65 + 8 * d := by
  unfold setSingleAt; simp only [formula_len_c, formula_len_m, allF_len, impF_len]
  have heq := eqSetAt_len_le (ws_b0 d) (liftVar_wellScoped hx)
  have ex := encodeVar_len_of_ws hx
  have eS := encodeVar_len_of_ws hS
  have eS1 := encodeVar_liftVar_of_ws hS
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem eval_setSingleAt_any {δ : Ordinal.{0}} {d : ℕ} {vx S : Var}
    (hx : WellScopedVar d vx = true) (hS : WellScopedVar d S = true)
    {h : WellScoped d (setSingleAt vx S) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (setSingleAt vx S) h A env ↔
      (EvalVar S hS A env).val = {(EvalVar vx hx A env).val} := by
  unfold setSingleAt at h ⊢
  have hm1 := ws_m hx hS
  have hm2 := ws_m (ws_b0 d) (liftVar_wellScoped hS)
  have heq := eqSetAt_wellScoped (ws_b0 d) (liftVar_wellScoped hx)
  rw [eval_c_any hm1 (allF_wellScoped (impF_wellScoped hm2 heq)) A env,
    eval_m_any hx hS A env, eval_allF_iff_any (impF_wellScoped hm2 heq) A env]
  constructor
  · rintro ⟨hxS, hall⟩
    apply ZFSet.ext; intro y
    rw [ZFSet.mem_singleton]
    constructor
    · intro hyS
      let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar S hS A env).property hyS⟩
      have he := (eval_impF_iff_any hm2 heq A (pushEnv yr env)).mp (hall yr)
        ((eval_m_any (ws_b0 d) (liftVar_wellScoped hS) A _).mpr
          (by change y ∈ _; rw [evalVar_liftVar_eq hS]; exact hyS))
      have he' := (eval_eqSetAt_any (ws_b0 d) (liftVar_wellScoped hx) A _).mp he
      rwa [evalVar_b0_eq, evalVar_liftVar_eq hx] at he'
    · rintro rfl; exact hxS
  · intro hSeq
    refine ⟨by change (EvalVar vx hx A env).val ∈ _; rw [hSeq]; exact ZFSet.mem_singleton.mpr rfl,
      fun yr => ?_⟩
    rw [eval_impF_iff_any hm2 heq A (pushEnv yr env)]; intro hyS
    rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hS) A _] at hyS
    change yr.val ∈ _ at hyS; rw [evalVar_liftVar_eq hS, hSeq, ZFSet.mem_singleton] at hyS
    rw [eval_eqSetAt_any (ws_b0 d) (liftVar_wellScoped hx) A _, evalVar_b0_eq, evalVar_liftVar_eq hx, hyS]

/-- Set union `C = A ∪ B`. -/
def setUnionAt (A B C : Var) : Formula :=
  .c (allF (impF (.m (.b .z) (liftVar A)) (.m (.b .z) (liftVar C))))
    (.c (allF (impF (.m (.b .z) (liftVar B)) (.m (.b .z) (liftVar C))))
      (allF (impF (.m (.b .z) (liftVar C))
        (.n (.c (.n (.m (.b .z) (liftVar A))) (.n (.m (.b .z) (liftVar B))))))))

theorem setUnionAt_wellScoped {d : ℕ} {A B C : Var}
    (hA : WellScopedVar d A = true) (hB : WellScopedVar d B = true)
    (hC : WellScopedVar d C = true) :
    WellScoped d (setUnionAt A B C) = true :=
  ws_c (allF_wellScoped (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hA)) (ws_m (ws_b0 d) (liftVar_wellScoped hC))))
    (ws_c (allF_wellScoped (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hB)) (ws_m (ws_b0 d) (liftVar_wellScoped hC))))
      (allF_wellScoped (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hC))
        (ws_n (ws_c (ws_n (ws_m (ws_b0 d) (liftVar_wellScoped hA))) (ws_n (ws_m (ws_b0 d) (liftVar_wellScoped hB))))))))

theorem setUnionAt_len_le {d : ℕ} {A B C : Var}
    (hA : WellScopedVar d A = true) (hB : WellScopedVar d B = true)
    (hC : WellScopedVar d C = true) :
    (setUnionAt A B C).len ≤ 75 + 12 * d := by
  unfold setUnionAt; simp only [formula_len_c, allF_len, impF_len, formula_len_m, formula_len_n]
  have eA := encodeVar_liftVar_of_ws hA
  have eB := encodeVar_liftVar_of_ws hB
  have eC := encodeVar_liftVar_of_ws hC
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem eval_setUnionAt_any {δ : Ordinal.{0}} {d : ℕ} {A B C : Var}
    (hA : WellScopedVar d A = true) (hB : WellScopedVar d B = true)
    (hC : WellScopedVar d C = true) {h : WellScoped d (setUnionAt A B C) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (setUnionAt A B C) h A0 env ↔
      (EvalVar C hC A0 env).val = (EvalVar A hA A0 env).val ∪ (EvalVar B hB A0 env).val := by
  unfold setUnionAt at h ⊢
  have mA := ws_m (ws_b0 d) (liftVar_wellScoped hA)
  have mB := ws_m (ws_b0 d) (liftVar_wellScoped hB)
  have mC := ws_m (ws_b0 d) (liftVar_wellScoped hC)
  have f1 := allF_wellScoped (impF_wellScoped mA mC)
  have f2 := allF_wellScoped (impF_wellScoped mB mC)
  have f3 := allF_wellScoped (impF_wellScoped mC (ws_n (ws_c (ws_n mA) (ws_n mB))))
  rw [eval_c_any f1 (ws_c f2 f3) A0 env, eval_c_any f2 f3 A0 env,
    eval_allF_iff_any (impF_wellScoped mA mC) A0 env,
    eval_allF_iff_any (impF_wellScoped mB mC) A0 env,
    eval_allF_iff_any (impF_wellScoped mC (ws_n (ws_c (ws_n mA) (ws_n mB)))) A0 env]
  constructor
  · rintro ⟨h1, h2, h3⟩
    apply ZFSet.ext; intro z
    rw [ZFSet.mem_union]
    constructor
    · intro hzC
      let zr : RankModel δ := ⟨z, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar C hC A0 env).property hzC⟩
      have s := (eval_impF_iff_any mC (ws_n (ws_c (ws_n mA) (ws_n mB))) A0 (pushEnv zr env)).mp (h3 zr)
        ((eval_m_any (ws_b0 d) (liftVar_wellScoped hC) A0 _).mpr
          (by change z ∈ _; rw [evalVar_liftVar_eq hC]; exact hzC))
      rw [eval_n_any (ws_c (ws_n mA) (ws_n mB)) A0 _, eval_c_any (ws_n mA) (ws_n mB) A0 _,
        eval_n_any mA A0 _, eval_n_any mB A0 _,
        eval_m_any (ws_b0 d) (liftVar_wellScoped hA) A0 _,
        eval_m_any (ws_b0 d) (liftVar_wellScoped hB) A0 _] at s
      change ¬ (¬ z ∈ _ ∧ ¬ z ∈ _) at s
      rw [evalVar_liftVar_eq hA, evalVar_liftVar_eq hB] at s
      tauto
    · rintro (hzA | hzB)
      · let zr : RankModel δ := ⟨z, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar A hA A0 env).property hzA⟩
        have s := (eval_impF_iff_any mA mC A0 (pushEnv zr env)).mp (h1 zr)
          ((eval_m_any (ws_b0 d) (liftVar_wellScoped hA) A0 _).mpr
            (by change z ∈ _; rw [evalVar_liftVar_eq hA]; exact hzA))
        rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hC) A0 _] at s
        change z ∈ _ at s; rwa [evalVar_liftVar_eq hC] at s
      · let zr : RankModel δ := ⟨z, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar B hB A0 env).property hzB⟩
        have s := (eval_impF_iff_any mB mC A0 (pushEnv zr env)).mp (h2 zr)
          ((eval_m_any (ws_b0 d) (liftVar_wellScoped hB) A0 _).mpr
            (by change z ∈ _; rw [evalVar_liftVar_eq hB]; exact hzB))
        rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hC) A0 _] at s
        change z ∈ _ at s; rwa [evalVar_liftVar_eq hC] at s
  · intro hCeq
    refine ⟨fun zr => ?_, fun zr => ?_, fun zr => ?_⟩
    · rw [eval_impF_iff_any mA mC A0 _, eval_m_any (ws_b0 d) (liftVar_wellScoped hA) A0 _,
        eval_m_any (ws_b0 d) (liftVar_wellScoped hC) A0 _]
      intro hz; change zr.val ∈ _ at hz ⊢
      rw [evalVar_liftVar_eq hA] at hz
      rw [evalVar_liftVar_eq hC, hCeq, ZFSet.mem_union]; exact Or.inl hz
    · rw [eval_impF_iff_any mB mC A0 _, eval_m_any (ws_b0 d) (liftVar_wellScoped hB) A0 _,
        eval_m_any (ws_b0 d) (liftVar_wellScoped hC) A0 _]
      intro hz; change zr.val ∈ _ at hz ⊢
      rw [evalVar_liftVar_eq hB] at hz
      rw [evalVar_liftVar_eq hC, hCeq, ZFSet.mem_union]; exact Or.inr hz
    · rw [eval_impF_iff_any mC (ws_n (ws_c (ws_n mA) (ws_n mB))) A0 _,
        eval_m_any (ws_b0 d) (liftVar_wellScoped hC) A0 _,
        eval_n_any (ws_c (ws_n mA) (ws_n mB)) A0 _, eval_c_any (ws_n mA) (ws_n mB) A0 _,
        eval_n_any mA A0 _, eval_n_any mB A0 _,
        eval_m_any (ws_b0 d) (liftVar_wellScoped hA) A0 _,
        eval_m_any (ws_b0 d) (liftVar_wellScoped hB) A0 _]
      intro hz; change zr.val ∈ _ at hz
      rw [evalVar_liftVar_eq hC, hCeq, ZFSet.mem_union] at hz
      change ¬ (¬ zr.val ∈ _ ∧ ¬ zr.val ∈ _)
      rw [evalVar_liftVar_eq hA, evalVar_liftVar_eq hB]
      tauto

/-- Set difference by a singleton `C = A \ {vx}`. -/
def setEraseAt (A vx C : Var) : Formula :=
  .c (allF (impF (.m (.b .z) (liftVar C))
        (.c (.m (.b .z) (liftVar A)) (.n (eqSetAt (.b .z) (liftVar vx))))))
    (allF (impF (.m (.b .z) (liftVar A))
      (impF (.n (eqSetAt (.b .z) (liftVar vx))) (.m (.b .z) (liftVar C)))))

theorem setEraseAt_wellScoped {d : ℕ} {A vx C : Var}
    (hA : WellScopedVar d A = true) (hx : WellScopedVar d vx = true)
    (hC : WellScopedVar d C = true) :
    WellScoped d (setEraseAt A vx C) = true :=
  ws_c (allF_wellScoped (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hC))
      (ws_c (ws_m (ws_b0 d) (liftVar_wellScoped hA)) (ws_n (eqSetAt_wellScoped (ws_b0 d) (liftVar_wellScoped hx))))))
    (allF_wellScoped (impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hA))
      (impF_wellScoped (ws_n (eqSetAt_wellScoped (ws_b0 d) (liftVar_wellScoped hx))) (ws_m (ws_b0 d) (liftVar_wellScoped hC)))))

theorem setEraseAt_len_le {d : ℕ} {A vx C : Var}
    (hA : WellScopedVar d A = true) (hx : WellScopedVar d vx = true)
    (hC : WellScopedVar d C = true) :
    (setEraseAt A vx C).len ≤ 130 + 12 * d := by
  unfold setEraseAt; simp only [formula_len_c, allF_len, impF_len, formula_len_m, formula_len_n]
  have heq := eqSetAt_len_le (ws_b0 d) (liftVar_wellScoped hx)
  have eA := encodeVar_liftVar_of_ws hA
  have eC := encodeVar_liftVar_of_ws hC
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem eval_setEraseAt_any {δ : Ordinal.{0}} {d : ℕ} {A vx C : Var}
    (hA : WellScopedVar d A = true) (hx : WellScopedVar d vx = true)
    (hC : WellScopedVar d C = true) {h : WellScoped d (setEraseAt A vx C) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (setEraseAt A vx C) h A0 env ↔
      (EvalVar C hC A0 env).val = (EvalVar A hA A0 env).val \ {(EvalVar vx hx A0 env).val} := by
  unfold setEraseAt at h ⊢
  have mA := ws_m (ws_b0 d) (liftVar_wellScoped hA)
  have mC := ws_m (ws_b0 d) (liftVar_wellScoped hC)
  have heq := eqSetAt_wellScoped (ws_b0 d) (liftVar_wellScoped hx)
  have f1 := allF_wellScoped (impF_wellScoped mC (ws_c mA (ws_n heq)))
  have f2 := allF_wellScoped (impF_wellScoped mA (impF_wellScoped (ws_n heq) mC))
  rw [eval_c_any f1 f2 A0 env,
    eval_allF_iff_any (impF_wellScoped mC (ws_c mA (ws_n heq))) A0 env,
    eval_allF_iff_any (impF_wellScoped mA (impF_wellScoped (ws_n heq) mC)) A0 env]
  constructor
  · rintro ⟨h1, h2⟩
    apply ZFSet.ext; intro y
    rw [ZFSet.mem_sdiff, ZFSet.mem_singleton]
    constructor
    · intro hyC
      let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar C hC A0 env).property hyC⟩
      have s := (eval_impF_iff_any mC (ws_c mA (ws_n heq)) A0 (pushEnv yr env)).mp (h1 yr)
        ((eval_m_any (ws_b0 d) (liftVar_wellScoped hC) A0 _).mpr
          (by change y ∈ _; rw [evalVar_liftVar_eq hC]; exact hyC))
      rw [eval_c_any mA (ws_n heq) A0 _, eval_m_any (ws_b0 d) (liftVar_wellScoped hA) A0 _,
        eval_n_any heq A0 _, eval_eqSetAt_any (ws_b0 d) (liftVar_wellScoped hx) A0 _] at s
      change y ∈ _ ∧ ¬ y = _ at s
      rw [evalVar_liftVar_eq hA, evalVar_liftVar_eq hx] at s
      exact s
    · rintro ⟨hyA, hne⟩
      let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar A hA A0 env).property hyA⟩
      have s1 := (eval_impF_iff_any mA (impF_wellScoped (ws_n heq) mC) A0 (pushEnv yr env)).mp (h2 yr)
        ((eval_m_any (ws_b0 d) (liftVar_wellScoped hA) A0 _).mpr
          (by change y ∈ _; rw [evalVar_liftVar_eq hA]; exact hyA))
      have s2 := (eval_impF_iff_any (ws_n heq) mC A0 (pushEnv yr env)).mp s1
        ((eval_n_any heq A0 _).mpr (by
          rw [eval_eqSetAt_any (ws_b0 d) (liftVar_wellScoped hx) A0 _, evalVar_b0_eq, evalVar_liftVar_eq hx]
          exact hne))
      rw [eval_m_any (ws_b0 d) (liftVar_wellScoped hC) A0 _] at s2
      change y ∈ _ at s2; rwa [evalVar_liftVar_eq hC] at s2
  · intro hCeq
    refine ⟨fun yr => ?_, fun yr => ?_⟩
    · rw [eval_impF_iff_any mC (ws_c mA (ws_n heq)) A0 _, eval_m_any (ws_b0 d) (liftVar_wellScoped hC) A0 _,
        eval_c_any mA (ws_n heq) A0 _, eval_m_any (ws_b0 d) (liftVar_wellScoped hA) A0 _,
        eval_n_any heq A0 _, eval_eqSetAt_any (ws_b0 d) (liftVar_wellScoped hx) A0 _]
      intro hy; change yr.val ∈ _ at hy
      rw [evalVar_liftVar_eq hC, hCeq, ZFSet.mem_sdiff, ZFSet.mem_singleton] at hy
      change yr.val ∈ _ ∧ ¬ yr.val = _
      rwa [evalVar_liftVar_eq hA, evalVar_liftVar_eq hx]
    · rw [eval_impF_iff_any mA (impF_wellScoped (ws_n heq) mC) A0 _, eval_m_any (ws_b0 d) (liftVar_wellScoped hA) A0 _,
        eval_impF_iff_any (ws_n heq) mC A0 _, eval_n_any heq A0 _,
        eval_eqSetAt_any (ws_b0 d) (liftVar_wellScoped hx) A0 _,
        eval_m_any (ws_b0 d) (liftVar_wellScoped hC) A0 _]
      intro hyA hne; change yr.val ∈ _ at hyA ⊢
      rw [evalVar_liftVar_eq hA] at hyA
      rw [evalVar_liftVar_eq hx] at hne
      rw [evalVar_liftVar_eq hC, hCeq, ZFSet.mem_sdiff, ZFSet.mem_singleton]
      exact ⟨hyA, hne⟩

/-- Boolean OR on `{0, 1}`-encoded natural numbers: `b = (b1 || b2)`. -/
def bitOrAt (b1 b2 b : Var) : Formula :=
  orF (.c (zeroAt b1) (.c (zeroAt b2) (zeroAt b)))
    (.c (orF (oneAt b1) (oneAt b2)) (oneAt b))

theorem bitOrAt_wellScoped {d : ℕ} {b1 b2 b : Var}
    (h1 : WellScopedVar d b1 = true) (h2 : WellScopedVar d b2 = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (bitOrAt b1 b2 b) = true :=
  orF_wellScoped (ws_c (zeroAt_wellScoped h1) (ws_c (zeroAt_wellScoped h2) (zeroAt_wellScoped hb)))
    (ws_c (orF_wellScoped (oneAt_wellScoped h1) (oneAt_wellScoped h2)) (oneAt_wellScoped hb))

theorem bitOrAt_len_le {d : ℕ} {b1 b2 b : Var}
    (h1 : WellScopedVar d b1 = true) (h2 : WellScopedVar d b2 = true)
    (hb : WellScopedVar d b = true) :
    (bitOrAt b1 b2 b).len ≤ 270 + 10 * d := by
  unfold bitOrAt; simp only [orF_len, formula_len_c]
  have hz1 := zeroAt_len_le h1; have hz2 := zeroAt_len_le h2; have hz3 := zeroAt_len_le hb
  have ho1 := oneAt_len_le h1; have ho2 := oneAt_len_le h2; have ho3 := oneAt_len_le hb
  omega

theorem eval_bitOrAt_any {δ : Ordinal.{0}} {d : ℕ} {b1 b2 b : Var}
    (h1 : WellScopedVar d b1 = true) (h2 : WellScopedVar d b2 = true)
    (hb : WellScopedVar d b = true) {h : WellScoped d (bitOrAt b1 b2 b) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (x1 x2 : Bool)
    (hv1 : (EvalVar b1 h1 A env).val = vnNat.{0} (if x1 then 1 else 0))
    (hv2 : (EvalVar b2 h2 A env).val = vnNat.{0} (if x2 then 1 else 0)) :
    Eval rankMem (bitOrAt b1 b2 b) h A env ↔
      (EvalVar b hb A env).val = vnNat.{0} (if (x1 || x2) then 1 else 0) := by
  unfold bitOrAt at h ⊢
  have c1 := ws_c (zeroAt_wellScoped h1) (ws_c (zeroAt_wellScoped h2) (zeroAt_wellScoped hb))
  have c2 := ws_c (orF_wellScoped (oneAt_wellScoped h1) (oneAt_wellScoped h2)) (oneAt_wellScoped hb)
  rw [eval_orF_iff_any c1 c2 A env,
    eval_c_any (zeroAt_wellScoped h1) (ws_c (zeroAt_wellScoped h2) (zeroAt_wellScoped hb)) A env,
    eval_c_any (zeroAt_wellScoped h2) (zeroAt_wellScoped hb) A env,
    eval_c_any (orF_wellScoped (oneAt_wellScoped h1) (oneAt_wellScoped h2)) (oneAt_wellScoped hb) A env,
    eval_orF_iff_any (oneAt_wellScoped h1) (oneAt_wellScoped h2) A env,
    eval_zeroAt_any h1 A env, eval_zeroAt_any h2 A env, eval_zeroAt_any hb A env,
    eval_oneAt_any h1 A env, eval_oneAt_any h2 A env, eval_oneAt_any hb A env,
    hv1, hv2, ← vnNat_one_eq_singleton, ← vnNat_zero]
  have h01 : vnNat.{0} 0 ≠ vnNat.{0} 1 := fun heq => by have := vnNat_injective heq; omega
  cases x1 <;> cases x2 <;> simp [h01, h01.symm]

end Kether.Garden
