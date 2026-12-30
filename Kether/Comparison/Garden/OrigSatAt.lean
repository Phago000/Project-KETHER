/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.OrigSyntaxAt
public import Kether.Comparison.Garden.GardenTowerAt

/-!
# M4A: Pure-`{∈}` Original Satisfaction, Strict Well-Orders, and Coherent Selector

Implements and certifies five pure-`{∈}` (`Kether.Formula`) components for Level IV:
1. Environment update (`isTotEnvUpdateAt`) and constant environment (`isTotEnvConstAt`)
   reusing `RankBridge.IsTotEnvUpdate`.
2. Strictly positive minimal-closure term evaluator (`origTermEvalAt`) for `OrigEvalTerm`.
3. Strictly positive minimal-closure signed satisfaction (`origSatAt`) for `OrigEvalWith`
   following `SignedSatCore.lean`'s `signedTableValid` architecture.
4. Pure-`{∈}` strict well-order predicate (`isStrictWellOrderOnAt`) for `IsStrictWellOrderOn`.
5. Coherent well-order selector (`isThetaOfWOAt`) and `thetaOfWOGraph` matching
   `thetaOfWellOrder h R α`.

Every formula is in Kether's pure 9-character `{∈}` language (zero equality primitive,
zero `iffF`, zero `sorry`, zero custom axioms) with explicit `*_wellScoped`, `*_len_le`
(`≤ C + K * d`), and proof-irrelevant `eval_*_any` certificates.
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

/-! ## Section 1: `O(1)` Evaluation & Variable-Lookup Combinators -/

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

private theorem eval_allN7_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 7) φ = true) {h : WellScoped d (allN 7 φ) = true}
    (a : M) (env : Fin d → M) :
    Eval E (allN 7 φ) h a env ↔
      ∀ y6 y5 y4 y3 y2 y1 y0 : M,
        Eval E φ hφ a
          (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) :=
  (eval_allN2_any (ws_allN (n := 5) hφ) a env).trans
    (forall_congr' fun _ => forall_congr' fun _ => eval_allN5_any hφ a _)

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

private theorem ev_l7 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 7) (liftBy 7 v) = true}
    (a y6 y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 7 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 (pushEnv y6 env))))))) =
      EvalVar v hv a env :=
  (ev_lstep hv a y0 _).trans ((ev_lstep hv a y1 _).trans (ev_l5 hv a y6 y5 y4 y3 y2 env))

private theorem nat_pair_inj {a b c d : ℕ} (h : Nat.pair a b = Nat.pair c d) :
    a = c ∧ b = d := by
  have hu := congrArg Nat.unpair h
  simpa [Nat.unpair_pair] using hu

private theorem mem_ambient_pair_right' {δ : Ordinal.{0}} {a b s : ZFSet.{0}}
    (hs : s ∈ ZFSet.vonNeumann δ) (hp : ZFSet.pair a b ∈ s) :
    b ∈ ZFSet.vonNeumann δ := by
  have hpV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hs hp
  have hsV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpV (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hsV (ZFSet.mem_pair.mpr (Or.inr rfl))

private theorem mem_ambient_of_kpair_mem' {δ : Ordinal.{0}} {a b : ZFSet.{0}}
    (hp : ZFSet.pair a b ∈ ZFSet.vonNeumann δ) :
    a ∈ ZFSet.vonNeumann δ ∧ b ∈ ZFSet.vonNeumann δ := by
  have ha := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hp (ZFSet.mem_pair.mpr (Or.inl rfl))
  have hb := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hp (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact ⟨(ZFSet.isTransitive_vonNeumann δ).subset_of_mem ha (ZFSet.mem_singleton.mpr rfl),
    (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hb (ZFSet.mem_pair.mpr (Or.inr rfl))⟩

private theorem encodeVar_varAt_len (k : ℕ) : (encodeVar (varAt k)).length = k + 2 := by
  rw [← varCost, varCost_varAt]

private theorem orF_len (φ ψ : Formula) : (orF φ ψ).len = φ.len + ψ.len + 4 := by
  simp [orF, formula_len_n, formula_len_c]; omega

/-! ### Reusable `natTagAt` (Works for Any Tag `k : ℕ`) -/

def natTagAt (tag : ℕ) (vx out : Var) : Formula :=
  .q (.c (smallNatAt tag (.b .z)) (natPairAt (.b .z) (liftVar vx) (liftVar out)))

private theorem natTagAt_ws (tag : ℕ) {d : ℕ} {vx out : Var}
    (hx : WellScopedVar d vx = true) (ho : WellScopedVar d out = true) :
    WellScoped d (natTagAt tag vx out) = true :=
  ws_q (ws_c (smallNatAt_wellScoped tag (ws_b0 d))
    (natPairAt_relWellScoped2 (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)))

private theorem natTagAt_len_le (tag : ℕ) {d : ℕ} {vx out : Var}
    (hx : WellScopedVar d vx = true) (ho : WellScopedVar d out = true) :
    (natTagAt tag vx out).len ≤ 16600 + 65 * tag + 470 * d := by
  unfold natTagAt; rw [formula_len_q, formula_len_c]
  have h1 := smallNatAt_len_le tag (ws_b0 d)
  have h2 := natPairAt_len_le (ws_b0 d) (liftVar_wellScoped hx) (liftVar_wellScoped ho)
  omega

private theorem eval_natTagAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (tag : ℕ) {d : ℕ} {vx out : Var}
    (hx : WellScopedVar d vx = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (natTagAt tag vx out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) {xn : ℕ}
    (hxval : (EvalVar vx hx A env).val = vnNat.{0} xn) :
    Eval rankMem (natTagAt tag vx out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (Nat.pair tag xn) := by
  unfold natTagAt at h ⊢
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

/-! ## Section 2: Component 1 — Environment Update & Constant-Environment Builders -/

/-- Pure-`{∈}` relation asserting `IsTotEnvUpdate U ρ vi vy ρ'` (reusing `RankBridge.IsTotEnvUpdate`). -/
def isTotEnvUpdateAt (U ρ vi vy ρ' : Var) : Formula :=
  .c (isTotEnvAt U ρ)
    (.c (isFiniteOrdAt vi)
      (.c (.m vy U)
        (.c (isTotEnvAt U ρ')
          (.c (graphMapsAt ρ' vi vy)
            (.q (.c (isOmegaAt (varAt 0))
              (allF (impF (.m (varAt 0) (varAt 1))
                (impF (.n (eqOrdAt (varAt 0) (liftBy 2 vi)))
                  (allF (impF (graphMapsAt (liftBy 3 ρ) (varAt 1) (varAt 0))
                    (graphMapsAt (liftBy 3 ρ') (varAt 1) (varAt 0)))))))))))))

theorem isTotEnvUpdateAt_wellScoped {d : ℕ} {U ρ vi vy ρ' : Var}
    (hU : WellScopedVar d U = true) (hρ : WellScopedVar d ρ = true)
    (hi : WellScopedVar d vi = true) (hy : WellScopedVar d vy = true)
    (hρ' : WellScopedVar d ρ' = true) :
    WellScoped d (isTotEnvUpdateAt U ρ vi vy ρ') = true :=
  ws_c (isTotEnvAt_wellScoped hU hρ)
    (ws_c (isFiniteOrdAt_wellScoped hi)
      (ws_c (ws_m hy hU)
        (ws_c (isTotEnvAt_wellScoped hU hρ')
          (ws_c (graphMapsAt_wellScoped hρ' hi hy)
            (ws_q (ws_c (isOmegaAt_wellScoped (ws_varAt (by omega)))
              (allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
                (impF_wellScoped (ws_n (eqOrdAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 2) hi)))
                  (allF_wellScoped (impF_wellScoped
                    (graphMapsAt_wellScoped (ws_liftBy (n := 3) hρ) (ws_varAt (by omega)) (ws_varAt (by omega)))
                    (graphMapsAt_wellScoped (ws_liftBy (n := 3) hρ') (ws_varAt (by omega)) (ws_varAt (by omega))))))))))))))

theorem isTotEnvUpdateAt_len_le {d : ℕ} {U ρ vi vy ρ' : Var}
    (hU : WellScopedVar d U = true) (hρ : WellScopedVar d ρ = true)
    (hi : WellScopedVar d vi = true) (hy : WellScopedVar d vy = true)
    (hρ' : WellScopedVar d ρ' = true) :
    (isTotEnvUpdateAt U ρ vi vy ρ').len ≤ 3600 + 140 * d := by
  unfold isTotEnvUpdateAt
  simp only [formula_len_c, formula_len_q, allF_len, impF_len, formula_len_m, formula_len_n]
  have h1 := isTotEnvAt_len_le hU hρ
  have h2 := isFiniteOrdAt_len_le hi
  have h3 := isTotEnvAt_len_le hU hρ'
  have h4 := graphMapsAt_len_le hρ' hi hy
  have h5 := isOmegaAt_len_le (d := d + 1) (ws_varAt (k := 0) (by omega))
  have h6 := eqOrdAt_len_le (d := d + 2) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 2) hi)
  have h7 := graphMapsAt_len_le (d := d + 3) (ws_liftBy (n := 3) hρ)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h8 := graphMapsAt_len_le (d := d + 3) (ws_liftBy (n := 3) hρ')
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have eU := encodeVar_len_of_ws hU
  have ey := encodeVar_len_of_ws hy
  have ev0 := encodeVar_varAt_len 0
  have ev1 := encodeVar_varAt_len 1
  omega

theorem eval_isTotEnvUpdateAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ)
    {d : ℕ} {U ρ vi vy ρ' : Var}
    (hU : WellScopedVar d U = true) (hρ : WellScopedVar d ρ = true)
    (hi : WellScopedVar d vi = true) (hy : WellScopedVar d vy = true)
    (hρ' : WellScopedVar d ρ' = true)
    {hws : WellScoped d (isTotEnvUpdateAt U ρ vi vy ρ') = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isTotEnvUpdateAt U ρ vi vy ρ') hws A0 env ↔
      IsTotEnvUpdate (EvalVar U hU A0 env).val (EvalVar ρ hρ A0 env).val
        (EvalVar vi hi A0 env).val (EvalVar vy hy A0 env).val
        (EvalVar ρ' hρ' A0 env).val := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  unfold isTotEnvUpdateAt at hws ⊢
  have w1 := isTotEnvAt_wellScoped hU hρ
  have w2 := isFiniteOrdAt_wellScoped hi
  have w3 := ws_m hy hU
  have w4 := isTotEnvAt_wellScoped hU hρ'
  have w5 := graphMapsAt_wellScoped hρ' hi hy
  have wO := isOmegaAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega))
  have wkm := ws_m (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega))
  have wneq := ws_n (eqOrdAt_wellScoped (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hi))
  have wg1 := graphMapsAt_wellScoped (ws_liftBy (n := 3) hρ)
    (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have wg2 := graphMapsAt_wellScoped (ws_liftBy (n := 3) hρ')
    (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have w6 := ws_q (ws_c wO (allF_wellScoped (impF_wellScoped wkm (impF_wellScoped wneq
    (allF_wellScoped (impF_wellScoped wg1 wg2))))))
  rw [eval_c_any w1 (ws_c w2 (ws_c w3 (ws_c w4 (ws_c w5 w6)))) A0 env]
  constructor
  · rintro ⟨e1, hrest⟩
    rw [eval_c_any w2 (ws_c w3 (ws_c w4 (ws_c w5 w6))) A0 env] at hrest; rcases hrest with ⟨e2, hrest⟩
    rw [eval_c_any w3 (ws_c w4 (ws_c w5 w6)) A0 env] at hrest; rcases hrest with ⟨e3, hrest⟩
    rw [eval_c_any w4 (ws_c w5 w6) A0 env] at hrest; rcases hrest with ⟨e4, hrest⟩
    rw [eval_c_any w5 w6 A0 env] at hrest; rcases hrest with ⟨e5, e6⟩
    have hEρ := (eval_isTotEnvAt_any hωδ hU hρ A0 env).mp e1
    rcases (eval_isFiniteOrdAt_any hi A0 env).mp e2 with ⟨in_, hiEq⟩
    have hyU : (EvalVar vy hy A0 env).val ∈ (EvalVar U hU A0 env).val :=
      (eval_m_any hy hU A0 env).mp e3
    have hEρ' := (eval_isTotEnvAt_any hωδ hU hρ' A0 env).mp e4
    have hgm := (eval_graphMapsAt_rankMem_iff_any hρ' hi hy A0 env).mp e5
    rcases (eval_q_any (ws_c wO (allF_wellScoped (impF_wellScoped wkm (impF_wellScoped wneq
      (allF_wellScoped (impF_wellScoped wg1 wg2)))))) A0 env).mp e6 with ⟨wr, hw⟩
    rcases (eval_c_any wO (allF_wellScoped (impF_wellScoped wkm (impF_wellScoped wneq
      (allF_wellScoped (impF_wellScoped wg1 wg2))))) A0 (pushEnv wr env)).mp hw with ⟨hwOm, hall⟩
    have hwEq : wr.val = Ordinal.omega0.toZFSet := by
      have := (eval_isOmegaAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) A0 (pushEnv wr env)).mp hwOm
      rwa [ev_v0] at this
    refine ⟨hEρ, by rw [hiEq]; exact vnNat_mem_omega0_toZFSet in_, hyU, hEρ', hgm, ?_⟩
    intro k hk hne w hkw
    rcases mem_omega0_toZFSet_iff.mp hk with ⟨kn, rfl⟩
    let kr : RankModel δ := ⟨vnNat.{0} kn, vnNat_mem_vonNeumann_of_omega0_le hωle kn⟩
    let wr_v : RankModel δ := ⟨w, mem_ambient_pair_right' (EvalVar ρ hρ A0 env).property (graphMaps_iff_pair_mem.mp hkw)⟩
    have s1 := (eval_allF_iff_any (impF_wellScoped wkm (impF_wellScoped wneq
      (allF_wellScoped (impF_wellScoped wg1 wg2)))) A0 (pushEnv wr env)).mp hall kr
    have s2 := (eval_impF_iff_any wkm (impF_wellScoped wneq
      (allF_wellScoped (impF_wellScoped wg1 wg2))) A0 _).mp s1
      ((eval_m_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr (by
        change kr.val ∈ (EvalVar (varAt 1) _ A0 _).val
        rw [ev_v1, hwEq]; exact hk))
    have s3 := (eval_impF_iff_any wneq (allF_wellScoped (impF_wellScoped wg1 wg2)) A0 _).mp s2
      ((eval_n_any (eqOrdAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 2) hi)) A0 _).mpr (by
        intro heq
        have := (eval_eqOrdAt_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hi) A0 _ kn in_
          (by rw [ev_v0]) (by rw [ev_l2 hi, hiEq])).mp heq
        exact hne (by rw [this, hiEq])))
    have s4 := (eval_allF_iff_any (impF_wellScoped wg1 wg2) A0 _).mp s3 wr_v
    have s5 := (eval_impF_iff_any wg1 wg2 A0 _).mp s4
      ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hρ) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr (by
        rw [ev_l3 hρ, ev_v1, ev_v0]; exact hkw))
    have s6 := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hρ') (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp s5
    rwa [ev_l3 hρ', ev_v1, ev_v0] at s6
  · rintro ⟨hEρ, hiω, hyU, hEρ', hgm, hother⟩
    rcases mem_omega0_toZFSet_iff.mp hiω with ⟨in_, hiEq⟩
    refine ⟨(eval_isTotEnvAt_any hωδ hU hρ A0 env).mpr hEρ,
      (eval_isFiniteOrdAt_any hi A0 env).mpr ⟨in_, hiEq⟩,
      (eval_m_any hy hU A0 env).mpr hyU,
      (eval_isTotEnvAt_any hωδ hU hρ' A0 env).mpr hEρ',
      (eval_graphMapsAt_rankMem_iff_any hρ' hi hy A0 env).mpr hgm, ?_⟩
    let wr : RankModel δ := ⟨Ordinal.omega0.toZFSet, omega0_toZFSet_mem_vonNeumann hωδ⟩
    rw [eval_q_any (ws_c wO (allF_wellScoped (impF_wellScoped wkm (impF_wellScoped wneq
      (allF_wellScoped (impF_wellScoped wg1 wg2)))))) A0 env]
    refine ⟨wr, ?_⟩
    rw [eval_c_any wO (allF_wellScoped (impF_wellScoped wkm (impF_wellScoped wneq
      (allF_wellScoped (impF_wellScoped wg1 wg2))))) A0 _]
    refine ⟨(eval_isOmegaAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) A0 _).mpr (by rw [ev_v0]), ?_⟩
    rw [eval_allF_iff_any (impF_wellScoped wkm (impF_wellScoped wneq
      (allF_wellScoped (impF_wellScoped wg1 wg2)))) A0 _]
    intro kr
    rw [eval_impF_iff_any wkm (impF_wellScoped wneq
      (allF_wellScoped (impF_wellScoped wg1 wg2))) A0 _]
    intro hkm
    have hkω : kr.val ∈ Ordinal.omega0.toZFSet := by
      have := (eval_m_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hkm
      change kr.val ∈ (EvalVar (varAt 1) _ A0 _).val at this
      rwa [ev_v1] at this
    rcases mem_omega0_toZFSet_iff.mp hkω with ⟨kn, hkEq⟩
    rw [eval_impF_iff_any wneq (allF_wellScoped (impF_wellScoped wg1 wg2)) A0 _]
    intro hneq
    have hkne : kr.val ≠ (EvalVar vi hi A0 env).val := by
      intro heq
      apply (eval_n_any (eqOrdAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 2) hi)) A0 _).mp hneq
      apply (eval_eqOrdAt_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hi) A0 _ kn in_
        (by rw [ev_v0, hkEq]) (by rw [ev_l2 hi, hiEq])).mpr
      exact vnNat_injective (hkEq.symm.trans (heq.trans hiEq))
    rw [eval_allF_iff_any (impF_wellScoped wg1 wg2) A0 _]
    intro wr_v
    rw [eval_impF_iff_any wg1 wg2 A0 _]
    intro hg1
    have hg1' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hρ)
      (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hg1
    rw [ev_l3 hρ, ev_v1, ev_v0] at hg1'
    exact (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hρ')
      (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
      (by rw [ev_l3 hρ', ev_v1, ev_v0]; exact hother kr.val hkω hkne wr_v.val hg1')

/-- Pure-`{∈}` relation asserting `vx ∈ U ∧ ρ = totEnvGraph U (fun _ => vx)`. -/
def isTotEnvConstAt (U vx ρ : Var) : Formula :=
  .c (isTotEnvAt U ρ)
    (.c (.m vx U)
      (.q (.c (isOmegaAt (varAt 0))
        (allF (impF (.m (varAt 0) (varAt 1))
          (graphMapsAt (liftBy 2 ρ) (varAt 0) (liftBy 2 vx)))))))

theorem isTotEnvConstAt_wellScoped {d : ℕ} {U vx ρ : Var}
    (hU : WellScopedVar d U = true) (hx : WellScopedVar d vx = true)
    (hρ : WellScopedVar d ρ = true) :
    WellScoped d (isTotEnvConstAt U vx ρ) = true :=
  ws_c (isTotEnvAt_wellScoped hU hρ)
    (ws_c (ws_m hx hU)
      (ws_q (ws_c (isOmegaAt_wellScoped (ws_varAt (by omega)))
        (allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
          (graphMapsAt_wellScoped (ws_liftBy (n := 2) hρ) (ws_varAt (by omega)) (ws_liftBy (n := 2) hx)))))))

theorem isTotEnvConstAt_len_le {d : ℕ} {U vx ρ : Var}
    (hU : WellScopedVar d U = true) (hx : WellScopedVar d vx = true)
    (hρ : WellScopedVar d ρ = true) :
    (isTotEnvConstAt U vx ρ).len ≤ 1700 + 60 * d := by
  unfold isTotEnvConstAt
  simp only [formula_len_c, formula_len_q, allF_len, impF_len, formula_len_m]
  have h1 := isTotEnvAt_len_le hU hρ
  have h2 := isOmegaAt_len_le (d := d + 1) (ws_varAt (k := 0) (by omega))
  have h3 := graphMapsAt_len_le (d := d + 2) (ws_liftBy (n := 2) hρ)
    (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 2) hx)
  have eU := encodeVar_len_of_ws hU
  have ex := encodeVar_len_of_ws hx
  have ev0 := encodeVar_varAt_len 0
  have ev1 := encodeVar_varAt_len 1
  omega

theorem eval_isTotEnvConstAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ)
    {d : ℕ} {U vx ρ : Var}
    (hU : WellScopedVar d U = true) (hx : WellScopedVar d vx = true)
    (hρ : WellScopedVar d ρ = true)
    {hws : WellScoped d (isTotEnvConstAt U vx ρ) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isTotEnvConstAt U vx ρ) hws A0 env ↔
      (EvalVar vx hx A0 env).val ∈ (EvalVar U hU A0 env).val ∧
      (EvalVar ρ hρ A0 env).val =
        totEnvGraph (EvalVar U hU A0 env).val (fun _ => (EvalVar vx hx A0 env).val) := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  unfold isTotEnvConstAt at hws ⊢
  have w1 := isTotEnvAt_wellScoped hU hρ
  have w2 := ws_m hx hU
  have wO := isOmegaAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega))
  have wkm := ws_m (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega))
  have wg := graphMapsAt_wellScoped (ws_liftBy (n := 2) hρ)
    (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hx)
  have w3 := ws_q (ws_c wO (allF_wellScoped (impF_wellScoped wkm wg)))
  rw [eval_c_any w1 (ws_c w2 w3) A0 env]
  constructor
  · rintro ⟨e1, hrest⟩
    rw [eval_c_any w2 w3 A0 env] at hrest; rcases hrest with ⟨e2, e3⟩
    have hEρ := (eval_isTotEnvAt_any hωδ hU hρ A0 env).mp e1
    have hxU : (EvalVar vx hx A0 env).val ∈ (EvalVar U hU A0 env).val :=
      (eval_m_any hx hU A0 env).mp e2
    rcases (eval_q_any (ws_c wO (allF_wellScoped (impF_wellScoped wkm wg))) A0 env).mp e3 with ⟨wr, hw⟩
    rcases (eval_c_any wO (allF_wellScoped (impF_wellScoped wkm wg)) A0 (pushEnv wr env)).mp hw
      with ⟨hwOm, hall⟩
    have hwEq : wr.val = Ordinal.omega0.toZFSet := by
      have := (eval_isOmegaAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) A0 (pushEnv wr env)).mp hwOm
      rwa [ev_v0] at this
    refine ⟨hxU, isTotEnv_ext hEρ (isTotEnv_totEnvGraph (fun _ => hxU)) ?_⟩
    intro n w hnw
    let kr : RankModel δ := ⟨vnNat.{0} n, vnNat_mem_vonNeumann_of_omega0_le hωle n⟩
    have s1 := (eval_allF_iff_any (impF_wellScoped wkm wg) A0 (pushEnv wr env)).mp hall kr
    have s2 := (eval_impF_iff_any wkm wg A0 _).mp s1
      ((eval_m_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr (by
        change kr.val ∈ (EvalVar (varAt 1) _ A0 _).val
        rw [ev_v1, hwEq]; exact vnNat_mem_omega0_toZFSet n))
    have s3 := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hρ)
      (ws_varAt (by omega)) (ws_liftBy (n := 2) hx) A0 _).mp s2
    rw [ev_l2 hρ, ev_v0, ev_l2 hx] at s3
    rcases hEρ.1.2 (vnNat.{0} n) (vnNat_mem_omega0_toZFSet n) with ⟨_, _, huniq⟩
    have hweq : w = (EvalVar vx hx A0 env).val := (huniq w hnw).trans (huniq _ s3).symm
    rw [hweq]
    exact (graphMaps_totEnvGraph_vnNat_iff (fun _ => hxU) n _).mpr rfl
  · rintro ⟨hxU, hρeq⟩
    refine ⟨(eval_isTotEnvAt_any hωδ hU hρ A0 env).mpr (by rw [hρeq]; exact isTotEnv_totEnvGraph (fun _ => hxU)),
      (eval_m_any hx hU A0 env).mpr hxU, ?_⟩
    let wr : RankModel δ := ⟨Ordinal.omega0.toZFSet, omega0_toZFSet_mem_vonNeumann hωδ⟩
    rw [eval_q_any (ws_c wO (allF_wellScoped (impF_wellScoped wkm wg))) A0 env]
    refine ⟨wr, ?_⟩
    rw [eval_c_any wO (allF_wellScoped (impF_wellScoped wkm wg)) A0 _]
    refine ⟨(eval_isOmegaAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) A0 _).mpr (by rw [ev_v0]), ?_⟩
    rw [eval_allF_iff_any (impF_wellScoped wkm wg) A0 _]
    intro kr
    rw [eval_impF_iff_any wkm wg A0 _]
    intro hkm
    have hkω : kr.val ∈ Ordinal.omega0.toZFSet := by
      have := (eval_m_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hkm
      change kr.val ∈ (EvalVar (varAt 1) _ A0 _).val at this
      rwa [ev_v1] at this
    rcases mem_omega0_toZFSet_iff.mp hkω with ⟨n, hkEq⟩
    exact (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hρ)
      (ws_varAt (by omega)) (ws_liftBy (n := 2) hx) A0 _).mpr (by
        rw [ev_l2 hρ, ev_v0, ev_l2 hx, hρeq, hkEq]
        exact (graphMaps_totEnvGraph_vnNat_iff (fun _ => hxU) n _).mpr rfl)

/-! ## Section 3: Component 2 — Pure-`{∈}` `OrigTerm` Evaluation (`origTermEvalAt`) -/

/-- A term-evaluation table entry `⟨tc, ⟨ρ, out⟩⟩`. -/
noncomputable def termEvalEntry (tc : ℕ) (ρ out : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.pair (vnNat.{0} tc) (ZFSet.pair ρ out)

theorem termEvalEntry_inj {tc₁ tc₂ : ℕ} {ρ₁ ρ₂ out₁ out₂ : ZFSet.{0}}
    (h : termEvalEntry tc₁ ρ₁ out₁ = termEvalEntry tc₂ ρ₂ out₂) :
    tc₁ = tc₂ ∧ ρ₁ = ρ₂ ∧ out₁ = out₂ := by
  unfold termEvalEntry at h
  rcases ZFSet.pair_inj.mp h with ⟨htc, hro⟩
  rcases ZFSet.pair_inj.mp hro with ⟨hρ, ho⟩
  exact ⟨vnNat_injective htc, hρ, ho⟩

theorem rank_termEvalEntry_lt {U ρ out : ZFSet.{0}} (hρ : IsTotEnv U ρ) (ho : out ∈ U) (tc : ℕ) :
    (termEvalEntry tc ρ out).rank < max Ordinal.omega0 U.rank + ((8 : ℕ) : Ordinal.{0}) := by
  set α := max Ordinal.omega0 U.rank
  have hρr : ρ.rank ≤ α + ((3 : ℕ) : Ordinal.{0}) := isTotEnv_rank_le hρ
  have hor : out.rank ≤ α + ((3 : ℕ) : Ordinal.{0}) :=
    le_trans (le_of_lt (ZFSet.rank_lt_of_mem ho)) (le_trans (le_max_right _ _) le_self_add)
  have hpair1 : (ZFSet.pair ρ out).rank ≤ α + ((5 : ℕ) : Ordinal.{0}) := by
    calc
      (ZFSet.pair ρ out).rank ≤ (α + ((3 : ℕ) : Ordinal.{0})) + (2 : Ordinal.{0}) :=
        rank_kpair_le hρr hor
      _ = α + ((5 : ℕ) : Ordinal.{0}) := by
        rw [add_assoc, show ((3 : ℕ) : Ordinal.{0}) + (2 : Ordinal.{0}) = ((5 : ℕ) : Ordinal.{0}) by
          rw [show (2 : Ordinal.{0}) = ((2 : ℕ) : Ordinal.{0}) from rfl, ← Nat.cast_add]]
  have htcr : (vnNat.{0} tc).rank ≤ α + ((5 : ℕ) : Ordinal.{0}) := by
    rw [rank_vnNat]
    exact le_trans (le_of_lt (Ordinal.lt_omega0.mpr ⟨tc, rfl⟩)) (le_trans (le_max_left _ _) le_self_add)
  have hpair2 : (termEvalEntry tc ρ out).rank ≤ α + ((7 : ℕ) : Ordinal.{0}) := by
    calc
      (termEvalEntry tc ρ out).rank ≤ (α + ((5 : ℕ) : Ordinal.{0})) + (2 : Ordinal.{0}) :=
        rank_kpair_le htcr hpair1
      _ = α + ((7 : ℕ) : Ordinal.{0}) := by
        rw [add_assoc, show ((5 : ℕ) : Ordinal.{0}) + (2 : Ordinal.{0}) = ((7 : ℕ) : Ordinal.{0}) by
          rw [show (2 : Ordinal.{0}) = ((2 : ℕ) : Ordinal.{0}) from rfl, ← Nat.cast_add]]
  exact lt_of_le_of_lt hpair2 (rank_lt_add_nat_succ (α := α) 7)

/-- Table membership `⟨tc, ⟨ρ, out⟩⟩ ∈ T` in pure `{∈}`. -/
def hasTermEvalAt (tc ρ out T : Var) : Formula :=
  .q (.c (kpairAt (.b .z) (liftVar ρ) (liftVar out))
    (hasPairAt (liftVar tc) (.b .z) (liftVar T)))

theorem hasTermEvalAt_wellScoped {d : ℕ} {tc ρ out T : Var}
    (htc : WellScopedVar d tc = true) (hρ : WellScopedVar d ρ = true)
    (ho : WellScopedVar d out = true) (hT : WellScopedVar d T = true) :
    WellScoped d (hasTermEvalAt tc ρ out T) = true :=
  ws_q (ws_c (kpairAt_wellScoped (ws_b0 d) (liftVar_wellScoped hρ) (liftVar_wellScoped ho))
    (hasPairAt_wellScoped (liftVar_wellScoped htc) (ws_b0 d) (liftVar_wellScoped hT)))

theorem hasTermEvalAt_len_le {d : ℕ} {tc ρ out T : Var}
    (htc : WellScopedVar d tc = true) (hρ : WellScopedVar d ρ = true)
    (ho : WellScopedVar d out = true) (hT : WellScopedVar d T = true) :
    (hasTermEvalAt tc ρ out T).len ≤ 400 + 20 * d := by
  unfold hasTermEvalAt; rw [formula_len_q, formula_len_c]
  have h1 := kpairAt_len_le (ws_b0 d) (liftVar_wellScoped hρ) (liftVar_wellScoped ho)
  have h2 := hasPairAt_len_le (liftVar_wellScoped htc) (ws_b0 d) (liftVar_wellScoped hT)
  omega

theorem eval_hasTermEvalAt_any {δ : Ordinal.{0}} {d : ℕ} {tc ρ out T : Var}
    (htc : WellScopedVar d tc = true) (hρ : WellScopedVar d ρ = true)
    (ho : WellScopedVar d out = true) (hT : WellScopedVar d T = true)
    {hws : WellScoped d (hasTermEvalAt tc ρ out T) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (hasTermEvalAt tc ρ out T) hws A env ↔
      ZFSet.pair (EvalVar tc htc A env).val
        (ZFSet.pair (EvalVar ρ hρ A env).val (EvalVar out ho A env).val) ∈
        (EvalVar T hT A env).val := by
  unfold hasTermEvalAt at hws ⊢
  have h1 := kpairAt_wellScoped (ws_b0 d) (liftVar_wellScoped hρ) (liftVar_wellScoped ho)
  have h2 := hasPairAt_wellScoped (liftVar_wellScoped htc) (ws_b0 d) (liftVar_wellScoped hT)
  rw [eval_q_any (ws_c h1 h2) A env]
  constructor
  · rintro ⟨pr, hbd⟩
    rcases (eval_c_any h1 h2 A (pushEnv pr env)).mp hbd with ⟨hkp, hhp⟩
    have hkpeq := (eval_kpairAt_any (ws_b0 d) (liftVar_wellScoped hρ) (liftVar_wellScoped ho) A _).mp hkp
    rw [evalVar_b0_eq, evalVar_liftVar_eq hρ, evalVar_liftVar_eq ho] at hkpeq
    have hhpeq := (eval_hasPairAt_any (liftVar_wellScoped htc) (ws_b0 d) (liftVar_wellScoped hT) A _).mp hhp
    rwa [evalVar_liftVar_eq htc, evalVar_b0_eq, evalVar_liftVar_eq hT, hkpeq] at hhpeq
  · intro hmem
    have hpV := mem_ambient_pair_right' (EvalVar T hT A env).property hmem
    let pr : RankModel δ := ⟨ZFSet.pair (EvalVar ρ hρ A env).val (EvalVar out ho A env).val, hpV⟩
    refine ⟨pr, (eval_c_any h1 h2 A (pushEnv pr env)).mpr ⟨
      (eval_kpairAt_any (ws_b0 d) (liftVar_wellScoped hρ) (liftVar_wellScoped ho) A _).mpr
        (by rw [evalVar_b0_eq, evalVar_liftVar_eq hρ, evalVar_liftVar_eq ho]),
      (eval_hasPairAt_any (liftVar_wellScoped htc) (ws_b0 d) (liftVar_wellScoped hT) A _).mpr
        (by rw [evalVar_liftVar_eq htc, evalVar_b0_eq, evalVar_liftVar_eq hT]; exact hmem)⟩⟩

/-! ### Positive Term-Evaluation Closure Clauses -/

def teClauseVarAt (U T : Var) : Formula :=
  -- ρ=3, i=2, tc=1, out=0
  allN 4 (impF
    (.c (isTotEnvAt (liftBy 4 U) (varAt 3))
      (.c (isFiniteOrdAt (varAt 2))
        (.c (natTagAt 0 (varAt 2) (varAt 1))
          (graphMapsAt (varAt 3) (varAt 2) (varAt 0)))))
    (hasTermEvalAt (varAt 1) (varAt 3) (varAt 0) (liftBy 4 T)))

def teClauseConstAt (U T : Var) : Formula :=
  -- ρ=3, i=2, tc=1, out=0
  allN 4 (impF
    (.c (isTotEnvAt (liftBy 4 U) (varAt 3))
      (.c (isFiniteOrdAt (varAt 2))
        (.c (natTagAt 1 (varAt 2) (varAt 1))
          (zeroAt (varAt 0)))))
    (hasTermEvalAt (varAt 1) (varAt 3) (varAt 0) (liftBy 4 T)))

def teClauseUnivAt (U uFn T : Var) : Formula :=
  -- ρ=4, t'=3, tc=2, v=1, out=0
  allN 5 (impF
    (.c (isTotEnvAt (liftBy 5 U) (varAt 4))
      (.c (isFiniteOrdAt (varAt 3))
        (.c (natTagAt 2 (varAt 3) (varAt 2))
          (.c (hasTermEvalAt (varAt 3) (varAt 4) (varAt 1) (liftBy 5 T))
            (graphMapsAt (liftBy 5 uFn) (varAt 1) (varAt 0))))))
    (hasTermEvalAt (varAt 2) (varAt 4) (varAt 0) (liftBy 5 T)))

def teClauseThetaAt (U tFn T : Var) : Formula :=
  -- ρ=4, t'=3, tc=2, v=1, out=0
  allN 5 (impF
    (.c (isTotEnvAt (liftBy 5 U) (varAt 4))
      (.c (isFiniteOrdAt (varAt 3))
        (.c (natTagAt 3 (varAt 3) (varAt 2))
          (.c (hasTermEvalAt (varAt 3) (varAt 4) (varAt 1) (liftBy 5 T))
            (graphMapsAt (liftBy 5 tFn) (varAt 1) (varAt 0))))))
    (hasTermEvalAt (varAt 2) (varAt 4) (varAt 0) (liftBy 5 T)))

def teClauseFuncAt (U T : Var) : Formula :=
  -- ρ=5, i=4, args=3, ia=2, tc=1, out=0
  allN 6 (impF
    (.c (isTotEnvAt (liftBy 6 U) (varAt 5))
      (.c (isFiniteOrdAt (varAt 4))
        (.c (isFiniteOrdAt (varAt 3))
          (.c (natPairAt (varAt 4) (varAt 3) (varAt 2))
            (.c (natTagAt 4 (varAt 2) (varAt 1))
              (zeroAt (varAt 0)))))))
    (hasTermEvalAt (varAt 1) (varAt 5) (varAt 0) (liftBy 6 T)))

/-- Full positive closure predicate for `OrigTerm` evaluation. -/
def origTermEvalClosedAt (U uFn tFn T : Var) : Formula :=
  .c (teClauseVarAt U T)
    (.c (teClauseConstAt U T)
      (.c (teClauseUnivAt U uFn T)
        (.c (teClauseThetaAt U tFn T)
          (teClauseFuncAt U T))))

/-- Pure-`{∈}` minimal-closure `OrigTerm` evaluation: `∀ T, Closed(T) → ⟨tc, ρ, out⟩ ∈ T`. -/
def origTermEvalAt (U uFn tFn tc ρ out : Var) : Formula :=
  allF (impF (origTermEvalClosedAt (liftVar U) (liftVar uFn) (liftVar tFn) (.b .z))
    (hasTermEvalAt (liftVar tc) (liftVar ρ) (liftVar out) (.b .z)))

theorem origTermEvalClosedAt_wellScoped {d : ℕ} {U uFn tFn T : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hT : WellScopedVar d T = true) :
    WellScoped d (origTermEvalClosedAt U uFn tFn T) = true := by
  unfold origTermEvalClosedAt teClauseVarAt teClauseConstAt teClauseUnivAt teClauseThetaAt teClauseFuncAt
  refine ws_c ?_ (ws_c ?_ (ws_c ?_ (ws_c ?_ ?_)))
  · exact ws_allN (n := 4) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 4) hU) (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (natTagAt_ws 0 (ws_varAt (by omega)) (ws_varAt (by omega)))
            (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))))))
      (hasTermEvalAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT)))
  · exact ws_allN (n := 4) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 4) hU) (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (natTagAt_ws 1 (ws_varAt (by omega)) (ws_varAt (by omega)))
            (zeroAt_wellScoped (ws_varAt (by omega))))))
      (hasTermEvalAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT)))
  · exact ws_allN (n := 5) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (natTagAt_ws 2 (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (hasTermEvalAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT))
              (graphMapsAt_wellScoped (ws_liftBy (n := 5) hu) (ws_varAt (by omega)) (ws_varAt (by omega)))))))
      (hasTermEvalAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT)))
  · exact ws_allN (n := 5) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (natTagAt_ws 3 (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (hasTermEvalAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT))
              (graphMapsAt_wellScoped (ws_liftBy (n := 5) ht) (ws_varAt (by omega)) (ws_varAt (by omega)))))))
      (hasTermEvalAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT)))
  · exact ws_allN (n := 6) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 6) hU) (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
            (ws_c (natPairAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (natTagAt_ws 4 (ws_varAt (by omega)) (ws_varAt (by omega)))
                (zeroAt_wellScoped (ws_varAt (by omega))))))))
      (hasTermEvalAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hT)))

theorem origTermEvalAt_wellScoped {d : ℕ} {U uFn tFn tc ρ out : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (htc : WellScopedVar d tc = true)
    (hρ : WellScopedVar d ρ = true) (ho : WellScopedVar d out = true) :
    WellScoped d (origTermEvalAt U uFn tFn tc ρ out) = true :=
  allF_wellScoped (impF_wellScoped
    (origTermEvalClosedAt_wellScoped (liftVar_wellScoped hU) (liftVar_wellScoped hu) (liftVar_wellScoped ht) (ws_b0 d))
    (hasTermEvalAt_wellScoped (liftVar_wellScoped htc) (liftVar_wellScoped hρ) (liftVar_wellScoped ho) (ws_b0 d)))

theorem origTermEvalClosedAt_len_le {d : ℕ} {U uFn tFn T : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hT : WellScopedVar d T = true) :
    (origTermEvalClosedAt U uFn tFn T).len ≤ 140000 + 3600 * d := by
  unfold origTermEvalClosedAt teClauseVarAt teClauseConstAt teClauseUnivAt teClauseThetaAt teClauseFuncAt
  simp only [formula_len_c, allN_len, impF_len]
  have vE := isTotEnvAt_len_le (ws_liftBy (n := 4) hU) (ws_varAt (k := 3) (by omega))
  have vF := isFiniteOrdAt_len_le (d := d + 4) (ws_varAt (k := 2) (by omega))
  have vT := natTagAt_len_le 0 (d := d + 4) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have vG := graphMapsAt_len_le (d := d + 4) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have vH := hasTermEvalAt_len_le (d := d + 4) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 4) hT)
  have cT := natTagAt_len_le 1 (d := d + 4) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have cZ := zeroAt_len_le (d := d + 4) (ws_varAt (k := 0) (by omega))
  have uE := isTotEnvAt_len_le (ws_liftBy (n := 5) hU) (ws_varAt (k := 4) (by omega))
  have uF := isFiniteOrdAt_len_le (d := d + 5) (ws_varAt (k := 3) (by omega))
  have uT := natTagAt_len_le 2 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have uH1 := hasTermEvalAt_len_le (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 5) hT)
  have uG := graphMapsAt_len_le (d := d + 5) (ws_liftBy (n := 5) hu) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have uH2 := hasTermEvalAt_len_le (d := d + 5) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
  have tT := natTagAt_len_le 3 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have tG := graphMapsAt_len_le (d := d + 5) (ws_liftBy (n := 5) ht) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have fE := isTotEnvAt_len_le (ws_liftBy (n := 6) hU) (ws_varAt (k := 5) (by omega))
  have fF1 := isFiniteOrdAt_len_le (d := d + 6) (ws_varAt (k := 4) (by omega))
  have fF2 := isFiniteOrdAt_len_le (d := d + 6) (ws_varAt (k := 3) (by omega))
  have fNP := natPairAt_len_le (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have fT := natTagAt_len_le 4 (d := d + 6) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have fZ := zeroAt_len_le (d := d + 6) (ws_varAt (k := 0) (by omega))
  have fH := hasTermEvalAt_len_le (d := d + 6) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
  omega

theorem origTermEvalAt_len_le {d : ℕ} {U uFn tFn tc ρ out : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (htc : WellScopedVar d tc = true)
    (hρ : WellScopedVar d ρ = true) (ho : WellScopedVar d out = true) :
    (origTermEvalAt U uFn tFn tc ρ out).len ≤ 145000 + 3700 * d := by
  unfold origTermEvalAt; rw [allF_len, impF_len]
  have h1 := origTermEvalClosedAt_len_le (liftVar_wellScoped hU) (liftVar_wellScoped hu) (liftVar_wellScoped ht) (ws_b0 d)
  have h2 := hasTermEvalAt_len_le (liftVar_wellScoped htc) (liftVar_wellScoped hρ) (liftVar_wellScoped ho) (ws_b0 d)
  omega

/-! ### Semantic Closure & Soundness Table for `OrigTerm` Evaluation -/

/-- Semantic closure corresponding to `origTermEvalClosedAt`. -/
def OrigTermEvalClosed (U uFn tFn T : ZFSet.{0}) : Prop :=
  (∀ (i : ℕ) (ρ out : ZFSet.{0}), IsTotEnv U ρ → GraphMaps ρ (vnNat.{0} i) out →
      termEvalEntry (Nat.pair 0 i) ρ out ∈ T) ∧
  (∀ (i : ℕ) (ρ : ZFSet.{0}), IsTotEnv U ρ →
      termEvalEntry (Nat.pair 1 i) ρ ∅ ∈ T) ∧
  (∀ (tc' : ℕ) (ρ v out : ZFSet.{0}), IsTotEnv U ρ →
      termEvalEntry tc' ρ v ∈ T → GraphMaps uFn v out →
      termEvalEntry (Nat.pair 2 tc') ρ out ∈ T) ∧
  (∀ (tc' : ℕ) (ρ v out : ZFSet.{0}), IsTotEnv U ρ →
      termEvalEntry tc' ρ v ∈ T → GraphMaps tFn v out →
      termEvalEntry (Nat.pair 3 tc') ρ out ∈ T) ∧
  (∀ (i args : ℕ) (ρ : ZFSet.{0}), IsTotEnv U ρ →
      termEvalEntry (Nat.pair 4 (Nat.pair i args)) ρ ∅ ∈ T)

private theorem origTermEvalClosed_contains {U : ZFSet.{0}} {uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}}
    {T : ZFSet.{0}}
    (hT : OrigTermEvalClosed U (graphOfFn U U uFnFn) (graphOfFn U U tFnFn) T)
    (h0 : (∅ : ZFSet.{0}) ∈ U)
    (hu : ∀ vx ∈ U, uFnFn vx ∈ U) (ht : ∀ vx ∈ U, tFnFn vx ∈ U)
    (e : ℕ → ZFSet.{0}) (he : ∀ k, e k ∈ U) :
    ∀ tm : OrigTerm,
      termEvalEntry (origTermCode tm) (totEnvGraph U e) (OrigEvalTerm U uFnFn tFnFn e tm) ∈ T := by
  have hρ := isTotEnv_totEnvGraph he
  exact @OrigTerm.rec
    (fun tm => termEvalEntry (origTermCode tm) (totEnvGraph U e) (OrigEvalTerm U uFnFn tFnFn e tm) ∈ T)
    (fun _ => True)
    (fun i => hT.1 i _ (e i) hρ ((graphMaps_totEnvGraph_vnNat_iff he i (e i)).mpr rfl))
    (fun i => hT.2.1 i _ hρ)
    (fun t' ih => hT.2.2.1 (origTermCode t') _ _ _ hρ ih
      ((graphMaps_graphOfFn_iff hu).mpr ⟨origEvalTerm_mem_of_closed U uFnFn tFnFn h0 hu ht e he t', rfl⟩))
    (fun t' ih => hT.2.2.2.1 (origTermCode t') _ _ _ hρ ih
      ((graphMaps_graphOfFn_iff ht).mpr ⟨origEvalTerm_mem_of_closed U uFnFn tFnFn h0 hu ht e he t', rfl⟩))
    (fun i args _ => hT.2.2.2.2 i (origTermListCode args) _ hρ)
    trivial
    (fun _ _ _ _ => trivial)

/-- Soundness witness table for `origTermEvalAt` (handles junk codes automatically!). -/
noncomputable def origTermEvalTable (U : ZFSet.{0}) (uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ (tc : ℕ) (ρ out : ZFSet.{0}),
      IsTotEnv U ρ ∧ out ∈ U ∧ p = termEvalEntry tc ρ out ∧
      (∀ (tm : OrigTerm) (e : ℕ → ZFSet.{0}), (∀ k, e k ∈ U) →
        tc = origTermCode tm → ρ = totEnvGraph U e → out = OrigEvalTerm U uFnFn tFnFn e tm))
    (ZFSet.vonNeumann (max Ordinal.omega0 U.rank + ((8 : ℕ) : Ordinal.{0})))

theorem mem_origTermEvalTable_iff {U : ZFSet.{0}} {uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}}
    {tc : ℕ} {ρ out : ZFSet.{0}} (hρ : IsTotEnv U ρ) (ho : out ∈ U) :
    termEvalEntry tc ρ out ∈ origTermEvalTable U uFnFn tFnFn ↔
      ∀ (tm : OrigTerm) (e : ℕ → ZFSet.{0}), (∀ k, e k ∈ U) →
        tc = origTermCode tm → ρ = totEnvGraph U e → out = OrigEvalTerm U uFnFn tFnFn e tm := by
  unfold origTermEvalTable
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, tc', ρ', out', _, _, heq, hspec⟩
    rcases termEvalEntry_inj heq with ⟨rfl, rfl, rfl⟩
    exact hspec
  · intro hspec
    exact ⟨ZFSet.mem_vonNeumann.mpr (rank_termEvalEntry_lt hρ ho tc), tc, ρ, out, hρ, ho, rfl, hspec⟩

theorem origTermEvalTable_mem_ambient {γ δ : Ordinal.{0}} (hlim : Order.IsSuccLimit δ) (hγδ : γ < δ)
    (hωγ : Ordinal.omega0 ≤ γ) {U : ZFSet.{0}} (hU : U.rank ≤ γ)
    (uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}) :
    origTermEvalTable U uFnFn tFnFn ∈ ZFSet.vonNeumann δ := by
  apply mem_ambient_of_rank_le_add_nat hlim hγδ (c := 8)
  rw [ZFSet.rank_le_iff]
  intro p hp
  have hlt := ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1
  exact lt_of_lt_of_le hlt (add_le_add_left (max_le hωγ hU) ((8 : ℕ) : Ordinal.{0}))

private theorem origTermEvalClosed_table {U : ZFSet.{0}} {uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}}
    (h0 : (∅ : ZFSet.{0}) ∈ U)
    (hu : ∀ vx ∈ U, uFnFn vx ∈ U) (ht : ∀ vx ∈ U, tFnFn vx ∈ U) :
    OrigTermEvalClosed U (graphOfFn U U uFnFn) (graphOfFn U U tFnFn)
      (origTermEvalTable U uFnFn tFnFn) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i ρ out hρ hi
    have ho : out ∈ U := hρ.2 (vnNat.{0} i) (vnNat_mem_omega0_toZFSet i) out hi
    rw [mem_origTermEvalTable_iff hρ ho]
    intro tm e he htc hρeq
    cases tm with
    | var j =>
        have hij : i = j := (nat_pair_inj htc).2
        subst hij
        rw [hρeq] at hi
        exact (graphMaps_totEnvGraph_vnNat_iff he i out).mp hi
    | const _ | univ _ | theta _ | func _ _ => have := (nat_pair_inj htc).1; omega
  · intro i ρ hρ
    rw [mem_origTermEvalTable_iff hρ h0]
    intro tm _ _ htc _
    cases tm with
    | const _ => rfl
    | var _ | univ _ | theta _ | func _ _ => have := (nat_pair_inj htc).1; omega
  · intro tc' ρ v out hρ hv hgm
    rcases (graphMaps_graphOfFn_iff hu).mp hgm with ⟨hvU, rfl⟩
    rw [mem_origTermEvalTable_iff hρ (hu v hvU)]
    intro tm e he htc hρeq
    cases tm with
    | univ t0 =>
        have ht0 : tc' = origTermCode t0 := (nat_pair_inj htc).2
        have hvspec := (mem_origTermEvalTable_iff hρ hvU).mp hv t0 e he ht0 hρeq
        simp only [OrigEvalTerm, hvspec]
    | var _ | const _ | theta _ | func _ _ => have := (nat_pair_inj htc).1; omega
  · intro tc' ρ v out hρ hv hgm
    rcases (graphMaps_graphOfFn_iff ht).mp hgm with ⟨hvU, rfl⟩
    rw [mem_origTermEvalTable_iff hρ (ht v hvU)]
    intro tm e he htc hρeq
    cases tm with
    | theta t0 =>
        have ht0 : tc' = origTermCode t0 := (nat_pair_inj htc).2
        have hvspec := (mem_origTermEvalTable_iff hρ hvU).mp hv t0 e he ht0 hρeq
        simp only [OrigEvalTerm, hvspec]
    | var _ | const _ | univ _ | func _ _ => have := (nat_pair_inj htc).1; omega
  · intro i args ρ hρ
    rw [mem_origTermEvalTable_iff hρ h0]
    intro tm _ _ htc _
    cases tm with
    | func _ _ => rfl
    | var _ | const _ | univ _ | theta _ => have := (nat_pair_inj htc).1; omega

private theorem eval_origTermEvalClosedAt_iff {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {U uFn tFn T : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hT : WellScopedVar d T = true)
    {hws : WellScoped d (origTermEvalClosedAt U uFn tFn T) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hU_lt : max Ordinal.omega0 (EvalVar U hU A0 env).val.rank < δ) :
    Eval rankMem (origTermEvalClosedAt U uFn tFn T) hws A0 env ↔
      OrigTermEvalClosed (EvalVar U hU A0 env).val (EvalVar uFn hu A0 env).val
        (EvalVar tFn ht A0 env).val (EvalVar T hT A0 env).val := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  set Uv := EvalVar U hU A0 env
  set uFv := EvalVar uFn hu A0 env
  set tFv := EvalVar tFn ht A0 env
  set Tv := EvalVar T hT A0 env
  have hρV : ∀ {ρ : ZFSet.{0}}, IsTotEnv Uv.val ρ → ρ ∈ ZFSet.vonNeumann δ :=
    fun hρ => mem_ambient_of_rank_le_add_nat hδlim hU_lt (c := 3) (isTotEnv_rank_le hρ)
  unfold origTermEvalClosedAt teClauseVarAt teClauseConstAt teClauseUnivAt teClauseThetaAt teClauseFuncAt at hws ⊢
  have w1 : WellScoped d _ = true := ws_allN (n := 4) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 4) hU) (ws_varAt (d := d + 4) (k := 3) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 4) (k := 2) (by omega)))
        (ws_c (natTagAt_ws 0 (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_varAt (d := d + 4) (k := 1) (by omega)))
          (graphMapsAt_wellScoped (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))))))
    (hasTermEvalAt_wellScoped (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) hT)))
  have w2 : WellScoped d _ = true := ws_allN (n := 4) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 4) hU) (ws_varAt (d := d + 4) (k := 3) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 4) (k := 2) (by omega)))
        (ws_c (natTagAt_ws 1 (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_varAt (d := d + 4) (k := 1) (by omega)))
          (zeroAt_wellScoped (ws_varAt (d := d + 4) (k := 0) (by omega))))))
    (hasTermEvalAt_wellScoped (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) hT)))
  have w3 : WellScoped d _ = true := ws_allN (n := 5) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)))
        (ws_c (natTagAt_ws 2 (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega)))
          (ws_c (hasTermEvalAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_liftBy (n := 5) hT))
            (graphMapsAt_wellScoped (ws_liftBy (n := 5) hu) (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)))))))
    (hasTermEvalAt_wellScoped (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_liftBy (n := 5) hT)))
  have w4 : WellScoped d _ = true := ws_allN (n := 5) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)))
        (ws_c (natTagAt_ws 3 (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega)))
          (ws_c (hasTermEvalAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_liftBy (n := 5) hT))
            (graphMapsAt_wellScoped (ws_liftBy (n := 5) ht) (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)))))))
    (hasTermEvalAt_wellScoped (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_liftBy (n := 5) hT)))
  have w5 : WellScoped d _ = true := ws_allN (n := 6) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 6) hU) (ws_varAt (d := d + 6) (k := 5) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 6) (k := 4) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 6) (k := 3) (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (d := d + 6) (k := 4) (by omega)) (ws_varAt (d := d + 6) (k := 3) (by omega)) (ws_varAt (d := d + 6) (k := 2) (by omega)))
            (ws_c (natTagAt_ws 4 (ws_varAt (d := d + 6) (k := 2) (by omega)) (ws_varAt (d := d + 6) (k := 1) (by omega)))
              (zeroAt_wellScoped (ws_varAt (d := d + 6) (k := 0) (by omega))))))))
    (hasTermEvalAt_wellScoped (ws_varAt (d := d + 6) (k := 1) (by omega)) (ws_varAt (d := d + 6) (k := 5) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega)) (ws_liftBy (n := 6) hT)))
  rw [eval_c_any w1 (ws_c w2 (ws_c w3 (ws_c w4 w5))) A0 env,
    eval_c_any w2 (ws_c w3 (ws_c w4 w5)) A0 env,
    eval_c_any w3 (ws_c w4 w5) A0 env,
    eval_c_any w4 w5 A0 env]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · -- var
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 4) hU) (ws_varAt (d := d + 4) (k := 3) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 4) (ws_varAt (k := 2) (by omega))
    have c3 := natTagAt_ws 0 (d := d + 4) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have c4 := graphMapsAt_wellScoped (d := d + 4) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
    have co := hasTermEvalAt_wellScoped (d := d + 4) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 4) hT)
    rw [eval_allN4_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 c4))) co) A0 env]
    constructor
    · intro hall i ρ out hρ hgm
      let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
      let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωle i⟩
      let tcr : RankModel δ := ⟨vnNat.{0} (Nat.pair 0 i), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let outr : RankModel δ := ⟨out, mem_ambient_pair_right' ρr.property (graphMaps_iff_pair_mem.mp hgm)⟩
      have s := (eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 c4))) co A0 _).mp (hall ρr ir tcr outr)
        ((eval_c_any c1 (ws_c c2 (ws_c c3 c4)) A0 _).mpr ⟨
          (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 4) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l4 hU, ev_v3]; exact hρ),
          (eval_c_any c2 (ws_c c3 c4) A0 _).mpr ⟨
            (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨i, by rw [ev_v2]⟩,
            (eval_c_any c3 c4 A0 _).mpr ⟨
              (eval_natTagAt_any hωle 0 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v2])).mpr (by rw [ev_v1]),
              (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v3, ev_v2, ev_v0]; exact hgm)⟩⟩⟩)
      have s' := (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT) A0 _).mp s
      rwa [ev_v1, ev_v3, ev_v0, ev_l4 hT] at s'
    · intro hall ρr ir tcr outr
      rw [eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 c4))) co A0 _]
      intro hbd
      rcases (eval_c_any c1 (ws_c c2 (ws_c c3 c4)) A0 _).mp hbd with ⟨e1, hbd⟩
      rcases (eval_c_any c2 (ws_c c3 c4) A0 _).mp hbd with ⟨e2, hbd⟩
      rcases (eval_c_any c3 c4 A0 _).mp hbd with ⟨e3, e4⟩
      have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 4) hU) (ws_varAt (by omega)) A0 _).mp e1
      rw [ev_l4 hU, ev_v3] at hρ
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e2 with ⟨i, hi⟩; rw [ev_v2] at hi
      have htc := (eval_natTagAt_any hωle 0 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v2, hi])).mp e3
      rw [ev_v1] at htc
      have hgm := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp e4
      rw [ev_v3, ev_v2, ev_v0, hi] at hgm
      exact (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT) A0 _).mpr
        (by rw [ev_v1, ev_v3, ev_v0, ev_l4 hT, htc]; exact hall i ρr.val outr.val hρ hgm)
  · -- const
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 4) hU) (ws_varAt (d := d + 4) (k := 3) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 4) (ws_varAt (k := 2) (by omega))
    have c3 := natTagAt_ws 1 (d := d + 4) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have c4 := zeroAt_wellScoped (d := d + 4) (ws_varAt (k := 0) (by omega))
    have co := hasTermEvalAt_wellScoped (d := d + 4) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 4) hT)
    rw [eval_allN4_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 c4))) co) A0 env]
    constructor
    · intro hall i ρ hρ
      let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
      let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωle i⟩
      let tcr : RankModel δ := ⟨vnNat.{0} (Nat.pair 1 i), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let z0 : RankModel δ := ⟨∅, by rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]; exact lt_trans Ordinal.omega0_pos hωδ⟩
      have s := (eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 c4))) co A0 _).mp (hall ρr ir tcr z0)
        ((eval_c_any c1 (ws_c c2 (ws_c c3 c4)) A0 _).mpr ⟨
          (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 4) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l4 hU, ev_v3]; exact hρ),
          (eval_c_any c2 (ws_c c3 c4) A0 _).mpr ⟨
            (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨i, by rw [ev_v2]⟩,
            (eval_c_any c3 c4 A0 _).mpr ⟨
              (eval_natTagAt_any hωle 1 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v2])).mpr (by rw [ev_v1]),
              (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v0])⟩⟩⟩)
      have s' := (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT) A0 _).mp s
      rwa [ev_v1, ev_v3, ev_v0, ev_l4 hT] at s'
    · intro hall ρr ir tcr outr
      rw [eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 c4))) co A0 _]
      intro hbd
      rcases (eval_c_any c1 (ws_c c2 (ws_c c3 c4)) A0 _).mp hbd with ⟨e1, hbd⟩
      rcases (eval_c_any c2 (ws_c c3 c4) A0 _).mp hbd with ⟨e2, hbd⟩
      rcases (eval_c_any c3 c4 A0 _).mp hbd with ⟨e3, e4⟩
      have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 4) hU) (ws_varAt (by omega)) A0 _).mp e1
      rw [ev_l4 hU, ev_v3] at hρ
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e2 with ⟨i, hi⟩; rw [ev_v2] at hi
      have htc := (eval_natTagAt_any hωle 1 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v2, hi])).mp e3
      rw [ev_v1] at htc
      have ho := (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mp e4; rw [ev_v0] at ho
      exact (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hT) A0 _).mpr
        (by rw [ev_v1, ev_v3, ev_v0, ev_l4 hT, htc, ho]; exact hall i ρr.val hρ)
  · -- univ
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega))
    have c3 := natTagAt_ws 2 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have c4 := hasTermEvalAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 5) hT)
    have c5 := graphMapsAt_wellScoped (d := d + 5) (ws_liftBy (n := 5) hu) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have co := hasTermEvalAt_wellScoped (d := d + 5) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    rw [eval_allN5_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) co) A0 env]
    constructor
    · intro hall tc' ρ v out hρ hv hgm
      let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
      let tc'r : RankModel δ := ⟨vnNat.{0} tc', vnNat_mem_vonNeumann_of_omega0_le hωle tc'⟩
      let tcr : RankModel δ := ⟨vnNat.{0} (Nat.pair 2 tc'), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let vr : RankModel δ := ⟨v, (mem_ambient_of_kpair_mem' (mem_ambient_pair_right' Tv.property hv)).2⟩
      let outr : RankModel δ := ⟨out, mem_ambient_pair_right' uFv.property (graphMaps_iff_pair_mem.mp hgm)⟩
      have s := (eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) co A0 _).mp (hall ρr tc'r tcr vr outr)
        ((eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 c5))) A0 _).mpr ⟨
          (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l5 hU, ev_v4]; exact hρ),
          (eval_c_any c2 (ws_c c3 (ws_c c4 c5)) A0 _).mpr ⟨
            (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨tc', by rw [ev_v3]⟩,
            (eval_c_any c3 (ws_c c4 c5) A0 _).mpr ⟨
              (eval_natTagAt_any hωle 2 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v3])).mpr (by rw [ev_v2]),
              (eval_c_any c4 c5 A0 _).mpr ⟨
                (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT) A0 _).mpr (by rw [ev_v3, ev_v4, ev_v1, ev_l5 hT]; exact hv),
                (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 5) hu) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l5 hu, ev_v1, ev_v0]; exact hgm)⟩⟩⟩⟩)
      have s' := (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT) A0 _).mp s
      rwa [ev_v2, ev_v4, ev_v0, ev_l5 hT] at s'
    · intro hall ρr tc'r tcr vr outr
      rw [eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) co A0 _]
      intro hbd
      rcases (eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 c5))) A0 _).mp hbd with ⟨e1, hbd⟩
      rcases (eval_c_any c2 (ws_c c3 (ws_c c4 c5)) A0 _).mp hbd with ⟨e2, hbd⟩
      rcases (eval_c_any c3 (ws_c c4 c5) A0 _).mp hbd with ⟨e3, hbd⟩
      rcases (eval_c_any c4 c5 A0 _).mp hbd with ⟨e4, e5⟩
      have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hU) (ws_varAt (by omega)) A0 _).mp e1
      rw [ev_l5 hU, ev_v4] at hρ
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e2 with ⟨tc', htc'⟩; rw [ev_v3] at htc'
      have htc := (eval_natTagAt_any hωle 2 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v3, htc'])).mp e3
      rw [ev_v2] at htc
      have hv := (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT) A0 _).mp e4
      rw [ev_v3, ev_v4, ev_v1, ev_l5 hT, htc'] at hv
      have hgm := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 5) hu) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp e5
      rw [ev_l5 hu, ev_v1, ev_v0] at hgm
      exact (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT) A0 _).mpr
        (by rw [ev_v2, ev_v4, ev_v0, ev_l5 hT, htc]; exact hall tc' ρr.val vr.val outr.val hρ hv hgm)
  · -- theta
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega))
    have c3 := natTagAt_ws 3 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have c4 := hasTermEvalAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 5) hT)
    have c5 := graphMapsAt_wellScoped (d := d + 5) (ws_liftBy (n := 5) ht) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have co := hasTermEvalAt_wellScoped (d := d + 5) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hT)
    rw [eval_allN5_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) co) A0 env]
    constructor
    · intro hall tc' ρ v out hρ hv hgm
      let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
      let tc'r : RankModel δ := ⟨vnNat.{0} tc', vnNat_mem_vonNeumann_of_omega0_le hωle tc'⟩
      let tcr : RankModel δ := ⟨vnNat.{0} (Nat.pair 3 tc'), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let vr : RankModel δ := ⟨v, (mem_ambient_of_kpair_mem' (mem_ambient_pair_right' Tv.property hv)).2⟩
      let outr : RankModel δ := ⟨out, mem_ambient_pair_right' tFv.property (graphMaps_iff_pair_mem.mp hgm)⟩
      have s := (eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) co A0 _).mp (hall ρr tc'r tcr vr outr)
        ((eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 c5))) A0 _).mpr ⟨
          (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l5 hU, ev_v4]; exact hρ),
          (eval_c_any c2 (ws_c c3 (ws_c c4 c5)) A0 _).mpr ⟨
            (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨tc', by rw [ev_v3]⟩,
            (eval_c_any c3 (ws_c c4 c5) A0 _).mpr ⟨
              (eval_natTagAt_any hωle 3 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v3])).mpr (by rw [ev_v2]),
              (eval_c_any c4 c5 A0 _).mpr ⟨
                (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT) A0 _).mpr (by rw [ev_v3, ev_v4, ev_v1, ev_l5 hT]; exact hv),
                (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 5) ht) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l5 ht, ev_v1, ev_v0]; exact hgm)⟩⟩⟩⟩)
      have s' := (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT) A0 _).mp s
      rwa [ev_v2, ev_v4, ev_v0, ev_l5 hT] at s'
    · intro hall ρr tc'r tcr vr outr
      rw [eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) co A0 _]
      intro hbd
      rcases (eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 c5))) A0 _).mp hbd with ⟨e1, hbd⟩
      rcases (eval_c_any c2 (ws_c c3 (ws_c c4 c5)) A0 _).mp hbd with ⟨e2, hbd⟩
      rcases (eval_c_any c3 (ws_c c4 c5) A0 _).mp hbd with ⟨e3, hbd⟩
      rcases (eval_c_any c4 c5 A0 _).mp hbd with ⟨e4, e5⟩
      have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hU) (ws_varAt (by omega)) A0 _).mp e1
      rw [ev_l5 hU, ev_v4] at hρ
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e2 with ⟨tc', htc'⟩; rw [ev_v3] at htc'
      have htc := (eval_natTagAt_any hωle 3 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v3, htc'])).mp e3
      rw [ev_v2] at htc
      have hv := (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT) A0 _).mp e4
      rw [ev_v3, ev_v4, ev_v1, ev_l5 hT, htc'] at hv
      have hgm := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 5) ht) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp e5
      rw [ev_l5 ht, ev_v1, ev_v0] at hgm
      exact (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hT) A0 _).mpr
        (by rw [ev_v2, ev_v4, ev_v0, ev_l5 hT, htc]; exact hall tc' ρr.val vr.val outr.val hρ hv hgm)
  · -- func
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 6) hU) (ws_varAt (d := d + 6) (k := 5) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 6) (ws_varAt (k := 4) (by omega))
    have c3 := isFiniteOrdAt_wellScoped (d := d + 6) (ws_varAt (k := 3) (by omega))
    have c4 := natPairAt_relWellScoped2 (d := d + 6) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have c5 := natTagAt_ws 4 (d := d + 6) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have c6 := zeroAt_wellScoped (d := d + 6) (ws_varAt (k := 0) (by omega))
    have co := hasTermEvalAt_wellScoped (d := d + 6) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hT)
    have hall6_ws := impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 c6))))) co
    have h6 : Eval rankMem (allN 6 (impF ((isTotEnvAt (liftBy 6 U) (varAt 5)).c
        ((isFiniteOrdAt (varAt 4)).c ((isFiniteOrdAt (varAt 3)).c
          ((natPairAt (varAt 4) (varAt 3) (varAt 2)).c ((natTagAt 4 (varAt 2) (varAt 1)).c (zeroAt (varAt 0)))))))
        (hasTermEvalAt (varAt 1) (varAt 5) (varAt 0) (liftBy 6 T)))) w5 A0 env ↔ _ :=
      (eval_allF_iff_any (E := rankMem) (ws_allN (n := 5) hall6_ws) (h := w5) A0 env).trans
        (forall_congr' fun x => eval_allN5_any (E := rankMem) hall6_ws A0 (pushEnv x env))
    rw [h6]
    constructor
    · intro hall i args ρ hρ
      let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
      let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωle i⟩
      let ar : RankModel δ := ⟨vnNat.{0} args, vnNat_mem_vonNeumann_of_omega0_le hωle args⟩
      let iar : RankModel δ := ⟨vnNat.{0} (Nat.pair i args), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let tcr : RankModel δ := ⟨vnNat.{0} (Nat.pair 4 (Nat.pair i args)), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
      let z0 : RankModel δ := ⟨∅, by rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]; exact lt_trans Ordinal.omega0_pos hωδ⟩
      have s := (eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 c6))))) co A0 _).mp (hall ρr ir ar iar tcr z0)
        ((eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 c6)))) A0 _).mpr ⟨
          (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 6) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l6 hU, ev_v5]; exact hρ),
          (eval_c_any c2 (ws_c c3 (ws_c c4 (ws_c c5 c6))) A0 _).mpr ⟨
            (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨i, by rw [ev_v4]⟩,
            (eval_c_any c3 (ws_c c4 (ws_c c5 c6)) A0 _).mpr ⟨
              (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨args, by rw [ev_v3]⟩,
              (eval_c_any c4 (ws_c c5 c6) A0 _).mpr ⟨
                (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ i args (by rw [ev_v4]) (by rw [ev_v3])).mpr (by rw [ev_v2]),
                (eval_c_any c5 c6 A0 _).mpr ⟨
                  (eval_natTagAt_any hωle 4 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v2])).mpr (by rw [ev_v1]),
                  (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v0])⟩⟩⟩⟩⟩)
      have s' := (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hT) A0 _).mp s
      rwa [ev_v1, ev_v5, ev_v0, ev_l6 hT] at s'
    · intro hall ρr ir ar iar tcr outr
      rw [eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 c6))))) co A0 _]
      intro hbd
      rcases (eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 c6)))) A0 _).mp hbd with ⟨e1, hbd⟩
      rcases (eval_c_any c2 (ws_c c3 (ws_c c4 (ws_c c5 c6))) A0 _).mp hbd with ⟨e2, hbd⟩
      rcases (eval_c_any c3 (ws_c c4 (ws_c c5 c6)) A0 _).mp hbd with ⟨e3, hbd⟩
      rcases (eval_c_any c4 (ws_c c5 c6) A0 _).mp hbd with ⟨e4, hbd⟩
      rcases (eval_c_any c5 c6 A0 _).mp hbd with ⟨e5, e6⟩
      have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 6) hU) (ws_varAt (by omega)) A0 _).mp e1
      rw [ev_l6 hU, ev_v5] at hρ
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e2 with ⟨i, hi⟩; rw [ev_v4] at hi
      rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e3 with ⟨args, hargs⟩; rw [ev_v3] at hargs
      have hia := (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ i args (by rw [ev_v4, hi]) (by rw [ev_v3, hargs])).mp e4
      rw [ev_v2] at hia
      have htc := (eval_natTagAt_any hωle 4 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v2, hia])).mp e5
      rw [ev_v1] at htc
      have ho := (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mp e6; rw [ev_v0] at ho
      exact (eval_hasTermEvalAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hT) A0 _).mpr
        (by rw [ev_v1, ev_v5, ev_v0, ev_l6 hT, htc, ho]; exact hall i args ρr.val hρ)

/-- **Component 2 Main Theorem**: `origTermEvalAt` reflects `OrigEvalTerm` in both directions. -/
theorem eval_origTermEvalAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {U uFn tFn tc ρ out : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (htc : WellScopedVar d tc = true)
    (hρ : WellScopedVar d ρ = true) (ho : WellScopedVar d out = true)
    {hws : WellScoped d (origTermEvalAt U uFn tFn tc ρ out) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hU_lt : max Ordinal.omega0 (EvalVar U hU A0 env).val.rank < δ)
    (h0 : (∅ : ZFSet.{0}) ∈ (EvalVar U hU A0 env).val)
    {uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}}
    (huCl : ∀ vx ∈ (EvalVar U hU A0 env).val, uFnFn vx ∈ (EvalVar U hU A0 env).val)
    (htCl : ∀ vx ∈ (EvalVar U hU A0 env).val, tFnFn vx ∈ (EvalVar U hU A0 env).val)
    (huEq : (EvalVar uFn hu A0 env).val = graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val uFnFn)
    (htEq : (EvalVar tFn ht A0 env).val = graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val tFnFn)
    (tm : OrigTerm) (e : ℕ → ZFSet.{0}) (he : ∀ k, e k ∈ (EvalVar U hU A0 env).val)
    (htcEq : (EvalVar tc htc A0 env).val = vnNat.{0} (origTermCode tm))
    (hρEq : (EvalVar ρ hρ A0 env).val = totEnvGraph (EvalVar U hU A0 env).val e) :
    Eval rankMem (origTermEvalAt U uFn tFn tc ρ out) hws A0 env ↔
      (EvalVar out ho A0 env).val = OrigEvalTerm (EvalVar U hU A0 env).val uFnFn tFnFn e tm := by
  set Uv := EvalVar U hU A0 env
  set outv := EvalVar out ho A0 env
  unfold origTermEvalAt at hws ⊢
  have wcl := origTermEvalClosedAt_wellScoped (liftVar_wellScoped hU) (liftVar_wellScoped hu) (liftVar_wellScoped ht) (ws_b0 d)
  have whe := hasTermEvalAt_wellScoped (liftVar_wellScoped htc) (liftVar_wellScoped hρ) (liftVar_wellScoped ho) (ws_b0 d)
  rw [eval_allF_iff_any (impF_wellScoped wcl whe) A0 env]
  constructor
  · intro hall
    let Tset := origTermEvalTable Uv.val uFnFn tFnFn
    have hTV : Tset ∈ ZFSet.vonNeumann δ :=
      origTermEvalTable_mem_ambient hδlim hU_lt (le_max_left _ _) (le_max_right _ _) uFnFn tFnFn
    let Tr : RankModel δ := ⟨Tset, hTV⟩
    have hcl : Eval rankMem (origTermEvalClosedAt (liftVar U) (liftVar uFn) (liftVar tFn) (.b .z))
        wcl A0 (pushEnv Tr env) := by
      rw [eval_origTermEvalClosedAt_iff hδlim hωδ (liftVar_wellScoped hU) (liftVar_wellScoped hu)
        (liftVar_wellScoped ht) (ws_b0 d) A0 (pushEnv Tr env) (by rw [evalVar_liftVar_eq hU]; exact hU_lt),
        evalVar_liftVar_eq hU, evalVar_liftVar_eq hu, evalVar_liftVar_eq ht, evalVar_b0_eq, huEq, htEq]
      exact origTermEvalClosed_table h0 huCl htCl
    have hmem := (eval_impF_iff_any wcl whe A0 (pushEnv Tr env)).mp (hall Tr) hcl
    have hmem' := (eval_hasTermEvalAt_any (liftVar_wellScoped htc) (liftVar_wellScoped hρ) (liftVar_wellScoped ho) (ws_b0 d) A0 _).mp hmem
    rw [evalVar_liftVar_eq htc, evalVar_liftVar_eq hρ, evalVar_liftVar_eq ho, evalVar_b0_eq, htcEq, hρEq] at hmem'
    have hraw : termEvalEntry (origTermCode tm) (totEnvGraph Uv.val e) outv.val ∈ Tset := hmem'
    unfold Tset origTermEvalTable at hraw
    rcases (ZFSet.mem_sep.mp hraw).2 with ⟨tc', ρ', out', _, _, heq, hspec⟩
    rcases termEvalEntry_inj heq with ⟨rfl, rfl, rfl⟩
    exact hspec tm e he rfl rfl
  · intro hoEq Tr
    rw [eval_impF_iff_any wcl whe A0 (pushEnv Tr env)]
    intro hcl
    rw [eval_origTermEvalClosedAt_iff hδlim hωδ (liftVar_wellScoped hU) (liftVar_wellScoped hu)
      (liftVar_wellScoped ht) (ws_b0 d) A0 (pushEnv Tr env) (by rw [evalVar_liftVar_eq hU]; exact hU_lt),
      evalVar_liftVar_eq hU, evalVar_liftVar_eq hu, evalVar_liftVar_eq ht, evalVar_b0_eq, huEq, htEq] at hcl
    exact (eval_hasTermEvalAt_any (liftVar_wellScoped htc) (liftVar_wellScoped hρ) (liftVar_wellScoped ho) (ws_b0 d) A0 _).mpr (by
      rw [evalVar_liftVar_eq htc, evalVar_liftVar_eq hρ, evalVar_liftVar_eq ho, evalVar_b0_eq, htcEq, hρEq, hoEq]
      exact origTermEvalClosed_contains hcl h0 huCl htCl e he tm)

/-! ## Section 4: Component 3 — Pure-`{∈}` Signed Satisfaction (`origSatAt`) -/

def OrigValidCode (c : ℕ) : Prop := ∃ P : OrigFormula, c = origFormulaCode P

private theorem origValid_mem_iff {t1 t2 : ℕ} :
    OrigValidCode (Nat.pair 1 (Nat.pair t1 t2)) ↔
      (∃ tm1 : OrigTerm, t1 = origTermCode tm1) ∧ (∃ tm2 : OrigTerm, t2 = origTermCode tm2) := by
  constructor
  · rintro ⟨P, hP⟩
    cases P with
    | mem tm1 tm2 =>
        rcases nat_pair_inj (nat_pair_inj hP).2 with ⟨h1, h2⟩
        exact ⟨⟨tm1, h1⟩, ⟨tm2, h2⟩⟩
    | bot | rel _ _ | neg _ | imp _ _ | ex _ _ => have := (nat_pair_inj hP).1; omega
  · rintro ⟨⟨tm1, rfl⟩, ⟨tm2, rfl⟩⟩
    exact ⟨.mem tm1 tm2, rfl⟩

private theorem origValid_neg_iff {p : ℕ} :
    OrigValidCode (Nat.pair 3 p) ↔ OrigValidCode p := by
  constructor
  · rintro ⟨P, hP⟩
    cases P with
    | neg Q => exact ⟨Q, (nat_pair_inj hP).2⟩
    | bot | mem _ _ | rel _ _ | imp _ _ | ex _ _ => have := (nat_pair_inj hP).1; omega
  · rintro ⟨Q, rfl⟩
    exact ⟨.neg Q, rfl⟩

private theorem origValid_imp_iff {p q : ℕ} :
    OrigValidCode (Nat.pair 4 (Nat.pair p q)) ↔ OrigValidCode p ∧ OrigValidCode q := by
  constructor
  · rintro ⟨P, hP⟩
    cases P with
    | imp Q R =>
        rcases nat_pair_inj (nat_pair_inj hP).2 with ⟨h1, h2⟩
        exact ⟨⟨Q, h1⟩, ⟨R, h2⟩⟩
    | bot | mem _ _ | rel _ _ | neg _ | ex _ _ => have := (nat_pair_inj hP).1; omega
  · rintro ⟨⟨Q, rfl⟩, ⟨R, rfl⟩⟩
    exact ⟨.imp Q R, rfl⟩

private theorem origValid_ex_iff {i p : ℕ} :
    OrigValidCode (Nat.pair 5 (Nat.pair i p)) ↔ OrigValidCode p := by
  constructor
  · rintro ⟨P, hP⟩
    cases P with
    | ex j Q => exact ⟨Q, (nat_pair_inj (nat_pair_inj hP).2).2⟩
    | bot | mem _ _ | rel _ _ | neg _ | imp _ _ => have := (nat_pair_inj hP).1; omega
  · rintro ⟨Q, rfl⟩
    exact ⟨.ex i Q, rfl⟩

def OrigEvalCode (U : ZFSet.{0}) (uFnFn tFnFn : ZFSet.{0} → ZFSet.{0})
    (c : ℕ) (ρ : ZFSet.{0}) : Prop :=
  ∃ (P : OrigFormula) (e : ℕ → ZFSet.{0}),
    (∀ k, e k ∈ U) ∧ c = origFormulaCode P ∧ ρ = totEnvGraph U e ∧ OrigEvalWith U uFnFn tFnFn P e

theorem origEvalCode_iff {U : ZFSet.{0}} {uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}}
    {P : OrigFormula} {e : ℕ → ZFSet.{0}} (he : ∀ k, e k ∈ U) :
    OrigEvalCode U uFnFn tFnFn (origFormulaCode P) (totEnvGraph U e) ↔
      OrigEvalWith U uFnFn tFnFn P e := by
  constructor
  · rintro ⟨P', e', he', hc, hρ, hev⟩
    have hPP : P' = P := origFormulaCode_injective hc.symm
    subst hPP
    have heeq : e' = e := by
      funext k
      have h1 : GraphMaps (totEnvGraph U e') (vnNat.{0} k) (e' k) :=
        (graphMaps_totEnvGraph_vnNat_iff he' k (e' k)).mpr rfl
      rw [← hρ] at h1
      exact (graphMaps_totEnvGraph_vnNat_iff he k (e' k)).mp h1
    rwa [← heeq]
  · intro hev
    exact ⟨P, e, he, rfl, rfl, hev⟩

/-! ### Positive Signed Closure Clauses for `OrigFormula` (Zero `iffF`!) -/

def origClauseBotAt (U G : Var) : Formula :=
  -- ρ=1, c=0
  allN 2 (impF
    (.c (isTotEnvAt (liftBy 2 U) (varAt 1)) (zeroAt (varAt 0)))
    (hasSignedBitAt false (varAt 0) (varAt 1) (liftBy 2 G)))

def origClauseMemAt (U uFn tFn G : Var) : Formula :=
  -- ρ=6, t1=5, t2=4, t12=3, c=2, v1=1, v2=0
  allN 7 (impF
    (.c (isTotEnvAt (liftBy 7 U) (varAt 6))
      (.c (isFiniteOrdAt (varAt 5))
        (.c (isFiniteOrdAt (varAt 4))
          (.c (natPairAt (varAt 5) (varAt 4) (varAt 3))
            (.c (natTagAt 1 (varAt 3) (varAt 2))
              (.c (origTermEvalAt (liftBy 7 U) (liftBy 7 uFn) (liftBy 7 tFn) (varAt 5) (varAt 6) (varAt 1))
                (origTermEvalAt (liftBy 7 U) (liftBy 7 uFn) (liftBy 7 tFn) (varAt 4) (varAt 6) (varAt 0))))))))
    (.c (impF (.m (varAt 1) (varAt 0)) (hasSignedBitAt true (varAt 2) (varAt 6) (liftBy 7 G)))
      (impF (.n (.m (varAt 1) (varAt 0))) (hasSignedBitAt false (varAt 2) (varAt 6) (liftBy 7 G)))))

def origClauseRelAt (U G : Var) : Formula :=
  -- ρ=4, i=3, args=2, ia=1, c=0
  allN 5 (impF
    (.c (isTotEnvAt (liftBy 5 U) (varAt 4))
      (.c (isFiniteOrdAt (varAt 3))
        (.c (isFiniteOrdAt (varAt 2))
          (.c (natPairAt (varAt 3) (varAt 2) (varAt 1))
            (natTagAt 2 (varAt 1) (varAt 0))))))
    (hasSignedBitAt false (varAt 0) (varAt 4) (liftBy 5 G)))

def origClauseNegAt (U G : Var) : Formula :=
  -- ρ=2, p=1, c=0
  allN 3 (impF
    (.c (isTotEnvAt (liftBy 3 U) (varAt 2))
      (.c (isFiniteOrdAt (varAt 1)) (natTagAt 3 (varAt 1) (varAt 0))))
    (.c (impF (hasSignedBitAt false (varAt 1) (varAt 2) (liftBy 3 G))
          (hasSignedBitAt true (varAt 0) (varAt 2) (liftBy 3 G)))
      (impF (hasSignedBitAt true (varAt 1) (varAt 2) (liftBy 3 G))
          (hasSignedBitAt false (varAt 0) (varAt 2) (liftBy 3 G)))))

def origClauseImpAt (U G : Var) : Formula :=
  -- ρ=4, p=3, q=2, pq=1, c=0
  allN 5 (impF
    (.c (isTotEnvAt (liftBy 5 U) (varAt 4))
      (.c (isFiniteOrdAt (varAt 3))
        (.c (isFiniteOrdAt (varAt 2))
          (.c (natPairAt (varAt 3) (varAt 2) (varAt 1))
            (natTagAt 4 (varAt 1) (varAt 0))))))
    (.c (impF (hasSignedBitAt false (varAt 3) (varAt 4) (liftBy 5 G))
          (hasSignedBitAt true (varAt 0) (varAt 4) (liftBy 5 G)))
      (.c (impF (hasSignedBitAt true (varAt 2) (varAt 4) (liftBy 5 G))
            (hasSignedBitAt true (varAt 0) (varAt 4) (liftBy 5 G)))
        (impF (.c (hasSignedBitAt true (varAt 3) (varAt 4) (liftBy 5 G))
                (hasSignedBitAt false (varAt 2) (varAt 4) (liftBy 5 G)))
          (hasSignedBitAt false (varAt 0) (varAt 4) (liftBy 5 G))))))

def origClauseExAt (U G : Var) : Formula :=
  -- ρ=4, i=3, p=2, ip=1, c=0
  allN 5 (impF
    (.c (isTotEnvAt (liftBy 5 U) (varAt 4))
      (.c (isFiniteOrdAt (varAt 3))
        (.c (isFiniteOrdAt (varAt 2))
          (.c (natPairAt (varAt 3) (varAt 2) (varAt 1))
            (natTagAt 5 (varAt 1) (varAt 0))))))
    (.c
      (impF
        (exN 2 (.c (isTotEnvUpdateAt (liftBy 7 U) (varAt 6) (varAt 5) (varAt 1) (varAt 0))
          (hasSignedBitAt true (varAt 4) (varAt 0) (liftBy 7 G))))
        (hasSignedBitAt true (varAt 0) (varAt 4) (liftBy 5 G)))
      (impF
        (allN 2 (impF (isTotEnvUpdateAt (liftBy 7 U) (varAt 6) (varAt 5) (varAt 1) (varAt 0))
          (hasSignedBitAt false (varAt 4) (varAt 0) (liftBy 7 G))))
        (hasSignedBitAt false (varAt 0) (varAt 4) (liftBy 5 G)))))

/-- Full positive signed closure predicate for `OrigFormula`. -/
def origSatClosedAt (U uFn tFn G : Var) : Formula :=
  .c (origClauseBotAt U G)
    (.c (origClauseMemAt U uFn tFn G)
      (.c (origClauseRelAt U G)
        (.c (origClauseNegAt U G)
          (.c (origClauseImpAt U G) (origClauseExAt U G)))))

/-- Pure-`{∈}` minimal-closure signed satisfaction for `OrigEvalWith`. -/
def origSatAt (U uFn tFn pc ρ : Var) : Formula :=
  allF (impF (origSatClosedAt (liftVar U) (liftVar uFn) (liftVar tFn) (.b .z))
    (hasSignedBitAt true (liftVar pc) (liftVar ρ) (.b .z)))

theorem origSatClosedAt_wellScoped {d : ℕ} {U uFn tFn G : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hG : WellScopedVar d G = true) :
    WellScoped d (origSatClosedAt U uFn tFn G) = true := by
  unfold origSatClosedAt origClauseBotAt origClauseMemAt origClauseRelAt
    origClauseNegAt origClauseImpAt origClauseExAt
  refine ws_c ?_ (ws_c ?_ (ws_c ?_ (ws_c ?_ (ws_c ?_ ?_))))
  · exact ws_allN (n := 2) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 2) hU) (ws_varAt (by omega)))
        (zeroAt_wellScoped (ws_varAt (by omega))))
      (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hG)))
  · exact ws_allN (n := 7) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
            (ws_c (natPairAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (natTagAt_ws 1 (ws_varAt (by omega)) (ws_varAt (by omega)))
                (ws_c (origTermEvalAt_wellScoped (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                  (origTermEvalAt_wellScoped (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))))))))
      (ws_c (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
          (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG)))
        (impF_wellScoped (ws_n (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))))
          (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG)))))
  · exact ws_allN (n := 5) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
            (ws_c (natPairAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (natTagAt_ws 2 (ws_varAt (by omega)) (ws_varAt (by omega)))))))
      (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG)))
  · exact ws_allN (n := 3) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 3) hU) (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (natTagAt_ws 3 (ws_varAt (by omega)) (ws_varAt (by omega)))))
      (ws_c (impF_wellScoped (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG))
          (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG)))
        (impF_wellScoped (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG))
          (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG)))))
  · exact ws_allN (n := 5) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
            (ws_c (natPairAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (natTagAt_ws 4 (ws_varAt (by omega)) (ws_varAt (by omega)))))))
      (ws_c (impF_wellScoped (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG))
          (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG)))
        (ws_c (impF_wellScoped (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG))
            (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG)))
          (impF_wellScoped (ws_c (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG))
              (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG)))
            (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG))))))
  · exact ws_allN (n := 5) (impF_wellScoped
      (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
            (ws_c (natPairAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (natTagAt_ws 5 (ws_varAt (by omega)) (ws_varAt (by omega)))))))
      (ws_c (impF_wellScoped
          (ws_exN (n := 2) (ws_c (isTotEnvUpdateAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG))))
          (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG)))
        (impF_wellScoped
          (ws_allN (n := 2) (impF_wellScoped (isTotEnvUpdateAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG))))
          (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG)))))

theorem origSatAt_wellScoped {d : ℕ} {U uFn tFn pc ρ : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hpc : WellScopedVar d pc = true)
    (hρ : WellScopedVar d ρ = true) :
    WellScoped d (origSatAt U uFn tFn pc ρ) = true :=
  allF_wellScoped (impF_wellScoped
    (origSatClosedAt_wellScoped (liftVar_wellScoped hU) (liftVar_wellScoped hu) (liftVar_wellScoped ht) (ws_b0 d))
    (hasSignedBitAt_wellScoped true (liftVar_wellScoped hpc) (liftVar_wellScoped hρ) (ws_b0 d)))

theorem origSatClosedAt_len_le {d : ℕ} {U uFn tFn G : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hG : WellScopedVar d G = true) :
    (origSatClosedAt U uFn tFn G).len ≤ 560000 + 14000 * d := by
  unfold origSatClosedAt origClauseBotAt origClauseMemAt origClauseRelAt
    origClauseNegAt origClauseImpAt origClauseExAt
  simp only [formula_len_c, allN_len, exN_len, impF_len, formula_len_n, formula_len_m]
  have bE := isTotEnvAt_len_le (ws_liftBy (n := 2) hU) (ws_varAt (k := 1) (by omega))
  have bZ := zeroAt_len_le (d := d + 2) (ws_varAt (k := 0) (by omega))
  have bB := hasSignedBitAt_len_le false (d := d + 2) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 2) hG)
  have mE := isTotEnvAt_len_le (ws_liftBy (n := 7) hU) (ws_varAt (k := 6) (by omega))
  have mF1 := isFiniteOrdAt_len_le (d := d + 7) (ws_varAt (k := 5) (by omega))
  have mF2 := isFiniteOrdAt_len_le (d := d + 7) (ws_varAt (k := 4) (by omega))
  have mNP := natPairAt_len_le (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
  have mT := natTagAt_len_le 1 (d := d + 7) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have mTE1 := origTermEvalAt_len_le (d := d + 7) (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht)
    (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega))
  have mTE2 := origTermEvalAt_len_le (d := d + 7) (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht)
    (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 0) (by omega))
  have mB1 := hasSignedBitAt_len_le true (d := d + 7) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG)
  have mB0 := hasSignedBitAt_len_le false (d := d + 7) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG)
  have rE := isTotEnvAt_len_le (ws_liftBy (n := 5) hU) (ws_varAt (k := 4) (by omega))
  have rF1 := isFiniteOrdAt_len_le (d := d + 5) (ws_varAt (k := 3) (by omega))
  have rF2 := isFiniteOrdAt_len_le (d := d + 5) (ws_varAt (k := 2) (by omega))
  have rNP := natPairAt_len_le (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have rT := natTagAt_len_le 2 (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have rB := hasSignedBitAt_len_le false (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
  have nE := isTotEnvAt_len_le (ws_liftBy (n := 3) hU) (ws_varAt (k := 2) (by omega))
  have nF := isFiniteOrdAt_len_le (d := d + 3) (ws_varAt (k := 1) (by omega))
  have nT := natTagAt_len_le 3 (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have nB1 := hasSignedBitAt_len_le false (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)
  have nB2 := hasSignedBitAt_len_le true (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)
  have nB3 := hasSignedBitAt_len_le true (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)
  have nB4 := hasSignedBitAt_len_le false (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)
  have iT := natTagAt_len_le 4 (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have iB1 := hasSignedBitAt_len_le false (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
  have iB2 := hasSignedBitAt_len_le true (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
  have iB3 := hasSignedBitAt_len_le true (d := d + 5) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
  have iB4 := hasSignedBitAt_len_le true (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
  have iB5 := hasSignedBitAt_len_le false (d := d + 5) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
  have xT := natTagAt_len_le 5 (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have xU := isTotEnvUpdateAt_len_le (d := d + 7) (ws_liftBy (n := 7) hU) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have xB1 := hasSignedBitAt_len_le true (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hG)
  have xB2 := hasSignedBitAt_len_le false (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hG)
  have xB3 := hasSignedBitAt_len_le true (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
  have ev0 := encodeVar_varAt_len 0
  have ev1 := encodeVar_varAt_len 1
  omega

theorem origSatAt_len_le {d : ℕ} {U uFn tFn pc ρ : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hpc : WellScopedVar d pc = true)
    (hρ : WellScopedVar d ρ = true) :
    (origSatAt U uFn tFn pc ρ).len ≤ 580000 + 14500 * d := by
  unfold origSatAt; rw [allF_len, impF_len]
  have h1 := origSatClosedAt_len_le (liftVar_wellScoped hU) (liftVar_wellScoped hu) (liftVar_wellScoped ht) (ws_b0 d)
  have h2 := hasSignedBitAt_len_le true (liftVar_wellScoped hpc) (liftVar_wellScoped hρ) (ws_b0 d)
  omega

/-! ### Semantic Closure, Soundness Table, and Completeness for `origSatAt` -/

private def OrigSatClosed (U : ZFSet.{0}) (uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}) (G : ZFSet.{0}) : Prop :=
  (∀ ρ, IsTotEnv U ρ → signedEntry 0 (Nat.pair 0 0) ρ ∈ G) ∧
  (∀ (tm1 tm2 : OrigTerm) (e : ℕ → ZFSet.{0}), (∀ k, e k ∈ U) →
      (OrigEvalTerm U uFnFn tFnFn e tm1 ∈ OrigEvalTerm U uFnFn tFnFn e tm2 →
        signedEntry 1 (origFormulaCode (.mem tm1 tm2)) (totEnvGraph U e) ∈ G) ∧
      (OrigEvalTerm U uFnFn tFnFn e tm1 ∉ OrigEvalTerm U uFnFn tFnFn e tm2 →
        signedEntry 0 (origFormulaCode (.mem tm1 tm2)) (totEnvGraph U e) ∈ G)) ∧
  (∀ (i args : ℕ) (ρ : ZFSet.{0}), IsTotEnv U ρ →
      signedEntry 0 (Nat.pair 2 (Nat.pair i args)) ρ ∈ G) ∧
  (∀ (p : ℕ) (ρ : ZFSet.{0}), IsTotEnv U ρ →
      (signedEntry 0 p ρ ∈ G → signedEntry 1 (Nat.pair 3 p) ρ ∈ G) ∧
      (signedEntry 1 p ρ ∈ G → signedEntry 0 (Nat.pair 3 p) ρ ∈ G)) ∧
  (∀ (p q : ℕ) (ρ : ZFSet.{0}), IsTotEnv U ρ →
      (signedEntry 0 p ρ ∈ G → signedEntry 1 (Nat.pair 4 (Nat.pair p q)) ρ ∈ G) ∧
      (signedEntry 1 q ρ ∈ G → signedEntry 1 (Nat.pair 4 (Nat.pair p q)) ρ ∈ G) ∧
      (signedEntry 1 p ρ ∈ G → signedEntry 0 q ρ ∈ G →
        signedEntry 0 (Nat.pair 4 (Nat.pair p q)) ρ ∈ G)) ∧
  (∀ (i p : ℕ) (ρ : ZFSet.{0}), IsTotEnv U ρ →
      ((∃ y ρ', IsTotEnvUpdate U ρ (vnNat.{0} i) y ρ' ∧ signedEntry 1 p ρ' ∈ G) →
        signedEntry 1 (Nat.pair 5 (Nat.pair i p)) ρ ∈ G) ∧
      ((∀ y ρ', IsTotEnvUpdate U ρ (vnNat.{0} i) y ρ' → signedEntry 0 p ρ' ∈ G) →
        signedEntry 0 (Nat.pair 5 (Nat.pair i p)) ρ ∈ G))

private theorem origSatClosed_contains_signed {U : ZFSet.{0}} {uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}}
    {G : ZFSet.{0}} (hG : OrigSatClosed U uFnFn tFnFn G) :
    ∀ (P : OrigFormula) (e : ℕ → ZFSet.{0}), (∀ k, e k ∈ U) →
      (OrigEvalWith U uFnFn tFnFn P e → signedEntry 1 (origFormulaCode P) (totEnvGraph U e) ∈ G) ∧
      (¬ OrigEvalWith U uFnFn tFnFn P e → signedEntry 0 (origFormulaCode P) (totEnvGraph U e) ∈ G) := by
  intro P
  induction P with
  | bot =>
      intro e he
      exact ⟨False.elim, fun _ => hG.1 _ (isTotEnv_totEnvGraph he)⟩
  | mem tm1 tm2 =>
      intro e he
      exact hG.2.1 tm1 tm2 e he
  | rel i args =>
      intro e he
      exact ⟨False.elim, fun _ => hG.2.2.1 i (origTermListCode args) _ (isTotEnv_totEnvGraph he)⟩
  | neg Q ih =>
      intro e he
      have hih := ih e he
      have hcl := hG.2.2.2.1 (origFormulaCode Q) (totEnvGraph U e) (isTotEnv_totEnvGraph he)
      exact ⟨fun hn => hcl.1 (hih.2 hn), fun hnn => hcl.2 (hih.1 (Classical.not_not.mp hnn))⟩
  | imp Q R ihQ ihR =>
      intro e he
      have hQ := ihQ e he
      have hR := ihR e he
      have hcl := hG.2.2.2.2.1 (origFormulaCode Q) (origFormulaCode R) (totEnvGraph U e) (isTotEnv_totEnvGraph he)
      constructor
      · intro himp
        by_cases hQe : OrigEvalWith U uFnFn tFnFn Q e
        · exact hcl.2.1 (hR.1 (himp hQe))
        · exact hcl.1 (hQ.2 hQe)
      · intro hnimp
        have hQe : OrigEvalWith U uFnFn tFnFn Q e :=
          Classical.byContradiction fun hn => hnimp fun h => (hn h).elim
        have hnR : ¬ OrigEvalWith U uFnFn tFnFn R e := fun hR' => hnimp fun _ => hR'
        exact hcl.2.2 (hQ.1 hQe) (hR.2 hnR)
  | ex i Q ih =>
      intro e he
      have hcl := hG.2.2.2.2.2 i (origFormulaCode Q) (totEnvGraph U e) (isTotEnv_totEnvGraph he)
      constructor
      · rintro ⟨y, hyU, hQ⟩
        apply hcl.1
        have he' : ∀ k, Function.update e i y k ∈ U := fun k => by
          by_cases hk : k = i
          · subst hk; simp [Function.update_self, hyU]
          · simp [Function.update_of_ne hk, he k]
        exact ⟨y, totEnvGraph U (Function.update e i y),
          (isTotEnvUpdate_totEnvGraph_iff he hyU).mpr rfl, (ih _ he').1 hQ⟩
      · intro hnex
        apply hcl.2
        intro y ρ' hupd
        have hyU : y ∈ U := hupd.2.2.1
        have he' : ∀ k, Function.update e i y k ∈ U := fun k => by
          by_cases hk : k = i
          · subst hk; simp [Function.update_self, hyU]
          · simp [Function.update_of_ne hk, he k]
        rw [(isTotEnvUpdate_totEnvGraph_iff he hyU).mp hupd]
        exact (ih _ he').2 (fun hQ => hnex ⟨y, hyU, hQ⟩)

private theorem origSatClosed_of_eval {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {U uFn tFn G : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hG : WellScopedVar d G = true)
    {hws : WellScoped d (origSatClosedAt U uFn tFn G) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hU_lt : max Ordinal.omega0 (EvalVar U hU A0 env).val.rank < δ)
    (h0 : (∅ : ZFSet.{0}) ∈ (EvalVar U hU A0 env).val)
    {uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}}
    (huCl : ∀ vx ∈ (EvalVar U hU A0 env).val, uFnFn vx ∈ (EvalVar U hU A0 env).val)
    (htCl : ∀ vx ∈ (EvalVar U hU A0 env).val, tFnFn vx ∈ (EvalVar U hU A0 env).val)
    (huEq : (EvalVar uFn hu A0 env).val = graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val uFnFn)
    (htEq : (EvalVar tFn ht A0 env).val = graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val tFnFn)
    (hcl : Eval rankMem (origSatClosedAt U uFn tFn G) hws A0 env) :
    OrigSatClosed (EvalVar U hU A0 env).val uFnFn tFnFn (EvalVar G hG A0 env).val := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  set Uv := EvalVar U hU A0 env
  set Gv := EvalVar G hG A0 env
  have hρV : ∀ {ρ : ZFSet.{0}}, IsTotEnv Uv.val ρ → ρ ∈ ZFSet.vonNeumann δ :=
    fun hρ => mem_ambient_of_rank_le_add_nat hδlim hU_lt (c := 3) (isTotEnv_rank_le hρ)
  unfold origSatClosedAt origClauseBotAt origClauseMemAt origClauseRelAt
    origClauseNegAt origClauseImpAt origClauseExAt at hws hcl
  have wBot : WellScoped d _ = true := ws_allN (n := 2) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 2) hU) (ws_varAt (d := d + 2) (k := 1) (by omega)))
      (zeroAt_wellScoped (ws_varAt (d := d + 2) (k := 0) (by omega))))
    (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_liftBy (n := 2) hG)))
  have wMem : WellScoped d _ = true := ws_allN (n := 7) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (d := d + 7) (k := 6) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 7) (k := 5) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 7) (k := 4) (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (d := d + 7) (k := 5) (by omega)) (ws_varAt (d := d + 7) (k := 4) (by omega)) (ws_varAt (d := d + 7) (k := 3) (by omega)))
            (ws_c (natTagAt_ws 1 (ws_varAt (d := d + 7) (k := 3) (by omega)) (ws_varAt (d := d + 7) (k := 2) (by omega)))
              (ws_c (origTermEvalAt_wellScoped (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht) (ws_varAt (d := d + 7) (k := 5) (by omega)) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega)))
                (origTermEvalAt_wellScoped (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht) (ws_varAt (d := d + 7) (k := 4) (by omega)) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)))))))))
    (ws_c (impF_wellScoped (ws_m (ws_varAt (d := d + 7) (k := 1) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)))
        (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 7) (k := 2) (by omega)) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_liftBy (n := 7) hG)))
      (impF_wellScoped (ws_n (ws_m (ws_varAt (d := d + 7) (k := 1) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega))))
        (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 7) (k := 2) (by omega)) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_liftBy (n := 7) hG)))))
  have wRel : WellScoped d _ = true := ws_allN (n := 5) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 2) (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 1) (by omega)))
            (natTagAt_ws 2 (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)))))))
    (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
  have wNeg : WellScoped d _ = true := ws_allN (n := 3) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 3) hU) (ws_varAt (d := d + 3) (k := 2) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 3) (k := 1) (by omega)))
        (natTagAt_ws 3 (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega)))))
    (ws_c (impF_wellScoped (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
        (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hG)))
      (impF_wellScoped (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
        (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hG)))))
  have wImp : WellScoped d _ = true := ws_allN (n := 5) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 2) (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 1) (by omega)))
            (natTagAt_ws 4 (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)))))))
    (ws_c (impF_wellScoped (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG))
        (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
      (ws_c (impF_wellScoped (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG))
          (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
        (impF_wellScoped (ws_c (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG))
            (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
          (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG))))))
  have wEx : WellScoped d _ = true := ws_allN (n := 5) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 2) (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 1) (by omega)))
            (natTagAt_ws 5 (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)))))))
    (ws_c (impF_wellScoped
        (ws_exN (n := 2) (ws_c (isTotEnvUpdateAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_varAt (d := d + 7) (k := 5) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)))
          (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 7) (k := 4) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)) (ws_liftBy (n := 7) hG))))
        (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
      (impF_wellScoped
        (ws_allN (n := 2) (impF_wellScoped (isTotEnvUpdateAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_varAt (d := d + 7) (k := 5) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)))
          (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 7) (k := 4) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)) (ws_liftBy (n := 7) hG))))
        (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))))
  rcases (eval_c_any wBot (ws_c wMem (ws_c wRel (ws_c wNeg (ws_c wImp wEx)))) A0 env).mp hcl with ⟨hBot, hcl⟩
  rcases (eval_c_any wMem (ws_c wRel (ws_c wNeg (ws_c wImp wEx))) A0 env).mp hcl with ⟨hMem, hcl⟩
  rcases (eval_c_any wRel (ws_c wNeg (ws_c wImp wEx)) A0 env).mp hcl with ⟨hRel, hcl⟩
  rcases (eval_c_any wNeg (ws_c wImp wEx) A0 env).mp hcl with ⟨hNeg, hcl⟩
  rcases (eval_c_any wImp wEx A0 env).mp hcl with ⟨hImp, hEx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- bot
    intro ρ hρ
    let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
    let cr : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωle 0⟩
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 2) hU) (ws_varAt (d := d + 2) (k := 1) (by omega))
    have c2 := zeroAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have co := hasSignedBitAt_wellScoped false (d := d + 2) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 2) hG)
    have s := (eval_impF_iff_any (ws_c c1 c2) co A0 _).mp
      ((eval_allN2_any (impF_wellScoped (ws_c c1 c2) co) A0 env).mp hBot ρr cr)
      ((eval_c_any c1 c2 A0 _).mpr ⟨
        (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 2) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l2 hU, ev_v1]; exact hρ),
        (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v0]; exact vnNat_zero)⟩)
    rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hG),
      ev_v0, ev_v1, ev_l2 hG] at s
    simpa [signedEntry, show Nat.pair 0 0 = 0 from rfl] using s
  · -- mem
    intro tm1 tm2 e he
    have hρ := isTotEnv_totEnvGraph he
    let ρr : RankModel δ := ⟨totEnvGraph Uv.val e, hρV hρ⟩
    let t1r : RankModel δ := ⟨vnNat.{0} (origTermCode tm1), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let t2r : RankModel δ := ⟨vnNat.{0} (origTermCode tm2), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let t12r : RankModel δ := ⟨vnNat.{0} (Nat.pair (origTermCode tm1) (origTermCode tm2)), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let cr : RankModel δ := ⟨vnNat.{0} (origFormulaCode (.mem tm1 tm2)), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    have hv1U := origEvalTerm_mem_of_closed Uv.val uFnFn tFnFn h0 huCl htCl e he tm1
    have hv2U := origEvalTerm_mem_of_closed Uv.val uFnFn tFnFn h0 huCl htCl e he tm2
    let v1r : RankModel δ := ⟨OrigEvalTerm Uv.val uFnFn tFnFn e tm1, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Uv.property hv1U⟩
    let v2r : RankModel δ := ⟨OrigEvalTerm Uv.val uFnFn tFnFn e tm2, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Uv.property hv2U⟩
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (d := d + 7) (k := 6) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 7) (ws_varAt (k := 5) (by omega))
    have c3 := isFiniteOrdAt_wellScoped (d := d + 7) (ws_varAt (k := 4) (by omega))
    have c4 := natPairAt_relWellScoped2 (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
    have c5 := natTagAt_ws 1 (d := d + 7) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have c6 := origTermEvalAt_wellScoped (d := d + 7) (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega))
    have c7 := origTermEvalAt_wellScoped (d := d + 7) (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 0) (by omega))
    have co1 := impF_wellScoped (ws_m (d := d + 7) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))) (hasSignedBitAt_wellScoped true (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG))
    have co2 := impF_wellScoped (ws_n (ws_m (d := d + 7) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)))) (hasSignedBitAt_wellScoped false (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG))
    have s := (eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 (ws_c c6 c7)))))) (ws_c co1 co2) A0 _).mp
      ((eval_allN7_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 (ws_c c6 c7)))))) (ws_c co1 co2)) A0 env).mp hMem ρr t1r t2r t12r cr v1r v2r)
      ((eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 (ws_c c6 c7))))) A0 _).mpr ⟨
        (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 7) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l7 hU, ev_v6]; exact hρ),
        (eval_c_any c2 (ws_c c3 (ws_c c4 (ws_c c5 (ws_c c6 c7)))) A0 _).mpr ⟨
          (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨origTermCode tm1, by rw [ev_v5]⟩,
          (eval_c_any c3 (ws_c c4 (ws_c c5 (ws_c c6 c7))) A0 _).mpr ⟨
            (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨origTermCode tm2, by rw [ev_v4]⟩,
            (eval_c_any c4 (ws_c c5 (ws_c c6 c7)) A0 _).mpr ⟨
              (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ _ _ (by rw [ev_v5]) (by rw [ev_v4])).mpr (by rw [ev_v3]),
              (eval_c_any c5 (ws_c c6 c7) A0 _).mpr ⟨
                (eval_natTagAt_any hωle 1 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v3])).mpr (by rw [ev_v2]; rfl),
                (eval_c_any c6 c7 A0 _).mpr ⟨
                  (eval_origTermEvalAt_any hδlim hωδ (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht)
                    (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
                    (by rw [ev_l7 hU]; exact hU_lt) (by rw [ev_l7 hU]; exact h0)
                    (by rw [ev_l7 hU]; exact huCl) (by rw [ev_l7 hU]; exact htCl)
                    (by rw [ev_l7 hu, ev_l7 hU]; exact huEq) (by rw [ev_l7 ht, ev_l7 hU]; exact htEq)
                    tm1 e (by rw [ev_l7 hU]; exact he) (by rw [ev_v5]) (by rw [ev_v6, ev_l7 hU])).mpr (by rw [ev_v1, ev_l7 hU]),
                  (eval_origTermEvalAt_any hδlim hωδ (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht)
                    (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
                    (by rw [ev_l7 hU]; exact hU_lt) (by rw [ev_l7 hU]; exact h0)
                    (by rw [ev_l7 hU]; exact huCl) (by rw [ev_l7 hU]; exact htCl)
                    (by rw [ev_l7 hu, ev_l7 hU]; exact huEq) (by rw [ev_l7 ht, ev_l7 hU]; exact htEq)
                    tm2 e (by rw [ev_l7 hU]; exact he) (by rw [ev_v4]) (by rw [ev_v6, ev_l7 hU])).mpr (by rw [ev_v0, ev_l7 hU])⟩⟩⟩⟩⟩⟩)
    rcases (eval_c_any co1 co2 A0 _).mp s with ⟨s1, s2⟩
    constructor
    · intro hm
      have hr := (eval_impF_iff_any (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
        (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG)) A0 _).mp s1
        ((eval_m_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr (by change v1r.val ∈ v2r.val; exact hm))
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG),
        ev_v2, ev_v6, ev_l7 hG] at hr
      simpa [signedEntry] using hr
    · intro hnm
      have hr := (eval_impF_iff_any (ws_n (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))))
        (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG)) A0 _).mp s2
        ((eval_n_any (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))) A0 _).mpr (fun hm =>
          hnm (by have := (eval_m_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hm; change v1r.val ∈ v2r.val at this; exact this)))
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG),
        ev_v2, ev_v6, ev_l7 hG] at hr
      simpa [signedEntry] using hr
  · -- rel
    intro i args ρ hρ
    let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
    let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωle i⟩
    let ar : RankModel δ := ⟨vnNat.{0} args, vnNat_mem_vonNeumann_of_omega0_le hωle args⟩
    let iar : RankModel δ := ⟨vnNat.{0} (Nat.pair i args), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 2 (Nat.pair i args)), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega))
    have c3 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 2) (by omega))
    have c4 := natPairAt_relWellScoped2 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have c5 := natTagAt_ws 2 (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have co := hasSignedBitAt_wellScoped false (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have s := (eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) co A0 _).mp
      ((eval_allN5_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) co) A0 env).mp hRel ρr ir ar iar cr)
      ((eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 c5))) A0 _).mpr ⟨
        (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l5 hU, ev_v4]; exact hρ),
        (eval_c_any c2 (ws_c c3 (ws_c c4 c5)) A0 _).mpr ⟨
          (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨i, by rw [ev_v3]⟩,
          (eval_c_any c3 (ws_c c4 c5) A0 _).mpr ⟨
            (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨args, by rw [ev_v2]⟩,
            (eval_c_any c4 c5 A0 _).mpr ⟨
              (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ i args (by rw [ev_v3]) (by rw [ev_v2])).mpr (by rw [ev_v1]),
              (eval_natTagAt_any hωle 2 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v1])).mpr (by rw [ev_v0])⟩⟩⟩⟩)
    rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
      ev_v0, ev_v4, ev_l5 hG] at s
    simpa [signedEntry] using s
  · -- neg
    intro p ρ hρ
    let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
    let pr : RankModel δ := ⟨vnNat.{0} p, vnNat_mem_vonNeumann_of_omega0_le hωle p⟩
    let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 3 p), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 3) hU) (ws_varAt (d := d + 3) (k := 2) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 3) (ws_varAt (k := 1) (by omega))
    have c3 := natTagAt_ws 3 (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have co1 := impF_wellScoped (hasSignedBitAt_wellScoped false (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
      (hasSignedBitAt_wellScoped true (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
    have co2 := impF_wellScoped (hasSignedBitAt_wellScoped true (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
      (hasSignedBitAt_wellScoped false (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
    have s := (eval_impF_iff_any (ws_c c1 (ws_c c2 c3)) (ws_c co1 co2) A0 _).mp
      ((eval_allN3_any (impF_wellScoped (ws_c c1 (ws_c c2 c3)) (ws_c co1 co2)) A0 env).mp hNeg ρr pr cr)
      ((eval_c_any c1 (ws_c c2 c3) A0 _).mpr ⟨
        (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 3) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l3 hU, ev_v2]; exact hρ),
        (eval_c_any c2 c3 A0 _).mpr ⟨
          (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨p, by rw [ev_v1]⟩,
          (eval_natTagAt_any hωle 3 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v1])).mpr (by rw [ev_v0])⟩⟩)
    rcases (eval_c_any co1 co2 A0 _).mp s with ⟨s1, s2⟩
    constructor
    · intro h0m
      have hr := (eval_impF_iff_any
        (hasSignedBitAt_wellScoped false (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
        (hasSignedBitAt_wellScoped true (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)) A0 _).mp s1 (by
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG), ev_v1, ev_v2, ev_l3 hG]
        simpa [signedEntry] using h0m)
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG), ev_v0, ev_v2, ev_l3 hG] at hr
      simpa [signedEntry] using hr
    · intro h1m
      have hr := (eval_impF_iff_any
        (hasSignedBitAt_wellScoped true (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
        (hasSignedBitAt_wellScoped false (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)) A0 _).mp s2 (by
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG), ev_v1, ev_v2, ev_l3 hG]
        simpa [signedEntry] using h1m)
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG), ev_v0, ev_v2, ev_l3 hG] at hr
      simpa [signedEntry] using hr
  · -- imp
    intro p q ρ hρ
    let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
    let pr : RankModel δ := ⟨vnNat.{0} p, vnNat_mem_vonNeumann_of_omega0_le hωle p⟩
    let qr : RankModel δ := ⟨vnNat.{0} q, vnNat_mem_vonNeumann_of_omega0_le hωle q⟩
    let pqr : RankModel δ := ⟨vnNat.{0} (Nat.pair p q), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 4 (Nat.pair p q)), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega))
    have c3 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 2) (by omega))
    have c4 := natPairAt_relWellScoped2 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have c5 := natTagAt_ws 4 (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have b3t := hasSignedBitAt_wellScoped true (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b3f := hasSignedBitAt_wellScoped false (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b2t := hasSignedBitAt_wellScoped true (d := d + 5) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b2f := hasSignedBitAt_wellScoped false (d := d + 5) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b0t := hasSignedBitAt_wellScoped true (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b0f := hasSignedBitAt_wellScoped false (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have co1 := impF_wellScoped b3f b0t
    have co2 := impF_wellScoped b2t b0t
    have co3 := impF_wellScoped (ws_c b3t b2f) b0f
    have s := (eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) (ws_c co1 (ws_c co2 co3)) A0 _).mp
      ((eval_allN5_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) (ws_c co1 (ws_c co2 co3))) A0 env).mp hImp ρr pr qr pqr cr)
      ((eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 c5))) A0 _).mpr ⟨
        (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l5 hU, ev_v4]; exact hρ),
        (eval_c_any c2 (ws_c c3 (ws_c c4 c5)) A0 _).mpr ⟨
          (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨p, by rw [ev_v3]⟩,
          (eval_c_any c3 (ws_c c4 c5) A0 _).mpr ⟨
            (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨q, by rw [ev_v2]⟩,
            (eval_c_any c4 c5 A0 _).mpr ⟨
              (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ p q (by rw [ev_v3]) (by rw [ev_v2])).mpr (by rw [ev_v1]),
              (eval_natTagAt_any hωle 4 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v1])).mpr (by rw [ev_v0])⟩⟩⟩⟩)
    rcases (eval_c_any co1 (ws_c co2 co3) A0 _).mp s with ⟨s1, s23⟩
    rcases (eval_c_any co2 co3 A0 _).mp s23 with ⟨s2, s3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h0p
      have hr := (eval_impF_iff_any b3f b0t A0 _).mp s1 (by
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v3, ev_v4, ev_l5 hG]; simpa [signedEntry] using h0p)
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG] at hr
      simpa [signedEntry] using hr
    · intro h1q
      have hr := (eval_impF_iff_any b2t b0t A0 _).mp s2 (by
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v2, ev_v4, ev_l5 hG]; simpa [signedEntry] using h1q)
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG] at hr
      simpa [signedEntry] using hr
    · intro h1p h0q
      have hr := (eval_impF_iff_any (ws_c b3t b2f) b0f A0 _).mp s3 ((eval_c_any b3t b2f A0 _).mpr ⟨by
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v3, ev_v4, ev_l5 hG]; simpa [signedEntry] using h1p, by
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v2, ev_v4, ev_l5 hG]; simpa [signedEntry] using h0q⟩)
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG] at hr
      simpa [signedEntry] using hr
  · -- ex
    intro i p ρ hρ
    let ρr : RankModel δ := ⟨ρ, hρV hρ⟩
    let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωle i⟩
    let pr : RankModel δ := ⟨vnNat.{0} p, vnNat_mem_vonNeumann_of_omega0_le hωle p⟩
    let ipr : RankModel δ := ⟨vnNat.{0} (Nat.pair i p), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    let cr : RankModel δ := ⟨vnNat.{0} (Nat.pair 5 (Nat.pair i p)), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega))
    have c3 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 2) (by omega))
    have c4 := natPairAt_relWellScoped2 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have c5 := natTagAt_ws 5 (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have wu := isTotEnvUpdateAt_wellScoped (d := d + 7) (ws_liftBy (n := 7) hU) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have wbt := hasSignedBitAt_wellScoped true (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hG)
    have wbf := hasSignedBitAt_wellScoped false (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hG)
    have b0t := hasSignedBitAt_wellScoped true (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b0f := hasSignedBitAt_wellScoped false (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have co1 := impF_wellScoped (ws_exN (n := 2) (ws_c wu wbt)) b0t
    have co2 := impF_wellScoped (ws_allN (n := 2) (impF_wellScoped wu wbf)) b0f
    have s := (eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) (ws_c co1 co2) A0 _).mp
      ((eval_allN5_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) (ws_c co1 co2)) A0 env).mp hEx ρr ir pr ipr cr)
      ((eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 c5))) A0 _).mpr ⟨
        (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hU) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_l5 hU, ev_v4]; exact hρ),
        (eval_c_any c2 (ws_c c3 (ws_c c4 c5)) A0 _).mpr ⟨
          (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨i, by rw [ev_v3]⟩,
          (eval_c_any c3 (ws_c c4 c5) A0 _).mpr ⟨
            (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mpr ⟨p, by rw [ev_v2]⟩,
            (eval_c_any c4 c5 A0 _).mpr ⟨
              (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ i p (by rw [ev_v3]) (by rw [ev_v2])).mpr (by rw [ev_v1]),
              (eval_natTagAt_any hωle 5 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v1])).mpr (by rw [ev_v0])⟩⟩⟩⟩)
    rcases (eval_c_any co1 co2 A0 _).mp s with ⟨s1, s2⟩
    constructor
    · rintro ⟨y, ρ', hupd, h1m⟩
      let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Uv.property hupd.2.2.1⟩
      let ρ'r : RankModel δ := ⟨ρ', hρV hupd.2.2.2.1⟩
      have hr := (eval_impF_iff_any (ws_exN (n := 2) (ws_c wu wbt)) b0t A0 _).mp s1
        ((eval_exN2_any (ws_c wu wbt) A0 _).mpr ⟨yr, ρ'r, (eval_c_any wu wbt A0 _).mpr ⟨
          (eval_isTotEnvUpdateAt_any hωδ (ws_liftBy (n := 7) hU) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
            (by rw [ev_l7 hU, ev_v6, ev_v5, ev_v1, ev_v0]; exact hupd),
          by rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG), ev_v4, ev_v0, ev_l7 hG]; simpa [signedEntry] using h1m⟩⟩)
      rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG] at hr
      simpa [signedEntry] using hr
    · intro hall0
      have hr := (eval_impF_iff_any (ws_allN (n := 2) (impF_wellScoped wu wbf)) b0f A0 _).mp s2
        ((eval_allN2_any (impF_wellScoped wu wbf) A0 _).mpr fun yr ρ'r =>
          (eval_impF_iff_any wu wbf A0 _).mpr fun hupdE => by
            have hupd := (eval_isTotEnvUpdateAt_any hωδ (ws_liftBy (n := 7) hU) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hupdE
            rw [ev_l7 hU, ev_v6, ev_v5, ev_v1, ev_v0] at hupd
            rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG), ev_v4, ev_v0, ev_l7 hG]
            simpa [signedEntry] using hall0 yr.val ρ'r.val hupd)
      rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG] at hr
      simpa [signedEntry] using hr

private theorem eval_origSatClosedAt_signedTableValid {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {U uFn tFn G : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hG : WellScopedVar d G = true)
    {hws : WellScoped d (origSatClosedAt U uFn tFn G) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hU_lt : max Ordinal.omega0 (EvalVar U hU A0 env).val.rank < δ)
    (h0 : (∅ : ZFSet.{0}) ∈ (EvalVar U hU A0 env).val)
    {uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}}
    (huCl : ∀ vx ∈ (EvalVar U hU A0 env).val, uFnFn vx ∈ (EvalVar U hU A0 env).val)
    (htCl : ∀ vx ∈ (EvalVar U hU A0 env).val, tFnFn vx ∈ (EvalVar U hU A0 env).val)
    (huEq : (EvalVar uFn hu A0 env).val = graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val uFnFn)
    (htEq : (EvalVar tFn ht A0 env).val = graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val tFnFn)
    (hGEq : (EvalVar G hG A0 env).val = signedTableValid (EvalVar U hU A0 env).val OrigValidCode (OrigEvalCode (EvalVar U hU A0 env).val uFnFn tFnFn)) :
    Eval rankMem (origSatClosedAt U uFn tFn G) hws A0 env := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  set Uv := EvalVar U hU A0 env
  have hρV : ∀ {ρ : ZFSet.{0}}, IsTotEnv Uv.val ρ → ρ ∈ ZFSet.vonNeumann δ :=
    fun hρ => mem_ambient_of_rank_le_add_nat hδlim hU_lt (c := 3) (isTotEnv_rank_le hρ)
  unfold origSatClosedAt origClauseBotAt origClauseMemAt origClauseRelAt
    origClauseNegAt origClauseImpAt origClauseExAt at hws ⊢
  have wBot : WellScoped d _ = true := ws_allN (n := 2) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 2) hU) (ws_varAt (d := d + 2) (k := 1) (by omega)))
      (zeroAt_wellScoped (ws_varAt (d := d + 2) (k := 0) (by omega))))
    (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_liftBy (n := 2) hG)))
  have wMem : WellScoped d _ = true := ws_allN (n := 7) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (d := d + 7) (k := 6) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 7) (k := 5) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 7) (k := 4) (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (d := d + 7) (k := 5) (by omega)) (ws_varAt (d := d + 7) (k := 4) (by omega)) (ws_varAt (d := d + 7) (k := 3) (by omega)))
            (ws_c (natTagAt_ws 1 (ws_varAt (d := d + 7) (k := 3) (by omega)) (ws_varAt (d := d + 7) (k := 2) (by omega)))
              (ws_c (origTermEvalAt_wellScoped (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht) (ws_varAt (d := d + 7) (k := 5) (by omega)) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega)))
                (origTermEvalAt_wellScoped (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht) (ws_varAt (d := d + 7) (k := 4) (by omega)) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)))))))))
    (ws_c (impF_wellScoped (ws_m (ws_varAt (d := d + 7) (k := 1) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)))
        (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 7) (k := 2) (by omega)) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_liftBy (n := 7) hG)))
      (impF_wellScoped (ws_n (ws_m (ws_varAt (d := d + 7) (k := 1) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega))))
        (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 7) (k := 2) (by omega)) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_liftBy (n := 7) hG)))))
  have wRel : WellScoped d _ = true := ws_allN (n := 5) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 2) (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 1) (by omega)))
            (natTagAt_ws 2 (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)))))))
    (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
  have wNeg : WellScoped d _ = true := ws_allN (n := 3) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 3) hU) (ws_varAt (d := d + 3) (k := 2) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 3) (k := 1) (by omega)))
        (natTagAt_ws 3 (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega)))))
    (ws_c (impF_wellScoped (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
        (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hG)))
      (impF_wellScoped (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hG))
        (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hG)))))
  have wImp : WellScoped d _ = true := ws_allN (n := 5) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 2) (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 1) (by omega)))
            (natTagAt_ws 4 (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)))))))
    (ws_c (impF_wellScoped (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG))
        (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
      (ws_c (impF_wellScoped (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG))
          (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
        (impF_wellScoped (ws_c (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG))
            (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
          (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG))))))
  have wEx : WellScoped d _ = true := ws_allN (n := 5) (impF_wellScoped
    (ws_c (isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 3) (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (d := d + 5) (k := 2) (by omega)))
          (ws_c (natPairAt_relWellScoped2 (ws_varAt (d := d + 5) (k := 3) (by omega)) (ws_varAt (d := d + 5) (k := 2) (by omega)) (ws_varAt (d := d + 5) (k := 1) (by omega)))
            (natTagAt_ws 5 (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega)))))))
    (ws_c (impF_wellScoped
        (ws_exN (n := 2) (ws_c (isTotEnvUpdateAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_varAt (d := d + 7) (k := 5) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)))
          (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 7) (k := 4) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)) (ws_liftBy (n := 7) hG))))
        (hasSignedBitAt_wellScoped true (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))
      (impF_wellScoped
        (ws_allN (n := 2) (impF_wellScoped (isTotEnvUpdateAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (d := d + 7) (k := 6) (by omega)) (ws_varAt (d := d + 7) (k := 5) (by omega)) (ws_varAt (d := d + 7) (k := 1) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)))
          (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 7) (k := 4) (by omega)) (ws_varAt (d := d + 7) (k := 0) (by omega)) (ws_liftBy (n := 7) hG))))
        (hasSignedBitAt_wellScoped false (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 4) (by omega)) (ws_liftBy (n := 5) hG)))))
  rw [eval_c_any wBot (ws_c wMem (ws_c wRel (ws_c wNeg (ws_c wImp wEx)))) A0 env,
    eval_c_any wMem (ws_c wRel (ws_c wNeg (ws_c wImp wEx))) A0 env,
    eval_c_any wRel (ws_c wNeg (ws_c wImp wEx)) A0 env,
    eval_c_any wNeg (ws_c wImp wEx) A0 env,
    eval_c_any wImp wEx A0 env]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- bot
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 2) hU) (ws_varAt (d := d + 2) (k := 1) (by omega))
    have c2 := zeroAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
    have co := hasSignedBitAt_wellScoped false (d := d + 2) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 2) hG)
    rw [eval_allN2_any (impF_wellScoped (ws_c c1 c2) co) A0 env]; intro ρr cr
    rw [eval_impF_iff_any (ws_c c1 c2) co A0 _]; intro hbd
    rcases (eval_c_any c1 c2 A0 _).mp hbd with ⟨e1, e2⟩
    have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 2) hU) (ws_varAt (by omega)) A0 _).mp e1
    rw [ev_l2 hU, ev_v1] at hρ
    have hc := (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mp e2; rw [ev_v0, ← vnNat_zero] at hc
    rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hG),
      ev_v0, ev_v1, ev_l2 hG, hc, hGEq]
    have hmem : signedEntry 0 (origFormulaCode .bot) ρr.val ∈
        signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
      rw [signedEntry_mem_signedTableValid_iff hρ]
      left; refine ⟨⟨.bot, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
      rw [totEnv_eq_envOfTotEnv hρ]
      intro hcode
      exact (origEvalCode_iff (P := .bot) (fun k => (envOfTotEnv_spec hρ k).2)).mp hcode
    simpa [signedEntry, origFormulaCode, show Nat.pair 0 0 = 0 from rfl] using hmem
  · -- mem
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 7) hU) (ws_varAt (d := d + 7) (k := 6) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 7) (ws_varAt (k := 5) (by omega))
    have c3 := isFiniteOrdAt_wellScoped (d := d + 7) (ws_varAt (k := 4) (by omega))
    have c4 := natPairAt_relWellScoped2 (d := d + 7) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
    have c5 := natTagAt_ws 1 (d := d + 7) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
    have c6 := origTermEvalAt_wellScoped (d := d + 7) (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 1) (by omega))
    have c7 := origTermEvalAt_wellScoped (d := d + 7) (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 0) (by omega))
    have co1 := impF_wellScoped (ws_m (d := d + 7) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))) (hasSignedBitAt_wellScoped true (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG))
    have co2 := impF_wellScoped (ws_n (ws_m (d := d + 7) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)))) (hasSignedBitAt_wellScoped false (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG))
    rw [eval_allN7_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 (ws_c c6 c7)))))) (ws_c co1 co2)) A0 env]
    intro ρr t1r t2r t12r cr v1r v2r
    rw [eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 (ws_c c6 c7)))))) (ws_c co1 co2) A0 _]; intro hbd
    rcases (eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 (ws_c c5 (ws_c c6 c7))))) A0 _).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any c2 (ws_c c3 (ws_c c4 (ws_c c5 (ws_c c6 c7)))) A0 _).mp hbd with ⟨e2, hbd⟩
    rcases (eval_c_any c3 (ws_c c4 (ws_c c5 (ws_c c6 c7))) A0 _).mp hbd with ⟨e3, hbd⟩
    rcases (eval_c_any c4 (ws_c c5 (ws_c c6 c7)) A0 _).mp hbd with ⟨e4, hbd⟩
    rcases (eval_c_any c5 (ws_c c6 c7) A0 _).mp hbd with ⟨e5, hbd⟩
    rcases (eval_c_any c6 c7 A0 _).mp hbd with ⟨e6, e7⟩
    have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 7) hU) (ws_varAt (by omega)) A0 _).mp e1
    rw [ev_l7 hU, ev_v6] at hρ
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e2 with ⟨t1, ht1⟩; rw [ev_v5] at ht1
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e3 with ⟨t2, ht2⟩; rw [ev_v4] at ht2
    have h12 := (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ t1 t2 (by rw [ev_v5, ht1]) (by rw [ev_v4, ht2])).mp e4
    rw [ev_v3] at h12
    have hc := (eval_natTagAt_any hωle 1 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v3, h12])).mp e5
    rw [ev_v2] at hc
    rw [eval_c_any co1 co2 A0 _]
    by_cases hv : (∃ tm1 : OrigTerm, t1 = origTermCode tm1) ∧ (∃ tm2 : OrigTerm, t2 = origTermCode tm2)
    · rcases hv with ⟨⟨tm1, rfl⟩, ⟨tm2, rfl⟩⟩
      have he : ∀ k, envOfTotEnv hρ k ∈ Uv.val := fun k => (envOfTotEnv_spec hρ k).2
      have hρeq := totEnv_eq_envOfTotEnv hρ
      have hv1 := (eval_origTermEvalAt_any hδlim hωδ (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht)
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
        (by rw [ev_l7 hU]; exact hU_lt) (by rw [ev_l7 hU]; exact h0)
        (by rw [ev_l7 hU]; exact huCl) (by rw [ev_l7 hU]; exact htCl)
        (by rw [ev_l7 hu, ev_l7 hU]; exact huEq) (by rw [ev_l7 ht, ev_l7 hU]; exact htEq)
        tm1 (envOfTotEnv hρ) (by rw [ev_l7 hU]; exact he) (by rw [ev_v5, ht1]) (by rw [ev_v6, ev_l7 hU]; exact hρeq)).mp e6
      rw [ev_v1, ev_l7 hU] at hv1
      have hv2 := (eval_origTermEvalAt_any hδlim hωδ (ws_liftBy (n := 7) hU) (ws_liftBy (n := 7) hu) (ws_liftBy (n := 7) ht)
        (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
        (by rw [ev_l7 hU]; exact hU_lt) (by rw [ev_l7 hU]; exact h0)
        (by rw [ev_l7 hU]; exact huCl) (by rw [ev_l7 hU]; exact htCl)
        (by rw [ev_l7 hu, ev_l7 hU]; exact huEq) (by rw [ev_l7 ht, ev_l7 hU]; exact htEq)
        tm2 (envOfTotEnv hρ) (by rw [ev_l7 hU]; exact he) (by rw [ev_v4, ht2]) (by rw [ev_v6, ev_l7 hU]; exact hρeq)).mp e7
      rw [ev_v0, ev_l7 hU] at hv2
      constructor
      · rw [eval_impF_iff_any (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
          (hasSignedBitAt_wellScoped true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG)) A0 _]
        intro hmem
        have hm := (eval_m_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hmem
        change v1r.val ∈ v2r.val at hm; rw [hv1, hv2] at hm
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG),
          ev_v2, ev_v6, ev_l7 hG, hc, hGEq]
        have hs : signedEntry 1 (origFormulaCode (.mem tm1 tm2)) ρr.val ∈
            signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
          rw [signedEntry_mem_signedTableValid_iff hρ]
          left; refine ⟨⟨.mem tm1 tm2, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
          rw [hρeq]; exact (origEvalCode_iff (P := .mem tm1 tm2) he).mpr hm
        simpa [signedEntry, origFormulaCode] using hs
      · rw [eval_impF_iff_any (ws_n (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))))
          (hasSignedBitAt_wellScoped false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG)) A0 _]
        intro hnm
        have hn := (eval_n_any (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))) A0 _).mp hnm
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG),
          ev_v2, ev_v6, ev_l7 hG, hc, hGEq]
        have hs : signedEntry 0 (origFormulaCode (.mem tm1 tm2)) ρr.val ∈
            signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
          rw [signedEntry_mem_signedTableValid_iff hρ]
          left; refine ⟨⟨.mem tm1 tm2, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [hρeq]; intro hcode
          have hm := (origEvalCode_iff (P := .mem tm1 tm2) he).mp hcode
          exact hn ((eval_m_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr (by
            change v1r.val ∈ v2r.val; rw [hv1, hv2]; exact hm))
        simpa [signedEntry, origFormulaCode] using hs
    · have hnv : ¬ OrigValidCode (Nat.pair 1 (Nat.pair t1 t2)) := fun h => hv (origValid_mem_iff.mp h)
      constructor
      · rw [eval_impF_iff_any (ws_m (d := d + 7) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)))
          (hasSignedBitAt_wellScoped true (d := d + 7) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG)) A0 _]; intro _
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG),
          ev_v2, ev_v6, ev_l7 hG, hc, hGEq]
        have hs : signedEntry 1 (Nat.pair 1 (Nat.pair t1 t2)) ρr.val ∈
            signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) :=
          (signedEntry_mem_signedTableValid_iff hρ).mpr (Or.inr ⟨hnv, Or.inr rfl⟩)
        simpa [signedEntry] using hs
      · rw [eval_impF_iff_any (ws_n (ws_m (d := d + 7) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))))
          (hasSignedBitAt_wellScoped false (d := d + 7) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 6) (by omega)) (ws_liftBy (n := 7) hG)) A0 _]; intro _
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG),
          ev_v2, ev_v6, ev_l7 hG, hc, hGEq]
        have hs : signedEntry 0 (Nat.pair 1 (Nat.pair t1 t2)) ρr.val ∈
            signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) :=
          (signedEntry_mem_signedTableValid_iff hρ).mpr (Or.inr ⟨hnv, Or.inl rfl⟩)
        simpa [signedEntry] using hs
  · -- rel
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega))
    have c3 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 2) (by omega))
    have c4 := natPairAt_relWellScoped2 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have c5 := natTagAt_ws 2 (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have co := hasSignedBitAt_wellScoped false (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    rw [eval_allN5_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) co) A0 env]
    intro ρr ir ar iar cr
    rw [eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) co A0 _]; intro hbd
    rcases (eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 c5))) A0 _).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any c2 (ws_c c3 (ws_c c4 c5)) A0 _).mp hbd with ⟨e2, hbd⟩
    rcases (eval_c_any c3 (ws_c c4 c5) A0 _).mp hbd with ⟨e3, hbd⟩
    rcases (eval_c_any c4 c5 A0 _).mp hbd with ⟨e4, e5⟩
    have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hU) (ws_varAt (by omega)) A0 _).mp e1
    rw [ev_l5 hU, ev_v4] at hρ
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e2 with ⟨i, hi⟩; rw [ev_v3] at hi
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e3 with ⟨args, hargs⟩; rw [ev_v2] at hargs
    have hia := (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ i args (by rw [ev_v3, hi]) (by rw [ev_v2, hargs])).mp e4
    rw [ev_v1] at hia
    have hc := (eval_natTagAt_any hωle 2 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v1, hia])).mp e5
    rw [ev_v0] at hc
    rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG),
      ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
    have hs : signedEntry 0 (Nat.pair 2 (Nat.pair i args)) ρr.val ∈
        signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
      rw [signedEntry_mem_signedTableValid_iff hρ]
      by_cases hv : OrigValidCode (Nat.pair 2 (Nat.pair i args))
      · rcases hv with ⟨P, hP⟩
        cases P with
        | rel i' a' =>
            left; refine ⟨⟨.rel i' a', hP⟩, Or.inr ⟨rfl, ?_⟩⟩
            rw [hP, totEnv_eq_envOfTotEnv hρ]; intro hcode
            exact (origEvalCode_iff (P := .rel i' a') (fun k => (envOfTotEnv_spec hρ k).2)).mp hcode
        | bot | mem _ _ | neg _ | imp _ _ | ex _ _ => have := (nat_pair_inj hP).1; omega
      · exact Or.inr ⟨hv, Or.inl rfl⟩
    simpa [signedEntry] using hs
  · -- neg
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 3) hU) (ws_varAt (d := d + 3) (k := 2) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 3) (ws_varAt (k := 1) (by omega))
    have c3 := natTagAt_ws 3 (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have b1f := hasSignedBitAt_wellScoped false (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)
    have b1t := hasSignedBitAt_wellScoped true (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)
    have b0t := hasSignedBitAt_wellScoped true (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)
    have b0f := hasSignedBitAt_wellScoped false (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hG)
    have co1 := impF_wellScoped b1f b0t
    have co2 := impF_wellScoped b1t b0f
    rw [eval_allN3_any (impF_wellScoped (ws_c c1 (ws_c c2 c3)) (ws_c co1 co2)) A0 env]; intro ρr pr cr
    rw [eval_impF_iff_any (ws_c c1 (ws_c c2 c3)) (ws_c co1 co2) A0 _]; intro hbd
    rcases (eval_c_any c1 (ws_c c2 c3) A0 _).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any c2 c3 A0 _).mp hbd with ⟨e2, e3⟩
    have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 3) hU) (ws_varAt (by omega)) A0 _).mp e1
    rw [ev_l3 hU, ev_v2] at hρ
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e2 with ⟨p, hp⟩; rw [ev_v1] at hp
    have hc := (eval_natTagAt_any hωle 3 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v1, hp])).mp e3
    rw [ev_v0] at hc
    rw [eval_c_any co1 co2 A0 _]
    have he : ∀ k, envOfTotEnv hρ k ∈ Uv.val := fun k => (envOfTotEnv_spec hρ k).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    by_cases hv : OrigValidCode p
    · rcases hv with ⟨Q, rfl⟩
      constructor
      · rw [eval_impF_iff_any b1f b0t A0 _]; intro h0m
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG), ev_v1, ev_v2, ev_l3 hG, hp, hGEq] at h0m
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG), ev_v0, ev_v2, ev_l3 hG, hc, hGEq]
        have h0' : signedEntry 0 (origFormulaCode Q) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by simpa [signedEntry] using h0m
        rw [signedEntry_mem_signedTableValid_iff hρ] at h0'
        rcases h0' with ⟨_, ⟨h10, _⟩ | ⟨_, hnp⟩⟩ | ⟨hnv, _⟩
        · omega
        · have hs : signedEntry 1 (origFormulaCode (.neg Q)) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
            rw [signedEntry_mem_signedTableValid_iff hρ]
            left; refine ⟨⟨.neg Q, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
            rw [hρeq] at hnp ⊢
            exact (origEvalCode_iff (P := .neg Q) he).mpr (fun hQ => hnp ((origEvalCode_iff he).mpr hQ))
          simpa [signedEntry, origFormulaCode] using hs
        · exact (hnv ⟨Q, rfl⟩).elim
      · rw [eval_impF_iff_any b1t b0f A0 _]; intro h1m
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG), ev_v1, ev_v2, ev_l3 hG, hp, hGEq] at h1m
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG), ev_v0, ev_v2, ev_l3 hG, hc, hGEq]
        have h1' : signedEntry 1 (origFormulaCode Q) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by simpa [signedEntry] using h1m
        rw [signedEntry_mem_signedTableValid_iff hρ] at h1'
        rcases h1' with ⟨_, ⟨_, hpQ⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
        · have hs : signedEntry 0 (origFormulaCode (.neg Q)) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
            rw [signedEntry_mem_signedTableValid_iff hρ]
            left; refine ⟨⟨.neg Q, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
            rw [hρeq] at hpQ ⊢; intro hneg
            exact ((origEvalCode_iff (P := .neg Q) he).mp hneg) ((origEvalCode_iff he).mp hpQ)
          simpa [signedEntry, origFormulaCode] using hs
        · omega
        · exact (hnv ⟨Q, rfl⟩).elim
    · have hnv : ¬ OrigValidCode (Nat.pair 3 p) := fun h => hv (origValid_neg_iff.mp h)
      constructor
      · rw [eval_impF_iff_any b1f b0t A0 _]; intro _
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG), ev_v0, ev_v2, ev_l3 hG, hc, hGEq]
        simpa [signedEntry] using (signedEntry_mem_signedTableValid_iff (P := OrigEvalCode Uv.val uFnFn tFnFn) hρ).mpr (Or.inr ⟨hnv, Or.inr rfl⟩)
      · rw [eval_impF_iff_any b1t b0f A0 _]; intro _
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hG), ev_v0, ev_v2, ev_l3 hG, hc, hGEq]
        simpa [signedEntry] using (signedEntry_mem_signedTableValid_iff (P := OrigEvalCode Uv.val uFnFn tFnFn) hρ).mpr (Or.inr ⟨hnv, Or.inl rfl⟩)
  · -- imp
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega))
    have c3 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 2) (by omega))
    have c4 := natPairAt_relWellScoped2 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have c5 := natTagAt_ws 4 (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have b3t := hasSignedBitAt_wellScoped true (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b3f := hasSignedBitAt_wellScoped false (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b2t := hasSignedBitAt_wellScoped true (d := d + 5) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b2f := hasSignedBitAt_wellScoped false (d := d + 5) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b0t := hasSignedBitAt_wellScoped true (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b0f := hasSignedBitAt_wellScoped false (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have co1 := impF_wellScoped b3f b0t
    have co2 := impF_wellScoped b2t b0t
    have co3 := impF_wellScoped (ws_c b3t b2f) b0f
    rw [eval_allN5_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) (ws_c co1 (ws_c co2 co3))) A0 env]; intro ρr pr qr pqr cr
    rw [eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) (ws_c co1 (ws_c co2 co3)) A0 _]; intro hbd
    rcases (eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 c5))) A0 _).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any c2 (ws_c c3 (ws_c c4 c5)) A0 _).mp hbd with ⟨e2, hbd⟩
    rcases (eval_c_any c3 (ws_c c4 c5) A0 _).mp hbd with ⟨e3, hbd⟩
    rcases (eval_c_any c4 c5 A0 _).mp hbd with ⟨e4, e5⟩
    have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hU) (ws_varAt (by omega)) A0 _).mp e1
    rw [ev_l5 hU, ev_v4] at hρ
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e2 with ⟨p, hp⟩; rw [ev_v3] at hp
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e3 with ⟨q, hq⟩; rw [ev_v2] at hq
    have hpq := (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ p q (by rw [ev_v3, hp]) (by rw [ev_v2, hq])).mp e4
    rw [ev_v1] at hpq
    have hc := (eval_natTagAt_any hωle 4 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v1, hpq])).mp e5
    rw [ev_v0] at hc
    rw [eval_c_any co1 (ws_c co2 co3) A0 _, eval_c_any co2 co3 A0 _]
    have he : ∀ k, envOfTotEnv hρ k ∈ Uv.val := fun k => (envOfTotEnv_spec hρ k).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    by_cases hv : OrigValidCode p ∧ OrigValidCode q
    · rcases hv with ⟨⟨Q, rfl⟩, ⟨R, rfl⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [eval_impF_iff_any b3f b0t A0 _]; intro h0m
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v3, ev_v4, ev_l5 hG, hp, hGEq] at h0m
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
        have h0' : signedEntry 0 (origFormulaCode Q) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by simpa [signedEntry] using h0m
        rw [signedEntry_mem_signedTableValid_iff hρ] at h0'
        rcases h0' with ⟨_, ⟨h10, _⟩ | ⟨_, hnp⟩⟩ | ⟨hnv, _⟩
        · omega
        · have hs : signedEntry 1 (origFormulaCode (.imp Q R)) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
            rw [signedEntry_mem_signedTableValid_iff hρ]
            left; refine ⟨⟨.imp Q R, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
            rw [hρeq] at hnp ⊢
            exact (origEvalCode_iff (P := .imp Q R) he).mpr (fun hQ => (hnp ((origEvalCode_iff he).mpr hQ)).elim)
          simpa [signedEntry, origFormulaCode] using hs
        · exact (hnv ⟨Q, rfl⟩).elim
      · rw [eval_impF_iff_any b2t b0t A0 _]; intro h1m
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v2, ev_v4, ev_l5 hG, hq, hGEq] at h1m
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
        have h1' : signedEntry 1 (origFormulaCode R) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by simpa [signedEntry] using h1m
        rw [signedEntry_mem_signedTableValid_iff hρ] at h1'
        rcases h1' with ⟨_, ⟨_, hR⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
        · have hs : signedEntry 1 (origFormulaCode (.imp Q R)) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
            rw [signedEntry_mem_signedTableValid_iff hρ]
            left; refine ⟨⟨.imp Q R, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
            rw [hρeq] at hR ⊢
            exact (origEvalCode_iff (P := .imp Q R) he).mpr (fun _ => (origEvalCode_iff he).mp hR)
          simpa [signedEntry, origFormulaCode] using hs
        · omega
        · exact (hnv ⟨R, rfl⟩).elim
      · rw [eval_impF_iff_any (ws_c b3t b2f) b0f A0 _]; intro h10
        rcases (eval_c_any b3t b2f A0 _).mp h10 with ⟨h1m, h0m⟩
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v3, ev_v4, ev_l5 hG, hp, hGEq] at h1m
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v2, ev_v4, ev_l5 hG, hq, hGEq] at h0m
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
        have h1' : signedEntry 1 (origFormulaCode Q) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by simpa [signedEntry] using h1m
        have h0' : signedEntry 0 (origFormulaCode R) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by simpa [signedEntry] using h0m
        rw [signedEntry_mem_signedTableValid_iff hρ] at h1' h0'
        rcases h1' with ⟨_, ⟨_, hQ⟩ | ⟨h01, _⟩⟩ | ⟨hnv1, _⟩
        · rcases h0' with ⟨_, ⟨h10', _⟩ | ⟨_, hnR⟩⟩ | ⟨hnv2, _⟩
          · omega
          · have hs : signedEntry 0 (origFormulaCode (.imp Q R)) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
              rw [signedEntry_mem_signedTableValid_iff hρ]
              left; refine ⟨⟨.imp Q R, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
              rw [hρeq] at hQ hnR ⊢; intro himp
              exact hnR ((origEvalCode_iff he).mpr (((origEvalCode_iff (P := .imp Q R) he).mp himp) ((origEvalCode_iff he).mp hQ)))
            simpa [signedEntry, origFormulaCode] using hs
          · exact (hnv2 ⟨R, rfl⟩).elim
        · omega
        · exact (hnv1 ⟨Q, rfl⟩).elim
    · have hnv : ¬ OrigValidCode (Nat.pair 4 (Nat.pair p q)) := fun h => hv (origValid_imp_iff.mp h)
      refine ⟨?_, ?_, ?_⟩
      · rw [eval_impF_iff_any b3f b0t A0 _]; intro _
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
        simpa [signedEntry] using (signedEntry_mem_signedTableValid_iff (P := OrigEvalCode Uv.val uFnFn tFnFn) hρ).mpr (Or.inr ⟨hnv, Or.inr rfl⟩)
      · rw [eval_impF_iff_any b2t b0t A0 _]; intro _
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
        simpa [signedEntry] using (signedEntry_mem_signedTableValid_iff (P := OrigEvalCode Uv.val uFnFn tFnFn) hρ).mpr (Or.inr ⟨hnv, Or.inr rfl⟩)
      · rw [eval_impF_iff_any (ws_c b3t b2f) b0f A0 _]; intro _
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
        simpa [signedEntry] using (signedEntry_mem_signedTableValid_iff (P := OrigEvalCode Uv.val uFnFn tFnFn) hρ).mpr (Or.inr ⟨hnv, Or.inl rfl⟩)
  · -- ex
    have c1 := isTotEnvAt_wellScoped (ws_liftBy (n := 5) hU) (ws_varAt (d := d + 5) (k := 4) (by omega))
    have c2 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega))
    have c3 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 2) (by omega))
    have c4 := natPairAt_relWellScoped2 (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
    have c5 := natTagAt_ws 5 (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have wu := isTotEnvUpdateAt_wellScoped (d := d + 7) (ws_liftBy (n := 7) hU) (ws_varAt (k := 6) (by omega)) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    have wbt := hasSignedBitAt_wellScoped true (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hG)
    have wbf := hasSignedBitAt_wellScoped false (d := d + 7) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 7) hG)
    have b0t := hasSignedBitAt_wellScoped true (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have b0f := hasSignedBitAt_wellScoped false (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hG)
    have co1 := impF_wellScoped (ws_exN (n := 2) (ws_c wu wbt)) b0t
    have co2 := impF_wellScoped (ws_allN (n := 2) (impF_wellScoped wu wbf)) b0f
    rw [eval_allN5_any (impF_wellScoped (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) (ws_c co1 co2)) A0 env]; intro ρr ir pr ipr cr
    rw [eval_impF_iff_any (ws_c c1 (ws_c c2 (ws_c c3 (ws_c c4 c5)))) (ws_c co1 co2) A0 _]; intro hbd
    rcases (eval_c_any c1 (ws_c c2 (ws_c c3 (ws_c c4 c5))) A0 _).mp hbd with ⟨e1, hbd⟩
    rcases (eval_c_any c2 (ws_c c3 (ws_c c4 c5)) A0 _).mp hbd with ⟨e2, hbd⟩
    rcases (eval_c_any c3 (ws_c c4 c5) A0 _).mp hbd with ⟨e3, hbd⟩
    rcases (eval_c_any c4 c5 A0 _).mp hbd with ⟨e4, e5⟩
    have hρ := (eval_isTotEnvAt_any hωδ (ws_liftBy (n := 5) hU) (ws_varAt (by omega)) A0 _).mp e1
    rw [ev_l5 hU, ev_v4] at hρ
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e2 with ⟨i, hi⟩; rw [ev_v3] at hi
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A0 _).mp e3 with ⟨p, hp⟩; rw [ev_v2] at hp
    have hip := (eval_natPairAt_any hωle (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ i p (by rw [ev_v3, hi]) (by rw [ev_v2, hp])).mp e4
    rw [ev_v1] at hip
    have hc := (eval_natTagAt_any hωle 5 (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _ (by rw [ev_v1, hip])).mp e5
    rw [ev_v0] at hc
    rw [eval_c_any co1 co2 A0 _]
    have he : ∀ k, envOfTotEnv hρ k ∈ Uv.val := fun k => (envOfTotEnv_spec hρ k).2
    have hρeq := totEnv_eq_envOfTotEnv hρ
    by_cases hv : OrigValidCode p
    · rcases hv with ⟨Q, rfl⟩
      constructor
      · rw [eval_impF_iff_any (ws_exN (n := 2) (ws_c wu wbt)) b0t A0 _]; intro hex
        rcases (eval_exN2_any (ws_c wu wbt) A0 _).mp hex with ⟨yr, ρ'r, hbd'⟩
        rcases (eval_c_any wu wbt A0 _).mp hbd' with ⟨hupdE, h1m⟩
        have hupd := (eval_isTotEnvUpdateAt_any hωδ (ws_liftBy (n := 7) hU) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hupdE
        rw [ev_l7 hU, ev_v6, ev_v5, ev_v1, ev_v0, hi] at hupd
        have hyU : yr.val ∈ Uv.val := hupd.2.2.1
        have hρ' : IsTotEnv Uv.val ρ'r.val := hupd.2.2.2.1
        rw [hρeq] at hupd
        have hρ'eq := (isTotEnvUpdate_totEnvGraph_iff he hyU).mp hupd
        have he' : ∀ k, Function.update (envOfTotEnv hρ) i yr.val k ∈ Uv.val := fun k => by
          by_cases hk : k = i
          · subst hk; simp [Function.update_self, hyU]
          · simp [Function.update_of_ne hk, he k]
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG), ev_v4, ev_v0, ev_l7 hG, hp, hGEq] at h1m
        have h1' : signedEntry 1 (origFormulaCode Q) ρ'r.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by simpa [signedEntry] using h1m
        rw [signedEntry_mem_signedTableValid_iff hρ'] at h1'
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
        rcases h1' with ⟨_, ⟨_, hQ⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
        · have hs : signedEntry 1 (origFormulaCode (.ex i Q)) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
            rw [signedEntry_mem_signedTableValid_iff hρ]
            left; refine ⟨⟨.ex i Q, rfl⟩, Or.inl ⟨rfl, ?_⟩⟩
            rw [hρ'eq] at hQ; rw [hρeq]
            exact (origEvalCode_iff (P := .ex i Q) he).mpr ⟨yr.val, hyU, (origEvalCode_iff he').mp hQ⟩
          simpa [signedEntry, origFormulaCode] using hs
        · omega
        · exact (hnv ⟨Q, rfl⟩).elim
      · rw [eval_impF_iff_any (ws_allN (n := 2) (impF_wellScoped wu wbf)) b0f A0 _]; intro hall
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
        have hs : signedEntry 0 (origFormulaCode (.ex i Q)) ρr.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by
          rw [signedEntry_mem_signedTableValid_iff hρ]
          left; refine ⟨⟨.ex i Q, rfl⟩, Or.inr ⟨rfl, ?_⟩⟩
          rw [hρeq]; intro hcode
          rcases (origEvalCode_iff (P := .ex i Q) he).mp hcode with ⟨y, hyU, hQ⟩
          have he' : ∀ k, Function.update (envOfTotEnv hρ) i y k ∈ Uv.val := fun k => by
            by_cases hk : k = i
            · subst hk; simp [Function.update_self, hyU]
            · simp [Function.update_of_ne hk, he k]
          let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Uv.property hyU⟩
          let ρ'r : RankModel δ := ⟨totEnvGraph Uv.val (Function.update (envOfTotEnv hρ) i y), hρV (isTotEnv_totEnvGraph he')⟩
          have hupd : IsTotEnvUpdate Uv.val ρr.val (vnNat.{0} i) yr.val ρ'r.val := by
            rw [hρeq]; exact (isTotEnvUpdate_totEnvGraph_iff he hyU).mpr rfl
          have h0m := (eval_impF_iff_any wu wbf A0 _).mp
            ((eval_allN2_any (impF_wellScoped wu wbf) A0 _).mp hall yr ρ'r)
            ((eval_isTotEnvUpdateAt_any hωδ (ws_liftBy (n := 7) hU) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
              (by rw [ev_l7 hU, ev_v6, ev_v5, ev_v1, ev_v0, hi]; exact hupd))
          rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 7) hG), ev_v4, ev_v0, ev_l7 hG, hp, hGEq] at h0m
          have h0' : signedEntry 0 (origFormulaCode Q) ρ'r.val ∈ signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn) := by simpa [signedEntry] using h0m
          rw [signedEntry_mem_signedTableValid_iff (isTotEnv_totEnvGraph he')] at h0'
          rcases h0' with ⟨_, ⟨h10, _⟩ | ⟨_, hnQ⟩⟩ | ⟨hnv, _⟩
          · omega
          · exact hnQ ((origEvalCode_iff he').mpr hQ)
          · exact (hnv ⟨Q, rfl⟩).elim
        simpa [signedEntry, origFormulaCode] using hs
    · have hnv : ¬ OrigValidCode (Nat.pair 5 (Nat.pair i p)) := fun h => hv (origValid_ex_iff.mp h)
      constructor
      · rw [eval_impF_iff_any (ws_exN (n := 2) (ws_c wu wbt)) b0t A0 _]; intro _
        rw [eval_hasSignedBitAt_any hωle true (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
        simpa [signedEntry] using (signedEntry_mem_signedTableValid_iff (P := OrigEvalCode Uv.val uFnFn tFnFn) hρ).mpr (Or.inr ⟨hnv, Or.inr rfl⟩)
      · rw [eval_impF_iff_any (ws_allN (n := 2) (impF_wellScoped wu wbf)) b0f A0 _]; intro _
        rw [eval_hasSignedBitAt_any hωle false (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hG), ev_v0, ev_v4, ev_l5 hG, hc, hGEq]
        simpa [signedEntry] using (signedEntry_mem_signedTableValid_iff (P := OrigEvalCode Uv.val uFnFn tFnFn) hρ).mpr (Or.inr ⟨hnv, Or.inl rfl⟩)

/-- **Component 3 Main Theorem**: `origSatAt` reflects `OrigEvalWith` in BOTH directions! -/
theorem eval_origSatAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {U uFn tFn pc ρ : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) (hpc : WellScopedVar d pc = true)
    (hρ : WellScopedVar d ρ = true)
    {hws : WellScoped d (origSatAt U uFn tFn pc ρ) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hU_lt : max Ordinal.omega0 (EvalVar U hU A0 env).val.rank < δ)
    (h0 : (∅ : ZFSet.{0}) ∈ (EvalVar U hU A0 env).val)
    {uFnFn tFnFn : ZFSet.{0} → ZFSet.{0}}
    (huCl : ∀ vx ∈ (EvalVar U hU A0 env).val, uFnFn vx ∈ (EvalVar U hU A0 env).val)
    (htCl : ∀ vx ∈ (EvalVar U hU A0 env).val, tFnFn vx ∈ (EvalVar U hU A0 env).val)
    (huEq : (EvalVar uFn hu A0 env).val = graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val uFnFn)
    (htEq : (EvalVar tFn ht A0 env).val = graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val tFnFn)
    (P : OrigFormula) (e : ℕ → ZFSet.{0}) (he : ∀ k, e k ∈ (EvalVar U hU A0 env).val)
    (hpcEq : (EvalVar pc hpc A0 env).val = vnNat.{0} (origFormulaCode P))
    (hρEq : (EvalVar ρ hρ A0 env).val = totEnvGraph (EvalVar U hU A0 env).val e) :
    Eval rankMem (origSatAt U uFn tFn pc ρ) hws A0 env ↔
      OrigEvalWith (EvalVar U hU A0 env).val uFnFn tFnFn P e := by
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  set Uv := EvalVar U hU A0 env
  unfold origSatAt at hws ⊢
  have wcl := origSatClosedAt_wellScoped (liftVar_wellScoped hU) (liftVar_wellScoped hu) (liftVar_wellScoped ht) (ws_b0 d)
  have wb := hasSignedBitAt_wellScoped true (liftVar_wellScoped hpc) (liftVar_wellScoped hρ) (ws_b0 d)
  rw [eval_allF_iff_any (impF_wellScoped wcl wb) A0 env]
  constructor
  · intro hall
    let Gset := signedTableValid Uv.val OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn)
    have hGV : Gset ∈ ZFSet.vonNeumann δ :=
      signedTableValid_mem_ambient hδlim hU_lt (le_max_left _ _) (le_max_right _ _)
        OrigValidCode (OrigEvalCode Uv.val uFnFn tFnFn)
    let Gr : RankModel δ := ⟨Gset, hGV⟩
    have hcl := eval_origSatClosedAt_signedTableValid hδlim hωδ
      (liftVar_wellScoped hU) (liftVar_wellScoped hu) (liftVar_wellScoped ht) (ws_b0 d) (hws := wcl)
      A0 (pushEnv Gr env) (by rw [evalVar_liftVar_eq hU]; exact hU_lt)
      (by rw [evalVar_liftVar_eq hU]; exact h0)
      (by rw [evalVar_liftVar_eq hU]; exact huCl)
      (by rw [evalVar_liftVar_eq hU]; exact htCl)
      (by rw [evalVar_liftVar_eq hu, evalVar_liftVar_eq hU]; exact huEq)
      (by rw [evalVar_liftVar_eq ht, evalVar_liftVar_eq hU]; exact htEq)
      (by rw [evalVar_b0_eq, evalVar_liftVar_eq hU])
    have h1 := (eval_impF_iff_any wcl wb A0 (pushEnv Gr env)).mp (hall Gr) hcl
    rw [eval_hasSignedBitAt_any hωle true (liftVar_wellScoped hpc) (liftVar_wellScoped hρ) (ws_b0 d),
      evalVar_liftVar_eq hpc, evalVar_liftVar_eq hρ, evalVar_b0_eq, hpcEq, hρEq] at h1
    have hmem : signedEntry 1 (origFormulaCode P) (totEnvGraph Uv.val e) ∈ Gset := by
      simpa [signedEntry] using h1
    rw [signedEntry_mem_signedTableValid_iff (isTotEnv_totEnvGraph he)] at hmem
    rcases hmem with ⟨_, ⟨_, hcode⟩ | ⟨h01, _⟩⟩ | ⟨hnv, _⟩
    · exact (origEvalCode_iff he).mp hcode
    · omega
    · exact (hnv ⟨P, rfl⟩).elim
  · intro hev Gr
    rw [eval_impF_iff_any wcl wb A0 (pushEnv Gr env)]; intro hcl
    have hsem := origSatClosed_of_eval hδlim hωδ
      (liftVar_wellScoped hU) (liftVar_wellScoped hu) (liftVar_wellScoped ht) (ws_b0 d)
      A0 (pushEnv Gr env) (by rw [evalVar_liftVar_eq hU]; exact hU_lt)
      (by rw [evalVar_liftVar_eq hU]; exact h0)
      (by rw [evalVar_liftVar_eq hU]; exact huCl)
      (by rw [evalVar_liftVar_eq hU]; exact htCl)
      (by rw [evalVar_liftVar_eq hu, evalVar_liftVar_eq hU]; exact huEq)
      (by rw [evalVar_liftVar_eq ht, evalVar_liftVar_eq hU]; exact htEq) hcl
    rw [evalVar_liftVar_eq hU] at hsem
    rw [evalVar_b0_eq] at hsem
    have hmem := (origSatClosed_contains_signed hsem P e he).1 hev
    rw [eval_hasSignedBitAt_any hωle true (liftVar_wellScoped hpc) (liftVar_wellScoped hρ) (ws_b0 d),
      evalVar_liftVar_eq hpc, evalVar_liftVar_eq hρ, evalVar_b0_eq, hpcEq, hρEq]
    simpa [signedEntry] using hmem

/-! ## Section 5: Component 4 — Pure-`{∈}` Strict Well-Order (`isStrictWellOrderOnAt`) -/

/-- Pure-`{∈}` characterization of `OrigHenkin.IsStrictWellOrderOn R A`. -/
def isStrictWellOrderOnAt (R A : Var) : Formula :=
  .c (allF (impF (.m (varAt 0) (liftVar R))
        (exN 2 (.c (.m (varAt 1) (liftBy 3 A))
          (.c (.m (varAt 0) (liftBy 3 A))
            (kpairAt (varAt 2) (varAt 1) (varAt 0)))))))
    (.c (allF (impF (.m (varAt 0) (liftVar A))
          (.n (hasPairAt (varAt 0) (varAt 0) (liftVar R)))))
      (.c (allN 3 (impF (.m (varAt 2) (liftBy 3 A))
            (impF (.m (varAt 1) (liftBy 3 A))
              (impF (.m (varAt 0) (liftBy 3 A))
                (impF (hasPairAt (varAt 2) (varAt 1) (liftBy 3 R))
                  (impF (hasPairAt (varAt 1) (varAt 0) (liftBy 3 R))
                    (hasPairAt (varAt 2) (varAt 0) (liftBy 3 R))))))))
        (.c (allN 2 (impF (.m (varAt 1) (liftBy 2 A))
              (impF (.m (varAt 0) (liftBy 2 A))
                (impF (.n (eqSetAt (varAt 1) (varAt 0)))
                  (orF (hasPairAt (varAt 1) (varAt 0) (liftBy 2 R))
                    (hasPairAt (varAt 0) (varAt 1) (liftBy 2 R)))))))
          (allF (impF (allF (impF (.m (varAt 0) (varAt 1)) (.m (varAt 0) (liftBy 2 A))))
            (impF (.q (.m (varAt 0) (varAt 1)))
              (.q (.c (.m (varAt 0) (varAt 1))
                (allF (impF (.m (varAt 0) (varAt 2))
                  (.n (hasPairAt (varAt 0) (varAt 1) (liftBy 3 R)))))))))))))

theorem isStrictWellOrderOnAt_wellScoped {d : ℕ} {R A : Var}
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true) :
    WellScoped d (isStrictWellOrderOnAt R A) = true := by
  unfold isStrictWellOrderOnAt
  refine ws_c ?_ (ws_c ?_ (ws_c ?_ (ws_c ?_ ?_)))
  · exact allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hR))
      (ws_exN (n := 2) (ws_c (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hA))
        (ws_c (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hA))
          (kpairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))))))
  · exact allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hA))
      (ws_n (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (liftVar_wellScoped hR))))
  · exact ws_allN (n := 3) (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hA))
      (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hA))
        (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hA))
          (impF_wellScoped (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hR))
            (impF_wellScoped (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hR))
              (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hR)))))))
  · exact ws_allN (n := 2) (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 2) hA))
      (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 2) hA))
        (impF_wellScoped (ws_n (eqSetAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))))
          (orF_wellScoped (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hR))
            (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hR))))))
  · exact allF_wellScoped (impF_wellScoped
      (allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 2) hA))))
      (impF_wellScoped (ws_q (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))))
        (ws_q (ws_c (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
          (allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_n (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hR)))))))))

theorem isStrictWellOrderOnAt_len_le {d : ℕ} {R A : Var}
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true) :
    (isStrictWellOrderOnAt R A).len ≤ 2400 + 100 * d := by
  unfold isStrictWellOrderOnAt
  simp only [formula_len_c, allF_len, allN_len, exN_len, impF_len, orF_len,
    formula_len_m, formula_len_n, formula_len_q]
  have h1 := kpairAt_len_le (d := d + 3) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h2 := hasPairAt_len_le (d := d + 1) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hR)
  have h3 := hasPairAt_len_le (d := d + 3) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 3) hR)
  have h4 := hasPairAt_len_le (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 3) hR)
  have h5 := hasPairAt_len_le (d := d + 3) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 3) hR)
  have h6 := eqSetAt_len_le (d := d + 2) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h7 := hasPairAt_len_le (d := d + 2) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 2) hR)
  have h8 := hasPairAt_len_le (d := d + 2) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 2) hR)
  have h9 := hasPairAt_len_le (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 3) hR)
  have eR := encodeVar_liftVar_of_ws hR
  have eA1 := encodeVar_liftVar_of_ws hA
  have eA2 := encodeVar_liftBy_of_ws 2 hA
  have eA3 := encodeVar_liftBy_of_ws 3 hA
  have ev0 := encodeVar_varAt_len 0
  have ev1 := encodeVar_varAt_len 1
  have ev2 := encodeVar_varAt_len 2
  omega

theorem eval_isStrictWellOrderOnAt_any {δ : Ordinal.{0}} {d : ℕ} {R A : Var}
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    {hws : WellScoped d (isStrictWellOrderOnAt R A) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isStrictWellOrderOnAt R A) hws A0 env ↔
      IsStrictWellOrderOn (EvalVar R hR A0 env).val (EvalVar A hA A0 env).val := by
  set Rv := EvalVar R hR A0 env
  set Av := EvalVar A hA A0 env
  unfold isStrictWellOrderOnAt at hws ⊢
  have w1 : WellScoped d _ = true := allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hR))
    (ws_exN (n := 2) (ws_c (ws_m (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_liftBy (n := 3) hA))
      (ws_c (ws_m (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_liftBy (n := 3) hA))
        (kpairAt_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega)))))))
  have w2 : WellScoped d _ = true := allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hA))
    (ws_n (hasPairAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega)) (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hR))))
  have w3 : WellScoped d _ = true := ws_allN (n := 3) (impF_wellScoped (ws_m (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hA))
    (impF_wellScoped (ws_m (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_liftBy (n := 3) hA))
      (impF_wellScoped (ws_m (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_liftBy (n := 3) hA))
        (impF_wellScoped (hasPairAt_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_liftBy (n := 3) hR))
          (impF_wellScoped (hasPairAt_wellScoped (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_liftBy (n := 3) hR))
            (hasPairAt_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_liftBy (n := 3) hR)))))))
  have w4 : WellScoped d _ = true := ws_allN (n := 2) (impF_wellScoped (ws_m (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_liftBy (n := 2) hA))
    (impF_wellScoped (ws_m (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hA))
      (impF_wellScoped (ws_n (eqSetAt_wellScoped (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))))
        (orF_wellScoped (hasPairAt_wellScoped (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hR))
          (hasPairAt_wellScoped (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_liftBy (n := 2) hR))))))
  have w5 : WellScoped d _ = true := allF_wellScoped (impF_wellScoped
    (allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)))
      (ws_m (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hA))))
    (impF_wellScoped (ws_q (ws_m (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega))))
      (ws_q (ws_c (ws_m (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)))
        (allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)))
          (ws_n (hasPairAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_liftBy (n := 3) hR)))))))))
  rw [eval_c_any w1 (ws_c w2 (ws_c w3 (ws_c w4 w5))) A0 env,
    eval_c_any w2 (ws_c w3 (ws_c w4 w5)) A0 env,
    eval_c_any w3 (ws_c w4 w5) A0 env,
    eval_c_any w4 w5 A0 env]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · -- Clause 1: R ⊆ A × A
    have mR := ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hR)
    have m1 := ws_m (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 3) hA)
    have m2 := ws_m (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 3) hA)
    have hk := kpairAt_wellScoped (d := d + 3) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
    rw [eval_allF_iff_any (impF_wellScoped mR (ws_exN (n := 2) (ws_c m1 (ws_c m2 hk)))) A0 env]
    constructor
    · intro hall p hp
      let pr : RankModel δ := ⟨p, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Rv.property hp⟩
      have s := (eval_impF_iff_any mR (ws_exN (n := 2) (ws_c m1 (ws_c m2 hk))) A0 _).mp (hall pr)
        ((eval_m_any (ws_varAt (by omega)) (liftVar_wellScoped hR) A0 _).mpr (by
          change p ∈ _; rw [evalVar_liftVar_eq hR]; exact hp))
      rcases (eval_exN2_any (ws_c m1 (ws_c m2 hk)) A0 _).mp s with ⟨ar, br, hbd⟩
      rcases (eval_c_any m1 (ws_c m2 hk) A0 _).mp hbd with ⟨ea, hbd⟩
      rcases (eval_c_any m2 hk A0 _).mp hbd with ⟨eb, ek⟩
      have haA := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) A0 _).mp ea
      rw [ev_v1, ev_l3 hA] at haA
      have hbA := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) A0 _).mp eb
      rw [ev_v0, ev_l3 hA] at hbA
      have hkp := (eval_kpairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp ek
      rw [ev_v2, ev_v1, ev_v0] at hkp
      exact ⟨ar.val, haA, br.val, hbA, hkp⟩
    · intro hall pr
      rw [eval_impF_iff_any mR (ws_exN (n := 2) (ws_c m1 (ws_c m2 hk))) A0 _]; intro hp
      have hp' := (eval_m_any (ws_varAt (by omega)) (liftVar_wellScoped hR) A0 _).mp hp
      change pr.val ∈ _ at hp'; rw [evalVar_liftVar_eq hR] at hp'
      rcases hall pr.val hp' with ⟨a, haA, b, hbA, hpeq⟩
      let ar : RankModel δ := ⟨a, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property haA⟩
      let br : RankModel δ := ⟨b, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property hbA⟩
      exact (eval_exN2_any (ws_c m1 (ws_c m2 hk)) A0 _).mpr ⟨ar, br,
        (eval_c_any m1 (ws_c m2 hk) A0 _).mpr ⟨
          (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) A0 _).mpr (by rw [ev_v1, ev_l3 hA]; exact haA),
          (eval_c_any m2 hk A0 _).mpr ⟨
            (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) A0 _).mpr (by rw [ev_v0, ev_l3 hA]; exact hbA),
            (eval_kpairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v2, ev_v1, ev_v0]; exact hpeq)⟩⟩⟩
  · -- Clause 2: irreflexive
    have mA := ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hA)
    have hn := ws_n (hasPairAt_wellScoped (d := d + 1) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hR))
    rw [eval_allF_iff_any (impF_wellScoped mA hn) A0 env]
    constructor
    · intro hall a haA
      let ar : RankModel δ := ⟨a, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property haA⟩
      have s := (eval_impF_iff_any mA hn A0 _).mp (hall ar)
        ((eval_m_any (ws_varAt (by omega)) (liftVar_wellScoped hA) A0 _).mpr (by change a ∈ _; rw [evalVar_liftVar_eq hA]; exact haA))
      intro hp
      apply (eval_n_any (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (liftVar_wellScoped hR)) A0 _).mp s
      exact (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (liftVar_wellScoped hR) A0 _).mpr
        (by rw [ev_v0, evalVar_liftVar_eq hR]; exact hp)
    · intro hall ar
      rw [eval_impF_iff_any mA hn A0 _]; intro haA
      have haA' := (eval_m_any (ws_varAt (by omega)) (liftVar_wellScoped hA) A0 _).mp haA
      change ar.val ∈ _ at haA'; rw [evalVar_liftVar_eq hA] at haA'
      exact (eval_n_any (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (liftVar_wellScoped hR)) A0 _).mpr fun hp =>
        hall ar.val haA' (by
          have := (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (liftVar_wellScoped hR) A0 _).mp hp
          rwa [ev_v0, evalVar_liftVar_eq hR] at this)
  · -- Clause 3: transitive
    have m2 := ws_m (d := d + 3) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hA)
    have m1 := ws_m (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 3) hA)
    have m0 := ws_m (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 3) hA)
    have p21 := hasPairAt_wellScoped (d := d + 3) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 3) hR)
    have p10 := hasPairAt_wellScoped (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 3) hR)
    have p20 := hasPairAt_wellScoped (d := d + 3) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 3) hR)
    rw [eval_allN3_any (impF_wellScoped m2 (impF_wellScoped m1 (impF_wellScoped m0 (impF_wellScoped p21 (impF_wellScoped p10 p20))))) A0 env]
    constructor
    · intro hall a ha b hb c hc hab hbc
      let ar : RankModel δ := ⟨a, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property ha⟩
      let br : RankModel δ := ⟨b, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property hb⟩
      let cr : RankModel δ := ⟨c, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property hc⟩
      have s := (eval_impF_iff_any m2 (impF_wellScoped m1 (impF_wellScoped m0 (impF_wellScoped p21 (impF_wellScoped p10 p20)))) A0 _).mp (hall ar br cr)
        ((eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) A0 _).mpr (by rw [ev_v2, ev_l3 hA]; exact ha))
      have s := (eval_impF_iff_any m1 (impF_wellScoped m0 (impF_wellScoped p21 (impF_wellScoped p10 p20))) A0 _).mp s
        ((eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) A0 _).mpr (by rw [ev_v1, ev_l3 hA]; exact hb))
      have s := (eval_impF_iff_any m0 (impF_wellScoped p21 (impF_wellScoped p10 p20)) A0 _).mp s
        ((eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) A0 _).mpr (by rw [ev_v0, ev_l3 hA]; exact hc))
      have s := (eval_impF_iff_any p21 (impF_wellScoped p10 p20) A0 _).mp s
        ((eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hR) A0 _).mpr (by rw [ev_v2, ev_v1, ev_l3 hR]; exact hab))
      have s := (eval_impF_iff_any p10 p20 A0 _).mp s
        ((eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hR) A0 _).mpr (by rw [ev_v1, ev_v0, ev_l3 hR]; exact hbc))
      have s' := (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hR) A0 _).mp s
      rwa [ev_v2, ev_v0, ev_l3 hR] at s'
    · intro hall ar br cr
      rw [eval_impF_iff_any m2 (impF_wellScoped m1 (impF_wellScoped m0 (impF_wellScoped p21 (impF_wellScoped p10 p20)))) A0 _]; intro ha
      rw [eval_impF_iff_any m1 (impF_wellScoped m0 (impF_wellScoped p21 (impF_wellScoped p10 p20))) A0 _]; intro hb
      rw [eval_impF_iff_any m0 (impF_wellScoped p21 (impF_wellScoped p10 p20)) A0 _]; intro hc
      rw [eval_impF_iff_any p21 (impF_wellScoped p10 p20) A0 _]; intro hab
      rw [eval_impF_iff_any p10 p20 A0 _]; intro hbc
      have ha' := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) A0 _).mp ha; rw [ev_v2, ev_l3 hA] at ha'
      have hb' := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) A0 _).mp hb; rw [ev_v1, ev_l3 hA] at hb'
      have hc' := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) A0 _).mp hc; rw [ev_v0, ev_l3 hA] at hc'
      have hab' := (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hR) A0 _).mp hab; rw [ev_v2, ev_v1, ev_l3 hR] at hab'
      have hbc' := (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hR) A0 _).mp hbc; rw [ev_v1, ev_v0, ev_l3 hR] at hbc'
      exact (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hR) A0 _).mpr
        (by rw [ev_v2, ev_v0, ev_l3 hR]; exact hall ar.val ha' br.val hb' cr.val hc' hab' hbc')
  · -- Clause 4: trichotomous
    have m1 := ws_m (d := d + 2) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 2) hA)
    have m0 := ws_m (d := d + 2) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 2) hA)
    have hneq := ws_n (eqSetAt_wellScoped (d := d + 2) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)))
    have p10 := hasPairAt_wellScoped (d := d + 2) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 2) hR)
    have p01 := hasPairAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 2) hR)
    rw [eval_allN2_any (impF_wellScoped m1 (impF_wellScoped m0 (impF_wellScoped hneq (orF_wellScoped p10 p01)))) A0 env]
    constructor
    · intro hall a ha b hb hne
      let ar : RankModel δ := ⟨a, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property ha⟩
      let br : RankModel δ := ⟨b, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Av.property hb⟩
      have s := (eval_impF_iff_any m1 (impF_wellScoped m0 (impF_wellScoped hneq (orF_wellScoped p10 p01))) A0 _).mp (hall ar br)
        ((eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hA) A0 _).mpr (by rw [ev_v1, ev_l2 hA]; exact ha))
      have s := (eval_impF_iff_any m0 (impF_wellScoped hneq (orF_wellScoped p10 p01)) A0 _).mp s
        ((eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hA) A0 _).mpr (by rw [ev_v0, ev_l2 hA]; exact hb))
      have s := (eval_impF_iff_any hneq (orF_wellScoped p10 p01) A0 _).mp s
        ((eval_n_any (eqSetAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))) A0 _).mpr (fun heq =>
          hne (by have := (eval_eqSetAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp heq; rwa [ev_v1, ev_v0] at this)))
      rcases (eval_orF_iff_any p10 p01 A0 _).mp s with hab | hba
      · left; have := (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hR) A0 _).mp hab
        rwa [ev_v1, ev_v0, ev_l2 hR] at this
      · right; have := (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hR) A0 _).mp hba
        rwa [ev_v0, ev_v1, ev_l2 hR] at this
    · intro hall ar br
      rw [eval_impF_iff_any m1 (impF_wellScoped m0 (impF_wellScoped hneq (orF_wellScoped p10 p01))) A0 _]; intro ha
      rw [eval_impF_iff_any m0 (impF_wellScoped hneq (orF_wellScoped p10 p01)) A0 _]; intro hb
      rw [eval_impF_iff_any hneq (orF_wellScoped p10 p01) A0 _]; intro hne
      have ha' := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hA) A0 _).mp ha; rw [ev_v1, ev_l2 hA] at ha'
      have hb' := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hA) A0 _).mp hb; rw [ev_v0, ev_l2 hA] at hb'
      have hne' : ar.val ≠ br.val := fun heq =>
        (eval_n_any (eqSetAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))) A0 _).mp hne
          ((eval_eqSetAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v1, ev_v0]; exact heq))
      rw [eval_orF_iff_any p10 p01 A0 _]
      rcases hall ar.val ha' br.val hb' hne' with hab | hba
      · left; exact (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hR) A0 _).mpr (by rw [ev_v1, ev_v0, ev_l2 hR]; exact hab)
      · right; exact (eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hR) A0 _).mpr (by rw [ev_v0, ev_v1, ev_l2 hR]; exact hba)
  · -- Clause 5: well-founded (every nonempty subset S ⊆ A has an R-minimal element)
    have hm_zS := ws_m (d := d + 2) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega))
    have hm_zA := ws_m (d := d + 2) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 2) hA)
    have hm_bS := ws_m (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega))
    have hn_p := ws_n (hasPairAt_wellScoped (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 3) hR))
    have wsub := allF_wellScoped (impF_wellScoped hm_zS hm_zA)
    have wne := ws_q hm_zS
    have wmin := ws_q (ws_c hm_zS (allF_wellScoped (impF_wellScoped hm_bS hn_p)))
    rw [eval_allF_iff_any (impF_wellScoped wsub (impF_wellScoped wne wmin)) A0 env]
    constructor
    · intro hall S hSA hSne
      have hSV : S ∈ ZFSet.vonNeumann δ := by
        have hSr : S.rank ≤ Av.val.rank := by
          rw [ZFSet.rank_le_iff]; intro z hz; exact ZFSet.rank_lt_of_mem (hSA hz)
        exact ZFSet.mem_vonNeumann.mpr (lt_of_le_of_lt hSr (ZFSet.mem_vonNeumann.mp Av.property))
      let Sr : RankModel δ := ⟨S, hSV⟩
      have s := (eval_impF_iff_any wsub (impF_wellScoped wne wmin) A0 (pushEnv Sr env)).mp (hall Sr)
        ((eval_allF_iff_any (impF_wellScoped hm_zS hm_zA) A0 (pushEnv Sr env)).mpr fun zr =>
          (eval_impF_iff_any hm_zS hm_zA A0 (pushEnv zr (pushEnv Sr env))).mpr fun hzm =>
            (eval_m_any (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hA) A0 (pushEnv zr (pushEnv Sr env))).mpr (by
              have := (eval_m_any (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)) A0 (pushEnv zr (pushEnv Sr env))).mp hzm
              change zr.val ∈ _ at this; rw [ev_v1] at this
              change zr.val ∈ _; rw [ev_l2 hA]; exact hSA this))
      rcases hSne with ⟨a0, ha0⟩
      let a0r : RankModel δ := ⟨a0, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hSV ha0⟩
      have s := (eval_impF_iff_any wne wmin A0 (pushEnv Sr env)).mp s
        ((eval_q_any hm_zS A0 (pushEnv Sr env)).mpr ⟨a0r, (eval_m_any (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)) A0 _).mpr
          (by change a0 ∈ _; rw [ev_v1]; exact ha0)⟩)
      rcases (eval_q_any (ws_c hm_zS (allF_wellScoped (impF_wellScoped hm_bS hn_p))) A0 (pushEnv Sr env)).mp s with ⟨ar, hbd⟩
      rcases (eval_c_any hm_zS (allF_wellScoped (impF_wellScoped hm_bS hn_p)) A0 _).mp hbd with ⟨haS, hm⟩
      have haS' := (eval_m_any (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)) A0 _).mp haS
      change ar.val ∈ _ at haS'; rw [ev_v1] at haS'
      refine ⟨ar.val, haS', fun b hbS hpair => ?_⟩
      let br : RankModel δ := ⟨b, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hSV hbS⟩
      have hnot := (eval_impF_iff_any hm_bS hn_p A0 _).mp ((eval_allF_iff_any (impF_wellScoped hm_bS hn_p) A0 _).mp hm br)
        ((eval_m_any (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)) A0 _).mpr (by change b ∈ _; rw [ev_v2]; exact hbS))
      exact (eval_n_any (hasPairAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_liftBy (n := 3) hR)) A0 _).mp hnot
        ((eval_hasPairAt_any (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_liftBy (n := 3) hR) A0 _).mpr
          (by rw [ev_v0, ev_v1, ev_l3 hR]; exact hpair))
    · intro hall Sr
      rw [eval_impF_iff_any wsub (impF_wellScoped wne wmin) A0 (pushEnv Sr env)]; intro hsub
      rw [eval_impF_iff_any wne wmin A0 (pushEnv Sr env)]; intro hne
      have hSA : Sr.val ⊆ Av.val := by
        intro z hz
        let zr : RankModel δ := ⟨z, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Sr.property hz⟩
        have hm := (eval_impF_iff_any hm_zS hm_zA A0 _).mp ((eval_allF_iff_any (impF_wellScoped hm_zS hm_zA) A0 _).mp hsub zr)
          ((eval_m_any (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)) A0 _).mpr (by change z ∈ _; rw [ev_v1]; exact hz))
        have := (eval_m_any (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hA) A0 _).mp hm
        change z ∈ _ at this; rwa [ev_l2 hA] at this
      have hSne : ∃ a, a ∈ Sr.val := by
        rcases (eval_q_any hm_zS A0 (pushEnv Sr env)).mp hne with ⟨a0r, ha0⟩
        have := (eval_m_any (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)) A0 _).mp ha0
        change a0r.val ∈ _ at this; rw [ev_v1] at this; exact ⟨a0r.val, this⟩
      rcases hall Sr.val hSA hSne with ⟨a, haS, hmin⟩
      let ar : RankModel δ := ⟨a, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Sr.property haS⟩
      refine (eval_q_any (ws_c hm_zS (allF_wellScoped (impF_wellScoped hm_bS hn_p))) A0 (pushEnv Sr env)).mpr ⟨ar,
        (eval_c_any hm_zS (allF_wellScoped (impF_wellScoped hm_bS hn_p)) A0 _).mpr ⟨
        (eval_m_any (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega)) A0 _).mpr (by change a ∈ _; rw [ev_v1]; exact haS),
        (eval_allF_iff_any (impF_wellScoped hm_bS hn_p) A0 _).mpr fun br =>
          (eval_impF_iff_any hm_bS hn_p A0 _).mpr fun hbS => by
            have hbS' := (eval_m_any (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega)) A0 _).mp hbS
            change br.val ∈ _ at hbS'; rw [ev_v2] at hbS'
            exact (eval_n_any (hasPairAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_liftBy (n := 3) hR)) A0 _).mpr fun hp =>
              hmin br.val hbS' (by
                have := (eval_hasPairAt_any (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_liftBy (n := 3) hR) A0 _).mp hp
                rwa [ev_v0, ev_v1, ev_l3 hR] at this)⟩⟩

/-! ## Section 6: Component 5 — Coherent Well-Order Selector (`isThetaOfWOAt`) -/

/-- Canonical set-theoretic graph of `thetaOfWellOrder h R α` on `gardenU h α`. -/
noncomputable def thetaOfWOGraph (h : ∃ κ : Ordinal.{0}, TI κ) (R : ZFSet.{0})
    (α : Ordinal.{0}) : ZFSet.{0} :=
  graphOfFn (gardenU h α) (gardenU h α) (thetaOfWellOrder h R α)

theorem thetaOfWOGraph_mem_ambient (h : ∃ κ : Ordinal.{0}, TI κ) {δ : Ordinal.{0}}
    (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {α : Ordinal.{0}} (hα : α < eps0) (R : ZFSet.{0}) :
    thetaOfWOGraph h R α ∈ ZFSet.vonNeumann δ :=
  thetaGraph_mem_ambient hδlim hKδ hα (thetaOfWellOrder h R α)

/-- Pure-`{∈}` characterization of `graphOfFn U U (fun _ => ∅)`. -/
def isZeroFnGraphAt (U zFn : Var) : Formula :=
  .c (funcGraphAt zFn U)
    (allN 2 (impF (.m (varAt 1) (liftBy 2 U))
      (impF (graphMapsAt (liftBy 2 zFn) (varAt 1) (varAt 0))
        (zeroAt (varAt 0)))))

theorem isZeroFnGraphAt_wellScoped {d : ℕ} {U zFn : Var}
    (hU : WellScopedVar d U = true) (hz : WellScopedVar d zFn = true) :
    WellScoped d (isZeroFnGraphAt U zFn) = true :=
  ws_c (funcGraphAt_wellScoped hz hU)
    (ws_allN (n := 2) (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 2) hU))
      (impF_wellScoped (graphMapsAt_wellScoped (ws_liftBy (n := 2) hz) (ws_varAt (by omega)) (ws_varAt (by omega)))
        (zeroAt_wellScoped (ws_varAt (by omega))))))

theorem isZeroFnGraphAt_len_le {d : ℕ} {U zFn : Var}
    (hU : WellScopedVar d U = true) (hz : WellScopedVar d zFn = true) :
    (isZeroFnGraphAt U zFn).len ≤ 850 + 20 * d := by
  unfold isZeroFnGraphAt
  simp only [formula_len_c, allN_len, impF_len, formula_len_m]
  have h1 := funcGraphAt_len_le hz hU
  have h2 := graphMapsAt_len_le (d := d + 2) (ws_liftBy (n := 2) hz) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h3 := zeroAt_len_le (d := d + 2) (ws_varAt (k := 0) (by omega))
  have eU := encodeVar_liftBy_of_ws 2 hU
  have ev1 := encodeVar_varAt_len 1
  omega

theorem eval_isZeroFnGraphAt_any {δ : Ordinal.{0}} {d : ℕ} {U zFn : Var}
    (hU : WellScopedVar d U = true) (hz : WellScopedVar d zFn = true)
    {hws : WellScoped d (isZeroFnGraphAt U zFn) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (h0 : (∅ : ZFSet.{0}) ∈ (EvalVar U hU A0 env).val) :
    Eval rankMem (isZeroFnGraphAt U zFn) hws A0 env ↔
      (EvalVar zFn hz A0 env).val =
        graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val (fun _ => ∅) := by
  set Uv := EvalVar U hU A0 env
  set zv := EvalVar zFn hz A0 env
  have hzmap : ∀ vx ∈ Uv.val, (∅ : ZFSet.{0}) ∈ Uv.val := fun _ _ => h0
  unfold isZeroFnGraphAt at hws ⊢
  have wfg := funcGraphAt_wellScoped hz hU
  have wm := ws_m (d := d + 2) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 2) hU)
  have wg := graphMapsAt_wellScoped (d := d + 2) (ws_liftBy (n := 2) hz) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have w0 := zeroAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
  rw [eval_c_any wfg (ws_allN (n := 2) (impF_wellScoped wm (impF_wellScoped wg w0))) A0 env]
  constructor
  · rintro ⟨hfg, hall⟩
    have hFG := (eval_funcGraphAt_rankMem_iff_any hz hU A0 env).mp hfg
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      rcases hFG.1 p hp with ⟨a, b, haU, hkp⟩
      have hpeq : p = ZFSet.pair a b := isKuratowskiPair_iff.mp hkp
      let ar : RankModel δ := ⟨a, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Uv.property haU⟩
      let br : RankModel δ := ⟨b, mem_ambient_pair_right' zv.property (graphMaps_iff_pair_mem.mp ⟨p, hp, hkp⟩)⟩
      have s := (eval_impF_iff_any wm (impF_wellScoped wg w0) A0 _).mp
        ((eval_allN2_any (impF_wellScoped wm (impF_wellScoped wg w0)) A0 env).mp hall ar br)
        ((eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hU) A0 _).mpr (by rw [ev_v1, ev_l2 hU]; exact haU))
      have s := (eval_impF_iff_any wg w0 A0 _).mp s
        ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hz) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
          (by rw [ev_l2 hz, ev_v1, ev_v0]; exact ⟨p, hp, hkp⟩))
      have hb0 := (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mp s; rw [ev_v0] at hb0
      rw [hpeq, show b = ∅ from hb0]
      exact (mem_graphOfFn_iff hzmap).mpr ⟨a, haU, rfl⟩
    · intro hp
      rcases (mem_graphOfFn_iff hzmap).mp hp with ⟨a, haU, rfl⟩
      rcases hFG.2 a haU with ⟨b, hgm, _⟩
      let ar : RankModel δ := ⟨a, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Uv.property haU⟩
      let br : RankModel δ := ⟨b, mem_ambient_pair_right' zv.property (graphMaps_iff_pair_mem.mp hgm)⟩
      have s := (eval_impF_iff_any wm (impF_wellScoped wg w0) A0 _).mp
        ((eval_allN2_any (impF_wellScoped wm (impF_wellScoped wg w0)) A0 env).mp hall ar br)
        ((eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hU) A0 _).mpr (by rw [ev_v1, ev_l2 hU]; exact haU))
      have s := (eval_impF_iff_any wg w0 A0 _).mp s
        ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hz) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
          (by rw [ev_l2 hz, ev_v1, ev_v0]; exact hgm))
      have hb0 := (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mp s; rw [ev_v0] at hb0
      rw [← hb0]; exact graphMaps_iff_pair_mem.mp hgm
  · intro heq
    refine ⟨(eval_funcGraphAt_rankMem_iff_any hz hU A0 env).mpr (by rw [heq]; exact isFuncGraph_graphOfFn hzmap), ?_⟩
    rw [eval_allN2_any (impF_wellScoped wm (impF_wellScoped wg w0)) A0 env]
    intro ar br
    rw [eval_impF_iff_any wm (impF_wellScoped wg w0) A0 _]; intro _
    rw [eval_impF_iff_any wg w0 A0 _]; intro hgm
    have hgm' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hz) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hgm
    rw [ev_l2 hz, ev_v1, ev_v0, heq] at hgm'
    exact (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mpr (by rw [ev_v0]; exact ((graphMaps_graphOfFn_iff hzmap).mp hgm').2)

/-- Pure-`{∈}` recognizer for `W = { x ∈ U | OrigEvalWith U uFnFn (fun _ => ∅) P (fun _ => x) }`. -/
def isWitnessSetAt (U uFn zFn pc W : Var) : Formula :=
  allF (.c (impF (.m (varAt 0) (liftVar W)) (.m (varAt 0) (liftVar U)))
    (impF (.m (varAt 0) (liftVar U))
      (allF (impF (isTotEnvConstAt (liftBy 2 U) (varAt 1) (varAt 0))
        (.c (impF (.m (varAt 1) (liftBy 2 W))
              (origSatAt (liftBy 2 U) (liftBy 2 uFn) (liftBy 2 zFn) (liftBy 2 pc) (varAt 0)))
          (impF (origSatAt (liftBy 2 U) (liftBy 2 uFn) (liftBy 2 zFn) (liftBy 2 pc) (varAt 0))
              (.m (varAt 1) (liftBy 2 W))))))))

theorem isWitnessSetAt_wellScoped {d : ℕ} {U uFn zFn pc W : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (hz : WellScopedVar d zFn = true) (hpc : WellScopedVar d pc = true)
    (hW : WellScopedVar d W = true) :
    WellScoped d (isWitnessSetAt U uFn zFn pc W) = true :=
  allF_wellScoped (ws_c
    (impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hW)) (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hU)))
    (impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hU))
      (allF_wellScoped (impF_wellScoped
        (isTotEnvConstAt_wellScoped (ws_liftBy (n := 2) hU) (ws_varAt (by omega)) (ws_varAt (by omega)))
        (ws_c
          (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 2) hW))
            (origSatAt_wellScoped (ws_liftBy (n := 2) hU) (ws_liftBy (n := 2) hu) (ws_liftBy (n := 2) hz) (ws_liftBy (n := 2) hpc) (ws_varAt (by omega))))
          (impF_wellScoped
            (origSatAt_wellScoped (ws_liftBy (n := 2) hU) (ws_liftBy (n := 2) hu) (ws_liftBy (n := 2) hz) (ws_liftBy (n := 2) hpc) (ws_varAt (by omega)))
            (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 2) hW))))))))

theorem isWitnessSetAt_len_le {d : ℕ} {U uFn zFn pc W : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (hz : WellScopedVar d zFn = true) (hpc : WellScopedVar d pc = true)
    (hW : WellScopedVar d W = true) :
    (isWitnessSetAt U uFn zFn pc W).len ≤ 1250000 + 31000 * d := by
  unfold isWitnessSetAt
  simp only [allF_len, formula_len_c, impF_len, formula_len_m]
  have h1 := isTotEnvConstAt_len_le (d := d + 2) (ws_liftBy (n := 2) hU) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h2 := origSatAt_len_le (d := d + 2) (ws_liftBy (n := 2) hU) (ws_liftBy (n := 2) hu) (ws_liftBy (n := 2) hz) (ws_liftBy (n := 2) hpc) (ws_varAt (k := 0) (by omega))
  have eW1 := encodeVar_liftVar_of_ws hW
  have eU1 := encodeVar_liftVar_of_ws hU
  have eW2 := encodeVar_liftBy_of_ws 2 hW
  have ev0 := encodeVar_varAt_len 0
  have ev1 := encodeVar_varAt_len 1
  omega

theorem eval_isWitnessSetAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {U uFn zFn pc W : Var}
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (hz : WellScopedVar d zFn = true) (hpc : WellScopedVar d pc = true)
    (hW : WellScopedVar d W = true)
    {hws : WellScoped d (isWitnessSetAt U uFn zFn pc W) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hU_lt : max Ordinal.omega0 (EvalVar U hU A0 env).val.rank < δ)
    (h0 : (∅ : ZFSet.{0}) ∈ (EvalVar U hU A0 env).val)
    {uFnFn : ZFSet.{0} → ZFSet.{0}}
    (huCl : ∀ vx ∈ (EvalVar U hU A0 env).val, uFnFn vx ∈ (EvalVar U hU A0 env).val)
    (huEq : (EvalVar uFn hu A0 env).val = graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val uFnFn)
    (hzEq : (EvalVar zFn hz A0 env).val = graphOfFn (EvalVar U hU A0 env).val (EvalVar U hU A0 env).val (fun _ => ∅))
    (P : OrigFormula) (hpcEq : (EvalVar pc hpc A0 env).val = vnNat.{0} (origFormulaCode P)) :
    Eval rankMem (isWitnessSetAt U uFn zFn pc W) hws A0 env ↔
      (EvalVar W hW A0 env).val =
        ZFSet.sep (fun vx => OrigEvalWith (EvalVar U hU A0 env).val uFnFn (fun _ => ∅) P (fun _ => vx))
          (EvalVar U hU A0 env).val := by
  set Uv := EvalVar U hU A0 env
  set Wv := EvalVar W hW A0 env
  have hzCl : ∀ vx ∈ Uv.val, (fun _ : ZFSet.{0} => (∅ : ZFSet.{0})) vx ∈ Uv.val := fun _ _ => h0
  unfold isWitnessSetAt at hws ⊢
  have w1 := impF_wellScoped (ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hW))
    (ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hU))
  have wmU := ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hU)
  have wc := isTotEnvConstAt_wellScoped (d := d + 2) (ws_liftBy (n := 2) hU) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have wmW := ws_m (d := d + 2) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 2) hW)
  have ws := origSatAt_wellScoped (d := d + 2) (ws_liftBy (n := 2) hU) (ws_liftBy (n := 2) hu) (ws_liftBy (n := 2) hz) (ws_liftBy (n := 2) hpc) (ws_varAt (k := 0) (by omega))
  have w2 := impF_wellScoped wmU (allF_wellScoped (impF_wellScoped wc (ws_c (impF_wellScoped wmW ws) (impF_wellScoped ws wmW))))
  rw [eval_allF_iff_any (ws_c w1 w2) A0 env]
  constructor
  · intro hall
    apply ZFSet.ext
    intro vx
    rw [ZFSet.mem_sep]
    constructor
    · intro hxW
      let xr : RankModel δ := ⟨vx, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Wv.property hxW⟩
      rcases (eval_c_any w1 w2 A0 (pushEnv xr env)).mp (hall xr) with ⟨s1, s2⟩
      have hxU : vx ∈ Uv.val := by
        have hmW := ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hW)
        have := (eval_impF_iff_any hmW wmU A0 _).mp s1 ((eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW) A0 _).mpr
          (by change vx ∈ _; rw [evalVar_liftVar_eq hW]; exact hxW))
        have := (eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hU) A0 _).mp this
        change vx ∈ _ at this; rwa [evalVar_liftVar_eq hU] at this
      let ρr : RankModel δ := ⟨totEnvGraph Uv.val (fun _ => vx),
        totEnvGraph_mem_ambient hδlim hU_lt (le_max_left _ _) (le_max_right _ _) (fun _ => hxU)⟩
      have hbody := (eval_impF_iff_any wc (ws_c (impF_wellScoped wmW ws) (impF_wellScoped ws wmW)) A0 _).mp
        ((eval_allF_iff_any (impF_wellScoped wc (ws_c (impF_wellScoped wmW ws) (impF_wellScoped ws wmW))) A0 _).mp
          ((eval_impF_iff_any wmU (allF_wellScoped (impF_wellScoped wc (ws_c (impF_wellScoped wmW ws) (impF_wellScoped ws wmW)))) A0 _).mp s2
            ((eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hU) A0 _).mpr
              (by change vx ∈ _; rw [evalVar_liftVar_eq hU]; exact hxU))) ρr)
        ((eval_isTotEnvConstAt_any hωδ (ws_liftBy (n := 2) hU) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega)) A0 _).mpr
          (by rw [ev_l2 hU, ev_v1, ev_v0]; exact ⟨hxU, rfl⟩))
      have hsat := (eval_impF_iff_any wmW ws A0 _).mp ((eval_c_any (impF_wellScoped wmW ws) (impF_wellScoped ws wmW) A0 _).mp hbody).1
        ((eval_m_any (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_liftBy (n := 2) hW) A0 _).mpr (by rw [ev_v1, ev_l2 hW]; exact hxW))
      have hev := (eval_origSatAt_any hδlim hωδ (ws_liftBy (n := 2) hU) (ws_liftBy (n := 2) hu) (ws_liftBy (n := 2) hz) (ws_liftBy (n := 2) hpc) (ws_varAt (d := d + 2) (k := 0) (by omega)) A0 _
        (by rw [ev_l2 hU]; exact hU_lt) (by rw [ev_l2 hU]; exact h0)
        (by rw [ev_l2 hU]; exact huCl) (by rw [ev_l2 hU]; exact hzCl)
        (by rw [ev_l2 hu, ev_l2 hU]; exact huEq) (by rw [ev_l2 hz, ev_l2 hU]; exact hzEq)
        P (fun _ => vx) (by rw [ev_l2 hU]; exact fun _ => hxU)
        (by rw [ev_l2 hpc]; exact hpcEq) (by rw [ev_v0, ev_l2 hU])).mp hsat
      rw [ev_l2 hU] at hev
      exact ⟨hxU, hev⟩
    · rintro ⟨hxU, hev⟩
      let xr : RankModel δ := ⟨vx, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Uv.property hxU⟩
      let ρr : RankModel δ := ⟨totEnvGraph Uv.val (fun _ => vx),
        totEnvGraph_mem_ambient hδlim hU_lt (le_max_left _ _) (le_max_right _ _) (fun _ => hxU)⟩
      have s2 := ((eval_c_any w1 w2 A0 (pushEnv xr env)).mp (hall xr)).2
      have hbody := (eval_impF_iff_any wc (ws_c (impF_wellScoped wmW ws) (impF_wellScoped ws wmW)) A0 _).mp
        ((eval_allF_iff_any (impF_wellScoped wc (ws_c (impF_wellScoped wmW ws) (impF_wellScoped ws wmW))) A0 _).mp
          ((eval_impF_iff_any wmU (allF_wellScoped (impF_wellScoped wc (ws_c (impF_wellScoped wmW ws) (impF_wellScoped ws wmW)))) A0 _).mp s2
            ((eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hU) A0 _).mpr
              (by change vx ∈ _; rw [evalVar_liftVar_eq hU]; exact hxU))) ρr)
        ((eval_isTotEnvConstAt_any hωδ (ws_liftBy (n := 2) hU) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega)) A0 _).mpr
          (by rw [ev_l2 hU, ev_v1, ev_v0]; exact ⟨hxU, rfl⟩))
      have hsat := (eval_origSatAt_any hδlim hωδ (ws_liftBy (n := 2) hU) (ws_liftBy (n := 2) hu) (ws_liftBy (n := 2) hz) (ws_liftBy (n := 2) hpc) (ws_varAt (d := d + 2) (k := 0) (by omega)) (hws := ws) A0 (pushEnv ρr (pushEnv xr env))
        (by rw [ev_l2 hU]; exact hU_lt) (by rw [ev_l2 hU]; exact h0)
        (by rw [ev_l2 hU]; exact huCl) (by rw [ev_l2 hU]; exact hzCl)
        (by rw [ev_l2 hu, ev_l2 hU]; exact huEq) (by rw [ev_l2 hz, ev_l2 hU]; exact hzEq)
        P (fun _ => vx) (by rw [ev_l2 hU]; exact fun _ => hxU)
        (by rw [ev_l2 hpc]; exact hpcEq) (by rw [ev_v0, ev_l2 hU])).mpr (by rw [ev_l2 hU]; exact hev)
      have hxW := (eval_impF_iff_any ws wmW A0 _).mp ((eval_c_any (impF_wellScoped wmW ws) (impF_wellScoped ws wmW) A0 _).mp hbody).2 hsat
      have := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 2) hW) A0 _).mp hxW
      rwa [ev_v1, ev_l2 hW] at this
  · intro hWeq xr
    rw [eval_c_any w1 w2 A0 _]
    refine ⟨?_, ?_⟩
    · rw [eval_impF_iff_any (ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hW)) wmU A0 _]; intro hxW
      have hxW' := (eval_m_any (ws_varAt (by omega)) (liftVar_wellScoped hW) A0 _).mp hxW
      change xr.val ∈ _ at hxW'; rw [evalVar_liftVar_eq hW, hWeq, ZFSet.mem_sep] at hxW'
      exact (eval_m_any (ws_varAt (by omega)) (liftVar_wellScoped hU) A0 _).mpr
        (by change xr.val ∈ _; rw [evalVar_liftVar_eq hU]; exact hxW'.1)
    · rw [eval_impF_iff_any wmU (allF_wellScoped (impF_wellScoped wc (ws_c (impF_wellScoped wmW ws) (impF_wellScoped ws wmW)))) A0 _]; intro hxU
      have hxU' := (eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hU) A0 _).mp hxU
      change xr.val ∈ _ at hxU'; rw [evalVar_liftVar_eq hU] at hxU'
      rw [eval_allF_iff_any (impF_wellScoped wc (ws_c (impF_wellScoped wmW ws) (impF_wellScoped ws wmW))) A0 _]; intro ρr
      rw [eval_impF_iff_any wc (ws_c (impF_wellScoped wmW ws) (impF_wellScoped ws wmW)) A0 _]; intro hc
      have ⟨_, hρeq⟩ := (eval_isTotEnvConstAt_any hωδ (ws_liftBy (n := 2) hU) (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega)) A0 _).mp hc
      rw [ev_l2 hU, ev_v1, ev_v0] at hρeq
      refine (eval_c_any (impF_wellScoped wmW ws) (impF_wellScoped ws wmW) A0 _).mpr ⟨?_, ?_⟩
      · rw [eval_impF_iff_any wmW ws A0 _]; intro hxW
        have hxW' := (eval_m_any (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_liftBy (n := 2) hW) A0 _).mp hxW
        rw [ev_v1, ev_l2 hW] at hxW'
        change xr.val ∈ Wv.val at hxW'; rw [hWeq, ZFSet.mem_sep] at hxW'
        exact (eval_origSatAt_any hδlim hωδ (ws_liftBy (n := 2) hU) (ws_liftBy (n := 2) hu) (ws_liftBy (n := 2) hz) (ws_liftBy (n := 2) hpc) (ws_varAt (d := d + 2) (k := 0) (by omega)) (hws := ws) A0 (pushEnv ρr (pushEnv xr env))
          (by rw [ev_l2 hU]; exact hU_lt) (by rw [ev_l2 hU]; exact h0)
          (by rw [ev_l2 hU]; exact huCl) (by rw [ev_l2 hU]; exact hzCl)
          (by rw [ev_l2 hu, ev_l2 hU]; exact huEq) (by rw [ev_l2 hz, ev_l2 hU]; exact hzEq)
          P (fun _ => xr.val) (by rw [ev_l2 hU]; exact fun _ => hxU')
          (by rw [ev_l2 hpc]; exact hpcEq) (by rw [ev_v0, ev_l2 hU]; exact hρeq)).mpr (by rw [ev_l2 hU]; exact hxW'.2)
      · rw [eval_impF_iff_any ws wmW A0 _]; intro hsat
        have hev := (eval_origSatAt_any hδlim hωδ (ws_liftBy (n := 2) hU) (ws_liftBy (n := 2) hu) (ws_liftBy (n := 2) hz) (ws_liftBy (n := 2) hpc) (ws_varAt (d := d + 2) (k := 0) (by omega)) (hws := ws) A0 (pushEnv ρr (pushEnv xr env))
          (by rw [ev_l2 hU]; exact hU_lt) (by rw [ev_l2 hU]; exact h0)
          (by rw [ev_l2 hU]; exact huCl) (by rw [ev_l2 hU]; exact hzCl)
          (by rw [ev_l2 hu, ev_l2 hU]; exact huEq) (by rw [ev_l2 hz, ev_l2 hU]; exact hzEq)
          P (fun _ => xr.val) (by rw [ev_l2 hU]; exact fun _ => hxU')
          (by rw [ev_l2 hpc]; exact hpcEq) (by rw [ev_v0, ev_l2 hU]; exact hρeq)).mp hsat
        rw [ev_l2 hU] at hev
        exact (eval_m_any (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_liftBy (n := 2) hW) A0 _).mpr
          (by rw [ev_v1, ev_l2 hW]; change xr.val ∈ Wv.val; rw [hWeq, ZFSet.mem_sep]; exact ⟨hxU', hev⟩)

/-- Pure-`{∈}` recognizer for `vy = minByWellOrder R W`. -/
def isMinByWOAt (R W vy : Var) : Formula :=
  .c (impF (.q (.m (varAt 0) (liftVar W)))
        (.c (.m vy W)
          (allF (impF (.m (varAt 0) (liftVar W))
            (.n (hasPairAt (varAt 0) (liftVar vy) (liftVar R)))))))
    (impF (.n (.q (.m (varAt 0) (liftVar W))))
      (zeroAt vy))

theorem isMinByWOAt_wellScoped {d : ℕ} {R W vy : Var}
    (hR : WellScopedVar d R = true) (hW : WellScopedVar d W = true)
    (hy : WellScopedVar d vy = true) :
    WellScoped d (isMinByWOAt R W vy) = true :=
  ws_c (impF_wellScoped (ws_q (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hW)))
      (ws_c (ws_m hy hW)
        (allF_wellScoped (impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hW))
          (ws_n (hasPairAt_wellScoped (ws_varAt (by omega)) (liftVar_wellScoped hy) (liftVar_wellScoped hR)))))))
    (impF_wellScoped (ws_n (ws_q (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hW))))
      (zeroAt_wellScoped hy))

theorem isMinByWOAt_len_le {d : ℕ} {R W vy : Var}
    (hR : WellScopedVar d R = true) (hW : WellScopedVar d W = true)
    (hy : WellScopedVar d vy = true) :
    (isMinByWOAt R W vy).len ≤ 300 + 20 * d := by
  unfold isMinByWOAt
  simp only [formula_len_c, impF_len, formula_len_q, formula_len_m, allF_len, formula_len_n]
  have h1 := hasPairAt_len_le (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hy) (liftVar_wellScoped hR)
  have h2 := zeroAt_len_le hy
  have eW := encodeVar_liftVar_of_ws hW
  have eW0 := encodeVar_len_of_ws hW
  have ey := encodeVar_len_of_ws hy
  have ev0 := encodeVar_varAt_len 0
  omega

theorem eval_isMinByWOAt_any {δ : Ordinal.{0}} {d : ℕ} {R W vy : Var}
    (hR : WellScopedVar d R = true) (hW : WellScopedVar d W = true)
    (hy : WellScopedVar d vy = true)
    {hws : WellScoped d (isMinByWOAt R W vy) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    {Aset : ZFSet.{0}} (hWO : IsStrictWellOrderOn (EvalVar R hR A0 env).val Aset)
    (hWA : (EvalVar W hW A0 env).val ⊆ Aset) :
    Eval rankMem (isMinByWOAt R W vy) hws A0 env ↔
      (EvalVar vy hy A0 env).val = minByWellOrder (EvalVar R hR A0 env).val (EvalVar W hW A0 env).val := by
  set Rv := EvalVar R hR A0 env
  set Wv := EvalVar W hW A0 env
  set yv := EvalVar vy hy A0 env
  unfold isMinByWOAt at hws ⊢
  have wne := ws_q (ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hW))
  have wmin := ws_c (ws_m hy hW)
    (allF_wellScoped (impF_wellScoped (ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hW))
      (ws_n (hasPairAt_wellScoped (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hy) (liftVar_wellScoped hR)))))
  rw [eval_c_any (impF_wellScoped wne wmin) (impF_wellScoped (ws_n wne) (zeroAt_wellScoped hy)) A0 env]
  constructor
  · rintro ⟨s1, s2⟩
    by_cases hWne : ∃ a, a ∈ Wv.val
    · rcases hWne with ⟨a0, ha0⟩
      let a0r : RankModel δ := ⟨a0, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Wv.property ha0⟩
      have hm := (eval_impF_iff_any wne wmin A0 env).mp s1
        ((eval_q_any (ws_m (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW)) A0 env).mpr ⟨a0r,
          (eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW) A0 _).mpr
            (by change a0 ∈ _; rw [evalVar_liftVar_eq hW]; exact ha0)⟩)
      have hmWb := ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hW)
      have hnb := ws_n (hasPairAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hy) (liftVar_wellScoped hR))
      rcases (eval_c_any (ws_m hy hW) (allF_wellScoped (impF_wellScoped hmWb hnb)) A0 env).mp hm with ⟨hyW, hlt⟩
      have hyW' : yv.val ∈ Wv.val := (eval_m_any hy hW A0 env).mp hyW
      have hmin' : ∀ b ∈ Wv.val, ZFSet.pair b yv.val ∉ Rv.val := by
        intro b hbW hp
        let br : RankModel δ := ⟨b, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Wv.property hbW⟩
        have hnot := (eval_impF_iff_any hmWb hnb A0 _).mp ((eval_allF_iff_any (impF_wellScoped hmWb hnb) A0 _).mp hlt br)
          ((eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW) A0 _).mpr (by change b ∈ _; rw [evalVar_liftVar_eq hW]; exact hbW))
        exact (eval_n_any (hasPairAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hy) (liftVar_wellScoped hR)) A0 _).mp hnot
          ((eval_hasPairAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hy) (liftVar_wellScoped hR) A0 _).mpr
            (by rw [ev_v0, evalVar_liftVar_eq hy, evalVar_liftVar_eq hR]; exact hp))
      exact (minByWellOrder_eq_of_min hWO hWA hyW' hmin').symm
    · have hWe : Wv.val = ∅ := (ZFSet.eq_empty _).2 fun a ha => hWne ⟨a, ha⟩
      have hz := (eval_impF_iff_any (ws_n wne) (zeroAt_wellScoped hy) A0 env).mp s2
        ((eval_n_any wne A0 env).mpr fun hq => by
          rcases (eval_q_any (ws_m (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW)) A0 env).mp hq with ⟨ar, har⟩
          have := (eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW) A0 _).mp har
          change ar.val ∈ _ at this; rw [evalVar_liftVar_eq hW] at this; exact hWne ⟨ar.val, this⟩)
      have hy0 := (eval_zeroAt_any hy A0 env).mp hz
      rw [hy0, hWe, minByWellOrder_empty]
  · intro hyeq
    constructor
    · rw [eval_impF_iff_any wne wmin A0 env]; intro hq
      rcases (eval_q_any (ws_m (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW)) A0 env).mp hq with ⟨a0r, ha0⟩
      have ha0' := (eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW) A0 _).mp ha0
      change a0r.val ∈ _ at ha0'; rw [evalVar_liftVar_eq hW] at ha0'
      have hspec := minByWellOrder_spec hWO hWA ⟨a0r.val, ha0'⟩
      have hmWb := ws_m (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hW)
      have hnb := ws_n (hasPairAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hy) (liftVar_wellScoped hR))
      refine (eval_c_any (ws_m hy hW) (allF_wellScoped (impF_wellScoped hmWb hnb)) A0 env).mpr
        ⟨(eval_m_any hy hW A0 env).mpr (by change yv.val ∈ Wv.val; rw [hyeq]; exact hspec.1),
        (eval_allF_iff_any (impF_wellScoped hmWb hnb) A0 env).mpr fun br =>
          (eval_impF_iff_any hmWb hnb A0 (pushEnv br env)).mpr fun hbW => by
            have hbW' := (eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW) A0 _).mp hbW
            change br.val ∈ _ at hbW'; rw [evalVar_liftVar_eq hW] at hbW'
            exact (eval_n_any (hasPairAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hy) (liftVar_wellScoped hR)) A0 _).mpr fun hp =>
              hspec.2 br.val hbW' (by
                have := (eval_hasPairAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hy) (liftVar_wellScoped hR) A0 _).mp hp
                rwa [ev_v0, evalVar_liftVar_eq hy, evalVar_liftVar_eq hR, hyeq] at this)⟩
    · rw [eval_impF_iff_any (ws_n wne) (zeroAt_wellScoped hy) A0 env]; intro hn
      have hWe : Wv.val = ∅ := (ZFSet.eq_empty _).2 fun a ha => by
        let ar : RankModel δ := ⟨a, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem Wv.property ha⟩
        exact (eval_n_any wne A0 env).mp hn ((eval_q_any (ws_m (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW)) A0 env).mpr ⟨ar,
          (eval_m_any (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hW) A0 _).mpr (by change a ∈ _; rw [evalVar_liftVar_eq hW]; exact ha)⟩)
      exact (eval_zeroAt_any hy A0 env).mpr (by rw [hyeq, hWe, minByWellOrder_empty])

/-- Pure-`{∈}` characterization of `tFn = thetaOfWOGraph h R α`. -/
def isThetaOfWOAt (R _A U uFn tFn : Var) : Formula :=
  -- d+1: zFn=0; d+3: c=1, y=0; d+4: pc=0; d+5: W=0
  .q (.c (isZeroFnGraphAt (liftVar U) (varAt 0))
    (.c (funcGraphAt (liftVar tFn) (liftVar U))
      (allN 2 (impF (.m (varAt 1) (liftBy 3 U))
        (impF (graphMapsAt (liftBy 3 tFn) (varAt 1) (varAt 0))
          (.c (allF (impF (isHenkinEligibleAt (varAt 0) (varAt 2))
                (.q (.c (isWitnessSetAt (liftBy 5 U) (liftBy 5 uFn) (varAt 4) (varAt 1) (varAt 0))
                  (isMinByWOAt (liftBy 5 R) (varAt 0) (varAt 2))))))
            (impF (.n (.q (isHenkinEligibleAt (varAt 0) (varAt 2))))
              (zeroAt (varAt 0)))))))))

theorem isThetaOfWOAt_wellScoped {d : ℕ} {R A U uFn tFn : Var}
    (hR : WellScopedVar d R = true) (_hA : WellScopedVar d A = true)
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) :
    WellScoped d (isThetaOfWOAt R A U uFn tFn) = true :=
  ws_q (ws_c (isZeroFnGraphAt_wellScoped (liftVar_wellScoped hU) (ws_varAt (by omega)))
    (ws_c (funcGraphAt_wellScoped (liftVar_wellScoped ht) (liftVar_wellScoped hU))
      (ws_allN (n := 2) (impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hU))
        (impF_wellScoped (graphMapsAt_wellScoped (ws_liftBy (n := 3) ht) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (allF_wellScoped (impF_wellScoped (isHenkinEligibleAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_q (ws_c (isWitnessSetAt_wellScoped (ws_liftBy (n := 5) hU) (ws_liftBy (n := 5) hu) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                (isMinByWOAt_wellScoped (ws_liftBy (n := 5) hR) (ws_varAt (by omega)) (ws_varAt (by omega)))))))
            (impF_wellScoped (ws_n (ws_q (isHenkinEligibleAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))))
              (zeroAt_wellScoped (ws_varAt (by omega))))))))))

theorem isThetaOfWOAt_len_le {d : ℕ} {R A U uFn tFn : Var}
    (hR : WellScopedVar d R = true) (_hA : WellScopedVar d A = true)
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true) :
    (isThetaOfWOAt R A U uFn tFn).len ≤ 8500000 + 175000 * d := by
  unfold isThetaOfWOAt
  simp only [formula_len_q, formula_len_c, allN_len, impF_len, formula_len_m, allF_len, formula_len_n]
  have h1 := isZeroFnGraphAt_len_le (d := d + 1) (liftVar_wellScoped hU) (ws_varAt (k := 0) (by omega))
  have h2 := funcGraphAt_len_le (d := d + 1) (liftVar_wellScoped ht) (liftVar_wellScoped hU)
  have h3 := graphMapsAt_len_le (d := d + 3) (ws_liftBy (n := 3) ht) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h4 := isHenkinEligibleAt_len_le (d := d + 4) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega))
  have h5 := isWitnessSetAt_len_le (d := d + 5) (ws_liftBy (n := 5) hU) (ws_liftBy (n := 5) hu)
    (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h6 := isMinByWOAt_len_le (d := d + 5) (ws_liftBy (n := 5) hR) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega))
  have h7 := zeroAt_len_le (d := d + 3) (ws_varAt (k := 0) (by omega))
  have eU3 := encodeVar_liftBy_of_ws 3 hU
  have ev1 := encodeVar_varAt_len 1
  omega

/-- **Component 5 Main Theorem**: `isThetaOfWOAt` uniquely characterizes `thetaOfWOGraph h R α`
inside every limit rank model `V_δ` with `kappaEps0 h < δ`! -/
theorem eval_isThetaOfWOAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {α : Ordinal.{0}} (hα : α < eps0)
    {Rset : ZFSet.{0}} (hWO : IsStrictWellOrderOn Rset (gardenAmbientU h))
    {d : ℕ} {R A U uFn tFn : Var}
    (hR : WellScopedVar d R = true) (hA : WellScopedVar d A = true)
    (hU : WellScopedVar d U = true) (hu : WellScopedVar d uFn = true)
    (ht : WellScopedVar d tFn = true)
    {hws : WellScoped d (isThetaOfWOAt R A U uFn tFn) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hREq : (EvalVar R hR A0 env).val = Rset)
    (hUEq : (EvalVar U hU A0 env).val = gardenU h α)
    (huEq : (EvalVar uFn hu A0 env).val = gardenUFnGraph h α) :
    Eval rankMem (isThetaOfWOAt R A U uFn tFn) hws A0 env ↔
      (EvalVar tFn ht A0 env).val = thetaOfWOGraph h Rset α := by
  let _ := hA
  have hαTI : α < leastTI h :=
    lt_trans hα (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))
  have hωα : Ordinal.omega0 < inaccOrd h α :=
    Grothendieck.omega0_lt_of_card_inaccessible (inaccOrd_card_isInaccessible_all h α hαTI)
  have hαK : inaccOrd h α < kappaEps0 h := inaccOrd_lt_kappaEps0 h hα
  have hωδ : Ordinal.omega0 < δ := lt_trans (lt_trans hωα hαK) hKδ
  have hωle : Ordinal.omega0 ≤ δ := le_of_lt hωδ
  have hUrank : (gardenU h α).rank = inaccOrd h α := by rw [gardenU, ZFSet.rank_vonNeumann]
  have hU_lt : max Ordinal.omega0 (gardenU h α).rank < δ := by
    rw [hUrank]; exact max_lt hωδ (lt_trans hαK hKδ)
  have h0 : (∅ : ZFSet.{0}) ∈ gardenU h α :=
    Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h α hαTI)
  have huCl : ∀ vx ∈ gardenU h α, gardenUFnAt h α vx ∈ gardenU h α :=
    fun vx _ => gardenUFnAt_mem_gardenU h hαTI vx
  have htCl : ∀ vx ∈ gardenU h α, thetaOfWellOrder h Rset α vx ∈ gardenU h α :=
    fun vx _ => thetaOfWellOrder_mem_gardenU h hWO hα vx
  have hzCl : ∀ vx ∈ gardenU h α, (∅ : ZFSet.{0}) ∈ gardenU h α := fun _ _ => h0
  set Uv := gardenU h α
  set tFv := EvalVar tFn ht A0 env
  set zFnSet := graphOfFn Uv Uv (fun _ => ∅)
  have hzV : zFnSet ∈ ZFSet.vonNeumann δ :=
    graphOfFn_mem_ambient hδlim hKδ (by rw [hUrank]; exact le_of_lt hαK) (by rw [hUrank]; exact le_of_lt hαK) _
  unfold isThetaOfWOAt at hws ⊢
  have wz := isZeroFnGraphAt_wellScoped (d := d + 1) (liftVar_wellScoped hU) (ws_varAt (k := 0) (by omega))
  have wfg := funcGraphAt_wellScoped (d := d + 1) (liftVar_wellScoped ht) (liftVar_wellScoped hU)
  have wmU := ws_m (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 3) hU)
  have wgm := graphMapsAt_wellScoped (d := d + 3) (ws_liftBy (n := 3) ht) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have wElig := isHenkinEligibleAt_wellScoped (d := d + 4) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega))
  have wWS := isWitnessSetAt_wellScoped (d := d + 5) (ws_liftBy (n := 5) hU) (ws_liftBy (n := 5) hu)
    (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have wMin := isMinByWOAt_wellScoped (d := d + 5) (ws_liftBy (n := 5) hR) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 2) (by omega))
  have wPos := allF_wellScoped (impF_wellScoped wElig (ws_q (ws_c wWS wMin)))
  have wNeg := impF_wellScoped (ws_n (ws_q wElig)) (zeroAt_wellScoped (d := d + 3) (ws_varAt (k := 0) (by omega)))
  have wAll := ws_allN (n := 2) (impF_wellScoped wmU (impF_wellScoped wgm (ws_c wPos wNeg)))
  constructor
  · intro hev
    rcases (eval_q_any (ws_c wz (ws_c wfg wAll)) A0 env).mp hev with ⟨zr, hbd⟩
    rcases (eval_c_any wz (ws_c wfg wAll) A0 _).mp hbd with ⟨hz, hbd⟩
    rcases (eval_c_any wfg wAll A0 _).mp hbd with ⟨hfg, hall⟩
    have hzEq := (eval_isZeroFnGraphAt_any (liftVar_wellScoped hU) (ws_varAt (d := d + 1) (k := 0) (by omega)) A0 _
      (by rw [evalVar_liftVar_eq hU, hUEq]; exact h0)).mp hz
    rw [evalVar_liftVar_eq hU, ev_v0, hUEq] at hzEq
    have hFG := (eval_funcGraphAt_rankMem_iff_any (liftVar_wellScoped ht) (liftVar_wellScoped hU) A0 _).mp hfg
    rw [evalVar_liftVar_eq ht, evalVar_liftVar_eq hU, hUEq] at hFG
    have hval : ∀ c ∈ Uv, ∀ y, GraphMaps tFv.val c y → y = thetaOfWellOrder h Rset α c := by
      intro c hcU y hgm
      let cr : RankModel δ := ⟨c, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (by rw [← hUEq]; exact (EvalVar U hU A0 env).property) hcU⟩
      let yr : RankModel δ := ⟨y, mem_ambient_pair_right' tFv.property (graphMaps_iff_pair_mem.mp hgm)⟩
      have s := (eval_impF_iff_any wmU (impF_wellScoped wgm (ws_c wPos wNeg)) A0 _).mp
        ((eval_allN2_any (impF_wellScoped wmU (impF_wellScoped wgm (ws_c wPos wNeg))) A0 _).mp hall cr yr)
        ((eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hU) A0 _).mpr (by
          change cr.val ∈ (EvalVar (liftBy 3 U) _ A0 _).val; rw [ev_l3 hU, hUEq]; exact hcU))
      have s := (eval_impF_iff_any wgm (ws_c wPos wNeg) A0 _).mp s
        ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) ht) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
          (by rw [ev_l3 ht, ev_v1, ev_v0]; exact hgm))
      rcases (eval_c_any wPos wNeg A0 _).mp s with ⟨sPos, sNeg⟩
      by_cases hE : ∃ (P : OrigFormula) (i : ℕ), hasTheta P = false ∧ freeVars P = {i} ∧ c = vnNat.{0} (origMetaCode P)
      · rcases hE with ⟨P, i, hPth, hPfv, rfl⟩
        let pcr : RankModel δ := ⟨vnNat.{0} (origFormulaCode P), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
        have hs := (eval_impF_iff_any wElig (ws_q (ws_c wWS wMin)) A0 _).mp
          ((eval_allF_iff_any (impF_wellScoped wElig (ws_q (ws_c wWS wMin))) A0 _).mp sPos pcr)
          ((eval_isHenkinEligibleAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
            ⟨P, i, by rw [ev_v0], by rw [ev_v2], hPth, hPfv⟩)
        rcases (eval_q_any (ws_c wWS wMin) A0 _).mp hs with ⟨Wr, hWbd⟩
        rcases (eval_c_any wWS wMin A0 _).mp hWbd with ⟨hWset, hWmin⟩
        have hWeq := (eval_isWitnessSetAt_any hδlim hωδ (ws_liftBy (n := 5) hU) (ws_liftBy (n := 5) hu)
          (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
          (by rw [ev_l5 hU, hUEq]; exact hU_lt)
          (by rw [ev_l5 hU, hUEq]; exact h0)
          (by rw [ev_l5 hU, hUEq]; exact huCl)
          (by rw [ev_l5 hu, ev_l5 hU, hUEq, huEq]; rfl)
          (by rw [ev_v4, ev_l5 hU, hUEq]; exact hzEq)
          P (by rw [ev_v1])).mp hWset
        rw [ev_v0, ev_l5 hU, hUEq] at hWeq
        have hWeq' : Wr.val = witnessSet h α P i := hWeq
        have hyEq := (eval_isMinByWOAt_any (ws_liftBy (n := 5) hR) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
          (by rw [ev_l5 hR, hREq]; exact hWO)
          (by rw [ev_v0, hWeq']; exact witnessSet_subset_ambient h hα P i)).mp hWmin
        rw [ev_v2, ev_l5 hR, hREq, ev_v0, hWeq'] at hyEq
        change yr.val = _; rw [hyEq, thetaOfWellOrder_spec h Rset α hPth hPfv]
      · have hne : ¬ (woHenkinWitnessVals h Rset α c).Nonempty := by
          rintro ⟨_, P, i, hPth, hPfv, hc, _⟩; exact hE ⟨P, i, hPth, hPfv, hc⟩
        have hz0 := (eval_impF_iff_any (ws_n (ws_q wElig)) (zeroAt_wellScoped (ws_varAt (by omega))) A0 _).mp sNeg
          ((eval_n_any (ws_q wElig) A0 _).mpr fun hq => by
            rcases (eval_q_any wElig A0 _).mp hq with ⟨pcr, hel⟩
            rcases (eval_isHenkinEligibleAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hel
              with ⟨P, i, _, hc, hPth, hPfv⟩
            rw [ev_v2] at hc; exact hE ⟨P, i, hPth, hPfv, hc⟩)
        have hy0 := (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mp hz0; rw [ev_v0] at hy0
        change yr.val = _; rw [hy0, thetaOfWellOrder_default h Rset α c hne]
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      rcases hFG.1 p hp with ⟨c, y, hcU, hkp⟩
      rw [isKuratowskiPair_iff.mp hkp, hval c hcU y ⟨p, hp, hkp⟩]
      exact (mem_graphOfFn_iff htCl).mpr ⟨c, hcU, rfl⟩
    · intro hp
      rcases (mem_graphOfFn_iff htCl).mp hp with ⟨c, hcU, rfl⟩
      rcases hFG.2 c hcU with ⟨y, hgm, _⟩
      rw [← hval c hcU y hgm]; exact graphMaps_iff_pair_mem.mp hgm
  · intro htEq
    let zr : RankModel δ := ⟨zFnSet, hzV⟩
    refine (eval_q_any (ws_c wz (ws_c wfg wAll)) A0 env).mpr ⟨zr,
      (eval_c_any wz (ws_c wfg wAll) A0 _).mpr ⟨
        (eval_isZeroFnGraphAt_any (liftVar_wellScoped hU) (ws_varAt (d := d + 1) (k := 0) (by omega)) A0 _
          (by rw [evalVar_liftVar_eq hU, hUEq]; exact h0)).mpr (by rw [ev_v0, evalVar_liftVar_eq hU, hUEq]),
        (eval_c_any wfg wAll A0 _).mpr ⟨
          (eval_funcGraphAt_rankMem_iff_any (liftVar_wellScoped ht) (liftVar_wellScoped hU) A0 _).mpr
            (by rw [evalVar_liftVar_eq ht, evalVar_liftVar_eq hU, hUEq, htEq]; exact isFuncGraph_graphOfFn htCl),
          (eval_allN2_any (impF_wellScoped wmU (impF_wellScoped wgm (ws_c wPos wNeg))) A0 _).mpr fun cr yr =>
            (eval_impF_iff_any wmU (impF_wellScoped wgm (ws_c wPos wNeg)) A0 _).mpr fun hcU =>
              (eval_impF_iff_any wgm (ws_c wPos wNeg) A0 _).mpr fun hgm => by
                have hcU' := (eval_m_any (ws_varAt (by omega)) (ws_liftBy (n := 3) hU) A0 _).mp hcU
                change cr.val ∈ (EvalVar (liftBy 3 U) _ A0 _).val at hcU'
                rw [ev_l3 hU, hUEq] at hcU'
                have hgm' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) ht) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hgm
                rw [ev_l3 ht, ev_v1, ev_v0, htEq, thetaOfWOGraph] at hgm'
                have hyEq := ((graphMaps_graphOfFn_iff htCl).mp hgm').2
                refine (eval_c_any wPos wNeg A0 _).mpr ⟨?_, ?_⟩
                · rw [eval_allF_iff_any (impF_wellScoped wElig (ws_q (ws_c wWS wMin))) A0 _]; intro pcr
                  rw [eval_impF_iff_any wElig (ws_q (ws_c wWS wMin)) A0 _]; intro hel
                  rcases (eval_isHenkinEligibleAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mp hel
                    with ⟨P, i, hpc, hc, hPth, hPfv⟩
                  rw [ev_v0] at hpc; rw [ev_v2] at hc
                  have hWV : witnessSet h α P i ∈ ZFSet.vonNeumann δ := by
                    have hWr : (witnessSet h α P i).rank ≤ Uv.rank := by
                      rw [ZFSet.rank_le_iff]; intro z hz
                      exact ZFSet.rank_lt_of_mem (witnessSet_subset_gardenU h α P i hz)
                    exact ZFSet.mem_vonNeumann.mpr (lt_of_le_of_lt hWr (lt_of_lt_of_le (by rw [hUrank]; exact hαK) (le_of_lt hKδ)))
                  let Wr : RankModel δ := ⟨witnessSet h α P i, hWV⟩
                  refine (eval_q_any (ws_c wWS wMin) A0 _).mpr ⟨Wr, (eval_c_any wWS wMin A0 _).mpr ⟨
                    (eval_isWitnessSetAt_any hδlim hωδ (ws_liftBy (n := 5) hU) (ws_liftBy (n := 5) hu)
                      (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
                      (by rw [ev_l5 hU, hUEq]; exact hU_lt)
                      (by rw [ev_l5 hU, hUEq]; exact h0)
                      (by rw [ev_l5 hU, hUEq]; exact huCl)
                      (by rw [ev_l5 hu, ev_l5 hU, hUEq, huEq]; rfl)
                      (by rw [ev_v4, ev_l5 hU, hUEq])
                      P (by rw [ev_v1]; exact hpc)).mpr (by rw [ev_v0, ev_l5 hU, hUEq]; rfl),
                    (eval_isMinByWOAt_any (ws_liftBy (n := 5) hR) (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _
                      (by rw [ev_l5 hR, hREq]; exact hWO)
                      (by rw [ev_v0]; exact witnessSet_subset_ambient h hα P i)).mpr
                      (by rw [ev_v2, ev_l5 hR, hREq, ev_v0, hyEq, hc, thetaOfWellOrder_spec h Rset α hPth hPfv])⟩⟩
                · rw [eval_impF_iff_any (ws_n (ws_q wElig)) (zeroAt_wellScoped (ws_varAt (by omega))) A0 _]; intro hn
                  have hne : ¬ (woHenkinWitnessVals h Rset α cr.val).Nonempty := by
                    rintro ⟨_, P, i, hPth, hPfv, hc, _⟩
                    let pcr : RankModel δ := ⟨vnNat.{0} (origFormulaCode P), vnNat_mem_vonNeumann_of_omega0_le hωle _⟩
                    exact (eval_n_any (ws_q wElig) A0 _).mp hn ((eval_q_any wElig A0 _).mpr ⟨pcr,
                      (eval_isHenkinEligibleAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) A0 _).mpr
                        ⟨P, i, by rw [ev_v0], by rw [ev_v2]; exact hc, hPth, hPfv⟩⟩)
                  exact (eval_zeroAt_any (ws_varAt (by omega)) A0 _).mpr
                    (by rw [ev_v0, hyEq, thetaOfWellOrder_default h Rset α cr.val hne])⟩⟩⟩

end Kether.Garden
