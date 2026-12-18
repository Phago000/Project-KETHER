/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.ObjectIteration

/-!
# Uniform binary relation builders and indexed graph uniqueness

This file introduces the `RelBuilder2` interface (three distinguished variables:
two inputs and one output), its uniform scope and representation predicates, the
constant-zero builder, a public graph-membership rank bridge, and an indexed
finite-graph uniqueness lemma used by the arithmetic and primitive-recursion
builders.
-/

@[expose] public section

namespace Kether

universe u

/-- A ternary relation constructor: two inputs followed by one output variable. -/
abbrev RelBuilder2 := Var → Var → Var → Formula

/-- Uniform syntactic validity of a ternary relation builder at arbitrary depth. -/
def RelWellScoped2 (R : RelBuilder2) : Prop :=
  ∀ {d : ℕ} {i₁ i₂ o : Var},
    WellScopedVar d i₁ = true → WellScopedVar d i₂ = true → WellScopedVar d o = true →
    WellScoped d (R i₁ i₂ o) = true

/-- Uniform semantic representation of a binary natural function by a ternary
relation builder, for arbitrary binding depth, arbitrary variables, arbitrary
external value, and every rank model `V_γ` with `ω ≤ γ`. -/
def RelRepresents2 (R : RelBuilder2) (hws : RelWellScoped2 R) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ {γ : Ordinal.{u}} (_ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {i₁ i₂ o : Var}
    (hi₁ : WellScopedVar d i₁ = true) (hi₂ : WellScopedVar d i₂ = true)
    (ho : WellScopedVar d o = true)
    (a : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ),
    (EvalVar i₁ hi₁ a env).val = vnNat.{u} m →
    (EvalVar i₂ hi₂ a env).val = vnNat.{u} n →
    (Eval rankMem (R i₁ i₂ o) (hws hi₁ hi₂ ho) a env ↔
      (EvalVar o ho a env).val = vnNat.{u} (f m n))

/-- The constant-zero binary relation: the output equals `0 = ∅`. -/
def zeroRel : RelBuilder := fun _ o => zeroAt o

/-- `zeroRel` is uniformly well-scoped. -/
theorem zeroRel_relWellScoped : RelWellScoped zeroRel := by
  intro d i o _ ho
  exact zeroAt_wellScoped ho

/-- `zeroRel` represents the constant zero binary function, allowing arbitrary
aliasing of the two input variables and the output variable. -/
theorem zeroRel_represents :
    RelRepresents.{u} zeroRel zeroRel_relWellScoped (fun _ => 0) := by
  intro γ _hγ d i o hi ho a env n _hn
  change Eval rankMem (zeroAt o) (zeroAt_wellScoped ho) a env ↔
    (EvalVar o ho a env).val = vnNat.{u} 0
  rw [eval_zeroAt_rankMem_iff (hv := ho) (h := zeroAt_wellScoped ho) a env]
  simp only [vnNat_zero]

/-! ## Local evaluation helpers (public for downstream I+.1 modules) -/

/-- Arbitrary-proof lifting of an outer variable under a binder. -/
theorem evalVar_liftVar_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {hv' : WellScopedVar (d + 1) (liftVar v) = true}
    (a y : M) (env : Fin d → M) :
    EvalVar (liftVar v) hv' a (pushEnv y env) = EvalVar v hv a env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i => simp [liftVar, EvalVar, Index.toNat, pushEnv]

/-- A bound variable at index zero evaluates to the newly pushed value. -/
theorem evalVar_bound_zero {M : Type u} {d : ℕ} (a y : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv a (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

/-- A bound variable remains readable after pushing an outer binder. -/
theorem evalVar_bound_under_push {M : Type u} {d : ℕ} {i : Index}
    (env : Fin d → M) (a y : M)
    {hv : WellScopedVar d (.b i) = true}
    {hv' : WellScopedVar (d + 1) (.b (.s i)) = true} :
    EvalVar (.b (.s i)) hv' a (pushEnv y env) = EvalVar (.b i) hv a env := by
  simp only [EvalVar, Index.toNat]
  let j : Fin d := ⟨i.toNat, by simpa [WellScopedVar] using of_decide_eq_true hv⟩
  change pushEnv y env j.succ = env j
  rw [pushEnv_succ]

/-- Arbitrary-proof rank-model semantics of `succAt` from a natural input. -/
theorem eval_succAt_of_input_any
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (succAt inp out) = true}
    (x : RankModel γ) (env : Fin d → RankModel γ) (n : ℕ)
    (hin : (EvalVar inp hi x env).val = vnNat.{u} n) :
    Eval rankMem (succAt inp out) h x env ↔
      (EvalVar out ho x env).val = vnNat.{u} (n + 1) := by
  have he : (succAt_wellScoped hi ho : WellScoped d (succAt inp out) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact succAt_represents (γ := γ) hγ hi ho x env n hin

/-- Arbitrary-proof rank-model semantics of `graphMapsAt`. -/
theorem eval_graphMapsAt_rankMem_iff_any
    {γ : Ordinal.{u}} {d : ℕ} {F a b : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    {h : WellScoped d (graphMapsAt F a b) = true}
    (x : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (graphMapsAt F a b) h x env ↔
      GraphMaps (EvalVar F hF x env).val
        (EvalVar a ha x env).val (EvalVar b hb x env).val := by
  have he : (graphMapsAt_wellScoped hF ha hb : WellScoped d (graphMapsAt F a b) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_graphMapsAt_rankMem_iff hF ha hb x env

/-- Arbitrary-proof rank-model semantics of `funcGraphAt`. -/
theorem eval_funcGraphAt_rankMem_iff_any
    {γ : Ordinal.{u}} {d : ℕ} {F D : Var}
    (hF : WellScopedVar d F = true) (hD : WellScopedVar d D = true)
    {h : WellScoped d (funcGraphAt F D) = true}
    (x : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (funcGraphAt F D) h x env ↔
      IsFuncGraph (EvalVar F hF x env).val (EvalVar D hD x env).val := by
  have he : (funcGraphAt_wellScoped hF hD : WellScoped d (funcGraphAt F D) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_funcGraphAt_rankMem_iff hF hD x env

/-- Arbitrary-proof rank-model semantics of `zeroAt` at arbitrary height `γ`. -/
theorem eval_zeroAt_rankMem_iff_any {γ : Ordinal.{u}} {d : ℕ}
    {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScoped d (zeroAt v) = true}
    (a : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (zeroAt v) h a env ↔ (EvalVar v hv a env).val = ∅ := by
  have he : (zeroAt_wellScoped hv : WellScoped d (zeroAt v) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_zeroAt_rankMem_iff (hv := hv) (h := zeroAt_wellScoped hv) a env

/-! ## Graph membership and indexed recurrence uniqueness -/

/-- Values and arguments of graph maps built from a member of `V_γ` are
themselves members of `V_γ`.  Public local bridge; the upstream
`FiniteGraphs.graphMaps_mem_vonNeumann` is private and is not invoked. -/
theorem graphMaps_mem_vonNeumann_pub
    {γ : Ordinal.{u}}
    {F a b : ZFSet.{u}}
    (hF : F ∈ ZFSet.vonNeumann γ)
    (hmap : GraphMaps F a b) :
    a ∈ ZFSet.vonNeumann γ ∧ b ∈ ZFSet.vonNeumann γ := by
  rcases hmap with ⟨p, hpF, hk⟩
  have hEq : p = ZFSet.pair a b := isKuratowskiPair_iff.mp hk
  have hpV : p ∈ ZFSet.vonNeumann γ :=
    (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hF hpF
  have hpa : ({a} : ZFSet.{u}) ∈ p := by
    rw [hEq, ZFSet.pair]
    exact (ZFSet.mem_pair).mpr (Or.inl rfl)
  have hpaV : ({a} : ZFSet.{u}) ∈ ZFSet.vonNeumann γ :=
    (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hpV hpa
  have haV : a ∈ ZFSet.vonNeumann γ :=
    (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hpaV
      ((ZFSet.mem_singleton).mpr rfl)
  have hpb : ({a, b} : ZFSet.{u}) ∈ p := by
    rw [hEq, ZFSet.pair]
    exact (ZFSet.mem_pair).mpr (Or.inr rfl)
  have hpbV : ({a, b} : ZFSet.{u}) ∈ ZFSet.vonNeumann γ :=
    (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hpV hpb
  have hbV : b ∈ ZFSet.vonNeumann γ :=
    (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hpbV
      ((ZFSet.mem_pair).mpr (Or.inr rfl))
  exact ⟨haV, hbV⟩

/-- Indexed finite-graph uniqueness: for a recurrence `x_{i+1} = step i x_i`
with base `x_0 = c₀`, every graph value at an index `i ≤ n` is forced to be the
corresponding natural number, without assuming any intermediate value is a
natural in advance. -/
theorem graphMaps_prec_unique
    {F : ZFSet.{u}}
    {n c₀ : ℕ}
    (step : ℕ → ℕ → ℕ)
    (hF : IsFuncGraph F (vnNat.{u} (n + 1)))
    (h0 : GraphMaps F (vnNat.{u} 0) (vnNat.{u} c₀))
    (hstep :
      ∀ i < n,
      ∀ x y : ZFSet.{u},
        GraphMaps F (vnNat.{u} i) x →
        GraphMaps F (vnNat.{u} (i + 1)) y →
        ∀ k : ℕ,
          x = vnNat.{u} k →
          y = vnNat.{u} (step i k)) :
    ∀ i ≤ n,
    ∀ v : ZFSet.{u},
      GraphMaps F (vnNat.{u} i) v →
      v = vnNat.{u} (Nat.rec c₀ step i) := by
  intro i
  induction i with
  | zero =>
      intro _hi v hv
      have hmem0 : vnNat.{u} 0 ∈ vnNat.{u} (n + 1) :=
        mem_vnNat_iff.mpr ⟨0, by omega, rfl⟩
      have hv0 : v = vnNat.{u} c₀ := graphMaps_unique hF hmem0 hv h0
      simpa only [Nat.rec_zero] using hv0
  | succ i ih =>
      intro hi v hv
      have hilt : i < n := by omega
      have hile : i ≤ n := by omega
      have hmem : vnNat.{u} i ∈ vnNat.{u} (n + 1) :=
        mem_vnNat_iff.mpr ⟨i, by omega, rfl⟩
      rcases exists_graphMaps hF hmem with ⟨x, hx⟩
      have hxval : x = vnNat.{u} (Nat.rec c₀ step i) := ih hile x hx
      have hvval : v = vnNat.{u} (step i (Nat.rec c₀ step i)) :=
        hstep i hilt x v hx hv (Nat.rec c₀ step i) hxval
      simpa only [Nat.rec_add_one] using hvval

/-! ## Axiom audit -/

#print axioms RelBuilder2
#print axioms RelWellScoped2
#print axioms RelRepresents2
#print axioms zeroRel
#print axioms zeroRel_relWellScoped
#print axioms zeroRel_represents
#print axioms evalVar_liftVar_any
#print axioms evalVar_bound_zero
#print axioms evalVar_bound_under_push
#print axioms eval_succAt_of_input_any
#print axioms eval_graphMapsAt_rankMem_iff_any
#print axioms eval_funcGraphAt_rankMem_iff_any
#print axioms eval_zeroAt_rankMem_iff_any
#print axioms graphMaps_mem_vonNeumann_pub
#print axioms graphMaps_prec_unique

end Kether
