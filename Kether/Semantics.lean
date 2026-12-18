/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Syntax
public import Mathlib.Data.Fin.Rev
public import Mathlib.ModelTheory.Semantics

/-!
# Kether semantics and model-theoretic bridge

This file develops proof-guarded semantics for the Kether object language,
an arbitrary binary-relation model semantics, and its equivalence with the
standard bounded-formula semantics in Mathlib.
-/

@[expose] public section

open FirstOrder

namespace Kether

universe u

/-! ## Binding environments and reversal -/

/-- Push a value at the newest end (`0`) of a finite environment. -/
def pushEnv {M : Type u} {d : ℕ} (y : M) (env : Fin d → M) : Fin (d + 1) → M :=
  Fin.cases y env

@[simp]
theorem pushEnv_zero {M : Type u} {d : ℕ} (y : M) (env : Fin d → M) :
    pushEnv y env 0 = y := rfl

@[simp]
theorem pushEnv_succ {M : Type u} {d : ℕ} (y : M) (env : Fin d → M) (i : Fin d) :
    pushEnv y env i.succ = env i := rfl

/-- Reverse relative de Bruijn indices into Mathlib's de Bruijn levels. -/
def reverseEnv {M : Type u} {d : ℕ} (env : Fin d → M) : Fin d → M :=
  fun i => env (Fin.rev i)

theorem reverseEnv_reverseEnv {M : Type u} {d : ℕ} (env : Fin d → M) :
    reverseEnv (reverseEnv env) = env := by
  funext i
  simp only [reverseEnv, Fin.rev_rev]

theorem reverseEnv_pushEnv {M : Type u} {d : ℕ} (y : M) (env : Fin d → M) :
    reverseEnv (pushEnv y env) = Fin.snoc (reverseEnv env) y := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [reverseEnv, Fin.rev_last, pushEnv_zero, Fin.snoc_last]
  · intro j
    simp only [reverseEnv, pushEnv, Fin.rev_castSucc, Fin.cases_succ, Fin.snoc_castSucc]

/-! ## Independent proof-guarded semantics -/

/-- Evaluate a variable.  A bound variable uses only a bound obtained from its scope proof. -/
def EvalVar {M : Type u} {d : ℕ} (v : Var) (hv : WellScopedVar d v = true) (a : M)
    (env : Fin d → M) : M :=
  match v with
  | .x => a
  | .b i => env ⟨Index.toNat i, by simpa [WellScopedVar] using of_decide_eq_true hv⟩

/-- Structural, proof-guarded semantics parameterized by an arbitrary binary relation. -/
def Eval {M : Type u} (E : M → M → Prop) {d : ℕ} :
    (φ : Formula) → WellScoped d φ = true → M → (Fin d → M) → Prop
  | .e u v, h, a, env =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa [WellScoped] using h
      EvalVar u h'.1 a env = EvalVar v h'.2 a env
  | .m u v, h, a, env =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa [WellScoped] using h
      E (EvalVar u h'.1 a env) (EvalVar v h'.2 a env)
  | .n φ, h, a, env =>
      ¬ Eval E φ (by simpa [WellScoped] using h) a env
  | .c φ ψ, h, a, env =>
      let h' : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa [WellScoped] using h
      Eval E φ h'.1 a env ∧ Eval E ψ h'.2 a env
  | .q φ, h, a, env =>
      ∃ y : M, Eval E φ (by simpa [WellScoped] using h) a (pushEnv y env)

/-! ## The minimal language of pure binary membership -/

/-- The language with no function symbols and a single binary relation symbol. -/
def LSet : FirstOrder.Language.{0, 0} where
  Functions := fun _ => Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- The relational structure encoding an arbitrary binary relation `E`. -/
@[instance_reducible]
def relStruct {M : Type u} (E : M → M → Prop) : LSet.Structure M where
  funMap {_} f := nomatch f
  RelMap {n} r xs :=
    match n with
    | 0 => nomatch r
    | 1 => nomatch r
    | 2 => E (xs 0) (xs 1)
    | _ + 3 => nomatch r

@[simp]
theorem relStruct_relMap_two {M : Type u} (E : M → M → Prop) (xs : Fin 2 → M) :
    @FirstOrder.Language.Structure.RelMap LSet M (relStruct E) 2
      (() : LSet.Relations 2) xs = E (xs 0) (xs 1) :=
  rfl

/-- Translate a well-scoped source variable to a Mathlib term over `Unit ⊕ Fin d`. -/
def translateVar {d : ℕ} (v : Var) (hv : WellScopedVar d v = true) :
    LSet.Term (Unit ⊕ Fin d) :=
  match v with
  | .x => FirstOrder.Language.Term.var (Sum.inl ())
  | .b i =>
      FirstOrder.Language.Term.var (Sum.inr (Fin.rev
        ⟨Index.toNat i, by simpa [WellScopedVar] using of_decide_eq_true hv⟩))

/-- Translate a proof-guarded source formula to a Mathlib bounded formula. -/
def translate {d : ℕ} : (φ : Formula) → WellScoped d φ = true → LSet.BoundedFormula Unit d
  | .e u v, h =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa [WellScoped] using h
      FirstOrder.Language.BoundedFormula.equal (translateVar u h'.1) (translateVar v h'.2)
  | .m u v, h =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa [WellScoped] using h
      FirstOrder.Language.BoundedFormula.rel (L := LSet) (α := Unit) (n := d) (l := 2)
        (() : LSet.Relations 2) ![translateVar u h'.1, translateVar v h'.2]
  | .n φ, h =>
      FirstOrder.Language.BoundedFormula.not
        (translate φ (by simpa [WellScoped] using h))
  | .c φ ψ, h =>
      let h' : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa [WellScoped] using h
      (translate φ h'.1) ⊓ (translate ψ h'.2)
  | .q φ, h =>
      FirstOrder.Language.BoundedFormula.ex
        (translate (d := d + 1) φ (by simpa [WellScoped] using h))

/-! ## Variable evaluation agrees with Mathlib term realization -/

theorem evalVar_eq_realize {M : Type u} (E : M → M → Prop) {d : ℕ} (v : Var)
    (hv : WellScopedVar d v = true) (a : M) (env : Fin d → M) :
    letI : LSet.Structure M := relStruct E
    EvalVar v hv a env =
      (translateVar v hv).realize (Sum.elim (fun _ : Unit => a) (reverseEnv env)) := by
  cases v with
  | x =>
      simp only [EvalVar, translateVar, FirstOrder.Language.Term.realize_var, Sum.elim_inl]
  | b i =>
      simp only [EvalVar, translateVar, FirstOrder.Language.Term.realize_var, Sum.elim_inr,
        reverseEnv, Fin.rev_rev]

/-- The independent proof-guarded semantics agrees with Mathlib bounded-formula realization. -/
theorem eval_iff_realize {M : Type u} (E : M → M → Prop) {d : ℕ} (φ : Formula)
    (h : WellScoped d φ = true) (a : M) (env : Fin d → M) :
    Eval E φ h a env ↔
      letI : LSet.Structure M := relStruct E
      (translate φ h).Realize (fun _ : Unit => a) (reverseEnv env) := by
  induction φ generalizing d with
  | e u v =>
      simp only [Eval, translate, FirstOrder.Language.BoundedFormula.Realize]
      rw [evalVar_eq_realize E u _ a env, evalVar_eq_realize E v _ a env]
  | m u v =>
      simp only [Eval, translate, FirstOrder.Language.BoundedFormula.Realize,
        relStruct_relMap_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [evalVar_eq_realize E u _ a env, evalVar_eq_realize E v _ a env]
  | n φ ih =>
      have hφ : WellScoped d φ = true := by simpa [WellScoped] using h
      simp only [Eval, translate, FirstOrder.Language.BoundedFormula.realize_not]
      exact not_congr (ih hφ env)
  | c φ ψ ihφ ihψ =>
      have hφ : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa [WellScoped] using h
      simp only [Eval, translate, FirstOrder.Language.BoundedFormula.realize_inf]
      exact and_congr (ihφ hφ.1 env) (ihψ hφ.2 env)
  | q φ ih =>
      have hφ : WellScoped (d + 1) φ = true := by simpa [WellScoped] using h
      simp only [Eval, translate, FirstOrder.Language.BoundedFormula.realize_ex]
      apply exists_congr
      intro y
      rw [← reverseEnv_pushEnv y env]
      exact ih hφ (pushEnv y env)

/-! ## Axiom audit -/

#print axioms pushEnv_zero
#print axioms pushEnv_succ
#print axioms reverseEnv_reverseEnv
#print axioms reverseEnv_pushEnv
#print axioms relStruct_relMap_two
#print axioms evalVar_eq_realize
#print axioms eval_iff_realize

end Kether
