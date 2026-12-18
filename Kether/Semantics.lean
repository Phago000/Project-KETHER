/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Syntax
public import Mathlib.Data.Fin.Rev
public import Mathlib.ModelTheory.Semantics
public import Mathlib.SetTheory.ZFC.VonNeumann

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

/-! ## Rank-initial models and von Neumann naturals -/

/-- The `γ`-th von Neumann rank as a type, with its membership relation. -/
def RankModel (γ : Ordinal.{u}) : Type (u + 1) :=
  {x : ZFSet.{u} // x ∈ ZFSet.vonNeumann γ}

/-- Membership restricted to the rank model `RankModel γ`. -/
def rankMem {γ : Ordinal.{u}} (x y : RankModel γ) : Prop :=
  x.val ∈ y.val

/-- The von Neumann natural `n` as a `ZFSet`, coerced from the ordinal `n`. -/
noncomputable def vnNat (n : ℕ) : ZFSet.{u} :=
  (n : Ordinal.{u}).toZFSet

theorem vnNat_zero : vnNat.{u} 0 = ∅ := by
  simp only [vnNat, Nat.cast_zero, Ordinal.toZFSet_zero]

theorem vnNat_succ (n : ℕ) :
    vnNat.{u} (n + 1) = vnNat.{u} n ∪ {vnNat.{u} n} := by
  have h : vnNat.{u} (n + 1) = insert (vnNat.{u} n) (vnNat.{u} n) := by
    simp only [vnNat, Nat.cast_add_one, Ordinal.toZFSet_add_one]
  rw [h]
  apply ZFSet.ext
  intro z
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_union, ZFSet.mem_singleton]
  exact or_comm

theorem vnNat_injective : Function.Injective (vnNat.{u}) := by
  intro m n h
  have hcast : (m : Ordinal.{u}) = (n : Ordinal.{u}) :=
    Ordinal.toZFSet_injective h
  exact Nat.cast_injective hcast

theorem vnNat_mem_iff (m n : ℕ) :
    vnNat.{u} m ∈ vnNat.{u} n ↔ m < n := by
  simp only [vnNat, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Nat.cast_lt

theorem rank_vnNat (n : ℕ) :
    ZFSet.rank (vnNat.{u} n) = (n : Ordinal.{u}) := by
  simpa only [vnNat] using Ordinal.rank_toZFSet (n : Ordinal.{u})

theorem vnNat_mem_vonNeumann_iff (n : ℕ) (γ : Ordinal.{u}) :
    vnNat.{u} n ∈ ZFSet.vonNeumann γ ↔ (n : Ordinal.{u}) < γ := by
  rw [ZFSet.mem_vonNeumann, rank_vnNat]

theorem vnNat_mem_vonNeumann_of_omega0_le {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ) (n : ℕ) :
    vnNat.{u} n ∈ ZFSet.vonNeumann γ := by
  exact (vnNat_mem_vonNeumann_iff n γ).mpr ((Ordinal.natCast_lt_omega0 n).trans_le hγ)

/-- Safe naming relation for arbitrary rank models, including finite ones. -/
def NamesIn (γ : Ordinal.{u}) (φ : Formula) (k : ℕ) : Prop :=
  vnNat.{u} k ∈ ZFSet.vonNeumann γ ∧
    ∃ h : WellScoped 0 φ = true,
      ∀ a : RankModel γ, Eval rankMem φ h a Fin.elim0 ↔ a.val = vnNat.{u} k

/-- Official naming relation at an address with `ω ≤ γ`. -/
def Name (γ : Ordinal.{u}) (hγ : Ordinal.omega0 ≤ γ) (φ : Formula) (k : ℕ) : Prop :=
  let _ := hγ
  ∃ h : WellScoped 0 φ = true,
    ∀ a : RankModel γ, Eval rankMem φ h a Fin.elim0 ↔ a.val = vnNat.{u} k

theorem name_iff_namesIn {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (φ : Formula)
    (k : ℕ) : Name γ hγ φ k ↔ NamesIn γ φ k := by
  simp only [Name, NamesIn]
  constructor
  · rintro ⟨h, hEval⟩
    exact ⟨vnNat_mem_vonNeumann_of_omega0_le hγ k, h, hEval⟩
  · rintro ⟨_, h, hEval⟩
    exact ⟨h, hEval⟩

theorem namesIn_unique {γ : Ordinal.{u}} {φ : Formula} {k l : ℕ}
    (hk : NamesIn γ φ k) (hl : NamesIn γ φ l) : k = l := by
  rcases hk with ⟨hkmem, hkws, hkeval⟩
  rcases hl with ⟨_, hlws, hleval⟩
  have hws : hkws = hlws := Subsingleton.elim _ _
  let a : RankModel γ := ⟨vnNat.{u} k, hkmem⟩
  have hk_eval : Eval rankMem φ hkws a Fin.elim0 := (hkeval a).mpr rfl
  have hl_eval : Eval rankMem φ hlws a Fin.elim0 := hws ▸ hk_eval
  exact vnNat_injective ((hleval a).mp hl_eval)

theorem name_unique {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ} {φ : Formula} {k l : ℕ}
    (hk : Name γ hγ φ k) (hl : Name γ hγ φ l) : k = l :=
  namesIn_unique ((name_iff_namesIn hγ φ k).mp hk) ((name_iff_namesIn hγ φ l).mp hl)

theorem not_namesIn_of_invalid {γ : Ordinal.{u}} {φ : Formula} {k : ℕ}
    (hinvalid : WellScoped 0 φ = false) : ¬ NamesIn γ φ k := by
  rintro ⟨_, hws, _⟩
  rw [hinvalid] at hws
  exact Bool.false_ne_true hws

theorem not_name_of_invalid {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ} {φ : Formula}
    {k : ℕ} (hinvalid : WellScoped 0 φ = false) : ¬ Name γ hγ φ k := by
  intro hname
  exact not_namesIn_of_invalid hinvalid ((name_iff_namesIn hγ φ k).mp hname)

/-- `zeroFormula` names the empty set, equivalently the natural `0`, in every `V_γ`, `ω ≤ γ`. -/
theorem zeroFormula_names_zero {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) :
    Name γ hγ zeroFormula 0 := by
  refine ⟨by decide, ?_⟩
  intro a
  rw [vnNat_zero]
  simp only [zeroFormula, Eval, EvalVar, rankMem]
  constructor
  · intro hno
    rw [ZFSet.eq_empty]
    intro z hz
    have hzV : z ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem a.property hz
    exact hno ⟨⟨z, hzV⟩, hz⟩
  · intro hempty
    rintro ⟨y, hy⟩
    rw [hempty] at hy
    exact ZFSet.notMem_empty y.val hy

/-- The tautology `x = x`. -/
def tautFormula : Formula := .e .x .x

/-- The contradiction `¬ (x = x)`. -/
def contraFormula : Formula := .n (.e .x .x)

private theorem eval_tautFormula {M : Type u} (E : M → M → Prop) {d : ℕ}
    (h : WellScoped d tautFormula = true) (a : M) (env : Fin d → M) :
    Eval E tautFormula h a env := by
  simp only [tautFormula, Eval, EvalVar]

theorem not_name_tautology {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (k : ℕ) :
    ¬ Name γ hγ tautFormula k := by
  rintro ⟨hws, hEval⟩
  let a0 : RankModel γ := ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le hγ 0⟩
  let a1 : RankModel γ := ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le hγ 1⟩
  have h0_eval : Eval rankMem tautFormula hws a0 Fin.elim0 :=
    eval_tautFormula rankMem hws a0 Fin.elim0
  have h1_eval : Eval rankMem tautFormula hws a1 Fin.elim0 :=
    eval_tautFormula rankMem hws a1 Fin.elim0
  have h0 : vnNat.{u} 0 = vnNat.{u} k := (hEval a0).mp h0_eval
  have h1 : vnNat.{u} 1 = vnNat.{u} k := (hEval a1).mp h1_eval
  have h01 : (0 : ℕ) = 1 := vnNat_injective (h0.trans h1.symm)
  exact Nat.zero_ne_one h01

theorem not_namesIn_contradiction (γ : Ordinal.{u}) (k : ℕ) :
    ¬ NamesIn γ contraFormula k := by
  rintro ⟨hkmem, hws, hEval⟩
  let a : RankModel γ := ⟨vnNat.{u} k, hkmem⟩
  have he : Eval rankMem contraFormula hws a Fin.elim0 := (hEval a).mpr rfl
  simp only [contraFormula, Eval, EvalVar] at he
  exact he trivial

theorem not_name_contradiction {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (k : ℕ) :
    ¬ Name γ hγ contraFormula k := by
  intro hname
  exact not_namesIn_contradiction γ k ((name_iff_namesIn hγ contraFormula k).mp hname)

theorem not_namesIn_finite_missing (φ : Formula) (k : ℕ) (hk : 2 ≤ k) :
    ¬ NamesIn (2 : Ordinal.{0}) φ k := by
  rintro ⟨hkmem, _⟩
  rw [vnNat_mem_vonNeumann_iff] at hkmem
  have hk' : (2 : Ordinal.{0}) ≤ (k : Ordinal.{0}) := by exact_mod_cast hk
  exact (not_lt_of_ge hk') hkmem

theorem vOmega_names_zero :
    Name Ordinal.omega0.{0} le_rfl zeroFormula (0 : ℕ) :=
  zeroFormula_names_zero le_rfl

/-! ## Directed regression tests in `V₂` -/

private theorem vnNat_zero_mem_one : vnNat.{u} 0 ∈ vnNat.{u} 1 := by
  rw [vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton]
  exact Or.inr rfl

private theorem vnNat_one_not_mem_zero : vnNat.{u} 1 ∉ vnNat.{u} 0 := by
  rw [vnNat_zero]
  exact ZFSet.notMem_empty _

/-- The empty set as an element of `V₂`. -/
noncomputable def u0 : RankModel (2 : Ordinal.{0}) :=
  ⟨vnNat.{0} 0, by
    rw [vnNat_mem_vonNeumann_iff]
    exact Nat.cast_lt.mpr (by decide : 0 < 2)⟩

/-- The singleton `{∅}` as an element of `V₂`. -/
noncomputable def v1 : RankModel (2 : Ordinal.{0}) :=
  ⟨vnNat.{0} 1, by
    rw [vnNat_mem_vonNeumann_iff]
    exact Nat.cast_lt.mpr (by decide : 1 < 2)⟩

/-- A two-level environment with `v1` newest and `u0` at relative index one. -/
noncomputable def env2 : Fin 2 → RankModel (2 : Ordinal.{0}) :=
  pushEnv v1 (pushEnv u0 Fin.elim0)

/-- The formula `∃ y, y ∈ x`, with code `"qmbzx"`. -/
def hasElemFormula : Formula := .q (.m (.b .z) .x)

theorem hasElemFormula_encode : encode hasElemFormula = "qmbzx".toList := by
  decide

@[simp]
private theorem env2_zero : env2 0 = v1 := rfl

@[simp]
private theorem env2_one : env2 1 = u0 := rfl

theorem v2_mem_dir_true :
    Eval rankMem (.m (.b (.s .z)) (.b .z)) (by decide) u0 env2 := by
  change u0.val ∈ v1.val
  exact vnNat_zero_mem_one

theorem v2_mem_dir_false :
    ¬ Eval rankMem (.m (.b .z) (.b (.s .z))) (by decide) u0 env2 := by
  change v1.val ∈ u0.val → False
  exact vnNat_one_not_mem_zero

theorem v2_mem_dir_true_realize :
    letI : LSet.Structure (RankModel (2 : Ordinal.{0})) := relStruct rankMem
    (translate (.m (.b (.s .z)) (.b .z)) (by decide)).Realize
      (fun _ : Unit => u0) (reverseEnv env2) :=
  (eval_iff_realize rankMem (.m (.b (.s .z)) (.b .z)) (by decide) u0 env2).mp
    v2_mem_dir_true

theorem v2_mem_dir_false_not_realize :
    letI : LSet.Structure (RankModel (2 : Ordinal.{0})) := relStruct rankMem
    ¬ (translate (.m (.b .z) (.b (.s .z))) (by decide)).Realize
      (fun _ : Unit => u0) (reverseEnv env2) := by
  intro hreal
  exact v2_mem_dir_false
    ((eval_iff_realize rankMem (.m (.b .z) (.b (.s .z))) (by decide) u0 env2).mpr hreal)

theorem v2_nestedBound_true :
    Eval rankMem nestedBound (by decide) u0 Fin.elim0 := by
  change ∃ y₁ y₂ : RankModel (2 : Ordinal.{0}), y₁.val ∈ y₂.val
  exact ⟨u0, v1, vnNat_zero_mem_one⟩

theorem v2_freeVar_unshadowed_false :
    ¬ Eval rankMem hasElemFormula (by decide) u0 Fin.elim0 := by
  change (∃ y : RankModel (2 : Ordinal.{0}), y.val ∈ u0.val) → False
  rintro ⟨y, hy⟩
  have hu : u0.val = (∅ : ZFSet.{0}) := vnNat_zero
  rw [hu] at hy
  exact ZFSet.notMem_empty y.val hy

theorem v2_freeVar_unshadowed_true :
    Eval rankMem hasElemFormula (by decide) v1 Fin.elim0 := by
  change ∃ y : RankModel (2 : Ordinal.{0}), y.val ∈ v1.val
  exact ⟨u0, vnNat_zero_mem_one⟩

/-! ## Axiom audit -/

#print axioms hasElemFormula_encode
#print axioms v2_nestedBound_true
#print axioms v2_freeVar_unshadowed_false
#print axioms v2_freeVar_unshadowed_true
#print axioms v2_mem_dir_true
#print axioms v2_mem_dir_false
#print axioms v2_mem_dir_true_realize
#print axioms v2_mem_dir_false_not_realize
#print axioms not_name_tautology
#print axioms not_namesIn_contradiction
#print axioms not_name_contradiction
#print axioms not_namesIn_finite_missing
#print axioms vOmega_names_zero
#print axioms zeroFormula_names_zero
#print axioms namesIn_unique
#print axioms name_unique
#print axioms not_namesIn_of_invalid
#print axioms not_name_of_invalid
#print axioms name_iff_namesIn
#print axioms vnNat_zero
#print axioms vnNat_succ
#print axioms vnNat_injective
#print axioms vnNat_mem_iff
#print axioms rank_vnNat
#print axioms vnNat_mem_vonNeumann_iff
#print axioms vnNat_mem_vonNeumann_of_omega0_le
#print axioms pushEnv_zero
#print axioms pushEnv_succ
#print axioms reverseEnv_reverseEnv
#print axioms reverseEnv_pushEnv
#print axioms relStruct_relMap_two
#print axioms evalVar_eq_realize
#print axioms eval_iff_realize

end Kether
