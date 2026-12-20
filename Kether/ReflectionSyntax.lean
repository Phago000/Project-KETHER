/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Semantics
public import Kether.Binding
public import Mathlib.ModelTheory.ElementaryMaps

/-!
# Reflection syntax and its model-theoretic bridges

This file develops the syntax and semantics of a first-order language with
equality, membership and a distinguished unary predicate `R`, together with
exact bridges to Mathlib's first-order syntax and to the nine-character
Kether object language.  It also defines the reflection scheme `TI` without
postulating it as an axiom.
-/

@[expose] public section

namespace Kether

universe u

open FirstOrder

/-! ## A. Stratified reflection syntax -/

/-- Formulas with `n` free variables, membership, equality, and a unary
predicate symbol `R`. -/
inductive ReflFormula : ℕ → Type where
  | eq    {n : ℕ} (i j : Fin n) : ReflFormula n
  | mem   {n : ℕ} (i j : Fin n) : ReflFormula n
  | predR {n : ℕ} (i : Fin n) : ReflFormula n
  | neg   {n : ℕ} (φ : ReflFormula n) : ReflFormula n
  | conj  {n : ℕ} (φ ψ : ReflFormula n) : ReflFormula n
  | ex    {n : ℕ} (φ : ReflFormula (n + 1)) : ReflFormula n

/-- Sentences are formulas with no free variables. -/
abbrev ReflSentence : Type := ReflFormula 0

/-- Empty-domain-safe falsity. -/
def ReflFormula.bot {n : ℕ} : ReflFormula n :=
  .conj (.ex (.eq (Fin.last n) (Fin.last n)))
    (.neg (.ex (.eq (Fin.last n) (Fin.last n))))

/-- Truth is the negation of falsity. -/
def ReflFormula.top {n : ℕ} : ReflFormula n :=
  .neg .bot

/-- Classical disjunction. -/
def ReflFormula.disj {n : ℕ} (φ ψ : ReflFormula n) : ReflFormula n :=
  .neg (.conj (.neg φ) (.neg ψ))

/-- Classical implication. -/
def ReflFormula.imp {n : ℕ} (φ ψ : ReflFormula n) : ReflFormula n :=
  .neg (.conj φ (.neg ψ))

/-- Classical biconditional. -/
def ReflFormula.iff {n : ℕ} (φ ψ : ReflFormula n) : ReflFormula n :=
  .conj (.imp φ ψ) (.imp ψ φ)

/-- Universal quantification as a derived connective. -/
def ReflFormula.all {n : ℕ} (φ : ReflFormula (n + 1)) : ReflFormula n :=
  .neg (.ex (.neg φ))

/-- Evaluation of reflection formulas in an ambient rank level with predicate
`R`.  The quantification clause appends the new value at the newest free
variable slot. -/
def ReflEval {n : ℕ} (γ : Ordinal.{u}) (R : ZFSet.{u}) :
    ReflFormula n → (Fin n → RankModel γ) → Prop
  | .eq i j, env => (env i).val = (env j).val
  | .mem i j, env => (env i).val ∈ (env j).val
  | .predR i, env => (env i).val ∈ R
  | .neg φ, env => ¬ ReflEval γ R φ env
  | .conj φ ψ, env => ReflEval γ R φ env ∧ ReflEval γ R ψ env
  | .ex φ, env =>
      ∃ x : RankModel γ, ReflEval γ R φ
        (Fin.snoc (α := fun _ => RankModel γ) env x)

/-- Satisfaction of reflection sentences. -/
def ReflSat (γ : Ordinal.{u}) (R : ZFSet.{u}) (σ : ReflSentence) : Prop :=
  ReflEval γ R σ Fin.elim0

@[simp] theorem eval_bot {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.bot (n := n)) env ↔ False := by
  simp [ReflFormula.bot, ReflEval]

@[simp] theorem eval_top {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.top (n := n)) env ↔ True := by
  simp [ReflFormula.top, ReflEval]

@[simp] theorem eval_disj {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (φ ψ : ReflFormula n) (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.disj φ ψ) env ↔
      ReflEval γ R φ env ∨ ReflEval γ R ψ env := by
  classical
  simp only [ReflFormula.disj, ReflEval]
  tauto

@[simp] theorem eval_imp {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (φ ψ : ReflFormula n) (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.imp φ ψ) env ↔
      (ReflEval γ R φ env → ReflEval γ R ψ env) := by
  classical
  simp only [ReflFormula.imp, ReflEval]
  tauto

@[simp] theorem eval_iff {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (φ ψ : ReflFormula n) (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.iff φ ψ) env ↔
      (ReflEval γ R φ env ↔ ReflEval γ R ψ env) := by
  classical
  simp only [ReflFormula.iff, ReflFormula.imp, ReflEval]
  tauto

@[simp] theorem eval_all {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (φ : ReflFormula (n + 1)) (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.all φ) env ↔
      ∀ x : RankModel γ, ReflEval γ R φ (Fin.snoc env x) := by
  classical
  simp [ReflFormula.all, ReflEval]

/-- Syntactic occurrence test for the distinguished predicate `R`. -/
def ReflFormula.IsRFree : {n : ℕ} → ReflFormula n → Bool
  | _, .eq _ _ => true
  | _, .mem _ _ => true
  | _, .predR _ => false
  | _, .neg φ => φ.IsRFree
  | _, .conj φ ψ => φ.IsRFree && ψ.IsRFree
  | _, .ex φ => φ.IsRFree

@[simp] theorem isRFree_bot {n : ℕ} :
    (ReflFormula.bot (n := n)).IsRFree = true := rfl

@[simp] theorem isRFree_top {n : ℕ} :
    (ReflFormula.top (n := n)).IsRFree = true := rfl

theorem isRFree_disj {n : ℕ} {φ ψ : ReflFormula n}
    (hφ : φ.IsRFree = true) (hψ : ψ.IsRFree = true) :
    (ReflFormula.disj φ ψ).IsRFree = true := by
  simp [ReflFormula.disj, ReflFormula.IsRFree, hφ, hψ]

theorem isRFree_imp {n : ℕ} {φ ψ : ReflFormula n}
    (hφ : φ.IsRFree = true) (hψ : ψ.IsRFree = true) :
    (ReflFormula.imp φ ψ).IsRFree = true := by
  simp [ReflFormula.imp, ReflFormula.IsRFree, hφ, hψ]

theorem isRFree_iff {n : ℕ} {φ ψ : ReflFormula n}
    (hφ : φ.IsRFree = true) (hψ : ψ.IsRFree = true) :
    (ReflFormula.iff φ ψ).IsRFree = true := by
  simp [ReflFormula.iff, ReflFormula.imp, ReflFormula.IsRFree, hφ, hψ]

theorem isRFree_all {n : ℕ} {φ : ReflFormula (n + 1)}
    (hφ : φ.IsRFree = true) :
    (ReflFormula.all φ).IsRFree = true := by
  simpa [ReflFormula.all, ReflFormula.IsRFree] using hφ

/-! ## B. Reindexing engine and predicate extensionality -/

/-- Extend a map on `Fin m` to a map on `Fin (m + 1)` by sending the last
variable to the last variable. -/
def liftFin {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun i => (f i).castSucc)

@[simp] theorem liftFin_castSucc {m n : ℕ} (f : Fin m → Fin n) (i : Fin m) :
    liftFin f i.castSucc = (f i).castSucc := by
  simp [liftFin]

@[simp] theorem liftFin_last {m n : ℕ} (f : Fin m → Fin n) :
    liftFin f (Fin.last m) = Fin.last n := by
  simp [liftFin]

theorem snoc_comp_liftFin {α : Type*} {m n : ℕ} (f : Fin m → Fin n)
    (env : Fin n → α) (a : α) :
    ((fun i : Fin (m + 1) =>
        Fin.snoc (α := fun _ => α) env a (liftFin f i)) : Fin (m + 1) → α) =
      (Fin.snoc (α := fun _ => α) (fun i => env (f i)) a : Fin (m + 1) → α) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [liftFin]
  · intro j
    simp [liftFin]

/-- Reindex free variables of a reflection formula. -/
def ReflFormula.reindex {m n : ℕ} (f : Fin m → Fin n) :
    ReflFormula m → ReflFormula n
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .predR i => .predR (f i)
  | .neg φ => .neg (ReflFormula.reindex f φ)
  | .conj φ ψ => .conj (ReflFormula.reindex f φ) (ReflFormula.reindex f ψ)
  | .ex φ => .ex (ReflFormula.reindex (liftFin f) φ)

theorem isRFree_reindex {m n : ℕ} (f : Fin m → Fin n) (φ : ReflFormula m)
    (h : φ.IsRFree = true) :
    (ReflFormula.reindex f φ).IsRFree = true := by
  induction φ generalizing n with
  | eq i j => rfl
  | mem i j => rfl
  | predR i => simp [ReflFormula.IsRFree] at h
  | neg φ ih => simpa [ReflFormula.reindex, ReflFormula.IsRFree] using ih f h
  | conj φ ψ ihφ ihψ =>
      simp only [ReflFormula.reindex, ReflFormula.IsRFree, Bool.and_eq_true] at h ⊢
      exact ⟨ihφ f h.1, ihψ f h.2⟩
  | ex φ ih =>
      simpa [ReflFormula.reindex, ReflFormula.IsRFree] using ih (liftFin f) h

theorem eval_reindex {γ : Ordinal.{u}} {R : ZFSet.{u}} {m n : ℕ}
    (f : Fin m → Fin n) (φ : ReflFormula m) (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.reindex f φ) env ↔
      ReflEval γ R φ (fun i => env (f i)) := by
  induction φ generalizing n with
  | eq i j => rfl
  | mem i j => rfl
  | predR i => rfl
  | neg φ ih => simp [ReflFormula.reindex, ReflEval, ih]
  | conj φ ψ ihφ ihψ => simp [ReflFormula.reindex, ReflEval, ihφ, ihψ]
  | ex φ ih =>
      simp only [ReflFormula.reindex, ReflEval]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have h := (ih (liftFin f) (Fin.snoc env x)).mp hx
        simpa [snoc_comp_liftFin] using h
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have h := (ih (liftFin f) (Fin.snoc env x)).mpr ?_
        · exact h
        · simpa [snoc_comp_liftFin] using hx

/-- Cast a formula between variable spaces. -/
def ReflFormula.castLE {m n : ℕ} (h : m ≤ n) (φ : ReflFormula m) : ReflFormula n :=
  ReflFormula.reindex (Fin.castLE h) φ

@[simp] theorem eval_castLE {γ : Ordinal.{u}} {R : ZFSet.{u}} {m n : ℕ}
    (h : m ≤ n) (φ : ReflFormula m) (env : Fin n → RankModel γ) :
    ReflEval γ R (φ.castLE h) env ↔
      ReflEval γ R φ (fun i => env (Fin.castLE h i)) := by
  simp only [ReflFormula.castLE, eval_reindex]

/-- Regard a sentence as a formula with any number of dummy free variables. -/
def ReflFormula.liftSentence (n : ℕ) (σ : ReflSentence) : ReflFormula n :=
  ReflFormula.reindex (fun i : Fin 0 => Fin.elim0 i) σ

@[simp] theorem eval_liftSentence {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (σ : ReflSentence) (env : Fin n → RankModel γ) :
    ReflEval γ R (σ.liftSentence n) env ↔ ReflEval γ R σ Fin.elim0 := by
  simp only [ReflFormula.liftSentence, eval_reindex]
  have hf : (fun i : Fin 0 => env (Fin.elim0 i)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [hf]

theorem eval_rfree {γ : Ordinal.{u}} {R S : ZFSet.{u}} {n : ℕ}
    (φ : ReflFormula n) (h : φ.IsRFree = true) (env : Fin n → RankModel γ) :
    ReflEval γ R φ env ↔ ReflEval γ S φ env := by
  induction φ with
  | eq i j => rfl
  | mem i j => rfl
  | predR i => simp [ReflFormula.IsRFree] at h
  | neg φ ih =>
      simpa [ReflEval] using not_congr (ih h env)
  | conj φ ψ ihφ ihψ =>
      have hb : φ.IsRFree = true ∧ ψ.IsRFree = true := by
        simpa [ReflFormula.IsRFree, Bool.and_eq_true] using h
      simp [ReflEval, ihφ hb.1 env, ihψ hb.2 env]
  | ex φ ih =>
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, (ih h (Fin.snoc env x)).mp hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (ih h (Fin.snoc env x)).mpr hx⟩

theorem eval_pred_congr {γ : Ordinal.{u}} (R S : ZFSet.{u})
    (h : ∀ x ∈ ZFSet.vonNeumann γ, (x ∈ R ↔ x ∈ S)) :
    ∀ {n : ℕ} (φ : ReflFormula n) (env : Fin n → RankModel γ),
      ReflEval γ R φ env ↔ ReflEval γ S φ env := by
  intro n φ
  induction φ with
  | eq i j => intro env; rfl
  | mem i j => intro env; rfl
  | predR i =>
      intro env
      exact h (env i).val (env i).property
  | neg φ ih =>
      intro env
      simp [ReflEval, ih env]
  | conj φ ψ ihφ ihψ =>
      intro env
      simp [ReflEval, ihφ env, ihψ env]
  | ex φ ih =>
      intro env
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, (ih (Fin.snoc env x)).mp hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (ih (Fin.snoc env x)).mpr hx⟩

/-! ## C. Predicate truncation and rank bounds -/

/-- Restrict a predicate to the rank level `V_α`. -/
def truncPred (R : ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => x ∈ ZFSet.vonNeumann α) R

@[simp] theorem mem_truncPred {R : ZFSet.{u}} {α : Ordinal.{u}} {x : ZFSet.{u}} :
    x ∈ truncPred R α ↔ x ∈ ZFSet.vonNeumann α ∧ x ∈ R := by
  simp [truncPred, and_comm]

theorem truncPred_subset_left (R : ZFSet.{u}) (α : Ordinal.{u}) :
    truncPred R α ⊆ R := by
  intro x hx
  exact (mem_truncPred.mp hx).2

theorem truncPred_subset_vonNeumann (R : ZFSet.{u}) (α : Ordinal.{u}) :
    truncPred R α ⊆ ZFSet.vonNeumann α := by
  intro x hx
  exact (mem_truncPred.mp hx).1

theorem truncPred_eq_self_of_subset {R : ZFSet.{u}} {α : Ordinal.{u}}
    (h : R ⊆ ZFSet.vonNeumann α) :
    truncPred R α = R := by
  ext x
  constructor
  · intro hx
    exact truncPred_subset_left R α hx
  · intro hx
    exact mem_truncPred.mpr ⟨h hx, hx⟩

theorem truncPred_mono {R : ZFSet.{u}} {α β : Ordinal.{u}} (h : α ≤ β) :
    truncPred R α ⊆ truncPred R β := by
  intro x hx
  have hx' := mem_truncPred.mp hx
  exact mem_truncPred.mpr ⟨ZFSet.vonNeumann_subset_of_le h hx'.1, hx'.2⟩

theorem truncPred_mono_right {R S : ZFSet.{u}} {α : Ordinal.{u}}
    (h : R ⊆ S) : truncPred R α ⊆ truncPred S α := by
  intro x hx
  have hx' := mem_truncPred.mp hx
  exact mem_truncPred.mpr ⟨hx'.1, h hx'.2⟩

theorem truncPred_truncPred_of_le {R : ZFSet.{u}} {α β : Ordinal.{u}}
    (h : α ≤ β) : truncPred (truncPred R β) α = truncPred R α := by
  ext x
  simp only [mem_truncPred]
  constructor
  · rintro ⟨hxα, _, hxR⟩
    exact ⟨hxα, hxR⟩
  · rintro ⟨hxα, hxR⟩
    exact ⟨hxα, ZFSet.vonNeumann_subset_of_le h hxα, hxR⟩

theorem truncPred_sep_of_le {α β : Ordinal.{u}} (h : α ≤ β)
    (P : ZFSet.{u} → Prop) :
    truncPred (ZFSet.sep P (ZFSet.vonNeumann β)) α =
      ZFSet.sep P (ZFSet.vonNeumann α) := by
  ext x
  simp only [mem_truncPred, ZFSet.mem_sep]
  constructor
  · rintro ⟨hxα, _, hp⟩
    exact ⟨hxα, hp⟩
  · rintro ⟨hxα, hp⟩
    exact ⟨hxα, ZFSet.vonNeumann_subset_of_le h hxα, hp⟩

theorem subset_vonNeumann_iff_mem_add_one {R : ZFSet.{u}} {γ : Ordinal.{u}} :
    R ⊆ ZFSet.vonNeumann γ ↔ R ∈ ZFSet.vonNeumann (γ + 1) := by
  rw [ZFSet.vonNeumann_add_one, ZFSet.mem_powerset]

theorem truncPred_mem_vonNeumann_add_one (R : ZFSet.{u}) (α : Ordinal.{u}) :
    truncPred R α ∈ ZFSet.vonNeumann (α + 1) := by
  exact subset_vonNeumann_iff_mem_add_one.mp (truncPred_subset_vonNeumann R α)

@[simp] theorem sat_truncPred_self {γ : Ordinal.{u}} {R : ZFSet.{u}}
    (σ : ReflSentence) :
    ReflSat γ R σ ↔ ReflSat γ (truncPred R γ) σ := by
  unfold ReflSat
  refine eval_pred_congr R (truncPred R γ) ?_ σ Fin.elim0
  intro x hx
  rw [mem_truncPred]
  exact ⟨fun hxR => ⟨hx, hxR⟩, fun h => h.2⟩

/-! ## D. The Mathlib first-order language `LRefl` -/

/-- Relation symbols of the reflection language: membership and the unary
predicate symbol. -/
inductive LReflRel : ℕ → Type where
  | mem : LReflRel 2
  | predR : LReflRel 1

/-- The reflection language with equality, membership and a unary predicate. -/
def LRefl : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations := LReflRel

/-- A rank model equipped with a distinguished predicate, kept in a separate
wrapper so that no structure instance is registered on `RankModel`. -/
@[ext] structure ReflModel (γ : Ordinal.{u}) (R : ZFSet.{u}) where
  elem : RankModel γ

/-- The `LRefl` structure on the wrapper `ReflModel`. -/
instance reflModelStructure (γ : Ordinal.{u}) (R : ZFSet.{u}) :
    LRefl.Structure (ReflModel γ R) where
  funMap {_} f := nomatch f
  RelMap {n} r xs :=
    match n, r with
    | _, .mem => (xs 0).elem.val ∈ (xs 1).elem.val
    | _, .predR => (xs 0).elem.val ∈ R

def bfNot {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) : L.BoundedFormula α n :=
  φ.not

def bfConj {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula α n) : L.BoundedFormula α n :=
  φ ⊓ ψ

def bfEx {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  φ.ex

@[simp] theorem realize_bfNot {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    {M : Type*} [L.Structure M] (φ : L.BoundedFormula α n) (v : α → M)
    (xs : Fin n → M) :
    (bfNot φ).Realize v xs ↔ ¬ φ.Realize v xs := by
  rfl

@[simp] theorem realize_bfConj {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    {M : Type*} [L.Structure M] (φ ψ : L.BoundedFormula α n) (v : α → M)
    (xs : Fin n → M) :
    (bfConj φ ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := by
  simp [bfConj]

@[simp] theorem realize_bfEx {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    {M : Type*} [L.Structure M] (φ : L.BoundedFormula α (n + 1)) (v : α → M)
    (xs : Fin n → M) :
    (bfEx φ).Realize v xs ↔ ∃ x : M, φ.Realize v (Fin.snoc xs x) := by
  rw [bfEx]
  exact FirstOrder.Language.BoundedFormula.realize_ex

/-- Convert an `LRefl` term (with variables in `Empty ⊕ Fin n`) back to a
free-variable index. -/
def reflTermToFin {n : ℕ} : LRefl.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => nomatch e
  | .var (.inr i) => i
  | .func f _ => nomatch f

theorem realize_reflTermToFin {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (t : LRefl.Term (Empty ⊕ Fin n)) (env : Fin n → ReflModel γ R) :
    t.realize (Sum.elim Empty.elim env) = env (reflTermToFin t) := by
  induction t with
  | var v =>
      cases v with
      | inl e => cases e
      | inr i => rfl
  | func f _ => cases f

theorem snoc_mk_reflModel {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (env : Fin n → ReflModel γ R) (x : ReflModel γ R) :
    (fun i : Fin (n + 1) =>
        (Fin.snoc (α := fun _ => ReflModel γ R) env x i).elem) =
      (Fin.snoc (fun i => (env i).elem) x.elem : Fin (n + 1) → RankModel γ) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

theorem snoc_reflModel {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (env : Fin n → RankModel γ) (x : RankModel γ) :
    (Fin.snoc (α := fun _ => ReflModel γ R)
      (fun i => (⟨env i⟩ : ReflModel γ R)) (⟨x⟩ : ReflModel γ R)) =
      (fun i => (⟨Fin.snoc (α := fun _ => RankModel γ) env x i⟩ :
        ReflModel γ R)) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Translate an `LRefl` bounded formula into reflection syntax. -/
def ofLRefl {n : ℕ} : LRefl.BoundedFormula Empty n → ReflFormula n
  | .falsum => .bot
  | .equal t u => .eq (reflTermToFin t) (reflTermToFin u)
  | .rel r ts =>
      match r with
      | .mem => .mem (reflTermToFin (ts 0)) (reflTermToFin (ts 1))
      | .predR => .predR (reflTermToFin (ts 0))
  | .imp φ ψ => .imp (ofLRefl φ) (ofLRefl ψ)
  | .all φ => .all (ofLRefl φ)

private theorem eval_ofLRefl_equal {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (t u : LRefl.Term (Empty ⊕ Fin n)) (env : Fin n → ReflModel γ R) :
    ReflEval γ R (ofLRefl (.equal t u)) (fun i => (env i).elem) ↔
      (.equal t u : LRefl.BoundedFormula Empty n).Realize Empty.elim env := by
  simp only [ofLRefl, ReflEval, FirstOrder.Language.BoundedFormula.Realize,
    realize_reflTermToFin]
  constructor
  · intro h; exact ReflModel.ext (Subtype.ext h)
  · intro h; exact congrArg (fun x : ReflModel γ R => x.elem.val) h

private theorem eval_ofLRefl_rel_mem {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (ts : Fin 2 → LRefl.Term (Empty ⊕ Fin n)) (env : Fin n → ReflModel γ R) :
    ReflEval γ R (ofLRefl (.rel LReflRel.mem ts)) (fun i => (env i).elem) ↔
      (.rel LReflRel.mem ts : LRefl.BoundedFormula Empty n).Realize Empty.elim env := by
  simp only [ofLRefl, ReflEval, FirstOrder.Language.BoundedFormula.Realize,
    realize_reflTermToFin]
  change (env (reflTermToFin (ts 0))).elem.val ∈
      (env (reflTermToFin (ts 1))).elem.val ↔
    (env (reflTermToFin (ts 0))).elem.val ∈
      (env (reflTermToFin (ts 1))).elem.val
  rfl

private theorem eval_ofLRefl_rel_predR {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (ts : Fin 1 → LRefl.Term (Empty ⊕ Fin n)) (env : Fin n → ReflModel γ R) :
    ReflEval γ R (ofLRefl (.rel LReflRel.predR ts)) (fun i => (env i).elem) ↔
      (.rel LReflRel.predR ts : LRefl.BoundedFormula Empty n).Realize Empty.elim env := by
  simp only [ofLRefl, ReflEval, FirstOrder.Language.BoundedFormula.Realize,
    realize_reflTermToFin]
  change (env (reflTermToFin (ts 0))).elem.val ∈ R ↔
    (env (reflTermToFin (ts 0))).elem.val ∈ R
  rfl

private theorem eval_ofLRefl_imp {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (φ ψ : LRefl.BoundedFormula Empty n) (env : Fin n → ReflModel γ R)
    (hφ : ReflEval γ R (ofLRefl φ) (fun i => (env i).elem) ↔
      φ.Realize Empty.elim env)
    (hψ : ReflEval γ R (ofLRefl ψ) (fun i => (env i).elem) ↔
      ψ.Realize Empty.elim env) :
    ReflEval γ R (ofLRefl (.imp φ ψ)) (fun i => (env i).elem) ↔
      (.imp φ ψ : LRefl.BoundedFormula Empty n).Realize Empty.elim env := by
  simp only [ofLRefl, eval_imp]
  simp only [FirstOrder.Language.BoundedFormula.Realize]
  constructor
  · intro h hA; exact hψ.mp (h (hφ.mpr hA))
  · intro h hA; exact hψ.mpr (h (hφ.mp hA))

private theorem eval_ofLRefl_all {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (φ : LRefl.BoundedFormula Empty (n + 1)) (env : Fin n → ReflModel γ R)
    (ih : ∀ env : Fin (n + 1) → ReflModel γ R,
      ReflEval γ R (ofLRefl φ) (fun i => (env i).elem) ↔
        φ.Realize Empty.elim env) :
    ReflEval γ R (ofLRefl (.all φ)) (fun i => (env i).elem) ↔
      (.all φ : LRefl.BoundedFormula Empty n).Realize Empty.elim env := by
  simp only [ofLRefl, eval_all]
  simp only [FirstOrder.Language.BoundedFormula.Realize]
  constructor
  · intro h a
    exact (ih (Fin.snoc env a)).mp (by simpa [snoc_mk_reflModel] using h a.elem)
  · intro h x
    let xr : ReflModel γ R := ⟨x⟩
    have h' := (ih (Fin.snoc env xr)).mpr (h xr)
    simpa [snoc_mk_reflModel] using h'

theorem eval_ofLRefl_iff {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (φ : LRefl.BoundedFormula Empty n) (env : Fin n → ReflModel γ R) :
    ReflEval γ R (ofLRefl φ) (fun i => (env i).elem) ↔
      φ.Realize Empty.elim env := by
  induction φ with
  | falsum =>
      change ReflEval γ R ReflFormula.bot (fun i => (env i).elem) ↔ False
      simp
  | equal t u => exact eval_ofLRefl_equal t u env
  | rel r ts =>
      cases r with
      | mem => exact eval_ofLRefl_rel_mem ts env
      | predR => exact eval_ofLRefl_rel_predR ts env
  | imp φ ψ ihφ ihψ => exact eval_ofLRefl_imp φ ψ env (ihφ env) (ihψ env)
  | all φ ih => exact eval_ofLRefl_all φ env ih

theorem sat_ofLRefl_iff {γ : Ordinal.{u}} {R : ZFSet.{u}}
    (φ : LRefl.Sentence) :
    ReflSat γ R (ofLRefl φ) ↔
      FirstOrder.Language.Sentence.Realize (M := ReflModel γ R) φ := by
  have h := eval_ofLRefl_iff φ (Fin.elim0 : Fin 0 → ReflModel γ R)
  have hx : (fun i : Fin 0 => (Fin.elim0 i : ReflModel γ R).elem) =
      (Fin.elim0 : Fin 0 → RankModel γ) := by
    funext i
    exact Fin.elim0 i
  have hv : (Empty.elim : Empty → ReflModel γ R) =
      (default : Empty → ReflModel γ R) := by
    funext e
    exact Empty.elim e
  have hd : (Fin.elim0 : Fin 0 → ReflModel γ R) =
      (default : Fin 0 → ReflModel γ R) := by
    funext i
    exact Fin.elim0 i
  rw [hx, hv, hd] at h
  simpa [ReflSat, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize] using h

/-- Translate reflection syntax to an `LRefl` bounded formula. -/
def toLRefl {n : ℕ} : ReflFormula n → LRefl.BoundedFormula Empty n
  | .eq i j => .equal (.var (Sum.inr i)) (.var (Sum.inr j))
  | .mem i j => .rel .mem ![.var (Sum.inr i), .var (Sum.inr j)]
  | .predR i => .rel .predR ![.var (Sum.inr i)]
  | .neg φ => bfNot (toLRefl φ)
  | .conj φ ψ => bfConj (toLRefl φ) (toLRefl ψ)
  | .ex φ => bfEx (toLRefl φ)

theorem realize_toLRefl_iff {γ : Ordinal.{u}} {R : ZFSet.{u}} {n : ℕ}
    (φ : ReflFormula n) (env : Fin n → RankModel γ) :
    ReflEval γ R φ env ↔
      (toLRefl φ).Realize Empty.elim (fun i => (⟨env i⟩ : ReflModel γ R)) := by
  induction φ with
  | eq i j =>
      simp only [toLRefl, ReflEval, FirstOrder.Language.BoundedFormula.Realize]
      constructor
      · intro h; exact ReflModel.ext (Subtype.ext h)
      · intro h; exact congrArg (fun x : ReflModel γ R => x.elem.val) h
  | mem i j =>
      simp only [toLRefl, ReflEval, FirstOrder.Language.BoundedFormula.Realize]
      change (env i).val ∈ (env j).val ↔ (env i).val ∈ (env j).val
      rfl
  | predR i =>
      simp only [toLRefl, ReflEval, FirstOrder.Language.BoundedFormula.Realize]
      change (env i).val ∈ R ↔ (env i).val ∈ R
      rfl
  | neg φ ih => simp [toLRefl, ReflEval, ih env]
  | conj φ ψ ihφ ihψ => simp [toLRefl, ReflEval, ihφ env, ihψ env]
  | ex φ ih =>
      simp only [toLRefl, ReflEval]
      rw [realize_bfEx]; constructor
      · rintro ⟨x, hx⟩
        refine ⟨⟨x⟩, ?_⟩
        simpa [snoc_reflModel env x] using (ih (Fin.snoc env x)).mp hx
      · rintro ⟨x, hx⟩
        cases x with
        | mk xe => exact ⟨xe, (ih (Fin.snoc env xe)).mpr (by
            simpa [snoc_reflModel env xe] using hx)⟩

theorem realize_toLRefl_sentence_iff {γ : Ordinal.{u}} {R : ZFSet.{u}}
    (σ : ReflSentence) :
    ReflSat γ R σ ↔
      FirstOrder.Language.Sentence.Realize (M := ReflModel γ R) (toLRefl σ) := by
  have h := realize_toLRefl_iff (γ := γ) (R := R) (n := 0) σ Fin.elim0
  have hv : (Empty.elim : Empty → ReflModel γ R) =
      (default : Empty → ReflModel γ R) := by
    funext e
    exact Empty.elim e
  have hx : (fun i : Fin 0 => (⟨Fin.elim0 i⟩ : ReflModel γ R)) =
      (default : Fin 0 → ReflModel γ R) := by
    funext i
    exact Fin.elim0 i
  rw [hv, hx] at h
  simpa [ReflSat, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize] using h

/-! ## E. The pure membership language `LSet` -/

/-- Convert an `LSet` term to a free-variable index. -/
def setTermToFin {n : ℕ} : LSet.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => nomatch e
  | .var (.inr i) => i
  | .func f _ => nomatch f

theorem realize_setTermToFin {γ : Ordinal.{u}} {n : ℕ}
    (t : LSet.Term (Empty ⊕ Fin n)) (env : Fin n → RankModel γ) :
    (letI : LSet.Structure (RankModel γ) := relStruct rankMem
     t.realize (Sum.elim Empty.elim env) = env (setTermToFin t)) := by
  let : LSet.Structure (RankModel γ) := relStruct rankMem
  induction t with
  | var v =>
      cases v with
      | inl e => cases e
      | inr i => rfl
  | func f _ => cases f

/-- Translate a pure-membership bounded formula into reflection syntax. -/
def ofLSet {n : ℕ} : LSet.BoundedFormula Empty n → ReflFormula n
  | .falsum => .bot
  | .equal t u => .eq (setTermToFin t) (setTermToFin u)
  | .rel (l := l) r ts =>
      match l with
      | 0 => nomatch r
      | 1 => nomatch r
      | 2 => .mem (setTermToFin (ts 0)) (setTermToFin (ts 1))
      | _ + 3 => nomatch r
  | .imp φ ψ => .imp (ofLSet φ) (ofLSet ψ)
  | .all φ => .all (ofLSet φ)

theorem lset_arity_eq_two {l : ℕ} (r : LSet.Relations l) : l = 2 := by
  cases l with
  | zero => nomatch r
  | succ l =>
      cases l with
      | zero => nomatch r
      | succ l =>
          cases l with
          | zero => rfl
          | succ l => nomatch r

theorem isRFree_ofLSet {n : ℕ} (φ : LSet.BoundedFormula Empty n) :
    (ofLSet φ).IsRFree = true := by
  induction φ with
  | falsum => rfl
  | equal t u => rfl
  | rel r ts =>
      rename_i l
      have hl : l = 2 := lset_arity_eq_two r
      subst hl
      cases r
      rfl
  | imp φ ψ ihφ ihψ =>
      exact isRFree_imp ihφ ihψ
  | all φ ih =>
      exact isRFree_all ih

private theorem eval_ofLSet_equal {γ : Ordinal.{u}} {n : ℕ}
    (t u : LSet.Term (Empty ⊕ Fin n)) (env : Fin n → RankModel γ) :
    ReflEval γ ∅ (ofLSet (.equal t u)) env ↔
      (letI : LSet.Structure (RankModel γ) := relStruct rankMem
       (.equal t u : LSet.BoundedFormula Empty n).Realize Empty.elim env) := by
  let : LSet.Structure (RankModel γ) := relStruct rankMem
  simp only [ofLSet, ReflEval, FirstOrder.Language.BoundedFormula.Realize,
    realize_setTermToFin]
  exact Subtype.ext_iff.symm

theorem eval_ofLSet_iff {γ : Ordinal.{u}} {n : ℕ}
    (φ : LSet.BoundedFormula Empty n) (env : Fin n → RankModel γ) :
    ReflEval γ ∅ (ofLSet φ) env ↔
      (letI : LSet.Structure (RankModel γ) := relStruct rankMem
       φ.Realize Empty.elim env) := by
  let : LSet.Structure (RankModel γ) := relStruct rankMem
  induction φ with
  | falsum => change ReflEval γ ∅ ReflFormula.bot env ↔ False; simp
  | equal t u => exact eval_ofLSet_equal t u env
  | rel r ts =>
      rename_i l
      have hl : l = 2 := lset_arity_eq_two r
      subst hl; cases r
      simp [ofLSet, ReflEval, FirstOrder.Language.BoundedFormula.Realize,
        realize_setTermToFin, rankMem]
  | imp φ ψ ihφ ihψ =>
      simp only [ofLSet, eval_imp, FirstOrder.Language.BoundedFormula.Realize]
      constructor
      · intro h hA; exact (ihψ env).mp (h ((ihφ env).mpr hA))
      · intro h hA; exact (ihψ env).mpr (h ((ihφ env).mp hA))
  | all φ ih =>
      simp only [ofLSet, eval_all, FirstOrder.Language.BoundedFormula.Realize]
      constructor
      · intro h a; exact (ih (Fin.snoc env a)).mp (h a)
      · intro h a; exact (ih (Fin.snoc env a)).mpr (h a)

/-- Translate reflection syntax into the pure membership language.  The
predicate branch is mapped to falsity; the theorem below is stated only for
`R`-free formulas. -/
def toLSet {n : ℕ} : ReflFormula n → LSet.BoundedFormula Empty n
  | .eq i j => .equal (.var (Sum.inr i)) (.var (Sum.inr j))
  | .mem i j =>
      FirstOrder.Language.BoundedFormula.rel (L := LSet) (l := 2)
        (() : LSet.Relations 2) ![.var (Sum.inr i), .var (Sum.inr j)]
  | .predR _ => .falsum
  | .neg φ => bfNot (toLSet φ)
  | .conj φ ψ => bfConj (toLSet φ) (toLSet ψ)
  | .ex φ => bfEx (toLSet φ)

theorem realize_toLSet_iff {γ : Ordinal.{u}} {n : ℕ}
    (φ : ReflFormula n) (h : φ.IsRFree = true) (env : Fin n → RankModel γ) :
    (letI : LSet.Structure (RankModel γ) := relStruct rankMem
     (toLSet φ).Realize Empty.elim env) ↔ ReflEval γ ∅ φ env := by
  let : LSet.Structure (RankModel γ) := relStruct rankMem
  induction φ with
  | eq i j =>
      simp only [toLSet, ReflEval, FirstOrder.Language.BoundedFormula.Realize]
      exact Subtype.ext_iff
  | mem i j =>
      simp [toLSet, ReflEval, FirstOrder.Language.BoundedFormula.Realize, rankMem]
  | predR i => simp [ReflFormula.IsRFree] at h
  | neg φ ih =>
      simp [toLSet, ReflEval, ih h]
  | conj φ ψ ihφ ihψ =>
      have hb : φ.IsRFree = true ∧ ψ.IsRFree = true := by
        simpa [ReflFormula.IsRFree, Bool.and_eq_true] using h
      simp [toLSet, ReflEval, ihφ hb.1, ihψ hb.2]
  | ex φ ih =>
      simp only [toLSet, ReflEval]
      rw [realize_bfEx]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, (ih h (Fin.snoc env x)).mp hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (ih h (Fin.snoc env x)).mpr hx⟩

theorem eval_ofLSet_sentence_iff {γ : Ordinal.{u}} (φ : LSet.Sentence) :
    ReflSat γ ∅ (ofLSet φ) ↔
      (letI : LSet.Structure (RankModel γ) := relStruct rankMem
       FirstOrder.Language.Sentence.Realize (M := RankModel γ) φ) := by
  let : LSet.Structure (RankModel γ) := relStruct rankMem
  have h := eval_ofLSet_iff (γ := γ) (n := 0) φ Fin.elim0
  have hv : (Empty.elim : Empty → RankModel γ) = default := by
    funext e
    exact Empty.elim e
  have hx : (Fin.elim0 : Fin 0 → RankModel γ) = default := by
    funext i
    exact Fin.elim0 i
  rw [hv, hx] at h
  simpa [ReflSat, hx, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize] using h

theorem realize_toLSet_sentence_iff {γ : Ordinal.{u}} (σ : ReflSentence)
    (hσ : σ.IsRFree = true) :
    (letI : LSet.Structure (RankModel γ) := relStruct rankMem
     FirstOrder.Language.Sentence.Realize (M := RankModel γ) (toLSet σ)) ↔
      ReflSat γ ∅ σ := by
  let : LSet.Structure (RankModel γ) := relStruct rankMem
  have h := realize_toLSet_iff (γ := γ) (n := 0) σ hσ Fin.elim0
  have hv : (Empty.elim : Empty → RankModel γ) = default := by
    funext e
    exact Empty.elim e
  have hx : (Fin.elim0 : Fin 0 → RankModel γ) = default := by
    funext i
    exact Fin.elim0 i
  rw [hv, hx] at h
  simpa [ReflSat, hx, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize] using h

/-- Elementarily equivalent rank models are exactly those agreeing on all
`R`-free reflection sentences.  This covers empty rank models. -/
theorem elementaryEquiv_iff_rfree (α β : Ordinal.{u}) :
    letI : LSet.Structure (RankModel α) := relStruct rankMem
    letI : LSet.Structure (RankModel β) := relStruct rankMem
    FirstOrder.Language.ElementarilyEquivalent LSet (RankModel α) (RankModel β) ↔
    ∀ σ : ReflSentence, σ.IsRFree = true →
      (ReflSat α ∅ σ ↔ ReflSat β ∅ σ) := by
  let : LSet.Structure (RankModel α) := relStruct rankMem
  let : LSet.Structure (RankModel β) := relStruct rankMem
  rw [FirstOrder.Language.elementarilyEquivalent_iff]
  constructor
  · intro h σ hσ
    have hα := eval_ofLSet_sentence_iff (γ := α) (toLSet σ)
    have hβ := eval_ofLSet_sentence_iff (γ := β) (toLSet σ)
    have hσ' := h (toLSet σ)
    rw [← realize_toLSet_sentence_iff σ hσ]
    rw [hσ']
    rw [realize_toLSet_sentence_iff σ hσ]
  · intro h φ
    have hφ := isRFree_ofLSet φ
    have hα := eval_ofLSet_sentence_iff (γ := α) φ
    have hβ := eval_ofLSet_sentence_iff (γ := β) φ
    rw [← hα, h (ofLSet φ) hφ, hβ]

/-! ## F. Two bridges to the nine-character object language -/

/-- The free variable `x` is the only variable forbidden in a closed
formula. -/
def varNoX : Var → Bool
  | .x => false
  | .b _ => true

/-- Syntactic check that a formula has no occurrence of the free variable
`x`. -/
def NoFreeX : Formula → Bool
  | .e u v => varNoX u && varNoX v
  | .m u v => varNoX u && varNoX v
  | .n φ => NoFreeX φ
  | .c φ ψ => NoFreeX φ && NoFreeX ψ
  | .q φ => NoFreeX φ

@[simp] theorem varNoX_x : varNoX .x = false := rfl
@[simp] theorem varNoX_b (i : Index) : varNoX (.b i) = true := rfl

/-- Convert an open-language variable to a slot in `Fin (d + 1)`, where slot
zero is the distinguished `x`. -/
def openVarToFin (d : ℕ) (v : Var) (hv : WellScopedVar d v = true) :
    Fin (d + 1) :=
  match v with
  | .x => 0
  | .b i =>
      (Fin.rev ⟨Index.toNat i, by
        simpa [WellScopedVar] using of_decide_eq_true hv⟩).succ

/-- Convert a closed-language bound variable to a slot in `Fin d`. -/
def closedVarToFin (d : ℕ) (v : Var) (hv : WellScopedVar d v = true)
    (hnx : varNoX v = true) : Fin d :=
  match v with
  | .x => by simp [varNoX] at hnx
  | .b i =>
      Fin.rev ⟨Index.toNat i, by
        simpa [WellScopedVar] using of_decide_eq_true hv⟩

/-- Convert a reflection variable index back to a unary de Bruijn index. -/
def finToIndex {n : ℕ} (i : Fin n) : Index :=
  Index.ofNat (Fin.rev i).val

theorem evalVar_openVarToFin {γ : Ordinal.{u}} {d : ℕ} (v : Var)
    (hv : WellScopedVar d v = true) (a : RankModel γ)
    (env : Fin d → RankModel γ) :
    (Fin.cases (motive := fun _ => RankModel γ) a (reverseEnv env))
        (openVarToFin d v hv) =
      EvalVar v hv a env := by
  cases v with
  | x => simp [openVarToFin, EvalVar]
  | b i =>
      simp only [openVarToFin, Fin.cases_succ, EvalVar]
      simp only [reverseEnv, Fin.rev_rev]

theorem evalVar_closedVarToFin {γ : Ordinal.{u}} {d : ℕ} (v : Var)
    (hv : WellScopedVar d v = true) (hnx : varNoX v = true)
    (a : RankModel γ) (env : Fin d → RankModel γ) :
    (reverseEnv env) (closedVarToFin d v hv hnx) = EvalVar v hv a env := by
  cases v with
  | x => simp [varNoX] at hnx
  | b i =>
      simp only [closedVarToFin, EvalVar]
      simp only [reverseEnv, Fin.rev_rev]

theorem snoc_finCases_reverseEnv {M : Type*} {d : ℕ} (a : M)
    (env : Fin d → M) (x : M) :
    (Fin.snoc (α := fun _ => M)
      (Fin.cases (motive := fun _ => M) a (reverseEnv env)) x :
        Fin (d + 2) → M) =
      Fin.cases (motive := fun _ => M) a (reverseEnv (pushEnv x env)) := by
  rw [reverseEnv_pushEnv]
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    conv_rhs => rw [← Fin.succ_last d, Fin.cases_succ, Fin.snoc_last]
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k
      rw [Fin.snoc_castSucc, Fin.cases_succ, Fin.castSucc_succ,
        Fin.cases_succ, Fin.snoc_castSucc]

/-- Layer 1: translate an open formula at depth `d` to a reflection formula
with one distinguished free slot `x`. -/
def ofFormula (d : ℕ) : (φ : Formula) → WellScoped d φ = true →
    ReflFormula (d + 1)
  | .e u v, h =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa [WellScoped] using h
      .eq (openVarToFin d u h'.1) (openVarToFin d v h'.2)
  | .m u v, h =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa [WellScoped] using h
      .mem (openVarToFin d u h'.1) (openVarToFin d v h'.2)
  | .n φ, h =>
      .neg (ofFormula d φ (by simpa [WellScoped] using h))
  | .c φ ψ, h =>
      let h' : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa [WellScoped] using h
      .conj (ofFormula d φ h'.1) (ofFormula d ψ h'.2)
  | .q φ, h =>
      .ex (ofFormula (d + 1) φ (by simpa [WellScoped] using h))

theorem isRFree_ofFormula : ∀ {d : ℕ} {φ : Formula} (h : WellScoped d φ = true),
    (ofFormula d φ h).IsRFree = true := by
  intro d φ
  induction φ generalizing d with
  | e u v => intro h; rfl
  | m u v => intro h; rfl
  | n φ ih =>
      intro h
      simpa [ofFormula, ReflFormula.IsRFree] using
        ih (by simpa [WellScoped] using h)
  | c φ ψ ihφ ihψ =>
      intro h
      let h' : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa [WellScoped] using h
      simpa [ofFormula, ReflFormula.IsRFree] using
        And.intro (ihφ h'.1) (ihψ h'.2)
  | q φ ih =>
      intro h
      simpa [ofFormula, ReflFormula.IsRFree] using
        ih (by simpa [WellScoped] using h)

theorem eval_ofFormula_iff {γ : Ordinal.{u}} {R : ZFSet.{u}} {d : ℕ}
    (φ : Formula) (h : WellScoped d φ = true) (a : RankModel γ)
    (env : Fin d → RankModel γ) :
    ReflEval γ R (ofFormula d φ h)
        (Fin.cases (motive := fun _ => RankModel γ) a (reverseEnv env)) ↔
      Eval rankMem φ h a env := by
  induction φ generalizing d with
  | e u v =>
      simp only [ofFormula, ReflEval, Eval, evalVar_openVarToFin]
      exact Subtype.ext_iff.symm
  | m u v =>
      simp only [ofFormula, ReflEval, Eval, evalVar_openVarToFin, rankMem]
  | n φ ih =>
      have hφ : WellScoped d φ = true := by simpa [WellScoped] using h
      simp only [ofFormula, ReflEval, Eval]
      exact not_congr (ih hφ env)
  | c φ ψ ihφ ihψ =>
      let h' : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa [WellScoped] using h
      simp only [ofFormula, ReflEval, Eval]
      exact and_congr (ihφ h'.1 env) (ihψ h'.2 env)
  | q φ ih =>
      have hφ : WellScoped (d + 1) φ = true := by simpa [WellScoped] using h
      simp only [ofFormula, ReflEval, Eval]
      apply exists_congr; intro x
      rw [snoc_finCases_reverseEnv]
      exact ih hφ (pushEnv x env)

/-- Layer 2: translate an `x`-free formula at depth `d` to a reflection
formula with exactly `d` free slots. -/
def ofClosedFormula (d : ℕ) : (φ : Formula) → (h : WellScoped d φ = true) →
    NoFreeX φ = true → ReflFormula d
  | .e u v, h, hnx =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa [WellScoped] using h
      let hn : varNoX u = true ∧ varNoX v = true := by
        simpa [NoFreeX, Bool.and_eq_true] using hnx
      .eq (closedVarToFin d u h'.1 hn.1) (closedVarToFin d v h'.2 hn.2)
  | .m u v, h, hnx =>
      let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
        simpa [WellScoped] using h
      let hn : varNoX u = true ∧ varNoX v = true := by
        simpa [NoFreeX, Bool.and_eq_true] using hnx
      .mem (closedVarToFin d u h'.1 hn.1) (closedVarToFin d v h'.2 hn.2)
  | .n φ, h, hnx =>
      .neg (ofClosedFormula d φ (by simpa [WellScoped] using h) hnx)
  | .c φ ψ, h, hnx =>
      let h' : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa [WellScoped] using h
      let hn : NoFreeX φ = true ∧ NoFreeX ψ = true := by
        simpa [NoFreeX, Bool.and_eq_true] using hnx
      .conj (ofClosedFormula d φ h'.1 hn.1) (ofClosedFormula d ψ h'.2 hn.2)
  | .q φ, h, hnx =>
      .ex (ofClosedFormula (d + 1) φ (by simpa [WellScoped] using h) hnx)

theorem isRFree_ofClosedFormula : ∀ {d : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) (hnx : NoFreeX φ = true),
    (ofClosedFormula d φ h hnx).IsRFree = true := by
  intro d φ
  induction φ generalizing d with
  | e u v => intro h hnx; rfl
  | m u v => intro h hnx; rfl
  | n φ ih =>
      intro h hnx
      simpa [ofClosedFormula, ReflFormula.IsRFree] using
        ih (by simpa [WellScoped] using h) hnx
  | c φ ψ ihφ ihψ =>
      intro h hnx
      let h' : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa [WellScoped] using h
      let hn : NoFreeX φ = true ∧ NoFreeX ψ = true := by
        simpa [NoFreeX, Bool.and_eq_true] using hnx
      simpa [ofClosedFormula, ReflFormula.IsRFree] using
        And.intro (ihφ h'.1 hn.1) (ihψ h'.2 hn.2)
  | q φ ih =>
      intro h hnx
      simpa [ofClosedFormula, ReflFormula.IsRFree] using
        ih (by simpa [WellScoped] using h) hnx

private theorem eval_ofClosedFormula_eq {γ : Ordinal.{u}} {R : ZFSet.{u}} {d : ℕ}
    (u v : Var) (h : WellScoped d (.e u v) = true)
    (hnx : NoFreeX (.e u v) = true) (a : RankModel γ)
    (env : Fin d → RankModel γ) :
    ReflEval γ R (ofClosedFormula d (.e u v) h hnx) (reverseEnv env) ↔
      Eval rankMem (.e u v) h a env := by
  simp only [ofClosedFormula, ReflEval, Eval]
  let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
    simpa [WellScoped] using h
  let hn : varNoX u = true ∧ varNoX v = true := by
    simpa [NoFreeX, Bool.and_eq_true] using hnx
  change (reverseEnv env (closedVarToFin d u h'.1 hn.1)).val =
      (reverseEnv env (closedVarToFin d v h'.2 hn.2)).val ↔
    EvalVar u h'.1 a env = EvalVar v h'.2 a env
  rw [evalVar_closedVarToFin u h'.1 hn.1 a env,
    evalVar_closedVarToFin v h'.2 hn.2 a env]
  exact Subtype.ext_iff.symm

private theorem eval_ofClosedFormula_mem {γ : Ordinal.{u}} {R : ZFSet.{u}} {d : ℕ}
    (u v : Var) (h : WellScoped d (.m u v) = true)
    (hnx : NoFreeX (.m u v) = true) (a : RankModel γ)
    (env : Fin d → RankModel γ) :
    ReflEval γ R (ofClosedFormula d (.m u v) h hnx) (reverseEnv env) ↔
      Eval rankMem (.m u v) h a env := by
  simp only [ofClosedFormula, ReflEval, Eval, rankMem]
  let h' : WellScopedVar d u = true ∧ WellScopedVar d v = true := by
    simpa [WellScoped] using h
  let hn : varNoX u = true ∧ varNoX v = true := by
    simpa [NoFreeX, Bool.and_eq_true] using hnx
  change (reverseEnv env (closedVarToFin d u h'.1 hn.1)).val ∈
      (reverseEnv env (closedVarToFin d v h'.2 hn.2)).val ↔
    (EvalVar u h'.1 a env).val ∈ (EvalVar v h'.2 a env).val
  rw [evalVar_closedVarToFin u h'.1 hn.1 a env,
    evalVar_closedVarToFin v h'.2 hn.2 a env]

theorem eval_ofClosedFormula_iff {γ : Ordinal.{u}} {R : ZFSet.{u}} {d : ℕ}
    (φ : Formula) (h : WellScoped d φ = true) (hnx : NoFreeX φ = true)
    (a : RankModel γ) (env : Fin d → RankModel γ) :
    ReflEval γ R (ofClosedFormula d φ h hnx) (reverseEnv env) ↔
      Eval rankMem φ h a env := by
  induction φ generalizing d with
  | e u v => exact eval_ofClosedFormula_eq u v h hnx a env
  | m u v => exact eval_ofClosedFormula_mem u v h hnx a env
  | n φ ih =>
      have hφ : WellScoped d φ = true := by simpa [WellScoped] using h
      simp only [ofClosedFormula, ReflEval, Eval]
      exact not_congr (ih hφ hnx env)
  | c φ ψ ihφ ihψ =>
      let h' : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa [WellScoped] using h
      let hn : NoFreeX φ = true ∧ NoFreeX ψ = true := by
        simpa [NoFreeX, Bool.and_eq_true] using hnx
      simp only [ofClosedFormula, ReflEval, Eval]
      exact and_congr (ihφ h'.1 hn.1 env) (ihψ h'.2 hn.2 env)
  | q φ ih =>
      have hφ : WellScoped (d + 1) φ = true := by simpa [WellScoped] using h
      simp only [ofClosedFormula, ReflEval, Eval]
      apply exists_congr
      intro x
      rw [← reverseEnv_pushEnv x env]
      exact ih hφ hnx (pushEnv x env)

theorem pushEnv_reverseEnv {M : Type*} {n : ℕ} (env : Fin n → M) (y : M) :
    pushEnv y (reverseEnv env) = reverseEnv (Fin.snoc env y) := by
  have h := reverseEnv_pushEnv (M := M) y (reverseEnv env)
  rw [reverseEnv_reverseEnv] at h
  rw [← h, reverseEnv_reverseEnv]

theorem wellScopedVar_b_finToIndex {n : ℕ} (i : Fin n) :
    WellScopedVar n (.b (finToIndex i)) = true := by
  have hi := i.isLt
  simp [WellScopedVar, finToIndex]
  omega

theorem evalVar_finToIndex {γ : Ordinal.{u}} {n : ℕ} (i : Fin n)
    (hv : WellScopedVar n (.b (finToIndex i)) = true)
    (a : RankModel γ) (env : Fin n → RankModel γ) :
    EvalVar (.b (finToIndex i)) hv a (reverseEnv env) = env i := by
  simp only [EvalVar, finToIndex, Index.toNat_ofNat, reverseEnv]
  have hi := i.isLt
  congr 1
  apply Fin.ext
  simp
  omega

/-- Reverse translation into the nine-character object language.  On the
`R`-free fragment this is the semantic inverse of the two forward layers. -/
def toFormula {n : ℕ} : ReflFormula n → Formula
  | .eq i j => .e (.b (finToIndex i)) (.b (finToIndex j))
  | .mem i j => .m (.b (finToIndex i)) (.b (finToIndex j))
  | .predR _ => .n (.e .x .x)
  | .neg φ => .n (toFormula φ)
  | .conj φ ψ => .c (toFormula φ) (toFormula ψ)
  | .ex φ => .q (toFormula φ)

theorem wellScoped_toFormula {n : ℕ} (φ : ReflFormula n) :
    WellScoped n (toFormula φ) = true := by
  induction φ with
  | eq i j =>
      have hi := i.isLt
      have hj := j.isLt
      simp [toFormula, WellScoped, WellScopedVar, finToIndex]
      omega
  | mem i j =>
      have hi := i.isLt
      have hj := j.isLt
      simp [toFormula, WellScoped, WellScopedVar, finToIndex]
      omega
  | predR _ => simp [toFormula, WellScoped, WellScopedVar]
  | neg φ ih => simpa [toFormula, WellScoped] using ih
  | conj φ ψ ihφ ihψ => simp [toFormula, WellScoped, ihφ, ihψ]
  | ex φ ih => simpa [toFormula, WellScoped] using ih

theorem noFreeX_toFormula {n : ℕ} (φ : ReflFormula n)
    (h : φ.IsRFree = true) : NoFreeX (toFormula φ) = true := by
  induction φ with
  | eq i j => simp [toFormula, NoFreeX]
  | mem i j => simp [toFormula, NoFreeX]
  | predR i => simp [ReflFormula.IsRFree] at h
  | neg φ ih => simpa [toFormula, NoFreeX] using ih h
  | conj φ ψ ihφ ihψ =>
      have hb : φ.IsRFree = true ∧ ψ.IsRFree = true := by
        simpa [ReflFormula.IsRFree, Bool.and_eq_true] using h
      simp [toFormula, NoFreeX, ihφ hb.1, ihψ hb.2]
  | ex φ ih => simpa [toFormula, NoFreeX] using ih h

theorem eval_toFormula_iff {γ : Ordinal.{u}} {n : ℕ}
    (φ : ReflFormula n) (h : φ.IsRFree = true) (R : ZFSet.{u})
    (a : RankModel γ) (env : Fin n → RankModel γ) :
    Eval rankMem (toFormula φ) (wellScoped_toFormula φ) a (reverseEnv env) ↔
      ReflEval γ R φ env := by
  induction φ with
  | eq i j =>
      simp only [toFormula, Eval]
      rw [evalVar_finToIndex i _ a env, evalVar_finToIndex j _ a env]
      exact Subtype.ext_iff
  | mem i j =>
      simp only [toFormula, Eval, rankMem]
      rw [evalVar_finToIndex i _ a env, evalVar_finToIndex j _ a env]
      rfl
  | predR i => simp [ReflFormula.IsRFree] at h
  | neg φ ih => simp only [toFormula, Eval]; exact not_congr (ih h env)
  | conj φ ψ ihφ ihψ =>
      have hb : φ.IsRFree = true ∧ ψ.IsRFree = true := by
        simpa [ReflFormula.IsRFree, Bool.and_eq_true] using h
      simp only [toFormula, Eval]
      exact and_congr (ihφ hb.1 env) (ihψ hb.2 env)
  | ex φ ih =>
      simp only [toFormula, Eval]
      apply exists_congr; intro y
      rw [pushEnv_reverseEnv env y]
      exact ih h (Fin.snoc env y)

/-! ## G. The reflection scheme and boundary regressions -/

/-- The reflection scheme `TI` is a definition, not a new axiom. -/
def TI (κ : Ordinal.{u}) : Prop :=
  ∀ r : ℕ, 2 ≤ r →
  ∀ R : ZFSet.{u}, R ⊆ ZFSet.vonNeumann κ →
  ∀ φ : ReflSentence,
    ReflSat (κ + (r : Ordinal.{u})) R φ →
    ∃ α < κ, ReflSat (α + (r : Ordinal.{u})) (truncPred R α) φ

theorem TI_iff_pred (κ : Ordinal.{u}) :
    TI κ ↔
      ∀ (r : ℕ), 2 ≤ r →
      ∀ (P : ZFSet.{u} → Prop), ∀ φ : ReflSentence,
        ReflSat (κ + (r : Ordinal.{u}))
            (ZFSet.sep P (ZFSet.vonNeumann κ)) φ →
        ∃ α < κ, ReflSat (α + (r : Ordinal.{u}))
            (truncPred (ZFSet.sep P (ZFSet.vonNeumann κ)) α) φ := by
  constructor
  · intro hTI r hr P φ hs
    exact hTI r hr (ZFSet.sep P (ZFSet.vonNeumann κ))
      (ZFSet.sep_subset (p := P) (x := ZFSet.vonNeumann κ)) φ hs
  · intro hP r hr R hR φ hs
    let P : ZFSet.{u} → Prop := fun x => x ∈ R
    have hEq : ZFSet.sep P (ZFSet.vonNeumann κ) = R := by
      ext x
      constructor
      · intro hx
        exact (ZFSet.mem_sep.mp hx).2
      · intro hx
        exact ZFSet.mem_sep.mpr ⟨hR hx, hx⟩
    have hs' : ReflSat (κ + (r : Ordinal.{u}))
        (ZFSet.sep P (ZFSet.vonNeumann κ)) φ := by
      rw [hEq]
      exact hs
    have h := hP r hr P φ hs'
    rw [hEq] at h
    exact h

theorem TI_iff_LRefl (κ : Ordinal.{u}) :
    TI κ ↔
      ∀ (r : ℕ), 2 ≤ r →
      ∀ R : ZFSet.{u}, R ⊆ ZFSet.vonNeumann κ →
      ∀ ψ : LRefl.Sentence,
        FirstOrder.Language.Sentence.Realize
            (M := ReflModel (κ + (r : Ordinal.{u})) R) ψ →
        ∃ α < κ,
          FirstOrder.Language.Sentence.Realize
            (M := ReflModel (α + (r : Ordinal.{u}))
              (truncPred R α)) ψ := by
  constructor
  · intro hTI r hr R hR ψ hψ
    have hsat : ReflSat (κ + (r : Ordinal.{u})) R (ofLRefl ψ) :=
      (sat_ofLRefl_iff ψ).mpr hψ
    rcases hTI r hr R hR (ofLRefl ψ) hsat with ⟨α, hα, hαsat⟩
    exact ⟨α, hα, (sat_ofLRefl_iff ψ).mp hαsat⟩
  · intro hL r hr R hR φ hsat
    have hreal : FirstOrder.Language.Sentence.Realize
        (M := ReflModel (κ + (r : Ordinal.{u})) R) (toLRefl φ) :=
      (realize_toLRefl_sentence_iff φ).mp hsat
    rcases hL r hr R hR (toLRefl φ) hreal with ⟨α, hα, hαreal⟩
    exact ⟨α, hα, (realize_toLRefl_sentence_iff φ).mpr hαreal⟩

theorem reflSat_zero_bot_false (R : ZFSet.{u}) :
    ¬ ReflSat (0 : Ordinal.{u}) R ReflFormula.bot := by
  simp [ReflSat]

theorem reflSat_zero_ex_false (R : ZFSet.{u}) :
    ¬ ReflSat (0 : Ordinal.{u}) R
      (ReflFormula.ex (ReflFormula.eq (Fin.last 0) (Fin.last 0))) := by
  simp only [ReflSat, ReflEval]
  rintro ⟨x, _⟩
  have hx : x.val ∈ (∅ : ZFSet.{u}) := by
    simpa [ZFSet.vonNeumann_zero] using x.property
  exact ZFSet.notMem_empty x.val hx

theorem reflSat_zero_all_true (R : ZFSet.{u}) :
    ReflSat (0 : Ordinal.{u}) R
      (ReflFormula.all (ReflFormula.eq (Fin.last 0) (Fin.last 0))) := by
  simp only [ReflSat]
  rintro ⟨x, hx⟩
  exact hx rfl

theorem reflSat_one_empty_pred_false :
    ¬ ReflSat (1 : Ordinal.{u}) (∅ : ZFSet.{u})
      (ReflFormula.ex (ReflFormula.predR (Fin.last 0))) := by
  simp only [ReflSat, ReflEval]
  rintro ⟨x, hx⟩
  exact ZFSet.notMem_empty x.val hx

theorem reflSat_one_full_pred_true :
    ReflSat (1 : Ordinal.{u}) (ZFSet.vonNeumann (1 : Ordinal.{u}))
      (ReflFormula.ex (ReflFormula.predR (Fin.last 0))) := by
  have hmem : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann (1 : Ordinal.{u}) := by
    have h : (∅ : ZFSet.{u}) ∈
        ZFSet.vonNeumann ((0 : Ordinal.{u}) + 1) := by
      apply subset_vonNeumann_iff_mem_add_one.mp
      exact ZFSet.empty_subset _
    simpa using h
  simp only [ReflSat, ReflEval]
  refine ⟨⟨(∅ : ZFSet.{u}), hmem⟩, ?_⟩
  change (⟨(∅ : ZFSet.{u}), hmem⟩ : RankModel (1 : Ordinal.{u})).val ∈
    ZFSet.vonNeumann (1 : Ordinal.{u})
  exact hmem

theorem reflSat_two_nested_mem_true :
    ReflSat (2 : Ordinal.{u}) (∅ : ZFSet.{u})
      (ReflFormula.ex (ReflFormula.ex
        (ReflFormula.mem (Fin.castSucc (Fin.last 0)) (Fin.last 1)))) := by
  have hmem1 : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann (1 : Ordinal.{u}) := by
    have h : (∅ : ZFSet.{u}) ∈
        ZFSet.vonNeumann ((0 : Ordinal.{u}) + 1) := by
      apply subset_vonNeumann_iff_mem_add_one.mp
      exact ZFSet.empty_subset _
    simpa using h
  have hmem2 : ZFSet.vonNeumann (1 : Ordinal.{u}) ∈
    ZFSet.vonNeumann (2 : Ordinal.{u}) :=
    ZFSet.vonNeumann_mem_vonNeumann_iff.mpr
      (one_lt_two : (1 : Ordinal.{u}) < 2)
  have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann (2 : Ordinal.{u}) :=
    ZFSet.vonNeumann_subset_of_le
      (a := (1 : Ordinal.{u})) (b := (2 : Ordinal.{u}))
      (le_of_lt (one_lt_two : (1 : Ordinal.{u}) < 2)) hmem1
  simp only [ReflSat, ReflEval]
  refine ⟨⟨(∅ : ZFSet.{u}), h0⟩,
    ⟨ZFSet.vonNeumann (1 : Ordinal.{u}), hmem2⟩, ?_⟩
  change (⟨(∅ : ZFSet.{u}), h0⟩ : RankModel (2 : Ordinal.{u})).val ∈
    (⟨ZFSet.vonNeumann (1 : Ordinal.{u}), hmem2⟩ :
      RankModel (2 : Ordinal.{u})).val
  exact hmem1

theorem truncPred_vonNeumann_two_one :
    truncPred (ZFSet.vonNeumann (2 : Ordinal.{u})) (1 : Ordinal.{u}) =
      ZFSet.vonNeumann (1 : Ordinal.{u}) := by
  ext x
  rw [mem_truncPred]
  constructor
  · rintro ⟨hx, _⟩
    exact hx
  · intro hx
    exact ⟨hx, ZFSet.vonNeumann_subset_of_le
      (a := (1 : Ordinal.{u})) (b := (2 : Ordinal.{u}))
      (le_of_lt (one_lt_two : (1 : Ordinal.{u}) < 2)) hx⟩

/-! ## Public declaration audit -/

#print axioms ReflFormula
#print axioms ReflSentence
#print axioms ReflFormula.bot
#print axioms ReflFormula.top
#print axioms ReflFormula.disj
#print axioms ReflFormula.imp
#print axioms ReflFormula.iff
#print axioms ReflFormula.all
#print axioms ReflEval
#print axioms ReflSat
#print axioms eval_bot
#print axioms eval_top
#print axioms eval_disj
#print axioms eval_imp
#print axioms eval_iff
#print axioms eval_all
#print axioms ReflFormula.IsRFree
#print axioms isRFree_bot
#print axioms isRFree_top
#print axioms isRFree_disj
#print axioms isRFree_imp
#print axioms isRFree_iff
#print axioms isRFree_all
#print axioms liftFin
#print axioms liftFin_castSucc
#print axioms liftFin_last
#print axioms snoc_comp_liftFin
#print axioms ReflFormula.reindex
#print axioms isRFree_reindex
#print axioms eval_reindex
#print axioms ReflFormula.castLE
#print axioms eval_castLE
#print axioms ReflFormula.liftSentence
#print axioms eval_liftSentence
#print axioms eval_rfree
#print axioms eval_pred_congr
#print axioms truncPred
#print axioms mem_truncPred
#print axioms truncPred_subset_left
#print axioms truncPred_subset_vonNeumann
#print axioms truncPred_eq_self_of_subset
#print axioms truncPred_mono
#print axioms truncPred_mono_right
#print axioms truncPred_truncPred_of_le
#print axioms truncPred_sep_of_le
#print axioms subset_vonNeumann_iff_mem_add_one
#print axioms truncPred_mem_vonNeumann_add_one
#print axioms sat_truncPred_self
#print axioms LReflRel
#print axioms LRefl
#print axioms ReflModel
#print axioms reflModelStructure
#print axioms bfNot
#print axioms bfConj
#print axioms bfEx
#print axioms realize_bfNot
#print axioms realize_bfConj
#print axioms realize_bfEx
#print axioms reflTermToFin
#print axioms realize_reflTermToFin
#print axioms snoc_mk_reflModel
#print axioms snoc_reflModel
#print axioms ofLRefl
#print axioms eval_ofLRefl_iff
#print axioms sat_ofLRefl_iff
#print axioms toLRefl
#print axioms realize_toLRefl_iff
#print axioms realize_toLRefl_sentence_iff
#print axioms setTermToFin
#print axioms realize_setTermToFin
#print axioms ofLSet
#print axioms lset_arity_eq_two
#print axioms isRFree_ofLSet
#print axioms eval_ofLSet_iff
#print axioms toLSet
#print axioms realize_toLSet_iff
#print axioms eval_ofLSet_sentence_iff
#print axioms realize_toLSet_sentence_iff
#print axioms elementaryEquiv_iff_rfree
#print axioms varNoX
#print axioms NoFreeX
#print axioms varNoX_x
#print axioms varNoX_b
#print axioms openVarToFin
#print axioms closedVarToFin
#print axioms finToIndex
#print axioms evalVar_openVarToFin
#print axioms evalVar_closedVarToFin
#print axioms snoc_finCases_reverseEnv
#print axioms ofFormula
#print axioms isRFree_ofFormula
#print axioms eval_ofFormula_iff
#print axioms ofClosedFormula
#print axioms isRFree_ofClosedFormula
#print axioms eval_ofClosedFormula_iff
#print axioms pushEnv_reverseEnv
#print axioms wellScopedVar_b_finToIndex
#print axioms evalVar_finToIndex
#print axioms toFormula
#print axioms wellScoped_toFormula
#print axioms noFreeX_toFormula
#print axioms eval_toFormula_iff
#print axioms TI
#print axioms TI_iff_pred
#print axioms TI_iff_LRefl
#print axioms reflSat_zero_bot_false
#print axioms reflSat_zero_ex_false
#print axioms reflSat_zero_all_true
#print axioms reflSat_one_empty_pred_false
#print axioms reflSat_one_full_pred_true
#print axioms reflSat_two_nested_mem_true
#print axioms truncPred_vonNeumann_two_one

end Kether
