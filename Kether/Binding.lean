/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Semantics

/-!
# Capture-avoiding binding and its exact cost

This file provides a computable transformation which binds the unique free
variable `x` to an extra outer slot, proves its syntactic and semantic
correctness, and computes the exact resulting symbol cost.
-/

@[expose] public section

namespace Kether

universe u

namespace Index

/-- Convert a natural number to its unary de Bruijn index. -/
def ofNat : ℕ → Index
  | 0 => .z
  | n + 1 => .s (ofNat n)

@[simp]
theorem toNat_ofNat (n : ℕ) : Index.toNat (Index.ofNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNat, Index.toNat, ih]

@[simp]
theorem ofNat_toNat (i : Index) : Index.ofNat (Index.toNat i) = i := by
  induction i with
  | z => rfl
  | s i ih => simp [Index.toNat, ofNat, ih]

end Index

theorem encodeIdx_length (i : Index) : (encodeIdx i).length = Index.toNat i + 1 := by
  induction i with
  | z => rfl
  | s i ih =>
      simp only [encodeIdx, List.length_cons, ih, Index.toNat]

/-- Bind the free variable `x` to an extra outer slot at relative depth `d`. -/
def bindXVarAt (d : ℕ) : Var → Var
  | .x => .b (Index.ofNat d)
  | .b i => .b i

/-- Capture-avoiding binding of `x` to an extra outer slot at relative depth `d`. -/
def bindXAt (d : ℕ) : Formula → Formula
  | .e u v => .e (bindXVarAt d u) (bindXVarAt d v)
  | .m u v => .m (bindXVarAt d u) (bindXVarAt d v)
  | .n φ => .n (bindXAt d φ)
  | .c φ ψ => .c (bindXAt d φ) (bindXAt d ψ)
  | .q φ => .q (bindXAt (d + 1) φ)

/-- Root-level binding of the free variable `x`. -/
def bindX (φ : Formula) : Formula :=
  bindXAt 0 φ

/-- Exact extra symbol cost incurred by `bindXVarAt d`. -/
def bindXVarCost (d : ℕ) : Var → ℕ
  | .x => d + 1
  | .b _ => 0

/-- Exact extra symbol cost incurred by `bindXAt d`. -/
def bindXCost (d : ℕ) : Formula → ℕ
  | .e u v => bindXVarCost d u + bindXVarCost d v
  | .m u v => bindXVarCost d u + bindXVarCost d v
  | .n φ => bindXCost d φ
  | .c φ ψ => bindXCost d φ + bindXCost d ψ
  | .q φ => bindXCost (d + 1) φ

/-- Fixed-cost relational step combinator `∃ y, φ(y) ∧ R(y, x)`. -/
def bindStep (φ R : Formula) : Formula :=
  .q (.c (bindX φ) R)

/-! ## Index arithmetic -/

theorem bindXVarAt_wellScoped {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    WellScopedVar (d + 1) (bindXVarAt d v) = true := by
  cases v with
  | x =>
      simp [bindXVarAt, WellScopedVar, Index.toNat_ofNat]
  | b i =>
      simp only [bindXVarAt, WellScopedVar, decide_eq_true_eq] at hv ⊢
      omega

theorem bindXAt_wellScoped {d : ℕ} {φ : Formula} (h : WellScoped d φ = true) :
    WellScoped (d + 1) (bindXAt d φ) = true := by
  induction φ generalizing d with
  | e u v =>
      simp only [bindXAt, WellScoped, Bool.and_eq_true] at h ⊢
      exact ⟨bindXVarAt_wellScoped h.1, bindXVarAt_wellScoped h.2⟩
  | m u v =>
      simp only [bindXAt, WellScoped, Bool.and_eq_true] at h ⊢
      exact ⟨bindXVarAt_wellScoped h.1, bindXVarAt_wellScoped h.2⟩
  | n φ ih =>
      exact ih h
  | c φ ψ ihφ ihψ =>
      simp only [bindXAt, WellScoped, Bool.and_eq_true] at h ⊢
      exact ⟨ihφ h.1, ihψ h.2⟩
  | q φ ih =>
      have hφ : WellScoped (d + 1) φ = true := by simpa only [WellScoped] using h
      simpa only [bindXAt, WellScoped] using ih hφ

theorem bindX_wellScoped {φ : Formula} (h : WellScoped 0 φ = true) :
    WellScoped 1 (bindX φ) = true := by
  simpa only [bindX] using bindXAt_wellScoped h

/-! ## Environment exchange and semantic correctness -/

theorem pushEnv_snoc {M : Type u} {d : ℕ} (y a : M) (env : Fin d → M) :
    pushEnv y (Fin.snoc env a) = Fin.snoc (pushEnv y env) a := by
  funext i
  by_cases hi : i.val = 0
  · have h_i : i = 0 := Fin.ext hi
    subst h_i
    simp [Fin.snoc, pushEnv]
  · have hp : 0 < i.val := Nat.pos_of_ne_zero hi
    let j : Fin (d + 1) := ⟨i.val - 1, by omega⟩
    have hij : i = j.succ := by ext; simp [j]; omega
    rw [hij, pushEnv_succ]
    by_cases hj : j.val < d
    · have hjs : (j.succ : Fin (d + 2)).val < d + 1 := by simp [Fin.val_succ]; omega
      simp only [Fin.snoc, hj, hjs, ↓reduceDIte]
      rfl
    · have hjlast : j.val = d := by omega
      have hj_eq : j = Fin.last d := Fin.ext hjlast
      rw [hj_eq]
      simp [Fin.snoc, Fin.last]

theorem evalVar_bindXVarAt {M : Type u} {d : ℕ} (v : Var) (hv : WellScopedVar d v = true)
    (a b : M) (env : Fin d → M) :
    EvalVar (bindXVarAt d v) (bindXVarAt_wellScoped hv) b (Fin.snoc env a) =
      EvalVar v hv a env := by
  cases v with
  | x =>
      simp only [bindXVarAt, EvalVar, Index.toNat_ofNat]
      simp [Fin.snoc]
  | b i =>
      simp only [bindXVarAt, EvalVar]
      have hlt : Index.toNat i < d := by
        simpa only [WellScopedVar, decide_eq_true_eq] using hv
      let j : Fin d := ⟨Index.toNat i, hlt⟩
      have hi : (⟨Index.toNat i, by
          omega⟩ : Fin (d + 1)) = j.castSucc := by
        ext
        rfl
      rw [hi, Fin.snoc_castSucc]

private theorem pushEnv_empty_eq_snoc {M : Type u} (a : M) :
    pushEnv a (Fin.elim0 : Fin 0 → M) = Fin.snoc Fin.elim0 a := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [pushEnv, Fin.snoc]
  · intro j
    exact Fin.elim0 j

/-- Binding is semantically invisibility when the new outer value equals the old free value. -/
theorem eval_bindXAt_iff {M : Type u} (E : M → M → Prop) {d : ℕ} (φ : Formula)
    (h : WellScoped d φ = true) (a b : M) (env : Fin d → M) :
    Eval E (bindXAt d φ) (bindXAt_wellScoped h) b (Fin.snoc env a) ↔
      Eval E φ h a env := by
  induction φ generalizing d with
  | e u v =>
      simp only [bindXAt, Eval]
      rw [evalVar_bindXVarAt u _ a b env, evalVar_bindXVarAt v _ a b env]
  | m u v =>
      simp only [bindXAt, Eval]
      rw [evalVar_bindXVarAt u _ a b env, evalVar_bindXVarAt v _ a b env]
  | n φ ih =>
      simp only [bindXAt, Eval]
      exact not_congr (ih h env)
  | c φ ψ ihφ ihψ =>
      have hs : WellScoped d φ = true ∧ WellScoped d ψ = true := by
        simpa only [WellScoped, Bool.and_eq_true] using h
      simp only [bindXAt, Eval]
      exact and_congr (ihφ hs.1 env) (ihψ hs.2 env)
  | q φ ih =>
      simp only [bindXAt, Eval]
      apply exists_congr
      intro y
      rw [pushEnv_snoc y a env]
      exact ih (by simpa only [WellScoped] using h) (pushEnv y env)

theorem eval_bindX_iff {M : Type u} (E : M → M → Prop) (φ : Formula)
    (h : WellScoped 0 φ = true) (a b : M) :
    Eval E (bindX φ) (bindX_wellScoped h) b (pushEnv a Fin.elim0) ↔
      Eval E φ h a Fin.elim0 := by
  simpa only [bindX, pushEnv_empty_eq_snoc] using eval_bindXAt_iff E φ h a b Fin.elim0

/-! ## Exact cost and repeated-binding invariants -/

theorem encodeVar_bindXVarAt_length (d : ℕ) (v : Var) :
    (encodeVar (bindXVarAt d v)).length = (encodeVar v).length + bindXVarCost d v := by
  cases v with
  | x =>
      simp [bindXVarAt, encodeVar, bindXVarCost, encodeIdx_length, Index.toNat_ofNat]
      omega
  | b i =>
      simp [bindXVarAt, encodeVar, bindXVarCost]

theorem bindXAt_len (d : ℕ) (φ : Formula) :
    (bindXAt d φ).len = φ.len + bindXCost d φ := by
  induction φ generalizing d with
  | e u v =>
      simp only [Formula.len, bindXAt, encode, List.length_append, List.length_cons,
        encodeVar_bindXVarAt_length, bindXCost]
      omega
  | m u v =>
      simp only [Formula.len, bindXAt, encode, List.length_append, List.length_cons,
        encodeVar_bindXVarAt_length, bindXCost]
      omega
  | n φ ih =>
      have ih' : (encode (bindXAt d φ)).length = (encode φ).length + bindXCost d φ := by
        simpa only [Formula.len] using ih d
      simp only [Formula.len, bindXAt, encode, List.length_cons, bindXCost]
      rw [ih']
      omega
  | c φ ψ ihφ ihψ =>
      have ihφ' : (encode (bindXAt d φ)).length = (encode φ).length + bindXCost d φ := by
        simpa only [Formula.len] using ihφ d
      have ihψ' : (encode (bindXAt d ψ)).length = (encode ψ).length + bindXCost d ψ := by
        simpa only [Formula.len] using ihψ d
      simp only [Formula.len, bindXAt, encode, List.length_append, List.length_cons,
        bindXCost]
      rw [ihφ', ihψ']
      omega
  | q φ ih =>
      have ih' : (encode (bindXAt (d + 1) φ)).length =
          (encode φ).length + bindXCost (d + 1) φ := by
        simpa only [Formula.len] using ih (d + 1)
      simp only [Formula.len, bindXAt, encode, List.length_cons, bindXCost]
      rw [ih']
      omega

theorem bindX_len (φ : Formula) :
    (bindX φ).len = φ.len + bindXCost 0 φ :=
  bindXAt_len 0 φ

private theorem bindXVarCost_bindXVarAt (d e : ℕ) (v : Var) :
    bindXVarCost e (bindXVarAt d v) = 0 := by
  cases v <;> rfl

theorem bindXCost_bindXAt (d e : ℕ) (φ : Formula) :
    bindXCost e (bindXAt d φ) = 0 := by
  induction φ generalizing d e with
  | e u v =>
      simp only [bindXAt, bindXCost, bindXVarCost_bindXVarAt, add_zero]
  | m u v =>
      simp only [bindXAt, bindXCost, bindXVarCost_bindXVarAt, add_zero]
  | n φ ih => simpa only [bindXAt, bindXCost] using ih d e
  | c φ ψ ihφ ihψ =>
      simp only [bindXAt, bindXCost, ihφ d e, ihψ d e, add_zero]
  | q φ ih => simpa only [bindXAt, bindXCost] using ih (d + 1) (e + 1)

theorem bindXCost_bindX (d : ℕ) (φ : Formula) :
    bindXCost d (bindX φ) = 0 :=
  bindXCost_bindXAt 0 d φ

private theorem bindXVarAt_bindXVarAt (d e : ℕ) (v : Var) :
    bindXVarAt e (bindXVarAt d v) = bindXVarAt d v := by
  cases v <;> rfl

theorem bindXAt_bindXAt (d e : ℕ) (φ : Formula) :
    bindXAt e (bindXAt d φ) = bindXAt d φ := by
  induction φ generalizing d e with
  | e u v => simp only [bindXAt, bindXVarAt_bindXVarAt]
  | m u v => simp only [bindXAt, bindXVarAt_bindXVarAt]
  | n φ ih => simp only [bindXAt, ih]
  | c φ ψ ihφ ihψ => simp only [bindXAt, ihφ, ihψ]
  | q φ ih => simp only [bindXAt, ih]

theorem bindX_len_le (φ : Formula) {B : ℕ} (hB : bindXCost 0 φ ≤ B) :
    (bindX φ).len ≤ φ.len + B := by
  rw [bindX_len]
  omega

/-! ## The fixed-cost step combinator and naming -/

theorem bindStep_wellScoped {φ R : Formula}
    (hφ : WellScoped 0 φ = true) (hR : WellScoped 1 R = true) :
    WellScoped 0 (bindStep φ R) = true := by
  simp only [bindStep, WellScoped, Bool.and_eq_true]
  exact ⟨bindX_wellScoped hφ, hR⟩

theorem eval_bindStep_iff {M : Type u} (E : M → M → Prop) (φ R : Formula)
    (hφ : WellScoped 0 φ = true) (hR : WellScoped 1 R = true) (x : M) :
    Eval E (bindStep φ R) (bindStep_wellScoped hφ hR) x Fin.elim0 ↔
      ∃ y : M, Eval E φ hφ y Fin.elim0 ∧ Eval E R hR x (pushEnv y Fin.elim0) := by
  simp only [bindStep, Eval]
  apply exists_congr
  intro y
  constructor
  · rintro ⟨hbind, hR'⟩
    exact ⟨(eval_bindX_iff E φ hφ y x).mp hbind, hR'⟩
  · rintro ⟨hφeval, hR'⟩
    exact ⟨(eval_bindX_iff E φ hφ y x).mpr hφeval, hR'⟩

theorem name_bindStep {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ}
    {φ R : Formula} {k m : ℕ}
    (hφ : Name γ hγ φ k) (hR : WellScoped 1 R = true)
    (hrel : ∀ a : RankModel γ,
      Eval rankMem R hR a
        (pushEnv ⟨vnNat.{u} k, vnNat_mem_vonNeumann_of_omega0_le hγ k⟩ Fin.elim0) ↔
      a.val = vnNat.{u} m) :
    Name γ hγ (bindStep φ R) m := by
  rcases hφ with ⟨hφws, hφeval⟩
  refine ⟨bindStep_wellScoped hφws hR, ?_⟩
  intro x
  have hstep := eval_bindStep_iff (E := rankMem) (φ := φ) (R := R) hφws hR x
  rw [hstep]
  let yk : RankModel γ :=
    ⟨vnNat.{u} k, vnNat_mem_vonNeumann_of_omega0_le hγ k⟩
  constructor
  · rintro ⟨y, hyφ, hyR⟩
    have hyval : y.val = vnNat.{u} k := (hφeval y).mp hyφ
    have hyeq : y = yk := Subtype.ext hyval
    rw [hyeq] at hyR
    exact (hrel x).mp hyR
  · intro hx
    exact ⟨yk, (hφeval yk).mpr rfl, (hrel x).mpr hx⟩

theorem bindStep_len (φ R : Formula) :
    (bindStep φ R).len = φ.len + bindXCost 0 φ + R.len + 2 := by
  have hbind : (encode (bindX φ)).length = (encode φ).length + bindXCost 0 φ := by
    simpa only [Formula.len] using bindX_len φ
  simp only [bindStep, Formula.len, encode, List.length_cons, List.length_append]
  rw [hbind]
  omega

theorem bindStep_cost (φ R : Formula) :
    bindXCost 0 (bindStep φ R) = bindXCost 1 R := by
  simp only [bindStep, bindXCost, bindXCost_bindX, zero_add]

theorem bindStep_len_le (φ R : Formula) {B : ℕ} (hB : bindXCost 0 φ ≤ B) :
    (bindStep φ R).len ≤ φ.len + (B + R.len + 2) := by
  rw [bindStep_len]
  omega

/-! ## Directional capture-avoidance regression tests -/

theorem bindX_hasElemFormula_encode :
    encode (bindX hasElemFormula) = "qmbzbsz".toList := by
  decide

theorem bindX_hasElemFormula_len :
    (bindX hasElemFormula).len = 7 := by
  decide

theorem hasElemFormula_bindXCost :
    bindXCost 0 hasElemFormula = 2 := by
  decide

theorem v2_bindX_hasElem_true :
    Eval rankMem (bindX hasElemFormula) (by decide) u0 (pushEnv v1 Fin.elim0) := by
  have hφ : WellScoped 0 hasElemFormula = true := by decide
  exact (eval_bindX_iff rankMem hasElemFormula hφ v1 u0).mpr
    v2_freeVar_unshadowed_true

theorem v2_bindX_hasElem_false :
    ¬ Eval rankMem (bindX hasElemFormula) (by decide) v1 (pushEnv u0 Fin.elim0) := by
  intro heval
  have hφ : WellScoped 0 hasElemFormula = true := by decide
  exact v2_freeVar_unshadowed_false
    ((eval_bindX_iff rankMem hasElemFormula hφ u0 v1).mp heval)

theorem bindX_zeroFormula_encode :
    encode (bindX zeroFormula) = "nqmbzbsz".toList := by
  decide

/-! ## Axiom audit -/

#print axioms Index.ofNat
#print axioms bindXVarAt
#print axioms bindXAt
#print axioms bindX
#print axioms bindXVarCost
#print axioms bindXCost
#print axioms bindStep
#print axioms Index.toNat_ofNat
#print axioms Index.ofNat_toNat
#print axioms encodeIdx_length
#print axioms bindXVarAt_wellScoped
#print axioms bindXAt_wellScoped
#print axioms bindX_wellScoped
#print axioms pushEnv_snoc
#print axioms evalVar_bindXVarAt
#print axioms eval_bindXAt_iff
#print axioms eval_bindX_iff
#print axioms encodeVar_bindXVarAt_length
#print axioms bindXAt_len
#print axioms bindX_len
#print axioms bindXCost_bindXAt
#print axioms bindXCost_bindX
#print axioms bindXAt_bindXAt
#print axioms bindX_len_le
#print axioms bindStep_wellScoped
#print axioms eval_bindStep_iff
#print axioms name_bindStep
#print axioms bindStep_len
#print axioms bindStep_cost
#print axioms bindStep_len_le
#print axioms bindX_hasElemFormula_encode
#print axioms bindX_hasElemFormula_len
#print axioms hasElemFormula_bindXCost
#print axioms v2_bindX_hasElem_true
#print axioms v2_bindX_hasElem_false
#print axioms bindX_zeroFormula_encode

end Kether
