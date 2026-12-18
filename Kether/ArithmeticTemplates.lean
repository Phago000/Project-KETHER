/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.FormulaBuilders
public import Kether.Matching

/-!
# Arithmetic templates in the object language

This file translates ordinality, unordered-pair matchings and doubling into
formulas of the nine-character object language, and proves the corresponding
semantic and naming theorems.
-/

@[expose] public section

namespace Kether

universe u

/-- `u ⊆ v`: `∀ t, t ∈ u → t ∈ v`. -/
def subsetAt (u v : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar u)) (.m (.b .z) (liftVar v)))

/-- `u` is transitive: `∀ a, a ∈ u → ∀ b, b ∈ a → b ∈ u`. -/
def transAt (u : Var) : Formula :=
  let u₁ := liftVar u
  let u₂ := liftVar u₁
  allF (impF (.m (.b .z) u₁)
    (allF (impF (.m (.b .z) (.b (.s .z))) (.m (.b .z) u₂))))

/-- `u` is a von Neumann ordinal: `Trans(u) ∧ ∀ a ∈ u, Trans(a)`. -/
def ordinalAt (u : Var) : Formula :=
  .c (transAt u)
    (allF (impF (.m (.b .z) (liftVar u)) (transAt (.b .z))))

/-- `p = {a, b}` with `a ≠ b`. -/
def unorderedPairAt (p a b : Var) : Formula :=
  .c (.n (.e a b))
    (allF (iffF (.m (.b .z) (liftVar p))
      (orF (.e (.b .z) (liftVar a)) (.e (.b .z) (liftVar b)))))

/-- `p` is a valid matching block between `y` and `x \ y`. -/
def blockAt (p y out : Var) : Formula :=
  let p₂ := liftVar (liftVar p)
  let y₂ := liftVar (liftVar y)
  let x₂ := liftVar (liftVar out)
  .q (.q
    (.c (.m (.b (.s .z)) y₂)
      (.c (.c (.m (.b .z) x₂) (.n (.m (.b .z) y₂)))
        (unorderedPairAt p₂ (.b (.s .z)) (.b .z)))))

/-- `t` is covered by a unique block in `M`. -/
def coveredOnceAt (t M : Var) : Formula :=
  let t₁ := liftVar t
  let M₁ := liftVar M
  let t₂ := liftVar t₁
  let M₂ := liftVar M₁
  .q
    (.c (.c (.m (.b .z) M₁) (.m t₁ (.b .z)))
      (allF (impF (.c (.m (.b .z) M₂) (.m t₂ (.b .z)))
        (.e (.b .z) (.b (.s .z))))))

/-- `M` is an unordered-pair perfect matching between `y` and `x \ y`. -/
def matchingAt (M y out : Var) : Formula :=
  let M₁ := liftVar M
  let y₁ := liftVar y
  let x₁ := liftVar out
  .c (subsetAt y out)
    (.c (allF (impF (.m (.b .z) M₁) (blockAt (.b .z) y₁ x₁)))
      (allF (impF (.m (.b .z) x₁) (coveredOnceAt (.b .z) M₁))))

/-- Parameterized doubling formula `Ord(x) ∧ ∃ M, Match(M, y, x)`. -/
def doubleAt (y out : Var) : Formula :=
  .c (ordinalAt out) (.q (matchingAt (.b .z) (liftVar y) (liftVar out)))

/-- Depth-1 doubling template `R_D(y, x)` expressing `x = 2 * y` on naturals. -/
def doubleFormula : Formula :=
  doubleAt (.b .z) .x

private theorem atom_m_wellScoped {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp [WellScoped, hu, hv]

private theorem atom_e_wellScoped {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.e u v) = true := by
  simp [WellScoped, hu, hv]

private theorem var_zero_wellScoped (d : ℕ) :
    WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem var_x_wellScoped (d : ℕ) :
    WellScopedVar d .x = true := by
  simp [WellScopedVar]

private theorem var_one_wellScoped (d : ℕ) :
    WellScopedVar (d + 2) (.b (.s .z)) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem c_wellScoped {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp [WellScoped, hφ, hψ]

private theorem n_wellScoped {d : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) : WellScoped d (.n φ) = true := by
  simpa only [WellScoped] using h

private theorem q_wellScoped {d : ℕ} {φ : Formula}
    (h : WellScoped (d + 1) φ = true) : WellScoped d (.q φ) = true := by
  simpa only [WellScoped] using h

/-! ## Scope preservation -/

theorem subsetAt_wellScoped {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (subsetAt u v) = true := by
  simp only [subsetAt]
  apply allF_wellScoped
  apply impF_wellScoped
  · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hu)
  · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hv)

theorem transAt_wellScoped {d : ℕ} {u : Var}
    (hu : WellScopedVar d u = true) :
    WellScoped d (transAt u) = true := by
  simp only [transAt]
  apply allF_wellScoped
  apply impF_wellScoped
  · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hu)
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact atom_m_wellScoped (var_zero_wellScoped (d + 1)) (var_one_wellScoped d)
    · exact atom_m_wellScoped (var_zero_wellScoped (d + 1))
        (liftVar_wellScoped (liftVar_wellScoped hu))

theorem ordinalAt_wellScoped {d : ℕ} {u : Var}
    (hu : WellScopedVar d u = true) :
    WellScoped d (ordinalAt u) = true := by
  simp only [ordinalAt]
  apply c_wellScoped
  · exact transAt_wellScoped hu
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hu)
    · exact transAt_wellScoped (var_zero_wellScoped d)

theorem unorderedPairAt_wellScoped {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (unorderedPairAt p a b) = true := by
  simp only [unorderedPairAt]
  apply c_wellScoped
  · apply n_wellScoped
    exact atom_e_wellScoped ha hb
  · apply allF_wellScoped
    apply iffF_wellScoped
    · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hp)
    · apply orF_wellScoped
      · exact atom_e_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped ha)
      · exact atom_e_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hb)

theorem blockAt_wellScoped {d : ℕ} {p y out : Var}
    (hp : WellScopedVar d p = true) (hy : WellScopedVar d y = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (blockAt p y out) = true := by
  simp only [blockAt]
  apply q_wellScoped
  apply q_wellScoped
  apply c_wellScoped
  · exact atom_m_wellScoped (var_one_wellScoped d)
      (liftVar_wellScoped (liftVar_wellScoped hy))
  · apply c_wellScoped
    · apply c_wellScoped
      · exact atom_m_wellScoped (var_zero_wellScoped (d + 1))
          (liftVar_wellScoped (liftVar_wellScoped ho))
      · apply n_wellScoped
        exact atom_m_wellScoped (var_zero_wellScoped (d + 1))
          (liftVar_wellScoped (liftVar_wellScoped hy))
    · exact unorderedPairAt_wellScoped
        (liftVar_wellScoped (liftVar_wellScoped hp))
        (var_one_wellScoped d) (var_zero_wellScoped (d + 1))

theorem coveredOnceAt_wellScoped {d : ℕ} {t M : Var}
    (ht : WellScopedVar d t = true) (hM : WellScopedVar d M = true) :
    WellScoped d (coveredOnceAt t M) = true := by
  simp only [coveredOnceAt]
  apply q_wellScoped
  apply c_wellScoped
  · apply c_wellScoped
    · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hM)
    · exact atom_m_wellScoped (liftVar_wellScoped ht) (var_zero_wellScoped d)
  · apply allF_wellScoped
    apply impF_wellScoped
    · apply c_wellScoped
      · exact atom_m_wellScoped (var_zero_wellScoped (d + 1))
          (liftVar_wellScoped (liftVar_wellScoped hM))
      · exact atom_m_wellScoped (liftVar_wellScoped (liftVar_wellScoped ht))
          (var_zero_wellScoped (d + 1))
    · exact atom_e_wellScoped (var_zero_wellScoped (d + 1))
        (var_one_wellScoped d)

theorem matchingAt_wellScoped {d : ℕ} {M y out : Var}
    (hM : WellScopedVar d M = true) (hy : WellScopedVar d y = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (matchingAt M y out) = true := by
  simp only [matchingAt]
  apply c_wellScoped
  · exact subsetAt_wellScoped hy ho
  · apply c_wellScoped
    · apply allF_wellScoped
      apply impF_wellScoped
      · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hM)
      · exact blockAt_wellScoped (var_zero_wellScoped d)
          (liftVar_wellScoped hy) (liftVar_wellScoped ho)
    · apply allF_wellScoped
      apply impF_wellScoped
      · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped ho)
      · exact coveredOnceAt_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hM)

theorem doubleAt_wellScoped {d : ℕ} {y out : Var}
    (hy : WellScopedVar d y = true) (ho : WellScopedVar d out = true) :
    WellScoped d (doubleAt y out) = true := by
  simp only [doubleAt]
  apply c_wellScoped
  · exact ordinalAt_wellScoped ho
  · apply q_wellScoped
    exact matchingAt_wellScoped (var_zero_wellScoped d)
      (liftVar_wellScoped hy) (liftVar_wellScoped ho)

theorem doubleFormula_valid :
    WellScoped 1 doubleFormula = true := by
  simpa only [doubleFormula] using
    doubleAt_wellScoped (d := 1) (y := .b .z) (out := .x)
      (var_zero_wellScoped 0) (by simp [WellScopedVar])

/-! ## Generic semantics -/

private theorem evalVar_liftVar_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {hv' : WellScopedVar (d + 1) (liftVar v) = true}
    {a y : M} {env : Fin d → M} :
    EvalVar (liftVar v) hv' a (pushEnv y env) = EvalVar v hv a env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i =>
      simp only [liftVar, EvalVar, Index.toNat]
      rfl

private theorem evalVar_bound_zero {M : Type u} {d : ℕ} {a y : M} {env : Fin d → M}
    {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv a (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem evalVar_x_any {M : Type u} {d : ℕ} {a : M} {env : Fin d → M}
    {hv : WellScopedVar d .x = true} :
    EvalVar .x hv a env = a := rfl

private theorem evalVar_bound_one {M : Type u} {d : ℕ} {a z₂ z₁ : M} {env : Fin d → M}
    {hv : WellScopedVar (d + 2) (.b (.s .z)) = true} :
    EvalVar (.b (.s .z)) hv a (pushEnv z₂ (pushEnv z₁ env)) = z₁ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv z₂ (pushEnv z₁ env) (1 : Fin (d + 2)) = z₁
  rw [show pushEnv z₂ (pushEnv z₁ env) (1 : Fin (d + 2)) = (pushEnv z₁ env) 0 from by
    simpa using pushEnv_succ z₂ (pushEnv z₁ env) (0 : Fin (d + 1))]
  rw [pushEnv_zero]

private theorem forall_mem_pair_iff {M : Type u} (P : M → Prop) (a b : M) :
    (∀ x : M, (P x → x ≠ a → x = b) ∧ ((x ≠ a → x = b) → P x)) ↔
      ∀ t : M, P t ↔ t = a ∨ t = b := by
  constructor
  · intro h t
    constructor
    · intro hpt
      have hx := (h t).1 hpt
      by_cases hta : t = a
      · exact Or.inl hta
      · exact Or.inr (hx hta)
    · rintro (rfl | rfl)
      · exact (h t).2 (fun hnt => absurd rfl hnt)
      · exact (h t).2 (fun _ => rfl)
  · intro h x
    constructor
    · intro hpx hxa
      rcases (h x).mp hpx with hxa' | hxb
      · exact absurd hxa' hxa
      · exact hxb
    · intro hxb
      by_cases hxa : x = a
      · exact (h x).mpr (Or.inl hxa)
      · exact (h x).mpr (Or.inr (hxb hxa))

theorem eval_subsetAt_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {u v : Var} (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    (a : M) (env : Fin d → M) :
    Eval E (subsetAt u v) (subsetAt_wellScoped hu hv) a env ↔
      ∀ t : M, E t (EvalVar u hu a env) → E t (EvalVar v hv a env) := by
  classical
  simp [subsetAt, allF, impF, Eval,
    evalVar_liftVar_any (v := u) hu,
    evalVar_liftVar_any (v := v) hv,
    evalVar_bound_zero]

theorem eval_transAt_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {u : Var} (hu : WellScopedVar d u = true) (a : M) (env : Fin d → M) :
    Eval E (transAt u) (transAt_wellScoped hu) a env ↔
      ∀ z : M, E z (EvalVar u hu a env) → ∀ w : M, E w z → E w (EvalVar u hu a env) := by
  classical
  simp [transAt, allF, impF, Eval,
    evalVar_liftVar_any (v := u) hu,
    evalVar_liftVar_any (v := liftVar u) (liftVar_wellScoped hu),
    evalVar_bound_zero, evalVar_bound_one]

theorem eval_ordinalAt_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {u : Var} (hu : WellScopedVar d u = true) (a : M) (env : Fin d → M) :
    Eval E (ordinalAt u) (ordinalAt_wellScoped hu) a env ↔
      (∀ z : M, E z (EvalVar u hu a env) → ∀ w : M, E w z → E w (EvalVar u hu a env)) ∧
      ∀ z : M, E z (EvalVar u hu a env) →
        ∀ w : M, E w z → ∀ t : M, E t w → E t z := by
  classical
  simp [ordinalAt, transAt, allF, impF, Eval,
    evalVar_liftVar_any (v := u) hu,
    evalVar_liftVar_any (v := liftVar u) (liftVar_wellScoped hu),
    evalVar_liftVar_any (v := .b .z) (var_zero_wellScoped d),
    evalVar_liftVar_any (v := liftVar (.b .z)) (liftVar_wellScoped (var_zero_wellScoped d)),
    evalVar_bound_zero, evalVar_bound_one]

theorem eval_unorderedPairAt_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {p va vb : Var} (hp : WellScopedVar d p = true) (ha : WellScopedVar d va = true)
    (hb : WellScopedVar d vb = true) (a : M) (env : Fin d → M) :
    Eval E (unorderedPairAt p va vb) (unorderedPairAt_wellScoped hp ha hb) a env ↔
      EvalVar va ha a env ≠ EvalVar vb hb a env ∧
      ∀ t : M, E t (EvalVar p hp a env) ↔
        t = EvalVar va ha a env ∨ t = EvalVar vb hb a env := by
  classical
  simp only [unorderedPairAt, allF, iffF, impF, orF, Eval,
    evalVar_liftVar_any (v := p) hp,
    evalVar_liftVar_any (v := va) ha,
    evalVar_liftVar_any (v := vb) hb,
    evalVar_bound_zero, ne_eq, not_exists, not_and, not_not, not_imp]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne, (forall_mem_pair_iff (fun t => E t (EvalVar p hp a env))
      (EvalVar va ha a env) (EvalVar vb hb a env)).mp h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, (forall_mem_pair_iff (fun t => E t (EvalVar p hp a env))
      (EvalVar va ha a env) (EvalVar vb hb a env)).mpr h⟩

theorem eval_blockAt_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {p y out : Var} (hp : WellScopedVar d p = true) (hy : WellScopedVar d y = true)
    (ho : WellScopedVar d out = true) (a : M) (env : Fin d → M) :
    Eval E (blockAt p y out) (blockAt_wellScoped hp hy ho) a env ↔
      ∃ va vb : M,
        E va (EvalVar y hy a env) ∧
        (E vb (EvalVar out ho a env) ∧ ¬ E vb (EvalVar y hy a env)) ∧
        (va ≠ vb ∧ ∀ t : M, E t (EvalVar p hp a env) ↔ t = va ∨ t = vb) := by
  classical
  simp only [blockAt, unorderedPairAt, allF, iffF, impF, orF, Eval,
    evalVar_liftVar_any (v := p) hp,
    evalVar_liftVar_any (v := liftVar p) (liftVar_wellScoped hp),
    evalVar_liftVar_any (v := liftVar (liftVar p)) (liftVar_wellScoped (liftVar_wellScoped hp)),
    evalVar_liftVar_any (v := y) hy,
    evalVar_liftVar_any (v := liftVar y) (liftVar_wellScoped hy),
    evalVar_liftVar_any (v := out) ho,
    evalVar_liftVar_any (v := liftVar out) (liftVar_wellScoped ho),
    evalVar_liftVar_any (v := .b (.s .z)) (var_one_wellScoped d),
    evalVar_liftVar_any (v := .b .z) (var_zero_wellScoped (d + 1)),
    evalVar_bound_zero, evalVar_bound_one, ne_eq, exists_and_left,
    not_exists, not_and, not_not, not_imp]
  constructor
  · rintro ⟨y₁, hy₁, x, hx, hne, hpair⟩
    exact ⟨y₁, hy₁, x, hx, hne,
      (forall_mem_pair_iff (fun t => E t (EvalVar p hp a env)) y₁ x).mp hpair⟩
  · rintro ⟨y₁, hy₁, x, hx, hne, hpair⟩
    exact ⟨y₁, hy₁, x, hx, hne,
      (forall_mem_pair_iff (fun t => E t (EvalVar p hp a env)) y₁ x).mpr hpair⟩

theorem eval_coveredOnceAt_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {t vM : Var} (ht : WellScopedVar d t = true) (hM : WellScopedVar d vM = true)
    (a : M) (env : Fin d → M) :
    Eval E (coveredOnceAt t vM) (coveredOnceAt_wellScoped ht hM) a env ↔
      ∃ p : M,
        (E p (EvalVar vM hM a env) ∧ E (EvalVar t ht a env) p) ∧
        ∀ q : M, (E q (EvalVar vM hM a env) ∧ E (EvalVar t ht a env) q) → q = p := by
  classical
  simp [coveredOnceAt, allF, impF, Eval,
    evalVar_liftVar_any (v := t) ht,
    evalVar_liftVar_any (v := liftVar t) (liftVar_wellScoped ht),
    evalVar_liftVar_any (v := vM) hM,
    evalVar_liftVar_any (v := liftVar vM) (liftVar_wellScoped hM),
    evalVar_bound_zero, evalVar_bound_one]

theorem eval_matchingAt_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {vM y out : Var} (hM : WellScopedVar d vM = true) (hy : WellScopedVar d y = true)
    (ho : WellScopedVar d out = true) (a : M) (env : Fin d → M) :
    Eval E (matchingAt vM y out) (matchingAt_wellScoped hM hy ho) a env ↔
      (∀ t : M, E t (EvalVar y hy a env) → E t (EvalVar out ho a env)) ∧
      (∀ p : M, E p (EvalVar vM hM a env) →
        ∃ va vb : M,
          E va (EvalVar y hy a env) ∧
          (E vb (EvalVar out ho a env) ∧ ¬ E vb (EvalVar y hy a env)) ∧
          (va ≠ vb ∧ ∀ t : M, E t p ↔ t = va ∨ t = vb)) ∧
      (∀ t : M, E t (EvalVar out ho a env) →
        ∃ p : M,
          (E p (EvalVar vM hM a env) ∧ E t p) ∧
          ∀ q : M, (E q (EvalVar vM hM a env) ∧ E t q) → q = p) := by
  classical
  have hm1 : WellScoped (d + 1) (Formula.m (.b .z) (liftVar vM)) = true :=
    atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hM)
  have hblk : WellScoped (d + 1)
      (blockAt (.b .z) (liftVar y) (liftVar out)) = true :=
    blockAt_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hy)
      (liftVar_wellScoped ho)
  have hm2 : WellScoped (d + 1) (Formula.m (.b .z) (liftVar out)) = true :=
    atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped ho)
  have hcov : WellScoped (d + 1)
      (coveredOnceAt (.b .z) (liftVar vM)) = true :=
    coveredOnceAt_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hM)
  have himp1 : WellScoped (d + 1)
      (impF (.m (.b .z) (liftVar vM)) (blockAt (.b .z) (liftVar y) (liftVar out))) = true :=
    impF_wellScoped hm1 hblk
  have himp2 : WellScoped (d + 1)
      (impF (.m (.b .z) (liftVar out)) (coveredOnceAt (.b .z) (liftVar vM))) = true :=
    impF_wellScoped hm2 hcov
  simp only [matchingAt, Eval]
  rw [eval_subsetAt_iff (hu := hy) (hv := ho)]
  rw [eval_allF_iff (hφ := himp1)]
  rw [eval_allF_iff (hφ := himp2)]
  simp only [eval_impF_iff (hφ := hm1) (hψ := hblk),
    eval_impF_iff (hφ := hm2) (hψ := hcov),
    eval_blockAt_iff (hp := var_zero_wellScoped d)
      (hy := liftVar_wellScoped hy) (ho := liftVar_wellScoped ho),
    eval_coveredOnceAt_iff (ht := var_zero_wellScoped d)
      (hM := liftVar_wellScoped hM),
    Eval,
    evalVar_liftVar_any (v := y) hy,
    evalVar_liftVar_any (v := out) ho,
    evalVar_liftVar_any (v := vM) hM,
    evalVar_bound_zero]

theorem eval_doubleAt_iff {M : Type u} (E : M → M → Prop) {d : ℕ}
    {y out : Var} (hy : WellScopedVar d y = true) (ho : WellScopedVar d out = true)
    (a : M) (env : Fin d → M) :
    Eval E (doubleAt y out) (doubleAt_wellScoped hy ho) a env ↔
      Eval E (ordinalAt out) (ordinalAt_wellScoped ho) a env ∧
      ∃ vM : M,
        Eval E (matchingAt (.b .z) (liftVar y) (liftVar out))
          (matchingAt_wellScoped (by simp [WellScopedVar, Index.toNat])
            (liftVar_wellScoped hy)
            (liftVar_wellScoped ho))
          a (pushEnv vM env) := by
  simp only [doubleAt, Eval]

private theorem memV_of_mem_rankModel {γ : Ordinal.{u}} (a : RankModel γ)
    {z : ZFSet.{u}} (hz : z ∈ a.val) : z ∈ ZFSet.vonNeumann γ :=
  (ZFSet.isTransitive_vonNeumann γ).subset_of_mem a.property hz

theorem eval_ordinalAt_rankMem_iff {γ : Ordinal.{u}} {d : ℕ}
    {u : Var} (hu : WellScopedVar d u = true) (a : RankModel γ)
    (env : Fin d → RankModel γ) :
    Eval rankMem (ordinalAt u) (ordinalAt_wellScoped hu) a env ↔
      (EvalVar u hu a env).val.IsOrdinal := by
  rw [eval_ordinalAt_iff (hu := hu)]
  constructor
  · rintro ⟨htrans, hmemtrans⟩
    rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    constructor
    · intro x hx
      have hxV := memV_of_mem_rankModel (EvalVar u hu a env) hx
      intro y hy
      have hyV := memV_of_mem_rankModel ⟨x, hxV⟩ hy
      exact htrans ⟨x, hxV⟩ hx ⟨y, hyV⟩ hy
    · intro x hx
      have hxV := memV_of_mem_rankModel (EvalVar u hu a env) hx
      intro y hy z hz
      have hyV := memV_of_mem_rankModel ⟨x, hxV⟩ hy
      have hzV := memV_of_mem_rankModel ⟨y, hyV⟩ hz
      exact hmemtrans ⟨x, hxV⟩ hx ⟨y, hyV⟩ hy ⟨z, hzV⟩ hz
  · intro hord
    constructor
    · intro z hz w hw
      exact (hord.isTransitive z.val hz) hw
    · intro z hz w hw t ht
      exact ((hord.mem hz).isTransitive w.val hw) ht

theorem eval_matchingAt_rankMem_iff {γ : Ordinal.{u}} {d : ℕ}
    {vM y out : Var} (hM : WellScopedVar d vM = true) (hy : WellScopedVar d y = true)
    (ho : WellScopedVar d out = true) (a : RankModel γ)
    (env : Fin d → RankModel γ) :
    Eval rankMem (matchingAt vM y out) (matchingAt_wellScoped hM hy ho) a env ↔
      IsMatching (EvalVar vM hM a env).val (EvalVar y hy a env).val
        (EvalVar out ho a env).val := by
  rw [eval_matchingAt_iff (hM := hM) (hy := hy) (ho := ho)]
  constructor
  · rintro ⟨hsub, hblk, hcov⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have htV := memV_of_mem_rankModel (EvalVar y hy a env) ht
      exact hsub ⟨t, htV⟩ ht
    · intro p hp
      have hpV := memV_of_mem_rankModel (EvalVar vM hM a env) hp
      rcases hblk ⟨p, hpV⟩ hp with ⟨va, vb, hvaY, hrest⟩
      have hvbX : rankMem vb (EvalVar out ho a env) := hrest.1.1
      have hvbY : ¬ rankMem vb (EvalVar y hy a env) := hrest.1.2
      have hne : va ≠ vb := hrest.2.1
      have hpair : ∀ t : RankModel γ,
          rankMem t ⟨p, hpV⟩ ↔ t = va ∨ t = vb := hrest.2.2
      refine ⟨va.val, vb.val, hvaY, ⟨hvbX, hvbY⟩, ?_⟩
      constructor
      · intro heq
        exact hne (Subtype.ext heq)
      · intro t
        constructor
        · intro htp
          have htV := memV_of_mem_rankModel ⟨p, hpV⟩ htp
          rcases (hpair ⟨t, htV⟩).mp htp with h | h
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (congrArg Subtype.val h)
        · rintro (rfl | rfl)
          · exact (hpair va).mpr (Or.inl rfl)
          · exact (hpair vb).mpr (Or.inr rfl)
    · intro t ht
      have htV := memV_of_mem_rankModel (EvalVar out ho a env) ht
      rcases hcov ⟨t, htV⟩ ht with ⟨p, hrest⟩
      have hpM : rankMem p (EvalVar vM hM a env) := hrest.1.1
      have htp : rankMem ⟨t, htV⟩ p := hrest.1.2
      have huniq : ∀ q : RankModel γ,
          rankMem q (EvalVar vM hM a env) ∧ rankMem ⟨t, htV⟩ q → q = p := hrest.2
      refine ⟨p.val, hpM, htp, ?_⟩
      intro q hqM htq
      have hqV := memV_of_mem_rankModel (EvalVar vM hM a env) hqM
      have hqeq := huniq ⟨q, hqV⟩ ⟨hqM, htq⟩
      exact congrArg Subtype.val hqeq
  · intro hMatching
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact hMatching.1 ht
    · intro p hp
      rcases hMatching.2.1 p.val hp with ⟨a0, b0, haY, hrest⟩
      have hbX : b0 ∈ (EvalVar out ho a env).val := hrest.1.1
      have hbY : b0 ∉ (EvalVar y hy a env).val := hrest.1.2
      have hpair : IsUnorderedPair p.val a0 b0 := hrest.2
      have haV := memV_of_mem_rankModel (EvalVar y hy a env) haY
      have hbV := memV_of_mem_rankModel (EvalVar out ho a env) hbX
      refine ⟨⟨a0, haV⟩, ⟨b0, hbV⟩, haY, ⟨hbX, hbY⟩, ?_, ?_⟩
      · intro heq
        exact hpair.1 (congrArg Subtype.val heq)
      · intro t
        constructor
        · intro htp
          rcases (hpair.2 t.val).mp htp with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · exact (hpair.2 a0).mpr (Or.inl rfl)
          · exact (hpair.2 b0).mpr (Or.inr rfl)
    · intro t ht
      have htV := memV_of_mem_rankModel (EvalVar out ho a env) ht
      rcases hMatching.2.2 t.val ht with ⟨p, hpM, htp, huniq⟩
      have hpV := memV_of_mem_rankModel (EvalVar vM hM a env) hpM
      refine ⟨⟨p, hpV⟩, ⟨hpM, htp⟩, ?_⟩
      intro q hq
      exact Subtype.ext (huniq q.val hq.1 hq.2)

private theorem eval_ordinalAt_x_rankMem_iff {γ : Ordinal.{u}} {d : ℕ}
    (a : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (ordinalAt .x) (ordinalAt_wellScoped (var_x_wellScoped d)) a env ↔
      a.val.IsOrdinal := by
  simpa only [EvalVar] using
    eval_ordinalAt_rankMem_iff (γ := γ) (d := d) (u := .x)
      (var_x_wellScoped d) a env

theorem eval_doubleFormula_iff {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    (n : ℕ) (a : RankModel γ) :
    Eval rankMem doubleFormula doubleFormula_valid a
      (pushEnv ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le hγ n⟩ Fin.elim0) ↔
      a.val = vnNat.{u} (2 * n) := by
  classical
  let yv : RankModel γ :=
    ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le hγ n⟩
  have hpoint : Eval rankMem doubleFormula doubleFormula_valid a
      (pushEnv yv Fin.elim0) ↔
      (a.val.IsOrdinal ∧ ∃ M : RankModel γ,
        IsMatching M.val (vnNat.{u} n) a.val) := by
    simp only [doubleFormula,
      eval_doubleAt_iff (E := rankMem) (d := 1) (y := .b .z) (out := .x)
        (var_zero_wellScoped 0) (var_x_wellScoped 1)]
    constructor
    · rintro ⟨hordEval, vM, hmEval⟩
      refine ⟨(eval_ordinalAt_x_rankMem_iff (γ := γ) (d := 1)
        a (pushEnv yv Fin.elim0)).mp hordEval, vM, ?_⟩
      have hm := (eval_matchingAt_rankMem_iff (γ := γ) (d := 2)
        (vM := .b .z) (y := .b (.s .z)) (out := .x)
        (var_zero_wellScoped 1) (var_one_wellScoped 0)
        (var_x_wellScoped 2) a (pushEnv vM (pushEnv yv Fin.elim0))).mp hmEval
      simpa only [evalVar_bound_zero, evalVar_bound_one, evalVar_x_any] using hm
    · rintro ⟨hord, M, hMatching⟩
      refine ⟨(eval_ordinalAt_x_rankMem_iff (γ := γ) (d := 1)
        a (pushEnv yv Fin.elim0)).mpr hord, M, ?_⟩
      apply (eval_matchingAt_rankMem_iff (γ := γ) (d := 2)
        (vM := .b .z) (y := .b (.s .z)) (out := .x)
        (var_zero_wellScoped 1) (var_one_wellScoped 0)
        (var_x_wellScoped 2) a (pushEnv M (pushEnv yv Fin.elim0))).mpr
      simpa only [evalVar_bound_zero, evalVar_bound_one, evalVar_x_any] using hMatching
  change Eval rankMem doubleFormula doubleFormula_valid a (pushEnv yv Fin.elim0) ↔
      a.val = vnNat.{u} (2 * n)
  rw [hpoint]
  exact exists_isMatching_iff_of_isOrdinal hγ n a

theorem name_double {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ}
    {φ : Formula} {n : ℕ} (hφ : Name γ hγ φ n) :
    Name γ hγ (bindStep φ doubleFormula) (2 * n) :=
  name_bindStep hφ doubleFormula_valid (fun a => eval_doubleFormula_iff hγ n a)

theorem name_doubleSucc {γ : Ordinal.{u}} {hγ : Ordinal.omega0 ≤ γ}
    {φ : Formula} {n : ℕ} (hφ : Name γ hγ φ n) :
    Name γ hγ (bindStep (bindStep φ doubleFormula) succFormula) (2 * n + 1) :=
  name_succ (name_double hφ)

theorem vOmega_double_0_0_true :
    Eval rankMem doubleFormula doubleFormula_valid
      ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
      (pushEnv ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩ Fin.elim0) :=
  (eval_doubleFormula_iff le_rfl 0
    ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩).mpr rfl

theorem vOmega_double_0_1_false :
    ¬ Eval rankMem doubleFormula doubleFormula_valid
      ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩
      (pushEnv ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩ Fin.elim0) := by
  intro h
  have heq := (eval_doubleFormula_iff le_rfl 0
    ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩).mp h
  have h10 : (1 : ℕ) = 0 := vnNat_injective heq
  omega

theorem vOmega_double_1_2_true :
    Eval rankMem doubleFormula doubleFormula_valid
      ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩
      (pushEnv ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩ Fin.elim0) :=
  (eval_doubleFormula_iff le_rfl 1
    ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩).mpr rfl

theorem vOmega_double_1_3_false :
    ¬ Eval rankMem doubleFormula doubleFormula_valid
      ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
      (pushEnv ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩ Fin.elim0) := by
  intro h
  have heq := (eval_doubleFormula_iff le_rfl 1
    ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩).mp h
  have h32 : (3 : ℕ) = 2 := vnNat_injective heq
  omega

theorem vOmega_double_2_3_false :
    ¬ Eval rankMem doubleFormula doubleFormula_valid
      ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
      (pushEnv ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩ Fin.elim0) := by
  intro h
  have heq := (eval_doubleFormula_iff le_rfl 2
    ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩).mp h
  have h34 : (3 : ℕ) = 4 := vnNat_injective heq
  omega

theorem vOmega_double_2_4_true :
    Eval rankMem doubleFormula doubleFormula_valid
      ⟨vnNat.{0} 4, vnNat_mem_vonNeumann_of_omega0_le le_rfl 4⟩
      (pushEnv ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩ Fin.elim0) :=
  (eval_doubleFormula_iff le_rfl 2
    ⟨vnNat.{0} 4, vnNat_mem_vonNeumann_of_omega0_le le_rfl 4⟩).mpr rfl

theorem vOmega_double_3_6_true :
    Eval rankMem doubleFormula doubleFormula_valid
      ⟨vnNat.{0} 6, vnNat_mem_vonNeumann_of_omega0_le le_rfl 6⟩
      (pushEnv ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩ Fin.elim0) :=
  (eval_doubleFormula_iff le_rfl 3
    ⟨vnNat.{0} 6, vnNat_mem_vonNeumann_of_omega0_le le_rfl 6⟩).mpr rfl

theorem vOmega_double_1_nonOrd_false :
    ¬ Eval (rankMem (γ := Ordinal.omega0.{0})) doubleFormula doubleFormula_valid
      ⟨({vnNat.{0} 0, vnNat.{0} 2} : ZFSet.{0}),
        (by
          rw [ZFSet.mem_vonNeumann]
          refine lt_of_le_of_lt ?_ (Ordinal.natCast_lt_omega0 3)
          rw [ZFSet.rank_le_iff]
          intro x hx
          simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [rank_vnNat]
            exact_mod_cast (by decide : (0 : ℕ) < 3)
          · rw [rank_vnNat]
            exact_mod_cast (by decide : (2 : ℕ) < 3))⟩
      (pushEnv
        ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩
        Fin.elim0) := by
  let a : RankModel Ordinal.omega0.{0} :=
    ⟨({vnNat.{0} 0, vnNat.{0} 2} : ZFSet.{0}), by
      rw [ZFSet.mem_vonNeumann]
      refine lt_of_le_of_lt ?_ (Ordinal.natCast_lt_omega0 3)
      rw [ZFSet.rank_le_iff]
      intro x hx
      simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [rank_vnNat]
        exact_mod_cast (by decide : (0 : ℕ) < 3)
      · rw [rank_vnNat]
        exact_mod_cast (by decide : (2 : ℕ) < 3)⟩
  change ¬ Eval (rankMem (γ := Ordinal.omega0.{0})) doubleFormula doubleFormula_valid a
      (pushEnv
        ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩ Fin.elim0)
  intro heval
  have heq := (eval_doubleFormula_iff (γ := Ordinal.omega0.{0}) le_rfl 1 a).mp heval
  have hmem2 : vnNat.{0} 2 ∈ a.val := by simp [a]
  have hnot : vnNat.{0} 2 ∉ vnNat.{0} 2 := by
    intro h
    rw [mem_vnNat_iff] at h
    rcases h with ⟨j, hj, hjeq⟩
    have := vnNat_injective hjeq
    omega
  exact hnot (heq ▸ hmem2)

theorem vOmegaSucc_double_1_omega_false :
    ¬ Eval (rankMem (γ := Ordinal.omega0.{0} + 1)) doubleFormula doubleFormula_valid
      ⟨Ordinal.omega0.{0}.toZFSet,
        (by
          rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
          exact lt_add_one _)⟩
      (pushEnv
        ⟨vnNat.{0} 1,
          vnNat_mem_vonNeumann_of_omega0_le
            (le_of_lt (lt_add_one Ordinal.omega0.{0})) 1⟩
        Fin.elim0) := by
  let a : RankModel (Ordinal.omega0.{0} + 1) :=
    ⟨Ordinal.omega0.{0}.toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact lt_add_one _⟩
  change ¬ Eval (rankMem (γ := Ordinal.omega0.{0} + 1)) doubleFormula doubleFormula_valid a
      (pushEnv
        ⟨vnNat.{0} 1,
          vnNat_mem_vonNeumann_of_omega0_le
            (le_of_lt (lt_add_one Ordinal.omega0.{0})) 1⟩
        Fin.elim0)
  intro heval
  have hγ : Ordinal.omega0.{0} ≤ Ordinal.omega0.{0} + 1 :=
    le_of_lt (lt_add_one Ordinal.omega0.{0})
  have heq := (eval_doubleFormula_iff (γ := Ordinal.omega0.{0} + 1) hγ 1 a).mp heval
  have hrank := congrArg ZFSet.rank heq
  rw [Ordinal.rank_toZFSet, rank_vnNat] at hrank
  have hEq : Ordinal.omega0.{0} = ((2 : ℕ) : Ordinal.{0}) := by
    simpa only [Nat.mul_one] using hrank
  have hlt := Ordinal.natCast_lt_omega0 (2 : ℕ)
  rw [show ((2 : ℕ) : Ordinal.{0}) = Ordinal.omega0.{0} from hEq.symm] at hlt
  exact (lt_irrefl _ hlt).elim

set_option maxRecDepth 10000 in
theorem doubleFormula_len :
    doubleFormula.len = 252 := by
  decide

set_option maxRecDepth 10000 in
theorem doubleFormula_bindXCost :
    bindXCost 1 doubleFormula = 24 := by
  decide

/-! ## Axiom audit -/

#print axioms subsetAt
#print axioms transAt
#print axioms ordinalAt
#print axioms unorderedPairAt
#print axioms blockAt
#print axioms coveredOnceAt
#print axioms matchingAt
#print axioms doubleAt
#print axioms doubleFormula
#print axioms subsetAt_wellScoped
#print axioms transAt_wellScoped
#print axioms ordinalAt_wellScoped
#print axioms unorderedPairAt_wellScoped
#print axioms blockAt_wellScoped
#print axioms coveredOnceAt_wellScoped
#print axioms matchingAt_wellScoped
#print axioms doubleAt_wellScoped
#print axioms doubleFormula_valid
#print axioms eval_subsetAt_iff
#print axioms eval_transAt_iff
#print axioms eval_ordinalAt_iff
#print axioms eval_unorderedPairAt_iff
#print axioms eval_blockAt_iff
#print axioms eval_coveredOnceAt_iff
#print axioms eval_matchingAt_iff
#print axioms eval_doubleAt_iff
#print axioms eval_ordinalAt_rankMem_iff
#print axioms eval_matchingAt_rankMem_iff
#print axioms eval_doubleFormula_iff
#print axioms name_double
#print axioms name_doubleSucc
#print axioms vOmega_double_0_0_true
#print axioms vOmega_double_0_1_false
#print axioms vOmega_double_1_2_true
#print axioms vOmega_double_1_3_false
#print axioms vOmega_double_2_3_false
#print axioms vOmega_double_2_4_true
#print axioms vOmega_double_3_6_true
#print axioms vOmega_double_1_nonOrd_false
#print axioms vOmegaSucc_double_1_omega_false
#print axioms doubleFormula_len
#print axioms doubleFormula_bindXCost

end Kether
