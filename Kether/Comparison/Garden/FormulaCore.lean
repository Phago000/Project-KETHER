/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.RankLocate
public import Kether.NatPairing
public import Kether.GraphCosts

/-!
# Shared Formula-Building, Arbitrary-Proof Evaluation, and Affine Length Calculus

Provides the uniform Gen-6 infrastructure for all Level IV object-language modules
(M0.5 through M4B):
1. Public well-scopedness combinators (`ws_e`, `ws_m`, ..., `ws_liftBy`, `ws_varAt`).
2. Proof-irrelevant `Eval` / `EvalVar` combinators and arbitrary-proof wrappers for
   every reused frozen Kether builder (`zeroAt`, `oneAt`, `succAt`, `kpairAt`,
   `hasPairAt`, `graphMapsAt`, `funcGraphAt`, `isOrdAt`, `isLimitOrdAt`,
   `isPowersetAt`, `isVonNeumannAt`, `isFiniteOrdAt`, `addAt`, `mulAt`, `natPairAt`).
3. Monomorphic affine length-cost calculus (`LEVEL4_SPEC §2.1`, Astra §7.5):
   `varCost v ≤ d + 1` for `WellScopedVar d v = true`, plus explicit `≤ C + K * d`
   certificates for every frozen Kether builder — never invoking `primrec_representable`
   and never evaluating compound formulas with `decide`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

namespace Kether.Garden

open Kether

universe u

/-! ## Section 1: Public Well-Scopedness Helpers -/

theorem ws_x (d : ℕ) : WellScopedVar d .x = true := rfl

theorem ws_b0 (d : ℕ) : WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

theorem ws_b1 (d : ℕ) : WellScopedVar (d + 2) (.b (.s .z)) = true := by
  simp [WellScopedVar, Index.toNat]

theorem ws_b2 (d : ℕ) : WellScopedVar (d + 3) (.b (.s (.s .z))) = true := by
  simp [WellScopedVar, Index.toNat]

theorem ws_varAt {d k : ℕ} (hk : k < d) : WellScopedVar d (varAt k) = true := by
  simp [varAt, WellScopedVar, toNat_ofNatIdx, hk]

theorem ws_liftBy {d n : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    WellScopedVar (d + n) (liftBy n v) = true := by
  induction n with
  | zero => simpa [liftBy] using hv
  | succ n ih => simpa [liftBy, Nat.add_assoc] using liftVar_wellScoped ih

theorem ws_e {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.e u v) = true := by
  simp [WellScoped, hu, hv]

theorem ws_m {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp [WellScoped, hu, hv]

theorem ws_n {d : ℕ} {φ : Formula} (h : WellScoped d φ = true) :
    WellScoped d (.n φ) = true := h

theorem ws_c {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp [WellScoped, hφ, hψ]

theorem ws_q {d : ℕ} {φ : Formula} (h : WellScoped (d + 1) φ = true) :
    WellScoped d (.q φ) = true := h

theorem ws_allN {d n : ℕ} {φ : Formula} (h : WellScoped (d + n) φ = true) :
    WellScoped d (allN n φ) = true := by
  induction n generalizing d with
  | zero => simpa [allN] using h
  | succ n ih =>
      have h' : WellScoped ((d + 1) + n) φ = true := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simpa [allN] using allF_wellScoped (ih (d := d + 1) h')

theorem ws_exN {d n : ℕ} {φ : Formula} (h : WellScoped (d + n) φ = true) :
    WellScoped d (exN n φ) = true := by
  induction n generalizing d with
  | zero => simpa [exN] using h
  | succ n ih =>
      have h' : WellScoped ((d + 1) + n) φ = true := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simpa [exN, WellScoped] using ih (d := d + 1) h'

/-! ## Section 2: Proof-Irrelevant Evaluation & Variable-Lookup Combinators -/

theorem eval_proof_irrel {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    {h₁ h₂ : WellScoped d φ = true} {a : M} {env : Fin d → M} :
    Eval E φ h₁ a env ↔ Eval E φ h₂ a env := by
  cases Subsingleton.elim h₁ h₂
  rfl

theorem evalVar_proof_irrel {M : Type u} {d : ℕ} {v : Var}
    {hv₁ hv₂ : WellScopedVar d v = true} {a : M} {env : Fin d → M} :
    EvalVar v hv₁ a env = EvalVar v hv₂ a env := by
  cases Subsingleton.elim hv₁ hv₂
  rfl

theorem evalVar_x_eq {M : Type u} {d : ℕ} {hv : WellScopedVar d .x = true}
    (a : M) (env : Fin d → M) : EvalVar .x hv a env = a := rfl

theorem evalVar_b0_eq {M : Type u} {d : ℕ} {hv : WellScopedVar (d + 1) (.b .z) = true}
    (a y : M) (env : Fin d → M) : EvalVar (.b .z) hv a (pushEnv y env) = y :=
  evalVar_bound_zero a y env

theorem evalVar_varAt_zero {M : Type u} {d : ℕ} {hv : WellScopedVar (d + 1) (varAt 0) = true}
    (a y : M) (env : Fin d → M) : EvalVar (varAt 0) hv a (pushEnv y env) = y :=
  evalVar_bound_zero a y env

theorem evalVar_varAt_succ {M : Type u} {d k : ℕ}
    (hk : k < d) {hv' : WellScopedVar (d + 1) (varAt (k + 1)) = true}
    (a y : M) (env : Fin d → M) :
    EvalVar (varAt (k + 1)) hv' a (pushEnv y env) =
      EvalVar (varAt k) (ws_varAt hk) a env := by
  simp only [varAt, ofNatIdx]
  exact evalVar_bound_under_push env a y

theorem evalVar_liftVar_eq {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {hv' : WellScopedVar (d + 1) (liftVar v) = true}
    (a y : M) (env : Fin d → M) :
    EvalVar (liftVar v) hv' a (pushEnv y env) = EvalVar v hv a env :=
  evalVar_liftVar_any hv a y env

theorem evalVar_liftBy_succ {M : Type u} {d n : ℕ} {v : Var}
    (hv : WellScopedVar (d + n) (liftBy n v) = true)
    {hv' : WellScopedVar (d + (n + 1)) (liftBy (n + 1) v) = true}
    (a y : M) (env : Fin (d + n) → M) :
    EvalVar (liftBy (n + 1) v) hv' a (pushEnv y env) =
      EvalVar (liftBy n v) hv a env := by
  simpa [liftBy] using evalVar_liftVar_any hv a y env

theorem eval_allF_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    {h : WellScoped d (allF φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allF φ) h a env ↔ ∀ y : M, Eval E φ h a (pushEnv y env) := by
  have hφ : WellScoped (d + 1) φ = true := by simpa [allF, WellScoped] using h
  have hEq : h = allF_wellScoped hφ := Subsingleton.elim _ _
  rw [hEq]
  exact eval_allF_iff (E := E) hφ a env

theorem eval_impF_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    {h : WellScoped d (impF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (impF φ ψ) h a env ↔ (Eval E φ hφ a env → Eval E ψ hψ a env) := by
  have hEq : h = impF_wellScoped hφ hψ := Subsingleton.elim _ _
  rw [hEq]
  exact eval_impF_iff (E := E) hφ hψ a env

theorem eval_orF_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    {h : WellScoped d (orF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (orF φ ψ) h a env ↔ (Eval E φ hφ a env ∨ Eval E ψ hψ a env) := by
  have hEq : h = orF_wellScoped hφ hψ := Subsingleton.elim _ _
  rw [hEq]
  exact eval_orF_iff (E := E) hφ hψ a env

theorem eval_iffF_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    {h : WellScoped d (iffF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (iffF φ ψ) h a env ↔ (Eval E φ hφ a env ↔ Eval E ψ hψ a env) := by
  have hEq : h = iffF_wellScoped hφ hψ := Subsingleton.elim _ _
  rw [hEq]
  exact eval_iffF_iff (E := E) hφ hψ a env

/-! ## Section 3: Arbitrary-Proof Rank-Model Wrappers for Reused Builders -/

theorem eval_zeroAt_any {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (zeroAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (zeroAt v) h A env ↔ (EvalVar v hv A env).val = ∅ :=
  eval_zeroAt_rankMem_iff hv A env

theorem eval_oneAt_any {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (oneAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (oneAt v) h A env ↔ (EvalVar v hv A env).val = ({∅} : ZFSet.{u}) :=
  eval_oneAt_rankMem_iff hv h A env

theorem eval_succAt_any {δ : Ordinal.{u}} {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (succAt inp out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (succAt inp out) h A env ↔
      (EvalVar out ho A env).val =
        insert (EvalVar inp hi A env).val (EvalVar inp hi A env).val := by
  have hEq : h = succAt_wellScoped hi ho := Subsingleton.elim _ _
  rw [hEq, eval_succAt_iff (E := rankMem) hi ho A env]
  constructor
  · intro hall
    apply ZFSet.ext
    intro w
    rw [ZFSet.mem_insert_iff, or_comm]
    by_cases hw : w ∈ ZFSet.vonNeumann δ
    · have hw' := hall ⟨w, hw⟩
      constructor
      · intro hwm
        rcases hw'.mp hwm with hm | heq
        · exact Or.inl hm
        · exact Or.inr (congrArg Subtype.val heq)
      · rintro (hm | rfl)
        · exact hw'.mpr (Or.inl hm)
        · exact hw'.mpr (Or.inr rfl)
    · have h1 : w ∉ (EvalVar out ho A env).val := fun hm =>
        hw ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar out ho A env).property hm)
      have h2 : ¬ (w ∈ (EvalVar inp hi A env).val ∨ w = (EvalVar inp hi A env).val) := by
        rintro (hm | rfl)
        · exact hw ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar inp hi A env).property hm)
        · exact hw (EvalVar inp hi A env).property
      exact iff_of_false h1 h2
  · intro heq z
    change z.val ∈ (EvalVar out ho A env).val ↔
      z.val ∈ (EvalVar inp hi A env).val ∨ z = EvalVar inp hi A env
    rw [heq, ZFSet.mem_insert_iff, or_comm]
    constructor
    · rintro (hm | hzv)
      · exact Or.inl hm
      · exact Or.inr (Subtype.ext hzv)
    · rintro (hm | rfl)
      · exact Or.inl hm
      · exact Or.inr rfl

theorem eval_kpairAt_any {δ : Ordinal.{u}} {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) {h : WellScoped d (kpairAt p a b) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (kpairAt p a b) h A env ↔
      (EvalVar p hp A env).val =
        ZFSet.pair (EvalVar a ha A env).val (EvalVar b hb A env).val := by
  have hEq : h = kpairAt_wellScoped hp ha hb := Subsingleton.elim _ _
  rw [hEq, eval_kpairAt_rankMem_iff hp ha hb A env, isKuratowskiPair_iff]

theorem eval_hasPairAt_any {δ : Ordinal.{u}} {d : ℕ} {a b T : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (hT : WellScopedVar d T = true) {h : WellScoped d (hasPairAt a b T) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (hasPairAt a b T) h A env ↔
      ZFSet.pair (EvalVar a ha A env).val (EvalVar b hb A env).val ∈ (EvalVar T hT A env).val := by
  have hEq : h = hasPairAt_wellScoped ha hb hT := Subsingleton.elim _ _
  rw [hEq]
  unfold hasPairAt
  simp only [Eval]
  constructor
  · rintro ⟨p, hkp, hpT⟩
    have hpeq := (eval_kpairAt_any (ws_b0 d) (liftVar_wellScoped ha) (liftVar_wellScoped hb)
      A (pushEnv p env)).mp hkp
    rw [evalVar_b0_eq, evalVar_liftVar_eq ha, evalVar_liftVar_eq hb] at hpeq
    change p.val ∈ (EvalVar (liftVar T) (liftVar_wellScoped hT) A (pushEnv p env)).val at hpT
    rw [evalVar_liftVar_eq hT, hpeq] at hpT
    exact hpT
  · intro hmem
    have hpV : ZFSet.pair (EvalVar a ha A env).val (EvalVar b hb A env).val ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar T hT A env).property hmem
    let p : RankModel δ := ⟨ZFSet.pair (EvalVar a ha A env).val (EvalVar b hb A env).val, hpV⟩
    refine ⟨p, ?_, ?_⟩
    · apply (eval_kpairAt_any (ws_b0 d) (liftVar_wellScoped ha) (liftVar_wellScoped hb)
        A (pushEnv p env)).mpr
      rw [evalVar_b0_eq, evalVar_liftVar_eq ha, evalVar_liftVar_eq hb]
    · change p.val ∈ (EvalVar (liftVar T) (liftVar_wellScoped hT) A (pushEnv p env)).val
      rw [evalVar_liftVar_eq hT]
      exact hmem

theorem eval_isOrdAt_any {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (isOrdAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isOrdAt v) h A env ↔ IsOrdSet (EvalVar v hv A env).val := by
  have hEq : h = isOrdAt_wellScoped hv := Subsingleton.elim _ _
  rw [hEq]
  exact eval_isOrdAt_rankMem_iff hv A env

theorem eval_isLimitOrdAt_any {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (isLimitOrdAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isLimitOrdAt v) h A env ↔
      IsOrdSet (EvalVar v hv A env).val ∧ Order.IsSuccLimit (EvalVar v hv A env).val.rank := by
  have hEq : h = isLimitOrdAt_wellScoped hv := Subsingleton.elim _ _
  rw [hEq]
  exact eval_isLimitOrdAt_rankMem_iff hv A env

theorem eval_isPowersetAt_any {δ : Ordinal.{u}} {d : ℕ} {v p : Var}
    (hv : WellScopedVar d v = true) (hp : WellScopedVar d p = true)
    {h : WellScoped d (isPowersetAt v p) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isPowersetAt v p) h A env ↔
      (EvalVar p hp A env).val = (EvalVar v hv A env).val.powerset := by
  have hEq : h = isPowersetAt_wellScoped hv hp := Subsingleton.elim _ _
  rw [hEq]
  exact eval_isPowersetAt_rankMem_iff hv hp A env

theorem eval_isVonNeumannAt_any {α δ : Ordinal.{u}} (hαδ : α + 4 ≤ δ)
    {d : ℕ} {A M : Var} (hA : WellScopedVar d A = true) (hM : WellScopedVar d M = true)
    {h : WellScoped d (isVonNeumannAt A M) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hAeq : (EvalVar A hA A0 env).val = α.toZFSet) :
    Eval rankMem (isVonNeumannAt A M) h A0 env ↔
      (EvalVar M hM A0 env).val = ZFSet.vonNeumann α := by
  have hEq : h = isVonNeumannAt_wellScoped hA hM := Subsingleton.elim _ _
  rw [hEq]
  exact eval_isVonNeumannAt_rankMem_iff hαδ hA hM A0 env hAeq

theorem eval_isFiniteOrdAt_any {δ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) {h : WellScoped d (isFiniteOrdAt v) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isFiniteOrdAt v) h A env ↔
      ∃ m : ℕ, (EvalVar v hv A env).val = vnNat.{u} m := by
  have hEq : h = isFiniteOrdAt_wellScoped hv := Subsingleton.elim _ _
  rw [hEq]
  exact eval_isFiniteOrdAt_rankMem_iff hv A env

theorem eval_addAt_any {δ : Ordinal.{u}} (hδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true) {h : WellScoped d (addAt a b o) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem (addAt a b o) h A env ↔ (EvalVar o ho A env).val = vnNat.{u} (m + n) := by
  have hEq : h = addAt_relWellScoped2 ha hb ho := Subsingleton.elim _ _
  rw [hEq]
  exact addAt_represents2 hδ ha hb ho A env m n hm hn

theorem eval_mulAt_any {δ : Ordinal.{u}} (hδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true) {h : WellScoped d (mulAt a b o) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem (mulAt a b o) h A env ↔ (EvalVar o ho A env).val = vnNat.{u} (m * n) := by
  have hEq : h = mulAt_relWellScoped2 ha hb ho := Subsingleton.elim _ _
  rw [hEq]
  exact mulAt_represents2 hδ ha hb ho A env m n hm hn

theorem eval_natPairAt_any {δ : Ordinal.{u}} (hδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true) {h : WellScoped d (natPairAt a b o) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem (natPairAt a b o) h A env ↔
      (EvalVar o ho A env).val = vnNat.{u} (Nat.pair m n) := by
  have hEq : h = natPairAt_relWellScoped2 ha hb ho := Subsingleton.elim _ _
  rw [hEq]
  exact natPairAt_represents2 hδ ha hb ho A env m n hm hn

/-! ## Section 4: Monomorphic Affine Length-Cost Calculus (`LEVEL4_SPEC §2.1`, Astra §7.5) -/

/-- Encoded character cost of a variable. -/
def varCost (v : Var) : ℕ := (encodeVar v).length

theorem encodeIdx_length (i : Index) : (encodeIdx i).length = i.toNat + 1 := by
  induction i with
  | z => rfl
  | s i ih => simp [encodeIdx, Index.toNat, ih]

theorem varCost_x : varCost .x = 1 := rfl

theorem varCost_b (i : Index) : varCost (.b i) = i.toNat + 2 := by
  simp [varCost, encodeVar, encodeIdx_length]

theorem varCost_varAt (k : ℕ) : varCost (varAt k) = k + 2 := by
  rw [varAt, varCost_b, toNat_ofNatIdx]

theorem varCost_liftVar_le (v : Var) : varCost (liftVar v) ≤ varCost v + 1 := by
  cases v with
  | x => decide
  | b i => simp [liftVar, varCost_b, Index.toNat]

theorem varCost_liftVar_iter_le (n : ℕ) (v : Var) :
    varCost (liftVar^[n] v) ≤ varCost v + n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (varCost_liftVar_le _) (by omega)

theorem varCost_liftBy_le (n : ℕ) (v : Var) : varCost (liftBy n v) ≤ varCost v + n := by
  induction n with
  | zero => simp [liftBy]
  | succ n ih =>
      simp only [liftBy]
      exact le_trans (varCost_liftVar_le _) (by omega)

theorem varCost_le_of_ws {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    varCost v ≤ d + 1 := by
  cases v with
  | x => simp [varCost_x]
  | b i =>
      have hi : i.toNat < d := by simpa [WellScopedVar] using of_decide_eq_true hv
      rw [varCost_b]
      omega

theorem encodeVar_len_of_ws {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (encodeVar v).length ≤ d + 1 := varCost_le_of_ws hv

theorem encodeVar_liftVar_of_ws {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (encodeVar (liftVar v)).length ≤ d + 2 :=
  varCost_le_of_ws (liftVar_wellScoped hv)

theorem encodeVar_liftIter_of_ws {d : ℕ} (n : ℕ) {v : Var} (hv : WellScopedVar d v = true) :
    (encodeVar (liftVar^[n] v)).length ≤ d + n + 1 := by
  have h1 := varCost_liftVar_iter_le n v
  have h2 := varCost_le_of_ws hv
  change varCost (liftVar^[n] v) ≤ d + n + 1
  omega

theorem encodeVar_liftBy_of_ws {d : ℕ} (n : ℕ) {v : Var} (hv : WellScopedVar d v = true) :
    (encodeVar (liftBy n v)).length ≤ d + n + 1 :=
  varCost_le_of_ws (ws_liftBy (n := n) hv)

theorem allN_len (n : ℕ) (φ : Formula) : (allN n φ).len = φ.len + 3 * n := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
      simp only [allN, allF_len, ih]
      omega

theorem exN_len (n : ℕ) (φ : Formula) : (exN n φ).len = φ.len + n := by
  induction n with
  | zero => simp [exN]
  | succ n ih =>
      simp only [exN, formula_len_q, ih]
      omega

/-! ### Explicit Affine Length Certificates for Reused Frozen Kether Builders -/

theorem zeroAt_len_le {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (zeroAt v).len ≤ 9 + d := by
  rw [zeroAt_len]
  have := encodeVar_liftVar_of_ws hv
  omega

theorem oneAt_len_le {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (oneAt v).len ≤ 66 + 2 * d := by
  rw [oneAt_len]
  have := encodeVar_liftIter_of_ws 2 hv
  omega

theorem succAt_len_le {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true) :
    (succAt inp out).len ≤ 48 + 6 * d := by
  rw [succAt_len]
  have h1 := encodeVar_liftVar_of_ws hi
  have h2 := encodeVar_liftVar_of_ws ho
  omega

theorem kpairAt_len_le {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    (kpairAt p a b).len ≤ 158 + 8 * d := by
  rw [kpairAt_len]
  have h1 := encodeVar_liftIter_of_ws 3 hp
  have h2 := encodeVar_liftIter_of_ws 3 ha
  have h3 := encodeVar_liftIter_of_ws 3 hb
  omega

theorem hasPairAt_len_le {d : ℕ} {a b T : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (hT : WellScopedVar d T = true) :
    (hasPairAt a b T).len ≤ 173 + 9 * d := by
  unfold hasPairAt
  rw [formula_len_q, formula_len_c, formula_len_m]
  have hkp := kpairAt_len_le (ws_b0 d) (liftVar_wellScoped ha) (liftVar_wellScoped hb)
  have hT1 := encodeVar_liftVar_of_ws hT
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem graphMapsAt_len_le {d : ℕ} {F a b : Var}
    (hF : WellScopedVar d F = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    (graphMapsAt F a b).len ≤ 173 + 7 * d := by
  rw [graphMapsAt_len]
  have h1 := encodeVar_liftVar_of_ws hF
  have h2 := encodeVar_liftIter_of_ws 4 ha
  have h3 := encodeVar_liftIter_of_ws 4 hb
  omega

theorem funcGraphAt_len_le {d : ℕ} {F D : Var}
    (hF : WellScopedVar d F = true) (hD : WellScopedVar d D = true) :
    (funcGraphAt F D).len ≤ 597 + 5 * d := by
  rw [funcGraphAt_len]
  have h1 := encodeVar_liftVar_of_ws hF
  have h2 := encodeVar_liftIter_of_ws 3 hF
  have h3 := encodeVar_liftIter_of_ws 4 hF
  have h4 := encodeVar_liftVar_of_ws hD
  have h5 := encodeVar_liftIter_of_ws 3 hD
  omega

theorem isOrdAt_len_le {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (isOrdAt v).len ≤ 72 + 3 * d := by
  change (ordinalAt v).len ≤ 72 + 3 * d
  rw [ordinalAt_len]
  have h1 := encodeVar_liftVar_of_ws hv
  have h2 := encodeVar_liftIter_of_ws 2 hv
  omega

theorem isLimitOrdAt_len_le {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (isLimitOrdAt v).len ≤ 120 + 6 * d := by
  unfold isLimitOrdAt
  rw [formula_len_c, formula_len_c, formula_len_n, allF_len, impF_len, formula_len_m,
    formula_len_q, formula_len_c, formula_len_m, formula_len_m]
  have h1 := isOrdAt_len_le hv
  have h2 := zeroAt_len_le hv
  have h3 := encodeVar_liftVar_of_ws hv
  have h4 := encodeVar_liftVar_of_ws (liftVar_wellScoped hv)
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  have hb1 : (encodeVar (.b (.s .z))).length = 3 := rfl
  omega

theorem isPowersetAt_len_le {d : ℕ} {v p : Var}
    (hv : WellScopedVar d v = true) (hp : WellScopedVar d p = true) :
    (isPowersetAt v p).len ≤ 64 + 4 * d := by
  unfold isPowersetAt
  rw [formula_len_n, formula_len_q, formula_len_n, iffF_len, formula_len_m,
    allF_len, impF_len, formula_len_m, formula_len_m]
  have hp1 := encodeVar_liftVar_of_ws hp
  have hv2 := encodeVar_liftVar_of_ws (liftVar_wellScoped hv)
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  have hb1 : (encodeVar (.b (.s .z))).length = 3 := rfl
  omega

theorem isVonNeumannAt_len_le {d : ℕ} {A M : Var}
    (hA : WellScopedVar d A = true) (hM : WellScopedVar d M = true) :
    (isVonNeumannAt A M).len ≤ 3000 + 130 * d := by
  unfold isVonNeumannAt isRankSeqAt isRankSeqCleanAt isRankSeqFuncAt
    isRankSeqZeroAt isRankSeqSuccAt isRankSeqLimitAt
  simp only [formula_len_q, formula_len_c, allF_len, allN_len, exN_len, impF_len,
    orF_len, iffF_len, formula_len_m, formula_len_e]
  have hA1 := liftVar_wellScoped hA
  have hM1 := liftVar_wellScoped hM
  have hOrd := isOrdAt_len_le hA1
  have hkp1 := kpairAt_len_le (d := d + 4) (p := varAt 2) (a := varAt 1) (b := varAt 0)
    (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
  have hhp1 := hasPairAt_len_le (d := d + 3) (a := varAt 1) (b := varAt 0)
    (T := liftBy 2 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) (ws_b0 d))
  have hhp2 := hasPairAt_len_le (d := d + 4) (a := varAt 2) (b := varAt 0)
    (T := liftBy 3 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) (ws_b0 d))
  have hhp3 := hasPairAt_len_le (d := d + 5) (a := varAt 1) (b := varAt 0)
    (T := liftBy 4 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) (ws_b0 d))
  have hhp4 := hasPairAt_len_le (d := d + 6) (a := varAt 1) (b := varAt 0)
    (T := liftBy 5 (.b .z)) (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) (ws_b0 d))
  have hhp5 := hasPairAt_len_le hA1 hM1 (ws_b0 d)
  have hz1 := zeroAt_len_le (d := d + 3) (v := varAt 1) (ws_varAt (by omega))
  have hz2 := zeroAt_len_le (d := d + 3) (v := varAt 0) (ws_varAt (by omega))
  have hsc := succAt_len_le (d := d + 5) (inp := varAt 3) (out := varAt 1)
    (ws_varAt (by omega)) (ws_varAt (by omega))
  have hps := isPowersetAt_len_le (d := d + 5) (v := varAt 2) (p := varAt 0)
    (ws_varAt (by omega)) (ws_varAt (by omega))
  have hlm := isLimitOrdAt_len_le (d := d + 3) (v := varAt 1) (ws_varAt (by omega))
  have eA2 := encodeVar_liftVar_of_ws hA1
  have eA3 := encodeVar_liftBy_of_ws 2 hA1
  have eA4 := encodeVar_liftBy_of_ws 3 hA1
  have eb1 := encodeVar_liftVar_of_ws (ws_b0 d)
  have ev0 : (encodeVar (varAt 0)).length = 2 := by rw [← varCost, varCost_varAt]
  have ev1 : (encodeVar (varAt 1)).length = 3 := by rw [← varCost, varCost_varAt]
  have ev2 : (encodeVar (varAt 2)).length = 4 := by rw [← varCost, varCost_varAt]
  have ev4 : (encodeVar (varAt 4)).length = 6 := by rw [← varCost, varCost_varAt]
  have eb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem isFiniteOrdAt_len_le {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (isFiniteOrdAt v).len ≤ 320 + 24 * d := by
  unfold isFiniteOrdAt isEpsConnexAt isZeroOrSuccAt
  change (Formula.c (transAt v) _).len ≤ 320 + 24 * d
  simp only [formula_len_c, allF_len, impF_len, orF_len, formula_len_q, formula_len_m,
    formula_len_e]
  have htr := transAt_len v
  have hz1 := zeroAt_len_le hv
  have hs1 := succAt_len_le (ws_b0 d) (liftVar_wellScoped hv)
  have hz2 := zeroAt_len_le (ws_b0 d)
  have hs2 := succAt_len_le (ws_b0 (d + 1)) (liftVar_wellScoped (ws_b0 d))
  have ev1 := encodeVar_liftVar_of_ws hv
  have ev2 := encodeVar_liftIter_of_ws 2 hv
  have ev2' := encodeVar_liftVar_of_ws (liftVar_wellScoped hv)
  have eb0 : (encodeVar (.b .z)).length = 2 := rfl
  have eb1 : (encodeVar (.b (.s .z))).length = 3 := rfl
  have elb0 : (encodeVar (liftVar (.b .z))).length = 3 := rfl
  omega

theorem addAt_len_le {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true) :
    (addAt a b o).len ≤ 1800 + 60 * d := by
  unfold addAt addBase addStep
  simp only [formula_len_q, formula_len_c, allF_len, impF_len, formula_len_m]
  have hb2 := liftVar_wellScoped (liftVar_wellScoped hb)
  have ho2 := liftVar_wellScoped (liftVar_wellScoped ho)
  have hs1 := succAt_len_le hb2 (ws_b0 (d + 1))
  have hfg := funcGraphAt_len_le (ws_b1 d) (ws_b0 (d + 1))
  have hz := zeroAt_len_le (ws_b0 (d + 2))
  have hgm1 := graphMapsAt_len_le (ws_b2 d) (ws_b0 (d + 2))
    (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))
  have hgm2 := graphMapsAt_len_le (d := d + 6)
    (F := .b (.s (.s (.s (.s (.s .z)))))) (a := .b (.s (.s (.s .z)))) (b := .b (.s .z))
    (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat]) (ws_b1 (d + 4))
  have hgm3 := graphMapsAt_len_le (d := d + 6)
    (F := .b (.s (.s (.s (.s (.s .z)))))) (a := .b (.s (.s .z))) (b := .b .z)
    (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat]) (ws_b0 (d + 5))
  have hgm4 := graphMapsAt_len_le (ws_b1 d) hb2 ho2
  have hs2 := succAt_len_le (ws_b1 (d + 2)) (ws_b0 (d + 3))
  have hs3 := succAt_len_le (ws_b1 (d + 4)) (ws_b0 (d + 5))
  have eb3 := encodeVar_liftVar_of_ws hb2
  have eb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem mulAt_len_le {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true) :
    (mulAt a b o).len ≤ 4000 + 120 * d := by
  unfold mulAt mulBase mulStep
  simp only [formula_len_q, formula_len_c, allF_len, impF_len, formula_len_m]
  have hb2 := liftVar_wellScoped (liftVar_wellScoped hb)
  have ho2 := liftVar_wellScoped (liftVar_wellScoped ho)
  have ha6 : WellScopedVar (d + 6) (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar a)))))) = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))))
  have hs1 := succAt_len_le hb2 (ws_b0 (d + 1))
  have hfg := funcGraphAt_len_le (ws_b1 d) (ws_b0 (d + 1))
  have hz := zeroAt_len_le (ws_b0 (d + 2))
  have hgm1 := graphMapsAt_len_le (ws_b2 d) (ws_b0 (d + 2)) (ws_b0 (d + 2))
  have hgm2 := graphMapsAt_len_le (d := d + 6)
    (F := .b (.s (.s (.s (.s (.s .z)))))) (a := .b (.s (.s (.s .z)))) (b := .b (.s .z))
    (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat]) (ws_b1 (d + 4))
  have hgm3 := graphMapsAt_len_le (d := d + 6)
    (F := .b (.s (.s (.s (.s (.s .z)))))) (a := .b (.s (.s .z))) (b := .b .z)
    (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat]) (ws_b0 (d + 5))
  have hgm4 := graphMapsAt_len_le (ws_b1 d) hb2 ho2
  have hs2 := succAt_len_le (ws_b1 (d + 2)) (ws_b0 (d + 3))
  have hadd := addAt_len_le ha6 (ws_b1 (d + 4)) (ws_b0 (d + 5))
  have eb3 := encodeVar_liftVar_of_ws hb2
  have eb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem natPairAt_len_le {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true) :
    (natPairAt a b o).len ≤ 16000 + 460 * d := by
  unfold natPairAt
  simp only [orF_len, formula_len_c, formula_len_n, formula_len_q, formula_len_m]
  have hm1 := mulAt_len_le (liftVar_wellScoped hb) (liftVar_wellScoped hb) (ws_b0 d)
  have ha1 := addAt_len_le (ws_b0 d) (liftVar_wellScoped ha) (liftVar_wellScoped ho)
  have hm2 := mulAt_len_le (liftVar_wellScoped (liftVar_wellScoped ha))
    (liftVar_wellScoped (liftVar_wellScoped ha)) (ws_b1 d)
  have ha2 := addAt_len_le (ws_b1 d) (liftVar_wellScoped (liftVar_wellScoped ha)) (ws_b0 (d + 1))
  have ha3 := addAt_len_le (ws_b0 (d + 1)) (liftVar_wellScoped (liftVar_wellScoped hb))
    (liftVar_wellScoped (liftVar_wellScoped ho))
  have ea := encodeVar_len_of_ws ha
  have eb := encodeVar_len_of_ws hb
  omega

theorem iterOneAt_len_le {R : RelBuilder} {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true) :
    (iterOneAt R inp out).len ≤ (R (.b (.s .z)) (.b .z)).len + 1600 + 11 * d := by
  rw [iterOneAt_len]
  have h1 := encodeVar_liftIter_of_ws 3 hi
  have h2 := encodeVar_liftIter_of_ws 6 hi
  have h3 := encodeVar_liftIter_of_ws 6 ho
  omega

end Kether.Garden
