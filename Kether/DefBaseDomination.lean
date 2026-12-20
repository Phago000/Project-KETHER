/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module
public import Kether.LadderLocate
public import Kether.LeastTI
/-! # Dominance from definable bases This file develops the capture-avoiding substitution of the
distinguished free variable by a bound variable, the notion of a definable ordinal in a rank model,
closure of definability under `+ω`, and a definable-base simulator for the diagonal function. The
main theorem `def_plusω_dom` states that every definable base below the least `TI` ordinal is
eventually dominated by that ordinal after adding `ω`. The large-cardinal hypothesis remains an
explicit parameter throughout. -/
@[expose] public section
namespace Kether
universe u
/-! ## Section 1: Capture-avoiding substitution at `.x` -/
/-- Replace the distinguished free variable `.x` by `v`. -/
def substXVar (v : Var) : Var → Var
  | .x => v
  | .b i => .b i
/-- Substitute `v` for `.x` in a formula, lifting the target under `.q`. -/
def substX (v : Var) : Formula → Formula
  | .e u w => .e (substXVar v u) (substXVar v w)
  | .m u w => .m (substXVar v u) (substXVar v w)
  | .n φ => .n (substX v φ)
  | .c φ ψ => .c (substX v φ) (substX v ψ)
  | .q φ => .q (substX (liftVar v) φ)
private theorem ws_e {d : ℕ} {u v : Var} (hu : WellScopedVar d u = true) (hv : WellScopedVar d v =
  true) : WellScoped d (.e u v) = true := (by
  simp [WellScoped, hu, hv])
private theorem ws_m {d : ℕ} {u v : Var} (hu : WellScopedVar d u = true) (hv : WellScopedVar d v =
  true) : WellScoped d (.m u v) = true := (by
  simp [WellScoped, hu, hv])
private theorem ws_n {d : ℕ} {φ : Formula} (hφ : WellScoped d φ = true) : WellScoped d (.n φ) =
  true := (by
  simpa [WellScoped] using hφ)
private theorem ws_c {d : ℕ} {φ ψ : Formula} (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ =
  true) : WellScoped d (.c φ ψ) = true := (by
  simp [WellScoped, hφ, hψ])
private theorem ws_q {d : ℕ} {φ : Formula} (hφ : WellScoped (d + 1) φ = true) : WellScoped d (.q φ)
  = true := (by
  simpa [WellScoped] using hφ)
private theorem ws_b0 (d : ℕ) : WellScopedVar (d + 1) (.b .z) = true := (by
  simp only [WellScopedVar, Index.toNat]; exact decide_eq_true (by
    omega))
private theorem ws_b1 (d : ℕ) : WellScopedVar (d + 2) (.b (.s .z)) = true := (by
  simp only [WellScopedVar, Index.toNat]; exact decide_eq_true (by
    omega))
@[simp] private theorem pushEnv_mk_zero {M : Type u} {d : ℕ} (y : M) (env : Fin d → M) (h : (0 : ℕ)
  < d + 1) : pushEnv y env ⟨0, h⟩ = y := rfl
@[simp] private theorem pushEnv_mk_one {M : Type u} {d : ℕ} (y : M) (env : Fin (d + 1) → M) (h : (0
  : ℕ) + 1 < d + 2) : pushEnv y env ⟨0 + 1, h⟩ = env ⟨0, Nat.zero_lt_succ d⟩ := rfl
theorem substXVar_wellScoped {k n : ℕ} (hkn : k ≤ n) {v u : Var} (hv : WellScopedVar n v = true) (hu
  : WellScopedVar k u = true) : WellScopedVar n (substXVar v u) = true := by
  cases u with
  | x => simpa [substXVar] using hv
  | b i =>
      have hi : Index.toNat i < k := (by
        simpa only [WellScopedVar, decide_eq_true_eq] using hu); simp only [substXVar,
          WellScopedVar, decide_eq_true_eq]; omega
theorem substX_wellScoped {k n : ℕ} (hkn : k ≤ n) {v : Var} (hv : WellScopedVar n v = true) {φ :
  Formula} (hφ : WellScoped k φ = true) : WellScoped n (substX v φ) = true := by
  induction φ generalizing k n v with
  | e u w =>
      have h' : WellScopedVar k u = true ∧ WellScopedVar k w = true := (by
        simpa [WellScoped, Bool.and_eq_true] using hφ); simpa only [substX] using ws_e
        (substXVar_wellScoped hkn hv h'.1) (substXVar_wellScoped hkn hv h'.2)
  | m u w =>
      have h' : WellScopedVar k u = true ∧ WellScopedVar k w = true := (by
        simpa [WellScoped, Bool.and_eq_true] using hφ); simpa only [substX] using ws_m
        (substXVar_wellScoped hkn hv h'.1) (substXVar_wellScoped hkn hv h'.2)
  | n φ ih =>
      simpa only [substX] using ws_n (ih hkn hv hφ)
  | c φ ψ ihφ ihψ =>
      have h' : WellScoped k φ = true ∧ WellScoped k ψ = true := (by
        simpa [WellScoped, Bool.and_eq_true] using hφ); simpa only [substX] using ws_c (ihφ hkn hv
          h'.1) (ihψ hkn hv h'.2)
  | q φ ih =>
      have hbody : WellScoped (k + 1) φ = true := (by
        simpa only [WellScoped] using hφ); simpa only [substX] using ws_q
        (ih (Nat.succ_le_succ hkn) (liftVar_wellScoped hv) hbody)
theorem evalVar_substXVar {M : Type u} {k n : ℕ} (hkn : k ≤ n) {v u : Var} (hv : WellScopedVar n v =
  true) (hu : WellScopedVar k u = true) (A : M) (σ : Fin k → M) (env : Fin n → M) (hagree : ∀ i (hi
  : i < k), σ ⟨i, hi⟩ = env ⟨i, lt_of_lt_of_le hi hkn⟩) : EvalVar (substXVar v u)
  (substXVar_wellScoped hkn hv hu) A env = EvalVar u hu (EvalVar v hv A env) σ := by
  cases u with
  | x => rfl
  | b i =>
      have hi : Index.toNat i < k := (by
        simpa only [WellScopedVar, decide_eq_true_eq] using hu); simp only [substXVar, EvalVar];
          exact (hagree (Index.toNat i) hi).symm
theorem eval_substX_iff {M : Type u} (E : M → M → Prop) {k n : ℕ} (hkn : k ≤ n) {v : Var} (hv :
  WellScopedVar n v = true) {φ : Formula} (hφ : WellScoped k φ = true) (A : M) (σ : Fin k → M) (env
  : Fin n → M) (hagree : ∀ i (hi : i < k), σ ⟨i, hi⟩ = env ⟨i, lt_of_lt_of_le hi hkn⟩) : Eval E
  (substX v φ) (substX_wellScoped hkn hv hφ) A env ↔ Eval E φ hφ (EvalVar v hv A env) σ := by
  induction φ generalizing k n v with
  | e u w =>
      have h' : WellScopedVar k u = true ∧ WellScopedVar k w = true := (by
        simpa [WellScoped, Bool.and_eq_true] using hφ); simp only [substX, Eval]
      rw [evalVar_substXVar hkn hv h'.1 A σ env hagree,
        evalVar_substXVar hkn hv h'.2 A σ env hagree]
  | m u w =>
      have h' : WellScopedVar k u = true ∧ WellScopedVar k w = true := (by
        simpa [WellScoped, Bool.and_eq_true] using hφ); simp only [substX, Eval]
      rw [evalVar_substXVar hkn hv h'.1 A σ env hagree,
        evalVar_substXVar hkn hv h'.2 A σ env hagree]
  | n φ ih =>
      simp only [substX, Eval]; exact not_congr (ih hkn hv hφ σ env hagree)
  | c φ ψ ihφ ihψ =>
      have h' : WellScoped k φ = true ∧ WellScoped k ψ = true := (by
        simpa [WellScoped, Bool.and_eq_true] using hφ); simp only [substX, Eval]; exact and_congr
          (ihφ hkn hv h'.1 σ env hagree)
        (ihψ hkn hv h'.2 σ env hagree)
  | q φ ih =>
      have hbody : WellScoped (k + 1) φ = true := (by
        simpa only [WellScoped] using hφ); simp only [substX, Eval]; apply exists_congr; intro y
      have hagree' : ∀ i (hi : i < k + 1),
          pushEnv y σ ⟨i, hi⟩ =
            pushEnv y env ⟨i, lt_of_lt_of_le hi (Nat.succ_le_succ hkn)⟩ := by
        intro i hi
        cases i with
        | zero => rfl
        | succ j =>
            simp only [pushEnv]; exact hagree j (by omega)
      have hstep := ih (Nat.succ_le_succ hkn) (liftVar_wellScoped hv) hbody
        (pushEnv y σ) (pushEnv y env) hagree'
      rw [evalVar_liftVar hv A y env] at hstep; exact hstep
theorem eval_substX_closed_iff {M : Type u} (E : M → M → Prop) {n : ℕ} {v : Var} (hv : WellScopedVar
  n v = true) {φ : Formula} (hφ : WellScoped 0 φ = true) (A : M) (env : Fin n → M) : Eval E (substX
  v φ) (substX_wellScoped (Nat.zero_le n) hv hφ) A env ↔ Eval E φ hφ (EvalVar v hv A env)
  Fin.elim0 := by
  simpa using eval_substX_iff (M := M) E (Nat.zero_le n) hv hφ A Fin.elim0 env
    (by intro i hi; omega)
/-! ## Section 2: Definable ordinals and closure under `+ω` -/
/-- An ordinal `α < δ` is definable in `V_δ` when a closed formula names its von Neumann ordinal
exactly in every rank model at height `δ`. -/
def DefinableOrd (δ α : Ordinal.{u}) : Prop := α < δ ∧ ∃ (φ : Formula) (hφ : WellScoped 0 φ = true),
    ∀ A : RankModel δ, Eval (@rankMem δ) φ hφ A Fin.elim0 ↔ A.val = α.toZFSet
theorem isSuccLimit_add_omega0 (α : Ordinal.{u}) : Order.IsSuccLimit (α + Ordinal.omega0) :=
  Ordinal.isSuccLimit_add α Ordinal.isSuccLimit_omega0
theorem add_omega0_le_of_isSuccLimit_of_lt {α γ : Ordinal.{u}} (hγ : Order.IsSuccLimit γ) (hαγ : α <
  γ) : α + Ordinal.omega0 ≤ γ := by
  have hstep : ∀ n : ℕ, α + (n : Ordinal.{u}) < γ := by
    intro n
    induction n with
    | zero => simpa using hαγ
    | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]; exact hγ.succ_lt ih
  have hd : ∀ n : ℕ, (n : Ordinal.{u}) < γ - α := (by
    intro n; have h1 : α + (n : Ordinal.{u}) < α + (γ - α) := (by
      rw [Ordinal.add_sub_cancel_of_le hαγ.le]; exact hstep n); exact (add_lt_add_iff_left α).mp
        h1); have hω : Ordinal.omega0 ≤ γ - α := (by
        by_contra hnot; have hlt : γ - α < Ordinal.omega0 := lt_of_not_ge hnot; rcases
          Ordinal.lt_omega0.mp hlt with ⟨n, hn⟩; have h := hd n; rw [hn] at h; exact (lt_irrefl _)
          h); have hle := add_le_add_right hω α; rwa [Ordinal.add_sub_cancel_of_le hαγ.le] at hle
def addOmegaDef (φ : Formula) : Formula := .c (isLimitOrdAt .x)
    (.q
      (.c (substX (.b .z) φ)
        (.c (.m (.b .z) .x)
          (.n
            (.q
              (.c (.m (.b .z) .x)
                (.c (isLimitOrdAt (.b .z)) (.m (.b (.s .z)) (.b .z)))))))))
theorem addOmegaDef_wellScoped {φ : Formula} (hφ : WellScoped 0 φ = true) : WellScoped 0
  (addOmegaDef φ) = true := by
  unfold addOmegaDef; apply ws_c
  · exact isLimitOrdAt_wellScoped (v := .x) (by simp [WellScopedVar])
  · apply ws_q
    apply ws_c
    · exact substX_wellScoped (Nat.zero_le 1) (ws_b0 0) hφ
    · apply ws_c
      · exact ws_m (ws_b0 0) (by simp [WellScopedVar])
      · apply ws_n
        apply ws_q; apply ws_c
        · exact ws_m (ws_b0 1) (by simp [WellScopedVar])
        · apply ws_c
          · exact isLimitOrdAt_wellScoped (ws_b0 1)
          · exact ws_m (ws_b1 0) (ws_b0 1)
private theorem evalVar_bz_push {M : Type u} {d : ℕ} (A : M) (y : M) (env : Fin d → M) : EvalVar (.b
  .z) (ws_b0 d) A (pushEnv y env) = y := (by
  simp only [EvalVar, Index.toNat]; change pushEnv y env (0 : Fin (d + 1)) = y; rw [pushEnv_zero])
private theorem evalVar_b1z_push {M : Type u} {d : ℕ} (A : M) (y z : M) (env : Fin d → M) : EvalVar
  (.b (.s .z)) (ws_b1 d) A (pushEnv z (pushEnv y env)) = y := (by
  simp only [EvalVar, Index.toNat]; change pushEnv z (pushEnv y env) (Fin.succ (0 : Fin (d + 1))) =
    y; rw [pushEnv_succ, pushEnv_zero])
theorem eval_addOmegaDef_iff {δ α : Ordinal.{u}} (hαω : α + Ordinal.omega0 < δ) {φ : Formula} (hφ :
  WellScoped 0 φ = true) (hdef : ∀ A : RankModel δ, Eval (@rankMem δ) φ hφ A Fin.elim0 ↔ A.val =
  α.toZFSet) (B : RankModel δ) : Eval (@rankMem δ) (addOmegaDef φ) (addOmegaDef_wellScoped hφ) B
  Fin.elim0 ↔ B.val = (α + Ordinal.omega0).toZFSet := by
  have hαδ : α < δ := lt_trans (lt_add_of_pos_right α Ordinal.omega0_pos) hαω; unfold addOmegaDef;
    simp only [Eval, EvalVar, Index.toNat, pushEnv_mk_zero, pushEnv_mk_one, rankMem]; constructor
  · rintro ⟨hLim, y, hSubst, hMem, hNo⟩
    rw [eval_isLimitOrdAt_rankMem_iff (d := 0) (v := .x) (by
      decide) B Fin.elim0] at hLim; simp only [EvalVar] at hLim
    have hyEval : EvalVar (.b .z) (ws_b0 0) B (pushEnv y Fin.elim0) = y := evalVar_bz_push B y
      (Fin.elim0)
    have hyφ : Eval rankMem φ hφ y Fin.elim0 := by
      have h := (eval_substX_closed_iff (M := RankModel δ) (@rankMem δ) (n := 1)
        (v := .b .z) (ws_b0 0) hφ B (pushEnv y Fin.elim0)).mp hSubst
      rwa [hyEval] at h
    have hyval : y.val = α.toZFSet := (hdef y).mp hyφ; rcases hLim with ⟨hOrd, hLimRank⟩; rcases
      isOrdSet_iff_exists_toZFSet.mp hOrd with ⟨β, hβeq⟩; have hβlim : Order.IsSuccLimit β := (by
      have h := hLimRank; rw [hβeq, Ordinal.rank_toZFSet] at h; exact h); have hαβ : α < β := (by
        have h : α.toZFSet ∈ β.toZFSet := (by
          simpa only [hyval, hβeq] using hMem); exact Ordinal.toZFSet_mem_toZFSet_iff.mp h)
    have hle : α + Ordinal.omega0 ≤ β := add_omega0_le_of_isSuccLimit_of_lt hβlim hαβ
    have hβle : β ≤ α + Ordinal.omega0 := by
      by_contra hnot; have hβlt : α + Ordinal.omega0 < β := lt_of_not_ge hnot
      let c : RankModel δ := ⟨(α + Ordinal.omega0).toZFSet, by
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact hαω⟩
      have hcMem : c.val ∈ B.val := (by rw [hβeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlt)
      have hcEval : EvalVar (.b .z) (ws_b0 1) B (pushEnv c (pushEnv y Fin.elim0)) = c :=
        evalVar_bz_push B c (pushEnv y Fin.elim0)
      have hcLim : Eval rankMem (isLimitOrdAt (.b .z))
          (by decide : WellScoped 2 (isLimitOrdAt (.b .z)) = true)
          B (pushEnv c (pushEnv y Fin.elim0)) := by
        rw [eval_isLimitOrdAt_rankMem_iff (d := 2) (v := .b .z) (by decide) B
          (pushEnv c (pushEnv y Fin.elim0)), hcEval]
        refine ⟨isOrdSet_iff_exists_toZFSet.mpr ⟨α + Ordinal.omega0, rfl⟩, ?_⟩; have h :=
          isSuccLimit_add_omega0 α; simpa only [c, Ordinal.rank_toZFSet] using h
      have hyc : y.val ∈ c.val := by
        rw [hyval]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (lt_add_of_pos_right α Ordinal.omega0_pos)
      exact hNo ⟨c, hcMem, hcLim, hyc⟩
    have hβeqω : β = α + Ordinal.omega0 := le_antisymm hβle hle; rw [hβeq, hβeqω]
  · intro hB
    have hOrd : IsOrdSet B.val := (by
      rw [hB]; exact isOrdSet_iff_exists_toZFSet.mpr ⟨α + Ordinal.omega0, rfl⟩); have hLimRank :
        Order.IsSuccLimit B.val.rank := (by
        rw [hB, Ordinal.rank_toZFSet]; exact isSuccLimit_add_omega0 α); constructor
    · exact (eval_isLimitOrdAt_rankMem_iff (d := 0) (v := .x) (by decide) B Fin.elim0).mpr
        ⟨hOrd, hLimRank⟩
    · let y : RankModel δ := ⟨α.toZFSet, by
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact hαδ⟩
      refine ⟨y, ?_, ?_, ?_⟩
      · have hyEval : EvalVar (.b .z) (ws_b0 0) B (pushEnv y Fin.elim0) = y :=
        evalVar_bz_push B y Fin.elim0
        refine (eval_substX_closed_iff (M := RankModel δ) (@rankMem δ) (n := 1)
          (v := .b .z) (ws_b0 0) hφ B (pushEnv y Fin.elim0)).mpr ?_
        rw [hyEval]; exact (hdef y).mpr rfl
      · show y.val ∈ B.val
        rw [hB]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (lt_add_of_pos_right α Ordinal.omega0_pos)
      · rintro ⟨z, hzMem, hzLim, hyz⟩
        have hzMemω : z.val ∈ (α + Ordinal.omega0).toZFSet := (by
          rw [← hB]; exact hzMem); rcases Ordinal.mem_toZFSet_iff.mp hzMemω with ⟨γ, hγlt, hγeq⟩
        have hzLim' := (eval_isLimitOrdAt_rankMem_iff (d := 2) (v := .b .z)
          (by decide : WellScopedVar 2 (.b .z) = true) B
          (pushEnv z (pushEnv y Fin.elim0))).mp hzLim
        have hzEval : EvalVar (.b .z) (ws_b0 1) B (pushEnv z (pushEnv y Fin.elim0)) = z :=
          evalVar_bz_push B z (pushEnv y Fin.elim0)
        rw [hzEval] at hzLim'; have hγlim : Order.IsSuccLimit γ := (by
          have h := hzLim'.2; rw [← hγeq, Ordinal.rank_toZFSet] at h; exact h); have hαγ : α < γ :=
            (by
            have h : α.toZFSet ∈ γ.toZFSet := (by
              rw [hγeq]; exact hyz); exact Ordinal.toZFSet_mem_toZFSet_iff.mp h); exact
                (not_lt_of_ge (add_omega0_le_of_isSuccLimit_of_lt hγlim hαγ)) hγlt
theorem def_addω {δ α : Ordinal.{u}} (hdef : DefinableOrd δ α) (hαω : α + Ordinal.omega0 < δ) :
  DefinableOrd δ (α + Ordinal.omega0) := by
  rcases hdef with ⟨_, φ, hφ, hφdef⟩
  exact ⟨hαω, addOmegaDef φ, addOmegaDef_wellScoped hφ,
    eval_addOmegaDef_iff hαω hφ hφdef⟩
/-! ## Section 3: The definable-base simulator -/
/-- Simulate `D_β` by first naming `β`, then locating `V_β` and applying the generalized diagonal
step. -/
def defSimRel (R_len R_ws : RelBuilder) (ψ : Formula) : RelBuilder := fun inp out =>
    .q (.c (substX (.b .z) ψ)
      (.q (.c (isVonNeumannAt (.b (.s .z)) (.b .z))
        (dStepAt R_len R_ws (.b .z) (liftVar (liftVar inp)) (liftVar (liftVar out))))))
theorem defSimRel_relWellScoped {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws :
  RelWellScoped R_ws) {ψ : Formula} (hψ : WellScoped 0 ψ = true) : RelWellScoped (defSimRel R_len
  R_ws ψ) := by
  intro d inp out hinp hout; unfold defSimRel; apply ws_q; apply ws_c
  · exact substX_wellScoped (Nat.zero_le (d + 1)) (ws_b0 d) hψ
  · apply ws_q
    apply ws_c
    · exact isVonNeumannAt_wellScoped (ws_b1 d) (ws_b0 (d + 1))
    · exact dStepAt_wellScoped hlen hws (ws_b0 (d + 1))
        (liftVar_wellScoped (liftVar_wellScoped hinp))
        (liftVar_wellScoped (liftVar_wellScoped hout))
private theorem eval_q_iff_of {M : Type u} (E : M → M → Prop) {d : ℕ} {φ : Formula}
    {h : WellScoped d (.q φ) = true} (A : M) (env : Fin d → M) :
    Eval E (.q φ) h A env ↔
      ∃ y : M, Eval E φ (by
        simpa [WellScoped] using h : WellScoped (d + 1) φ = true) A (pushEnv y env) := by
  rfl
private theorem eval_c_iff_of {M : Type u} (E : M → M → Prop) {d : ℕ} {φ ψ : Formula}
    {h : WellScoped d (.c φ ψ) = true} (A : M) (env : Fin d → M) :
    Eval E (.c φ ψ) h A env ↔
      let h' : WellScoped d φ = true ∧ WellScoped d ψ = true := by simpa [WellScoped] using h
      Eval E φ h'.1 A env ∧ Eval E ψ h'.2 A env := by
  rfl
theorem eval_defSimRel_iff {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β) (hδ6 : β + 6 ≤ δ) {R_len
  R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws) (hrep_len :
  RelRepresents.{u} R_len hlen lenCode) (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired
  wellScopedCode)) {ψ : Formula} (hψ : WellScoped 0 ψ = true) (hdef : ∀ A : RankModel δ, Eval
  (@rankMem δ) ψ hψ A Fin.elim0 ↔ A.val = β.toZFSet) {d : ℕ} {inp out : Var} (hinp : WellScopedVar d
  inp = true) (hout : WellScopedVar d out = true) (A : RankModel δ) (env : Fin d → RankModel δ) {n :
  ℕ} (hNv : (EvalVar inp hinp A env).val = vnNat.{u} n) : Eval (@rankMem δ) (defSimRel R_len R_ws ψ
  inp out) (defSimRel_relWellScoped hlen hws hψ hinp hout) A env ↔ (EvalVar out hout A env).val =
  vnNat.{u} (D.{u} β hβ n) := by
  have hβδ : β < δ := lt_of_lt_of_le (lt_add_of_pos_right β (Nat.cast_lt.mpr (by
    decide : (0 : ℕ) < 6))) hδ6
  have hβ4 : β + 4 ≤ δ := (add_le_add_right (Nat.cast_le.mpr (by decide : (4 : ℕ) ≤ 6)) β).trans hδ6
  have hψIff : ∀ y : RankModel δ,
      (Eval rankMem (substX (.b .z) ψ)
        (substX_wellScoped (Nat.zero_le (d + 1)) (ws_b0 d) hψ)
        A (pushEnv y env) ↔ y.val = β.toZFSet) := by
    intro y; have h := eval_substX_closed_iff (M := RankModel δ) (@rankMem δ) (n := d + 1)
      (v := .b .z) (ws_b0 d) hψ A (pushEnv y env)
    have hy : EvalVar (.b .z) (ws_b0 d) A (pushEnv y env) = y := evalVar_bz_push A y env
    rw [hy] at h; rw [h]; exact hdef y
  have hVonIff : ∀ (y : RankModel δ), y.val = β.toZFSet → ∀ z : RankModel δ,
      (Eval rankMem (isVonNeumannAt (.b (.s .z)) (.b .z))
        (isVonNeumannAt_wellScoped (ws_b1 d) (ws_b0 (d + 1)))
        A (pushEnv z (pushEnv y env)) ↔ z.val = ZFSet.vonNeumann β) := by
    intro y hy z
    have hyEval : EvalVar (.b (.s .z)) (ws_b1 d) A (pushEnv z (pushEnv y env)) = y :=
      evalVar_b1z_push A y z env
    have hzEval : EvalVar (.b .z) (ws_b0 (d + 1)) A (pushEnv z (pushEnv y env)) = z :=
      evalVar_bz_push A z (pushEnv y env)
    have hAeq : (EvalVar (.b (.s .z)) (ws_b1 d) A (pushEnv z (pushEnv y env))).val =
        β.toZFSet := by
      rw [hyEval, hy]
    have h := eval_isVonNeumannAt_rankMem_iff (α := β) (δ := δ) hβ4
      (d := d + 2) (A := .b (.s .z)) (M := .b .z) (ws_b1 d) (ws_b0 (d + 1))
      A (pushEnv z (pushEnv y env)) hAeq
    rwa [hzEval] at h
  have hStepIff : ∀ (y z : RankModel δ), y.val = β.toZFSet →
      z.val = ZFSet.vonNeumann β →
      (Eval rankMem (dStepAt R_len R_ws (.b .z) (liftVar (liftVar inp))
          (liftVar (liftVar out)))
        (dStepAt_wellScoped hlen hws (ws_b0 (d + 1))
          (liftVar_wellScoped (liftVar_wellScoped hinp))
          (liftVar_wellScoped (liftVar_wellScoped hout)))
        A (pushEnv z (pushEnv y env)) ↔
      (EvalVar out hout A env).val = vnNat.{u} (D.{u} β hβ n)) := by
    intro y z _ hz
    have hzEval : EvalVar (.b .z) (ws_b0 (d + 1)) A (pushEnv z (pushEnv y env)) = z :=
      evalVar_bz_push A z (pushEnv y env)
    have hMβ : (EvalVar (.b .z) (ws_b0 (d + 1)) A (pushEnv z (pushEnv y env))).val =
        ZFSet.vonNeumann β := by
      rw [hzEval, hz]
    have hNv' : (EvalVar (liftVar (liftVar inp))
        (liftVar_wellScoped (liftVar_wellScoped hinp)) A
        (pushEnv z (pushEnv y env))).val = vnNat.{u} n := by
      rw [evalVar_liftVar (v := liftVar inp) (liftVar_wellScoped hinp) A z (pushEnv y env),
        evalVar_liftVar (v := inp) hinp A y env]
      exact hNv
    have h := eval_dStepAt_iff (β := β) (δ := δ) hβ hδ6 hlen hws hrep_len hrep_ws
      (d := d + 2) (M := .b .z) (N := liftVar (liftVar inp)) (Out := liftVar (liftVar out))
      (ws_b0 (d + 1)) (liftVar_wellScoped (liftVar_wellScoped hinp))
      (liftVar_wellScoped (liftVar_wellScoped hout)) A (pushEnv z (pushEnv y env))
      hMβ hNv'
    have houtE : EvalVar (liftVar (liftVar out))
        (liftVar_wellScoped (liftVar_wellScoped hout)) A
        (pushEnv z (pushEnv y env)) = EvalVar out hout A env := by
      rw [evalVar_liftVar (v := liftVar out) (liftVar_wellScoped hout) A z (pushEnv y env),
        evalVar_liftVar (v := out) hout A y env]
    rwa [houtE] at h
  unfold defSimRel
  rw [eval_q_iff_of (E := @rankMem δ) (h := defSimRel_relWellScoped hlen hws hψ hinp hout) A env]
  constructor
  · rintro ⟨y, hy⟩
    have hyc := (eval_c_iff_of (E := @rankMem δ) (d := d + 1) (A := A) (env := pushEnv y env)).mp hy
    dsimp only at hyc
    rcases hyc with ⟨hψy, hy2⟩
    have hyz := (eval_q_iff_of (E := @rankMem δ) (d := d + 1) (A := A) (env := pushEnv y env)).mp
      hy2
    rcases hyz with ⟨z, hz⟩
    have hzc := (eval_c_iff_of (E := @rankMem δ) (d := d + 2) (A := A) (env := pushEnv z (pushEnv y
      env))).mp hz
    dsimp only at hzc
    rcases hzc with ⟨hVonz, hStepz⟩
    have hyval := (hψIff y).mp hψy
    have hzval := (hVonIff y hyval z).mp hVonz
    exact (hStepIff y z hyval hzval).mp hStepz
  · intro hout
    let y0 : RankModel δ := ⟨β.toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact hβδ⟩
    let z0 : RankModel δ := ⟨ZFSet.vonNeumann β, by
      rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
      exact hβδ⟩
    refine ⟨y0, ?_⟩
    refine (eval_c_iff_of (E := @rankMem δ) (d := d + 1) (A := A) (env := pushEnv y0 env)).mpr ?_
    dsimp only
    refine ⟨(hψIff y0).mpr rfl, ?_⟩
    refine (eval_q_iff_of (E := @rankMem δ) (d := d + 1) (A := A) (env := pushEnv y0 env)).mpr ⟨z0,
      ?_⟩
    refine (eval_c_iff_of (E := @rankMem δ) (d := d + 2) (A := A) (env := pushEnv z0 (pushEnv y0
      env))).mpr ?_
    dsimp only
    exact ⟨(hVonIff y0 rfl z0).mpr rfl, (hStepIff y0 z0 rfl rfl).mpr hout⟩
theorem name_bindStep_defSimRel {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β) (hδ6 : β + 6 ≤ δ)
  {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws) (hrep_len :
  RelRepresents.{u} R_len hlen lenCode) (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired
  wellScopedCode)) {ψ : Formula} (hψ : WellScoped 0 ψ = true) (hdef : ∀ A : RankModel δ, Eval
  (@rankMem δ) ψ hψ A Fin.elim0 ↔ A.val = β.toZFSet) {hδ : Ordinal.omega0 ≤ δ} {φ : Formula} {n : ℕ}
  (hφ : Name δ hδ φ n) : Name δ hδ (bindStep φ (toDepth1 (defSimRel R_len R_ws ψ))) (D.{u} β hβ
  n) := by
  refine name_bindStep hφ (toDepth1_valid (defSimRel_relWellScoped hlen hws hψ)) ?_; intro a; let yn
    : RankModel δ := ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le hδ n⟩
  have hin : (EvalVar (.b .z) (d := 1) (by decide) a (pushEnv yn Fin.elim0)).val =
      vnNat.{u} n := by
    change (pushEnv yn Fin.elim0 (0 : Fin (0 + 1))).val = vnNat.{u} n; rw [pushEnv_zero]
  have h := eval_defSimRel_iff (β := β) (δ := δ) hβ hδ6 hlen hws hrep_len hrep_ws
    hψ hdef (d := 1) (inp := .b .z) (out := .x) (by decide) (by decide) a
    (pushEnv yn Fin.elim0) hin
  simpa only [toDepth1, EvalVar] using h
/-! ## Section 4: Definable-base domination at the least TI ordinal -/
theorem def_dom {β δ : Ordinal.{u}} (hdef : DefinableOrd δ β)
    (hβ : Ordinal.omega0 ≤ β) (hδ6 : β + 6 ≤ δ) :
    let hδ : Ordinal.omega0 ≤ δ :=
      hβ.trans (le_trans (le_self_add (a := β) (b := (6 : Ordinal.{u}))) hδ6)
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n → D.{u} β hβ n < D.{u} δ hδ n := by
  obtain ⟨_, ψ, hψ, hψdef⟩ := hdef; obtain ⟨R_len, hlen, hrep_len⟩ := lenCode_representable.{u};
    obtain ⟨R_ws, hws, hrep_ws⟩ := wellScopedCode_representable.{u}; let R_sim : Formula := toDepth1
    (defSimRel R_len R_ws ψ); let C₀ : ℕ := 26 + R_sim.len; obtain ⟨C, hCpos, hbudget⟩ :=
    exists_log_budget_bound C₀; dsimp only; refine ⟨C, ?_⟩; intro n hn
  have hδ : Ordinal.omega0 ≤ δ := hβ.trans (le_trans (le_self_add (a := β) (b := (6 : Ordinal.{u})))
    hδ6)
  have hnpos : 0 < n := lt_of_lt_of_le hCpos hn; let φ : Formula := bindStep (binaryFormula n) R_sim
  have hφname : Name δ hδ φ (D.{u} β hβ n) := name_bindStep_defSimRel hβ hδ6 hlen hws hrep_len
    hrep_ws hψ hψdef
      (binaryFormula_names hδ n)
  have hlen' : φ.len ≤ n := by
    have hb := hbudget n hn
    have hlenEq : φ.len =
        (binaryFormula n).len + bindXCost 0 (binaryFormula n) + R_sim.len + 2 :=
      bindStep_len _ _
    have hpot := binaryFormula_potential n hnpos; have hw := binaryTailWeight_le_log2 n
    have hpot' : (binaryFormula n).len + bindXCost 0 (binaryFormula n) =
        24 + 278 * Nat.log2 n + 58 * binaryTailWeight n := by
      have hfold : (binaryFormula n).len + bindXCost 0 (binaryFormula n) =
          bindPotential (binaryFormula n) := rfl
      rw [hfold, hpot, oneFormula_bindPotential]
    have hC₀ : C₀ = 26 + R_sim.len := rfl; omega
  exact lt_D_of_name (n := n) hlen' hφname
theorem TI.def_plusω_dom {κ : Ordinal.{u}} (hκ : TI κ)
    {α : Ordinal.{u}} (hα : α < κ)
    (hdef : DefinableOrd (κ + Ordinal.omega0) α) :
    let hαω : Ordinal.omega0 ≤ α + Ordinal.omega0 :=
      Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 α)
    let hκω : Ordinal.omega0 ≤ κ + Ordinal.omega0 :=
      Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 κ)
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
      D.{u} (α + Ordinal.omega0) hαω n < D.{u} (κ + Ordinal.omega0) hκω n := by
  have hακω : α + Ordinal.omega0 < κ := hκ.add_omega0_lt hα
  have hlt : α + Ordinal.omega0 < κ + Ordinal.omega0 := lt_of_lt_of_le hακω (le_self_add (a := κ)
    (b := Ordinal.omega0))
  have hdef' : DefinableOrd (κ + Ordinal.omega0) (α + Ordinal.omega0) := def_addω hdef hlt
  have h6 : (α + Ordinal.omega0) + 6 ≤ κ + Ordinal.omega0 := by
    calc
      (α + Ordinal.omega0) + 6 ≤ κ + 6 := add_le_add_left (le_of_lt hακω) 6
      _ ≤ κ + Ordinal.omega0 := add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) κ
  exact def_dom hdef' (Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 _)) h6
theorem def_plusω_dom (h : ∃ κ : Ordinal.{u}, TI κ)
    {α : Ordinal.{u}} (hα : α < leastTI h)
    (hdef : DefinableOrd (leastTI h + Ordinal.omega0) α) :
    let hαω : Ordinal.omega0 ≤ α + Ordinal.omega0 :=
      Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 α)
    let hκω : Ordinal.omega0 ≤ leastTI h + Ordinal.omega0 :=
      Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 (leastTI h))
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
      D.{u} (α + Ordinal.omega0) hαω n < D.{u} (leastTI h + Ordinal.omega0) hκω n :=
  (leastTI_TI h).def_plusω_dom hα hdef
/-! ## Section 5: Lightweight non-vacuity and alias regressions -/
theorem definableOrd_zero {δ : Ordinal.{u}} (hδ : 0 < δ) : DefinableOrd δ 0 := by
  refine ⟨hδ, zeroFormula, by decide, ?_⟩; intro A; rw [Ordinal.toZFSet_zero]; simp only
    [zeroFormula, Eval, EvalVar, Index.toNat, pushEnv_mk_zero, rankMem]; constructor
  · intro hno
    rw [ZFSet.eq_empty]; intro z hz
    have hzV : z ∈ ZFSet.vonNeumann δ := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem A.property
      hz
    exact hno ⟨⟨z, hzV⟩, hz⟩
  · intro hEq
    rintro ⟨y, hy⟩; rw [hEq] at hy; exact ZFSet.notMem_empty y.val hy
/-- `x` is the least nonzero limit ordinal. -/
def isOmegaDef : Formula := .c (isLimitOrdAt .x)
    (.n (.q (.c (.m (.b .z) .x) (isLimitOrdAt (.b .z)))))
/-- `isOmegaDef` is closed. -/
theorem isOmegaDef_wellScoped : WellScoped 0 isOmegaDef = true := (by decide)
private theorem eval_isOmegaDef_iff {δ : Ordinal.{u}} (B : RankModel δ) : Eval (@rankMem δ)
  isOmegaDef isOmegaDef_wellScoped B Fin.elim0 ↔ B.val = Ordinal.omega0.toZFSet := by
  unfold isOmegaDef; simp only [Eval, EvalVar, Index.toNat, pushEnv_mk_zero, rankMem]; constructor
  · rintro ⟨hLim, hNo⟩
    rw [eval_isLimitOrdAt_rankMem_iff (d := 0) (v := .x) (by
      decide) B Fin.elim0] at hLim; simp only [EvalVar] at hLim; rcases hLim with ⟨hOrd, hLimRank⟩;
        rcases isOrdSet_iff_exists_toZFSet.mp hOrd with ⟨β, hβeq⟩; have hβlim : Order.IsSuccLimit
        β := (by
        have h := hLimRank; rw [hβeq, Ordinal.rank_toZFSet] at h; exact h); have hωβ :
          Ordinal.omega0 ≤ β := Ordinal.omega0_le_of_isSuccLimit hβlim
    by_cases hEq : β = Ordinal.omega0
    · rw [hβeq, hEq]
    · have hωltβ : Ordinal.omega0 < β := lt_of_le_of_ne hωβ (Ne.symm hEq)
      let y : RankModel δ := ⟨Ordinal.omega0.toZFSet, by
        have hmem : Ordinal.omega0.toZFSet ∈ B.val := (by
          rw [hβeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hωltβ)
        exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem B.property hmem⟩
      have hyMem : y.val ∈ B.val := (by
        change Ordinal.omega0.toZFSet ∈ B.val; rw [hβeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          hωltβ); have hyLim : Eval (@rankMem δ) (isLimitOrdAt (.b .z))
          (by decide : WellScoped 1 (isLimitOrdAt (.b .z)) = true)
          B (pushEnv y Fin.elim0) := by
        rw [eval_isLimitOrdAt_rankMem_iff (d := 1) (v := .b .z) (by decide) B
          (pushEnv y Fin.elim0)]
        have hyEval : EvalVar (.b .z) (ws_b0 0) B (pushEnv y Fin.elim0) = y := evalVar_bz_push B y
          Fin.elim0
        rw [hyEval]; constructor
        · exact isOrdSet_iff_exists_toZFSet.mpr ⟨Ordinal.omega0, rfl⟩
        · have hrank : y.val.rank = Ordinal.omega0 := by
            change (Ordinal.omega0.toZFSet).rank = Ordinal.omega0; rw [Ordinal.rank_toZFSet]
          rw [hrank]; exact Ordinal.isSuccLimit_omega0
      exfalso; exact hNo ⟨y, hyMem, hyLim⟩
  · intro hB
    have hOrd : IsOrdSet B.val := (by
      rw [hB]; exact isOrdSet_iff_exists_toZFSet.mpr ⟨Ordinal.omega0, rfl⟩); have hLim :
        Order.IsSuccLimit B.val.rank := (by
        rw [hB, Ordinal.rank_toZFSet]; exact Ordinal.isSuccLimit_omega0); constructor
    · exact (eval_isLimitOrdAt_rankMem_iff (d := 0) (v := .x) (by decide) B
        Fin.elim0).mpr ⟨hOrd, hLim⟩
    · rintro ⟨y, hyMem, hyLim⟩
      rw [eval_isLimitOrdAt_rankMem_iff (d := 1) (v := .b .z) (by decide) B
        (pushEnv y Fin.elim0)] at hyLim
      have hyEval : EvalVar (.b .z) (ws_b0 0) B (pushEnv y Fin.elim0) = y := evalVar_bz_push B y
        Fin.elim0
      rw [hyEval] at hyLim; rw [hB] at hyMem; rcases Ordinal.mem_toZFSet_iff.mp hyMem with ⟨γ, hγlt,
        hγeq⟩; rcases hyLim with ⟨_, hγlimrank⟩; have hγlim : Order.IsSuccLimit γ := (by
        have h := hγlimrank; rw [← hγeq, Ordinal.rank_toZFSet] at h; exact h); exact (not_lt_of_ge
          (Ordinal.omega0_le_of_isSuccLimit hγlim)) hγlt
theorem definableOrd_omega0 {δ : Ordinal.{u}} (hωδ : Ordinal.omega0 < δ) : DefinableOrd δ
  Ordinal.omega0 := ⟨hωδ, isOmegaDef, isOmegaDef_wellScoped, eval_isOmegaDef_iff⟩
theorem def_dom_omega0_of_leastTI (h : ∃ κ : Ordinal.{u}, TI κ) :
    let hκω : Ordinal.omega0 ≤ leastTI h + Ordinal.omega0 :=
      Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 (leastTI h))
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
      D.{u} Ordinal.omega0 le_rfl n <
        D.{u} (leastTI h + Ordinal.omega0) hκω n := by
  have h0lt : (0 : Ordinal.{u}) < leastTI h + Ordinal.omega0 := lt_of_lt_of_le (leastTI_pos h)
      (le_self_add (a := leastTI h) (b := Ordinal.omega0))
  simpa using def_plusω_dom h (leastTI_pos h) (definableOrd_zero h0lt)
theorem def_dom_omega0_add_omega0_of_leastTI (h : ∃ κ : Ordinal.{u}, TI κ) :
    let hωω : Ordinal.omega0 ≤ Ordinal.omega0 + Ordinal.omega0 :=
      Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 Ordinal.omega0)
    let hκω : Ordinal.omega0 ≤ leastTI h + Ordinal.omega0 :=
      Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_add_omega0 (leastTI h))
    ∃ C : ℕ, ∀ n : ℕ, C ≤ n →
      D.{u} (Ordinal.omega0 + Ordinal.omega0) hωω n <
        D.{u} (leastTI h + Ordinal.omega0) hκω n := by
  have hωδ : Ordinal.omega0.{u} < leastTI h + Ordinal.omega0 := lt_of_lt_of_le (omega0_lt_leastTI h)
      (le_self_add (a := leastTI h) (b := Ordinal.omega0))
  exact def_plusω_dom h (omega0_lt_leastTI h) (definableOrd_omega0 hωδ)
theorem substX_nested_no_capture_test : Eval (@rankMem (2 : Ordinal.{0})) (substX (.b .z)
  hasElemFormula) (substX_wellScoped (Nat.zero_le 1) (by
  decide) (by
    decide)) u0 (pushEnv v1 Fin.elim0) ↔ Eval (@rankMem (2 : Ordinal.{0})) hasElemFormula (by
      decide) v1 Fin.elim0 := by
  simpa [EvalVar, Index.toNat] using
    (eval_substX_closed_iff (M := RankModel (2 : Ordinal.{0})) (@rankMem (2 : Ordinal.{0}))
      (n := 1) (v := .b .z) (φ := hasElemFormula) (by decide) (by decide) u0
      (pushEnv v1 Fin.elim0))
theorem vOmegaAddSix_defSimRel_alias_x_x_false {R_len R_ws : RelBuilder} (hlen : RelWellScoped
  R_len) (hws : RelWellScoped R_ws) (hrep_len : RelRepresents.{u} R_len hlen lenCode) (hrep_ws :
  RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) : ¬ Eval (@rankMem (Ordinal.omega0.{u} +
  6)) (defSimRel R_len R_ws isOmegaDef .x .x) (defSimRel_relWellScoped hlen hws
  isOmegaDef_wellScoped (by
  decide : WellScopedVar 0 .x = true) (by
    decide : WellScopedVar 0 .x = true)) ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
      (le_self_add (a := Ordinal.omega0.{u}) (b := (6 : Ordinal.{u}))) 0⟩
        Fin.elim0 := by
  intro h
  have h' := (eval_defSimRel_iff (β := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 6) (le_refl _) le_rfl hlen hws hrep_len hrep_ws
    isOmegaDef_wellScoped eval_isOmegaDef_iff (d := 0) (inp := .x) (out := .x)
    (by decide : WellScopedVar 0 .x = true) (by decide : WellScopedVar 0 .x = true)
    ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
      (le_self_add (a := Ordinal.omega0.{u}) (b := (6 : Ordinal.{u}))) 0⟩
    Fin.elim0 (n := 0) (by rfl)).mp h
  rw [D_eq_one_of_lt_three Ordinal.omega0.{u} (le_refl _)
    (by decide : (0 : ℕ) < 3)] at h'
  have h01 : (0 : ℕ) = 1 := vnNat_injective (by simpa only [EvalVar] using h'); omega
theorem vOmegaAddSix_defSimRel_nonNatural_output_false {R_len R_ws : RelBuilder} (hlen :
  RelWellScoped R_len) (hws : RelWellScoped R_ws) (hrep_len : RelRepresents.{u} R_len hlen lenCode)
  (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) {y : RankModel
  (Ordinal.omega0.{u} + 6)} (hy : y.val = Ordinal.omega0.toZFSet) : ¬ Eval (@rankMem
  (Ordinal.omega0.{u} + 6)) (defSimRel R_len R_ws isOmegaDef .x (.b .z)) (defSimRel_relWellScoped
  hlen hws isOmegaDef_wellScoped (by
  decide : WellScopedVar 1 .x = true) (by
    decide : WellScopedVar 1 (.b .z) = true)) ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
      (le_self_add (a := Ordinal.omega0.{u}) (b := (6 : Ordinal.{u}))) 0⟩
        (fun _ : Fin 1 => y) := by
  intro h
  have h' := (eval_defSimRel_iff (β := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 6) (le_refl _) le_rfl hlen hws hrep_len hrep_ws
    isOmegaDef_wellScoped eval_isOmegaDef_iff (d := 1) (inp := .x) (out := .b .z)
    (by decide : WellScopedVar 1 .x = true)
    (by decide : WellScopedVar 1 (.b .z) = true)
    ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
      (le_self_add (a := Ordinal.omega0.{u}) (b := (6 : Ordinal.{u}))) 0⟩
    (fun _ : Fin 1 => y) (n := 0) (by rfl)).mp h
  rw [D_eq_one_of_lt_three Ordinal.omega0.{u} (le_refl _)
    (by decide : (0 : ℕ) < 3)] at h'
  simp only [EvalVar] at h'; rw [hy] at h'; have hωeq : Ordinal.omega0.{u} = ((1 : ℕ) :
    Ordinal.{u}) := (by
    have h := congrArg ZFSet.rank h'; rw [Ordinal.rank_toZFSet, vnNat, Ordinal.rank_toZFSet] at h;
      exact h); exact (ne_of_gt (Ordinal.natCast_lt_omega0 1)) hωeq
/-! ## Axiom audit -/
#print axioms substXVar
#print axioms substX
#print axioms substXVar_wellScoped
#print axioms substX_wellScoped
#print axioms evalVar_substXVar
#print axioms eval_substX_iff
#print axioms eval_substX_closed_iff
#print axioms DefinableOrd
#print axioms isSuccLimit_add_omega0
#print axioms add_omega0_le_of_isSuccLimit_of_lt
#print axioms addOmegaDef
#print axioms addOmegaDef_wellScoped
#print axioms eval_addOmegaDef_iff
#print axioms def_addω
#print axioms defSimRel
#print axioms defSimRel_relWellScoped
#print axioms eval_defSimRel_iff
#print axioms name_bindStep_defSimRel
#print axioms def_dom
#print axioms TI.def_plusω_dom
#print axioms def_plusω_dom
#print axioms definableOrd_zero
#print axioms isOmegaDef
#print axioms isOmegaDef_wellScoped
#print axioms definableOrd_omega0
#print axioms def_dom_omega0_of_leastTI
#print axioms def_dom_omega0_add_omega0_of_leastTI
#print axioms substX_nested_no_capture_test
#print axioms vOmegaAddSix_defSimRel_alias_x_x_false
#print axioms vOmegaAddSix_defSimRel_nonNatural_output_false
end Kether
