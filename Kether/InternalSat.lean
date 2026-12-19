/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.EnvRank

/-!
# Internalized Tarski satisfaction tables

This file defines the parameter-free internal satisfaction formula for the
Kether object language: finite truth tables closed under the five constructors,
the satisfaction relation `satAt`, and the depth-zero specialization
`satZeroAt`.  It proves well-scopedness of every constructor construct and
the semantic ladder connecting a table satisfying the closure clauses with
the external `Eval` semantics.
-/

@[expose] public section

open FirstOrder

namespace Kether

universe u

/-! ## Generic syntax helpers -/

/-- Lift an outer variable through `n` binders. -/
def liftBy : ℕ → Var → Var
  | 0, v => v
  | n + 1, v => liftVar (liftBy n v)

/-- The bound variable at de Bruijn index `k`. -/
def varAt (k : ℕ) : Var := .b (ofNatIdx k)

/-- `n` nested universal quantifiers. -/
def allN : ℕ → Formula → Formula
  | 0, φ => φ
  | n + 1, φ => allF (allN n φ)

/-- `n` nested existential quantifiers. -/
def exN : ℕ → Formula → Formula
  | 0, φ => φ
  | n + 1, φ => .q (exN n φ)

private theorem liftBy_wellScoped {d n : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScopedVar (d + n) (liftBy n v) = true := by
  induction n with
  | zero => simpa [liftBy] using hv
  | succ n ih =>
      simpa [liftBy, Nat.add_assoc] using liftVar_wellScoped ih

private theorem varAt_wellScoped {d k : ℕ} (hk : k < d) :
    WellScopedVar d (varAt k) = true := by
  simp [varAt, WellScopedVar, toNat_ofNatIdx, hk]

private theorem allN_wellScoped {d n : ℕ} {φ : Formula}
    (h : WellScoped (d + n) φ = true) :
    WellScoped d (allN n φ) = true := by
  induction n generalizing d with
  | zero => simpa [allN] using h
  | succ n ih =>
      have h' : WellScoped ((d + 1) + n) φ = true := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simpa [allN] using allF_wellScoped (ih (d := d + 1) h')

private theorem exN_wellScoped {d n : ℕ} {φ : Formula}
    (h : WellScoped (d + n) φ = true) :
    WellScoped d (exN n φ) = true := by
  induction n generalizing d with
  | zero => simpa [exN] using h
  | succ n ih =>
      have h' : WellScoped ((d + 1) + n) φ = true := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simpa [exN, WellScoped] using ih (d := d + 1) h'

private theorem m_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp [WellScoped, hu, hv]

private theorem e_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.e u v) = true := by
  simp [WellScoped, hu, hv]

private theorem n_ws {d : ℕ} {φ : Formula}
    (h : WellScoped d φ = true) : WellScoped d (.n φ) = true := by
  simpa [WellScoped] using h

private theorem c_ws {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp [WellScoped, hφ, hψ]

private theorem q_ws {d : ℕ} {φ : Formula}
    (h : WellScoped (d + 1) φ = true) : WellScoped d (.q φ) = true := by
  simpa [WellScoped] using h

private theorem var_zero_ws (d : ℕ) : WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

/-! ## Bounded-variable evaluation through pushed environments -/

private theorem liftVar_wellScoped_inv {d : ℕ} {v : Var}
    (hv' : WellScopedVar (d + 1) (liftVar v) = true) :
    WellScopedVar d v = true := by
  cases v with
  | x => simp [WellScopedVar]
  | b i =>
      have h : Index.toNat i + 1 < d + 1 := by
        simpa [liftVar, WellScopedVar, Index.toNat] using hv'
      simp only [WellScopedVar, decide_eq_true_eq]
      omega

private theorem liftVar_eval_lower {M : Type u} {d : ℕ} {v : Var}
    (hv' : WellScopedVar (d + 1) (liftVar v) = true)
    (a y : M) (env : Fin d → M) :
    EvalVar (liftVar v) hv' a (pushEnv y env) =
      EvalVar v (liftVar_wellScoped_inv hv') a env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i =>
      simp only [liftVar, EvalVar, Index.toNat]
      rfl

private theorem boundSucc_wellScoped_inv {d : ℕ} {i : Index}
    (hv : WellScopedVar (d + 1) (.b (.s i)) = true) :
    WellScopedVar d (.b i) = true := by
  have h : Index.toNat i + 1 < d + 1 := by
    simpa [WellScopedVar, Index.toNat, decide_eq_true_eq] using hv
  simp only [WellScopedVar, decide_eq_true_eq]
  omega

private theorem pushEnv_fin_succ' {M : Type u} {d : ℕ} (y : M) (env : Fin d → M)
    (i : ℕ) (hi : i + 1 < d + 1) :
    pushEnv y env ⟨i + 1, hi⟩ = env ⟨i, Nat.lt_of_succ_lt_succ hi⟩ := by
  simp only [pushEnv]
  exact Fin.cases_succ' hi

private theorem evalVar_bound_zero' {M : Type u} {d : ℕ} (a y : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 1) (.b .z) = true) :
    EvalVar (.b .z) hv a (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem evalVar_bound_succ' {M : Type u} {d : ℕ} (a y : M) (env : Fin d → M)
    (i : Index) (hv : WellScopedVar (d + 1) (.b (.s i)) = true) :
    EvalVar (.b (.s i)) hv a (pushEnv y env) =
      EvalVar (.b i) (boundSucc_wellScoped_inv hv) a env := by
  simp only [EvalVar, Index.toNat]
  have hi : Index.toNat i + 1 < d + 1 := by
    simpa [WellScopedVar, Index.toNat, decide_eq_true_eq] using hv
  exact pushEnv_fin_succ' y env (Index.toNat i) hi

/-! ## Lookup and pair-membership formulas -/

/-- `graphValAt e u w` expresses that the graph `e` maps key `u` to `w`. -/
def graphValAt (e u w : Var) : Formula :=
  .q (.c (.m (.b .z) (liftVar e))
    (kpairAt (.b .z) (liftVar u) (liftVar w)))

theorem graphValAt_wellScoped {d : ℕ} {e u w : Var}
    (he : WellScopedVar d e = true) (hu : WellScopedVar d u = true)
    (hw : WellScopedVar d w = true) :
    WellScoped d (graphValAt e u w) = true := by
  unfold graphValAt
  apply q_ws
  apply c_ws
  · exact m_ws (var_zero_ws d) (liftVar_wellScoped he)
  · exact kpairAt_wellScoped (var_zero_ws d) (liftVar_wellScoped hu) (liftVar_wellScoped hw)

/-- `eqRhsAt M e u v` is the right-hand side for equality constructor codes:
there is `x ∈ M` with `⟨u,x⟩ ∈ e` and `⟨v,x⟩ ∈ e`. -/
def eqRhsAt (M e u v : Var) : Formula :=
  .q (.c (.m (.b .z) (liftVar M))
    (.c (graphValAt (liftVar e) (liftVar u) (.b .z))
      (graphValAt (liftVar e) (liftVar v) (.b .z))))

theorem eqRhsAt_wellScoped {d : ℕ} {M e u v : Var}
    (hM : WellScopedVar d M = true) (he : WellScopedVar d e = true)
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (eqRhsAt M e u v) = true := by
  unfold eqRhsAt
  apply q_ws
  apply c_ws
  · exact m_ws (var_zero_ws d) (liftVar_wellScoped hM)
  · apply c_ws
    · exact graphValAt_wellScoped (liftVar_wellScoped he) (liftVar_wellScoped hu)
        (var_zero_ws d)
    · exact graphValAt_wellScoped (liftVar_wellScoped he) (liftVar_wellScoped hv)
        (var_zero_ws d)

/-- `memRhsAt M e u v` is the right-hand side for membership constructor codes:
there are `x,y ∈ M` with `⟨u,x⟩,⟨v,y⟩ ∈ e` and `x ∈ y`. -/
def memRhsAt (M e u v : Var) : Formula :=
  .q (.c (.m (.b .z) (liftVar M))
    (.q (.c (.m (.b .z) (liftVar (liftVar M)))
      (.c (graphValAt (liftVar (liftVar e)) (liftVar (liftVar u)) (.b (.s .z)))
        (.c (graphValAt (liftVar (liftVar e)) (liftVar (liftVar v)) (.b .z))
          (.m (.b (.s .z)) (.b .z)))))))

theorem memRhsAt_wellScoped {d : ℕ} {M e u v : Var}
    (hM : WellScopedVar d M = true) (he : WellScopedVar d e = true)
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (memRhsAt M e u v) = true := by
  unfold memRhsAt
  apply q_ws
  apply c_ws
  · exact m_ws (var_zero_ws d) (liftVar_wellScoped hM)
  · apply q_ws
    apply c_ws
    · exact m_ws (var_zero_ws (d + 1)) (liftVar_wellScoped (liftVar_wellScoped hM))
    · apply c_ws
      · exact graphValAt_wellScoped
          (liftVar_wellScoped (liftVar_wellScoped he))
          (liftVar_wellScoped (liftVar_wellScoped hu))
          (by simp [WellScopedVar, Index.toNat])
      · apply c_ws
        · exact graphValAt_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped he))
            (liftVar_wellScoped (liftVar_wellScoped hv))
            (var_zero_ws (d + 1))
        · exact m_ws (by simp [WellScopedVar, Index.toNat])
            (var_zero_ws (d + 1))

/-- `hasPairAt pd e T` states that the Kuratowski pair `⟨pd, e⟩` belongs to `T`. -/
def hasPairAt (pd e T : Var) : Formula :=
  .q (.c (kpairAt (.b .z) (liftVar pd) (liftVar e)) (.m (.b .z) (liftVar T)))

theorem hasPairAt_wellScoped {d : ℕ} {pd e T : Var}
    (hpd : WellScopedVar d pd = true) (he : WellScopedVar d e = true)
    (hT : WellScopedVar d T = true) :
    WellScoped d (hasPairAt pd e T) = true := by
  unfold hasPairAt
  apply q_ws
  apply c_ws
  · exact kpairAt_wellScoped (var_zero_ws d) (liftVar_wellScoped hpd)
      (liftVar_wellScoped he)
  · exact m_ws (var_zero_ws d) (liftVar_wellScoped hT)

/-- `wsPairAt R_ws d c pd` states that `d` and `c` are finite ordinals,
`pd = Nat.pair d c`, and the well-scopedness code of `(d,c)` is one. -/
def wsPairAt (R_ws : RelBuilder) (d c pd : Var) : Formula :=
  .c (isFiniteOrdAt d) (.c (isFiniteOrdAt c)
    (.c (natPairAt d c pd)
      (.q (.c (oneAt (.b .z)) (R_ws (liftVar pd) (.b .z))))))

theorem wsPairAt_wellScoped {n : ℕ} {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    {d c pd : Var} (hd : WellScopedVar n d = true) (hc : WellScopedVar n c = true)
    (hpd : WellScopedVar n pd = true) :
    WellScoped n (wsPairAt R_ws d c pd) = true := by
  unfold wsPairAt
  apply c_ws
  · exact isFiniteOrdAt_wellScoped hd
  · apply c_ws
    · exact isFiniteOrdAt_wellScoped hc
    · apply c_ws
      · exact natPairAt_relWellScoped2 hd hc hpd
      · apply q_ws
        apply c_ws
        · exact oneAt_wellScoped (var_zero_ws n)
        · exact hws (liftVar_wellScoped hpd) (var_zero_ws n)

/-! ## Truth-table closure clauses -/

/-- Domain cleanliness: every pair in the table has a well-scoped code and an
environment graph over `M` at the code's depth. -/
def satDomainCleanAt (R_ws : RelBuilder) (M T : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar T))
    (exN 4
      (.c (wsPairAt R_ws (varAt 3) (varAt 2) (varAt 1))
        (.c (isEnvGraphAt (liftBy 5 M) (varAt 3) (varAt 0))
          (kpairAt (varAt 4) (varAt 1) (varAt 0))))))

/-- Equality clause (tag 0): the table records `u = v` exactly when the two
variables have equal values in the environment. -/
def satClauseEqAt (R_ws : RelBuilder) (M T : Var) : Formula :=
  allN 7
    (impF (wsPairAt R_ws (varAt 6) (varAt 5) (varAt 4))
      (impF (isEnvGraphAt (liftBy 7 M) (varAt 6) (varAt 3))
        (impF (isFiniteOrdAt (varAt 2))
          (impF (isFiniteOrdAt (varAt 1))
            (impF (isFiniteOrdAt (varAt 0))
              (impF (natPairAt (varAt 2) (varAt 1) (varAt 0))
                (impF (tagConstAt 0 (varAt 0) (varAt 5))
                  (iffF (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
                    (eqRhsAt (liftBy 7 M) (varAt 3) (varAt 2) (varAt 1))))))))))

/-- Membership clause (tag 1): the table records `u ∈ v` exactly when the
values of `u` and `v` are related by membership. -/
def satClauseMemAt (R_ws : RelBuilder) (M T : Var) : Formula :=
  allN 7
    (impF (wsPairAt R_ws (varAt 6) (varAt 5) (varAt 4))
      (impF (isEnvGraphAt (liftBy 7 M) (varAt 6) (varAt 3))
        (impF (isFiniteOrdAt (varAt 2))
          (impF (isFiniteOrdAt (varAt 1))
            (impF (isFiniteOrdAt (varAt 0))
              (impF (natPairAt (varAt 2) (varAt 1) (varAt 0))
                (impF (tagConstAt 1 (varAt 0) (varAt 5))
                  (iffF (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
                    (memRhsAt (liftBy 7 M) (varAt 3) (varAt 2) (varAt 1))))))))))

/-- Negation clause (tag 2): the table records `¬φ` exactly when the subcode
for `φ` is not recorded at the same depth and environment. -/
def satClauseNegAt (R_ws : RelBuilder) (M T : Var) : Formula :=
  allN 5
    (impF (wsPairAt R_ws (varAt 4) (varAt 3) (varAt 2))
      (impF (isEnvGraphAt (liftBy 5 M) (varAt 4) (varAt 1))
        (impF (isFiniteOrdAt (varAt 0))
          (impF (tagConstAt 2 (varAt 0) (varAt 3))
            (exN 1
              (.c (natPairAt (varAt 5) (varAt 1) (varAt 0))
                (iffF (hasPairAt (varAt 3) (varAt 2) (liftBy 6 T))
                  (.n (hasPairAt (varAt 0) (varAt 2) (liftBy 6 T))))))))))

/-- Conjunction clause (tag 3): the table records `φ ∧ ψ` exactly when it
records both subcodes at the same depth and environment. -/
def satClauseConjAt (R_ws : RelBuilder) (M T : Var) : Formula :=
  allN 7
    (impF (wsPairAt R_ws (varAt 6) (varAt 5) (varAt 4))
      (impF (isEnvGraphAt (liftBy 7 M) (varAt 6) (varAt 3))
        (impF (isFiniteOrdAt (varAt 2))
          (impF (isFiniteOrdAt (varAt 1))
            (impF (isFiniteOrdAt (varAt 0))
              (impF (tagConstAt 3 (varAt 2) (varAt 5))
                (impF (natPairAt (varAt 1) (varAt 0) (varAt 2))
                  (exN 2
                    (.c (natPairAt (varAt 8) (varAt 3) (varAt 1))
                      (.c (natPairAt (varAt 8) (varAt 2) (varAt 0))
                        (iffF (hasPairAt (varAt 6) (varAt 5) (liftBy 9 T))
                          (.c (hasPairAt (varAt 1) (varAt 5) (liftBy 9 T))
                            (hasPairAt (varAt 0) (varAt 5) (liftBy 9 T))))))))))))))

/-- Existential clause (tag 4): the table records `∃φ` exactly when at the
successor depth some pushed environment records `φ`. -/
def satClauseQuantAt (R_ws : RelBuilder) (M T : Var) : Formula :=
  allN 6
    (impF (wsPairAt R_ws (varAt 5) (varAt 4) (varAt 3))
      (impF (isEnvGraphAt (liftBy 6 M) (varAt 5) (varAt 2))
        (impF (isFiniteOrdAt (varAt 1))
          (impF (tagConstAt 4 (varAt 1) (varAt 4))
            (impF (succAt (varAt 5) (varAt 0))
              (exN 1
                (.c (natPairAt (varAt 1) (varAt 2) (varAt 0))
                  (iffF (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
                    (exN 2
                      (.c (.m (varAt 1) (liftBy 9 M))
                        (.c (isPushEnvAt (liftBy 9 M) (varAt 8) (varAt 5)
                              (varAt 1) (varAt 0))
                          (hasPairAt (varAt 2) (varAt 0) (liftBy 9 T)))))))))))))

/-- A truth table for `M`: domain cleanliness plus all five closure clauses. -/
def isSatTableAt (R_ws : RelBuilder) (M T : Var) : Formula :=
  .c (satDomainCleanAt R_ws M T)
    (.c (satClauseEqAt R_ws M T)
      (.c (satClauseMemAt R_ws M T)
        (.c (satClauseNegAt R_ws M T)
          (.c (satClauseConjAt R_ws M T) (satClauseQuantAt R_ws M T)))))

/-- Full satisfaction formula: `d,c` are finite ordinals, `T` is a truth table
and the pair `⟨Nat.pair d c, e⟩` belongs to `T`. -/
def satAt (R_ws : RelBuilder) (M d c e : Var) : Formula :=
  .c (isFiniteOrdAt d) (.c (isFiniteOrdAt c)
    (.q (.c (isSatTableAt R_ws (liftVar M) (.b .z))
      (.q (.c (natPairAt (liftVar (liftVar d)) (liftVar (liftVar c)) (.b .z))
        (hasPairAt (.b .z) (liftVar (liftVar e)) (.b (.s .z))))))))

/-- Depth-zero satisfaction with the unique single-point environment mapping
key `0` to the ambient value `a`. -/
def satZeroAt (R_ws : RelBuilder) (M c a : Var) : Formula :=
  .q (.c (zeroAt (.b .z))
    (.c (isFiniteOrdAt (liftVar c))
      (.q (.c (isEnvGraphAt (liftVar (liftVar M)) (.b (.s .z)) (.b .z))
        (.c (.q (.c (.m (.b .z) (.b (.s .z)))
                  (kpairAt (.b .z) (.b (.s (.s .z)))
                    (liftVar (liftVar (liftVar a))))))
          (satAt R_ws (liftVar (liftVar M)) (.b (.s .z))
            (liftVar (liftVar c)) (.b .z)))))))

/-! ## Well-scopedness theorems -/

theorem satDomainCleanAt_wellScoped {n : ℕ} {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws) {M T : Var}
    (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true) :
    WellScoped n (satDomainCleanAt R_ws M T) = true := by
  unfold satDomainCleanAt
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws (var_zero_ws n) (liftVar_wellScoped hT)
  · apply exN_wellScoped
    apply c_ws
    · exact wsPairAt_wellScoped hws (varAt_wellScoped (by omega))
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
    · apply c_ws
      · exact isEnvGraphAt_wellScoped (liftBy_wellScoped (d := n) (n := 5) hM)
          (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
      · exact kpairAt_wellScoped (varAt_wellScoped (by omega))
          (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))

theorem satClauseEqAt_wellScoped {n : ℕ} {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws) {M T : Var}
    (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true) :
    WellScoped n (satClauseEqAt R_ws M T) = true := by
  unfold satClauseEqAt
  apply allN_wellScoped
  apply impF_wellScoped
  · exact wsPairAt_wellScoped hws (varAt_wellScoped (by omega))
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
  · apply impF_wellScoped
    · exact isEnvGraphAt_wellScoped (liftBy_wellScoped (d := n) (n := 7) hM)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
    · apply impF_wellScoped
      · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
      · apply impF_wellScoped
        · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
        · apply impF_wellScoped
          · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
          · apply impF_wellScoped
            · exact natPairAt_relWellScoped2 (varAt_wellScoped (by omega))
                (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
            · apply impF_wellScoped
              · exact tagConstAt_wellScoped (varAt_wellScoped (by omega))
                  (varAt_wellScoped (by omega))
              · apply iffF_wellScoped
                · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                    (varAt_wellScoped (by omega)) (liftBy_wellScoped (d := n) (n := 7) hT)
                · exact eqRhsAt_wellScoped (liftBy_wellScoped (d := n) (n := 7) hM)
                    (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
                    (varAt_wellScoped (by omega))

theorem satClauseMemAt_wellScoped {n : ℕ} {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws) {M T : Var}
    (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true) :
    WellScoped n (satClauseMemAt R_ws M T) = true := by
  unfold satClauseMemAt
  apply allN_wellScoped
  apply impF_wellScoped
  · exact wsPairAt_wellScoped hws (varAt_wellScoped (by omega))
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
  · apply impF_wellScoped
    · exact isEnvGraphAt_wellScoped (liftBy_wellScoped (d := n) (n := 7) hM)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
    · apply impF_wellScoped
      · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
      · apply impF_wellScoped
        · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
        · apply impF_wellScoped
          · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
          · apply impF_wellScoped
            · exact natPairAt_relWellScoped2 (varAt_wellScoped (by omega))
                (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
            · apply impF_wellScoped
              · exact tagConstAt_wellScoped (varAt_wellScoped (by omega))
                  (varAt_wellScoped (by omega))
              · apply iffF_wellScoped
                · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                    (varAt_wellScoped (by omega)) (liftBy_wellScoped (d := n) (n := 7) hT)
                · exact memRhsAt_wellScoped (liftBy_wellScoped (d := n) (n := 7) hM)
                    (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
                    (varAt_wellScoped (by omega))

theorem satClauseNegAt_wellScoped {n : ℕ} {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws) {M T : Var}
    (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true) :
    WellScoped n (satClauseNegAt R_ws M T) = true := by
  unfold satClauseNegAt
  apply allN_wellScoped
  apply impF_wellScoped
  · exact wsPairAt_wellScoped hws (varAt_wellScoped (by omega))
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
  · apply impF_wellScoped
    · exact isEnvGraphAt_wellScoped (liftBy_wellScoped (d := n) (n := 5) hM)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
    · apply impF_wellScoped
      · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
      · apply impF_wellScoped
        · exact tagConstAt_wellScoped (varAt_wellScoped (by omega))
            (varAt_wellScoped (by omega))
        · apply exN_wellScoped
          apply c_ws
          · exact natPairAt_relWellScoped2 (varAt_wellScoped (by omega))
              (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
          · apply iffF_wellScoped
            · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                (varAt_wellScoped (by omega)) (liftBy_wellScoped (d := n) (n := 6) hT)
            · exact n_ws (hasPairAt_wellScoped (varAt_wellScoped (by omega))
                (varAt_wellScoped (by omega)) (liftBy_wellScoped (d := n) (n := 6) hT))

theorem satClauseConjAt_wellScoped {n : ℕ} {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws) {M T : Var}
    (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true) :
    WellScoped n (satClauseConjAt R_ws M T) = true := by
  unfold satClauseConjAt
  apply allN_wellScoped
  apply impF_wellScoped
  · exact wsPairAt_wellScoped hws (varAt_wellScoped (by omega))
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
  · apply impF_wellScoped
    · exact isEnvGraphAt_wellScoped (liftBy_wellScoped (d := n) (n := 7) hM)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
    · apply impF_wellScoped
      · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
      · apply impF_wellScoped
        · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
        · apply impF_wellScoped
          · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
          · apply impF_wellScoped
            · exact tagConstAt_wellScoped (varAt_wellScoped (by omega))
                (varAt_wellScoped (by omega))
            · apply impF_wellScoped
              · exact natPairAt_relWellScoped2 (varAt_wellScoped (by omega))
                  (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
              · apply exN_wellScoped
                apply c_ws
                · exact natPairAt_relWellScoped2 (varAt_wellScoped (by omega))
                    (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
                · apply c_ws
                  · exact natPairAt_relWellScoped2 (varAt_wellScoped (by omega))
                      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
                  · apply iffF_wellScoped
                    · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                        (varAt_wellScoped (by omega)) (liftBy_wellScoped (d := n) (n := 9) hT)
                    · apply c_ws
                      · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                          (varAt_wellScoped (by omega)) (liftBy_wellScoped (d := n) (n := 9) hT)
                      · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                          (varAt_wellScoped (by omega)) (liftBy_wellScoped (d := n) (n := 9) hT)

theorem satClauseQuantAt_wellScoped {n : ℕ} {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws) {M T : Var}
    (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true) :
    WellScoped n (satClauseQuantAt R_ws M T) = true := by
  unfold satClauseQuantAt
  apply allN_wellScoped
  apply impF_wellScoped
  · exact wsPairAt_wellScoped hws (varAt_wellScoped (by omega))
      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
  · apply impF_wellScoped
    · exact isEnvGraphAt_wellScoped (liftBy_wellScoped (d := n) (n := 6) hM)
        (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
    · apply impF_wellScoped
      · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
      · apply impF_wellScoped
        · exact tagConstAt_wellScoped (varAt_wellScoped (by omega))
            (varAt_wellScoped (by omega))
        · apply impF_wellScoped
          · exact succAt_wellScoped (varAt_wellScoped (by omega))
              (varAt_wellScoped (by omega))
          · apply exN_wellScoped
            apply c_ws
            · exact natPairAt_relWellScoped2 (varAt_wellScoped (by omega))
                (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
            · apply iffF_wellScoped
              · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                  (varAt_wellScoped (by omega)) (liftBy_wellScoped (d := n) (n := 7) hT)
              · apply exN_wellScoped
                apply c_ws
                · exact m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (d := n) (n := 9) hM)
                · apply c_ws
                  · exact isPushEnvAt_wellScoped (liftBy_wellScoped (d := n) (n := 9) hM)
                      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
                      (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
                  · exact hasPairAt_wellScoped (varAt_wellScoped (by omega))
                      (varAt_wellScoped (by omega)) (liftBy_wellScoped (d := n) (n := 9) hT)

theorem isSatTableAt_wellScoped {n : ℕ} {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws) {M T : Var}
    (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true) :
    WellScoped n (isSatTableAt R_ws M T) = true := by
  unfold isSatTableAt
  apply c_ws
  · exact satDomainCleanAt_wellScoped hws hM hT
  · apply c_ws
    · exact satClauseEqAt_wellScoped hws hM hT
    · apply c_ws
      · exact satClauseMemAt_wellScoped hws hM hT
      · apply c_ws
        · exact satClauseNegAt_wellScoped hws hM hT
        · apply c_ws
          · exact satClauseConjAt_wellScoped hws hM hT
          · exact satClauseQuantAt_wellScoped hws hM hT

theorem satAt_wellScoped {n : ℕ} {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws) {M d c e : Var}
    (hM : WellScopedVar n M = true) (hd : WellScopedVar n d = true)
    (hc : WellScopedVar n c = true) (he : WellScopedVar n e = true) :
    WellScoped n (satAt R_ws M d c e) = true := by
  unfold satAt
  apply c_ws
  · exact isFiniteOrdAt_wellScoped hd
  · apply c_ws
    · exact isFiniteOrdAt_wellScoped hc
    · apply q_ws
      apply c_ws
      · exact isSatTableAt_wellScoped hws (liftVar_wellScoped hM) (var_zero_ws n)
      · apply q_ws
        apply c_ws
        · exact natPairAt_relWellScoped2 (liftVar_wellScoped (liftVar_wellScoped hd))
            (liftVar_wellScoped (liftVar_wellScoped hc)) (var_zero_ws (n + 1))
        · exact hasPairAt_wellScoped (var_zero_ws (n + 1))
            (liftVar_wellScoped (liftVar_wellScoped he))
            (by simp [WellScopedVar, Index.toNat])

theorem satZeroAt_wellScoped {n : ℕ} {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws) {M c a : Var}
    (hM : WellScopedVar n M = true) (hc : WellScopedVar n c = true)
    (ha : WellScopedVar n a = true) :
    WellScoped n (satZeroAt R_ws M c a) = true := by
  unfold satZeroAt
  apply q_ws
  apply c_ws
  · exact zeroAt_wellScoped (var_zero_ws n)
  · apply c_ws
    · exact isFiniteOrdAt_wellScoped (liftVar_wellScoped hc)
    · apply q_ws
      apply c_ws
      · exact isEnvGraphAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped hM))
          (by simp [WellScopedVar, Index.toNat]) (var_zero_ws (n + 1))
      · apply c_ws
        · apply q_ws
          apply c_ws
          · exact m_ws (var_zero_ws (n + 2))
              (by simp [WellScopedVar, Index.toNat])
          · exact kpairAt_wellScoped (var_zero_ws (n + 2))
              (by simp [WellScopedVar, Index.toNat])
              (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ha)))
        · exact satAt_wellScoped hws (liftVar_wellScoped (liftVar_wellScoped hM))
            (by simp [WellScopedVar, Index.toNat])
            (liftVar_wellScoped (liftVar_wellScoped hc))
            (var_zero_ws (n + 1))


/-! ## Arbitrary-proof semantic wrappers -/

private theorem eval_isFiniteOrdAt_any {γ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (isFiniteOrdAt v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (isFiniteOrdAt v) h A env ↔
      ∃ m : ℕ, (EvalVar v hv A env).val = vnNat.{u} m := by
  have hproof : h = isFiniteOrdAt_wellScoped hv := Subsingleton.elim _ _
  rw [hproof]
  exact eval_isFiniteOrdAt_rankMem_iff hv A env

private theorem eval_kpairAt_any {γ : Ordinal.{u}} {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    {h : WellScoped d (kpairAt p a b) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (kpairAt p a b) h A env ↔
      IsKuratowskiPair (EvalVar p hp A env).val (EvalVar a ha A env).val
        (EvalVar b hb A env).val := by
  have hproof : h = kpairAt_wellScoped hp ha hb := Subsingleton.elim _ _
  rw [hproof]
  exact eval_kpairAt_rankMem_iff hp ha hb A env

private theorem eval_natPairAt_any {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b o : Var} (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) (ho : WellScopedVar d o = true)
    {h : WellScoped d (natPairAt a b o) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem (natPairAt a b o) h A env ↔
      (EvalVar o ho A env).val = vnNat.{u} (Nat.pair m n) := by
  have hproof : h = natPairAt_relWellScoped2 ha hb ho := Subsingleton.elim _ _
  rw [hproof]
  exact natPairAt_represents2 (γ := γ) hγ (d := d) (i₁ := a) (i₂ := b) (o := o)
    ha hb ho A env m n hm hn

private theorem eval_oneAt_any {γ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (oneAt v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (oneAt v) h A env ↔
      (EvalVar v hv A env).val = ({∅} : ZFSet.{u}) := by
  have hproof : h = oneAt_wellScoped hv := Subsingleton.elim _ _
  rw [hproof]
  exact eval_oneAt_rankMem_iff hv h A env

private theorem eval_zeroAt_any {γ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (zeroAt v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (zeroAt v) h A env ↔
      (EvalVar v hv A env).val = ∅ := by
  have hproof : h = zeroAt_wellScoped hv := Subsingleton.elim _ _
  rw [hproof]
  exact eval_zeroAt_rankMem_iff (hv := hv) (h := h) A env

private theorem eval_succAt_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {inp out : Var} (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (succAt inp out) = true}
    (a : M) (env : Fin d → M) :
    Eval E (succAt inp out) h a env ↔
      ∀ z : M, E z (EvalVar out ho a env) ↔
        E z (EvalVar inp hi a env) ∨ z = EvalVar inp hi a env := by
  have hproof : h = succAt_wellScoped hi ho := Subsingleton.elim _ _
  rw [hproof]
  exact eval_succAt_iff E hi ho a env


/-! ## Canonical semantics of lookup and pair-membership formulas -/

private theorem eval_graphValAt_rankMem_iff {γ : Ordinal.{u}} {d : ℕ} {e u w : Var}
    (he : WellScopedVar d e = true) (hu : WellScopedVar d u = true)
    (hw : WellScopedVar d w = true) (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (graphValAt e u w) (graphValAt_wellScoped he hu hw) A env ↔
      ZFSet.pair (EvalVar u hu A env).val (EvalVar w hw A env).val ∈
        (EvalVar e he A env).val := by
  classical
  unfold graphValAt
  simp only [Eval, liftVar_eval_lower, evalVar_bound_zero']
  constructor
  · rintro ⟨y, hmem, hk⟩
    have hk' : Eval rankMem (kpairAt (.b .z) (liftVar u) (liftVar w))
        (kpairAt_wellScoped (var_zero_ws d) (liftVar_wellScoped hu) (liftVar_wellScoped hw))
        A (pushEnv y env) := hk
    have hpair := (eval_kpairAt_any (d := d + 1) (p := .b .z) (a := liftVar u)
      (b := liftVar w) (var_zero_ws d) (liftVar_wellScoped hu) (liftVar_wellScoped hw)
      A (pushEnv y env)).mp hk'
    simp only [liftVar_eval_lower, evalVar_bound_zero'] at hpair
    have hpair' : y.val = ZFSet.pair (EvalVar u hu A env).val (EvalVar w hw A env).val :=
      isKuratowskiPair_iff.mp hpair
    rw [← hpair']
    exact hmem
  · intro hmem
    have hV : (EvalVar e he A env).val ∈ ZFSet.vonNeumann γ := (EvalVar e he A env).property
    have hmemV : ZFSet.pair (EvalVar u hu A env).val (EvalVar w hw A env).val ∈
        ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hV hmem
    let y : RankModel γ :=
      ⟨ZFSet.pair (EvalVar u hu A env).val (EvalVar w hw A env).val, hmemV⟩
    refine ⟨y, hmem, ?_⟩
    have hk : Eval rankMem (kpairAt (.b .z) (liftVar u) (liftVar w))
        (kpairAt_wellScoped (var_zero_ws d) (liftVar_wellScoped hu) (liftVar_wellScoped hw))
        A (pushEnv y env) := by
      apply (eval_kpairAt_any (d := d + 1) (p := .b .z) (a := liftVar u) (b := liftVar w)
        (var_zero_ws d) (liftVar_wellScoped hu) (liftVar_wellScoped hw)
        A (pushEnv y env)).mpr
      simp only [liftVar_eval_lower, evalVar_bound_zero']
      exact isKuratowskiPair_iff.mpr rfl
    exact hk

private theorem eval_hasPairAt_rankMem_iff {γ : Ordinal.{u}} {d : ℕ} {pd e T : Var}
    (hpd : WellScopedVar d pd = true) (he : WellScopedVar d e = true)
    (hT : WellScopedVar d T = true) (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (hasPairAt pd e T) (hasPairAt_wellScoped hpd he hT) A env ↔
      ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val ∈
        (EvalVar T hT A env).val := by
  classical
  unfold hasPairAt
  simp only [Eval, liftVar_eval_lower, evalVar_bound_zero']
  constructor
  · rintro ⟨y, hk, hm⟩
    have hk' : Eval rankMem (kpairAt (.b .z) (liftVar pd) (liftVar e))
        (kpairAt_wellScoped (var_zero_ws d) (liftVar_wellScoped hpd) (liftVar_wellScoped he))
        A (pushEnv y env) := hk
    have hpair := (eval_kpairAt_any (d := d + 1) (p := .b .z) (a := liftVar pd)
      (b := liftVar e) (var_zero_ws d) (liftVar_wellScoped hpd) (liftVar_wellScoped he)
      A (pushEnv y env)).mp hk'
    simp only [liftVar_eval_lower, evalVar_bound_zero'] at hpair
    have hpair' : y.val = ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val :=
      isKuratowskiPair_iff.mp hpair
    change y.val ∈ (EvalVar T hT A env).val at hm
    rwa [hpair'] at hm
  · intro hmem
    have hV : (EvalVar T hT A env).val ∈ ZFSet.vonNeumann γ := (EvalVar T hT A env).property
    have hmemV : ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val ∈
        ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hV hmem
    let y : RankModel γ :=
      ⟨ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val, hmemV⟩
    refine ⟨y, ?_, hmem⟩
    have hk : Eval rankMem (kpairAt (.b .z) (liftVar pd) (liftVar e))
        (kpairAt_wellScoped (var_zero_ws d) (liftVar_wellScoped hpd) (liftVar_wellScoped he))
        A (pushEnv y env) := by
      apply (eval_kpairAt_any (d := d + 1) (p := .b .z) (a := liftVar pd) (b := liftVar e)
        (var_zero_ws d) (liftVar_wellScoped hpd) (liftVar_wellScoped he)
        A (pushEnv y env)).mpr
      simp only [liftVar_eval_lower, evalVar_bound_zero']
      exact isKuratowskiPair_iff.mpr rfl
    exact hk

/-! ## Graph lookup, right-hand sides, and pair membership -/

private theorem eval_graphValAt_any {γ : Ordinal.{u}} {d : ℕ} {e u w : Var}
    (he : WellScopedVar d e = true) (hu : WellScopedVar d u = true)
    (hw : WellScopedVar d w = true)
    {h : WellScoped d (graphValAt e u w) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (graphValAt e u w) h A env ↔
      ZFSet.pair (EvalVar u hu A env).val (EvalVar w hw A env).val ∈
        (EvalVar e he A env).val := by
  have hproof : h = graphValAt_wellScoped he hu hw := Subsingleton.elim _ _
  rw [hproof]
  exact eval_graphValAt_rankMem_iff he hu hw A env

private theorem eval_graphValAt_lift_iff {γ : Ordinal.{u}} {d : ℕ} {e u : Var}
    (he : WellScopedVar d e = true) (hu : WellScopedVar d u = true)
    {h : WellScoped (d + 1)
      (graphValAt (liftVar e) (liftVar u) (.b .z)) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (x : RankModel γ) :
    Eval rankMem (graphValAt (liftVar e) (liftVar u) (.b .z)) h A (pushEnv x env) ↔
      ZFSet.pair (EvalVar u hu A env).val x.val ∈ (EvalVar e he A env).val := by
  have hproof : h = graphValAt_wellScoped (liftVar_wellScoped he)
      (liftVar_wellScoped hu) (var_zero_ws d) := Subsingleton.elim _ _
  rw [hproof, eval_graphValAt_rankMem_iff (he := liftVar_wellScoped he)
    (hu := liftVar_wellScoped hu) (hw := var_zero_ws d)]
  simp only [liftVar_eval_lower, evalVar_bound_zero']

private theorem eval_graphValAt_lift2x_iff {γ : Ordinal.{u}} {d : ℕ} {e u : Var}
    (he : WellScopedVar d e = true) (hu : WellScopedVar d u = true)
    {h : WellScoped (d + 2)
      (graphValAt (liftVar (liftVar e)) (liftVar (liftVar u)) (.b (.s .z))) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (x y : RankModel γ) :
    Eval rankMem (graphValAt (liftVar (liftVar e)) (liftVar (liftVar u)) (.b (.s .z)))
        h A (pushEnv y (pushEnv x env)) ↔
      ZFSet.pair (EvalVar u hu A env).val x.val ∈ (EvalVar e he A env).val := by
  have hxws : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hproof : h = graphValAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped he))
      (liftVar_wellScoped (liftVar_wellScoped hu)) hxws := Subsingleton.elim _ _
  rw [hproof, eval_graphValAt_rankMem_iff
    (he := liftVar_wellScoped (liftVar_wellScoped he))
    (hu := liftVar_wellScoped (liftVar_wellScoped hu)) (hw := hxws)]
  simp only [liftVar_eval_lower, evalVar_bound_zero', evalVar_bound_succ']

private theorem eval_graphValAt_lift2y_iff {γ : Ordinal.{u}} {d : ℕ} {e u : Var}
    (he : WellScopedVar d e = true) (hu : WellScopedVar d u = true)
    {h : WellScoped (d + 2)
      (graphValAt (liftVar (liftVar e)) (liftVar (liftVar u)) (.b .z)) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (x y : RankModel γ) :
    Eval rankMem (graphValAt (liftVar (liftVar e)) (liftVar (liftVar u)) (.b .z))
        h A (pushEnv y (pushEnv x env)) ↔
      ZFSet.pair (EvalVar u hu A env).val y.val ∈ (EvalVar e he A env).val := by
  have hproof : h = graphValAt_wellScoped (liftVar_wellScoped (liftVar_wellScoped he))
      (liftVar_wellScoped (liftVar_wellScoped hu)) (var_zero_ws (d + 1)) :=
    Subsingleton.elim _ _
  rw [hproof, eval_graphValAt_rankMem_iff
    (he := liftVar_wellScoped (liftVar_wellScoped he))
    (hu := liftVar_wellScoped (liftVar_wellScoped hu))
    (hw := var_zero_ws (d + 1))]
  simp only [liftVar_eval_lower, evalVar_bound_zero']

private theorem eval_eqRhsAt_rankMem_iff {γ : Ordinal.{u}} {d : ℕ} {M e u v : Var}
    (hM : WellScopedVar d M = true) (he : WellScopedVar d e = true)
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (eqRhsAt M e u v) (eqRhsAt_wellScoped hM he hu hv) A env ↔
      ∃ x : RankModel γ,
        x.val ∈ (EvalVar M hM A env).val ∧
          ZFSet.pair (EvalVar u hu A env).val x.val ∈ (EvalVar e he A env).val ∧
          ZFSet.pair (EvalVar v hv A env).val x.val ∈ (EvalVar e he A env).val := by
  classical
  unfold eqRhsAt
  simp only [Eval, liftVar_eval_lower, evalVar_bound_zero']
  constructor
  · rintro ⟨x, hxM, hxg1, hxg2⟩
    refine ⟨x, hxM, ?_, ?_⟩
    · have h1 : Eval rankMem (graphValAt (liftVar e) (liftVar u) (.b .z)) _ A
          (pushEnv x env) := hxg1
      exact (eval_graphValAt_lift_iff he hu A env x).mp h1
    · have h2 : Eval rankMem (graphValAt (liftVar e) (liftVar v) (.b .z)) _ A
          (pushEnv x env) := hxg2
      exact (eval_graphValAt_lift_iff he hv A env x).mp h2
  · rintro ⟨x, hxM, hx1, hx2⟩
    refine ⟨x, hxM, ?_, ?_⟩
    · exact (eval_graphValAt_lift_iff he hu A env x).mpr hx1
    · exact (eval_graphValAt_lift_iff he hv A env x).mpr hx2

private theorem eval_memRhsAt_rankMem_iff {γ : Ordinal.{u}} {d : ℕ} {M e u v : Var}
    (hM : WellScopedVar d M = true) (he : WellScopedVar d e = true)
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (memRhsAt M e u v) (memRhsAt_wellScoped hM he hu hv) A env ↔
      ∃ x y : RankModel γ,
        x.val ∈ (EvalVar M hM A env).val ∧ y.val ∈ (EvalVar M hM A env).val ∧
          ZFSet.pair (EvalVar u hu A env).val x.val ∈ (EvalVar e he A env).val ∧
          ZFSet.pair (EvalVar v hv A env).val y.val ∈ (EvalVar e he A env).val ∧
          x.val ∈ y.val := by
  classical
  unfold memRhsAt
  simp only [Eval, liftVar_eval_lower, evalVar_bound_zero', evalVar_bound_succ']
  constructor
  · rintro ⟨x, hxM, y, hyM, hxg, hyg, hxy⟩
    refine ⟨x, y, hxM, hyM, ?_, ?_, hxy⟩
    · have h1 : Eval rankMem
          (graphValAt (liftVar (liftVar e)) (liftVar (liftVar u)) (.b (.s .z))) _
          A (pushEnv y (pushEnv x env)) := hxg
      exact (eval_graphValAt_lift2x_iff he hu A env x y).mp h1
    · have h2 : Eval rankMem
          (graphValAt (liftVar (liftVar e)) (liftVar (liftVar v)) (.b .z)) _
          A (pushEnv y (pushEnv x env)) := hyg
      exact (eval_graphValAt_lift2y_iff he hv A env x y).mp h2
  · rintro ⟨x, y, hxM, hyM, hx1, hy1, hxy⟩
    refine ⟨x, hxM, y, hyM, ?_, ?_, hxy⟩
    · exact (eval_graphValAt_lift2x_iff he hu A env x y).mpr hx1
    · exact (eval_graphValAt_lift2y_iff he hv A env x y).mpr hy1

private theorem eval_hasPairAt_any {γ : Ordinal.{u}} {d : ℕ} {pd e T : Var}
    (hpd : WellScopedVar d pd = true) (he : WellScopedVar d e = true)
    (hT : WellScopedVar d T = true)
    {h : WellScoped d (hasPairAt pd e T) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (hasPairAt pd e T) h A env ↔
      ZFSet.pair (EvalVar pd hpd A env).val (EvalVar e he A env).val ∈
        (EvalVar T hT A env).val := by
  have hproof : h = hasPairAt_wellScoped hpd he hT := Subsingleton.elim _ _
  rw [hproof]
  exact eval_hasPairAt_rankMem_iff hpd he hT A env

/-! ## Semantics of the well-scoped pair guard -/

private theorem vnNat_one_eq_empty_singleton :
    vnNat.{u} 1 = ({∅} : ZFSet.{u}) := by
  rw [vnNat_succ, vnNat_zero]
  apply ZFSet.ext
  intro z
  simp

private theorem eval_wsPairAt_iff {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    {hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)}
    {n : ℕ} {d c pd : Var} (hd : WellScopedVar n d = true)
    (hc : WellScopedVar n c = true) (hpd : WellScopedVar n pd = true)
    {h : WellScoped n (wsPairAt R_ws d c pd) = true}
    (A : RankModel γ) (env : Fin n → RankModel γ) :
    Eval rankMem (wsPairAt R_ws d c pd) h A env ↔
      ∃ m k : ℕ,
        (EvalVar d hd A env).val = vnNat.{u} m ∧
        (EvalVar c hc A env).val = vnNat.{u} k ∧
        (EvalVar pd hpd A env).val = vnNat.{u} (Nat.pair m k) ∧
        wellScopedCode m k = 1 := by
  classical
  have hproof : h = wsPairAt_wellScoped hws hd hc hpd := Subsingleton.elim _ _
  rw [hproof]
  unfold wsPairAt
  simp only [Eval]
  constructor
  · rintro ⟨hfd, hfc, hpair, y, hy1, hyR⟩
    obtain ⟨m, hm⟩ := (eval_isFiniteOrdAt_any hd A env).mp hfd
    obtain ⟨k, hk⟩ := (eval_isFiniteOrdAt_any hc A env).mp hfc
    have hpdval : (EvalVar pd hpd A env).val = vnNat.{u} (Nat.pair m k) :=
      (eval_natPairAt_any hγ hd hc hpd A env m k hm hk).mp hpair
    have hyv0 : y.val = ({∅} : ZFSet.{u}) := by
      have h1 := (eval_oneAt_any (d := n + 1) (v := .b .z) (var_zero_ws n)
        A (pushEnv y env)).mp hy1
      simpa only [evalVar_bound_zero'] using h1
    have hyv1 : y.val = vnNat.{u} 1 := by
      rw [vnNat_one_eq_empty_singleton]
      exact hyv0
    have hR := (hrep (γ := γ) hγ (d := n + 1) (i := liftVar pd) (o := .b .z)
      (liftVar_wellScoped hpd) (var_zero_ws n) A (pushEnv y env)
      (Nat.pair m k) (by simpa only [liftVar_eval_lower] using hpdval)).mp hyR
    have hR' : y.val = vnNat.{u} (wellScopedCode m k) := by
      simpa only [evalVar_bound_zero', Nat.unpaired, Nat.unpair_pair] using hR
    exact ⟨m, k, hm, hk, hpdval, (vnNat_injective (hyv1.symm.trans hR')).symm⟩
  · rintro ⟨m, k, hm, hk, hpdval, hcode⟩
    let y : RankModel γ := ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le hγ 1⟩
    have hyv : y.val = ({∅} : ZFSet.{u}) := vnNat_one_eq_empty_singleton
    have hy1 : Eval rankMem (oneAt (.b .z))
        (oneAt_wellScoped (var_zero_ws n)) A (pushEnv y env) := by
      apply (eval_oneAt_any (d := n + 1) (v := .b .z) (var_zero_ws n)
        A (pushEnv y env)).mpr
      simpa only [evalVar_bound_zero'] using hyv
    have hyR : Eval rankMem (R_ws (liftVar pd) (.b .z))
        (hws (liftVar_wellScoped hpd) (var_zero_ws n)) A (pushEnv y env) := by
      apply (hrep (γ := γ) hγ (d := n + 1) (i := liftVar pd) (o := .b .z)
        (liftVar_wellScoped hpd) (var_zero_ws n) A (pushEnv y env)
        (Nat.pair m k) (by simpa only [liftVar_eval_lower] using hpdval)).mpr
      have hb : (EvalVar (.b .z) (var_zero_ws n) A (pushEnv y env)).val = y.val := by
        rw [evalVar_bound_zero']
      rw [hb]
      have hy1v : y.val = vnNat.{u} 1 := rfl
      rw [hy1v, show Nat.unpaired wellScopedCode (Nat.pair m k) = wellScopedCode m k by
        simp [Nat.unpaired], hcode]
    refine ⟨?_, ?_, ?_, y, hy1, hyR⟩
    · exact (eval_isFiniteOrdAt_any hd A env).mpr ⟨m, hm⟩
    · exact (eval_isFiniteOrdAt_any hc A env).mpr ⟨k, hk⟩
    · exact (eval_natPairAt_any hγ hd hc hpd A env m k hm hk).mpr hpdval


/-! ## Environment-graph and valuation helpers -/

private theorem envGraph_injective {β : Ordinal.{u}} {d : ℕ} {a a' : RankModel β}
    {env env' : Fin d → RankModel β}
    (h : envGraph d a env = envGraph d a' env') : a = a' ∧ env = env' := by
  constructor
  · have hmem := pair_zero_mem_envGraph (β := β) a env
    rw [h] at hmem
    rcases (pair_vnNat_mem_envGraph_iff.mp hmem) with ⟨-, hw⟩ | ⟨j, hj, -⟩
    · exact Subtype.ext hw
    · omega
  · funext i
    have hmem := pair_succ_mem_envGraph (β := β) a env i
    rw [h] at hmem
    rcases (pair_vnNat_mem_envGraph_iff.mp hmem) with ⟨hk, -⟩ | ⟨j, hk, hw⟩
    · omega
    · have hj : j = i := Fin.ext (by omega)
      subst hj
      exact Subtype.ext hw

private theorem vnNat_succ_rankMem_iff {γ : Ordinal.{u}} {d : ℕ}
    (z : RankModel γ) (_hd1 : vnNat.{u} (d + 1) ∈ ZFSet.vonNeumann γ)
    (hd : vnNat.{u} d ∈ ZFSet.vonNeumann γ) :
    z.val ∈ vnNat.{u} (d + 1) ↔
      z.val ∈ vnNat.{u} d ∨ z = (⟨vnNat.{u} d, hd⟩ : RankModel γ) := by
  rw [vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Subtype.ext h)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val h)

private theorem eval_isEnvGraphAt_any {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 3 ≤ δ) {d : ℕ} {M D E : Var}
    (hM : WellScopedVar d M = true) (hD : WellScopedVar d D = true)
    (hE : WellScopedVar d E = true)
    {h : WellScoped d (isEnvGraphAt M D E) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (n : ℕ)
    (hMv : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hDv : (EvalVar D hD A env).val = vnNat.{u} n) :
    Eval rankMem (isEnvGraphAt M D E) h A env ↔
      IsEnvGraph (ZFSet.vonNeumann β) n (EvalVar E hE A env).val := by
  have hproof : h = isEnvGraphAt_wellScoped hM hD hE := Subsingleton.elim _ _
  rw [hproof]
  exact eval_isEnvGraphAt_rankMem_iff hβ hδ hM hD hE A env n hMv hDv

private theorem envGraph_mem_delta {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 3 ≤ δ) {d : ℕ} (a : RankModel β) (env : Fin d → RankModel β) :
    envGraph d a env ∈ ZFSet.vonNeumann δ :=
  (ZFSet.vonNeumann_subset_of_le hδ) (envGraph_mem_vonNeumann hβ d a env)

private theorem vnNat_mem_delta {δ : Ordinal.{u}} (hδ : Ordinal.omega0 ≤ δ) (n : ℕ) :
    vnNat.{u} n ∈ ZFSet.vonNeumann δ :=
  vnNat_mem_vonNeumann_of_omega0_le hδ n

private theorem eval_tagConstAt_any {δ : Ordinal.{u}} (hδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {t : ℕ} {p c : Var} (hp : WellScopedVar d p = true)
    (hc : WellScopedVar d c = true)
    {h : WellScoped d (tagConstAt t p c) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (m : ℕ)
    (hm : (EvalVar p hp A env).val = vnNat.{u} m) :
    Eval rankMem (tagConstAt t p c) h A env ↔
      (EvalVar c hc A env).val = vnNat.{u} (Nat.pair t m + 1) := by
  have hproof : h = tagConstAt_wellScoped hp hc := Subsingleton.elim _ _
  rw [hproof]
  exact eval_tagConstAt_rankMem_iff hδ hp hc A env m hm

/-! ## Arbitrary-proof wrappers for right-hand-side formulas -/

private theorem eval_eqRhsAt_any {γ : Ordinal.{u}} {d : ℕ} {M e u v : Var}
    (hM : WellScopedVar d M = true) (he : WellScopedVar d e = true)
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (eqRhsAt M e u v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (eqRhsAt M e u v) h A env ↔
      ∃ x : RankModel γ,
        x.val ∈ (EvalVar M hM A env).val ∧
          ZFSet.pair (EvalVar u hu A env).val x.val ∈ (EvalVar e he A env).val ∧
          ZFSet.pair (EvalVar v hv A env).val x.val ∈ (EvalVar e he A env).val := by
  have hproof : h = eqRhsAt_wellScoped hM he hu hv := Subsingleton.elim _ _
  rw [hproof]
  exact eval_eqRhsAt_rankMem_iff hM he hu hv A env

private theorem eval_memRhsAt_any {γ : Ordinal.{u}} {d : ℕ} {M e u v : Var}
    (hM : WellScopedVar d M = true) (he : WellScopedVar d e = true)
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (memRhsAt M e u v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (memRhsAt M e u v) h A env ↔
      ∃ x y : RankModel γ,
        x.val ∈ (EvalVar M hM A env).val ∧ y.val ∈ (EvalVar M hM A env).val ∧
          ZFSet.pair (EvalVar u hu A env).val x.val ∈ (EvalVar e he A env).val ∧
          ZFSet.pair (EvalVar v hv A env).val y.val ∈ (EvalVar e he A env).val ∧
          x.val ∈ y.val := by
  have hproof : h = memRhsAt_wellScoped hM he hu hv := Subsingleton.elim _ _
  rw [hproof]
  exact eval_memRhsAt_rankMem_iff hM he hu hv A env

private theorem eval_isPushEnvAt_any {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 3 ≤ δ) {d : ℕ} {M D E Y E' : Var}
    (hM : WellScopedVar d M = true) (hD : WellScopedVar d D = true)
    (hE : WellScopedVar d E = true) (hY : WellScopedVar d Y = true)
    (hE' : WellScopedVar d E' = true)
    {h : WellScoped d (isPushEnvAt M D E Y E') = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (n : ℕ)
    (hMv : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hDv : (EvalVar D hD A env).val = vnNat.{u} n) :
    Eval rankMem (isPushEnvAt M D E Y E') h A env ↔
      IsPushEnv (ZFSet.vonNeumann β) n (EvalVar E hE A env).val
        (EvalVar Y hY A env).val (EvalVar E' hE' A env).val := by
  have hproof : h = isPushEnvAt_wellScoped hM hD hE hY hE' := Subsingleton.elim _ _
  rw [hproof]
  exact eval_isPushEnvAt_rankMem_iff hβ hδ hM hD hE hY hE' A env n hMv hDv

/-! ## Semantic characterization of the equality clause -/

private theorem graph_eq_iff_val_eq {β δ : Ordinal.{u}} (_hβ : Ordinal.omega0 ≤ β)
    (hδ3 : β + 3 ≤ δ) {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    (a : RankModel β) (e : Fin d → RankModel β) :
    (∃ x : RankModel δ,
        x.val ∈ ZFSet.vonNeumann β ∧
          ZFSet.pair (vnNat.{u} (codeVar u)) x.val ∈ envGraph d a e ∧
          ZFSet.pair (vnNat.{u} (codeVar v)) x.val ∈ envGraph d a e) ↔
      (EvalVar u hu a e).val = (EvalVar v hv a e).val := by
  constructor
  · rintro ⟨x, -, hx1, hx2⟩
    have e1 := (pair_codeVar_mem_envGraph (β := β) (d := d) (a := a) (env := e)
      u hu x.val).mp hx1
    have e2 := (pair_codeVar_mem_envGraph (β := β) (d := d) (a := a) (env := e)
      v hv x.val).mp hx2
    exact e1.symm.trans e2
  · intro hval
    have hβδ : β ≤ δ := le_trans (le_self_add (a := β) (b := (3 : Ordinal.{u}))) hδ3
    let x : RankModel δ :=
      ⟨(EvalVar u hu a e).val, (ZFSet.vonNeumann_subset_of_le hβδ)
        (EvalVar u hu a e).property⟩
    refine ⟨x, (EvalVar u hu a e).property, ?_, ?_⟩
    · simpa only [x] using (pair_codeVar_mem_envGraph (β := β) (d := d) (a := a)
        (env := e) u hu x.val).mpr rfl
    · have hx : x.val = (EvalVar v hv a e).val := by
        simpa only [x] using hval
      rw [hx]
      exact (pair_codeVar_mem_envGraph (β := β) (d := d) (a := a) (env := e)
        v hv _).mpr rfl

private theorem table_mem_eq {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTtab : Eval rankMem (isSatTableAt R_ws M T)
      (isSatTableAt_wellScoped hws hM hT) A env)
    {d : ℕ} {u v : Var} (hφ : WellScoped d (.e u v) = true)
    (a : RankModel β) (e : Fin d → RankModel β) :
    ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.e u v)))) (envGraph d a e) ∈
        (EvalVar T hT A env).val ↔
      Eval rankMem (.e u v) hφ a e := by
  classical
  have hδ3 : β + 3 ≤ δ := by
    have h36 : (3 : Ordinal.{u}) ≤ 6 := by
      have h : ((3 : ℕ) : Ordinal.{u}) ≤ ((6 : ℕ) : Ordinal.{u}) := Nat.cast_le.mpr (by decide)
      simpa using h
    exact le_trans (add_le_add_right h36 β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  have hφ' := hφ
  simp only [WellScoped, Bool.and_eq_true] at hφ'
  have hu : WellScopedVar d u = true := hφ'.1
  have hv : WellScopedVar d v = true := hφ'.2
  simp only [isSatTableAt, Eval] at hTtab
  rcases hTtab with ⟨_, hEq, _, _, _, _⟩
  simp only [satClauseEqAt, allN, allF, impF, iffF, Eval, not_exists, not_not,
    not_and, not_imp] at hEq
  let rd : RankModel δ := ⟨vnNat.{u} d, vnNat_mem_delta hδω d⟩
  let rc : RankModel δ :=
    ⟨vnNat.{u} (codeFormula (.e u v)), vnNat_mem_delta hδω _⟩
  let rpd : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair d (codeFormula (.e u v))), vnNat_mem_delta hδω _⟩
  let re : RankModel δ := ⟨envGraph d a e, envGraph_mem_delta hβ hδ3 a e⟩
  let ru : RankModel δ := ⟨vnNat.{u} (codeVar u), vnNat_mem_delta hδω _⟩
  let rv : RankModel δ := ⟨vnNat.{u} (codeVar v), vnNat_mem_delta hδω _⟩
  let rp : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair (codeVar u) (codeVar v)), vnNat_mem_delta hδω _⟩
  let E7 : Fin (n + 7) → RankModel δ :=
    pushEnv rp (pushEnv rv (pushEnv ru (pushEnv re (pushEnv rpd
      (pushEnv rc (pushEnv rd env))))))
  have hW6 : WellScopedVar (n + 7) (varAt 6) = true := varAt_wellScoped (by omega)
  have hW5 : WellScopedVar (n + 7) (varAt 5) = true := varAt_wellScoped (by omega)
  have hW4 : WellScopedVar (n + 7) (varAt 4) = true := varAt_wellScoped (by omega)
  have hW3 : WellScopedVar (n + 7) (varAt 3) = true := varAt_wellScoped (by omega)
  have hW2 : WellScopedVar (n + 7) (varAt 2) = true := varAt_wellScoped (by omega)
  have hW1 : WellScopedVar (n + 7) (varAt 1) = true := varAt_wellScoped (by omega)
  have hW0 : WellScopedVar (n + 7) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM7 : WellScopedVar (n + 7) (liftBy 7 M) = true :=
    liftBy_wellScoped (d := n) (n := 7) hM
  let hT7 : WellScopedVar (n + 7) (liftBy 7 T) = true :=
    liftBy_wellScoped (d := n) (n := 7) hT
  have hwsE : Eval rankMem (wsPairAt R_ws (varAt 6) (varAt 5) (varAt 4))
      (wsPairAt_wellScoped hws hW6 hW5 hW4) A E7 := by
    rw [eval_wsPairAt_iff hδω (hrep := hrep) hws
      (varAt_wellScoped (d := n + 7) (k := 6) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 5) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 4) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    refine ⟨d, codeFormula (.e u v), rfl, rfl, rfl, ?_⟩
    rw [wellScopedCode_codeFormula]; simp [hφ]
  have hEnvE : Eval rankMem (isEnvGraphAt (liftBy 7 M) (varAt 6) (varAt 3))
      (isEnvGraphAt_wellScoped hM7 hW6 hW3) A E7 := by
    rw [eval_isEnvGraphAt_any hβ hδ3
      (liftBy_wellScoped (d := n) (n := 7) hM)
      (varAt_wellScoped (d := n + 7) (k := 6) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 3) (by omega)) A E7 d
      (by simp only [E7, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
      using isEnvGraph_envGraph (β := β) a e
  have hfu : Eval rankMem (isFiniteOrdAt (varAt 2))
      (isFiniteOrdAt_wellScoped hW2) A E7 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 7) (k := 2) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    exact ⟨codeVar u, rfl⟩
  have hfv : Eval rankMem (isFiniteOrdAt (varAt 1))
      (isFiniteOrdAt_wellScoped hW1) A E7 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 7) (k := 1) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    exact ⟨codeVar v, rfl⟩
  have hfp : Eval rankMem (isFiniteOrdAt (varAt 0))
      (isFiniteOrdAt_wellScoped hW0) A E7 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 7) (k := 0) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_zero']
    refine ⟨Nat.pair (codeVar u) (codeVar v), ?_⟩
    simp only [rp]
  have hnp : Eval rankMem (natPairAt (varAt 2) (varAt 1) (varAt 0))
      (natPairAt_relWellScoped2 hW2 hW1 hW0) A E7 := by
    rw [eval_natPairAt_any hδω
      (varAt_wellScoped (d := n + 7) (k := 2) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 1) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 0) (by omega)) A E7
      (codeVar u) (codeVar v)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_zero']
    rfl
  have htag : Eval rankMem (tagConstAt 0 (varAt 0) (varAt 5))
      (tagConstAt_wellScoped hW0 hW5) A E7 := by
    rw [eval_tagConstAt_any hδω
      (varAt_wellScoped (d := n + 7) (k := 0) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 5) (by omega)) A E7
      (Nat.pair (codeVar u) (codeVar v))
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_zero']; rfl)]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    change vnNat.{u} (codeFormula (.e u v)) =
      vnNat.{u} (Nat.pair 0 (Nat.pair (codeVar u) (codeVar v)) + 1)
    simp [codeFormula, tagPair, Nat.add_comm]
  have hiff := hEq rd rc rpd re ru rv rp hwsE hEnvE hfu hfv hfp hnp htag
  have hH : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
      (hasPairAt_wellScoped hW4 hW3 hT7) A E7 ↔
      ZFSet.pair rpd.val re.val ∈ (EvalVar T hT A env).val := by
    rw [eval_hasPairAt_any (d := n + 7) (pd := varAt 4) (e := varAt 3)
      (T := liftBy 7 T)
      (hpd := varAt_wellScoped (d := n + 7) (k := 4) (by omega))
      (he := varAt_wellScoped (d := n + 7) (k := 3) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 7) hT) A E7]
    simp only [E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
  have hR : Eval rankMem (eqRhsAt (liftBy 7 M) (varAt 3) (varAt 2) (varAt 1))
      (eqRhsAt_wellScoped hM7 hW3 hW2 hW1) A E7 ↔
      Eval rankMem (.e u v) hφ a e := by
    rw [eval_eqRhsAt_any (d := n + 7) (M := liftBy 7 M) (e := varAt 3)
      (u := varAt 2) (v := varAt 1)
      (hM := liftBy_wellScoped (d := n) (n := 7) hM)
      (he := varAt_wellScoped (d := n + 7) (k := 3) (by omega))
      (hu := varAt_wellScoped (d := n + 7) (k := 2) (by omega))
      (hv := varAt_wellScoped (d := n + 7) (k := 1) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
    rw [hMβ]
    constructor
    · intro h
      change EvalVar u hu a e = EvalVar v hv a e
      exact Subtype.ext ((graph_eq_iff_val_eq hβ hδ3 hu hv a e).mp h)
    · intro h
      apply (graph_eq_iff_val_eq hβ hδ3 hu hv a e).mpr
      exact congrArg Subtype.val h
  constructor
  · intro hmem
    have hHE : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
        (hasPairAt_wellScoped hW4 hW3 hT7) A E7 :=
      hH.mpr (by simpa only [rpd, re] using hmem)
    exact hR.mp (hiff.1 hHE)
  · intro hEv
    have hRE : Eval rankMem (eqRhsAt (liftBy 7 M) (varAt 3) (varAt 2) (varAt 1))
        (eqRhsAt_wellScoped hM7 hW3 hW2 hW1) A E7 :=
      hR.mpr hEv
    exact hH.mp (hiff.2 hRE)

/-! ## Semantic characterization of the membership clause -/

private theorem ord_add_three_le_six (β : Ordinal.{u}) : β + 3 ≤ β + 6 := by
  have h36 : (3 : Ordinal.{u}) ≤ 6 := by
    have h : ((3 : ℕ) : Ordinal.{u}) ≤ ((6 : ℕ) : Ordinal.{u}) :=
      Nat.cast_le.mpr (by decide)
    simpa using h
  exact add_le_add_right h36 β

private theorem graph_mem_iff_val_mem {β δ : Ordinal.{u}} (_hβ : Ordinal.omega0 ≤ β)
    (hδ3 : β + 3 ≤ δ) {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    (a : RankModel β) (e : Fin d → RankModel β) :
    (∃ x y : RankModel δ,
        x.val ∈ ZFSet.vonNeumann β ∧ y.val ∈ ZFSet.vonNeumann β ∧
          ZFSet.pair (vnNat.{u} (codeVar u)) x.val ∈ envGraph d a e ∧
          ZFSet.pair (vnNat.{u} (codeVar v)) y.val ∈ envGraph d a e ∧
          x.val ∈ y.val) ↔
      (EvalVar u hu a e).val ∈ (EvalVar v hv a e).val := by
  constructor
  · rintro ⟨x, y, -, -, hx1, hy2, hxy⟩
    have ex := (pair_codeVar_mem_envGraph (β := β) (d := d) (a := a) (env := e)
      u hu x.val).mp hx1
    have ey := (pair_codeVar_mem_envGraph (β := β) (d := d) (a := a) (env := e)
      v hv y.val).mp hy2
    rw [← ex, ← ey]
    exact hxy
  · intro hmem
    have hβδ : β ≤ δ := le_trans (le_self_add (a := β) (b := (3 : Ordinal.{u}))) hδ3
    let x : RankModel δ :=
      ⟨(EvalVar u hu a e).val, (ZFSet.vonNeumann_subset_of_le hβδ)
        (EvalVar u hu a e).property⟩
    let y : RankModel δ :=
      ⟨(EvalVar v hv a e).val, (ZFSet.vonNeumann_subset_of_le hβδ)
        (EvalVar v hv a e).property⟩
    refine ⟨x, y, (EvalVar u hu a e).property, (EvalVar v hv a e).property, ?_, ?_, ?_⟩
    · simpa only [x] using (pair_codeVar_mem_envGraph (β := β) (d := d) (a := a)
        (env := e) u hu x.val).mpr rfl
    · simpa only [y] using (pair_codeVar_mem_envGraph (β := β) (d := d) (a := a)
        (env := e) v hv y.val).mpr rfl
    · simpa only [x, y] using hmem

private theorem table_mem_mem {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTtab : Eval rankMem (isSatTableAt R_ws M T)
      (isSatTableAt_wellScoped hws hM hT) A env)
    {d : ℕ} {u v : Var} (hφ : WellScoped d (.m u v) = true)
    (a : RankModel β) (e : Fin d → RankModel β) :
    ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.m u v)))) (envGraph d a e) ∈
        (EvalVar T hT A env).val ↔
      Eval rankMem (.m u v) hφ a e := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  have hφ' := hφ
  simp only [WellScoped, Bool.and_eq_true] at hφ'
  have hu : WellScopedVar d u = true := hφ'.1
  have hv : WellScopedVar d v = true := hφ'.2
  simp only [isSatTableAt, Eval] at hTtab
  rcases hTtab with ⟨_, _, hMem, _, _, _⟩
  simp only [satClauseMemAt, allN, allF, impF, iffF, Eval, not_exists, not_not,
    not_and, not_imp] at hMem
  let rd : RankModel δ := ⟨vnNat.{u} d, vnNat_mem_delta hδω d⟩
  let rc : RankModel δ :=
    ⟨vnNat.{u} (codeFormula (.m u v)), vnNat_mem_delta hδω _⟩
  let rpd : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair d (codeFormula (.m u v))), vnNat_mem_delta hδω _⟩
  let re : RankModel δ := ⟨envGraph d a e, envGraph_mem_delta hβ hδ3 a e⟩
  let ru : RankModel δ := ⟨vnNat.{u} (codeVar u), vnNat_mem_delta hδω _⟩
  let rv : RankModel δ := ⟨vnNat.{u} (codeVar v), vnNat_mem_delta hδω _⟩
  let rp : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair (codeVar u) (codeVar v)), vnNat_mem_delta hδω _⟩
  let E7 : Fin (n + 7) → RankModel δ :=
    pushEnv rp (pushEnv rv (pushEnv ru (pushEnv re (pushEnv rpd
      (pushEnv rc (pushEnv rd env))))))
  have hW6 : WellScopedVar (n + 7) (varAt 6) = true := varAt_wellScoped (by omega)
  have hW5 : WellScopedVar (n + 7) (varAt 5) = true := varAt_wellScoped (by omega)
  have hW4 : WellScopedVar (n + 7) (varAt 4) = true := varAt_wellScoped (by omega)
  have hW3 : WellScopedVar (n + 7) (varAt 3) = true := varAt_wellScoped (by omega)
  have hW2 : WellScopedVar (n + 7) (varAt 2) = true := varAt_wellScoped (by omega)
  have hW1 : WellScopedVar (n + 7) (varAt 1) = true := varAt_wellScoped (by omega)
  have hW0 : WellScopedVar (n + 7) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM7 : WellScopedVar (n + 7) (liftBy 7 M) = true :=
    liftBy_wellScoped (d := n) (n := 7) hM
  let hT7 : WellScopedVar (n + 7) (liftBy 7 T) = true :=
    liftBy_wellScoped (d := n) (n := 7) hT
  have hwsE : Eval rankMem (wsPairAt R_ws (varAt 6) (varAt 5) (varAt 4))
      (wsPairAt_wellScoped hws hW6 hW5 hW4) A E7 := by
    rw [eval_wsPairAt_iff hδω (hrep := hrep) hws
      (varAt_wellScoped (d := n + 7) (k := 6) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 5) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 4) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    refine ⟨d, codeFormula (.m u v), rfl, rfl, rfl, ?_⟩
    rw [wellScopedCode_codeFormula]
    simp [hφ]
  have hEnvE : Eval rankMem (isEnvGraphAt (liftBy 7 M) (varAt 6) (varAt 3))
      (isEnvGraphAt_wellScoped hM7 hW6 hW3) A E7 := by
    rw [eval_isEnvGraphAt_any hβ hδ3
      (liftBy_wellScoped (d := n) (n := 7) hM)
      (varAt_wellScoped (d := n + 7) (k := 6) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 3) (by omega)) A E7 d
      (by simp only [E7, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
      using isEnvGraph_envGraph (β := β) a e
  have hfu : Eval rankMem (isFiniteOrdAt (varAt 2))
      (isFiniteOrdAt_wellScoped hW2) A E7 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 7) (k := 2) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    exact ⟨codeVar u, rfl⟩
  have hfv : Eval rankMem (isFiniteOrdAt (varAt 1))
      (isFiniteOrdAt_wellScoped hW1) A E7 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 7) (k := 1) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    exact ⟨codeVar v, rfl⟩
  have hfp : Eval rankMem (isFiniteOrdAt (varAt 0))
      (isFiniteOrdAt_wellScoped hW0) A E7 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 7) (k := 0) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_zero']
    refine ⟨Nat.pair (codeVar u) (codeVar v), ?_⟩
    simp only [rp]
  have hnp : Eval rankMem (natPairAt (varAt 2) (varAt 1) (varAt 0))
      (natPairAt_relWellScoped2 hW2 hW1 hW0) A E7 := by
    rw [eval_natPairAt_any hδω
      (varAt_wellScoped (d := n + 7) (k := 2) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 1) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 0) (by omega)) A E7
      (codeVar u) (codeVar v)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_zero']
    rfl
  have htag : Eval rankMem (tagConstAt 1 (varAt 0) (varAt 5))
      (tagConstAt_wellScoped hW0 hW5) A E7 := by
    rw [eval_tagConstAt_any hδω
      (varAt_wellScoped (d := n + 7) (k := 0) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 5) (by omega)) A E7
      (Nat.pair (codeVar u) (codeVar v))
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_zero']; rfl)]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    change vnNat.{u} (codeFormula (.m u v)) =
      vnNat.{u} (Nat.pair 1 (Nat.pair (codeVar u) (codeVar v)) + 1)
    simp [codeFormula, tagPair, Nat.add_comm]
  have hiff := hMem rd rc rpd re ru rv rp hwsE hEnvE hfu hfv hfp hnp htag
  have hH : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
      (hasPairAt_wellScoped hW4 hW3 hT7) A E7 ↔
      ZFSet.pair rpd.val re.val ∈ (EvalVar T hT A env).val := by
    rw [eval_hasPairAt_any (d := n + 7) (pd := varAt 4) (e := varAt 3)
      (T := liftBy 7 T)
      (hpd := varAt_wellScoped (d := n + 7) (k := 4) (by omega))
      (he := varAt_wellScoped (d := n + 7) (k := 3) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 7) hT) A E7]
    simp only [E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
  have hR : Eval rankMem (memRhsAt (liftBy 7 M) (varAt 3) (varAt 2) (varAt 1))
      (memRhsAt_wellScoped hM7 hW3 hW2 hW1) A E7 ↔
      Eval rankMem (.m u v) hφ a e := by
    rw [eval_memRhsAt_any (d := n + 7) (M := liftBy 7 M) (e := varAt 3)
      (u := varAt 2) (v := varAt 1)
      (hM := hM7) (he := hW3) (hu := hW2) (hv := hW1) A E7]
    simp only [E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
    rw [hMβ]
    constructor
    · intro h
      exact (graph_mem_iff_val_mem hβ hδ3 hu hv a e).mp h
    · intro h
      apply (graph_mem_iff_val_mem hβ hδ3 hu hv a e).mpr
      exact h
  constructor
  · intro hmem
    have hHE : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
        (hasPairAt_wellScoped hW4 hW3 hT7) A E7 :=
      hH.mpr (by simpa only [rpd, re] using hmem)
    exact hR.mp (hiff.1 hHE)
  · intro hEv
    have hRE : Eval rankMem (memRhsAt (liftBy 7 M) (varAt 3) (varAt 2) (varAt 1))
        (memRhsAt_wellScoped hM7 hW3 hW2 hW1) A E7 :=
      hR.mpr hEv
    exact hH.mp (hiff.2 hRE)

/-! ## Semantic characterization of the negation clause -/

private theorem table_mem_neg {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTtab : Eval rankMem (isSatTableAt R_ws M T)
      (isSatTableAt_wellScoped hws hM hT) A env)
    {d : ℕ} {ψ : Formula} (hφ : WellScoped d (.n ψ) = true)
    (hIH : ∀ (hψ : WellScoped d ψ = true) (a : RankModel β) (e : Fin d → RankModel β),
      ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula ψ))) (envGraph d a e) ∈
        (EvalVar T hT A env).val ↔ Eval rankMem ψ hψ a e)
    (a : RankModel β) (e : Fin d → RankModel β) :
    ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.n ψ)))) (envGraph d a e) ∈
        (EvalVar T hT A env).val ↔
      Eval rankMem (.n ψ) hφ a e := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  have hψ : WellScoped d ψ = true := by simpa [WellScoped] using hφ
  change ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.n ψ)))) (envGraph d a e) ∈
        (EvalVar T hT A env).val ↔ ¬ Eval rankMem ψ hψ a e
  simp only [isSatTableAt, Eval] at hTtab
  rcases hTtab with ⟨_, _, _, hNeg, _, _⟩
  simp only [satClauseNegAt, allN, allF, impF, iffF, exN, Eval, not_exists,
    not_forall, not_not, not_and] at hNeg
  let rd : RankModel δ := ⟨vnNat.{u} d, vnNat_mem_delta hδω d⟩
  let rc : RankModel δ :=
    ⟨vnNat.{u} (codeFormula (.n ψ)), vnNat_mem_delta hδω _⟩
  let rpd : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair d (codeFormula (.n ψ))), vnNat_mem_delta hδω _⟩
  let re : RankModel δ := ⟨envGraph d a e, envGraph_mem_delta hβ hδ3 a e⟩
  let rc1 : RankModel δ := ⟨vnNat.{u} (codeFormula ψ), vnNat_mem_delta hδω _⟩
  let E5 : Fin (n + 5) → RankModel δ :=
    pushEnv rc1 (pushEnv re (pushEnv rpd (pushEnv rc (pushEnv rd env))))
  have hU4 : WellScopedVar (n + 5) (varAt 4) = true := varAt_wellScoped (by omega)
  have hU3 : WellScopedVar (n + 5) (varAt 3) = true := varAt_wellScoped (by omega)
  have hU2 : WellScopedVar (n + 5) (varAt 2) = true := varAt_wellScoped (by omega)
  have hU1 : WellScopedVar (n + 5) (varAt 1) = true := varAt_wellScoped (by omega)
  have hU0 : WellScopedVar (n + 5) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM5 : WellScopedVar (n + 5) (liftBy 5 M) = true :=
    liftBy_wellScoped (d := n) (n := 5) hM
  let hT6 : WellScopedVar (n + 6) (liftBy 6 T) = true :=
    liftBy_wellScoped (d := n) (n := 6) hT
  have hwsE : Eval rankMem (wsPairAt R_ws (varAt 4) (varAt 3) (varAt 2))
      (wsPairAt_wellScoped hws hU4 hU3 hU2) A E5 := by
    rw [eval_wsPairAt_iff hδω (hrep := hrep) hws
      (varAt_wellScoped (d := n + 5) (k := 4) (by omega))
      (varAt_wellScoped (d := n + 5) (k := 3) (by omega))
      (varAt_wellScoped (d := n + 5) (k := 2) (by omega)) A E5]
    simp only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    refine ⟨d, codeFormula (.n ψ), rfl, rfl, rfl, ?_⟩
    rw [wellScopedCode_codeFormula]
    simp [hφ]
  have hEnvE : Eval rankMem (isEnvGraphAt (liftBy 5 M) (varAt 4) (varAt 1))
      (isEnvGraphAt_wellScoped hM5 hU4 hU1) A E5 := by
    rw [eval_isEnvGraphAt_any hβ hδ3
      (liftBy_wellScoped (d := n) (n := 5) hM)
      (varAt_wellScoped (d := n + 5) (k := 4) (by omega))
      (varAt_wellScoped (d := n + 5) (k := 1) (by omega)) A E5 d
      (by simp only [E5, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simpa only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
      using isEnvGraph_envGraph (β := β) a e
  have hfc1 : Eval rankMem (isFiniteOrdAt (varAt 0)) (isFiniteOrdAt_wellScoped hU0) A E5 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 5) (k := 0) (by omega)) A E5]
    simp only [E5, varAt, ofNatIdx, evalVar_bound_zero']
    exact ⟨codeFormula ψ, rfl⟩
  have htag : Eval rankMem (tagConstAt 2 (varAt 0) (varAt 3))
      (tagConstAt_wellScoped hU0 hU3) A E5 := by
    rw [eval_tagConstAt_any hδω
      (varAt_wellScoped (d := n + 5) (k := 0) (by omega))
      (varAt_wellScoped (d := n + 5) (k := 3) (by omega)) A E5
      (codeFormula ψ)
      (by simp only [E5, varAt, ofNatIdx, evalVar_bound_zero']; rfl)]
    simp only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    change vnNat.{u} (codeFormula (.n ψ)) =
      vnNat.{u} (Nat.pair 2 (codeFormula ψ) + 1)
    simp [codeFormula, tagPair, Nat.add_comm]
  have hinst := hNeg rd rc rpd re rc1 hwsE hEnvE hfc1 htag
  rcases hinst with ⟨pd1, hnp1, hfw, hbw⟩
  let E6 : Fin (n + 6) → RankModel δ :=
    pushEnv pd1 (pushEnv rc1 (pushEnv re (pushEnv rpd (pushEnv rc (pushEnv rd env)))))
  have hV5 : WellScopedVar (n + 6) (varAt 5) = true := varAt_wellScoped (by omega)
  have hV3 : WellScopedVar (n + 6) (varAt 3) = true := varAt_wellScoped (by omega)
  have hV2 : WellScopedVar (n + 6) (varAt 2) = true := varAt_wellScoped (by omega)
  have hV1 : WellScopedVar (n + 6) (varAt 1) = true := varAt_wellScoped (by omega)
  have hV0 : WellScopedVar (n + 6) (varAt 0) = true := varAt_wellScoped (by omega)
  have hnp1' : pd1.val = vnNat.{u} (Nat.pair d (codeFormula ψ)) := by
    have h := (eval_natPairAt_any hδω hV5 hV1 hV0 A E6 d (codeFormula ψ)
      (by simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)
      (by simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)).mp hnp1
    simpa only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  have hpd1 : pd1 = (⟨vnNat.{u} (Nat.pair d (codeFormula ψ)),
      vnNat_mem_delta hδω _⟩ : RankModel δ) := Subtype.ext hnp1'
  have hL : Eval rankMem (hasPairAt (varAt 3) (varAt 2) (liftBy 6 T))
      (hasPairAt_wellScoped hV3 hV2 hT6) A E6 ↔
      ZFSet.pair rpd.val re.val ∈ (EvalVar T hT A env).val := by
    rw [eval_hasPairAt_any (d := n + 6) (pd := varAt 3) (e := varAt 2)
      (T := liftBy 6 T)
      (hpd := varAt_wellScoped (d := n + 6) (k := 3) (by omega))
      (he := varAt_wellScoped (d := n + 6) (k := 2) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 6) hT) A E6]
    simp only [E6, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
  let pdψ : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair d (codeFormula ψ)), vnNat_mem_delta hδω _⟩
  have hN : Eval rankMem (hasPairAt (varAt 0) (varAt 2) (liftBy 6 T))
      (hasPairAt_wellScoped hV0 hV2 hT6) A E6 ↔
      ZFSet.pair pdψ.val re.val ∈ (EvalVar T hT A env).val := by
    rw [eval_hasPairAt_any (d := n + 6) (pd := varAt 0) (e := varAt 2)
      (T := liftBy 6 T)
      (hpd := varAt_wellScoped (d := n + 6) (k := 0) (by omega))
      (he := varAt_wellScoped (d := n + 6) (k := 2) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 6) hT) A E6]
    simp only [E6, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
    rw [hnp1']
  have ihψ := hIH hψ a e
  have hR : ZFSet.pair pdψ.val re.val ∈ (EvalVar T hT A env).val ↔
      Eval rankMem ψ hψ a e := by
    simpa only [pdψ, re] using ihψ
  constructor
  · intro hmem
    have hE : Eval rankMem (hasPairAt (varAt 3) (varAt 2) (liftBy 6 T))
        (hasPairAt_wellScoped hV3 hV2 hT6) A E6 :=
      hL.mpr (by simpa only [rpd, re] using hmem)
    have hn : ¬ Eval rankMem (hasPairAt (varAt 0) (varAt 2) (liftBy 6 T))
        (hasPairAt_wellScoped hV0 hV2 hT6) A E6 := hfw hE
    intro hEv
    exact hn (hN.mpr (hR.mpr hEv))
  · intro hnot
    have hn : ¬ Eval rankMem (hasPairAt (varAt 0) (varAt 2) (liftBy 6 T))
        (hasPairAt_wellScoped hV0 hV2 hT6) A E6 := by
      intro hE1
      exact hnot (hR.mp (hN.mp hE1))
    have hE : Eval rankMem (hasPairAt (varAt 3) (varAt 2) (liftBy 6 T))
        (hasPairAt_wellScoped hV3 hV2 hT6) A E6 := hbw hn
    exact hL.mp hE

/-! ## Semantic characterization of the conjunction clause -/

private theorem table_mem_conj {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTtab : Eval rankMem (isSatTableAt R_ws M T)
      (isSatTableAt_wellScoped hws hM hT) A env)
    {d : ℕ} {ψ χ : Formula} (hφ : WellScoped d (.c ψ χ) = true)
    (hIHψ : ∀ (h : WellScoped d ψ = true) (a : RankModel β) (e : Fin d → RankModel β),
      ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula ψ))) (envGraph d a e) ∈
        (EvalVar T hT A env).val ↔ Eval rankMem ψ h a e)
    (hIHχ : ∀ (h : WellScoped d χ = true) (a : RankModel β) (e : Fin d → RankModel β),
      ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula χ))) (envGraph d a e) ∈
        (EvalVar T hT A env).val ↔ Eval rankMem χ h a e)
    (a : RankModel β) (e : Fin d → RankModel β) :
    ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.c ψ χ)))) (envGraph d a e) ∈
        (EvalVar T hT A env).val ↔
      Eval rankMem (.c ψ χ) hφ a e := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  have hφ' := hφ
  simp only [WellScoped, Bool.and_eq_true] at hφ'
  have hψ : WellScoped d ψ = true := hφ'.1
  have hχ : WellScoped d χ = true := hφ'.2
  change ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.c ψ χ)))) (envGraph d a e) ∈
      (EvalVar T hT A env).val ↔ (Eval rankMem ψ hψ a e ∧ Eval rankMem χ hχ a e)
  simp only [isSatTableAt, Eval] at hTtab
  rcases hTtab with ⟨_, _, _, _, hConj, _⟩
  simp only [satClauseConjAt, allN, allF, impF, iffF, exN, Eval, not_exists,
    not_forall, not_not, not_and] at hConj
  let rd : RankModel δ := ⟨vnNat.{u} d, vnNat_mem_delta hδω d⟩
  let rc : RankModel δ :=
    ⟨vnNat.{u} (codeFormula (.c ψ χ)), vnNat_mem_delta hδω _⟩
  let rpd : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair d (codeFormula (.c ψ χ))), vnNat_mem_delta hδω _⟩
  let re : RankModel δ := ⟨envGraph d a e, envGraph_mem_delta hβ hδ3 a e⟩
  let rp : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair (codeFormula ψ) (codeFormula χ)), vnNat_mem_delta hδω _⟩
  let rc1 : RankModel δ := ⟨vnNat.{u} (codeFormula ψ), vnNat_mem_delta hδω _⟩
  let rc2 : RankModel δ := ⟨vnNat.{u} (codeFormula χ), vnNat_mem_delta hδω _⟩
  let E7 : Fin (n + 7) → RankModel δ :=
    pushEnv rc2 (pushEnv rc1 (pushEnv rp (pushEnv re (pushEnv rpd
      (pushEnv rc (pushEnv rd env))))))
  have hW6 : WellScopedVar (n + 7) (varAt 6) = true := varAt_wellScoped (by omega)
  have hW5 : WellScopedVar (n + 7) (varAt 5) = true := varAt_wellScoped (by omega)
  have hW4 : WellScopedVar (n + 7) (varAt 4) = true := varAt_wellScoped (by omega)
  have hW3 : WellScopedVar (n + 7) (varAt 3) = true := varAt_wellScoped (by omega)
  have hW2 : WellScopedVar (n + 7) (varAt 2) = true := varAt_wellScoped (by omega)
  have hW1 : WellScopedVar (n + 7) (varAt 1) = true := varAt_wellScoped (by omega)
  have hW0 : WellScopedVar (n + 7) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM7 : WellScopedVar (n + 7) (liftBy 7 M) = true :=
    liftBy_wellScoped (d := n) (n := 7) hM
  have hwsE : Eval rankMem (wsPairAt R_ws (varAt 6) (varAt 5) (varAt 4))
      (wsPairAt_wellScoped hws hW6 hW5 hW4) A E7 := by
    rw [eval_wsPairAt_iff hδω (hrep := hrep) hws
      (varAt_wellScoped (d := n + 7) (k := 6) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 5) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 4) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    refine ⟨d, codeFormula (.c ψ χ), rfl, rfl, rfl, ?_⟩
    rw [wellScopedCode_codeFormula]
    simp [hφ]
  have hEnvE : Eval rankMem (isEnvGraphAt (liftBy 7 M) (varAt 6) (varAt 3))
      (isEnvGraphAt_wellScoped hM7 hW6 hW3) A E7 := by
    rw [eval_isEnvGraphAt_any hβ hδ3
      (liftBy_wellScoped (d := n) (n := 7) hM)
      (varAt_wellScoped (d := n + 7) (k := 6) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 3) (by omega)) A E7 d
      (by simp only [E7, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
      using isEnvGraph_envGraph (β := β) a e
  have hfp : Eval rankMem (isFiniteOrdAt (varAt 2)) (isFiniteOrdAt_wellScoped hW2) A E7 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 7) (k := 2) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    refine ⟨Nat.pair (codeFormula ψ) (codeFormula χ), ?_⟩
    simp only [rp]
  have hfc1 : Eval rankMem (isFiniteOrdAt (varAt 1)) (isFiniteOrdAt_wellScoped hW1) A E7 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 7) (k := 1) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    exact ⟨codeFormula ψ, rfl⟩
  have hfc2 : Eval rankMem (isFiniteOrdAt (varAt 0)) (isFiniteOrdAt_wellScoped hW0) A E7 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 7) (k := 0) (by omega)) A E7]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_zero']
    exact ⟨codeFormula χ, rfl⟩
  have htag : Eval rankMem (tagConstAt 3 (varAt 2) (varAt 5))
      (tagConstAt_wellScoped hW2 hW5) A E7 := by
    rw [eval_tagConstAt_any hδω
      (varAt_wellScoped (d := n + 7) (k := 2) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 5) (by omega)) A E7
      (Nat.pair (codeFormula ψ) (codeFormula χ))
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    change vnNat.{u} (codeFormula (.c ψ χ)) =
      vnNat.{u} (Nat.pair 3 (Nat.pair (codeFormula ψ) (codeFormula χ)) + 1)
    simp [codeFormula, tagPair, Nat.add_comm]
  have hnp : Eval rankMem (natPairAt (varAt 1) (varAt 0) (varAt 2))
      (natPairAt_relWellScoped2 hW1 hW0 hW2) A E7 := by
    rw [eval_natPairAt_any hδω
      (varAt_wellScoped (d := n + 7) (k := 1) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 0) (by omega))
      (varAt_wellScoped (d := n + 7) (k := 2) (by omega)) A E7
      (codeFormula ψ) (codeFormula χ)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_zero']; rfl)]
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    simp only [rp]
  have hinst := hConj rd rc rpd re rp rc1 rc2 hwsE hEnvE hfp hfc1 hfc2 htag hnp
  rcases hinst with ⟨pd1, pd2, hnp1, hnp2, hfw, hbw⟩
  let E9 : Fin (n + 9) → RankModel δ :=
    pushEnv pd2 (pushEnv pd1 E7)
  have hX8 : WellScopedVar (n + 9) (varAt 8) = true := varAt_wellScoped (by omega)
  have hX6 : WellScopedVar (n + 9) (varAt 6) = true := varAt_wellScoped (by omega)
  have hX5 : WellScopedVar (n + 9) (varAt 5) = true := varAt_wellScoped (by omega)
  have hX3 : WellScopedVar (n + 9) (varAt 3) = true := varAt_wellScoped (by omega)
  have hX2 : WellScopedVar (n + 9) (varAt 2) = true := varAt_wellScoped (by omega)
  have hX1 : WellScopedVar (n + 9) (varAt 1) = true := varAt_wellScoped (by omega)
  have hX0 : WellScopedVar (n + 9) (varAt 0) = true := varAt_wellScoped (by omega)
  have hT9 : WellScopedVar (n + 9) (liftBy 9 T) = true :=
    liftBy_wellScoped (d := n) (n := 9) hT
  have hnp1' : pd1.val = vnNat.{u} (Nat.pair d (codeFormula ψ)) := by
    have h := (eval_natPairAt_any hδω hX8 hX3 hX1 A E9 d (codeFormula ψ)
      (by simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)
      (by simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; rfl)).mp hnp1
    simpa only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  have hnp2' : pd2.val = vnNat.{u} (Nat.pair d (codeFormula χ)) := by
    have h := (eval_natPairAt_any hδω hX8 hX2 hX0 A E9 d (codeFormula χ)
      (by simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)
      (by simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; rfl)).mp hnp2
    simpa only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  let pdψ : RankModel δ := ⟨vnNat.{u} (Nat.pair d (codeFormula ψ)), vnNat_mem_delta hδω _⟩
  let pdχ : RankModel δ := ⟨vnNat.{u} (Nat.pair d (codeFormula χ)), vnNat_mem_delta hδω _⟩
  have hL : Eval rankMem (hasPairAt (varAt 6) (varAt 5) (liftBy 9 T))
      (hasPairAt_wellScoped hX6 hX5 hT9) A E9 ↔
      ZFSet.pair rpd.val re.val ∈ (EvalVar T hT A env).val := by
    rw [eval_hasPairAt_any (d := n + 9) (pd := varAt 6) (e := varAt 5)
      (T := liftBy 9 T)
      (hpd := varAt_wellScoped (d := n + 9) (k := 6) (by omega))
      (he := varAt_wellScoped (d := n + 9) (k := 5) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 9) hT) A E9]
    simp only [E9, E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
  have hL1 : Eval rankMem (hasPairAt (varAt 1) (varAt 5) (liftBy 9 T))
      (hasPairAt_wellScoped hX1 hX5 hT9) A E9 ↔
      ZFSet.pair pdψ.val re.val ∈ (EvalVar T hT A env).val := by
    rw [eval_hasPairAt_any (d := n + 9) (pd := varAt 1) (e := varAt 5)
      (T := liftBy 9 T)
      (hpd := varAt_wellScoped (d := n + 9) (k := 1) (by omega))
      (he := varAt_wellScoped (d := n + 9) (k := 5) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 9) hT) A E9]
    simp only [E9, E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
    rw [hnp1']
  have hL2 : Eval rankMem (hasPairAt (varAt 0) (varAt 5) (liftBy 9 T))
      (hasPairAt_wellScoped hX0 hX5 hT9) A E9 ↔
      ZFSet.pair pdχ.val re.val ∈ (EvalVar T hT A env).val := by
    rw [eval_hasPairAt_any (d := n + 9) (pd := varAt 0) (e := varAt 5)
      (T := liftBy 9 T)
      (hpd := varAt_wellScoped (d := n + 9) (k := 0) (by omega))
      (he := varAt_wellScoped (d := n + 9) (k := 5) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 9) hT) A E9]
    simp only [E9, E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
    rw [hnp2']
  have hR1 : ZFSet.pair pdψ.val re.val ∈ (EvalVar T hT A env).val ↔
      Eval rankMem ψ hψ a e := by
    simpa only [pdψ, re] using hIHψ hψ a e
  have hR2 : ZFSet.pair pdχ.val re.val ∈ (EvalVar T hT A env).val ↔
      Eval rankMem χ hχ a e := by
    simpa only [pdχ, re] using hIHχ hχ a e
  constructor
  · intro hmem
    have hE : Eval rankMem (hasPairAt (varAt 6) (varAt 5) (liftBy 9 T))
        (hasPairAt_wellScoped hX6 hX5 hT9) A E9 :=
      hL.mpr (by simpa only [rpd, re] using hmem)
    have hpair := hfw hE
    exact ⟨hR1.mp (hL1.mp hpair.1), hR2.mp (hL2.mp hpair.2)⟩
  · rintro ⟨hψE, hχE⟩
    have hE1 : Eval rankMem (hasPairAt (varAt 1) (varAt 5) (liftBy 9 T))
        (hasPairAt_wellScoped hX1 hX5 hT9) A E9 := hL1.mpr (hR1.mpr hψE)
    have hE2 : Eval rankMem (hasPairAt (varAt 0) (varAt 5) (liftBy 9 T))
        (hasPairAt_wellScoped hX0 hX5 hT9) A E9 := hL2.mpr (hR2.mpr hχE)
    have hE : Eval rankMem (hasPairAt (varAt 6) (varAt 5) (liftBy 9 T))
        (hasPairAt_wellScoped hX6 hX5 hT9) A E9 := hbw ⟨hE1, hE2⟩
    exact hL.mp hE

/-! ## Semantic characterization of the existential clause -/

private theorem table_mem_quant_fwd {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTtab : Eval rankMem (isSatTableAt R_ws M T)
      (isSatTableAt_wellScoped hws hM hT) A env)
    {d : ℕ} {ψ : Formula} (hφ : WellScoped d (.q ψ) = true)
    (hIH : ∀ (hψ : WellScoped (d + 1) ψ = true) (a : RankModel β)
        (e : Fin (d + 1) → RankModel β),
      ZFSet.pair (vnNat.{u} (Nat.pair (d + 1) (codeFormula ψ))) (envGraph (d + 1) a e) ∈
        (EvalVar T hT A env).val ↔ Eval rankMem ψ hψ a e)
    (a : RankModel β) (e : Fin d → RankModel β) :
    ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.q ψ)))) (envGraph d a e) ∈
        (EvalVar T hT A env).val →
      Eval rankMem (.q ψ) hφ a e := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  have hψ : WellScoped (d + 1) ψ = true := by simpa [WellScoped] using hφ
  change ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.q ψ)))) (envGraph d a e) ∈
      (EvalVar T hT A env).val →
    ∃ y : RankModel β, Eval rankMem ψ hψ a (pushEnv y e)
  simp only [isSatTableAt, Eval] at hTtab; rcases hTtab with ⟨_, _, _, _, _, hQuant⟩
  simp only [satClauseQuantAt, allN, allF, impF, iffF, exN, Eval, not_exists,
    not_forall, not_not, not_and] at hQuant
  let rd : RankModel δ := ⟨vnNat.{u} d, vnNat_mem_delta hδω d⟩
  let rc : RankModel δ :=
    ⟨vnNat.{u} (codeFormula (.q ψ)), vnNat_mem_delta hδω _⟩
  let rpd : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair d (codeFormula (.q ψ))), vnNat_mem_delta hδω _⟩
  let re : RankModel δ := ⟨envGraph d a e, envGraph_mem_delta hβ hδ3 a e⟩
  let rc1 : RankModel δ := ⟨vnNat.{u} (codeFormula ψ), vnNat_mem_delta hδω _⟩
  let rd1 : RankModel δ := ⟨vnNat.{u} (d + 1), vnNat_mem_delta hδω _⟩
  let E6 : Fin (n + 6) → RankModel δ :=
    pushEnv rd1 (pushEnv rc1 (pushEnv re (pushEnv rpd (pushEnv rc (pushEnv rd env)))))
  have hW5 : WellScopedVar (n + 6) (varAt 5) = true := varAt_wellScoped (by omega)
  have hW4 : WellScopedVar (n + 6) (varAt 4) = true := varAt_wellScoped (by omega)
  have hW3 : WellScopedVar (n + 6) (varAt 3) = true := varAt_wellScoped (by omega)
  have hW2 : WellScopedVar (n + 6) (varAt 2) = true := varAt_wellScoped (by omega)
  have hW1 : WellScopedVar (n + 6) (varAt 1) = true := varAt_wellScoped (by omega)
  have hW0 : WellScopedVar (n + 6) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM6 : WellScopedVar (n + 6) (liftBy 6 M) = true :=
    liftBy_wellScoped (d := n) (n := 6) hM
  let hT7 : WellScopedVar (n + 7) (liftBy 7 T) = true :=
    liftBy_wellScoped (d := n) (n := 7) hT
  let hT9 : WellScopedVar (n + 9) (liftBy 9 T) = true :=
    liftBy_wellScoped (d := n) (n := 9) hT
  let hM9 : WellScopedVar (n + 9) (liftBy 9 M) = true :=
    liftBy_wellScoped (d := n) (n := 9) hM
  have hwsE : Eval rankMem (wsPairAt R_ws (varAt 5) (varAt 4) (varAt 3))
      (wsPairAt_wellScoped hws hW5 hW4 hW3) A E6 := by
    rw [eval_wsPairAt_iff hδω (hrep := hrep) hws
      (varAt_wellScoped (d := n + 6) (k := 5) (by omega))
      (varAt_wellScoped (d := n + 6) (k := 4) (by omega))
      (varAt_wellScoped (d := n + 6) (k := 3) (by omega)) A E6]
    simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    refine ⟨d, codeFormula (.q ψ), rfl, rfl, rfl, ?_⟩
    rw [wellScopedCode_codeFormula]
    simp [hφ]
  have hEnvE : Eval rankMem (isEnvGraphAt (liftBy 6 M) (varAt 5) (varAt 2))
      (isEnvGraphAt_wellScoped hM6 hW5 hW2) A E6 := by
    rw [eval_isEnvGraphAt_any hβ hδ3
      (liftBy_wellScoped (d := n) (n := 6) hM)
      (varAt_wellScoped (d := n + 6) (k := 5) (by omega))
      (varAt_wellScoped (d := n + 6) (k := 2) (by omega)) A E6 d
      (by simp only [E6, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simpa only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
      using isEnvGraph_envGraph (β := β) a e
  have hfc1 : Eval rankMem (isFiniteOrdAt (varAt 1)) (isFiniteOrdAt_wellScoped hW1) A E6 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 6) (k := 1) (by omega)) A E6]
    simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    exact ⟨codeFormula ψ, rfl⟩
  have htag : Eval rankMem (tagConstAt 4 (varAt 1) (varAt 4))
      (tagConstAt_wellScoped hW1 hW4) A E6 := by
    rw [eval_tagConstAt_any hδω
      (varAt_wellScoped (d := n + 6) (k := 1) (by omega))
      (varAt_wellScoped (d := n + 6) (k := 4) (by omega)) A E6
      (codeFormula ψ)
      (by simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    change vnNat.{u} (codeFormula (.q ψ)) =
      vnNat.{u} (Nat.pair 4 (codeFormula ψ) + 1)
    simp [codeFormula, tagPair, Nat.add_comm]
  have hsucc : Eval rankMem (succAt (varAt 5) (varAt 0))
      (succAt_wellScoped hW5 hW0) A E6 := by
    rw [eval_succAt_any rankMem hW5 hW0 A E6]
    simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; intro z
    change z.val ∈ vnNat.{u} (d + 1) ↔
      z.val ∈ vnNat.{u} d ∨
        z = (⟨vnNat.{u} d, vnNat_mem_delta hδω d⟩ : RankModel δ)
    rw [vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton]; constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Subtype.ext h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (congrArg Subtype.val h)
  have hinst := hQuant rd rc rpd re rc1 rd1 hwsE hEnvE hfc1 htag hsucc
  rcases hinst with ⟨pd1, hnp1, hfw, _hbw⟩
  let E7 : Fin (n + 7) → RankModel δ :=
    pushEnv pd1 (pushEnv rd1 (pushEnv rc1 (pushEnv re (pushEnv rpd
      (pushEnv rc (pushEnv rd env))))))
  have hX7_1 : WellScopedVar (n + 7) (varAt 1) = true := varAt_wellScoped (by omega)
  have hX7_2 : WellScopedVar (n + 7) (varAt 2) = true := varAt_wellScoped (by omega)
  have hX7_0 : WellScopedVar (n + 7) (varAt 0) = true := varAt_wellScoped (by omega)
  have hX7_4 : WellScopedVar (n + 7) (varAt 4) = true := varAt_wellScoped (by omega)
  have hX7_3 : WellScopedVar (n + 7) (varAt 3) = true := varAt_wellScoped (by omega)
  let pdψ : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair (d + 1) (codeFormula ψ)), vnNat_mem_delta hδω _⟩
  have hnp1' : pd1.val = vnNat.{u} (Nat.pair (d + 1) (codeFormula ψ)) := by
    have h := (eval_natPairAt_any hδω hX7_1 hX7_2 hX7_0 A E7 (d + 1) (codeFormula ψ)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)).mp hnp1
    simpa only [E7, E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  let E9 : RankModel δ → RankModel δ → Fin (n + 9) → RankModel δ :=
    fun y e' => pushEnv e' (pushEnv y E7)
  have hyM_iff : ∀ (y e' : RankModel δ),
      rankMem
          (EvalVar (varAt 1) (varAt_wellScoped (d := n + 9) (k := 1) (by omega)) A (E9 y e'))
          (EvalVar (liftBy 9 M) (liftBy_wellScoped (d := n) (n := 9) hM) A (E9 y e')) ↔
        y.val ∈ (EvalVar M hM A env).val := by
    intro y e'
    simp only [E9, E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero', rankMem]
  have hPush_iff : ∀ (y e' : RankModel δ),
      Eval rankMem (isPushEnvAt (liftBy 9 M) (varAt 8) (varAt 5) (varAt 1) (varAt 0))
          (isPushEnvAt_wellScoped (liftBy_wellScoped (d := n) (n := 9) hM)
            (varAt_wellScoped (d := n + 9) (k := 8) (by omega))
            (varAt_wellScoped (d := n + 9) (k := 5) (by omega))
            (varAt_wellScoped (d := n + 9) (k := 1) (by omega))
            (varAt_wellScoped (d := n + 9) (k := 0) (by omega))) A (E9 y e') ↔
        IsPushEnv (ZFSet.vonNeumann β) d re.val y.val e'.val := by
    intro y e'
    rw [eval_isPushEnvAt_any hβ hδ3
      (liftBy_wellScoped (d := n) (n := 9) hM)
      (varAt_wellScoped (d := n + 9) (k := 8) (by omega))
      (varAt_wellScoped (d := n + 9) (k := 5) (by omega))
      (varAt_wellScoped (d := n + 9) (k := 1) (by omega))
      (varAt_wellScoped (d := n + 9) (k := 0) (by omega)) A (E9 y e') d
      (by simp only [E9, E7, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
  have hPairN_iff : ∀ (y e' : RankModel δ),
      Eval rankMem (hasPairAt (varAt 2) (varAt 0) (liftBy 9 T))
          (hasPairAt_wellScoped
            (varAt_wellScoped (d := n + 9) (k := 2) (by omega))
            (varAt_wellScoped (d := n + 9) (k := 0) (by omega))
            (liftBy_wellScoped (d := n) (n := 9) hT)) A (E9 y e') ↔
        ZFSet.pair pd1.val e'.val ∈ (EvalVar T hT A env).val := by
    intro y e'
    rw [eval_hasPairAt_any (d := n + 9) (pd := varAt 2) (e := varAt 0)
      (T := liftBy 9 T)
      (hpd := varAt_wellScoped (d := n + 9) (k := 2) (by omega))
      (he := varAt_wellScoped (d := n + 9) (k := 0) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 9) hT) A (E9 y e')]
    simp only [E9, E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
  have hL : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
      (hasPairAt_wellScoped hX7_4 hX7_3 hT7) A E7 ↔
      ZFSet.pair rpd.val re.val ∈ (EvalVar T hT A env).val := by
    rw [eval_hasPairAt_any (d := n + 7) (pd := varAt 4) (e := varAt 3)
      (T := liftBy 7 T)
      (hpd := varAt_wellScoped (d := n + 7) (k := 4) (by omega))
      (he := varAt_wellScoped (d := n + 7) (k := 3) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 7) hT) A E7]
    simp only [E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
  · intro hmem
    have hE : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
        (hasPairAt_wellScoped hX7_4 hX7_3 hT7) A E7 :=
      hL.mpr (by simpa only [rpd, re] using hmem)
    rcases hfw hE with ⟨y, e', hyM, hpushE, hpairE⟩
    have hyMval : y.val ∈ (EvalVar M hM A env).val := (hyM_iff y e').mp hyM
    have hyV : y.val ∈ ZFSet.vonNeumann β := by
      rw [hMβ] at hyMval
      exact hyMval
    let yβ : RankModel β := ⟨y.val, hyV⟩
    have hpush : IsPushEnv (ZFSet.vonNeumann β) d re.val y.val e'.val :=
      (hPush_iff y e').mp hpushE
    have hpush' : IsPushEnv (ZFSet.vonNeumann β) d (envGraph d a e) y.val e'.val := by
      simpa only [re] using hpush
    rcases (isPushEnv_envGraph_iff hβ hyV).mp hpush' with ⟨a', env', heq, he'eq⟩
    have hre : envGraph d a e = envGraph d a' env' := by simpa only [re] using heq
    rcases envGraph_injective hre with ⟨rfl, rfl⟩
    have hpairT : ZFSet.pair (vnNat.{u} (Nat.pair (d + 1) (codeFormula ψ)))
        (envGraph (d + 1) a (pushEnv yβ e)) ∈ (EvalVar T hT A env).val := by
      have h := (hPairN_iff y e').mp hpairE
      simpa only [hnp1', he'eq, yβ] using h
    refine ⟨yβ, ?_⟩
    exact (hIH hψ a (pushEnv yβ e)).mp hpairT

private theorem table_mem_quant_rev {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTtab : Eval rankMem (isSatTableAt R_ws M T)
      (isSatTableAt_wellScoped hws hM hT) A env)
    {d : ℕ} {ψ : Formula} (hφ : WellScoped d (.q ψ) = true)
    (hIH : ∀ (hψ : WellScoped (d + 1) ψ = true) (a : RankModel β)
        (e : Fin (d + 1) → RankModel β),
      ZFSet.pair (vnNat.{u} (Nat.pair (d + 1) (codeFormula ψ))) (envGraph (d + 1) a e) ∈
        (EvalVar T hT A env).val ↔ Eval rankMem ψ hψ a e)
    (a : RankModel β) (e : Fin d → RankModel β) :
    Eval rankMem (.q ψ) hφ a e →
      ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.q ψ)))) (envGraph d a e) ∈
        (EvalVar T hT A env).val := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  have hψ : WellScoped (d + 1) ψ = true := by simpa [WellScoped] using hφ
  change (∃ y : RankModel β, Eval rankMem ψ hψ a (pushEnv y e)) →
    ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.q ψ)))) (envGraph d a e) ∈
      (EvalVar T hT A env).val
  simp only [isSatTableAt, Eval] at hTtab; rcases hTtab with ⟨_, _, _, _, _, hQuant⟩
  simp only [satClauseQuantAt, allN, allF, impF, iffF, exN, Eval, not_exists,
    not_forall, not_not, not_and] at hQuant
  let rd : RankModel δ := ⟨vnNat.{u} d, vnNat_mem_delta hδω d⟩; let rc : RankModel δ :=
    ⟨vnNat.{u} (codeFormula (.q ψ)), vnNat_mem_delta hδω _⟩
  let rpd : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair d (codeFormula (.q ψ))), vnNat_mem_delta hδω _⟩
  let re : RankModel δ := ⟨envGraph d a e, envGraph_mem_delta hβ hδ3 a e⟩
  let rc1 : RankModel δ := ⟨vnNat.{u} (codeFormula ψ), vnNat_mem_delta hδω _⟩
  let rd1 : RankModel δ := ⟨vnNat.{u} (d + 1), vnNat_mem_delta hδω _⟩
  let E6 : Fin (n + 6) → RankModel δ :=
    pushEnv rd1 (pushEnv rc1 (pushEnv re (pushEnv rpd (pushEnv rc (pushEnv rd env)))))
  have hW5 : WellScopedVar (n + 6) (varAt 5) = true := varAt_wellScoped (by omega)
  have hW4 : WellScopedVar (n + 6) (varAt 4) = true := varAt_wellScoped (by omega)
  have hW3 : WellScopedVar (n + 6) (varAt 3) = true := varAt_wellScoped (by omega)
  have hW2 : WellScopedVar (n + 6) (varAt 2) = true := varAt_wellScoped (by omega)
  have hW1 : WellScopedVar (n + 6) (varAt 1) = true := varAt_wellScoped (by omega)
  have hW0 : WellScopedVar (n + 6) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM6 : WellScopedVar (n + 6) (liftBy 6 M) = true :=
    liftBy_wellScoped (d := n) (n := 6) hM
  let hT7 : WellScopedVar (n + 7) (liftBy 7 T) = true :=
    liftBy_wellScoped (d := n) (n := 7) hT
  let hT9 : WellScopedVar (n + 9) (liftBy 9 T) = true :=
    liftBy_wellScoped (d := n) (n := 9) hT
  let hM9 : WellScopedVar (n + 9) (liftBy 9 M) = true :=
    liftBy_wellScoped (d := n) (n := 9) hM
  have hwsE : Eval rankMem (wsPairAt R_ws (varAt 5) (varAt 4) (varAt 3))
      (wsPairAt_wellScoped hws hW5 hW4 hW3) A E6 := by
    rw [eval_wsPairAt_iff hδω (hrep := hrep) hws
      (varAt_wellScoped (d := n + 6) (k := 5) (by omega))
      (varAt_wellScoped (d := n + 6) (k := 4) (by omega))
      (varAt_wellScoped (d := n + 6) (k := 3) (by omega)) A E6]
    simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    refine ⟨d, codeFormula (.q ψ), rfl, rfl, rfl, ?_⟩; rw [wellScopedCode_codeFormula]
    simp [hφ]
  have hEnvE : Eval rankMem (isEnvGraphAt (liftBy 6 M) (varAt 5) (varAt 2))
      (isEnvGraphAt_wellScoped hM6 hW5 hW2) A E6 := by
    rw [eval_isEnvGraphAt_any hβ hδ3
      (liftBy_wellScoped (d := n) (n := 6) hM)
      (varAt_wellScoped (d := n + 6) (k := 5) (by omega))
      (varAt_wellScoped (d := n + 6) (k := 2) (by omega)) A E6 d
      (by simp only [E6, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simpa only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
      using isEnvGraph_envGraph (β := β) a e
  have hfc1 : Eval rankMem (isFiniteOrdAt (varAt 1)) (isFiniteOrdAt_wellScoped hW1) A E6 := by
    rw [eval_isFiniteOrdAt_any (varAt_wellScoped (d := n + 6) (k := 1) (by omega)) A E6]
    simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    exact ⟨codeFormula ψ, rfl⟩
  have htag : Eval rankMem (tagConstAt 4 (varAt 1) (varAt 4))
      (tagConstAt_wellScoped hW1 hW4) A E6 := by
    rw [eval_tagConstAt_any hδω
      (varAt_wellScoped (d := n + 6) (k := 1) (by omega))
      (varAt_wellScoped (d := n + 6) (k := 4) (by omega)) A E6
      (codeFormula ψ)
      (by simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    change vnNat.{u} (codeFormula (.q ψ)) =
      vnNat.{u} (Nat.pair 4 (codeFormula ψ) + 1)
    simp [codeFormula, tagPair, Nat.add_comm]
  have hsucc : Eval rankMem (succAt (varAt 5) (varAt 0))
      (succAt_wellScoped hW5 hW0) A E6 := by
    rw [eval_succAt_any rankMem hW5 hW0 A E6]
    simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; intro z
    change z.val ∈ vnNat.{u} (d + 1) ↔
      z.val ∈ vnNat.{u} d ∨
        z = (⟨vnNat.{u} d, vnNat_mem_delta hδω d⟩ : RankModel δ)
    rw [vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton]; constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Subtype.ext h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (congrArg Subtype.val h)
  have hinst := hQuant rd rc rpd re rc1 rd1 hwsE hEnvE hfc1 htag hsucc
  rcases hinst with ⟨pd1, hnp1, _hfw, hbw⟩
  let E7 : Fin (n + 7) → RankModel δ :=
    pushEnv pd1 (pushEnv rd1 (pushEnv rc1 (pushEnv re (pushEnv rpd
      (pushEnv rc (pushEnv rd env))))))
  have hX7_1 : WellScopedVar (n + 7) (varAt 1) = true := varAt_wellScoped (by omega)
  have hX7_2 : WellScopedVar (n + 7) (varAt 2) = true := varAt_wellScoped (by omega)
  have hX7_0 : WellScopedVar (n + 7) (varAt 0) = true := varAt_wellScoped (by omega)
  have hX7_4 : WellScopedVar (n + 7) (varAt 4) = true := varAt_wellScoped (by omega)
  have hX7_3 : WellScopedVar (n + 7) (varAt 3) = true := varAt_wellScoped (by omega)
  let pdψ : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair (d + 1) (codeFormula ψ)), vnNat_mem_delta hδω _⟩
  have hnp1' : pd1.val = vnNat.{u} (Nat.pair (d + 1) (codeFormula ψ)) := by
    have h := (eval_natPairAt_any hδω hX7_1 hX7_2 hX7_0 A E7 (d + 1) (codeFormula ψ)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)).mp hnp1
    simpa only [E7, E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  let E9 : RankModel δ → RankModel δ → Fin (n + 9) → RankModel δ :=
    fun y e' => pushEnv e' (pushEnv y E7)
  have hyM_iff : ∀ (y e' : RankModel δ),
      rankMem
          (EvalVar (varAt 1) (varAt_wellScoped (d := n + 9) (k := 1) (by omega)) A (E9 y e'))
          (EvalVar (liftBy 9 M) (liftBy_wellScoped (d := n) (n := 9) hM) A (E9 y e')) ↔
        y.val ∈ (EvalVar M hM A env).val := by
    intro y e'; simp only [E9, E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero', rankMem]
  have hPush_iff : ∀ (y e' : RankModel δ),
      Eval rankMem (isPushEnvAt (liftBy 9 M) (varAt 8) (varAt 5) (varAt 1) (varAt 0))
          (isPushEnvAt_wellScoped (liftBy_wellScoped (d := n) (n := 9) hM)
            (varAt_wellScoped (d := n + 9) (k := 8) (by omega))
            (varAt_wellScoped (d := n + 9) (k := 5) (by omega))
            (varAt_wellScoped (d := n + 9) (k := 1) (by omega))
            (varAt_wellScoped (d := n + 9) (k := 0) (by omega))) A (E9 y e') ↔
        IsPushEnv (ZFSet.vonNeumann β) d re.val y.val e'.val := by
    intro y e'; rw [eval_isPushEnvAt_any hβ hδ3
      (liftBy_wellScoped (d := n) (n := 9) hM)
      (varAt_wellScoped (d := n + 9) (k := 8) (by omega))
      (varAt_wellScoped (d := n + 9) (k := 5) (by omega))
      (varAt_wellScoped (d := n + 9) (k := 1) (by omega))
      (varAt_wellScoped (d := n + 9) (k := 0) (by omega)) A (E9 y e') d
      (by simp only [E9, E7, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)]
    simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
  have hPairN_iff : ∀ (y e' : RankModel δ),
      Eval rankMem (hasPairAt (varAt 2) (varAt 0) (liftBy 9 T))
          (hasPairAt_wellScoped
            (varAt_wellScoped (d := n + 9) (k := 2) (by omega))
            (varAt_wellScoped (d := n + 9) (k := 0) (by omega))
            (liftBy_wellScoped (d := n) (n := 9) hT)) A (E9 y e') ↔
        ZFSet.pair pd1.val e'.val ∈ (EvalVar T hT A env).val := by
    intro y e'; rw [eval_hasPairAt_any (d := n + 9) (pd := varAt 2) (e := varAt 0)
      (T := liftBy 9 T)
      (hpd := varAt_wellScoped (d := n + 9) (k := 2) (by omega))
      (he := varAt_wellScoped (d := n + 9) (k := 0) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 9) hT) A (E9 y e')]
    simp only [E9, E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
  have hL : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
      (hasPairAt_wellScoped hX7_4 hX7_3 hT7) A E7 ↔
      ZFSet.pair rpd.val re.val ∈ (EvalVar T hT A env).val := by
    rw [eval_hasPairAt_any (d := n + 7) (pd := varAt 4) (e := varAt 3)
      (T := liftBy 7 T)
      (hpd := varAt_wellScoped (d := n + 7) (k := 4) (by omega))
      (he := varAt_wellScoped (d := n + 7) (k := 3) (by omega))
      (hT := liftBy_wellScoped (d := n) (n := 7) hT) A E7]
    simp only [E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero']
  have hβδ : β ≤ δ := le_trans (le_self_add (a := β) (b := (3 : Ordinal.{u}))) hδ3
  · rintro ⟨y, hEval⟩
    let yδ : RankModel δ :=
      ⟨y.val, (ZFSet.vonNeumann_subset_of_le hβδ) y.property⟩
    let e'δ : RankModel δ :=
      ⟨envGraph (d + 1) a (pushEnv y e), envGraph_mem_delta hβ hδ3 a (pushEnv y e)⟩
    have hpairT : ZFSet.pair (vnNat.{u} (Nat.pair (d + 1) (codeFormula ψ)))
        (envGraph (d + 1) a (pushEnv y e)) ∈ (EvalVar T hT A env).val :=
      (hIH hψ a (pushEnv y e)).mpr hEval
    have hpairE : Eval rankMem (hasPairAt (varAt 2) (varAt 0) (liftBy 9 T))
        (hasPairAt_wellScoped
          (varAt_wellScoped (d := n + 9) (k := 2) (by omega))
          (varAt_wellScoped (d := n + 9) (k := 0) (by omega))
          (liftBy_wellScoped (d := n) (n := 9) hT)) A (E9 yδ e'δ) := by
      apply (hPairN_iff yδ e'δ).mpr; simpa only [hnp1', e'δ] using hpairT
    have hyM : rankMem
        (EvalVar (varAt 1) (varAt_wellScoped (d := n + 9) (k := 1) (by omega)) A (E9 yδ e'δ))
        (EvalVar (liftBy 9 M) (liftBy_wellScoped (d := n) (n := 9) hM) A (E9 yδ e'δ)) := by
      apply (hyM_iff yδ e'δ).mpr; rw [hMβ]
      simpa only [yδ] using y.property
    have hpushE : Eval rankMem (isPushEnvAt (liftBy 9 M) (varAt 8) (varAt 5) (varAt 1) (varAt 0))
        (isPushEnvAt_wellScoped (liftBy_wellScoped (d := n) (n := 9) hM)
          (varAt_wellScoped (d := n + 9) (k := 8) (by omega))
          (varAt_wellScoped (d := n + 9) (k := 5) (by omega))
          (varAt_wellScoped (d := n + 9) (k := 1) (by omega))
          (varAt_wellScoped (d := n + 9) (k := 0) (by omega))) A (E9 yδ e'δ) := by
      apply (hPush_iff yδ e'δ).mpr; simpa only [re, yδ, e'δ] using isPushEnv_envGraph (β := β) a e y
    have hE : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
        (hasPairAt_wellScoped hX7_4 hX7_3 hT7) A E7 :=
      hbw ⟨yδ, e'δ, hyM, hpushE, hpairE⟩
    exact hL.mp hE


private theorem table_mem_quant {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTtab : Eval rankMem (isSatTableAt R_ws M T)
      (isSatTableAt_wellScoped hws hM hT) A env)
    {d : ℕ} {ψ : Formula} (hφ : WellScoped d (.q ψ) = true)
    (hIH : ∀ (hψ : WellScoped (d + 1) ψ = true) (a : RankModel β)
        (e : Fin (d + 1) → RankModel β),
      ZFSet.pair (vnNat.{u} (Nat.pair (d + 1) (codeFormula ψ))) (envGraph (d + 1) a e) ∈
        (EvalVar T hT A env).val ↔ Eval rankMem ψ hψ a e)
    (a : RankModel β) (e : Fin d → RankModel β) :
    ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula (.q ψ)))) (envGraph d a e) ∈
        (EvalVar T hT A env).val ↔
      Eval rankMem (.q ψ) hφ a e := by
  constructor
  · intro hmem
    exact table_mem_quant_fwd hβ hδ hws hrep hM hT A env hMβ hTtab hφ hIH a e hmem
  · intro hE
    exact table_mem_quant_rev hβ hδ hws hrep hM hT A env hMβ hTtab hφ hIH a e hE

/-- **Step A.** Any table satisfying the closure clauses at height `β` records
exactly the true pairs for the external rank-model semantics. -/
theorem eval_isSatTableAt_mem_iff {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTtab : Eval rankMem (isSatTableAt R_ws M T)
      (isSatTableAt_wellScoped hws hM hT) A env) :
    ∀ {φ : Formula} {d : ℕ} (hφ : WellScoped d φ = true)
      (a : RankModel β) (e : Fin d → RankModel β),
      ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula φ))) (envGraph d a e) ∈
          (EvalVar T hT A env).val ↔
        Eval rankMem φ hφ a e := by
  intro φ
  induction φ with
  | e u v =>
      intro d hφ a e
      exact table_mem_eq hβ hδ hws hrep hM hT A env hMβ hTtab hφ a e
  | m u v =>
      intro d hφ a e
      exact table_mem_mem hβ hδ hws hrep hM hT A env hMβ hTtab hφ a e
  | n ψ ih =>
      intro d hφ a e
      exact table_mem_neg hβ hδ hws hrep hM hT A env hMβ hTtab hφ
        (fun hψ a e => ih hψ a e) a e
  | c ψ χ ihψ ihχ =>
      intro d hφ a e
      exact table_mem_conj hβ hδ hws hrep hM hT A env hMβ hTtab hφ
        (fun h a e => ihψ h a e) (fun h a e => ihχ h a e) a e
  | q ψ ih =>
      intro d hφ a e
      exact table_mem_quant hβ hδ hws hrep hM hT A env hMβ hTtab hφ
        (fun hψ a e => ih hψ a e) a e

/-- **Step B.** A table satisfying the closure clauses is the truth set. -/
theorem eval_isSatTableAt_unique {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTtab : Eval rankMem (isSatTableAt R_ws M T)
      (isSatTableAt_wellScoped hws hM hT) A env) :
    (EvalVar T hT A env).val = truthSet β hβ := by
  classical
  have hTtab0 := hTtab
  apply ZFSet.ext
  intro p
  constructor
  · intro hp
    have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
    have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
    have hparts := hTtab
    simp only [isSatTableAt, Eval] at hparts
    rcases hparts with ⟨hdom, _, _, _, _, _⟩
    simp only [satDomainCleanAt, allF, impF, exN, Eval, not_exists, not_forall,
      not_not, not_and] at hdom
    let pr : RankModel δ :=
      ⟨p, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        (EvalVar T hT A env).property hp⟩
    have hp' : rankMem (EvalVar (.b .z) (var_zero_ws n) A (pushEnv pr env))
        (EvalVar (liftVar T) (liftVar_wellScoped hT) A (pushEnv pr env)) := by
      simp only [rankMem, evalVar_bound_zero', liftVar_eval_lower]
      exact hp
    obtain ⟨dv, cv, pdv, ev, hwsE, hEnvE, hkE⟩ := hdom pr hp'
    let E5 : Fin (n + 5) → RankModel δ :=
      pushEnv ev (pushEnv pdv (pushEnv cv (pushEnv dv (pushEnv pr env))))
    have hwsChar : ∃ m k : ℕ, dv.val = vnNat.{u} m ∧ cv.val = vnNat.{u} k ∧
        pdv.val = vnNat.{u} (Nat.pair m k) ∧ wellScopedCode m k = 1 := by
      have h := (eval_wsPairAt_iff hδω (hrep := hrep) hws
        (varAt_wellScoped (d := n + 5) (k := 3) (by omega))
        (varAt_wellScoped (d := n + 5) (k := 2) (by omega))
        (varAt_wellScoped (d := n + 5) (k := 1) (by omega)) A E5).mp hwsE
      simpa only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
    rcases hwsChar with ⟨m, k, hdv, hcv, hpdv, hcode⟩
    have hEnvI : IsEnvGraph (ZFSet.vonNeumann β) m ev.val := by
      have h := (eval_isEnvGraphAt_any hβ hδ3
        (liftBy_wellScoped (d := n) (n := 5) hM)
        (varAt_wellScoped (d := n + 5) (k := 3) (by omega))
        (varAt_wellScoped (d := n + 5) (k := 0) (by omega)) A E5 m
        (by simp only [E5, liftBy, liftVar_eval_lower]; exact hMβ)
        (by simp only [E5, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact hdv)).mp hEnvE
      simpa only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
    have hkI : p = ZFSet.pair pdv.val ev.val := by
      have h := (eval_kpairAt_any (d := n + 5) (p := varAt 4) (a := varAt 1)
        (b := varAt 0)
        (varAt_wellScoped (d := n + 5) (k := 4) (by omega))
        (varAt_wellScoped (d := n + 5) (k := 1) (by omega))
        (varAt_wellScoped (d := n + 5) (k := 0) (by omega)) A E5).mp hkE
      simp only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at h
      exact isKuratowskiPair_iff.mp h
    rcases (wellScopedCode_eq_one_iff m k).mp hcode with ⟨φ, hφcode, hwsφ⟩
    rcases (isEnvGraph_iff_exists_env hβ).mp hEnvI with ⟨a', env', hev⟩
    refine mem_truthSet_iff.mpr ⟨m, φ, hwsφ, a', env', ?_, ?_⟩
    · have : ZFSet.pair (vnNat.{u} (Nat.pair m (codeFormula φ)))
          (envGraph m a' env') = p := by
        rw [hφcode, ← hpdv, ← hev, ← hkI]
      rw [this]
    · have hmemPair : ZFSet.pair (vnNat.{u} (Nat.pair m (codeFormula φ)))
          (envGraph m a' env') ∈ (EvalVar T hT A env).val := by
        have : ZFSet.pair (vnNat.{u} (Nat.pair m (codeFormula φ)))
            (envGraph m a' env') = p := by
          rw [hφcode, ← hpdv, ← hev, ← hkI]
        rw [this]
        exact hp
      exact (eval_isSatTableAt_mem_iff hβ hδ hws hrep hM hT A env hMβ hTtab0
        hwsφ a' env').mp hmemPair
  · intro hp
    rcases (mem_truthSet_iff.mp hp) with ⟨d, φ, hφ, a, e, heq, hEv⟩
    rw [heq]
    exact (eval_isSatTableAt_mem_iff hβ hδ hws hrep hM hT A env hMβ hTtab0 hφ a e).mpr hEv

/-! ## The truth set satisfies the closure clauses -/

private theorem vnNat_mem_ambient {δ : Ordinal.{u}} (hδ : Ordinal.omega0 ≤ δ) (n : ℕ) :
    vnNat.{u} n ∈ ZFSet.vonNeumann δ :=
  vnNat_mem_vonNeumann_of_omega0_le hδ n

private theorem beta_le_delta {β δ : Ordinal.{u}} (hδ : β + 6 ≤ δ) : β ≤ δ :=
  le_trans (le_self_add (a := β) (b := (6 : Ordinal.{u}))) hδ

private theorem mem_ambient_of_mem_M {β δ : Ordinal.{u}} (hδ : β + 6 ≤ δ)
    {x : ZFSet.{u}} (hx : x ∈ ZFSet.vonNeumann β) : x ∈ ZFSet.vonNeumann δ :=
  (ZFSet.vonNeumann_subset_of_le (beta_le_delta hδ)) hx

private theorem envGraph_mem_ambient {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {d : ℕ} (a : RankModel β) (env : Fin d → RankModel β) :
    envGraph d a env ∈ ZFSet.vonNeumann δ :=
  (ZFSet.vonNeumann_subset_of_le (le_trans (ord_add_three_le_six β) hδ))
    (envGraph_mem_vonNeumann hβ d a env)

private theorem tagPair_inj' {t p t' p' : ℕ} (h : tagPair t p = tagPair t' p') :
    t = t' ∧ p = p' := by
  have hh := tagPair_injective (a₁ := (t, p)) (a₂ := (t', p')) (by simpa using h)
  injection hh with ht hp
  exact ⟨ht, hp⟩

private theorem tagPair_nat_succ (t p : ℕ) : Nat.pair t p + 1 = tagPair t p := by
  unfold tagPair
  omega

private theorem eq_e_of_codeFormula_eq {φ : Formula} {u v : ℕ}
    (h : codeFormula φ = tagPair 0 (Nat.pair u v)) :
    φ = .e (decodeVar u) (decodeVar v) := by
  cases φ with
  | e a b =>
      simp only [codeFormula] at h
      obtain ⟨-, hp⟩ := tagPair_inj' h
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
      have ha : a = decodeVar u := by rw [← h1, decodeVar_codeVar]
      have hb : b = decodeVar v := by rw [← h2, decodeVar_codeVar]
      rw [ha, hb]
  | m a b => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | n ψ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | c ψ χ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | q ψ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega

private theorem eq_m_of_codeFormula_eq {φ : Formula} {u v : ℕ}
    (h : codeFormula φ = tagPair 1 (Nat.pair u v)) :
    φ = .m (decodeVar u) (decodeVar v) := by
  cases φ with
  | e a b => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | m a b =>
      simp only [codeFormula] at h
      obtain ⟨-, hp⟩ := tagPair_inj' h
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
      have ha : a = decodeVar u := by rw [← h1, decodeVar_codeVar]
      have hb : b = decodeVar v := by rw [← h2, decodeVar_codeVar]
      rw [ha, hb]
  | n ψ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | c ψ χ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | q ψ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega

private theorem eq_n_of_codeFormula_eq {φ : Formula} {c1 : ℕ}
    (h : codeFormula φ = tagPair 2 c1) :
    ∃ ψ, φ = .n ψ ∧ codeFormula ψ = c1 := by
  cases φ with
  | e a b => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | m a b => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | n ψ =>
      simp only [codeFormula] at h
      obtain ⟨-, hp⟩ := tagPair_inj' h
      exact ⟨ψ, rfl, hp⟩
  | c ψ χ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | q ψ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega

private theorem eq_c_of_codeFormula_eq {φ : Formula} {c1 c2 : ℕ}
    (h : codeFormula φ = tagPair 3 (Nat.pair c1 c2)) :
    ∃ ψ χ, φ = .c ψ χ ∧ codeFormula ψ = c1 ∧ codeFormula χ = c2 := by
  cases φ with
  | e a b => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | m a b => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | n ψ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | c ψ χ =>
      simp only [codeFormula] at h
      obtain ⟨-, hp⟩ := tagPair_inj' h
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hp
      exact ⟨ψ, χ, rfl, h1, h2⟩
  | q ψ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega

private theorem eq_q_of_codeFormula_eq {φ : Formula} {c1 : ℕ}
    (h : codeFormula φ = tagPair 4 c1) :
    ∃ ψ, φ = .q ψ ∧ codeFormula ψ = c1 := by
  cases φ with
  | e a b => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | m a b => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | n ψ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | c ψ χ => simp only [codeFormula] at h; obtain ⟨ht, -⟩ := tagPair_inj' h; omega
  | q ψ =>
      simp only [codeFormula] at h
      obtain ⟨-, hp⟩ := tagPair_inj' h
      exact ⟨ψ, rfl, hp⟩

private theorem envGraph_inj {β : Ordinal.{u}} {d : ℕ} {a1 a2 : RankModel β}
    {env1 env2 : Fin d → RankModel β}
    (h : envGraph d a1 env1 = envGraph d a2 env2) : a1 = a2 ∧ env1 = env2 := by
  constructor
  · have hm := pair_zero_mem_envGraph (β := β) a1 env1
    rw [h] at hm
    rcases (pair_vnNat_mem_envGraph_iff.mp hm) with ⟨-, hw⟩ | ⟨j, hj, -⟩
    · exact Subtype.ext hw
    · omega
  · funext i
    have hm := pair_succ_mem_envGraph (β := β) a1 env1 i
    rw [h] at hm
    rcases (pair_vnNat_mem_envGraph_iff.mp hm) with ⟨hk, -⟩ | ⟨j, hk, hw⟩
    · omega
    · have hj : j = i := Fin.ext (by omega)
      subst hj
      exact Subtype.ext hw

private theorem pair_mem_truthSet_iff {β : Ordinal.{u}} {hβ : Ordinal.omega0 ≤ β}
    {d : ℕ} {φ : Formula} {hws : WellScoped d φ = true}
    {a : RankModel β} {env : Fin d → RankModel β} :
    ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula φ))) (envGraph d a env) ∈ truthSet β hβ ↔
      Eval rankMem φ hws a env := by
  constructor
  · intro hp
    rcases (mem_truthSet_iff.mp hp) with ⟨d', φ', hws', a', env', heq, hEv⟩
    have hpinj := ZFSet.pair_inj.mp heq
    have hvn : vnNat.{u} (Nat.pair d (codeFormula φ)) =
        vnNat.{u} (Nat.pair d' (codeFormula φ')) := hpinj.1
    have hpair : Nat.pair d (codeFormula φ) = Nat.pair d' (codeFormula φ') :=
      vnNat_injective hvn
    obtain ⟨hd, hcode⟩ := Nat.pair_eq_pair.mp hpair
    have hφ : φ = φ' := codeFormula_injective hcode
    subst d'
    subst φ'
    have henv : envGraph d a env = envGraph d a' env' := hpinj.2
    obtain ⟨rfl, rfl⟩ := envGraph_inj henv
    exact hEv
  · intro hEv
    exact mem_truthSet_iff.mpr ⟨d, φ, hws, a, env, rfl, hEv⟩

private theorem eval_hasPairAt_truthSet_iff {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β)
    {n : ℕ} {d : ℕ} {pd e T : Var}
    (hpd : WellScopedVar n pd = true) (he : WellScopedVar n e = true)
    (hT : WellScopedVar n T = true)
    {φ : Formula} (hws : WellScoped d φ = true)
    {a : RankModel β} {eβ : Fin d → RankModel β}
    {A : RankModel δ} {envA : Fin n → RankModel δ}
    (hpdv : (EvalVar pd hpd A envA).val = vnNat.{u} (Nat.pair d (codeFormula φ)))
    (hev : (EvalVar e he A envA).val = envGraph d a eβ)
    (hTv : (EvalVar T hT A envA).val = truthSet β hβ)
    {h : WellScoped n (hasPairAt pd e T) = true} :
    Eval rankMem (hasPairAt pd e T) h A envA ↔ Eval rankMem φ hws a eβ := by
  rw [eval_hasPairAt_any hpd he hT A envA]
  rw [hpdv, hev, hTv]
  exact pair_mem_truthSet_iff

private theorem eval_wsPairAt_truthSet_iff {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 6 ≤ δ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {d c pd : Var} (hd : WellScopedVar n d = true)
    (hc : WellScopedVar n c = true) (hpd : WellScopedVar n pd = true)
    {h : WellScoped n (wsPairAt R_ws d c pd) = true}
    (A : RankModel δ) (env : Fin n → RankModel δ) :
    Eval rankMem (wsPairAt R_ws d c pd) h A env ↔
      ∃ (dn : ℕ) (φ : Formula),
        (EvalVar d hd A env).val = vnNat.{u} dn ∧
        (EvalVar c hc A env).val = vnNat.{u} (codeFormula φ) ∧
        (EvalVar pd hpd A env).val = vnNat.{u} (Nat.pair dn (codeFormula φ)) ∧
        WellScoped dn φ = true := by
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  rw [eval_wsPairAt_iff hδω (hrep := hrep) hws hd hc hpd A env]
  constructor
  · rintro ⟨m, k, hm, hk, hpdv, hcode⟩
    rcases (wellScopedCode_eq_one_iff m k).mp hcode with ⟨φ, hφcode, hwsφ⟩
    exact ⟨m, φ, hm, by rw [hφcode]; exact hk, by rw [hφcode]; exact hpdv, hwsφ⟩
  · rintro ⟨dn, φ, hd', hc', hpd', hwsφ⟩
    refine ⟨dn, codeFormula φ, hd', hc', hpd', ?_⟩
    rw [wellScopedCode_codeFormula]
    simp [hwsφ]

private theorem eval_satDomainCleanAt_truthSet {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 6 ≤ δ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTval : (EvalVar T hT A env).val = truthSet β hβ) :
    Eval rankMem (satDomainCleanAt R_ws M T)
      (satDomainCleanAt_wellScoped hws hM hT) A env := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  simp only [satDomainCleanAt, allF, impF, exN, Eval, not_exists, not_forall,
    not_not, not_and]
  intro p hp
  have hpM : p.val ∈ (EvalVar T hT A env).val := by
    simpa only [rankMem, evalVar_bound_zero', liftVar_eval_lower] using hp
  have hpT : p.val ∈ truthSet β hβ := by rw [hTval] at hpM; exact hpM
  rcases (mem_truthSet_iff.mp hpT) with ⟨d, φ, hwsφ, a, eβ, heq, hEv⟩
  let dv : RankModel δ := ⟨vnNat.{u} d, vnNat_mem_ambient hδω d⟩
  let cv : RankModel δ := ⟨vnNat.{u} (codeFormula φ), vnNat_mem_ambient hδω _⟩
  let pdv : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair d (codeFormula φ)), vnNat_mem_ambient hδω _⟩
  let ev : RankModel δ := ⟨envGraph d a eβ, envGraph_mem_ambient hβ hδ (d := d) a eβ⟩
  let E5 : Fin (n + 5) → RankModel δ :=
    pushEnv ev (pushEnv pdv (pushEnv cv (pushEnv dv (pushEnv p env))))
  refine ⟨dv, cv, pdv, ev, ?_, ?_, ?_⟩
  · apply (eval_wsPairAt_truthSet_iff hβ hδ hws hrep
      (varAt_wellScoped (d := n + 5) (k := 3) (by omega))
      (varAt_wellScoped (d := n + 5) (k := 2) (by omega))
      (varAt_wellScoped (d := n + 5) (k := 1) (by omega)) A E5).mpr
    refine ⟨d, φ, ?_, ?_, ?_, hwsφ⟩
    all_goals simp only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    all_goals rfl
  · apply (eval_isEnvGraphAt_any hβ hδ3
      (liftBy_wellScoped (d := n) (n := 5) hM)
      (varAt_wellScoped (d := n + 5) (k := 3) (by omega))
      (varAt_wellScoped (d := n + 5) (k := 0) (by omega)) A E5 d
      (by simp only [E5, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']; rfl)).mpr
    simpa only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
      using isEnvGraph_envGraph (β := β) a eβ
  · apply (eval_kpairAt_any (d := n + 5) (p := varAt 4) (a := varAt 1)
      (b := varAt 0)
      (varAt_wellScoped (d := n + 5) (k := 4) (by omega))
      (varAt_wellScoped (d := n + 5) (k := 1) (by omega))
      (varAt_wellScoped (d := n + 5) (k := 0) (by omega)) A E5).mpr
    simp only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    exact isKuratowskiPair_iff.mpr (by simpa only [pdv, ev] using heq)

private theorem eval_satClauseEqAt_truthSet {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 6 ≤ δ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTval : (EvalVar T hT A env).val = truthSet β hβ) :
    Eval rankMem (satClauseEqAt R_ws M T)
      (satClauseEqAt_wellScoped hws hM hT) A env := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  simp only [satClauseEqAt, allN, allF, impF, iffF, Eval, not_exists, not_forall,
    not_not, not_and]
  intro d c pd e u v p hwsE hEnvE hfu hfv hfp hnp htag
  let E7 : Fin (n + 7) → RankModel δ :=
    pushEnv p (pushEnv v (pushEnv u (pushEnv e (pushEnv pd
      (pushEnv c (pushEnv d env))))))
  have hW6 : WellScopedVar (n + 7) (varAt 6) = true := varAt_wellScoped (by omega)
  have hW5 : WellScopedVar (n + 7) (varAt 5) = true := varAt_wellScoped (by omega)
  have hW4 : WellScopedVar (n + 7) (varAt 4) = true := varAt_wellScoped (by omega)
  have hW3 : WellScopedVar (n + 7) (varAt 3) = true := varAt_wellScoped (by omega)
  have hW2 : WellScopedVar (n + 7) (varAt 2) = true := varAt_wellScoped (by omega)
  have hW1 : WellScopedVar (n + 7) (varAt 1) = true := varAt_wellScoped (by omega)
  have hW0 : WellScopedVar (n + 7) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM7 : WellScopedVar (n + 7) (liftBy 7 M) = true :=
    liftBy_wellScoped (d := n) (n := 7) hM
  let hT7 : WellScopedVar (n + 7) (liftBy 7 T) = true :=
    liftBy_wellScoped (d := n) (n := 7) hT
  have hwsC := (eval_wsPairAt_truthSet_iff hβ hδ hws hrep hW6 hW5 hW4 A E7).mp hwsE
  simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hwsC
  rcases hwsC with ⟨dn, φ, hdv, hcv, hpdv, hwsφ⟩
  have hfu' := (eval_isFiniteOrdAt_any hW2 A E7).mp hfu
  simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hfu'
  rcases hfu' with ⟨i, hi⟩
  have hiE : (EvalVar (varAt 2) hW2 A E7).val = vnNat.{u} i := by
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hi
  have hfv' := (eval_isFiniteOrdAt_any hW1 A E7).mp hfv
  simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hfv'
  rcases hfv' with ⟨j, hj⟩
  have hjE : (EvalVar (varAt 1) hW1 A E7).val = vnNat.{u} j := by
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hj
  have hfp' := (eval_isFiniteOrdAt_any hW0 A E7).mp hfp
  simp only [E7, varAt, ofNatIdx, evalVar_bound_zero'] at hfp'
  rcases hfp' with ⟨l, hl⟩
  have hnpE : (EvalVar (varAt 0) hW0 A E7).val = vnNat.{u} (Nat.pair i j) := by
    have h := (eval_natPairAt_any hδω hW2 hW1 hW0 A E7 i j hiE hjE).mp hnp
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  have htag' : c.val = vnNat.{u} (Nat.pair 0 (Nat.pair i j) + 1) := by
    have h := (eval_tagConstAt_any hδω hW0 hW5 A E7 (Nat.pair i j) hnpE).mp htag
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  have hφtag : codeFormula φ = tagPair 0 (Nat.pair i j) := by
    rw [← tagPair_nat_succ]
    apply vnNat_injective
    rw [← hcv, htag']
  have hφe : φ = .e (decodeVar i) (decodeVar j) := eq_e_of_codeFormula_eq hφtag
  subst hφe
  have hui : WellScopedVar dn (decodeVar i) = true := by
    have h := hwsφ
    simp only [WellScoped, Bool.and_eq_true] at h
    exact h.1
  have huj : WellScopedVar dn (decodeVar j) = true := by
    have h := hwsφ
    simp only [WellScoped, Bool.and_eq_true] at h
    exact h.2
  have hEnvI1 : IsEnvGraph (ZFSet.vonNeumann β) dn e.val := by
    have h := (eval_isEnvGraphAt_any hβ hδ3 hM7 hW6 hW3 A E7 dn
      (by simp only [E7, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hdv)).mp hEnvE
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  rcases (isEnvGraph_iff_exists_env hβ).mp hEnvI1 with ⟨a0, env0, he0⟩
  have hpdvE : (EvalVar (varAt 4) hW4 A E7).val =
      vnNat.{u} (Nat.pair dn (codeFormula (.e (decodeVar i) (decodeVar j)))) := by
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hpdv
  have heE : (EvalVar (varAt 3) hW3 A E7).val = envGraph dn a0 env0 := by
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    exact he0
  have hTvE : (EvalVar (liftBy 7 T) hT7 A E7).val = truthSet β hβ := by
    simp only [E7, liftBy, liftVar_eval_lower]
    exact hTval
  have hL : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
      (hasPairAt_wellScoped hW4 hW3 hT7) A E7 ↔
      Eval rankMem (.e (decodeVar i) (decodeVar j)) hwsφ a0 env0 :=
    eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 7) (d := dn)
      (pd := varAt 4) (e := varAt 3) (T := liftBy 7 T) hW4 hW3 hT7
      (φ := .e (decodeVar i) (decodeVar j)) hwsφ (a := a0) (eβ := env0)
      (A := A) (envA := E7) hpdvE heE hTvE
  have hEqChar := graph_eq_iff_val_eq (β := β) (δ := δ) hβ hδ3 hui huj a0 env0
  have hEqChar' : (∃ x : RankModel δ, x.val ∈ ZFSet.vonNeumann β ∧
        ZFSet.pair (vnNat.{u} i) x.val ∈ envGraph dn a0 env0 ∧
        ZFSet.pair (vnNat.{u} j) x.val ∈ envGraph dn a0 env0) ↔
      (EvalVar (decodeVar i) hui a0 env0).val =
        (EvalVar (decodeVar j) huj a0 env0).val := by
    simpa only [codeVar_decodeVar] using hEqChar
  have hAtom : Eval rankMem (.e (decodeVar i) (decodeVar j)) hwsφ a0 env0 ↔
      (EvalVar (decodeVar i) hui a0 env0).val =
        (EvalVar (decodeVar j) huj a0 env0).val := by
    change EvalVar (decodeVar i) hui a0 env0 = EvalVar (decodeVar j) huj a0 env0 ↔ _
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  have hRchar : Eval rankMem (eqRhsAt (liftBy 7 M) (varAt 3) (varAt 2) (varAt 1))
      (eqRhsAt_wellScoped hM7 hW3 hW2 hW1) A E7 ↔
      ∃ x : RankModel δ, x.val ∈ ZFSet.vonNeumann β ∧
        ZFSet.pair (vnNat.{u} i) x.val ∈ e.val ∧
        ZFSet.pair (vnNat.{u} j) x.val ∈ e.val := by
    rw [eval_eqRhsAt_any (d := n + 7) (M := liftBy 7 M) (e := varAt 3)
      (u := varAt 2) (v := varAt 1)
      (hM := hM7) (he := hW3) (hu := hW2) (hv := hW1) A E7]
    simp only [E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero', hMβ, hi, hj]
  have hR : Eval rankMem (eqRhsAt (liftBy 7 M) (varAt 3) (varAt 2) (varAt 1))
      (eqRhsAt_wellScoped hM7 hW3 hW2 hW1) A E7 ↔
      Eval rankMem (.e (decodeVar i) (decodeVar j)) hwsφ a0 env0 := by
    rw [hRchar, hAtom, ← hEqChar']
    constructor
    · rintro ⟨x, hx, hx1, hx2⟩
      exact ⟨x, hx, by simpa only [he0] using hx1, by simpa only [he0] using hx2⟩
    · rintro ⟨x, hx, hx1, hx2⟩
      exact ⟨x, hx, by simpa only [← he0] using hx1, by simpa only [← he0] using hx2⟩
  rw [hL, hR]
  exact ⟨fun h => h, fun h => h⟩

private theorem eval_satClauseNegAt_truthSet {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 6 ≤ δ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTval : (EvalVar T hT A env).val = truthSet β hβ) :
    Eval rankMem (satClauseNegAt R_ws M T)
      (satClauseNegAt_wellScoped hws hM hT) A env := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  simp only [satClauseNegAt, allN, allF, impF, iffF, exN, Eval, not_exists,
    not_forall, not_not, not_and]
  intro d c pd e c1 hwsE hEnvE hfc1 htag
  let E5 : Fin (n + 5) → RankModel δ :=
    pushEnv c1 (pushEnv e (pushEnv pd (pushEnv c (pushEnv d env))))
  have hW4 : WellScopedVar (n + 5) (varAt 4) = true := varAt_wellScoped (by omega)
  have hW3 : WellScopedVar (n + 5) (varAt 3) = true := varAt_wellScoped (by omega)
  have hW2 : WellScopedVar (n + 5) (varAt 2) = true := varAt_wellScoped (by omega)
  have hW1 : WellScopedVar (n + 5) (varAt 1) = true := varAt_wellScoped (by omega)
  have hW0 : WellScopedVar (n + 5) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM5 : WellScopedVar (n + 5) (liftBy 5 M) = true :=
    liftBy_wellScoped (d := n) (n := 5) hM
  have hwsC := (eval_wsPairAt_truthSet_iff hβ hδ hws hrep hW4 hW3 hW2 A E5).mp hwsE
  simp only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hwsC
  rcases hwsC with ⟨dn, φ, hdv, hcv, hpdv, hwsφ⟩
  have hfc1' := (eval_isFiniteOrdAt_any hW0 A E5).mp hfc1
  simp only [E5, varAt, ofNatIdx, evalVar_bound_zero'] at hfc1'
  rcases hfc1' with ⟨k, hk⟩
  have hkE : (EvalVar (varAt 0) hW0 A E5).val = vnNat.{u} k := by
    simpa only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hk
  have htag' : c.val = vnNat.{u} (Nat.pair 2 k + 1) := by
    have h := (eval_tagConstAt_any hδω hW0 hW3 A E5 k hkE).mp htag
    simpa only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  have hφtag : codeFormula φ = tagPair 2 k := by
    rw [← tagPair_nat_succ]
    apply vnNat_injective
    rw [← hcv, htag']
  rcases eq_n_of_codeFormula_eq hφtag with ⟨ψ, hφψ, hcodeψ⟩
  subst hφψ
  have hψ : WellScoped dn ψ = true := by simpa [WellScoped] using hwsφ
  have hEnvI1 : IsEnvGraph (ZFSet.vonNeumann β) dn e.val := by
    have h := (eval_isEnvGraphAt_any hβ hδ3 hM5 hW4 hW1 A E5 dn
      (by simp only [E5, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E5, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hdv)).mp hEnvE
    simpa only [E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  rcases (isEnvGraph_iff_exists_env hβ).mp hEnvI1 with ⟨a0, env0, he0⟩
  let pd1w : RankModel δ := ⟨vnNat.{u} (Nat.pair dn k), vnNat_mem_ambient hδω _⟩
  let E6 : Fin (n + 6) → RankModel δ := pushEnv pd1w E5
  have hV5 : WellScopedVar (n + 6) (varAt 5) = true := varAt_wellScoped (by omega)
  have hV3 : WellScopedVar (n + 6) (varAt 3) = true := varAt_wellScoped (by omega)
  have hV2 : WellScopedVar (n + 6) (varAt 2) = true := varAt_wellScoped (by omega)
  have hV1 : WellScopedVar (n + 6) (varAt 1) = true := varAt_wellScoped (by omega)
  have hV0 : WellScopedVar (n + 6) (varAt 0) = true := varAt_wellScoped (by omega)
  let hT6 : WellScopedVar (n + 6) (liftBy 6 T) = true :=
    liftBy_wellScoped (d := n) (n := 6) hT
  refine ⟨pd1w, ?_, ?_, ?_⟩
  · apply (eval_natPairAt_any hδω hV5 hV1 hV0 A E6 dn k ?_ ?_).mpr
    · simp only [E6, E5, varAt, ofNatIdx, evalVar_bound_zero']; rfl
    · simp only [E6, E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
      exact hdv
    · simp only [E6, E5, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
      exact hk
  · -- forward implication at E6
    have hL : Eval rankMem (hasPairAt (varAt 3) (varAt 2) (liftBy 6 T))
        (hasPairAt_wellScoped hV3 hV2 hT6) A E6 ↔
        Eval rankMem (.n ψ) hwsφ a0 env0 := by
      apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 6) (d := dn)
        (pd := varAt 3) (e := varAt 2) (T := liftBy 6 T) hV3 hV2 hT6
        (φ := .n ψ) hwsφ (a := a0) (eβ := env0) (A := A) (envA := E6)
      · simp only [E6, E5, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']
        exact hpdv
      · simp only [E6, E5, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']
        exact he0
      · simp only [E6, E5, liftBy, liftVar_eval_lower]
        exact hTval
    have hN : Eval rankMem (hasPairAt (varAt 0) (varAt 2) (liftBy 6 T))
        (hasPairAt_wellScoped hV0 hV2 hT6) A E6 ↔
        Eval rankMem ψ hψ a0 env0 := by
      apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 6) (d := dn)
        (pd := varAt 0) (e := varAt 2) (T := liftBy 6 T) hV0 hV2 hT6
        (φ := ψ) hψ (a := a0) (eβ := env0) (A := A) (envA := E6)
      · simp only [E6, E5, varAt, ofNatIdx,           evalVar_bound_zero']
        -- pd1w val reduces to vnNat (Nat.pair dn k); codeFormula ψ = k
        rw [hcodeψ]
      · simp only [E6, E5, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']
        exact he0
      · simp only [E6, E5, liftBy, liftVar_eval_lower]
        exact hTval
    have hAtom : Eval rankMem (.n ψ) hwsφ a0 env0 ↔ ¬ Eval rankMem ψ hψ a0 env0 := by
      simp only [Eval]
    intro hE hn1
    exact (hAtom.mp (hL.mp hE)) (hN.mp hn1)
  · -- backward implication at E6
    have hL : Eval rankMem (hasPairAt (varAt 3) (varAt 2) (liftBy 6 T))
        (hasPairAt_wellScoped hV3 hV2 hT6) A E6 ↔
        Eval rankMem (.n ψ) hwsφ a0 env0 := by
      apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 6) (d := dn)
        (pd := varAt 3) (e := varAt 2) (T := liftBy 6 T) hV3 hV2 hT6
        (φ := .n ψ) hwsφ (a := a0) (eβ := env0) (A := A) (envA := E6)
      · simp only [E6, E5, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']
        exact hpdv
      · simp only [E6, E5, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']
        exact he0
      · simp only [E6, E5, liftBy, liftVar_eval_lower]
        exact hTval
    have hN : Eval rankMem (hasPairAt (varAt 0) (varAt 2) (liftBy 6 T))
        (hasPairAt_wellScoped hV0 hV2 hT6) A E6 ↔
        Eval rankMem ψ hψ a0 env0 := by
      apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 6) (d := dn)
        (pd := varAt 0) (e := varAt 2) (T := liftBy 6 T) hV0 hV2 hT6
        (φ := ψ) hψ (a := a0) (eβ := env0) (A := A) (envA := E6)
      · simp only [E6, E5, varAt, ofNatIdx,           evalVar_bound_zero']
        rw [hcodeψ]
      · simp only [E6, E5, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']
        exact he0
      · simp only [E6, E5, liftBy, liftVar_eval_lower]
        exact hTval
    have hAtom : Eval rankMem (.n ψ) hwsφ a0 env0 ↔ ¬ Eval rankMem ψ hψ a0 env0 := by
      simp only [Eval]
    intro hn
    apply hL.mpr
    apply hAtom.mpr
    intro hψE
    exact hn (hN.mpr hψE)

private theorem eval_satClauseConjAt_truthSet {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 6 ≤ δ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTval : (EvalVar T hT A env).val = truthSet β hβ) :
    Eval rankMem (satClauseConjAt R_ws M T)
      (satClauseConjAt_wellScoped hws hM hT) A env := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  simp only [satClauseConjAt, allN, allF, impF, iffF, exN, Eval, not_exists,
    not_forall, not_not, not_and]
  intro d c pd e p c1 c2 hwsE hEnvE hfp hfc1 hfc2 htag hnp
  let E7 : Fin (n + 7) → RankModel δ :=
    pushEnv c2 (pushEnv c1 (pushEnv p (pushEnv e (pushEnv pd
      (pushEnv c (pushEnv d env))))))
  have hW6 : WellScopedVar (n + 7) (varAt 6) = true := varAt_wellScoped (by omega)
  have hW5 : WellScopedVar (n + 7) (varAt 5) = true := varAt_wellScoped (by omega)
  have hW4 : WellScopedVar (n + 7) (varAt 4) = true := varAt_wellScoped (by omega)
  have hW3 : WellScopedVar (n + 7) (varAt 3) = true := varAt_wellScoped (by omega)
  have hW2 : WellScopedVar (n + 7) (varAt 2) = true := varAt_wellScoped (by omega)
  have hW1 : WellScopedVar (n + 7) (varAt 1) = true := varAt_wellScoped (by omega)
  have hW0 : WellScopedVar (n + 7) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM7 : WellScopedVar (n + 7) (liftBy 7 M) = true :=
    liftBy_wellScoped (d := n) (n := 7) hM
  have hwsC := (eval_wsPairAt_truthSet_iff hβ hδ hws hrep hW6 hW5 hW4 A E7).mp hwsE
  simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hwsC
  rcases hwsC with ⟨dn, φ, hdv, hcv, hpdv, hwsφ⟩
  have hfp' := (eval_isFiniteOrdAt_any hW2 A E7).mp hfp
  simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hfp'
  rcases hfp' with ⟨ip, hip⟩
  have hipE : (EvalVar (varAt 2) hW2 A E7).val = vnNat.{u} ip := by
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hip
  have hfc1' := (eval_isFiniteOrdAt_any hW1 A E7).mp hfc1
  simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hfc1'
  rcases hfc1' with ⟨k1, hk1⟩
  have hk1E : (EvalVar (varAt 1) hW1 A E7).val = vnNat.{u} k1 := by
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hk1
  have hfc2' := (eval_isFiniteOrdAt_any hW0 A E7).mp hfc2
  simp only [E7, varAt, ofNatIdx, evalVar_bound_zero'] at hfc2'
  rcases hfc2' with ⟨k2, hk2⟩
  have hk2E : (EvalVar (varAt 0) hW0 A E7).val = vnNat.{u} k2 := by
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hk2
  have hnpE : (EvalVar (varAt 2) hW2 A E7).val = vnNat.{u} (Nat.pair k1 k2) := by
    have h := (eval_natPairAt_any hδω hW1 hW0 hW2 A E7 k1 k2 hk1E hk2E).mp hnp
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  have hipvk : ip = Nat.pair k1 k2 := by
    apply vnNat_injective
    have hnpP : p.val = vnNat.{u} (Nat.pair k1 k2) := by
      simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero'] using hnpE
    rw [← hip]
    exact hnpP
  have htag' : c.val = vnNat.{u} (Nat.pair 3 (Nat.pair k1 k2) + 1) := by
    have h := (eval_tagConstAt_any hδω hW2 hW5 A E7 ip hipE).mp htag
    simp only [hipvk] at h
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  have hφtag : codeFormula φ = tagPair 3 (Nat.pair k1 k2) := by
    rw [← tagPair_nat_succ]
    apply vnNat_injective
    rw [← hcv, htag']
  rcases eq_c_of_codeFormula_eq hφtag with ⟨ψ, χ, hφ, hcodeψ, hcodeχ⟩
  subst hφ
  have hwsψ : WellScoped dn ψ = true := by
    have h := hwsφ
    simp only [WellScoped, Bool.and_eq_true] at h
    exact h.1
  have hwsχ : WellScoped dn χ = true := by
    have h := hwsφ
    simp only [WellScoped, Bool.and_eq_true] at h
    exact h.2
  have hEnvI1 : IsEnvGraph (ZFSet.vonNeumann β) dn e.val := by
    have h := (eval_isEnvGraphAt_any hβ hδ3 hM7 hW6 hW3 A E7 dn
      (by simp only [E7, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hdv)).mp hEnvE
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  rcases (isEnvGraph_iff_exists_env hβ).mp hEnvI1 with ⟨a0, env0, he0⟩
  let pd1w : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair dn (codeFormula ψ)), vnNat_mem_ambient hδω _⟩
  let pd2w : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair dn (codeFormula χ)), vnNat_mem_ambient hδω _⟩
  let E9 : Fin (n + 9) → RankModel δ := pushEnv pd2w (pushEnv pd1w E7)
  have hV8 : WellScopedVar (n + 9) (varAt 8) = true := varAt_wellScoped (by omega)
  have hV6 : WellScopedVar (n + 9) (varAt 6) = true := varAt_wellScoped (by omega)
  have hV5 : WellScopedVar (n + 9) (varAt 5) = true := varAt_wellScoped (by omega)
  have hV3 : WellScopedVar (n + 9) (varAt 3) = true := varAt_wellScoped (by omega)
  have hV2 : WellScopedVar (n + 9) (varAt 2) = true := varAt_wellScoped (by omega)
  have hV1 : WellScopedVar (n + 9) (varAt 1) = true := varAt_wellScoped (by omega)
  have hV0 : WellScopedVar (n + 9) (varAt 0) = true := varAt_wellScoped (by omega)
  let hT9 : WellScopedVar (n + 9) (liftBy 9 T) = true :=
    liftBy_wellScoped (d := n) (n := 9) hT
  refine ⟨pd1w, pd2w, ?_, ?_, ?_, ?_⟩
  · apply (eval_natPairAt_any hδω hV8 hV3 hV1 A E9 dn k1 ?_ ?_).mpr
    · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
        pd1w, hcodeψ]; rfl
    · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hdv
    · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hk1
  · apply (eval_natPairAt_any hδω hV8 hV2 hV0 A E9 dn k2 ?_ ?_).mpr
    · simp only [E9, E7, varAt, ofNatIdx,         pd2w, hcodeχ]; rfl
    · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hdv
    · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hk2
  · -- forward implication
    have hL0 : Eval rankMem (hasPairAt (varAt 6) (varAt 5) (liftBy 9 T))
        (hasPairAt_wellScoped hV6 hV5 hT9) A E9 ↔
        Eval rankMem (.c ψ χ) hwsφ a0 env0 := by
      apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 9) (d := dn)
        (pd := varAt 6) (e := varAt 5) (T := liftBy 9 T) hV6 hV5 hT9
        (φ := .c ψ χ) hwsφ (a := a0) (eβ := env0) (A := A) (envA := E9)
      · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact hpdv
      · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact he0
      · simp only [E9, E7, liftBy, liftVar_eval_lower]; exact hTval
    have hL1 : Eval rankMem (hasPairAt (varAt 1) (varAt 5) (liftBy 9 T))
        (hasPairAt_wellScoped hV1 hV5 hT9) A E9 ↔
        Eval rankMem ψ hwsψ a0 env0 := by
      apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 9) (d := dn)
        (pd := varAt 1) (e := varAt 5) (T := liftBy 9 T) hV1 hV5 hT9
        (φ := ψ) hwsψ (a := a0) (eβ := env0) (A := A) (envA := E9)
      · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
          pd1w]; rfl
      · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact he0
      · simp only [E9, E7, liftBy, liftVar_eval_lower]; exact hTval
    have hL2 : Eval rankMem (hasPairAt (varAt 0) (varAt 5) (liftBy 9 T))
        (hasPairAt_wellScoped hV0 hV5 hT9) A E9 ↔
        Eval rankMem χ hwsχ a0 env0 := by
      apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 9) (d := dn)
        (pd := varAt 0) (e := varAt 5) (T := liftBy 9 T) hV0 hV5 hT9
        (φ := χ) hwsχ (a := a0) (eβ := env0) (A := A) (envA := E9)
      · simp only [E9, E7, varAt, ofNatIdx,           pd2w]; rfl
      · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact he0
      · simp only [E9, E7, liftBy, liftVar_eval_lower]; exact hTval
    intro hE
    have h0 : Eval rankMem (.c ψ χ) hwsφ a0 env0 := hL0.mp hE
    exact ⟨hL1.mpr h0.1, hL2.mpr h0.2⟩
  · -- backward implication
    have hL0 : Eval rankMem (hasPairAt (varAt 6) (varAt 5) (liftBy 9 T))
        (hasPairAt_wellScoped hV6 hV5 hT9) A E9 ↔
        Eval rankMem (.c ψ χ) hwsφ a0 env0 := by
      apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 9) (d := dn)
        (pd := varAt 6) (e := varAt 5) (T := liftBy 9 T) hV6 hV5 hT9
        (φ := .c ψ χ) hwsφ (a := a0) (eβ := env0) (A := A) (envA := E9)
      · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact hpdv
      · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact he0
      · simp only [E9, E7, liftBy, liftVar_eval_lower]; exact hTval
    have hL1 : Eval rankMem (hasPairAt (varAt 1) (varAt 5) (liftBy 9 T))
        (hasPairAt_wellScoped hV1 hV5 hT9) A E9 ↔
        Eval rankMem ψ hwsψ a0 env0 := by
      apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 9) (d := dn)
        (pd := varAt 1) (e := varAt 5) (T := liftBy 9 T) hV1 hV5 hT9
        (φ := ψ) hwsψ (a := a0) (eβ := env0) (A := A) (envA := E9)
      · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
          pd1w]; rfl
      · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact he0
      · simp only [E9, E7, liftBy, liftVar_eval_lower]; exact hTval
    have hL2 : Eval rankMem (hasPairAt (varAt 0) (varAt 5) (liftBy 9 T))
        (hasPairAt_wellScoped hV0 hV5 hT9) A E9 ↔
        Eval rankMem χ hwsχ a0 env0 := by
      apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 9) (d := dn)
        (pd := varAt 0) (e := varAt 5) (T := liftBy 9 T) hV0 hV5 hT9
        (φ := χ) hwsχ (a := a0) (eβ := env0) (A := A) (envA := E9)
      · simp only [E9, E7, varAt, ofNatIdx,           pd2w]; rfl
      · simp only [E9, E7, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact he0
      · simp only [E9, E7, liftBy, liftVar_eval_lower]; exact hTval
    intro h12
    apply hL0.mpr
    exact ⟨hL1.mp h12.1, hL2.mp h12.2⟩

private theorem succAt_rank_eq_of_iff {δ : Ordinal.{u}} (hδω : Ordinal.omega0 ≤ δ)
    {dn : ℕ} {d d1 : RankModel δ} (hdV : d.val = vnNat.{u} dn)
    (hsucc' : ∀ z : RankModel δ, z.val ∈ d1.val ↔
      z.val ∈ d.val ∨ z = d) :
    d1.val = vnNat.{u} (dn + 1) := by
  apply ZFSet.ext
  intro z
  by_cases hzV : z ∈ ZFSet.vonNeumann δ
  · let zr : RankModel δ := ⟨z, hzV⟩
    have hzz := hsucc' zr
    constructor
    · intro hz1
      have h1 : zr.val ∈ d1.val := hz1
      rcases hzz.mp h1 with hzd | hzeq
      · rw [vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton]
        exact Or.inl (by rw [hdV] at hzd; exact hzd)
      · rw [vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton]
        exact Or.inr (by
          have hzv := congrArg Subtype.val hzeq
          rw [hdV] at hzv
          exact hzv)
    · intro hz
      rw [vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton] at hz
      apply hzz.mpr
      rcases hz with hzd | hzeq
      · exact Or.inl (by rw [hdV]; exact hzd)
      · exact Or.inr (Subtype.ext (by
          change z = d.val
          rw [hdV]
          exact hzeq))
  · constructor
    · intro hz1
      exact False.elim (hzV ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        d1.property hz1))
    · intro hz
      rw [vnNat_succ, ZFSet.mem_union, ZFSet.mem_singleton] at hz
      rcases hz with hzd | hzeq
      · exact False.elim (hzV ((ZFSet.isTransitive_vonNeumann δ).subset_of_mem
          (vnNat_mem_ambient hδω dn) hzd))
      · subst hzeq
        exact False.elim (hzV (vnNat_mem_ambient hδω dn))

private theorem eval_satClauseQuantAt_truthSet {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 6 ≤ δ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTval : (EvalVar T hT A env).val = truthSet β hβ) :
    Eval rankMem (satClauseQuantAt R_ws M T)
      (satClauseQuantAt_wellScoped hws hM hT) A env := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  simp only [satClauseQuantAt, allN, allF, impF, iffF, exN, Eval, not_exists,
    not_forall, not_not, not_and]
  intro d c pd e c1 d1 hwsE hEnvE hfc1 htag hsucc
  let E6 : Fin (n + 6) → RankModel δ :=
    pushEnv d1 (pushEnv c1 (pushEnv e (pushEnv pd (pushEnv c (pushEnv d env)))))
  have hW5 : WellScopedVar (n + 6) (varAt 5) = true := varAt_wellScoped (by omega)
  have hW4 : WellScopedVar (n + 6) (varAt 4) = true := varAt_wellScoped (by omega)
  have hW3 : WellScopedVar (n + 6) (varAt 3) = true := varAt_wellScoped (by omega)
  have hW2 : WellScopedVar (n + 6) (varAt 2) = true := varAt_wellScoped (by omega)
  have hW1 : WellScopedVar (n + 6) (varAt 1) = true := varAt_wellScoped (by omega)
  have hW0 : WellScopedVar (n + 6) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM6 : WellScopedVar (n + 6) (liftBy 6 M) = true :=
    liftBy_wellScoped (d := n) (n := 6) hM
  have hwsC := (eval_wsPairAt_truthSet_iff hβ hδ hws hrep hW5 hW4 hW3 A E6).mp hwsE
  simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hwsC
  rcases hwsC with ⟨dn, φ, hdv, hcv, hpdv, hwsφ⟩
  have hfc1' := (eval_isFiniteOrdAt_any hW1 A E6).mp hfc1
  simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hfc1'
  rcases hfc1' with ⟨k, hk⟩
  have hkE : (EvalVar (varAt 1) hW1 A E6).val = vnNat.{u} k := by
    simpa only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hk
  have htag' : c.val = vnNat.{u} (Nat.pair 4 k + 1) := by
    have h := (eval_tagConstAt_any hδω hW1 hW4 A E6 k hkE).mp htag
    simpa only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  have hφtag : codeFormula φ = tagPair 4 k := by
    rw [← tagPair_nat_succ]
    apply vnNat_injective
    rw [← hcv, htag']
  rcases eq_q_of_codeFormula_eq hφtag with ⟨ψ, hφψ, hcodeψ⟩
  subst hφψ
  have hψ : WellScoped (dn + 1) ψ = true := by simpa [WellScoped] using hwsφ
  have hdV : d.val = vnNat.{u} dn := by
    simpa only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hdv
  have hsucc' : ∀ z : RankModel δ, z.val ∈ d1.val ↔
      z.val ∈ d.val ∨ z = d := by
    have h := (eval_succAt_any rankMem hW5 hW0 A E6).mp hsucc
    simp only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at h
    simpa only [rankMem] using h
  have hd1val : d1.val = vnNat.{u} (dn + 1) :=
    succAt_rank_eq_of_iff hδω hdV hsucc'
  have hEnvI1 : IsEnvGraph (ZFSet.vonNeumann β) dn e.val := by
    have h := (eval_isEnvGraphAt_any hβ hδ3 hM6 hW5 hW2 A E6 dn
      (by simp only [E6, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E6, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hdv)).mp hEnvE
    simpa only [E6, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  rcases (isEnvGraph_iff_exists_env hβ).mp hEnvI1 with ⟨a0, env0, he0⟩
  let pd1w : RankModel δ :=
    ⟨vnNat.{u} (Nat.pair (dn + 1) (codeFormula ψ)), vnNat_mem_ambient hδω _⟩
  let E7 : Fin (n + 7) → RankModel δ := pushEnv pd1w E6
  have hV1 : WellScopedVar (n + 7) (varAt 1) = true := varAt_wellScoped (by omega)
  have hV2 : WellScopedVar (n + 7) (varAt 2) = true := varAt_wellScoped (by omega)
  have hV0 : WellScopedVar (n + 7) (varAt 0) = true := varAt_wellScoped (by omega)
  have hV4 : WellScopedVar (n + 7) (varAt 4) = true := varAt_wellScoped (by omega)
  have hV3 : WellScopedVar (n + 7) (varAt 3) = true := varAt_wellScoped (by omega)
  let hT7 : WellScopedVar (n + 7) (liftBy 7 T) = true :=
    liftBy_wellScoped (d := n) (n := 7) hT
  have hL0 : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
      (hasPairAt_wellScoped hV4 hV3 hT7) A E7 ↔
      Eval rankMem (.q ψ) hwsφ a0 env0 := by
    apply eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 7) (d := dn)
      (pd := varAt 4) (e := varAt 3) (T := liftBy 7 T) hV4 hV3 hT7
      (φ := .q ψ) hwsφ (a := a0) (eβ := env0) (A := A) (envA := E7)
    · simp only [E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hpdv
    · simp only [E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact he0
    · simp only [E7, E6, liftBy, liftVar_eval_lower]; exact hTval
  refine ⟨pd1w, ?_, ?_, ?_⟩
  · apply (eval_natPairAt_any hδω hV1 hV2 hV0 A E7 (dn + 1) k ?_ ?_).mpr
    · simp only [E7, E6, varAt, ofNatIdx,         pd1w, hcodeψ]; rfl
    · simp only [E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hd1val
    · simp only [E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hk
  · -- forward implication
    intro hE
    have hQ : ∃ y : RankModel β, Eval rankMem ψ hψ a0 (pushEnv y env0) := by
      have h0 := hL0.mp hE
      change ∃ y : RankModel β, Eval rankMem ψ hψ a0 (pushEnv y env0) at h0
      exact h0
    rcases hQ with ⟨yβ, hyβE⟩
    let y_amb : RankModel δ := ⟨yβ.val, mem_ambient_of_mem_M hδ yβ.property⟩
    let e'_amb : RankModel δ :=
      ⟨envGraph (dn + 1) a0 (pushEnv yβ env0),
        envGraph_mem_ambient hβ hδ (d := dn + 1) a0 (pushEnv yβ env0)⟩
    let E9 : Fin (n + 9) → RankModel δ := pushEnv e'_amb (pushEnv y_amb E7)
    have hV8 : WellScopedVar (n + 9) (varAt 8) = true := varAt_wellScoped (by omega)
    have hV6 : WellScopedVar (n + 9) (varAt 6) = true := varAt_wellScoped (by omega)
    have hV5 : WellScopedVar (n + 9) (varAt 5) = true := varAt_wellScoped (by omega)
    have hV9_1 : WellScopedVar (n + 9) (varAt 1) = true := varAt_wellScoped (by omega)
    have hV9_0 : WellScopedVar (n + 9) (varAt 0) = true := varAt_wellScoped (by omega)
    have hV9_2 : WellScopedVar (n + 9) (varAt 2) = true := varAt_wellScoped (by omega)
    let hT9 : WellScopedVar (n + 9) (liftBy 9 T) = true :=
      liftBy_wellScoped (d := n) (n := 9) hT
    let hM9 : WellScopedVar (n + 9) (liftBy 9 M) = true :=
      liftBy_wellScoped (d := n) (n := 9) hM
    refine ⟨y_amb, e'_amb, ?_, ?_, ?_⟩
    · simp only [varAt, ofNatIdx, liftBy, liftVar_eval_lower,
        evalVar_bound_succ', evalVar_bound_zero', rankMem]
      rw [hMβ]
      simpa only [y_amb] using yβ.property
    · apply (eval_isPushEnvAt_any hβ hδ3 hM9 hV8 hV5 hV9_1 hV9_0
        (A := A) (env := E9) (n := dn)
        (by simp only [E9, E7, E6, liftBy, liftVar_eval_lower]; exact hMβ)
        (by simp only [E9, E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact hdv)).mpr
      have hEv2 : (EvalVar (varAt 5) hV5 A E9).val = e.val := by
        simp only [E9, E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']
      have hEv1 : (EvalVar (varAt 1) hV9_1 A E9).val = y_amb.val := by
        simp only [E9, E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']
      have hEv0 : (EvalVar (varAt 0) hV9_0 A E9).val = e'_amb.val := by
        simp only [E9, E7, E6, varAt, ofNatIdx,           evalVar_bound_zero']
      rw [hEv2, hEv1, hEv0]
      simpa only [he0, y_amb, e'_amb] using isPushEnv_envGraph (β := β) a0 env0 yβ
    · apply (eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 9) (d := dn + 1)
        (pd := varAt 2) (e := varAt 0) (T := liftBy 9 T) hV9_2 hV9_0 hT9
        (φ := ψ) hψ (a := a0) (eβ := pushEnv yβ env0)
        (A := A) (envA := E9)
        (hpdv := by
          simp only [E9, E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
            pd1w, hcodeψ]; rfl)
        (hev := by
          simp only [E9, E7, E6, varAt, ofNatIdx,             e'_amb]; rfl)
        (hTv := by
          simp only [E9, E7, E6, liftBy, liftVar_eval_lower]; exact hTval)).mpr hyβE
  · -- backward implication
    intro hEx
    rcases hEx with ⟨y, e', hyM, hpushE, hpairE⟩
    let E9 : Fin (n + 9) → RankModel δ := pushEnv e' (pushEnv y E7)
    have hV8 : WellScopedVar (n + 9) (varAt 8) = true := varAt_wellScoped (by omega)
    have hV5 : WellScopedVar (n + 9) (varAt 5) = true := varAt_wellScoped (by omega)
    have hV9_1 : WellScopedVar (n + 9) (varAt 1) = true := varAt_wellScoped (by omega)
    have hV9_0 : WellScopedVar (n + 9) (varAt 0) = true := varAt_wellScoped (by omega)
    have hV9_2 : WellScopedVar (n + 9) (varAt 2) = true := varAt_wellScoped (by omega)
    let hT9 : WellScopedVar (n + 9) (liftBy 9 T) = true :=
      liftBy_wellScoped (d := n) (n := 9) hT
    let hM9 : WellScopedVar (n + 9) (liftBy 9 M) = true :=
      liftBy_wellScoped (d := n) (n := 9) hM
    have hyM' : y.val ∈ (EvalVar M hM A env).val := by
      simp only [varAt, ofNatIdx, liftBy, liftVar_eval_lower,
        evalVar_bound_succ', evalVar_bound_zero', rankMem] at hyM
      exact hyM
    have hyV : y.val ∈ ZFSet.vonNeumann β := by
      rw [hMβ] at hyM'
      exact hyM'
    let yβ : RankModel β := ⟨y.val, hyV⟩
    have hpush : IsPushEnv (ZFSet.vonNeumann β) dn e.val y.val e'.val := by
      have h := (eval_isPushEnvAt_any hβ hδ3 hM9 hV8 hV5 hV9_1 hV9_0
        (A := A) (env := E9) (n := dn)
        (by simp only [E9, E7, E6, liftBy, liftVar_eval_lower]; exact hMβ)
        (by simp only [E9, E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact hdv)).mp hpushE
      simpa only [E9, E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero'] using h
    have hpush' : IsPushEnv (ZFSet.vonNeumann β) dn (envGraph dn a0 env0) y.val e'.val := by
      simpa only [he0] using hpush
    rcases (isPushEnv_envGraph_iff hβ hyV).mp hpush' with ⟨a', env', hE, hE'⟩
    have hEeq : envGraph dn a0 env0 = envGraph dn a' env' := by simpa only [he0] using hE
    rcases envGraph_injective hEeq with ⟨rfl, rfl⟩
    have hpairψ : Eval rankMem ψ hψ a0 (pushEnv yβ env0) :=
      (eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 9) (d := dn + 1)
        (pd := varAt 2) (e := varAt 0) (T := liftBy 9 T) hV9_2 hV9_0 hT9
        (φ := ψ) hψ (a := a0) (eβ := pushEnv yβ env0)
        (A := A) (envA := E9)
        (hpdv := by
          simp only [E9, E7, E6, varAt, ofNatIdx, evalVar_bound_succ',
            pd1w, hcodeψ]; rfl)
        (hev := by
          simp only [E9, E7, E6, varAt, ofNatIdx,             evalVar_bound_zero']
          exact hE')
        (hTv := by
          simp only [E9, E7, E6, liftBy, liftVar_eval_lower]; exact hTval)).mp hpairE
    apply hL0.mpr
    change ∃ y : RankModel β, Eval rankMem ψ hψ a0 (pushEnv y env0)
    exact ⟨yβ, hpairψ⟩

private theorem eval_satClauseMemAt_truthSet {β δ : Ordinal.{u}}
    (hβ : Ordinal.omega0 ≤ β) (hδ : β + 6 ≤ δ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTval : (EvalVar T hT A env).val = truthSet β hβ) :
    Eval rankMem (satClauseMemAt R_ws M T)
      (satClauseMemAt_wellScoped hws hM hT) A env := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  simp only [satClauseMemAt, allN, allF, impF, iffF, Eval, not_exists, not_forall,
    not_not, not_and]
  intro d c pd e u v p hwsE hEnvE hfu hfv hfp hnp htag
  let E7 : Fin (n + 7) → RankModel δ :=
    pushEnv p (pushEnv v (pushEnv u (pushEnv e (pushEnv pd
      (pushEnv c (pushEnv d env))))))
  have hW6 : WellScopedVar (n + 7) (varAt 6) = true := varAt_wellScoped (by omega)
  have hW5 : WellScopedVar (n + 7) (varAt 5) = true := varAt_wellScoped (by omega)
  have hW4 : WellScopedVar (n + 7) (varAt 4) = true := varAt_wellScoped (by omega)
  have hW3 : WellScopedVar (n + 7) (varAt 3) = true := varAt_wellScoped (by omega)
  have hW2 : WellScopedVar (n + 7) (varAt 2) = true := varAt_wellScoped (by omega)
  have hW1 : WellScopedVar (n + 7) (varAt 1) = true := varAt_wellScoped (by omega)
  have hW0 : WellScopedVar (n + 7) (varAt 0) = true := varAt_wellScoped (by omega)
  let hM7 : WellScopedVar (n + 7) (liftBy 7 M) = true :=
    liftBy_wellScoped (d := n) (n := 7) hM
  let hT7 : WellScopedVar (n + 7) (liftBy 7 T) = true :=
    liftBy_wellScoped (d := n) (n := 7) hT
  have hwsC := (eval_wsPairAt_truthSet_iff hβ hδ hws hrep hW6 hW5 hW4 A E7).mp hwsE
  simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hwsC
  rcases hwsC with ⟨dn, φ, hdv, hcv, hpdv, hwsφ⟩
  have hfu' := (eval_isFiniteOrdAt_any hW2 A E7).mp hfu
  simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hfu'
  rcases hfu' with ⟨i, hi⟩
  have hiE : (EvalVar (varAt 2) hW2 A E7).val = vnNat.{u} i := by
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hi
  have hfv' := (eval_isFiniteOrdAt_any hW1 A E7).mp hfv
  simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] at hfv'
  rcases hfv' with ⟨j, hj⟩
  have hjE : (EvalVar (varAt 1) hW1 A E7).val = vnNat.{u} j := by
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hj
  have hfp' := (eval_isFiniteOrdAt_any hW0 A E7).mp hfp
  simp only [E7, varAt, ofNatIdx, evalVar_bound_zero'] at hfp'
  rcases hfp' with ⟨l, hl⟩
  have hnpE : (EvalVar (varAt 0) hW0 A E7).val = vnNat.{u} (Nat.pair i j) := by
    have h := (eval_natPairAt_any hδω hW2 hW1 hW0 A E7 i j hiE hjE).mp hnp
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  have htag' : c.val = vnNat.{u} (Nat.pair 1 (Nat.pair i j) + 1) := by
    have h := (eval_tagConstAt_any hδω hW0 hW5 A E7 (Nat.pair i j) hnpE).mp htag
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  have hφtag : codeFormula φ = tagPair 1 (Nat.pair i j) := by
    rw [← tagPair_nat_succ]
    apply vnNat_injective
    rw [← hcv, htag']
  have hφe : φ = .m (decodeVar i) (decodeVar j) := eq_m_of_codeFormula_eq hφtag
  subst hφe
  have hui : WellScopedVar dn (decodeVar i) = true := by
    have h := hwsφ
    simp only [WellScoped, Bool.and_eq_true] at h
    exact h.1
  have huj : WellScopedVar dn (decodeVar j) = true := by
    have h := hwsφ
    simp only [WellScoped, Bool.and_eq_true] at h
    exact h.2
  have hEnvI1 : IsEnvGraph (ZFSet.vonNeumann β) dn e.val := by
    have h := (eval_isEnvGraphAt_any hβ hδ3 hM7 hW6 hW3 A E7 dn
      (by simp only [E7, liftBy, liftVar_eval_lower]; exact hMβ)
      (by simp only [E7, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero']; exact hdv)).mp hEnvE
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
  rcases (isEnvGraph_iff_exists_env hβ).mp hEnvI1 with ⟨a0, env0, he0⟩
  have hpdvE : (EvalVar (varAt 4) hW4 A E7).val =
      vnNat.{u} (Nat.pair dn (codeFormula (.m (decodeVar i) (decodeVar j)))) := by
    simpa only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using hpdv
  have heE : (EvalVar (varAt 3) hW3 A E7).val = envGraph dn a0 env0 := by
    simp only [E7, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero']
    exact he0
  have hTvE : (EvalVar (liftBy 7 T) hT7 A E7).val = truthSet β hβ := by
    simp only [E7, liftBy, liftVar_eval_lower]
    exact hTval
  have hL : Eval rankMem (hasPairAt (varAt 4) (varAt 3) (liftBy 7 T))
      (hasPairAt_wellScoped hW4 hW3 hT7) A E7 ↔
      Eval rankMem (.m (decodeVar i) (decodeVar j)) hwsφ a0 env0 :=
    eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 7) (d := dn)
      (pd := varAt 4) (e := varAt 3) (T := liftBy 7 T) hW4 hW3 hT7
      (φ := .m (decodeVar i) (decodeVar j)) hwsφ (a := a0) (eβ := env0)
      (A := A) (envA := E7) hpdvE heE hTvE
  have hEqChar := graph_mem_iff_val_mem (β := β) (δ := δ) hβ hδ3 hui huj a0 env0
  have hEqChar' : (∃ x y : RankModel δ, x.val ∈ ZFSet.vonNeumann β ∧
        y.val ∈ ZFSet.vonNeumann β ∧
        ZFSet.pair (vnNat.{u} i) x.val ∈ envGraph dn a0 env0 ∧
        ZFSet.pair (vnNat.{u} j) y.val ∈ envGraph dn a0 env0 ∧ x.val ∈ y.val) ↔
      (EvalVar (decodeVar i) hui a0 env0).val ∈
        (EvalVar (decodeVar j) huj a0 env0).val := by
    simpa only [codeVar_decodeVar] using hEqChar
  have hAtom : Eval rankMem (.m (decodeVar i) (decodeVar j)) hwsφ a0 env0 ↔
      (EvalVar (decodeVar i) hui a0 env0).val ∈
        (EvalVar (decodeVar j) huj a0 env0).val := by
    change rankMem (EvalVar (decodeVar i) hui a0 env0)
      (EvalVar (decodeVar j) huj a0 env0) ↔ _
    rfl
  have hRchar : Eval rankMem (memRhsAt (liftBy 7 M) (varAt 3) (varAt 2) (varAt 1))
      (memRhsAt_wellScoped hM7 hW3 hW2 hW1) A E7 ↔
      ∃ x y : RankModel δ, x.val ∈ ZFSet.vonNeumann β ∧
        y.val ∈ ZFSet.vonNeumann β ∧
        ZFSet.pair (vnNat.{u} i) x.val ∈ e.val ∧
        ZFSet.pair (vnNat.{u} j) y.val ∈ e.val ∧ x.val ∈ y.val := by
    rw [eval_memRhsAt_any (d := n + 7) (M := liftBy 7 M) (e := varAt 3)
      (u := varAt 2) (v := varAt 1)
      (hM := hM7) (he := hW3) (hu := hW2) (hv := hW1) A E7]
    simp only [E7, varAt, ofNatIdx, liftBy, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero', hMβ, hi, hj]
  have hR : Eval rankMem (memRhsAt (liftBy 7 M) (varAt 3) (varAt 2) (varAt 1))
      (memRhsAt_wellScoped hM7 hW3 hW2 hW1) A E7 ↔
      Eval rankMem (.m (decodeVar i) (decodeVar j)) hwsφ a0 env0 := by
    rw [hRchar, hAtom, ← hEqChar']
    constructor
    · rintro ⟨x, y, hx, hy, hx1, hy2, hxy⟩
      exact ⟨x, y, hx, hy, by simpa only [he0] using hx1, by simpa only [he0] using hy2, hxy⟩
    · rintro ⟨x, y, hx, hy, hx1, hy2, hxy⟩
      exact ⟨x, y, hx, hy, by simpa only [← he0] using hx1,
        by simpa only [← he0] using hy2, hxy⟩
  rw [hL, hR]
  exact ⟨fun h => h, fun h => h⟩

theorem eval_isSatTableAt_truthSet {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M T : Var} (hM : WellScopedVar n M = true) (hT : WellScopedVar n T = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    (hTval : (EvalVar T hT A env).val = truthSet β hβ) :
    Eval rankMem (isSatTableAt R_ws M T)
      (isSatTableAt_wellScoped hws hM hT) A env := by
  simp only [isSatTableAt, Eval]
  exact ⟨eval_satDomainCleanAt_truthSet hβ hδ hws hrep hM hT A env hMβ hTval,
    eval_satClauseEqAt_truthSet hβ hδ hws hrep hM hT A env hMβ hTval,
    eval_satClauseMemAt_truthSet hβ hδ hws hrep hM hT A env hMβ hTval,
    eval_satClauseNegAt_truthSet hβ hδ hws hrep hM hT A env hMβ hTval,
    eval_satClauseConjAt_truthSet hβ hδ hws hrep hM hT A env hMβ hTval,
    eval_satClauseQuantAt_truthSet hβ hδ hws hrep hM hT A env hMβ hTval⟩


/-! ## Satisfaction of general codes -/

theorem eval_satAt_iff {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    {d : ℕ} {φ : Formula} (hφ : WellScoped d φ = true)
    (a : RankModel β) (eβ : Fin d → RankModel β)
    (hDv : (EvalVar D hD A env).val = vnNat.{u} d)
    (hCv : (EvalVar C hC A env).val = vnNat.{u} (codeFormula φ))
    (hEv : (EvalVar E hE A env).val = envGraph d a eβ) :
    Eval rankMem (satAt R_ws M D C E) (satAt_wellScoped hws hM hD hC hE) A env ↔
      Eval rankMem φ hφ a eβ := by
  classical
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  simp only [satAt, Eval]
  constructor
  · rintro ⟨hfdE, hfcE, T, hSatE, pd, hnpE, hhpE⟩
    let E2 : Fin (n + 2) → RankModel δ := pushEnv pd (pushEnv T env)
    have hpdval : pd.val = vnNat.{u} (Nat.pair d (codeFormula φ)) := by
      have h := (eval_natPairAt_any hδω
        (liftVar_wellScoped (liftVar_wellScoped hD))
        (liftVar_wellScoped (liftVar_wellScoped hC))
        (var_zero_ws (n + 1)) A E2 d (codeFormula φ)
        (by simp only [E2, liftVar_eval_lower]; exact hDv)
        (by simp only [E2, liftVar_eval_lower]; exact hCv)).mp hnpE
      simpa only [E2, varAt, ofNatIdx, evalVar_bound_succ',
        evalVar_bound_zero'] using h
    have hmem : ZFSet.pair pd.val (envGraph d a eβ) ∈ T.val := by
      have h := (eval_hasPairAt_any (d := n + 2) (pd := .b .z)
        (e := liftVar (liftVar E)) (T := varAt 1)
        (var_zero_ws (n + 1))
        (liftVar_wellScoped (liftVar_wellScoped hE))
        (varAt_wellScoped (d := n + 2) (k := 1) (by omega)) A E2).mp hhpE
      simp only [E2, liftVar_eval_lower, varAt, ofNatIdx,
        evalVar_bound_succ', evalVar_bound_zero'] at h
      simpa only [hEv] using h
    have hpairMem : ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula φ)))
        (envGraph d a eβ) ∈ T.val := by
      simpa only [hpdval] using hmem
    have hpairMem' : ZFSet.pair (vnNat.{u} (Nat.pair d (codeFormula φ)))
        (envGraph d a eβ) ∈
        (EvalVar (.b .z) (var_zero_ws n) A (pushEnv T env)).val := by
      simpa only [evalVar_bound_zero'] using hpairMem
    exact (eval_isSatTableAt_mem_iff hβ hδ hws hrep (liftVar_wellScoped hM)
      (var_zero_ws n) A (pushEnv T env)
      (by simp only [liftVar_eval_lower]; exact hMβ) hSatE hφ a eβ).mp hpairMem'
  · intro hEφ
    let T0 : RankModel δ :=
      ⟨truthSet β hβ, (ZFSet.vonNeumann_subset_of_le hδ) (truthSet_mem_vonNeumann β hβ)⟩
    let pd0 : RankModel δ :=
      ⟨vnNat.{u} (Nat.pair d (codeFormula φ)), vnNat_mem_ambient hδω _⟩
    let E2 : Fin (n + 2) → RankModel δ := pushEnv pd0 (pushEnv T0 env)
    have hfd : Eval rankMem (isFiniteOrdAt D) (isFiniteOrdAt_wellScoped hD) A env := by
      rw [eval_isFiniteOrdAt_any hD A env]
      exact ⟨d, hDv⟩
    have hfc : Eval rankMem (isFiniteOrdAt C) (isFiniteOrdAt_wellScoped hC) A env := by
      rw [eval_isFiniteOrdAt_any hC A env]
      exact ⟨codeFormula φ, hCv⟩
    have hSatT : Eval rankMem (isSatTableAt R_ws (liftVar M) (.b .z))
        (isSatTableAt_wellScoped hws (liftVar_wellScoped hM) (var_zero_ws n)) A (pushEnv T0 env) :=
      eval_isSatTableAt_truthSet hβ hδ hws hrep (liftVar_wellScoped hM)
        (var_zero_ws n) A (pushEnv T0 env)
        (by simp only [liftVar_eval_lower]; exact hMβ)
        (by
          show (EvalVar (.b .z) (var_zero_ws n) A (pushEnv T0 env)).val = truthSet β hβ
          rw [evalVar_bound_zero'])
    have hnpE : Eval rankMem (natPairAt (liftVar (liftVar D)) (liftVar (liftVar C)) (.b .z))
        (natPairAt_relWellScoped2 (liftVar_wellScoped (liftVar_wellScoped hD))
          (liftVar_wellScoped (liftVar_wellScoped hC)) (var_zero_ws (n + 1))) A E2 := by
      apply (eval_natPairAt_any hδω
        (liftVar_wellScoped (liftVar_wellScoped hD))
        (liftVar_wellScoped (liftVar_wellScoped hC))
        (var_zero_ws (n + 1)) A E2 d (codeFormula φ) ?_ ?_).mpr
      · simp only [E2, pd0,          ]; rfl
      · simp only [E2, liftVar_eval_lower]; exact hDv
      · simp only [E2, liftVar_eval_lower]; exact hCv
    have hhpE : Eval rankMem (hasPairAt (.b .z) (liftVar (liftVar E)) (.b (.s .z)))
        (hasPairAt_wellScoped (var_zero_ws (n + 1))
          (liftVar_wellScoped (liftVar_wellScoped hE))
          (varAt_wellScoped (d := n + 2) (k := 1) (by omega))) A E2 := by
      apply (eval_hasPairAt_truthSet_iff (hβ := hβ) (n := n + 2) (d := d)
        (pd := .b .z) (e := liftVar (liftVar E)) (T := varAt 1)
        (var_zero_ws (n + 1)) (liftVar_wellScoped (liftVar_wellScoped hE))
        (varAt_wellScoped (d := n + 2) (k := 1) (by omega))
        (φ := φ) hφ (a := a) (eβ := eβ) (A := A) (envA := E2)
        (hpdv := by
          simp only [E2, pd0,            ]; rfl)
        (hev := by
          simp only [E2, liftVar_eval_lower]; exact hEv)
        (hTv := by
          simp only [E2, varAt, ofNatIdx, evalVar_bound_succ',
            T0]; rfl)).mpr hEφ
    exact ⟨hfd, hfc, T0, hSatT, pd0, hnpE, hhpE⟩

/-! ## Invalid codes and depth-zero satisfaction -/

theorem eval_satAt_of_invalid_false {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    {d c : ℕ} (hDv : (EvalVar D hD A env).val = vnNat.{u} d)
    (hCv : (EvalVar C hC A env).val = vnNat.{u} c)
    (hinv : wellScopedCode d c = 0) :
    ¬ Eval rankMem (satAt R_ws M D C E) (satAt_wellScoped hws hM hD hC hE) A env := by
  classical
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  intro hE
  simp only [satAt, Eval] at hE
  rcases hE with ⟨hfdE, hfcE, T, hSatE, pd, hnpE, hhpE⟩
  let E2 : Fin (n + 2) → RankModel δ := pushEnv pd (pushEnv T env)
  have hpdval : pd.val = vnNat.{u} (Nat.pair d c) := by
    have h := (eval_natPairAt_any hδω
      (liftVar_wellScoped (liftVar_wellScoped hD))
      (liftVar_wellScoped (liftVar_wellScoped hC))
      (var_zero_ws (n + 1)) A E2 d c
      (by simp only [E2, liftVar_eval_lower]; exact hDv)
      (by simp only [E2, liftVar_eval_lower]; exact hCv)).mp hnpE
    simpa only [E2, varAt, ofNatIdx, evalVar_bound_succ',
      evalVar_bound_zero'] using h
  have hmem : ZFSet.pair (vnNat.{u} (Nat.pair d c))
      (EvalVar E hE A env).val ∈ T.val := by
    have h := (eval_hasPairAt_any (d := n + 2) (pd := .b .z)
      (e := liftVar (liftVar E)) (T := varAt 1)
      (var_zero_ws (n + 1))
      (liftVar_wellScoped (liftVar_wellScoped hE))
      (varAt_wellScoped (d := n + 2) (k := 1) (by omega)) A E2).mp hhpE
    simp only [E2, varAt, ofNatIdx, liftVar_eval_lower,
      evalVar_bound_succ', evalVar_bound_zero'] at h
    rwa [hpdval] at h
  have hTval : (EvalVar (.b .z) (var_zero_ws n) A (pushEnv T env)).val =
      truthSet β hβ :=
    eval_isSatTableAt_unique hβ hδ hws hrep (liftVar_wellScoped hM)
      (var_zero_ws n) A (pushEnv T env)
      (by simp only [liftVar_eval_lower]; exact hMβ) hSatE
  have hTval' : T.val = truthSet β hβ := by
    have h0 : (EvalVar (.b .z) (var_zero_ws n) A (pushEnv T env)).val = T.val := by
      rw [evalVar_bound_zero']
    rw [← h0]
    exact hTval
  have hmemT : ZFSet.pair (vnNat.{u} (Nat.pair d c))
      (EvalVar E hE A env).val ∈ truthSet β hβ := by
    rwa [hTval'] at hmem
  rcases (mem_truthSet_iff.mp hmemT) with ⟨d', φ, hwsφ, a', e', heq, hEv⟩
  have hpinj := ZFSet.pair_inj.mp heq
  have hvn : vnNat.{u} (Nat.pair d c) = vnNat.{u} (Nat.pair d' (codeFormula φ)) := hpinj.1
  have hpair := vnNat_injective hvn
  obtain ⟨hd, hc⟩ := Nat.pair_eq_pair.mp hpair
  subst d'
  have hwc : wellScopedCode d c = 1 := by
    rw [hc, wellScopedCode_codeFormula]
    simp [hwsφ]
  rw [hinv] at hwc
  exact absurd hwc (by decide)

theorem eval_satZeroAt_iff {β δ : Ordinal.{u}} (hβ : Ordinal.omega0 ≤ β)
    (hδ : β + 6 ≤ δ) {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M C Avar : Var} (hM : WellScopedVar n M = true)
    (hC : WellScopedVar n C = true) (hA : WellScopedVar n Avar = true)
    (Amodel : RankModel δ) (env : Fin n → RankModel δ)
    (hMβ : (EvalVar M hM Amodel env).val = ZFSet.vonNeumann β)
    {φ : Formula} (hφ : WellScoped 0 φ = true)
    (a : RankModel β)
    (hCv : (EvalVar C hC Amodel env).val = vnNat.{u} (codeFormula φ))
    (hAv : (EvalVar Avar hA Amodel env).val = a.val) :
    Eval rankMem (satZeroAt R_ws M C Avar) (satZeroAt_wellScoped hws hM hC hA) Amodel env ↔
      Eval rankMem φ hφ a Fin.elim0 := by
  classical
  have hδ3 : β + 3 ≤ δ := le_trans (ord_add_three_le_six β) hδ
  have hδω : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hβ hδ
  simp only [satZeroAt, Eval]
  constructor
  · rintro ⟨d, hzero, hfinite, e, hEnv, ⟨p, hpM, hkp⟩, hSat⟩
    let E2 : Fin (n + 2) → RankModel δ := pushEnv e (pushEnv d env)
    let E3 : Fin (n + 3) → RankModel δ := pushEnv p E2
    have hd0 : d.val = vnNat.{u} 0 := by
      have h := (eval_zeroAt_any (v := .b .z) (d := n + 1) (var_zero_ws n)
        Amodel (pushEnv d env)).mp hzero
      simp only [evalVar_bound_zero'] at h
      simpa only [vnNat_zero] using h
    have hW1 : WellScopedVar (n + 2) (varAt 1) = true := varAt_wellScoped (by omega)
    have hW0 : WellScopedVar (n + 2) (varAt 0) = true := varAt_wellScoped (by omega)
    have hEnvI : IsEnvGraph (ZFSet.vonNeumann β) 0 e.val := by
      have h := (eval_isEnvGraphAt_any hβ hδ3
        (liftVar_wellScoped (liftVar_wellScoped hM))
        hW1 hW0 Amodel E2 0
        (by simp only [E2, liftVar_eval_lower]; exact hMβ)
        (by simp only [E2, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact hd0)).mp hEnv
      simpa only [E2, varAt, ofNatIdx, evalVar_bound_succ', evalVar_bound_zero'] using h
    rcases (isEnvGraph_iff_exists_env hβ).mp hEnvI with ⟨a', env', he'⟩
    have henv' : env' = Fin.elim0 := funext (fun i => Fin.elim0 i)
    have hpval : p.val = ZFSet.pair (vnNat.{u} 0) a'.val := by
      have h := hpM
      simp only [evalVar_bound_succ',
        evalVar_bound_zero', rankMem] at h
      rw [he'] at h
      rcases (mem_envGraph_iff.mp h) with h0 | ⟨i, -⟩
      · simpa only [henv'] using h0
      · exact Fin.elim0 i
    have hpa : p.val = ZFSet.pair d.val a.val := by
      have h := (eval_kpairAt_any (d := n + 3) (p := .b .z)
        (a := .b (.s (.s .z))) (b := liftVar (liftVar (liftVar Avar)))
        (var_zero_ws (n + 2))
        (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hA)))
        Amodel E3).mp hkp
      simp only [E3, E2, liftVar_eval_lower,
        evalVar_bound_succ', evalVar_bound_zero'] at h
      rw [hAv] at h
      exact isKuratowskiPair_iff.mp h
    have ha' : a' = a := by
      have hpi := ZFSet.pair_inj.mp (hpval.symm.trans hpa)
      exact Subtype.ext hpi.2
    have hefin : e.val = envGraph 0 a Fin.elim0 := by
      have h := he'
      rw [ha'] at h
      simpa only [henv'] using h
    have hEval := (eval_satAt_iff hβ hδ hws hrep
      (liftVar_wellScoped (liftVar_wellScoped hM)) hW1
      (liftVar_wellScoped (liftVar_wellScoped hC)) hW0 Amodel E2
      (by simp only [E2, liftVar_eval_lower]; exact hMβ) (φ := φ) hφ a Fin.elim0
      (hDv := by
        simp only [E2, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; exact hd0)
      (hCv := by
        simp only [E2, liftVar_eval_lower]; exact hCv)
      (hEv := by
        simp only [E2, varAt, ofNatIdx,           evalVar_bound_zero']; exact hefin)).mp hSat
    exact hEval
  · intro hEval
    let d0 : RankModel δ := ⟨vnNat.{u} 0, vnNat_mem_ambient hδω 0⟩
    let e0 : RankModel δ :=
      ⟨envGraph 0 a Fin.elim0, envGraph_mem_ambient hβ hδ (d := 0) a Fin.elim0⟩
    have hp0mem : ZFSet.pair (vnNat.{u} 0) a.val ∈ ZFSet.vonNeumann δ := by
      have hmem := pair_zero_mem_envGraph (β := β) a Fin.elim0
      have he0V : envGraph 0 a Fin.elim0 ∈ ZFSet.vonNeumann δ := by
        simpa only [e0] using e0.property
      exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem he0V hmem
    let p0 : RankModel δ := ⟨ZFSet.pair (vnNat.{u} 0) a.val, hp0mem⟩
    let E2 : Fin (n + 2) → RankModel δ := pushEnv e0 (pushEnv d0 env)
    let E3 : Fin (n + 3) → RankModel δ := pushEnv p0 E2
    refine ⟨d0, ?_, ?_, e0, ?_, ⟨p0, ?_, ?_⟩, ?_⟩
    · apply (eval_zeroAt_any (v := .b .z) (d := n + 1) (var_zero_ws n)
        Amodel (pushEnv d0 env)).mpr
      show (EvalVar (.b .z) (var_zero_ws n) Amodel (pushEnv d0 env)).val = ∅
      rw [evalVar_bound_zero']
      change vnNat.{u} 0 = ∅
      exact vnNat_zero
    · apply (eval_isFiniteOrdAt_any (liftVar_wellScoped hC)
        Amodel (pushEnv d0 env)).mpr
      refine ⟨codeFormula φ, ?_⟩
      simp only [liftVar_eval_lower]
      exact hCv
    · apply (eval_isEnvGraphAt_any hβ hδ3
        (liftVar_wellScoped (liftVar_wellScoped hM))
        (varAt_wellScoped (d := n + 2) (k := 1) (by omega))
        (varAt_wellScoped (d := n + 2) (k := 0) (by omega))
        Amodel E2 0
        (by simp only [E2, liftVar_eval_lower]; exact hMβ)
        (by simp only [E2, varAt, ofNatIdx, evalVar_bound_succ',
          evalVar_bound_zero']; rfl)).mpr
      change IsEnvGraph (ZFSet.vonNeumann β) 0 e0.val
      simpa only [e0] using isEnvGraph_envGraph (β := β) a Fin.elim0
    · change p0.val ∈ e0.val
      simpa only [p0, e0] using pair_zero_mem_envGraph (β := β) a Fin.elim0
    · apply (eval_kpairAt_any (d := n + 3) (p := .b .z)
        (a := .b (.s (.s .z))) (b := liftVar (liftVar (liftVar Avar)))
        (var_zero_ws (n + 2))
        (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hA)))
        Amodel E3).mpr
      simp only [E3, E2, liftVar_eval_lower,
        evalVar_bound_succ', evalVar_bound_zero']
      rw [hAv]
      exact isKuratowskiPair_iff.mpr rfl
    · apply (eval_satAt_iff hβ hδ hws hrep
        (liftVar_wellScoped (liftVar_wellScoped hM))
        (varAt_wellScoped (d := n + 2) (k := 1) (by omega))
        (liftVar_wellScoped (liftVar_wellScoped hC))
        (varAt_wellScoped (d := n + 2) (k := 0) (by omega))
        Amodel E2
        (by simp only [E2, liftVar_eval_lower]; exact hMβ) (φ := φ) hφ a Fin.elim0
        (hDv := by
          simp only [E2, varAt, ofNatIdx, evalVar_bound_succ',
            evalVar_bound_zero']; rfl)
        (hCv := by
          simp only [E2, liftVar_eval_lower]; exact hCv)
        (hEv := by
          simp only [E2, varAt, ofNatIdx,             e0]; rfl)).mpr hEval

/-! ## Unparameterized satisfaction and the `V_{γ+ω}` specialization -/

/-- The uniform semantic equivalence delivered by a well-scopedness builder. -/
def SatAtSemantics (R_ws : RelBuilder) (hws : RelWellScoped R_ws) : Prop :=
  ∀ {β δ : Ordinal.{u}} (_hβ : Ordinal.omega0 ≤ β) (_hδ : β + 6 ≤ δ)
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (A : RankModel δ) (env : Fin n → RankModel δ)
    (_hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann β)
    {d : ℕ} {φ : Formula} (hφ : WellScoped d φ = true)
    (a : RankModel β) (eβ : Fin d → RankModel β)
    (_hDv : (EvalVar D hD A env).val = vnNat.{u} d)
    (_hCv : (EvalVar C hC A env).val = vnNat.{u} (codeFormula φ))
    (_hEv : (EvalVar E hE A env).val = envGraph d a eβ),
    Eval rankMem (satAt R_ws M D C E)
      (satAt_wellScoped hws hM hD hC hE) A env ↔ Eval rankMem φ hφ a eβ

/-- The uniform semantic equivalence for the depth-zero specialization. -/
def SatZeroAtSemantics (R_ws : RelBuilder) (hws : RelWellScoped R_ws) : Prop :=
  ∀ {β δ : Ordinal.{u}} (_hβ : Ordinal.omega0 ≤ β) (_hδ : β + 6 ≤ δ)
    {n : ℕ} {M C Avar : Var} (hM : WellScopedVar n M = true)
    (hC : WellScopedVar n C = true) (hA : WellScopedVar n Avar = true)
    (Amodel : RankModel δ) (env : Fin n → RankModel δ)
    (_hMβ : (EvalVar M hM Amodel env).val = ZFSet.vonNeumann β)
    {φ : Formula} (hφ : WellScoped 0 φ = true)
    (a : RankModel β)
    (_hCv : (EvalVar C hC Amodel env).val = vnNat.{u} (codeFormula φ))
    (_hAv : (EvalVar Avar hA Amodel env).val = a.val),
    Eval rankMem (satZeroAt R_ws M C Avar)
      (satZeroAt_wellScoped hws hM hC hA) Amodel env ↔
        Eval rankMem φ hφ a Fin.elim0

/-- There is a uniform satisfaction formula: eliminate `R_ws` and `hws` using
uniform representability of `Nat.unpaired wellScopedCode`. -/
theorem exists_satAt :
    ∃ (R_ws : RelBuilder) (hws : RelWellScoped R_ws),
      RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode) ∧
        SatAtSemantics.{u} R_ws hws := by
  rcases wellScopedCode_representable.{u} with ⟨R_ws, hws, hrep⟩
  refine ⟨R_ws, hws, hrep, ?_⟩
  intro β δ hβ hδ n M D C E hM hD hC hE A env hMβ d φ hφ a eβ hDv hCv hEv
  exact eval_satAt_iff hβ hδ hws hrep hM hD hC hE A env hMβ hφ a eβ hDv hCv hEv

/-- The depth-zero version of `exists_satAt`. -/
theorem exists_satZeroAt :
    ∃ (R_ws : RelBuilder) (hws : RelWellScoped R_ws),
      RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode) ∧
        SatZeroAtSemantics.{u} R_ws hws := by
  rcases wellScopedCode_representable.{u} with ⟨R_ws, hws, hrep⟩
  refine ⟨R_ws, hws, hrep, ?_⟩
  intro β δ hβ hδ n M C Avar hM hC hA Amodel env hMβ φ hφ a hCv hAv
  exact eval_satZeroAt_iff hβ hδ hws hrep hM hC hA Amodel env hMβ hφ a hCv hAv

/-- At height `δ = γ + ω` (with `γ ≥ ω`), depth-zero satisfaction over `V_{γ+m}`
is equivalent to external evaluation in `V_{γ+m}`. -/
theorem eval_satZeroAt_vGammaOmega_iff {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ) (m : ℕ)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M C Avar : Var} (hM : WellScopedVar n M = true)
    (hC : WellScopedVar n C = true) (hA : WellScopedVar n Avar = true)
    (Amodel : RankModel (γ + Ordinal.omega0)) (env : Fin n → RankModel (γ + Ordinal.omega0))
    (hMβ : (EvalVar M hM Amodel env).val =
      ZFSet.vonNeumann (γ + (m : Ordinal.{u})))
    {φ : Formula} (hφ : WellScoped 0 φ = true)
    (a : RankModel (γ + (m : Ordinal.{u})))
    (hCv : (EvalVar C hC Amodel env).val = vnNat.{u} (codeFormula φ))
    (hAv : (EvalVar Avar hA Amodel env).val = a.val) :
    Eval rankMem (satZeroAt R_ws M C Avar) (satZeroAt_wellScoped hws hM hC hA) Amodel env ↔
      Eval rankMem φ hφ a Fin.elim0 := by
  have hβ : Ordinal.omega0 ≤ γ + (m : Ordinal.{u}) :=
    hγ.trans (le_self_add (a := γ) (b := (m : Ordinal.{u})))
  have hm6 : ((m + 6 : ℕ) : Ordinal.{u}) < Ordinal.omega0 :=
    Ordinal.natCast_lt_omega0 (m + 6)
  have hm6' : (m : Ordinal.{u}) + 6 < Ordinal.omega0 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hm6
  have hlt : γ + ((m : Ordinal.{u}) + 6) < γ + Ordinal.omega0 :=
    add_lt_add_right hm6' γ
  have hδ : (γ + (m : Ordinal.{u})) + 6 ≤ γ + Ordinal.omega0 := by
    refine le_of_lt ?_
    simpa only [add_assoc] using hlt
  exact eval_satZeroAt_iff hβ hδ hws hrep hM hC hA Amodel env hMβ hφ a hCv hAv

/-! ## Directed regression tests in `V_{ω+6}` -/

private theorem wellScopedCode_eq_zero_of_ne_one (d c : ℕ)
    (h : wellScopedCode d c ≠ 1) : wellScopedCode d c = 0 := by
  unfold wellScopedCode at h ⊢
  by_cases hc : isFormulaCode c = 1 ∧ minDepthCode c ≤ d
  · simp [hc] at h
  · simp [hc]

private theorem wellScopedCode_zero_zero (d : ℕ) : wellScopedCode d 0 = 0 := by
  apply wellScopedCode_eq_zero_of_ne_one
  intro h1
  rcases (wellScopedCode_eq_one_iff d 0).mp h1 with ⟨φ, hcode, -⟩
  cases φ <;> simp [codeFormula, tagPair] at hcode

private theorem wellScopedCode_badTag (d t p : ℕ) (ht : 5 ≤ t) :
    wellScopedCode d (tagPair t p) = 0 := by
  apply wellScopedCode_eq_zero_of_ne_one
  intro h1
  rcases (wellScopedCode_eq_one_iff d (tagPair t p)).mp h1 with ⟨φ, hcode, -⟩
  have hdec := congrArg decodeFormula hcode
  rw [decodeFormula_codeFormula, decodeFormula_badTag ht] at hdec
  cases hdec

private theorem vOmegaSix_satAt_general {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (A : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    {φ : Formula} (hφ : WellScoped 0 φ = true)
    (a : RankModel Ordinal.omega0.{0}) (eβ : Fin 0 → RankModel Ordinal.omega0.{0})
    (hDv : (EvalVar D hD A env).val = vnNat.{0} 0)
    (hCv : (EvalVar C hC A env).val = vnNat.{0} (codeFormula φ))
    (hEv : (EvalVar E hE A env).val = envGraph 0 a eβ) :
    Eval rankMem (satAt R_ws M D C E) (satAt_wellScoped hws hM hD hC hE) A env ↔
      Eval rankMem φ hφ a eβ :=
  eval_satAt_iff le_rfl le_rfl hws hrep hM hD hC hE A env hMβ hφ a eβ hDv hCv hEv

theorem vOmegaSix_satAt_e {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (A : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    (a : RankModel Ordinal.omega0.{0}) (eβ : Fin 0 → RankModel Ordinal.omega0.{0})
    (hDv : (EvalVar D hD A env).val = vnNat.{0} 0)
    (hCv : (EvalVar C hC A env).val = vnNat.{0} (codeFormula (.e .x .x)))
    (hEv : (EvalVar E hE A env).val = envGraph 0 a eβ) :
    Eval rankMem (satAt R_ws M D C E) (satAt_wellScoped hws hM hD hC hE) A env ↔
      Eval rankMem (.e .x .x) (by decide) a eβ :=
  vOmegaSix_satAt_general hws hrep hM hD hC hE A env hMβ (by decide) a eβ hDv hCv hEv

theorem vOmegaSix_satAt_m {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (A : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    (a : RankModel Ordinal.omega0.{0}) (eβ : Fin 0 → RankModel Ordinal.omega0.{0})
    (hDv : (EvalVar D hD A env).val = vnNat.{0} 0)
    (hCv : (EvalVar C hC A env).val = vnNat.{0} (codeFormula (.m .x .x)))
    (hEv : (EvalVar E hE A env).val = envGraph 0 a eβ) :
    Eval rankMem (satAt R_ws M D C E) (satAt_wellScoped hws hM hD hC hE) A env ↔
      Eval rankMem (.m .x .x) (by decide) a eβ :=
  vOmegaSix_satAt_general hws hrep hM hD hC hE A env hMβ (by decide) a eβ hDv hCv hEv

theorem vOmegaSix_satAt_n {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (A : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    (a : RankModel Ordinal.omega0.{0}) (eβ : Fin 0 → RankModel Ordinal.omega0.{0})
    (hDv : (EvalVar D hD A env).val = vnNat.{0} 0)
    (hCv : (EvalVar C hC A env).val = vnNat.{0} (codeFormula (.n (.e .x .x))))
    (hEv : (EvalVar E hE A env).val = envGraph 0 a eβ) :
    Eval rankMem (satAt R_ws M D C E) (satAt_wellScoped hws hM hD hC hE) A env ↔
      Eval rankMem (.n (.e .x .x)) (by decide) a eβ :=
  vOmegaSix_satAt_general hws hrep hM hD hC hE A env hMβ (by decide) a eβ hDv hCv hEv

theorem vOmegaSix_satAt_c {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (A : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    (a : RankModel Ordinal.omega0.{0}) (eβ : Fin 0 → RankModel Ordinal.omega0.{0})
    (hDv : (EvalVar D hD A env).val = vnNat.{0} 0)
    (hCv : (EvalVar C hC A env).val = vnNat.{0} (codeFormula (.c (.e .x .x) (.e .x .x))))
    (hEv : (EvalVar E hE A env).val = envGraph 0 a eβ) :
    Eval rankMem (satAt R_ws M D C E) (satAt_wellScoped hws hM hD hC hE) A env ↔
      Eval rankMem (.c (.e .x .x) (.e .x .x)) (by decide) a eβ :=
  vOmegaSix_satAt_general hws hrep hM hD hC hE A env hMβ (by decide) a eβ hDv hCv hEv

theorem vOmegaSix_satAt_q {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (A : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar M hM A env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    (a : RankModel Ordinal.omega0.{0}) (eβ : Fin 0 → RankModel Ordinal.omega0.{0})
    (hDv : (EvalVar D hD A env).val = vnNat.{0} 0)
    (hCv : (EvalVar C hC A env).val = vnNat.{0} (codeFormula (.q (.e .x .x))))
    (hEv : (EvalVar E hE A env).val = envGraph 0 a eβ) :
    Eval rankMem (satAt R_ws M D C E) (satAt_wellScoped hws hM hD hC hE) A env ↔
      Eval rankMem (.q (.e .x .x)) (by decide) a eβ :=
  vOmegaSix_satAt_general hws hrep hM hD hC hE A env hMβ (by decide) a eβ hDv hCv hEv

theorem vOmegaSix_satZeroAt_zeroFormula_true {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M C Avar : Var} (hM : WellScopedVar n M = true)
    (hC : WellScopedVar n C = true) (hA : WellScopedVar n Avar = true)
    (Aenv : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar M hM Aenv env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    (hCv : (EvalVar C hC Aenv env).val = vnNat.{0} (codeFormula zeroFormula))
    (hAv : (EvalVar Avar hA Aenv env).val = vnNat.{0} 0) :
    Eval rankMem (satZeroAt R_ws M C Avar)
      (satZeroAt_wellScoped hws hM hC hA) Aenv env := by
  let a0 : RankModel Ordinal.omega0.{0} :=
    ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
  apply (eval_satZeroAt_iff le_rfl le_rfl hws hrep hM hC hA Aenv env hMβ
    zeroFormula_valid a0 hCv ?_).mpr
  · exact (zeroFormula_names_zero (γ := Ordinal.omega0.{0}) le_rfl).choose_spec a0 |>.mpr rfl
  · simpa only [a0] using hAv

theorem vOmegaSix_satZeroAt_zeroFormula_false {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M C Avar : Var} (hM : WellScopedVar n M = true)
    (hC : WellScopedVar n C = true) (hA : WellScopedVar n Avar = true)
    (Aenv : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar M hM Aenv env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    (hCv : (EvalVar C hC Aenv env).val = vnNat.{0} (codeFormula zeroFormula))
    (hAv : (EvalVar Avar hA Aenv env).val = vnNat.{0} 1) :
    ¬ Eval rankMem (satZeroAt R_ws M C Avar)
      (satZeroAt_wellScoped hws hM hC hA) Aenv env := by
  intro h
  let a1 : RankModel Ordinal.omega0.{0} :=
    ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩
  have hE := (eval_satZeroAt_iff le_rfl le_rfl hws hrep hM hC hA Aenv env hMβ
    zeroFormula_valid a1 hCv (by simpa only [a1] using hAv)).mp h
  have hName := (zeroFormula_names_zero (γ := Ordinal.omega0.{0}) le_rfl).choose_spec a1
  have hv : a1.val = vnNat.{0} 0 := hName.mp hE
  have h10 : (1 : ℕ) = 0 := vnNat_injective (by simpa only [a1] using hv)
  omega

theorem vOmegaSix_invalid_zero_false {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (Aenv : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar M hM Aenv env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    {d : ℕ} (hDv : (EvalVar D hD Aenv env).val = vnNat.{0} d)
    (hCv : (EvalVar C hC Aenv env).val = vnNat.{0} 0) :
    ¬ Eval rankMem (satAt R_ws M D C E)
      (satAt_wellScoped hws hM hD hC hE) Aenv env :=
  eval_satAt_of_invalid_false le_rfl le_rfl hws hrep hM hD hC hE Aenv env hMβ
    hDv hCv (wellScopedCode_zero_zero d)

theorem vOmegaSix_invalid_badTag_false {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M D C E : Var} (hM : WellScopedVar n M = true)
    (hD : WellScopedVar n D = true) (hC : WellScopedVar n C = true)
    (hE : WellScopedVar n E = true)
    (Aenv : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar M hM Aenv env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    {d : ℕ} (hDv : (EvalVar D hD Aenv env).val = vnNat.{0} d)
    (hCv : (EvalVar C hC Aenv env).val = vnNat.{0} (tagPair 5 0)) :
    ¬ Eval rankMem (satAt R_ws M D C E)
      (satAt_wellScoped hws hM hD hC hE) Aenv env :=
  eval_satAt_of_invalid_false le_rfl le_rfl hws hrep hM hD hC hE Aenv env hMβ
    hDv hCv (wellScopedCode_badTag d 5 0 (by decide))

theorem vOmegaSix_alias_satAt {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} (h : WellScopedVar n (.b .z) = true)
    (Aenv : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar (.b .z) h Aenv env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    {φ : Formula} (hφ : WellScoped 0 φ = true)
    (a : RankModel Ordinal.omega0.{0}) (eβ : Fin 0 → RankModel Ordinal.omega0.{0})
    (hDv : (EvalVar (.b .z) h Aenv env).val = vnNat.{0} 0)
    (hCv : (EvalVar (.b .z) h Aenv env).val = vnNat.{0} (codeFormula φ))
    (hEv : (EvalVar (.b .z) h Aenv env).val = envGraph 0 a eβ) :
    Eval rankMem (satAt R_ws (.b .z) (.b .z) (.b .z) (.b .z))
      (satAt_wellScoped hws h h h h) Aenv env ↔ Eval rankMem φ hφ a eβ :=
  eval_satAt_iff le_rfl le_rfl hws hrep h h h h Aenv env hMβ hφ a eβ hDv hCv hEv

theorem vOmegaSix_alias_satZeroAt {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{0} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} (h : WellScopedVar n (.b .z) = true)
    (Aenv : RankModel (Ordinal.omega0.{0} + 6))
    (env : Fin n → RankModel (Ordinal.omega0.{0} + 6))
    (hMβ : (EvalVar (.b .z) h Aenv env).val = ZFSet.vonNeumann Ordinal.omega0.{0})
    {φ : Formula} (hφ : WellScoped 0 φ = true)
    (a : RankModel Ordinal.omega0.{0})
    (hCv : (EvalVar (.b .z) h Aenv env).val = vnNat.{0} (codeFormula φ))
    (hAv : (EvalVar (.b .z) h Aenv env).val = a.val) :
    Eval rankMem (satZeroAt R_ws (.b .z) (.b .z) (.b .z))
      (satZeroAt_wellScoped hws h h h) Aenv env ↔ Eval rankMem φ hφ a Fin.elim0 :=
  eval_satZeroAt_iff le_rfl le_rfl hws hrep h h h Aenv env hMβ hφ a hCv hAv


#print axioms liftBy
#print axioms varAt
#print axioms allN
#print axioms exN
#print axioms graphValAt
#print axioms graphValAt_wellScoped
#print axioms eqRhsAt
#print axioms eqRhsAt_wellScoped
#print axioms memRhsAt
#print axioms memRhsAt_wellScoped
#print axioms hasPairAt
#print axioms hasPairAt_wellScoped
#print axioms wsPairAt
#print axioms wsPairAt_wellScoped
#print axioms satDomainCleanAt
#print axioms satClauseEqAt
#print axioms satClauseMemAt
#print axioms satClauseNegAt
#print axioms satClauseConjAt
#print axioms satClauseQuantAt
#print axioms isSatTableAt
#print axioms satAt
#print axioms satZeroAt
#print axioms satDomainCleanAt_wellScoped
#print axioms satClauseEqAt_wellScoped
#print axioms satClauseMemAt_wellScoped
#print axioms satClauseNegAt_wellScoped
#print axioms satClauseConjAt_wellScoped
#print axioms satClauseQuantAt_wellScoped
#print axioms isSatTableAt_wellScoped
#print axioms satAt_wellScoped
#print axioms satZeroAt_wellScoped
#print axioms eval_isSatTableAt_mem_iff
#print axioms eval_isSatTableAt_unique
#print axioms eval_isSatTableAt_truthSet
#print axioms eval_satAt_iff
#print axioms eval_satAt_of_invalid_false
#print axioms eval_satZeroAt_iff
#print axioms SatAtSemantics
#print axioms SatZeroAtSemantics
#print axioms exists_satAt
#print axioms exists_satZeroAt
#print axioms eval_satZeroAt_vGammaOmega_iff
#print axioms vOmegaSix_satAt_e
#print axioms vOmegaSix_satAt_m
#print axioms vOmegaSix_satAt_n
#print axioms vOmegaSix_satAt_c
#print axioms vOmegaSix_satAt_q
#print axioms vOmegaSix_satZeroAt_zeroFormula_true
#print axioms vOmegaSix_satZeroAt_zeroFormula_false
#print axioms vOmegaSix_invalid_zero_false
#print axioms vOmegaSix_invalid_badTag_false
#print axioms vOmegaSix_alias_satAt
#print axioms vOmegaSix_alias_satZeroAt

end Kether
