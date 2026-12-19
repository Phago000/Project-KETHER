/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.RankLocate
public import Kether.Uncomputability

/-!
# Uniform `+ω` single-step domination of the diagonal function

This file constructs a parameter-free object-language formula that, inside
`V_{γ+ω}`, computes the diagonal value `D_γ(n)` from the internal rank level
`V_γ`.  The uniform jump relation `jumpAt` is obtained from the rank-locating
formula `isVGammaAt`, the internal truth predicate `satZeroAt`, the length
relation `lenCode`, and the well-scopedness relation `wellScopedCode`.

The main results are the semantic closure of the four formula constructors
(`namesInAt`, `inPaddedCandAt`, `isMaxPaddedAt`, `jumpAt`), the binding-step
bridge `name_bindStep_jumpAt`, and the uniform `+ω` domination theorem
`uniform_plus_omega_domination`: there is a single threshold `C` such that
`D_γ(n) < D_{γ+ω}(n)` for every limit ordinal `γ` with `ω ≤ γ` and every
`n ≥ C`.  The proof extracts fixed relation builders `R_len` and `R_ws` once,
builds one γ-independent jump formula `toDepth1 (jumpAt R_len R_ws)`, and
applies the logarithm budget to `bindStep (binaryFormula n) R_jump`.
-/

@[expose] public section

open FirstOrder

namespace Kether

universe u

/-! ## Local syntax helpers -/

private theorem c_ws {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hφ, hψ⟩

private theorem m_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hu, hv⟩

private theorem e_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.e u v) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hu, hv⟩

private theorem q_ws {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true) :
    WellScoped d (.q φ) = true := hφ

private theorem var_zero_ws (d : ℕ) : WellScopedVar (d + 1) (.b .z) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem liftBy_wellScoped {d n : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) :
    WellScopedVar (d + n) (liftBy n v) = true := by
  induction n with
  | zero => simpa [liftBy] using hv
  | succ n ih =>
      simpa [liftBy, Nat.add_assoc] using liftVar_wellScoped ih

theorem varAt_wellScoped {d k : ℕ} (hk : k < d) :
    WellScopedVar d (varAt k) = true := by
  simp [varAt, WellScopedVar, toNat_ofNatIdx, hk]

private theorem exN_wellScoped' {d n : ℕ} {φ : Formula}
    (h : WellScoped (d + n) φ = true) :
    WellScoped d (exN n φ) = true := by
  induction n generalizing d with
  | zero => simpa [exN] using h
  | succ n ih =>
      have h' : WellScoped ((d + 1) + n) φ = true := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      simpa [exN, WellScoped] using ih (d := d + 1) h'

/-! ## Naming in `V_γ` -/

/-- `namesInAt R_ws M C K` says that `C` is a well-scoped depth-zero formula code
whose unique value in `V_γ = M` is `K`. -/
def namesInAt (R_ws : RelBuilder) (M C K : Var) : Formula :=
  exN 2
    (.c (zeroAt (varAt 1))
      (.c (wsPairAt R_ws (varAt 1) (liftBy 2 C) (varAt 0))
        (.c (.m (liftBy 2 K) (liftBy 2 M))
          (allF (impF (.m (.b .z) (liftBy 3 M))
            (iffF (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z))
              (.e (.b .z) (liftBy 3 K))))))))

theorem namesInAt_wellScoped {n : ℕ} {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    {M C K : Var} (hM : WellScopedVar n M = true)
    (hC : WellScopedVar n C = true) (hK : WellScopedVar n K = true) :
    WellScoped n (namesInAt R_ws M C K) = true := by
  unfold namesInAt
  apply exN_wellScoped'
  apply c_ws
  · exact zeroAt_wellScoped (varAt_wellScoped (by omega))
  · apply c_ws
    · exact wsPairAt_wellScoped hws (varAt_wellScoped (by omega))
        (liftBy_wellScoped (n := 2) hC) (varAt_wellScoped (by omega))
    · apply c_ws
      · exact m_ws (liftBy_wellScoped (n := 2) hK) (liftBy_wellScoped (n := 2) hM)
      · apply allF_wellScoped
        apply impF_wellScoped
        · exact m_ws (var_zero_ws _) (liftBy_wellScoped (n := 3) hM)
        · apply iffF_wellScoped
          · exact satZeroAt_wellScoped hws (liftBy_wellScoped (n := 3) hM)
              (liftBy_wellScoped (n := 3) hC) (var_zero_ws _)
          · exact e_ws (var_zero_ws _) (liftBy_wellScoped (n := 3) hK)

/-! ## Padded candidates -/

/-- `inPaddedCandAt R_len R_ws M N K` says that `K` is either `0` or is named in
`V_γ = M` by a formula of length at most `N`. -/
def inPaddedCandAt (R_len R_ws : RelBuilder) (M N K : Var) : Formula :=
  .c (isFiniteOrdAt K)
    (orF (zeroAt K)
      (exN 2
        (.c (isFiniteOrdAt (varAt 1))
          (.c (R_len (varAt 1) (varAt 0))
            (.c (orF (.m (varAt 0) (liftBy 2 N)) (.e (varAt 0) (liftBy 2 N)))
              (namesInAt R_ws (liftBy 2 M) (varAt 1) (liftBy 2 K)))))))

theorem inPaddedCandAt_wellScoped {n : ℕ} {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws) {M N K : Var}
    (hM : WellScopedVar n M = true) (hN : WellScopedVar n N = true)
    (hK : WellScopedVar n K = true) :
    WellScoped n (inPaddedCandAt R_len R_ws M N K) = true := by
  unfold inPaddedCandAt
  apply c_ws
  · exact isFiniteOrdAt_wellScoped hK
  · apply orF_wellScoped
    · exact zeroAt_wellScoped hK
    · apply exN_wellScoped'
      apply c_ws
      · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
      · apply c_ws
        · exact hlen (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        · apply c_ws
          · apply orF_wellScoped
            · exact m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
            · exact e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
          · exact namesInAt_wellScoped hws (liftBy_wellScoped (n := 2) hM)
              (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hK)

/-- `isMaxPaddedAt R_len R_ws M N Max` says that `Max` is the maximum element
of the padded candidate set of `V_γ = M` with length budget `N`. -/
def isMaxPaddedAt (R_len R_ws : RelBuilder) (M N Max : Var) : Formula :=
  .c (inPaddedCandAt R_len R_ws M N Max)
    (allF (impF (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z))
      (orF (.m (.b .z) (liftVar Max)) (.e (.b .z) (liftVar Max)))))

theorem isMaxPaddedAt_wellScoped {n : ℕ} {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws) {M N Max : Var}
    (hM : WellScopedVar n M = true) (hN : WellScopedVar n N = true)
    (hMax : WellScopedVar n Max = true) :
    WellScoped n (isMaxPaddedAt R_len R_ws M N Max) = true := by
  unfold isMaxPaddedAt
  apply c_ws
  · exact inPaddedCandAt_wellScoped hlen hws hM hN hMax
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact inPaddedCandAt_wellScoped hlen hws (liftVar_wellScoped hM)
        (liftVar_wellScoped hN) (var_zero_ws n)
    · exact orF_wellScoped (m_ws (var_zero_ws n) (liftVar_wellScoped hMax))
        (e_ws (var_zero_ws n) (liftVar_wellScoped hMax))

/-- The uniform jump relation constructor.  In an ambient rank model `V_δ`
with `γ + 6 ≤ δ ≤ γ + ω`, `jumpAt R_len R_ws i o` relates a natural input `i`
to the output `o = D_γ(i)`: it locates `M = V_γ` through `isVGammaAt`, computes
the maximum padded candidate `Max` for the length budget `i`, and returns its
successor. -/
def jumpAt (R_len R_ws : RelBuilder) : RelBuilder :=
  fun i o =>
    exN 4
      (.c (isVGammaAt (varAt 3))
        (.c (.e (varAt 2) (liftBy 4 i))
          (.c (isFiniteOrdAt (varAt 2))
            (.c (.e (varAt 1) (liftBy 4 o))
              (.c (isFiniteOrdAt (varAt 1))
                (.c (isMaxPaddedAt R_len R_ws (varAt 3) (varAt 2) (varAt 0))
                  (succAt (varAt 0) (varAt 1))))))))

theorem jumpAt_relWellScoped {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws) :
    RelWellScoped (jumpAt R_len R_ws) := by
  intro d i o hi ho
  unfold jumpAt
  apply exN_wellScoped'
  apply c_ws
  · exact isVGammaAt_wellScoped (varAt_wellScoped (by omega))
  · apply c_ws
    · exact e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 4) hi)
    · apply c_ws
      · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
      · apply c_ws
        · exact e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 4) ho)
        · apply c_ws
          · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
          · apply c_ws
            · exact isMaxPaddedAt_wellScoped hlen hws (varAt_wellScoped (by omega))
                (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
            · exact succAt_wellScoped (varAt_wellScoped (by omega))
                (varAt_wellScoped (by omega))

/-! ## Evaluation helpers for pushed environments -/

private theorem pushEnv_fin_succ' {M : Type u} {d : ℕ} (y : M) (env : Fin d → M)
    (i : ℕ) (hi : i + 1 < d + 1) :
    pushEnv y env ⟨i + 1, hi⟩ = env ⟨i, Nat.lt_of_succ_lt_succ hi⟩ := by
  simp only [pushEnv]
  exact Fin.cases_succ' hi

private theorem evalVar_bound_zero' {M : Type u} {d : ℕ} (A y : M) (env : Fin d → M)
    (hv : WellScopedVar (d + 1) (.b .z) = true) :
    EvalVar (.b .z) hv A (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem boundSucc_wellScoped_inv {d : ℕ} {i : Index}
    (hv : WellScopedVar (d + 1) (.b (.s i)) = true) :
    WellScopedVar d (.b i) = true := by
  have h : Index.toNat i + 1 < d + 1 := by
    simpa [WellScopedVar, Index.toNat, decide_eq_true_eq] using hv
  simp only [WellScopedVar, decide_eq_true_eq]
  omega

private theorem evalVar_bound_succ' {M : Type u} {d : ℕ} (A y : M) (env : Fin d → M)
    (i : Index) (hv : WellScopedVar (d + 1) (.b (.s i)) = true) :
    EvalVar (.b (.s i)) hv A (pushEnv y env) =
      EvalVar (.b i) (boundSucc_wellScoped_inv hv) A env := by
  simp only [EvalVar, Index.toNat]
  have hi : Index.toNat i + 1 < d + 1 := by
    simpa [WellScopedVar, Index.toNat, decide_eq_true_eq] using hv
  exact pushEnv_fin_succ' y env (Index.toNat i) hi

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
    (A y : M) (env : Fin d → M) :
    EvalVar (liftVar v) hv' A (pushEnv y env) =
      EvalVar v (liftVar_wellScoped_inv hv') A env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i =>
      simp only [liftVar, EvalVar, Index.toNat]
      rfl

private theorem eval_natPairAt_any {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    {h : WellScoped d (natPairAt a b o) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem (natPairAt a b o) h A env ↔
      (EvalVar o ho A env).val = vnNat.{u} (Nat.pair m n) := by
  have he : (natPairAt_relWellScoped2 ha hb ho : WellScoped d (natPairAt a b o) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact natPairAt_represents2 (γ := γ) hγ (d := d) (i₁ := a) (i₂ := b) (o := o)
    ha hb ho A env m n hm hn

private theorem vnNat_one_eq_empty_singleton :
    vnNat.{u} 1 = ({∅} : ZFSet.{u}) := by
  rw [vnNat_succ, vnNat_zero]
  apply ZFSet.ext
  intro z
  simp

private theorem eval_wsPairAt_rankMem_iff {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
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
    obtain ⟨m, hm⟩ := (eval_isFiniteOrdAt_rankMem_iff hd A env).mp hfd
    obtain ⟨k, hk⟩ := (eval_isFiniteOrdAt_rankMem_iff hc A env).mp hfc
    have hpdval : (EvalVar pd hpd A env).val = vnNat.{u} (Nat.pair m k) :=
      (eval_natPairAt_any hγ hd hc hpd A env m k hm hk).mp hpair
    have hyv0 : y.val = ({∅} : ZFSet.{u}) := by
      have h1 := (eval_oneAt_rankMem_iff (d := n + 1) (v := .b .z) (var_zero_ws n)
        (oneAt_wellScoped (var_zero_ws n)) A (pushEnv y env)).mp hy1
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
      apply (eval_oneAt_rankMem_iff (d := n + 1) (v := .b .z) (var_zero_ws n)
        (oneAt_wellScoped (var_zero_ws n)) A (pushEnv y env)).mpr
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
    · exact (eval_isFiniteOrdAt_rankMem_iff hd A env).mpr ⟨m, hm⟩
    · exact (eval_isFiniteOrdAt_rankMem_iff hc A env).mpr ⟨k, hk⟩
    · exact (eval_natPairAt_any hγ hd hc hpd A env m k hm hk).mpr hpdval

private theorem evalVar_varAt1_two {M : Type u} {d : ℕ} (A inner outer : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 2) (varAt 1) = true} :
    EvalVar (varAt 1) hv A (pushEnv inner (pushEnv outer env)) = outer := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact (pushEnv_fin_succ' inner (pushEnv outer env) 0 (by omega)).trans
    (evalVar_bound_zero' A outer env (var_zero_ws d))

private theorem evalVar_varAt0_two {M : Type u} {d : ℕ} (A inner outer : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 2) (varAt 0) = true} :
    EvalVar (varAt 0) hv A (pushEnv inner (pushEnv outer env)) = inner := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact evalVar_bound_zero' A inner (pushEnv outer env) (var_zero_ws d)

private theorem evalVar_liftBy_two {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (A inner outer : M) (env : Fin d → M)
    {hv' : WellScopedVar (d + 2) (liftBy 2 v) = true} :
    EvalVar (liftBy 2 v) hv' A (pushEnv inner (pushEnv outer env)) = EvalVar v hv A env := by
  simp only [liftBy, liftVar_eval_lower]

private theorem evalVar_varAt0_four {M : Type u} {d : ℕ} (A a b c d0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 4) (varAt 0) = true} :
    EvalVar (varAt 0) hv A (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 env)))) = a := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact evalVar_bound_zero' A a (pushEnv b (pushEnv c (pushEnv d0 env))) (var_zero_ws _)

private theorem evalVar_varAt1_four {M : Type u} {d : ℕ} (A a b c d0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 4) (varAt 1) = true} :
    EvalVar (varAt 1) hv A (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 env)))) = b := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact (pushEnv_fin_succ' a (pushEnv b (pushEnv c (pushEnv d0 env))) 0 (by omega)).trans
    (evalVar_bound_zero' A b (pushEnv c (pushEnv d0 env)) (var_zero_ws _))

private theorem evalVar_varAt2_four {M : Type u} {d : ℕ} (A a b c d0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 4) (varAt 2) = true} :
    EvalVar (varAt 2) hv A (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 env)))) = c := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact (pushEnv_fin_succ' a (pushEnv b (pushEnv c (pushEnv d0 env))) 1 (by omega)).trans
    ((pushEnv_fin_succ' b (pushEnv c (pushEnv d0 env)) 0 (by omega)).trans
      (evalVar_bound_zero' A c (pushEnv d0 env) (var_zero_ws _)))

private theorem evalVar_varAt3_four {M : Type u} {d : ℕ} (A a b c d0 : M)
    (env : Fin d → M) {hv : WellScopedVar (d + 4) (varAt 3) = true} :
    EvalVar (varAt 3) hv A (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 env)))) = d0 := by
  simp only [EvalVar, varAt, ofNatIdx, Index.toNat]
  exact (pushEnv_fin_succ' a (pushEnv b (pushEnv c (pushEnv d0 env))) 2 (by omega)).trans
    ((pushEnv_fin_succ' b (pushEnv c (pushEnv d0 env)) 1 (by omega)).trans
      ((pushEnv_fin_succ' c (pushEnv d0 env) 0 (by omega)).trans
        (evalVar_bound_zero' A d0 env (var_zero_ws _))))

private theorem evalVar_liftBy_four {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (A a b c d0 : M) (env : Fin d → M)
    {hv' : WellScopedVar (d + 4) (liftBy 4 v) = true} :
    EvalVar (liftBy 4 v) hv' A (pushEnv a (pushEnv b (pushEnv c (pushEnv d0 env)))) =
      EvalVar v hv A env := by
  simp only [liftBy, liftVar_eval_lower]

private theorem eq_union_singleton_of_rank_forall {γ : Ordinal.{u}}
    (y a : RankModel γ)
    (h : ∀ z : RankModel γ, z.val ∈ a.val ↔ z.val ∈ y.val ∨ z.val = y.val) :
    a.val = y.val ∪ {y.val} := by
  apply ZFSet.ext
  intro t
  constructor
  · intro ht
    have htV : t ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem a.property ht
    have hz := (h ⟨t, htV⟩).mp ht
    simpa only [ZFSet.mem_union, ZFSet.mem_singleton] using hz
  · intro ht
    simp only [ZFSet.mem_union, ZFSet.mem_singleton] at ht
    rcases ht with ht | rfl
    · have htV : t ∈ ZFSet.vonNeumann γ :=
        (ZFSet.isTransitive_vonNeumann γ).subset_of_mem y.property ht
      exact (h ⟨t, htV⟩).mpr (Or.inl ht)
    · exact (h y).mpr (Or.inr rfl)

private theorem eval_succAt_rankMem_iff_union {γ : Ordinal.{u}} {d : ℕ}
    {inp out : Var} (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    (a : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (succAt inp out) (succAt_wellScoped hi ho) a env ↔
      (EvalVar out ho a env).val =
        (EvalVar inp hi a env).val ∪ {(EvalVar inp hi a env).val} := by
  have hbase := eval_succAt_iff (E := rankMem) (d := d) hi ho a env
  have h : Eval rankMem (succAt inp out) (succAt_wellScoped hi ho) a env ↔
      ∀ z : RankModel γ,
        rankMem z (EvalVar out ho a env) ↔
          rankMem z (EvalVar inp hi a env) ∨ z = EvalVar inp hi a env := by
    simpa only using hbase
  rw [h]
  constructor
  · intro hz
    apply eq_union_singleton_of_rank_forall (EvalVar inp hi a env) (EvalVar out ho a env)
    intro z
    have hzz := hz z
    constructor
    · intro hx
      rcases hzz.mp hx with hy | hy
      · exact Or.inl hy
      · exact Or.inr (congrArg Subtype.val hy)
    · rintro (hy | hy)
      · exact hzz.mpr (Or.inl hy)
      · exact hzz.mpr (Or.inr (Subtype.ext hy))
  · intro ha z
    simp only [rankMem]
    rw [ha]
    simp only [ZFSet.mem_union, ZFSet.mem_singleton]
    constructor
    · rintro (hz | heq)
      · exact Or.inl hz
      · exact Or.inr (Subtype.ext heq)
    · rintro (hz | hz)
      · exact Or.inl hz
      · exact Or.inr (congrArg Subtype.val hz)

private theorem evalVar_liftBy_three {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (A a inner outer : M) (env : Fin d → M)
    {hv' : WellScopedVar (d + 3) (liftBy 3 v) = true} :
    EvalVar (liftBy 3 v) hv' A (pushEnv a (pushEnv inner (pushEnv outer env))) =
      EvalVar v hv A env := by
  simp only [liftBy, liftVar_eval_lower]

theorem eval_namesInAt_rankMem_iff {γ δ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    (hδ6 : γ + 6 ≤ δ) (_hδω : δ ≤ γ + Ordinal.omega0)
    {R_ws : RelBuilder} (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M C K : Var} (hM : WellScopedVar n M = true)
    (hC : WellScopedVar n C = true) (hK : WellScopedVar n K = true)
    (Amodel : RankModel δ) (env : Fin n → RankModel δ)
    (hMγ : (EvalVar M hM Amodel env).val = ZFSet.vonNeumann γ)
    {c k : ℕ} (hCv : (EvalVar C hC Amodel env).val = vnNat.{u} c)
    (hKv : (EvalVar K hK Amodel env).val = vnNat.{u} k) :
    Eval rankMem (namesInAt R_ws M C K) (namesInAt_wellScoped hws hM hC hK) Amodel env ↔
      ∃ φ : Formula, codeFormula φ = c ∧
        Name γ (Ordinal.omega0_le_of_isSuccLimit hlim) φ k := by
  classical
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hδω' : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hγ hδ6
  have hγδ : γ ≤ δ :=
    (le_self_add (a := γ) (b := (6 : Ordinal.{u}))).trans hδ6
  have hsub : ZFSet.vonNeumann γ ⊆ ZFSet.vonNeumann δ :=
    ZFSet.vonNeumann_subset_of_le hγδ
  have hPws : WellScoped (n + 3) (.m (.b .z) (liftBy 3 M)) = true :=
    m_ws (var_zero_ws (n + 2)) (liftBy_wellScoped (n := 3) hM)
  have hQws : WellScoped (n + 3)
      (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z)) = true :=
    satZeroAt_wellScoped hws (liftBy_wellScoped (n := 3) hM)
      (liftBy_wellScoped (n := 3) hC) (var_zero_ws (n + 2))
  have hEws : WellScoped (n + 3) (.e (.b .z) (liftBy 3 K)) = true :=
    e_ws (var_zero_ws (n + 2)) (liftBy_wellScoped (n := 3) hK)
  have hQRws : WellScoped (n + 3)
      (iffF (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z))
        (.e (.b .z) (liftBy 3 K))) = true :=
    iffF_wellScoped hQws hEws
  have hbodyws : WellScoped (n + 3)
      (impF (.m (.b .z) (liftBy 3 M))
        (iffF (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z))
          (.e (.b .z) (liftBy 3 K)))) = true :=
    impF_wellScoped hPws hQRws
  unfold namesInAt
  simp only [exN, Eval]
  constructor
  · rintro ⟨d0, pd0, hzero, hpair, hKmem, hall⟩
    have hdval : d0.val = vnNat.{u} 0 := by
      have h := (eval_zeroAt_rankMem_iff (γ := δ) (d := n + 2) (v := varAt 1)
        (varAt_wellScoped (by omega)) Amodel
        (pushEnv pd0 (pushEnv d0 env))).mp hzero
      rw [evalVar_varAt1_two Amodel pd0 d0 env] at h
      rw [vnNat_zero]
      exact h
    have hwp := (eval_wsPairAt_rankMem_iff (γ := δ) (hγ := hδω') hws (hrep := hrep)
      (varAt_wellScoped (d := n + 2) (k := 1) (by omega))
      (liftBy_wellScoped (n := 2) hC)
      (varAt_wellScoped (d := n + 2) (k := 0) (by omega))
      Amodel (pushEnv pd0 (pushEnv d0 env))).mp hpair
    rcases hwp with ⟨m0, k0, hdm, hCk, hpd, hcode⟩
    rw [evalVar_varAt1_two Amodel pd0 d0 env] at hdm
    rw [evalVar_liftBy_two hC Amodel pd0 d0 env] at hCk
    rw [evalVar_varAt0_two Amodel pd0 d0 env] at hpd
    have hm0 : m0 = 0 := vnNat_injective (hdm.symm.trans hdval)
    have hk0 : k0 = c := vnNat_injective (hCk.symm.trans hCv)
    have hcode0 : wellScopedCode 0 c = 1 := by
      simpa [hm0, hk0] using hcode
    obtain ⟨φ, hφcode, hφws⟩ := (wellScopedCode_eq_one_iff 0 c).mp hcode0
    refine ⟨φ, hφcode, ?_⟩
    refine ⟨hφws, ?_⟩
    intro a
    let aδ : RankModel δ := ⟨a.val, hsub a.property⟩
    have hallAll : ∀ x : RankModel δ,
        Eval rankMem
          (impF (.m (.b .z) (liftBy 3 M))
            (iffF (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z))
              (.e (.b .z) (liftBy 3 K)))) hbodyws Amodel
          (pushEnv x (pushEnv pd0 (pushEnv d0 env))) := by
      rw [eval_allF_iff (E := rankMem) (hφ := hbodyws)] at hall
      exact hall
    have hbody := hallAll aδ
    rw [eval_impF_iff (E := rankMem) (hφ := hPws) (hψ := hQRws)] at hbody
    have hPmem : Eval rankMem (.m (.b .z) (liftBy 3 M)) hPws Amodel
        (pushEnv aδ (pushEnv pd0 (pushEnv d0 env))) := by
      change aδ.val ∈ (EvalVar (liftBy 3 M) (liftBy_wellScoped (n := 3) hM) Amodel
        (pushEnv aδ (pushEnv pd0 (pushEnv d0 env)))).val
      rw [evalVar_liftBy_three hM Amodel aδ pd0 d0 env, hMγ]
      exact a.property
    have hQ := hbody hPmem
    rw [eval_iffF_iff (E := rankMem) (hφ := hQws) (hψ := hEws)] at hQ
    have hsatiff : Eval rankMem
        (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z)) hQws Amodel
        (pushEnv aδ (pushEnv pd0 (pushEnv d0 env))) ↔
          Eval rankMem φ hφws a Fin.elim0 := by
      apply eval_satZeroAt_iff (β := γ) (δ := δ) hγ hδ6 hws hrep
        (M := liftBy 3 M) (C := liftBy 3 C) (Avar := .b .z)
        (liftBy_wellScoped (n := 3) hM) (liftBy_wellScoped (n := 3) hC)
        (var_zero_ws (n + 2)) Amodel (pushEnv aδ (pushEnv pd0 (pushEnv d0 env)))
      · rw [evalVar_liftBy_three hM Amodel aδ pd0 d0 env]; exact hMγ
      · rw [evalVar_liftBy_three hC Amodel aδ pd0 d0 env, hCv, hφcode]
      · rw [evalVar_bound_zero']
    have hEvalEq : Eval rankMem (.e (.b .z) (liftBy 3 K)) hEws Amodel
        (pushEnv aδ (pushEnv pd0 (pushEnv d0 env))) ↔ a.val = vnNat.{u} k := by
      change (EvalVar (.b .z) (var_zero_ws (n + 2)) Amodel
          (pushEnv aδ (pushEnv pd0 (pushEnv d0 env)))) =
        (EvalVar (liftBy 3 K) (liftBy_wellScoped (n := 3) hK) Amodel
          (pushEnv aδ (pushEnv pd0 (pushEnv d0 env)))) ↔ a.val = vnNat.{u} k
      rw [evalVar_bound_zero', evalVar_liftBy_three hK Amodel aδ pd0 d0 env]
      constructor
      · intro h
        exact (congrArg Subtype.val h).trans hKv
      · intro h
        apply Subtype.ext
        rw [hKv]
        exact h
    constructor
    · intro hφe
      exact hEvalEq.mp (hQ.mp (hsatiff.mpr hφe))
    · intro heq
      exact hsatiff.mp (hQ.mpr (hEvalEq.mpr heq))
  · rintro ⟨φ, hφcode, hName⟩
    rcases hName with ⟨hφws, hφeval⟩
    let d0 : RankModel δ :=
      ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le hδω' 0⟩
    let pd0 : RankModel δ :=
      ⟨vnNat.{u} (Nat.pair 0 c), vnNat_mem_vonNeumann_of_omega0_le hδω' (Nat.pair 0 c)⟩
    refine ⟨d0, pd0, ?_, ?_, ?_, ?_⟩
    · apply (eval_zeroAt_rankMem_iff (γ := δ) (d := n + 2) (v := varAt 1)
        (varAt_wellScoped (by omega)) Amodel
        (pushEnv pd0 (pushEnv d0 env))).mpr
      rw [evalVar_varAt1_two Amodel pd0 d0 env]
      exact vnNat_zero
    · apply (eval_wsPairAt_rankMem_iff (γ := δ) (hγ := hδω') hws (hrep := hrep)
        (varAt_wellScoped (d := n + 2) (k := 1) (by omega))
        (liftBy_wellScoped (n := 2) hC)
        (varAt_wellScoped (d := n + 2) (k := 0) (by omega))
        Amodel (pushEnv pd0 (pushEnv d0 env))).mpr
      refine ⟨0, c, ?_, ?_, ?_, ?_⟩
      · rw [evalVar_varAt1_two Amodel pd0 d0 env]
      · rw [evalVar_liftBy_two hC Amodel pd0 d0 env]
        exact hCv
      · rw [evalVar_varAt0_two Amodel pd0 d0 env]
      · rw [← hφcode, wellScopedCode_codeFormula]
        simp [hφws]
    · change rankMem
        (EvalVar (liftBy 2 K) (liftBy_wellScoped (n := 2) hK) Amodel
          (pushEnv pd0 (pushEnv d0 env)))
        (EvalVar (liftBy 2 M) (liftBy_wellScoped (n := 2) hM) Amodel
          (pushEnv pd0 (pushEnv d0 env)))
      rw [evalVar_liftBy_two hK Amodel pd0 d0 env,
        evalVar_liftBy_two hM Amodel pd0 d0 env]
      change (EvalVar K hK Amodel env).val ∈ (EvalVar M hM Amodel env).val
      rw [hKv, hMγ]
      exact vnNat_mem_vonNeumann_of_omega0_le hγ k
    · rw [eval_allF_iff (E := rankMem) (hφ := hbodyws)]
      intro a
      rw [eval_impF_iff (E := rankMem) (hφ := hPws) (hψ := hQRws)]
      intro haP
      have haV : a.val ∈ ZFSet.vonNeumann γ := by
        have h := haP
        change a.val ∈ (EvalVar (liftBy 3 M) (liftBy_wellScoped (n := 3) hM) Amodel
          (pushEnv a (pushEnv pd0 (pushEnv d0 env)))).val at h
        rw [evalVar_liftBy_three hM Amodel a pd0 d0 env, hMγ] at h
        exact h
      let aγ : RankModel γ := ⟨a.val, haV⟩
      rw [eval_iffF_iff (E := rankMem) (hφ := hQws) (hψ := hEws)]
      have hsatiff : Eval rankMem
          (satZeroAt R_ws (liftBy 3 M) (liftBy 3 C) (.b .z)) hQws Amodel
          (pushEnv a (pushEnv pd0 (pushEnv d0 env))) ↔
            Eval rankMem φ hφws aγ Fin.elim0 := by
        apply eval_satZeroAt_iff (β := γ) (δ := δ) hγ hδ6 hws hrep
          (M := liftBy 3 M) (C := liftBy 3 C) (Avar := .b .z)
          (liftBy_wellScoped (n := 3) hM) (liftBy_wellScoped (n := 3) hC)
          (var_zero_ws (n + 2)) Amodel (pushEnv a (pushEnv pd0 (pushEnv d0 env)))
        · rw [evalVar_liftBy_three hM Amodel a pd0 d0 env]; exact hMγ
        · rw [evalVar_liftBy_three hC Amodel a pd0 d0 env, hCv, hφcode]
        · rw [evalVar_bound_zero']
      have hEvalEq : Eval rankMem (.e (.b .z) (liftBy 3 K)) hEws Amodel
          (pushEnv a (pushEnv pd0 (pushEnv d0 env))) ↔ a.val = vnNat.{u} k := by
        change (EvalVar (.b .z) (var_zero_ws (n + 2)) Amodel
            (pushEnv a (pushEnv pd0 (pushEnv d0 env)))) =
          (EvalVar (liftBy 3 K) (liftBy_wellScoped (n := 3) hK) Amodel
            (pushEnv a (pushEnv pd0 (pushEnv d0 env)))) ↔ a.val = vnNat.{u} k
        rw [evalVar_bound_zero', evalVar_liftBy_three hK Amodel a pd0 d0 env]
        constructor
        · intro h
          exact (congrArg Subtype.val h).trans hKv
        · intro h
          apply Subtype.ext
          rw [hKv]
          exact h
      constructor
      · intro hQ
        exact hEvalEq.mpr ((hφeval aγ).mp (hsatiff.mp hQ))
      · intro hE
        exact hsatiff.mpr ((hφeval aγ).mpr (hEvalEq.mp hE))

theorem eval_inPaddedCandAt_rankMem_iff {γ δ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    (hδ6 : γ + 6 ≤ δ) (_hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M N K : Var} (hM : WellScopedVar n M = true)
    (hN : WellScopedVar n N = true) (hK : WellScopedVar n K = true)
    (Amodel : RankModel δ) (env : Fin n → RankModel δ)
    (hMγ : (EvalVar M hM Amodel env).val = ZFSet.vonNeumann γ)
    {b k : ℕ} (hNv : (EvalVar N hN Amodel env).val = vnNat.{u} b)
    (hKv : (EvalVar K hK Amodel env).val = vnNat.{u} k) :
    Eval rankMem (inPaddedCandAt R_len R_ws M N K)
        (inPaddedCandAt_wellScoped hlen hws hM hN hK) Amodel env ↔
      k ∈ paddedCandidates γ (Ordinal.omega0_le_of_isSuccLimit hlim) b := by
  classical
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hδω' : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hγ hδ6
  have hEx : WellScoped n
      (exN 2
        (.c (isFiniteOrdAt (varAt 1))
          (.c (R_len (varAt 1) (varAt 0))
            (.c (orF (.m (varAt 0) (liftBy 2 N)) (.e (varAt 0) (liftBy 2 N)))
              (namesInAt R_ws (liftBy 2 M) (varAt 1) (liftBy 2 K)))))) = true := by
    apply exN_wellScoped'
    apply c_ws
    · exact isFiniteOrdAt_wellScoped (varAt_wellScoped (by omega))
    · apply c_ws
      · exact hlen (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
      · apply c_ws
        · apply orF_wellScoped
          · exact m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
          · exact e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
        · exact namesInAt_wellScoped hws (liftBy_wellScoped (n := 2) hM)
            (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hK)
  unfold inPaddedCandAt
  simp only [Eval]
  constructor
  · rintro ⟨_hKfin, hrest⟩
    rw [eval_orF_iff (E := rankMem) (hφ := zeroAt_wellScoped hK) (hψ := hEx)] at hrest
    rcases hrest with hzero | hex
    · have hz := (eval_zeroAt_rankMem_iff hK Amodel env).mp hzero
      rw [hKv] at hz
      have hk0 : k = 0 := vnNat_injective (hz.trans vnNat_zero.symm)
      rw [mem_paddedCandidates_iff]
      exact Or.inl hk0
    · simp only [exN, Eval] at hex
      rcases hex with ⟨cc, ll, hfin, hlenE, hleE, hnamesE⟩
      have hcc : ∃ c0 : ℕ, cc.val = vnNat.{u} c0 := by
        have h := (eval_isFiniteOrdAt_rankMem_iff (d := n + 2) (v := varAt 1)
          (varAt_wellScoped (by omega)) Amodel (pushEnv ll (pushEnv cc env))).mp hfin
        rwa [evalVar_varAt1_two Amodel ll cc env] at h
      obtain ⟨c0, hc0⟩ := hcc
      have hlenVal : ll.val = vnNat.{u} (lenCode c0) := by
        have h := (hrep_len (γ := δ) hδω' (d := n + 2) (i := varAt 1) (o := varAt 0)
          (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
          Amodel (pushEnv ll (pushEnv cc env)) c0 ?_).mp hlenE
        · rwa [evalVar_varAt0_two Amodel ll cc env] at h
        · rwa [evalVar_varAt1_two Amodel ll cc env]
      have hleVal : lenCode c0 ≤ b := by
        have hm : WellScoped (n + 2) (.m (varAt 0) (liftBy 2 N)) = true :=
          m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
        have he : WellScoped (n + 2) (.e (varAt 0) (liftBy 2 N)) = true :=
          e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
        have h := hleE
        rw [eval_orF_iff (E := rankMem) (hφ := hm) (hψ := he)] at h
        rcases h with hmem | heq
        · have h' := hmem
          change (EvalVar (varAt 0) (varAt_wellScoped (d := n + 2) (k := 0) (by omega)) Amodel
              (pushEnv ll (pushEnv cc env))).val ∈
            (EvalVar (liftBy 2 N) (liftBy_wellScoped (n := 2) hN) Amodel
              (pushEnv ll (pushEnv cc env))).val at h'
          rw [evalVar_varAt0_two Amodel ll cc env, evalVar_liftBy_two hN Amodel ll cc env,
            hlenVal, hNv] at h'
          exact le_of_lt ((vnNat_mem_iff (lenCode c0) b).mp h')
        · have h' := heq
          change (EvalVar (varAt 0) (varAt_wellScoped (d := n + 2) (k := 0) (by omega)) Amodel
              (pushEnv ll (pushEnv cc env))) =
            (EvalVar (liftBy 2 N) (liftBy_wellScoped (n := 2) hN) Amodel
              (pushEnv ll (pushEnv cc env))) at h'
          rw [evalVar_varAt0_two Amodel ll cc env,
            evalVar_liftBy_two hN Amodel ll cc env] at h'
          have hval : vnNat.{u} (lenCode c0) = vnNat.{u} b := by
            have hv := congrArg Subtype.val h'
            rw [hlenVal, hNv] at hv
            exact hv
          exact le_of_eq (vnNat_injective hval)
      obtain ⟨φ, hφcode, hφname⟩ : ∃ φ : Formula, codeFormula φ = c0 ∧ Name γ hγ φ k := by
        have hM2 : (EvalVar (liftBy 2 M) (liftBy_wellScoped (n := 2) hM) Amodel
            (pushEnv ll (pushEnv cc env))).val = ZFSet.vonNeumann γ := by
          rw [evalVar_liftBy_two hM Amodel ll cc env]; exact hMγ
        have hC2 : (EvalVar (varAt 1) (varAt_wellScoped (d := n + 2) (k := 1) (by omega)) Amodel
            (pushEnv ll (pushEnv cc env))).val = vnNat.{u} c0 := by
          rw [evalVar_varAt1_two Amodel ll cc env]; exact hc0
        have hK2 : (EvalVar (liftBy 2 K) (liftBy_wellScoped (n := 2) hK) Amodel
            (pushEnv ll (pushEnv cc env))).val = vnNat.{u} k := by
          rw [evalVar_liftBy_two hK Amodel ll cc env]; exact hKv
        exact (eval_namesInAt_rankMem_iff (γ := γ) (δ := δ) hlim hδ6 _hδω hws hrep_ws
          (liftBy_wellScoped (n := 2) hM) (varAt_wellScoped (by omega))
          (liftBy_wellScoped (n := 2) hK) Amodel (pushEnv ll (pushEnv cc env))
          hM2 hC2 hK2).mp hnamesE
      rw [mem_paddedCandidates_iff, mem_candidates_iff]
      refine Or.inr ⟨φ, ?_, hφname⟩
      rw [← lenCode_codeFormula φ, hφcode]
      exact hleVal
  · intro hk
    refine ⟨?_, ?_⟩
    · exact (eval_isFiniteOrdAt_rankMem_iff hK Amodel env).mpr ⟨k, hKv⟩
    · rw [eval_orF_iff (E := rankMem) (hφ := zeroAt_wellScoped hK) (hψ := hEx)]
      rw [mem_paddedCandidates_iff] at hk
      rcases hk with hk0 | hkC
      · left
        apply (eval_zeroAt_rankMem_iff hK Amodel env).mpr
        rw [hKv, hk0]
        exact vnNat_zero
      · right
        rw [mem_candidates_iff] at hkC
        rcases hkC with ⟨φ, hφlen, hφname⟩
        simp only [exN, Eval]
        let cc : RankModel δ :=
          ⟨vnNat.{u} (codeFormula φ), vnNat_mem_vonNeumann_of_omega0_le hδω' _⟩
        let ll : RankModel δ :=
          ⟨vnNat.{u} φ.len, vnNat_mem_vonNeumann_of_omega0_le hδω' _⟩
        refine ⟨cc, ll, ?_, ?_, ?_, ?_⟩
        · apply (eval_isFiniteOrdAt_rankMem_iff (d := n + 2) (v := varAt 1)
            (varAt_wellScoped (by omega)) Amodel
            (pushEnv ll (pushEnv cc env))).mpr
          exact ⟨codeFormula φ, by rw [evalVar_varAt1_two Amodel ll cc env]⟩
        · apply (hrep_len (γ := δ) hδω' (d := n + 2) (i := varAt 1) (o := varAt 0)
            (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega)) Amodel
            (pushEnv ll (pushEnv cc env)) (codeFormula φ) ?_).mpr
          · rw [evalVar_varAt0_two Amodel ll cc env, lenCode_codeFormula]
          · rw [evalVar_varAt1_two Amodel ll cc env]
        · have hm : WellScoped (n + 2) (.m (varAt 0) (liftBy 2 N)) = true :=
            m_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
          have he : WellScoped (n + 2) (.e (varAt 0) (liftBy 2 N)) = true :=
            e_ws (varAt_wellScoped (by omega)) (liftBy_wellScoped (n := 2) hN)
          rw [eval_orF_iff (E := rankMem) (hφ := hm) (hψ := he)]
          rcases lt_or_eq_of_le hφlen with hlt | heq
          · left
            change (EvalVar (varAt 0)
                (varAt_wellScoped (d := n + 2) (k := 0) (by omega)) Amodel
                (pushEnv ll (pushEnv cc env))).val ∈
              (EvalVar (liftBy 2 N) (liftBy_wellScoped (n := 2) hN) Amodel
                (pushEnv ll (pushEnv cc env))).val
            rw [evalVar_varAt0_two Amodel ll cc env,
              evalVar_liftBy_two hN Amodel ll cc env, hNv]
            exact (vnNat_mem_iff φ.len b).mpr hlt
          · right
            change (EvalVar (varAt 0)
                (varAt_wellScoped (d := n + 2) (k := 0) (by omega)) Amodel
                (pushEnv ll (pushEnv cc env))) =
              (EvalVar (liftBy 2 N) (liftBy_wellScoped (n := 2) hN) Amodel
                (pushEnv ll (pushEnv cc env)))
            apply Subtype.ext
            rw [evalVar_varAt0_two Amodel ll cc env,
              evalVar_liftBy_two hN Amodel ll cc env, hNv]
            change vnNat.{u} φ.len = vnNat.{u} b
            rw [heq]
        · refine (eval_namesInAt_rankMem_iff (γ := γ) (δ := δ) (c := codeFormula φ) (k := k)
            hlim hδ6 _hδω hws hrep_ws
            (liftBy_wellScoped (n := 2) hM) (varAt_wellScoped (by omega))
            (liftBy_wellScoped (n := 2) hK) Amodel
            (pushEnv ll (pushEnv cc env)) ?_ ?_ ?_).mpr ?_
          · rw [evalVar_liftBy_two hM Amodel ll cc env]; exact hMγ
          · rw [evalVar_varAt1_two Amodel ll cc env]
          · rw [evalVar_liftBy_two hK Amodel ll cc env]; exact hKv
          · exact ⟨φ, rfl, hφname⟩

theorem eval_isMaxPaddedAt_rankMem_iff {γ δ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    (hδ6 : γ + 6 ≤ δ) (_hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} {M N Max : Var} (hM : WellScopedVar n M = true)
    (hN : WellScopedVar n N = true) (hMax : WellScopedVar n Max = true)
    (Amodel : RankModel δ) (env : Fin n → RankModel δ)
    (hMγ : (EvalVar M hM Amodel env).val = ZFSet.vonNeumann γ)
    {b mx : ℕ} (hNv : (EvalVar N hN Amodel env).val = vnNat.{u} b)
    (hMaxv : (EvalVar Max hMax Amodel env).val = vnNat.{u} mx) :
    Eval rankMem (isMaxPaddedAt R_len R_ws M N Max)
        (isMaxPaddedAt_wellScoped hlen hws hM hN hMax) Amodel env ↔
      mx = (paddedCandidates γ (Ordinal.omega0_le_of_isSuccLimit hlim) b).max'
        (Finset.insert_nonempty 0 _) := by
  classical
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hδω' : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hγ hδ6
  have hInPws : WellScoped (n + 1)
      (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z)) = true :=
    inPaddedCandAt_wellScoped hlen hws (liftVar_wellScoped hM)
      (liftVar_wellScoped hN) (var_zero_ws n)
  have hOrws : WellScoped (n + 1)
      (orF (.m (.b .z) (liftVar Max)) (.e (.b .z) (liftVar Max))) = true :=
    orF_wellScoped (m_ws (var_zero_ws n) (liftVar_wellScoped hMax))
      (e_ws (var_zero_ws n) (liftVar_wellScoped hMax))
  have hbodyws : WellScoped (n + 1)
      (impF (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z))
        (orF (.m (.b .z) (liftVar Max)) (.e (.b .z) (liftVar Max)))) = true :=
    impF_wellScoped hInPws hOrws
  have hInP : ∀ a : RankModel δ,
      Eval rankMem (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z))
        hInPws Amodel (pushEnv a env) ↔
        ∃ k : ℕ, a.val = vnNat.{u} k ∧ k ∈ paddedCandidates γ hγ b := by
    intro a
    constructor
    · intro h
      have h' := h
      unfold inPaddedCandAt at h'
      simp only [Eval] at h'
      have hfin := h'.1
      rw [eval_isFiniteOrdAt_rankMem_iff (d := n + 1) (v := .b .z) (var_zero_ws n)
        Amodel (pushEnv a env)] at hfin
      rw [evalVar_bound_zero'] at hfin
      obtain ⟨k, hk⟩ := hfin
      refine ⟨k, hk, ?_⟩
      apply (eval_inPaddedCandAt_rankMem_iff (γ := γ) (δ := δ) hlim hδ6 _hδω hlen hws
        hrep_len hrep_ws (liftVar_wellScoped hM) (liftVar_wellScoped hN) (var_zero_ws n)
        Amodel (pushEnv a env) ?_ ?_ ?_).mp h
      · rw [liftVar_eval_lower]; exact hMγ
      · rw [liftVar_eval_lower]; exact hNv
      · rw [evalVar_bound_zero']; exact hk
    · rintro ⟨k, hk, hmem⟩
      apply (eval_inPaddedCandAt_rankMem_iff (γ := γ) (δ := δ) hlim hδ6 _hδω hlen hws
        hrep_len hrep_ws (liftVar_wellScoped hM) (liftVar_wellScoped hN) (var_zero_ws n)
        Amodel (pushEnv a env) ?_ ?_ ?_).mpr hmem
      · rw [liftVar_eval_lower]; exact hMγ
      · rw [liftVar_eval_lower]; exact hNv
      · rw [evalVar_bound_zero']; exact hk
  have hOr : ∀ a : RankModel δ,
      Eval rankMem (orF (.m (.b .z) (liftVar Max)) (.e (.b .z) (liftVar Max)))
        hOrws Amodel (pushEnv a env) ↔
        a.val ∈ (EvalVar Max hMax Amodel env).val ∨
          a.val = (EvalVar Max hMax Amodel env).val := by
    intro a
    rw [eval_orF_iff (E := rankMem) (hφ := m_ws (var_zero_ws n) (liftVar_wellScoped hMax))
      (hψ := e_ws (var_zero_ws n) (liftVar_wellScoped hMax))]
    constructor
    · rintro (h | h)
      · left
        have h' := h
        change (EvalVar (.b .z) (var_zero_ws n) Amodel (pushEnv a env)).val ∈
          (EvalVar (liftVar Max) (liftVar_wellScoped hMax) Amodel (pushEnv a env)).val at h'
        rwa [evalVar_bound_zero', liftVar_eval_lower] at h'
      · right
        have h' := h
        change (EvalVar (.b .z) (var_zero_ws n) Amodel (pushEnv a env)) =
          (EvalVar (liftVar Max) (liftVar_wellScoped hMax) Amodel (pushEnv a env)) at h'
        rw [evalVar_bound_zero', liftVar_eval_lower] at h'
        exact congrArg Subtype.val h'
    · rintro (h | h)
      · left
        change (EvalVar (.b .z) (var_zero_ws n) Amodel (pushEnv a env)).val ∈
          (EvalVar (liftVar Max) (liftVar_wellScoped hMax) Amodel (pushEnv a env)).val
        rw [evalVar_bound_zero', liftVar_eval_lower]
        exact h
      · right
        change (EvalVar (.b .z) (var_zero_ws n) Amodel (pushEnv a env)) =
          (EvalVar (liftVar Max) (liftVar_wellScoped hMax) Amodel (pushEnv a env))
        rw [evalVar_bound_zero', liftVar_eval_lower]
        apply Subtype.ext
        exact h
  have hall_iff : (∀ a : RankModel δ,
      Eval rankMem
        (impF (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z))
          (orF (.m (.b .z) (liftVar Max)) (.e (.b .z) (liftVar Max)))) hbodyws Amodel
        (pushEnv a env)) ↔
      ∀ k ∈ paddedCandidates γ hγ b, k ≤ mx := by
    constructor
    · intro h k hk
      let a : RankModel δ := ⟨vnNat.{u} k, vnNat_mem_vonNeumann_of_omega0_le hδω' k⟩
      have hImp := h a
      rw [eval_impF_iff (E := rankMem) (hφ := hInPws) (hψ := hOrws)] at hImp
      have hIn : Eval rankMem (inPaddedCandAt R_len R_ws (liftVar M) (liftVar N) (.b .z))
          hInPws Amodel (pushEnv a env) := by
        rw [hInP a]
        exact ⟨k, rfl, hk⟩
      have hOr' := (hOr a).mp (hImp hIn)
      rw [hMaxv] at hOr'
      rcases hOr' with hmem | heq
      · have hlt' : k < mx := by
          apply (vnNat_mem_iff k mx).mp
          simpa [a] using hmem
        omega
      · have hkeq : k = mx := by
          apply vnNat_injective
          simpa [a] using heq
        omega
    · intro h a
      rw [eval_impF_iff (E := rankMem) (hφ := hInPws) (hψ := hOrws)]
      intro hIn
      obtain ⟨k, hkval, hk⟩ := (hInP a).mp hIn
      have hle : k ≤ mx := h k hk
      rw [hOr a, hMaxv]
      rcases lt_or_eq_of_le hle with hlt | heq
      · left
        rw [hkval]
        exact (vnNat_mem_iff k mx).mpr hlt
      · right
        rw [hkval, heq]
  unfold isMaxPaddedAt
  simp only [Eval]
  rw [eval_inPaddedCandAt_rankMem_iff (γ := γ) (δ := δ) hlim hδ6 _hδω hlen hws
    hrep_len hrep_ws hM hN hMax Amodel env hMγ hNv hMaxv]
  rw [eval_allF_iff (E := rankMem) (hφ := hbodyws)]
  rw [hall_iff]
  constructor
  · rintro ⟨hmxmem, hub⟩
    apply le_antisymm
    · exact Finset.le_max' (paddedCandidates γ hγ b) mx hmxmem
    · exact Finset.max'_le (paddedCandidates γ hγ b) (Finset.insert_nonempty 0 _) mx hub
  · intro hmx
    constructor
    · rw [hmx]
      exact Finset.max'_mem (paddedCandidates γ hγ b) (Finset.insert_nonempty 0 _)
    · intro k hk
      rw [hmx]
      exact Finset.le_max' (paddedCandidates γ hγ b) k hk

theorem eval_jumpAt_iff {γ δ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    (hδ6 : γ + 6 ≤ δ) (hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {d : ℕ} {i o : Var} (hi : WellScopedVar d i = true) (ho : WellScopedVar d o = true)
    (A : RankModel δ) (env : Fin d → RankModel δ)
    {n : ℕ} (hin : (EvalVar i hi A env).val = vnNat.{u} n) :
    Eval rankMem (jumpAt R_len R_ws i o) (jumpAt_relWellScoped hlen hws hi ho) A env ↔
      (EvalVar o ho A env).val =
        vnNat.{u} (D.{u} γ (Ordinal.omega0_le_of_isSuccLimit hlim) n) := by
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hδω' : Ordinal.omega0 ≤ δ := omega0_le_of_add_le hγ hδ6
  have hδ4 : γ + 4 ≤ δ :=
    (add_le_add_right (Nat.cast_le.mpr (by decide : (4 : ℕ) ≤ 6)) γ).trans hδ6
  have hγδ : γ < δ :=
    (lt_add_of_pos_right γ (Nat.cast_lt.mpr (by decide : (0 : ℕ) < 6))).trans_le hδ6
  unfold jumpAt
  simp only [exN, Eval]
  constructor
  · rintro ⟨M, N, Out, Max, hVG, hNi, hNfin, hOo, hOfin, hMaxP, hSucc⟩
    have hMval : M.val = ZFSet.vonNeumann γ := by
      have h := (eval_isVGammaAt_rankMem_iff (γ := γ) (δ := δ) hlim hδ4 hδω
        (d := d + 4) (M := varAt 3) (varAt_wellScoped (by omega)) A
        (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).mp hVG
      rw [evalVar_varAt3_four A Max Out N M env] at h
      exact h
    have hNval : N.val = vnNat.{u} n := by
      have h := hNi
      change (EvalVar (varAt 2) (varAt_wellScoped (d := d + 4) (by omega)) A
            (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))) =
          (EvalVar (liftBy 4 i) (liftBy_wellScoped (n := 4) hi) A
            (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))) at h
      have hv := congrArg Subtype.val h
      rw [evalVar_varAt2_four A Max Out N M env,
        evalVar_liftBy_four hi A Max Out N M env] at hv
      exact hv.trans hin
    have hOutval : Out.val = (EvalVar o ho A env).val := by
      have h := hOo
      change (EvalVar (varAt 1) (varAt_wellScoped (d := d + 4) (by omega)) A
            (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))) =
          (EvalVar (liftBy 4 o) (liftBy_wellScoped (n := 4) ho) A
            (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))) at h
      rw [evalVar_varAt1_four A Max Out N M env,
        evalVar_liftBy_four ho A Max Out N M env] at h
      exact congrArg Subtype.val h
    have hMaxfin : ∃ mx : ℕ, Max.val = vnNat.{u} mx := by
      have h := hMaxP
      unfold isMaxPaddedAt at h
      simp only [Eval] at h
      have hIn := h.1
      unfold inPaddedCandAt at hIn
      simp only [Eval] at hIn
      have hFin := hIn.1
      rw [eval_isFiniteOrdAt_rankMem_iff (d := d + 4) (v := varAt 0)
        (varAt_wellScoped (by omega)) A
        (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))] at hFin
      rw [evalVar_varAt0_four A Max Out N M env] at hFin
      exact hFin
    obtain ⟨mx, hmx⟩ := hMaxfin
    have hMaxmax : mx = (paddedCandidates γ hγ n).max'
        (Finset.insert_nonempty 0 _) := by
      have hMγ' : (EvalVar (varAt 3) (varAt_wellScoped (d := d + 4) (by omega)) A
          (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).val =
          ZFSet.vonNeumann γ := by
        rw [evalVar_varAt3_four A Max Out N M env]; exact hMval
      have hNv' : (EvalVar (varAt 2) (varAt_wellScoped (d := d + 4) (by omega)) A
          (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).val =
          vnNat.{u} n := by
        rw [evalVar_varAt2_four A Max Out N M env]; exact hNval
      have hMaxv' : (EvalVar (varAt 0) (varAt_wellScoped (d := d + 4) (by omega)) A
          (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).val =
          vnNat.{u} mx := by
        rw [evalVar_varAt0_four A Max Out N M env]; exact hmx
      exact (eval_isMaxPaddedAt_rankMem_iff (γ := γ) (δ := δ) hlim hδ6 hδω hlen hws
        hrep_len hrep_ws (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (varAt_wellScoped (by omega)) A
        (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))
        hMγ' hNv' hMaxv').mp hMaxP
    have hOutD : Out.val = vnNat.{u} (D.{u} γ hγ n) := by
      have h := (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 4)
        (inp := varAt 0) (out := varAt 1) (varAt_wellScoped (by omega))
        (varAt_wellScoped (by omega)) A
        (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).mp hSucc
      rw [evalVar_varAt1_four A Max Out N M env,
        evalVar_varAt0_four A Max Out N M env, hmx] at h
      have hD : D.{u} γ hγ n = mx + 1 := by
        unfold D
        rw [← hMaxmax]
        omega
      rw [← vnNat_succ mx, ← hD] at h
      exact h
    exact hOutval.symm.trans hOutD
  · intro hoD
    let mx : ℕ := (paddedCandidates γ hγ n).max' (Finset.insert_nonempty 0 _)
    have hD : D.{u} γ hγ n = mx + 1 := by
      unfold D
      dsimp only [mx]
      omega
    let M : RankModel δ := ⟨ZFSet.vonNeumann γ, ZFSet.vonNeumann_mem_of_lt hγδ⟩
    let N : RankModel δ := EvalVar i hi A env
    let Out : RankModel δ := EvalVar o ho A env
    let Max : RankModel δ :=
      ⟨vnNat.{u} mx, vnNat_mem_vonNeumann_of_omega0_le hδω' mx⟩
    refine ⟨M, N, Out, Max, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (eval_isVGammaAt_rankMem_iff (γ := γ) (δ := δ) hlim hδ4 hδω
        (d := d + 4) (M := varAt 3) (varAt_wellScoped (by omega)) A
        (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).mpr ?_
      rw [evalVar_varAt3_four A Max Out N M env]
    · change (EvalVar (varAt 2) (varAt_wellScoped (d := d + 4) (by omega)) A
          (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))) =
        (EvalVar (liftBy 4 i) (liftBy_wellScoped (n := 4) hi) A
          (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env)))))
      rw [evalVar_varAt2_four A Max Out N M env,
        evalVar_liftBy_four hi A Max Out N M env]
    · refine (eval_isFiniteOrdAt_rankMem_iff (d := d + 4) (v := varAt 2)
        (varAt_wellScoped (by omega)) A
        (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).mpr ?_
      refine ⟨n, ?_⟩
      rw [evalVar_varAt2_four A Max Out N M env]
      exact hin
    · change (EvalVar (varAt 1) (varAt_wellScoped (d := d + 4) (by omega)) A
          (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))) =
        (EvalVar (liftBy 4 o) (liftBy_wellScoped (n := 4) ho) A
          (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env)))))
      rw [evalVar_varAt1_four A Max Out N M env,
        evalVar_liftBy_four ho A Max Out N M env]
    · refine (eval_isFiniteOrdAt_rankMem_iff (d := d + 4) (v := varAt 1)
        (varAt_wellScoped (by omega)) A
        (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).mpr ?_
      refine ⟨D.{u} γ hγ n, ?_⟩
      rw [evalVar_varAt1_four A Max Out N M env]
      exact hoD
    · have hMγ' : (EvalVar (varAt 3) (varAt_wellScoped (d := d + 4) (by omega)) A
          (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).val =
          ZFSet.vonNeumann γ := by
        rw [evalVar_varAt3_four A Max Out N M env]
      have hNv' : (EvalVar (varAt 2) (varAt_wellScoped (d := d + 4) (by omega)) A
          (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).val =
          vnNat.{u} n := by
        rw [evalVar_varAt2_four A Max Out N M env]; exact hin
      have hMaxv' : (EvalVar (varAt 0) (varAt_wellScoped (d := d + 4) (by omega)) A
          (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).val =
          vnNat.{u} mx := by
        rw [evalVar_varAt0_four A Max Out N M env]
      exact (eval_isMaxPaddedAt_rankMem_iff (γ := γ) (δ := δ) hlim hδ6 hδω hlen hws
        hrep_len hrep_ws (varAt_wellScoped (by omega)) (varAt_wellScoped (by omega))
        (varAt_wellScoped (by omega)) A
        (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))
        hMγ' hNv' hMaxv').mpr rfl
    · refine (eval_succAt_rankMem_iff_union (γ := δ) (d := d + 4)
        (inp := varAt 0) (out := varAt 1) (varAt_wellScoped (by omega))
        (varAt_wellScoped (by omega)) A
        (pushEnv Max (pushEnv Out (pushEnv N (pushEnv M env))))).mpr ?_
      rw [evalVar_varAt1_four A Max Out N M env,
        evalVar_varAt0_four A Max Out N M env]
      change (EvalVar o ho A env).val = vnNat.{u} mx ∪ {vnNat.{u} mx}
      rw [hoD, hD]
      exact vnNat_succ mx

theorem eval_toDepth1_jumpAt_iff {γ δ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    (hδ6 : γ + 6 ≤ δ) (hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    (n : ℕ) (a : RankModel δ) :
    Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws)) a
        (pushEnv
          ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit hlim) hδ6) n⟩
          Fin.elim0) ↔
      a.val = vnNat.{u} (D.{u} γ (Ordinal.omega0_le_of_isSuccLimit hlim) n) := by
  let yn : RankModel δ :=
    ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le
      (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit hlim) hδ6) n⟩
  have hin : (EvalVar (.b .z) (d := 1) (by decide) a (pushEnv yn Fin.elim0)).val =
      vnNat.{u} n := by
    change (pushEnv yn Fin.elim0 0).val = vnNat.{u} n
    rw [pushEnv_zero]
  have h := eval_jumpAt_iff (γ := γ) (δ := δ) hlim hδ6 hδω hlen hws hrep_len hrep_ws
    (d := 1) (i := .b .z) (o := .x) (by decide) (by decide)
    a (pushEnv yn Fin.elim0) (n := n) hin
  simpa only [toDepth1, EvalVar, yn] using h

theorem name_bindStep_jumpAt {γ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ)
    {δ : Ordinal.{u}} (hδ6 : γ + 6 ≤ δ) (hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {φ : Formula} {n : ℕ}
    (hφ : Name δ (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit hlim) hδ6) φ n) :
    Name δ (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit hlim) hδ6)
      (bindStep φ (toDepth1 (jumpAt R_len R_ws)))
      (D.{u} γ (Ordinal.omega0_le_of_isSuccLimit hlim) n) := by
  refine name_bindStep (R := toDepth1 (jumpAt R_len R_ws))
    (k := n) (m := D.{u} γ (Ordinal.omega0_le_of_isSuccLimit hlim) n) hφ
    (toDepth1_valid (jumpAt_relWellScoped hlen hws)) ?_
  intro a
  exact eval_toDepth1_jumpAt_iff hlim hδ6 hδω hlen hws hrep_len hrep_ws n a

/-! ## Directed regressions -/

private theorem paddedCandidates_eq_singleton_zero_of_lt_three {γ : Ordinal.{u}}
    {hγ : Ordinal.omega0 ≤ γ} {n : ℕ} (hn : n < 3) :
    paddedCandidates γ hγ n = {0} := by
  rw [paddedCandidates]
  have hC : candidateFinset γ hγ n = ∅ := by
    ext k
    simp [candidates_eq_empty_of_lt_three γ hγ hn]
  rw [hC]
  simp

private theorem max_paddedCandidates_of_lt_three {γ : Ordinal.{u}}
    {hγ : Ordinal.omega0 ≤ γ} {n : ℕ} (hn : n < 3) :
    (paddedCandidates γ hγ n).max' (Finset.insert_nonempty 0 _) = 0 := by
  simp only [paddedCandidates_eq_singleton_zero_of_lt_three hn, Finset.max'_singleton]

private theorem omega0_add_six_le_omega0_add_omega0 :
    Ordinal.omega0.{u} + (6 : Ordinal.{u}) ≤
      Ordinal.omega0.{u} + Ordinal.omega0.{u} :=
  add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _

theorem vOmegaSix_namesInAt_invalid_zero_false {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {k : ℕ} (A : RankModel (Ordinal.omega0.{u} + 6))
    (env : Fin 2 → RankModel (Ordinal.omega0.{u} + 6))
    (hM : (EvalVar (varAt 1) (varAt_wellScoped (d := 2) (by omega)) A env).val =
      ZFSet.vonNeumann Ordinal.omega0.{u})
    (hC : (EvalVar .x (by decide : WellScopedVar 2 .x = true) A env).val =
      vnNat.{u} 0)
    (hK : (EvalVar (varAt 0) (varAt_wellScoped (d := 2) (by omega)) A env).val =
      vnNat.{u} k) :
    ¬ Eval rankMem (namesInAt R_ws (varAt 1) .x (varAt 0))
        (namesInAt_wellScoped hws (varAt_wellScoped (d := 2) (by omega))
          (by decide : WellScopedVar 2 .x = true)
          (varAt_wellScoped (d := 2) (by omega))) A env := by
  intro h
  rw [eval_namesInAt_rankMem_iff (γ := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 6) Ordinal.isSuccLimit_omega0 le_rfl
    omega0_add_six_le_omega0_add_omega0 hws hrep
    (varAt_wellScoped (d := 2) (by omega)) (by decide)
    (varAt_wellScoped (d := 2) (by omega)) A env hM hC hK] at h
  rcases h with ⟨φ, hφcode, -⟩
  exact codeFormula_ne_zero φ hφcode

theorem vOmegaSix_namesInAt_badTag_false {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {k : ℕ} (A : RankModel (Ordinal.omega0.{u} + 6))
    (env : Fin 2 → RankModel (Ordinal.omega0.{u} + 6))
    (hM : (EvalVar (varAt 1) (varAt_wellScoped (d := 2) (by omega)) A env).val =
      ZFSet.vonNeumann Ordinal.omega0.{u})
    (hC : (EvalVar .x (by decide : WellScopedVar 2 .x = true) A env).val =
      vnNat.{u} (tagPair 5 0))
    (hK : (EvalVar (varAt 0) (varAt_wellScoped (d := 2) (by omega)) A env).val =
      vnNat.{u} k) :
    ¬ Eval rankMem (namesInAt R_ws (varAt 1) .x (varAt 0))
        (namesInAt_wellScoped hws (varAt_wellScoped (d := 2) (by omega))
          (by decide : WellScopedVar 2 .x = true)
          (varAt_wellScoped (d := 2) (by omega))) A env := by
  intro h
  rw [eval_namesInAt_rankMem_iff (γ := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 6) Ordinal.isSuccLimit_omega0 le_rfl
    omega0_add_six_le_omega0_add_omega0 hws hrep
    (varAt_wellScoped (d := 2) (by omega)) (by decide)
    (varAt_wellScoped (d := 2) (by omega)) A env hM hC hK] at h
  rcases h with ⟨φ, hφcode, -⟩
  have hd := decodeFormula_codeFormula φ
  rw [hφcode, decodeFormula_badTag (by decide : 5 ≤ 5)] at hd
  cases hd

theorem vOmegaSix_namesInAt_zeroFormula_true {R_ws : RelBuilder}
    (hws : RelWellScoped R_ws)
    (hrep : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    (A : RankModel (Ordinal.omega0.{u} + 6))
    (env : Fin 2 → RankModel (Ordinal.omega0.{u} + 6))
    (hM : (EvalVar (varAt 1) (varAt_wellScoped (d := 2) (by omega)) A env).val =
      ZFSet.vonNeumann Ordinal.omega0.{u})
    (hC : (EvalVar .x (by decide : WellScopedVar 2 .x = true) A env).val =
      vnNat.{u} (codeFormula zeroFormula))
    (hK : (EvalVar (varAt 0) (varAt_wellScoped (d := 2) (by omega)) A env).val =
      vnNat.{u} 0) :
    Eval rankMem (namesInAt R_ws (varAt 1) .x (varAt 0))
      (namesInAt_wellScoped hws (varAt_wellScoped (d := 2) (by omega))
        (by decide : WellScopedVar 2 .x = true)
        (varAt_wellScoped (d := 2) (by omega))) A env := by
  refine (eval_namesInAt_rankMem_iff (γ := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 6)
    Ordinal.isSuccLimit_omega0 le_rfl omega0_add_six_le_omega0_add_omega0 hws hrep
    (varAt_wellScoped (d := 2) (by omega)) (by decide)
    (varAt_wellScoped (d := 2) (by omega)) A env hM hC hK).mpr ?_
  exact ⟨zeroFormula, rfl, zeroFormula_names_zero (γ := Ordinal.omega0.{u}) le_rfl⟩

/-! ### Directed jump regressions -/

theorem isSuccLimit_omega0_mul_two :
    Order.IsSuccLimit (Ordinal.omega0.{u} * 2) := by
  rw [Ordinal.mul_two]
  exact Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0

private theorem eval_toDepth1_jumpAt_one_of_lt_three {γ δ : Ordinal.{u}}
    (hlim : Order.IsSuccLimit γ) (hδ6 : γ + 6 ≤ δ) (hδω : δ ≤ γ + Ordinal.omega0)
    {R_len R_ws : RelBuilder} (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode))
    {n : ℕ} (hn : n < 3) :
    Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws))
        ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit hlim) hδ6) 1⟩
        (pushEnv
          ⟨vnNat.{u} n, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit hlim) hδ6) n⟩
          Fin.elim0) := by
  refine (eval_toDepth1_jumpAt_iff (γ := γ) (δ := δ) hlim hδ6 hδω hlen hws
    hrep_len hrep_ws n
    ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
      (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit hlim) hδ6) 1⟩).mpr ?_
  rw [D_eq_one_of_lt_three γ (Ordinal.omega0_le_of_isSuccLimit hlim) hn]

/-- At `V_{ω+6}`, `jumpAt` at `n = 0` outputs `1` (the empty candidate set). -/
theorem vOmega_add_six_jumpAt_zero_one {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws))
        ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
            (Ordinal.isSuccLimit_omega0)) le_rfl) 1⟩
        (pushEnv
          ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
              (Ordinal.isSuccLimit_omega0)) le_rfl) 0⟩
          Fin.elim0) :=
  eval_toDepth1_jumpAt_one_of_lt_three (γ := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 6) Ordinal.isSuccLimit_omega0 le_rfl
    omega0_add_six_le_omega0_add_omega0 hlen hws hrep_len hrep_ws (by decide : (0 : ℕ) < 3)

/-- At `V_{ω+6}`, `jumpAt` at `n = 2` outputs `1` (the empty candidate set). -/
theorem vOmega_add_six_jumpAt_two_one {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws))
        ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
            (Ordinal.isSuccLimit_omega0)) le_rfl) 1⟩
        (pushEnv
          ⟨vnNat.{u} 2, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
              (Ordinal.isSuccLimit_omega0)) le_rfl) 2⟩
          Fin.elim0) :=
  eval_toDepth1_jumpAt_one_of_lt_three (γ := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 6) Ordinal.isSuccLimit_omega0 le_rfl
    omega0_add_six_le_omega0_add_omega0 hlen hws hrep_len hrep_ws (by decide : (2 : ℕ) < 3)

/-- At `V_{ω+ω}`, `jumpAt` at `n = 0` outputs `1`. -/
theorem vOmega_add_omega_jumpAt_zero_one {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws))
        ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
            (Ordinal.isSuccLimit_omega0))
            (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _)) 1⟩
        (pushEnv
          ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
              (Ordinal.isSuccLimit_omega0))
              (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _)) 0⟩
          Fin.elim0) :=
  eval_toDepth1_jumpAt_one_of_lt_three (γ := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + Ordinal.omega0.{u}) Ordinal.isSuccLimit_omega0
    (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _) le_rfl
    hlen hws hrep_len hrep_ws (by decide : (0 : ℕ) < 3)

/-- At `V_{ω+ω}`, `jumpAt` at `n = 2` outputs `1`. -/
theorem vOmega_add_omega_jumpAt_two_one {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws))
        ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
            (Ordinal.isSuccLimit_omega0))
            (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _)) 1⟩
        (pushEnv
          ⟨vnNat.{u} 2, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
              (Ordinal.isSuccLimit_omega0))
              (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _)) 2⟩
          Fin.elim0) :=
  eval_toDepth1_jumpAt_one_of_lt_three (γ := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + Ordinal.omega0.{u}) Ordinal.isSuccLimit_omega0
    (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _) le_rfl
    hlen hws hrep_len hrep_ws (by decide : (2 : ℕ) < 3)

/-- At `V_{ω·2+6}`, `jumpAt` at `n = 0` outputs `1`. -/
theorem vOmegaMulTwo_add_six_jumpAt_zero_one {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws))
        ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
            (isSuccLimit_omega0_mul_two)) le_rfl) 1⟩
        (pushEnv
          ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
              (isSuccLimit_omega0_mul_two)) le_rfl) 0⟩
          Fin.elim0) :=
  eval_toDepth1_jumpAt_one_of_lt_three (γ := Ordinal.omega0.{u} * 2)
    (δ := Ordinal.omega0.{u} * 2 + 6) isSuccLimit_omega0_mul_two le_rfl
    (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _)
    hlen hws hrep_len hrep_ws (by decide : (0 : ℕ) < 3)

/-- At `V_{ω·2+6}`, `jumpAt` at `n = 2` outputs `1`. -/
theorem vOmegaMulTwo_add_six_jumpAt_two_one {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws))
        ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
            (isSuccLimit_omega0_mul_two)) le_rfl) 1⟩
        (pushEnv
          ⟨vnNat.{u} 2, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
              (isSuccLimit_omega0_mul_two)) le_rfl) 2⟩
          Fin.elim0) :=
  eval_toDepth1_jumpAt_one_of_lt_three (γ := Ordinal.omega0.{u} * 2)
    (δ := Ordinal.omega0.{u} * 2 + 6) isSuccLimit_omega0_mul_two le_rfl
    (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _)
    hlen hws hrep_len hrep_ws (by decide : (2 : ℕ) < 3)

/-- At `V_{ω·2+ω}`, `jumpAt` at `n = 0` outputs `1`. -/
theorem vOmegaMulTwo_add_omega_jumpAt_zero_one {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws))
        ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
            (isSuccLimit_omega0_mul_two))
            (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _)) 1⟩
        (pushEnv
          ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
              (isSuccLimit_omega0_mul_two))
              (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _)) 0⟩
          Fin.elim0) :=
  eval_toDepth1_jumpAt_one_of_lt_three (γ := Ordinal.omega0.{u} * 2)
    (δ := Ordinal.omega0.{u} * 2 + Ordinal.omega0.{u}) isSuccLimit_omega0_mul_two
    (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _) le_rfl
    hlen hws hrep_len hrep_ws (by decide : (0 : ℕ) < 3)

/-- At `V_{ω·2+ω}`, `jumpAt` at `n = 2` outputs `1`. -/
theorem vOmegaMulTwo_add_omega_jumpAt_two_one {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws))
        ⟨vnNat.{u} 1, vnNat_mem_vonNeumann_of_omega0_le
          (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
            (isSuccLimit_omega0_mul_two))
            (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _)) 1⟩
        (pushEnv
          ⟨vnNat.{u} 2, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
              (isSuccLimit_omega0_mul_two))
              (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _)) 2⟩
          Fin.elim0) :=
  eval_toDepth1_jumpAt_one_of_lt_three (γ := Ordinal.omega0.{u} * 2)
    (δ := Ordinal.omega0.{u} * 2 + Ordinal.omega0.{u}) isSuccLimit_omega0_mul_two
    (add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) _) le_rfl
    hlen hws hrep_len hrep_ws (by decide : (2 : ℕ) < 3)

/-- A non-natural output `V_ω` is rejected by `jumpAt` in `V_{ω+6}`. -/
theorem vOmegaSix_jumpAt_nonNatural_output_false {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    ¬ Eval rankMem (toDepth1 (jumpAt R_len R_ws))
        (toDepth1_valid (jumpAt_relWellScoped hlen hws))
        ⟨ZFSet.vonNeumann Ordinal.omega0.{u},
          ZFSet.vonNeumann_mem_of_lt
            (lt_add_of_pos_right Ordinal.omega0.{u}
              (Nat.cast_lt.mpr (by decide : (0 : ℕ) < 6)))⟩
        (pushEnv
          ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
            (omega0_le_of_add_le (Ordinal.omega0_le_of_isSuccLimit
              (Ordinal.isSuccLimit_omega0)) le_rfl) 0⟩
          Fin.elim0) := by
  intro h
  have h' := (eval_toDepth1_jumpAt_iff (γ := Ordinal.omega0.{u})
    (δ := Ordinal.omega0.{u} + 6) Ordinal.isSuccLimit_omega0 le_rfl
    omega0_add_six_le_omega0_add_omega0 hlen hws hrep_len hrep_ws 0
    ⟨ZFSet.vonNeumann Ordinal.omega0.{u},
      ZFSet.vonNeumann_mem_of_lt
        (lt_add_of_pos_right Ordinal.omega0.{u}
          (Nat.cast_lt.mpr (by decide : (0 : ℕ) < 6)))⟩).mp h
  rw [D_eq_one_of_lt_three Ordinal.omega0.{u}
    (Ordinal.omega0_le_of_isSuccLimit (Ordinal.isSuccLimit_omega0))
    (by decide : (0 : ℕ) < 3)] at h'
  have hrank := congrArg ZFSet.rank h'
  simp only [ZFSet.rank_vonNeumann, rank_vnNat] at hrank
  exact (ne_of_lt (Ordinal.natCast_lt_omega0 1)) (by simpa using hrank.symm)

/-- The local alias `jumpAt .x .x` is false at `n = 0` in `V_{ω+6}`: the input
`0` and the output `1` cannot be the same value. -/
theorem vOmegaSix_jumpAt_alias_x_x_false {R_len R_ws : RelBuilder}
    (hlen : RelWellScoped R_len) (hws : RelWellScoped R_ws)
    (hrep_len : RelRepresents.{u} R_len hlen lenCode)
    (hrep_ws : RelRepresents.{u} R_ws hws (Nat.unpaired wellScopedCode)) :
    ¬ Eval rankMem (jumpAt R_len R_ws .x .x)
        (jumpAt_relWellScoped hlen hws (d := 0) (by decide) (by decide))
        ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
          (le_self_add (a := Ordinal.omega0.{u}) (b := (6 : Ordinal.{u}))) 0⟩
        Fin.elim0 := by
  intro h
  have h' := (eval_jumpAt_iff (γ := Ordinal.omega0.{u}) (δ := Ordinal.omega0.{u} + 6)
    Ordinal.isSuccLimit_omega0 le_rfl omega0_add_six_le_omega0_add_omega0
    hlen hws hrep_len hrep_ws (d := 0) (i := .x) (o := .x)
    (by decide : WellScopedVar 0 .x = true) (by decide : WellScopedVar 0 .x = true)
    ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le
      (le_self_add (a := Ordinal.omega0.{u}) (b := (6 : Ordinal.{u}))) 0⟩
    Fin.elim0 (n := 0) (by rfl)).mp h
  rw [D_eq_one_of_lt_three Ordinal.omega0.{u}
    (Ordinal.omega0_le_of_isSuccLimit (Ordinal.isSuccLimit_omega0))
    (by decide : (0 : ℕ) < 3)] at h'
  have h01 : (0 : ℕ) = 1 := vnNat_injective (by simpa only [EvalVar] using h')
  omega

/-! ## Uniform `+ω` single-step domination -/

/-- There is one uniform threshold `C` such that for every limit ordinal `γ`
(with `ω ≤ γ`) and every `n ≥ C`, the diagonal function strictly grows from
`γ` to `γ + ω`: `D_γ(n) < D_{γ+ω}(n)`. -/
theorem uniform_plus_omega_domination :
    ∃ C : ℕ,
      ∀ {γ : Ordinal.{u}} (hlim : Order.IsSuccLimit γ),
        let hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
        let hγω : Ordinal.omega0 ≤ γ + Ordinal.omega0 :=
          hγ.trans (le_self_add (a := γ) (b := Ordinal.omega0))
        ∀ n : ℕ, C ≤ n →
          D.{u} γ hγ n < D.{u} (γ + Ordinal.omega0) hγω n := by
  obtain ⟨R_len, hlen, hrep_len⟩ := lenCode_representable.{u}
  obtain ⟨R_ws, hws, hrep_ws⟩ := wellScopedCode_representable.{u}
  let R_jump : Formula := toDepth1 (jumpAt R_len R_ws)
  let C₀ : ℕ := 26 + R_jump.len
  obtain ⟨C, hCpos, hbudget⟩ := exists_log_budget_bound C₀
  refine ⟨C, ?_⟩
  intro γ hlim
  dsimp only
  intro n hn
  have hγ : Ordinal.omega0 ≤ γ := Ordinal.omega0_le_of_isSuccLimit hlim
  have hγω : Ordinal.omega0 ≤ γ + Ordinal.omega0 :=
    hγ.trans (le_self_add (a := γ) (b := Ordinal.omega0))
  have hδ6 : γ + 6 ≤ γ + Ordinal.omega0 :=
    add_le_add_right (le_of_lt (Ordinal.natCast_lt_omega0 6)) γ
  have hδω : γ + Ordinal.omega0 ≤ γ + Ordinal.omega0 := le_rfl
  have hnpos : 0 < n := lt_of_lt_of_le hCpos hn
  let φ : Formula := bindStep (binaryFormula n) R_jump
  have hφname : Name (γ + Ordinal.omega0) hγω φ (D.{u} γ hγ n) :=
    name_bindStep_jumpAt (δ := γ + Ordinal.omega0) hlim hδ6 hδω hlen hws hrep_len hrep_ws
      (binaryFormula_names hγω n)
  have hlen' : φ.len ≤ n := by
    have hb := hbudget n hn
    have hlenEq : φ.len =
        (binaryFormula n).len + bindXCost 0 (binaryFormula n) + R_jump.len + 2 :=
      bindStep_len _ _
    have hpot := binaryFormula_potential n hnpos
    have hw := binaryTailWeight_le_log2 n
    have hpot' : (binaryFormula n).len + bindXCost 0 (binaryFormula n) =
        24 + 278 * Nat.log2 n + 58 * binaryTailWeight n := by
      have hfold : (binaryFormula n).len + bindXCost 0 (binaryFormula n) =
          bindPotential (binaryFormula n) := rfl
      rw [hfold, hpot, oneFormula_bindPotential]
    have hC₀ : C₀ = 26 + R_jump.len := rfl
    omega
  exact lt_D_of_name (n := n) hlen' hφname


/-! ## Axiom audit -/

#print axioms varAt_wellScoped
#print axioms namesInAt
#print axioms namesInAt_wellScoped
#print axioms inPaddedCandAt
#print axioms inPaddedCandAt_wellScoped
#print axioms isMaxPaddedAt
#print axioms isMaxPaddedAt_wellScoped
#print axioms jumpAt
#print axioms jumpAt_relWellScoped
#print axioms eval_namesInAt_rankMem_iff
#print axioms eval_inPaddedCandAt_rankMem_iff
#print axioms eval_isMaxPaddedAt_rankMem_iff
#print axioms eval_jumpAt_iff
#print axioms eval_toDepth1_jumpAt_iff
#print axioms name_bindStep_jumpAt
#print axioms vOmegaSix_namesInAt_invalid_zero_false
#print axioms vOmegaSix_namesInAt_badTag_false
#print axioms vOmegaSix_namesInAt_zeroFormula_true
#print axioms isSuccLimit_omega0_mul_two
#print axioms vOmega_add_six_jumpAt_zero_one
#print axioms vOmega_add_six_jumpAt_two_one
#print axioms vOmega_add_omega_jumpAt_zero_one
#print axioms vOmega_add_omega_jumpAt_two_one
#print axioms vOmegaMulTwo_add_six_jumpAt_zero_one
#print axioms vOmegaMulTwo_add_six_jumpAt_two_one
#print axioms vOmegaMulTwo_add_omega_jumpAt_zero_one
#print axioms vOmegaMulTwo_add_omega_jumpAt_two_one
#print axioms vOmegaSix_jumpAt_nonNatural_output_false
#print axioms vOmegaSix_jumpAt_alias_x_x_false
#print axioms uniform_plus_omega_domination

end Kether
