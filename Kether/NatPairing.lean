/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.ArithmeticOps
public import Mathlib.Data.Nat.Pairing

/-!
# Object-language `Nat.pair`, bounded projections and pair closure

This file implements the object-language pairing builder following the exact
definition `Nat.pair a b = if a < b then b*b + a else a*a + a + b`, the
bounded left/right projections (with `D = inp + 1`, hence valid in every
`V_γ` including `V_{ω+1}`), and the pairing closure of unary relation builders.
-/

@[expose] public section

namespace Kether

universe u

/-! ## Object-language pairing -/

/-- Object-language `Nat.pair`: branch on `a < b`, then compute either
`b * b + a` or `a * a + a + b`. -/
def natPairAt (a b out : Var) : Formula :=
  let branch1 : Formula :=
    .c (.m a b)
      (.q (.c (mulAt (liftVar b) (liftVar b) (.b .z))
        (addAt (.b .z) (liftVar a) (liftVar out))))
  let branch2 : Formula :=
    .c (.n (.m a b))
      (.q (.q
        (.c (mulAt (liftVar (liftVar a)) (liftVar (liftVar a)) (.b (.s .z)))
          (.c (addAt (.b (.s .z)) (liftVar (liftVar a)) (.b .z))
            (addAt (.b .z) (liftVar (liftVar b)) (liftVar (liftVar out)))))))
  orF branch1 branch2

/-- Bounded left projection: `out` is a natural member of `inp + 1` and
`Nat.pair out b = inp` for some `b ∈ inp + 1`. -/
def leftAt (inp out : Var) : Formula :=
  .q
    (.c
      (succAt (liftVar inp) (.b .z))
      (.c
        (.m (liftVar out) (.b .z))
        (.q
          (.c
            (.m (.b .z) (.b (.s .z)))
            (natPairAt
              (liftVar (liftVar out))
              (.b .z)
              (liftVar (liftVar inp)))))))

/-- Bounded right projection: `out` is a natural member of `inp + 1` and
`Nat.pair a out = inp` for some `a ∈ inp + 1`. -/
def rightAt (inp out : Var) : Formula :=
  .q
    (.c
      (succAt (liftVar inp) (.b .z))
      (.c
        (.m (liftVar out) (.b .z))
        (.q
          (.c
            (.m (.b .z) (.b (.s .z)))
            (natPairAt
              (.b .z)
              (liftVar (liftVar out))
              (liftVar (liftVar inp)))))))

/-- Pairing closure of two unary builders: `pairRel R₁ R₂ inp out` says
`out = Nat.pair (f inp) (g inp)` when `R₁` represents `f` and `R₂` represents `g`. -/
def pairRel (R₁ R₂ : RelBuilder) (inp out : Var) : Formula :=
  .q (.q
    (.c
      (R₁ (liftVar (liftVar inp)) (.b (.s .z)))
      (.c
        (R₂ (liftVar (liftVar inp)) (.b .z))
        (natPairAt
          (.b (.s .z))
          (.b .z)
          (liftVar (liftVar out))))))

/-! ## Local well-scopedness helpers -/

private theorem m_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp [WellScoped, hu, hv]

private theorem n_ws {d : ℕ} {φ : Formula}
    (hφ : WellScoped d φ = true) :
    WellScoped d (.n φ) = true := by
  simpa only [WellScoped] using hφ

private theorem c_ws {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp [WellScoped, hφ, hψ]

private theorem q_ws {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true) :
    WellScoped d (.q φ) = true := hφ

/-! ## Arbitrary-proof evaluation bridges -/

private theorem evalVar_proof_irrel {M : Type u} {d : ℕ} {v : Var}
    (hv hv' : WellScopedVar d v = true) (a : M) (env : Fin d → M) :
    EvalVar v hv a env = EvalVar v hv' a env := by
  cases v with
  | x => rfl
  | b i =>
      simp only [EvalVar]

private theorem eval_addAt_iff_any
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    {h : WellScoped d (addAt a b o) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem (addAt a b o) h A env ↔
      (EvalVar o ho A env).val = vnNat.{u} (m + n) := by
  have he : (addAt_relWellScoped2 ha hb ho : WellScoped d (addAt a b o) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact addAt_represents2 (γ := γ) hγ (d := d) (i₁ := a) (i₂ := b) (o := o)
    ha hb ho A env m n hm hn

private theorem eval_mulAt_iff_any
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true)
    {h : WellScoped d (mulAt a b o) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem (mulAt a b o) h A env ↔
      (EvalVar o ho A env).val = vnNat.{u} (m * n) := by
  have he : (mulAt_relWellScoped2 ha hb ho : WellScoped d (mulAt a b o) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact mulAt_represents2 (γ := γ) hγ (d := d) (i₁ := a) (i₂ := b) (o := o)
    ha hb ho A env m n hm hn

private theorem eval_orF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (orF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (orF φ ψ) h a env ↔
      Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [orF, WellScoped, Bool.and_eq_true] using h
        exact hb.1) a env ∨
      Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [orF, WellScoped, Bool.and_eq_true] using h
        exact hb.2) a env := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    simpa only [orF, WellScoped, Bool.and_eq_true] using h
  have he : (orF_wellScoped hb.1 hb.2 : WellScoped d (orF φ ψ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_orF_iff (E := E) (hφ := hb.1) (hψ := hb.2) a env

private theorem eval_m_rankMem_iff_any {γ : Ordinal.{u}} {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (.m u v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (.m u v) h A env ↔
      (EvalVar u hu A env).val ∈ (EvalVar v hv A env).val := by
  simp only [Eval, rankMem]

/-- Evaluation of the first pairing branch: `a < b` and `b*b + a`. -/
private theorem pairBranch1_eval_iff
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true)
    {h : WellScoped d
      (.c (.m a b)
        (.q (.c (mulAt (liftVar b) (liftVar b) (.b .z))
          (addAt (.b .z) (liftVar a) (liftVar out))))) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem
      (.c (.m a b)
        (.q (.c (mulAt (liftVar b) (liftVar b) (.b .z))
          (addAt (.b .z) (liftVar a) (liftVar out)))))
      h A env ↔
      (m < n ∧ (EvalVar out ho A env).val = vnNat.{u} (n * n + m)) := by
  have hb1 : WellScopedVar (d + 1) (liftVar b) = true := liftVar_wellScoped hb
  have ha1 : WellScopedVar (d + 1) (liftVar a) = true := liftVar_wellScoped ha
  have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
  have hD : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  constructor
  · intro h'
    simp only [Eval] at h'
    rcases h' with ⟨hlt, p, hmul, hadd⟩
    have hlt' : m < n := by
      have hmem : (EvalVar a ha A env).val ∈ (EvalVar b hb A env).val := by
        simpa only [rankMem] using hlt
      rw [hm, hn, vnNat_mem_iff] at hmem
      exact hmem
    have hbv : (EvalVar (liftVar b) hb1 A (pushEnv p env)).val = vnNat.{u} n := by
      rw [evalVar_liftVar_any (hv := hb)]
      exact hn
    have hpval : p.val = vnNat.{u} (n * n) := by
      have h' := (eval_mulAt_iff_any (γ := γ) hγ (d := d + 1)
        (a := liftVar b) (b := liftVar b) (o := .b .z)
        hb1 hb1 hD (A := A) (env := pushEnv p env) n n hbv hbv).mp hmul
      simpa only [evalVar_bound_zero] using h'
    have hpval' : (EvalVar (.b .z) hD A (pushEnv p env)).val = vnNat.{u} (n * n) := by
      simpa only [evalVar_bound_zero] using hpval
    have ham : (EvalVar (liftVar a) ha1 A (pushEnv p env)).val = vnNat.{u} m := by
      rw [evalVar_liftVar_any (hv := ha)]
      exact hm
    have hout' := (eval_addAt_iff_any (γ := γ) hγ (d := d + 1)
      (a := .b .z) (b := liftVar a) (o := liftVar out)
      hD ha1 ho1 (A := A) (env := pushEnv p env) (n * n) m hpval' ham).mp hadd
    refine ⟨hlt', ?_⟩
    rw [evalVar_liftVar_any (hv := ho)] at hout'
    exact hout'
  · rintro ⟨hlt, hout⟩
    let p : RankModel γ :=
      ⟨vnNat.{u} (n * n), vnNat_mem_vonNeumann_of_omega0_le hγ (n * n)⟩
    have hbv : (EvalVar (liftVar b) hb1 A (pushEnv p env)).val = vnNat.{u} n := by
      rw [evalVar_liftVar_any (hv := hb)]
      exact hn
    have hpvalp : (EvalVar (.b .z) hD A (pushEnv p env)).val = vnNat.{u} (n * n) := by
      rfl
    have ham : (EvalVar (liftVar a) ha1 A (pushEnv p env)).val = vnNat.{u} m := by
      rw [evalVar_liftVar_any (hv := ha)]
      exact hm
    have hout' : (EvalVar (liftVar out) ho1 A (pushEnv p env)).val = vnNat.{u} (n * n + m) := by
      rw [evalVar_liftVar_any (hv := ho)]
      exact hout
    simp only [Eval]
    refine ⟨?_, p, ?_, ?_⟩
    · simpa only [rankMem, hm, hn, vnNat_mem_iff] using hlt
    · exact (eval_mulAt_iff_any (γ := γ) hγ (d := d + 1)
      (a := liftVar b) (b := liftVar b) (o := .b .z)
      hb1 hb1 hD (A := A) (env := pushEnv p env) n n hbv hbv).mpr hpvalp
    · exact (eval_addAt_iff_any (γ := γ) hγ (d := d + 1)
      (a := .b .z) (b := liftVar a) (o := liftVar out)
      hD ha1 ho1 (A := A) (env := pushEnv p env) (n * n) m hpvalp ham).mpr hout'

/-- Evaluation of the second pairing branch: `¬ a < b` and `a*a + a + b`. -/
private theorem pairBranch2_eval_iff
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true)
    {h : WellScoped d
      (.c (.n (.m a b))
        (.q (.q
          (.c (mulAt (liftVar (liftVar a)) (liftVar (liftVar a)) (.b (.s .z)))
            (.c (addAt (.b (.s .z)) (liftVar (liftVar a)) (.b .z))
              (addAt (.b .z) (liftVar (liftVar b)) (liftVar (liftVar out)))))))) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (m n : ℕ)
    (hm : (EvalVar a ha A env).val = vnNat.{u} m)
    (hn : (EvalVar b hb A env).val = vnNat.{u} n) :
    Eval rankMem
      (.c (.n (.m a b))
        (.q (.q
          (.c (mulAt (liftVar (liftVar a)) (liftVar (liftVar a)) (.b (.s .z)))
            (.c (addAt (.b (.s .z)) (liftVar (liftVar a)) (.b .z))
              (addAt (.b .z) (liftVar (liftVar b)) (liftVar (liftVar out))))))))
      h A env ↔
      (¬ m < n ∧ (EvalVar out ho A env).val = vnNat.{u} (m * m + m + n)) := by
  have ha2 : WellScopedVar (d + 2) (liftVar (liftVar a)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ha)
  have hb2 : WellScopedVar (d + 2) (liftVar (liftVar b)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hb)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hD1 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hD0 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  constructor
  · intro h'
    simp only [Eval] at h'
    rcases h' with ⟨hnot, p, q, hmul, hadd1, hadd2⟩
    have hnot' : ¬ m < n := by
      intro hlt
      apply hnot
      simpa only [rankMem, hm, hn, vnNat_mem_iff] using hlt
    have ha2m : (EvalVar (liftVar (liftVar a)) ha2 A
        (pushEnv q (pushEnv p env))).val = vnNat.{u} m := by
      rw [evalVar_lift2_any (hv := ha)]
      exact hm
    have hb2n : (EvalVar (liftVar (liftVar b)) hb2 A
        (pushEnv q (pushEnv p env))).val = vnNat.{u} n := by
      rw [evalVar_lift2_any (hv := hb)]
      exact hn
    have ho2val : (EvalVar (liftVar (liftVar out)) ho2 A
        (pushEnv q (pushEnv p env))).val = (EvalVar out ho A env).val := by
      rw [evalVar_lift2_any (hv := ho)]
    have hpv : (EvalVar (.b (.s .z)) hD1 A (pushEnv q (pushEnv p env))) = p := by
      rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
      exact evalVar_bound_zero A p env
    have hqv : (EvalVar (.b .z) hD0 A (pushEnv q (pushEnv p env))) = q :=
      evalVar_bound_zero A q (pushEnv p env)
    have hpval : p.val = vnNat.{u} (m * m) := by
      have h' := (eval_mulAt_iff_any (γ := γ) hγ (d := d + 2)
        (a := liftVar (liftVar a)) (b := liftVar (liftVar a)) (o := .b (.s .z))
        ha2 ha2 hD1 (A := A) (env := pushEnv q (pushEnv p env)) m m ha2m ha2m).mp hmul
      simpa only [hpv] using h'
    have hqval : q.val = vnNat.{u} (m * m + m) := by
      have hpq :
          (EvalVar (.b (.s .z)) hD1 A (pushEnv q (pushEnv p env))).val =
            vnNat.{u} (m * m) := by
        rw [hpv]; exact hpval
      have h' := (eval_addAt_iff_any (γ := γ) hγ (d := d + 2)
        (a := .b (.s .z)) (b := liftVar (liftVar a)) (o := .b .z)
        hD1 ha2 hD0 (A := A) (env := pushEnv q (pushEnv p env)) (m * m) m hpq ha2m).mp hadd1
      simpa only [hqv] using h'
    have hqval' :
        (EvalVar (.b .z) hD0 A (pushEnv q (pushEnv p env))).val =
          vnNat.{u} (m * m + m) := by
      rw [hqv]; exact hqval
    have hout' := (eval_addAt_iff_any (γ := γ) hγ (d := d + 2)
      (a := .b .z) (b := liftVar (liftVar b)) (o := liftVar (liftVar out))
      hD0 hb2 ho2 (A := A) (env := pushEnv q (pushEnv p env)) (m * m + m) n hqval' hb2n).mp hadd2
    rw [ho2val] at hout'
    exact ⟨hnot', hout'⟩
  · rintro ⟨hnot, hout⟩
    let p : RankModel γ :=
      ⟨vnNat.{u} (m * m), vnNat_mem_vonNeumann_of_omega0_le hγ (m * m)⟩
    let q : RankModel γ :=
      ⟨vnNat.{u} (m * m + m), vnNat_mem_vonNeumann_of_omega0_le hγ (m * m + m)⟩
    have ha2m : (EvalVar (liftVar (liftVar a)) ha2 A
        (pushEnv q (pushEnv p env))).val = vnNat.{u} m := by
      rw [evalVar_lift2_any (hv := ha)]
      exact hm
    have hb2n : (EvalVar (liftVar (liftVar b)) hb2 A
        (pushEnv q (pushEnv p env))).val = vnNat.{u} n := by
      rw [evalVar_lift2_any (hv := hb)]
      exact hn
    have ho2val : (EvalVar (liftVar (liftVar out)) ho2 A
        (pushEnv q (pushEnv p env))).val = vnNat.{u} (m * m + m + n) := by
      rw [evalVar_lift2_any (hv := ho)]
      exact hout
    have hpv : (EvalVar (.b (.s .z)) hD1 A (pushEnv q (pushEnv p env))) = p := by
      rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
      exact evalVar_bound_zero A p env
    have hqv : (EvalVar (.b .z) hD0 A (pushEnv q (pushEnv p env))) = q :=
      evalVar_bound_zero A q (pushEnv p env)
    have hpval :
        (EvalVar (.b (.s .z)) hD1 A (pushEnv q (pushEnv p env))).val =
          vnNat.{u} (m * m) := by
      rw [hpv]
    have hqval :
        (EvalVar (.b .z) hD0 A (pushEnv q (pushEnv p env))).val =
          vnNat.{u} (m * m + m) := by
      rw [hqv]
    simp only [Eval]
    refine ⟨?_, p, q, ?_, ?_, ?_⟩
    · simpa only [rankMem, hm, hn, vnNat_mem_iff] using hnot
    · exact (eval_mulAt_iff_any (γ := γ) hγ (d := d + 2)
        (a := liftVar (liftVar a)) (b := liftVar (liftVar a)) (o := .b (.s .z))
        ha2 ha2 hD1 (A := A) (env := pushEnv q (pushEnv p env)) m m ha2m ha2m).mpr hpval
    · exact (eval_addAt_iff_any (γ := γ) hγ (d := d + 2)
        (a := .b (.s .z)) (b := liftVar (liftVar a)) (o := .b .z)
        hD1 ha2 hD0 (A := A) (env := pushEnv q (pushEnv p env)) (m * m) m hpval ha2m).mpr hqval
    · exact (eval_addAt_iff_any (γ := γ) hγ (d := d + 2)
        (a := .b .z) (b := liftVar (liftVar b)) (o := liftVar (liftVar out))
        hD0 hb2 ho2 (A := A) (env := pushEnv q (pushEnv p env)) (m * m + m) n hqval hb2n).mpr ho2val

private theorem natPair_branch1_wellScoped {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d
      (.c (.m a b)
        (.q (.c (mulAt (liftVar b) (liftVar b) (.b .z))
          (addAt (.b .z) (liftVar a) (liftVar out))))) = true := by
  have hb1 : WellScopedVar (d + 1) (liftVar b) = true := liftVar_wellScoped hb
  have ha1 : WellScopedVar (d + 1) (liftVar a) = true := liftVar_wellScoped ha
  have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
  have hD : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  apply c_ws (m_ws ha hb)
  apply q_ws
  apply c_ws
  · exact mulAt_relWellScoped2 hb1 hb1 hD
  · exact addAt_relWellScoped2 hD ha1 ho1

private theorem natPair_branch2_wellScoped {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d
      (.c (.n (.m a b))
        (.q (.q
          (.c (mulAt (liftVar (liftVar a)) (liftVar (liftVar a)) (.b (.s .z)))
            (.c (addAt (.b (.s .z)) (liftVar (liftVar a)) (.b .z))
              (addAt (.b .z) (liftVar (liftVar b)) (liftVar (liftVar out)))))))) = true := by
  have ha2 : WellScopedVar (d + 2) (liftVar (liftVar a)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ha)
  have hb2 : WellScopedVar (d + 2) (liftVar (liftVar b)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hb)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hD1 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hD0 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  apply c_ws
  · exact n_ws (m_ws ha hb)
  · apply q_ws
    apply q_ws
    apply c_ws
    · exact mulAt_relWellScoped2 ha2 ha2 hD1
    · apply c_ws
      · exact addAt_relWellScoped2 hD1 ha2 hD0
      · exact addAt_relWellScoped2 hD0 hb2 ho2

/-- `natPairAt` is uniformly well-scoped. -/
theorem natPairAt_relWellScoped2 : RelWellScoped2 natPairAt := by
  intro d a b out ha hb ho
  unfold natPairAt
  exact orF_wellScoped
    (natPair_branch1_wellScoped ha hb ho)
    (natPair_branch2_wellScoped ha hb ho)

/-- `natPairAt` represents `Nat.pair` uniformly in all parameters. -/
theorem natPairAt_represents2 :
    RelRepresents2.{u} natPairAt natPairAt_relWellScoped2 Nat.pair := by
  intro γ hγ d a b o ha hb ho A env m n hm hn
  let branch1 : Formula :=
    .c (.m a b)
      (.q (.c (mulAt (liftVar b) (liftVar b) (.b .z))
        (addAt (.b .z) (liftVar a) (liftVar o))))
  let branch2 : Formula :=
    .c (.n (.m a b))
      (.q (.q
        (.c (mulAt (liftVar (liftVar a)) (liftVar (liftVar a)) (.b (.s .z)))
          (.c (addAt (.b (.s .z)) (liftVar (liftVar a)) (.b .z))
            (addAt (.b .z) (liftVar (liftVar b)) (liftVar (liftVar o)))))))
  let hb1 : WellScoped d branch1 = true := natPair_branch1_wellScoped ha hb ho
  let hb2 : WellScoped d branch2 = true := natPair_branch2_wellScoped ha hb ho
  change Eval rankMem (orF branch1 branch2) (orF_wellScoped hb1 hb2) A env ↔
    (EvalVar o ho A env).val = vnNat.{u} (Nat.pair m n)
  rw [eval_orF_iff (hφ := hb1) (hψ := hb2)]
  rw [pairBranch1_eval_iff (γ := γ) hγ ha hb ho (A := A) (env := env) (m := m) (n := n) hm hn]
  rw [pairBranch2_eval_iff (γ := γ) hγ ha hb ho (A := A) (env := env) (m := m) (n := n) hm hn]
  by_cases h : m < n
  · simp [Nat.pair, h]
  · simp [Nat.pair, h]

/-- Arbitrary-proof evaluation bridge for `natPairAt`. -/
private theorem eval_natPairAt_iff_any
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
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

/-- `leftAt` is uniformly well-scoped. -/
theorem leftAt_relWellScoped : RelWellScoped leftAt := by
  intro d inp out hi ho
  have hin1 : WellScopedVar (d + 1) (liftVar inp) = true := liftVar_wellScoped hi
  have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
  have hD1 : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hi)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hb2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hD2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  unfold leftAt
  apply q_ws
  apply c_ws
  · exact succAt_wellScoped hin1 hD1
  · apply c_ws
    · exact m_ws ho1 hD1
    · apply q_ws
      apply c_ws
      · exact m_ws hb2 hD2
      · exact natPairAt_relWellScoped2 ho2 hb2 hin2

/-- `rightAt` is uniformly well-scoped. -/
theorem rightAt_relWellScoped : RelWellScoped rightAt := by
  intro d inp out hi ho
  have hin1 : WellScopedVar (d + 1) (liftVar inp) = true := liftVar_wellScoped hi
  have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
  have hD1 : WellScopedVar (d + 1) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hi)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hb2 : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  have hD2 : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  unfold rightAt
  apply q_ws
  apply c_ws
  · exact succAt_wellScoped hin1 hD1
  · apply c_ws
    · exact m_ws ho1 hD1
    · apply q_ws
      apply c_ws
      · exact m_ws hb2 hD2
      · exact natPairAt_relWellScoped2 hb2 ho2 hin2

/-- Pairing closure preserves uniform well-scopedness. -/
theorem pairRel_relWellScoped
    {R₁ R₂ : RelBuilder} (h₁ : RelWellScoped R₁) (h₂ : RelWellScoped R₂) :
    RelWellScoped (pairRel R₁ R₂) := by
  intro d inp out hi ho
  have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
    liftVar_wellScoped (liftVar_wellScoped hi)
  have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
    liftVar_wellScoped (liftVar_wellScoped ho)
  have hx : WellScopedVar (d + 2) (.b (.s .z)) = true := by
    simp [WellScopedVar, Index.toNat]
  have hy : WellScopedVar (d + 2) (.b .z) = true := by
    simp [WellScopedVar, Index.toNat]
  unfold pairRel
  apply q_ws
  apply q_ws
  apply c_ws
  · exact h₁ hin2 hx
  · apply c_ws
    · exact h₂ hin2 hy
    · exact natPairAt_relWellScoped2 hx hy ho2

/-- `leftAt` represents the first component of `Nat.unpair`, with bounded
membership in `inp + 1` guaranteeing that the output is a natural number even
in non-limit models such as `V_{ω+1}`. -/
theorem leftAt_represents :
    RelRepresents.{u} leftAt leftAt_relWellScoped (fun n => (Nat.unpair n).1) := by
  intro γ hγ d inp out hi ho A env n hin
  constructor
  · intro h
    simp only [leftAt, Eval] at h
    rcases h with ⟨D, hsucc, hmout, b, hbmem, hpair⟩
    have hD1 : WellScopedVar (d + 1) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hin1 : (EvalVar (liftVar inp) (liftVar_wellScoped hi) A (pushEnv D env)).val =
        vnNat.{u} n := by
      rw [evalVar_liftVar_any (hv := hi)]
      exact hin
    have hDval : D.val = vnNat.{u} (n + 1) := by
      have h' := (eval_succAt_of_input_any (γ := γ) hγ (d := d + 1)
        (inp := liftVar inp) (out := .b .z)
        (liftVar_wellScoped hi) hD1 A (pushEnv D env) n hin1).mp hsucc
      simpa only [evalVar_bound_zero] using h'
    have houtmem : (EvalVar out ho A env).val ∈ vnNat.{u} (n + 1) := by
      have h' : rankMem (EvalVar (liftVar out) (liftVar_wellScoped ho) A (pushEnv D env))
          (EvalVar (.b .z) hD1 A (pushEnv D env)) := hmout
      simpa only [rankMem, evalVar_liftVar_any (hv := ho), evalVar_bound_zero, hDval]
        using h'
    rcases (mem_vnNat_iff.mp houtmem) with ⟨k, hklt, hkval⟩
    have hbmem' : b.val ∈ vnNat.{u} (n + 1) := by
      change (EvalVar (.b .z) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv b (pushEnv D env))).val ∈
        (EvalVar (.b (.s .z)) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv b (pushEnv D env))).val at hbmem
      rw [evalVar_bound_zero,
        evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat]),
        evalVar_bound_zero, hDval] at hbmem
      exact hbmem
    rcases (mem_vnNat_iff.mp hbmem') with ⟨j, hjlt, hjval⟩
    have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
      liftVar_wellScoped (liftVar_wellScoped ho)
    have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
      liftVar_wellScoped (liftVar_wellScoped hi)
    have hb2 : WellScopedVar (d + 2) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hout2 : (EvalVar (liftVar (liftVar out)) ho2 A
        (pushEnv b (pushEnv D env))).val = vnNat.{u} k := by
      rw [evalVar_lift2_any (hv := ho)]
      exact hkval
    have hbval : (EvalVar (.b .z) hb2 A (pushEnv b (pushEnv D env))).val = vnNat.{u} j := by
      simpa only [evalVar_bound_zero] using hjval
    have hin2val : (EvalVar (liftVar (liftVar inp)) hin2 A
        (pushEnv b (pushEnv D env))).val = vnNat.{u} n := by
      rw [evalVar_lift2_any (hv := hi)]
      exact hin
    have hpairVal := (eval_natPairAt_iff_any (γ := γ) hγ (d := d + 2)
      (a := liftVar (liftVar out)) (b := .b .z) (o := liftVar (liftVar inp))
      ho2 hb2 hin2 A (pushEnv b (pushEnv D env)) k j hout2 hbval).mp hpair
    have hpn : Nat.pair k j = n := by
      have h := hin2val.symm.trans hpairVal
      exact (vnNat_injective h).symm
    have hun : k = (Nat.unpair n).1 := by
      have h := congrArg (fun x => (Nat.unpair x).1) hpn
      simpa only [Nat.unpair_pair] using h
    simp only [hkval, hun]
  · intro hout
    let k : ℕ := (Nat.unpair n).1
    let j : ℕ := (Nat.unpair n).2
    let D : RankModel γ :=
      ⟨vnNat.{u} (n + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (n + 1)⟩
    let b : RankModel γ :=
      ⟨vnNat.{u} j, vnNat_mem_vonNeumann_of_omega0_le hγ j⟩
    have hD1 : WellScopedVar (d + 1) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
    have hin1 : WellScopedVar (d + 1) (liftVar inp) = true := liftVar_wellScoped hi
    have houtval : (EvalVar out ho A env).val = vnNat.{u} k := by
      rw [hout]
    have hsucc : Eval rankMem (succAt (liftVar inp) (.b .z))
        (succAt_wellScoped hin1 hD1) A (pushEnv D env) := by
      refine (eval_succAt_of_input_any (γ := γ) hγ (d := d + 1)
        (inp := liftVar inp) (out := .b .z) hin1 hD1 A (pushEnv D env) n ?_).mpr ?_
      · rw [evalVar_liftVar_any (hv := hi)]
        exact hin
      · rfl
    have hmout : rankMem (EvalVar (liftVar out) ho1 A (pushEnv D env))
        (EvalVar (.b .z) hD1 A (pushEnv D env)) := by
      have hmem : (EvalVar out ho A env).val ∈ D.val := by
        rw [houtval]
        exact (vnNat_mem_iff k (n + 1)).mpr (by
          dsimp only [k, D]
          exact Nat.lt_succ_of_le (Nat.unpair_left_le n))
      change (EvalVar (liftVar out) ho1 A (pushEnv D env)).val ∈
        (EvalVar (.b .z) hD1 A (pushEnv D env)).val
      rw [evalVar_liftVar_any (hv := ho), evalVar_bound_zero]
      exact hmem
    have hbmem : rankMem
        (EvalVar (.b .z) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv b (pushEnv D env)))
        (EvalVar (.b (.s .z)) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv b (pushEnv D env))) := by
      have hmem : b.val ∈ D.val := by
        rw [show b.val = vnNat.{u} j from rfl]
        exact (vnNat_mem_iff j (n + 1)).mpr (by
          dsimp only [j, D]
          exact Nat.lt_succ_of_le (Nat.unpair_right_le n))
      change (EvalVar (.b .z) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv b (pushEnv D env))).val ∈
        (EvalVar (.b (.s .z)) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv b (pushEnv D env))).val
      rw [evalVar_bound_zero,
        evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat]),
        evalVar_bound_zero]
      exact hmem
    have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
      liftVar_wellScoped (liftVar_wellScoped ho)
    have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
      liftVar_wellScoped (liftVar_wellScoped hi)
    have hb2 : WellScopedVar (d + 2) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hout2 : (EvalVar (liftVar (liftVar out)) ho2 A
        (pushEnv b (pushEnv D env))).val = vnNat.{u} k := by
      rw [evalVar_lift2_any (hv := ho)]
      exact houtval
    have hbval : (EvalVar (.b .z) hb2 A (pushEnv b (pushEnv D env))).val = vnNat.{u} j := by
      rfl
    have hin2val : (EvalVar (liftVar (liftVar inp)) hin2 A
        (pushEnv b (pushEnv D env))).val = vnNat.{u} n := by
      rw [evalVar_lift2_any (hv := hi)]
      exact hin
    have hpair : Eval rankMem
        (natPairAt (liftVar (liftVar out)) (.b .z) (liftVar (liftVar inp)))
        (natPairAt_relWellScoped2 ho2 hb2 hin2) A (pushEnv b (pushEnv D env)) := by
      refine (eval_natPairAt_iff_any (γ := γ) hγ (d := d + 2)
        (a := liftVar (liftVar out)) (b := .b .z) (o := liftVar (liftVar inp))
        ho2 hb2 hin2 A (pushEnv b (pushEnv D env)) k j hout2 hbval).mpr ?_
      rw [hin2val]
      congr 1
      simpa only [k, j] using (Nat.pair_unpair n).symm
    simp only [leftAt, Eval]
    exact ⟨D, hsucc, hmout, b, hbmem, hpair⟩

/-- `rightAt` represents the second component of `Nat.unpair`, with bounded
membership in `inp + 1` guaranteeing that the output is a natural number even
in non-limit models such as `V_{ω+1}`. -/
theorem rightAt_represents :
    RelRepresents.{u} rightAt rightAt_relWellScoped (fun n => (Nat.unpair n).2) := by
  intro γ hγ d inp out hi ho A env n hin
  constructor
  · intro h
    simp only [rightAt, Eval] at h
    rcases h with ⟨D, hsucc, hmout, a, hamem, hpair⟩
    have hD1 : WellScopedVar (d + 1) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hin1 : (EvalVar (liftVar inp) (liftVar_wellScoped hi) A (pushEnv D env)).val =
        vnNat.{u} n := by
      rw [evalVar_liftVar_any (hv := hi)]
      exact hin
    have hDval : D.val = vnNat.{u} (n + 1) := by
      have h' := (eval_succAt_of_input_any (γ := γ) hγ (d := d + 1)
        (inp := liftVar inp) (out := .b .z)
        (liftVar_wellScoped hi) hD1 A (pushEnv D env) n hin1).mp hsucc
      simpa only [evalVar_bound_zero] using h'
    have houtmem : (EvalVar out ho A env).val ∈ vnNat.{u} (n + 1) := by
      have h' : rankMem (EvalVar (liftVar out) (liftVar_wellScoped ho) A (pushEnv D env))
          (EvalVar (.b .z) hD1 A (pushEnv D env)) := hmout
      simpa only [rankMem, evalVar_liftVar_any (hv := ho), evalVar_bound_zero, hDval]
        using h'
    rcases (mem_vnNat_iff.mp houtmem) with ⟨k, hklt, hkval⟩
    have hamem' : a.val ∈ vnNat.{u} (n + 1) := by
      change (EvalVar (.b .z) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv a (pushEnv D env))).val ∈
        (EvalVar (.b (.s .z)) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv a (pushEnv D env))).val at hamem
      rw [evalVar_bound_zero,
        evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat]),
        evalVar_bound_zero, hDval] at hamem
      exact hamem
    rcases (mem_vnNat_iff.mp hamem') with ⟨j, hjlt, hjval⟩
    have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
      liftVar_wellScoped (liftVar_wellScoped ho)
    have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
      liftVar_wellScoped (liftVar_wellScoped hi)
    have ha2 : WellScopedVar (d + 2) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hout2 : (EvalVar (liftVar (liftVar out)) ho2 A
        (pushEnv a (pushEnv D env))).val = vnNat.{u} k := by
      rw [evalVar_lift2_any (hv := ho)]
      exact hkval
    have haval : (EvalVar (.b .z) ha2 A (pushEnv a (pushEnv D env))).val = vnNat.{u} j := by
      simpa only [evalVar_bound_zero] using hjval
    have hin2val : (EvalVar (liftVar (liftVar inp)) hin2 A
        (pushEnv a (pushEnv D env))).val = vnNat.{u} n := by
      rw [evalVar_lift2_any (hv := hi)]
      exact hin
    have hpairVal := (eval_natPairAt_iff_any (γ := γ) hγ (d := d + 2)
      (a := .b .z) (b := liftVar (liftVar out)) (o := liftVar (liftVar inp))
      ha2 ho2 hin2 A (pushEnv a (pushEnv D env)) j k haval hout2).mp hpair
    have hpn : Nat.pair j k = n := by
      have h := hin2val.symm.trans hpairVal
      exact (vnNat_injective h).symm
    have hun : k = (Nat.unpair n).2 := by
      have h := congrArg (fun x => (Nat.unpair x).2) hpn
      simpa only [Nat.unpair_pair] using h
    simp only [hkval, hun]
  · intro hout
    let k : ℕ := (Nat.unpair n).2
    let j : ℕ := (Nat.unpair n).1
    let D : RankModel γ :=
      ⟨vnNat.{u} (n + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (n + 1)⟩
    let a : RankModel γ :=
      ⟨vnNat.{u} j, vnNat_mem_vonNeumann_of_omega0_le hγ j⟩
    have hD1 : WellScopedVar (d + 1) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have ho1 : WellScopedVar (d + 1) (liftVar out) = true := liftVar_wellScoped ho
    have hin1 : WellScopedVar (d + 1) (liftVar inp) = true := liftVar_wellScoped hi
    have houtval : (EvalVar out ho A env).val = vnNat.{u} k := by
      rw [hout]
    have hsucc : Eval rankMem (succAt (liftVar inp) (.b .z))
        (succAt_wellScoped hin1 hD1) A (pushEnv D env) := by
      refine (eval_succAt_of_input_any (γ := γ) hγ (d := d + 1)
        (inp := liftVar inp) (out := .b .z) hin1 hD1 A (pushEnv D env) n ?_).mpr ?_
      · rw [evalVar_liftVar_any (hv := hi)]
        exact hin
      · rfl
    have hmout : rankMem (EvalVar (liftVar out) ho1 A (pushEnv D env))
        (EvalVar (.b .z) hD1 A (pushEnv D env)) := by
      have hmem : (EvalVar out ho A env).val ∈ D.val := by
        rw [houtval]
        exact (vnNat_mem_iff k (n + 1)).mpr (by
          dsimp only [k, D]
          exact Nat.lt_succ_of_le (Nat.unpair_right_le n))
      change (EvalVar (liftVar out) ho1 A (pushEnv D env)).val ∈
        (EvalVar (.b .z) hD1 A (pushEnv D env)).val
      rw [evalVar_liftVar_any (hv := ho), evalVar_bound_zero]
      exact hmem
    have hamem : rankMem
        (EvalVar (.b .z) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv a (pushEnv D env)))
        (EvalVar (.b (.s .z)) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv a (pushEnv D env))) := by
      have hmem : a.val ∈ D.val := by
        rw [show a.val = vnNat.{u} j from rfl]
        exact (vnNat_mem_iff j (n + 1)).mpr (by
          dsimp only [j, D]
          exact Nat.lt_succ_of_le (Nat.unpair_left_le n))
      change (EvalVar (.b .z) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv a (pushEnv D env))).val ∈
        (EvalVar (.b (.s .z)) (d := d + 2) (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv a (pushEnv D env))).val
      rw [evalVar_bound_zero,
        evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat]),
        evalVar_bound_zero]
      exact hmem
    have ho2 : WellScopedVar (d + 2) (liftVar (liftVar out)) = true :=
      liftVar_wellScoped (liftVar_wellScoped ho)
    have hin2 : WellScopedVar (d + 2) (liftVar (liftVar inp)) = true :=
      liftVar_wellScoped (liftVar_wellScoped hi)
    have ha2 : WellScopedVar (d + 2) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hout2 : (EvalVar (liftVar (liftVar out)) ho2 A
        (pushEnv a (pushEnv D env))).val = vnNat.{u} k := by
      rw [evalVar_lift2_any (hv := ho)]
      exact houtval
    have haval : (EvalVar (.b .z) ha2 A (pushEnv a (pushEnv D env))).val = vnNat.{u} j := by
      rfl
    have hin2val : (EvalVar (liftVar (liftVar inp)) hin2 A
        (pushEnv a (pushEnv D env))).val = vnNat.{u} n := by
      rw [evalVar_lift2_any (hv := hi)]
      exact hin
    have hpair : Eval rankMem
        (natPairAt (.b .z) (liftVar (liftVar out)) (liftVar (liftVar inp)))
        (natPairAt_relWellScoped2 ha2 ho2 hin2) A (pushEnv a (pushEnv D env)) := by
      refine (eval_natPairAt_iff_any (γ := γ) hγ (d := d + 2)
        (a := .b .z) (b := liftVar (liftVar out)) (o := liftVar (liftVar inp))
        ha2 ho2 hin2 A (pushEnv a (pushEnv D env)) j k haval hout2).mpr ?_
      rw [hin2val]
      congr 1
      simpa only [j, k] using (Nat.pair_unpair n).symm
    simp only [rightAt, Eval]
    exact ⟨D, hsucc, hmout, a, hamem, hpair⟩

/-- Pairing closure preserves uniform representation. -/
theorem pairRel_represents
    {R₁ R₂ : RelBuilder}
    {h₁ : RelWellScoped R₁} {h₂ : RelWellScoped R₂}
    {f g : ℕ → ℕ}
    (hr₁ : RelRepresents.{u} R₁ h₁ f)
    (hr₂ : RelRepresents.{u} R₂ h₂ g) :
    RelRepresents.{u}
      (pairRel R₁ R₂)
      (pairRel_relWellScoped h₁ h₂)
      (fun n => Nat.pair (f n) (g n)) := by
  intro γ hγ d inp out hi ho A env n hin
  have hR1 (x0 y0 : RankModel γ) :
      Eval rankMem (R₁ (liftVar (liftVar inp)) (.b (.s .z)))
        (h₁ (liftVar_wellScoped (liftVar_wellScoped hi))
          (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 2) (.b (.s .z)) = true))
        A (pushEnv y0 (pushEnv x0 env)) ↔
        x0.val = vnNat.{u} (f n) := by
    have hin2 : (EvalVar (liftVar (liftVar inp))
        (liftVar_wellScoped (liftVar_wellScoped hi)) A
          (pushEnv y0 (pushEnv x0 env))).val = vnNat.{u} n := by
      rw [evalVar_lift2_any (hv := hi)]
      exact hin
    have hxval : (EvalVar (.b (.s .z)) (d := d + 2)
        (by simp [WellScopedVar, Index.toNat]) A (pushEnv y0 (pushEnv x0 env))).val = x0.val := rfl
    have h := hr₁ (γ := γ) hγ (d := d + 2) (i := liftVar (liftVar inp)) (o := .b (.s .z))
      (liftVar_wellScoped (liftVar_wellScoped hi))
      (by simp [WellScopedVar, Index.toNat])
      A (pushEnv y0 (pushEnv x0 env)) n hin2
    simpa only [hxval] using h
  have hR2 (x0 y0 : RankModel γ) :
      Eval rankMem (R₂ (liftVar (liftVar inp)) (.b .z))
        (h₂ (liftVar_wellScoped (liftVar_wellScoped hi))
          (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 2) (.b .z) = true))
        A (pushEnv y0 (pushEnv x0 env)) ↔
        y0.val = vnNat.{u} (g n) := by
    have hin2 : (EvalVar (liftVar (liftVar inp))
        (liftVar_wellScoped (liftVar_wellScoped hi)) A
          (pushEnv y0 (pushEnv x0 env))).val = vnNat.{u} n := by
      rw [evalVar_lift2_any (hv := hi)]
      exact hin
    have hyval : (EvalVar (.b .z) (d := d + 2)
        (by simp [WellScopedVar, Index.toNat]) A (pushEnv y0 (pushEnv x0 env))).val = y0.val := rfl
    have h := hr₂ (γ := γ) hγ (d := d + 2) (i := liftVar (liftVar inp)) (o := .b .z)
      (liftVar_wellScoped (liftVar_wellScoped hi))
      (by simp [WellScopedVar, Index.toNat])
      A (pushEnv y0 (pushEnv x0 env)) n hin2
    simpa only [hyval] using h
  change Eval rankMem (pairRel R₁ R₂ inp out)
      (pairRel_relWellScoped h₁ h₂ hi ho) A env ↔
      (EvalVar out ho A env).val = vnNat.{u} (Nat.pair (f n) (g n))
  simp only [pairRel, Eval]
  constructor
  · rintro ⟨x0, y0, h1, h2, hp⟩
    have hx0 := (hR1 x0 y0).mp h1
    have hy0 := (hR2 x0 y0).mp h2
    have hx0' : (EvalVar (.b (.s .z)) (d := d + 2)
        (by simp [WellScopedVar, Index.toNat]) A (pushEnv y0 (pushEnv x0 env))).val =
        vnNat.{u} (f n) := by
      change x0.val = vnNat.{u} (f n)
      exact hx0
    have hy0' : (EvalVar (.b .z) (d := d + 2)
        (by simp [WellScopedVar, Index.toNat]) A (pushEnv y0 (pushEnv x0 env))).val =
        vnNat.{u} (g n) := by
      change y0.val = vnNat.{u} (g n)
      exact hy0
    have hp' := (eval_natPairAt_iff_any (γ := γ) hγ (d := d + 2)
      (a := .b (.s .z)) (b := .b .z) (o := liftVar (liftVar out))
      (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
      (liftVar_wellScoped (liftVar_wellScoped ho)) A (pushEnv y0 (pushEnv x0 env))
      (f n) (g n) hx0' hy0').mp hp
    have hout2 : (EvalVar (liftVar (liftVar out))
        (liftVar_wellScoped (liftVar_wellScoped ho)) A
          (pushEnv y0 (pushEnv x0 env))).val = (EvalVar out ho A env).val := by
      rw [evalVar_lift2_any (hv := ho)]
    simpa only [hout2] using hp'
  · intro hout
    let x0 : RankModel γ :=
      ⟨vnNat.{u} (f n), vnNat_mem_vonNeumann_of_omega0_le hγ (f n)⟩
    let y0 : RankModel γ :=
      ⟨vnNat.{u} (g n), vnNat_mem_vonNeumann_of_omega0_le hγ (g n)⟩
    have hx0' : (EvalVar (.b (.s .z)) (d := d + 2)
        (by simp [WellScopedVar, Index.toNat]) A (pushEnv y0 (pushEnv x0 env))).val =
        vnNat.{u} (f n) := by
      rfl
    have hy0' : (EvalVar (.b .z) (d := d + 2)
        (by simp [WellScopedVar, Index.toNat]) A (pushEnv y0 (pushEnv x0 env))).val =
        vnNat.{u} (g n) := by
      rfl
    have hout2 : (EvalVar (liftVar (liftVar out))
        (liftVar_wellScoped (liftVar_wellScoped ho)) A
          (pushEnv y0 (pushEnv x0 env))).val = vnNat.{u} (Nat.pair (f n) (g n)) := by
      rw [evalVar_lift2_any (hv := ho)]
      exact hout
    have hp : Eval rankMem
        (natPairAt (.b (.s .z)) (.b .z) (liftVar (liftVar out)))
        (natPairAt_relWellScoped2
          (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])
          (liftVar_wellScoped (liftVar_wellScoped ho)))
        A (pushEnv y0 (pushEnv x0 env)) := by
      refine (eval_natPairAt_iff_any (γ := γ) hγ (d := d + 2)
        (a := .b (.s .z)) (b := .b .z) (o := liftVar (liftVar out))
        (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped ho)) A (pushEnv y0 (pushEnv x0 env))
        (f n) (g n) hx0' hy0').mpr hout2
    exact ⟨x0, y0, (hR1 x0 y0).mpr rfl, (hR2 x0 y0).mpr rfl, hp⟩

/-! ## Arithmetic bounds for the pairing function -/

/-- The first component is bounded by its `Nat.pair`. -/
theorem left_le_natPair (a b : ℕ) : a ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · exact Nat.le_add_left a (b * b)
  · exact le_trans (Nat.le_mul_self a)
      (le_trans (Nat.le_add_right (a * a) a) (Nat.le_add_right (a * a + a) b))

/-- The second component is bounded by its `Nat.pair`. -/
theorem right_le_natPair (a b : ℕ) : b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · exact le_trans (Nat.le_mul_self b) (Nat.le_add_right (b * b) a)
  · exact Nat.le_add_left b (a * a + a)

/-! ## Concrete `V_ω` and `V_{ω+1}` regressions -/

/-- `Nat.pair 2 3 = 11` in `V_ω` (first branch). -/
theorem vOmega_natPairAt_2_3_11_true :
    Eval rankMem (natPairAt (.b .z) (.b (.s .z)) .x)
      (natPairAt_relWellScoped2 (d := 2) (by decide) (by decide) (by decide))
      ⟨vnNat.{0} 11, vnNat_mem_vonNeumann_of_omega0_le le_rfl 11⟩
      (pushEnv
        ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩
        (pushEnv
          ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
          Fin.elim0)) := by
  let A : RankModel (Ordinal.omega0.{0}) :=
    ⟨vnNat.{0} 11, vnNat_mem_vonNeumann_of_omega0_le le_rfl 11⟩
  let e : Fin 2 → RankModel (Ordinal.omega0.{0}) :=
    pushEnv
      ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩
      (pushEnv
        ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
        Fin.elim0)
  refine (natPairAt_represents2 (γ := Ordinal.omega0.{0}) le_rfl (d := 2)
    (i₁ := .b .z) (i₂ := .b (.s .z)) (o := .x)
    (by decide) (by decide) (by decide) A e 2 3 rfl rfl).mpr ?_
  rw [show Nat.pair 2 3 = 11 from by decide]
  rfl

/-- `Nat.pair 3 2 = 14` in `V_ω` (second branch). -/
theorem vOmega_natPairAt_3_2_14_true :
    Eval rankMem (natPairAt (.b .z) (.b (.s .z)) .x)
      (natPairAt_relWellScoped2 (d := 2) (by decide) (by decide) (by decide))
      ⟨vnNat.{0} 14, vnNat_mem_vonNeumann_of_omega0_le le_rfl 14⟩
      (pushEnv
        ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
        (pushEnv
          ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩
          Fin.elim0)) := by
  let A : RankModel (Ordinal.omega0.{0}) :=
    ⟨vnNat.{0} 14, vnNat_mem_vonNeumann_of_omega0_le le_rfl 14⟩
  let e : Fin 2 → RankModel (Ordinal.omega0.{0}) :=
    pushEnv
      ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩
      (pushEnv
        ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩
        Fin.elim0)
  refine (natPairAt_represents2 (γ := Ordinal.omega0.{0}) le_rfl (d := 2)
    (i₁ := .b .z) (i₂ := .b (.s .z)) (o := .x)
    (by decide) (by decide) (by decide) A e 3 2 rfl rfl).mpr ?_
  rw [show Nat.pair 3 2 = 14 from by decide]
  rfl

private theorem unpair_eleven : Nat.unpair 11 = (2, 3) := by
  have hp : Nat.pair 2 3 = 11 := by decide
  rw [← hp]
  exact Nat.unpair_pair 2 3

/-- `leftAt 11 = 2` in `V_ω`. -/
theorem vOmega_leftAt_11_2_true :
    Eval rankMem (leftAt .x (.b .z))
      (leftAt_relWellScoped (d := 1) (by decide) (by decide))
      ⟨vnNat.{0} 11, vnNat_mem_vonNeumann_of_omega0_le le_rfl 11⟩
      (pushEnv
        ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩ Fin.elim0) := by
  have hun : (Nat.unpair 11).1 = 2 := by simp [unpair_eleven]
  refine (leftAt_represents (γ := Ordinal.omega0.{0}) le_rfl (d := 1)
    (i := .x) (o := .b .z) (by decide) (by decide)
    ⟨vnNat.{0} 11, vnNat_mem_vonNeumann_of_omega0_le le_rfl 11⟩
    (pushEnv ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le le_rfl 2⟩ Fin.elim0)
    11 rfl).mpr ?_
  simp only [hun]
  rfl

/-- `rightAt 11 = 3` in `V_ω`. -/
theorem vOmega_rightAt_11_3_true :
    Eval rankMem (rightAt .x (.b .z))
      (rightAt_relWellScoped (d := 1) (by decide) (by decide))
      ⟨vnNat.{0} 11, vnNat_mem_vonNeumann_of_omega0_le le_rfl 11⟩
      (pushEnv
        ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩ Fin.elim0) := by
  have hun : (Nat.unpair 11).2 = 3 := by simp [unpair_eleven]
  refine (rightAt_represents (γ := Ordinal.omega0.{0}) le_rfl (d := 1)
    (i := .x) (o := .b .z) (by decide) (by decide)
    ⟨vnNat.{0} 11, vnNat_mem_vonNeumann_of_omega0_le le_rfl 11⟩
    (pushEnv ⟨vnNat.{0} 3, vnNat_mem_vonNeumann_of_omega0_le le_rfl 3⟩ Fin.elim0)
    11 rfl).mpr ?_
  simp only [hun]
  rfl

private theorem omegaToZFSet_ne_empty : Ordinal.omega0.{0}.toZFSet ≠ ∅ := by
  intro h
  have hrank := congrArg ZFSet.rank h
  rw [Ordinal.rank_toZFSet, ZFSet.rank_empty] at hrank
  exact Ordinal.omega0_ne_zero hrank

/-- In `V_{ω+1}`, `leftAt` refuses the infinite ordinal `ω` as an output. -/
theorem vOmegaSucc_leftAt_omega_false :
    ¬ Eval rankMem (toDepth1 leftAt) (toDepth1_valid leftAt_relWellScoped)
      ⟨Ordinal.omega0.{0}.toZFSet,
        (by
          rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
          exact lt_add_one _)⟩
      (pushEnv
        ⟨vnNat.{0} 0,
          vnNat_mem_vonNeumann_of_omega0_le
            (le_of_lt (lt_add_one Ordinal.omega0.{0})) 0⟩
        Fin.elim0) := by
  intro h
  let A : RankModel (Ordinal.omega0.{0} + 1) :=
    ⟨Ordinal.omega0.{0}.toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact lt_add_one _⟩
  let e : Fin 1 → RankModel (Ordinal.omega0.{0} + 1) :=
    pushEnv
      ⟨vnNat.{0} 0,
        vnNat_mem_vonNeumann_of_omega0_le
          (le_of_lt (lt_add_one Ordinal.omega0.{0})) 0⟩
      Fin.elim0
  have h' : Eval rankMem (leftAt (.b .z) .x)
      (leftAt_relWellScoped (d := 1) (by decide) (by decide)) A e := by
    simpa only [toDepth1, A, e] using h
  have hrep := (leftAt_represents (γ := Ordinal.omega0.{0} + 1)
    (le_of_lt (lt_add_one Ordinal.omega0.{0})) (d := 1)
    (i := .b .z) (o := .x) (by decide) (by decide) A e 0 rfl).mp h'
  have hrep' : A.val = vnNat ((Nat.unpair 0).1) := by
    simpa only [A, EvalVar] using hrep
  have h0 : (Nat.unpair 0).1 = 0 := by simp [Nat.unpair_zero]
  have hA : A.val = vnNat.{0} 0 := by
    rw [h0] at hrep'
    exact hrep'
  rw [vnNat_zero] at hA
  exact omegaToZFSet_ne_empty hA

/-- In `V_{ω+1}`, `rightAt` refuses the infinite ordinal `ω` as an output. -/
theorem vOmegaSucc_rightAt_omega_false :
    ¬ Eval rankMem (toDepth1 rightAt) (toDepth1_valid rightAt_relWellScoped)
      ⟨Ordinal.omega0.{0}.toZFSet,
        (by
          rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
          exact lt_add_one _)⟩
      (pushEnv
        ⟨vnNat.{0} 0,
          vnNat_mem_vonNeumann_of_omega0_le
            (le_of_lt (lt_add_one Ordinal.omega0.{0})) 0⟩
        Fin.elim0) := by
  intro h
  let A : RankModel (Ordinal.omega0.{0} + 1) :=
    ⟨Ordinal.omega0.{0}.toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact lt_add_one _⟩
  let e : Fin 1 → RankModel (Ordinal.omega0.{0} + 1) :=
    pushEnv
      ⟨vnNat.{0} 0,
        vnNat_mem_vonNeumann_of_omega0_le
          (le_of_lt (lt_add_one Ordinal.omega0.{0})) 0⟩
      Fin.elim0
  have h' : Eval rankMem (rightAt (.b .z) .x)
      (rightAt_relWellScoped (d := 1) (by decide) (by decide)) A e := by
    simpa only [toDepth1, A, e] using h
  have hrep := (rightAt_represents (γ := Ordinal.omega0.{0} + 1)
    (le_of_lt (lt_add_one Ordinal.omega0.{0})) (d := 1)
    (i := .b .z) (o := .x) (by decide) (by decide) A e 0 rfl).mp h'
  have hrep' : A.val = vnNat ((Nat.unpair 0).2) := by
    simpa only [A, EvalVar] using hrep
  have h0 : (Nat.unpair 0).2 = 0 := by simp [Nat.unpair_zero]
  have hA : A.val = vnNat.{0} 0 := by
    rw [h0] at hrep'
    exact hrep'
  rw [vnNat_zero] at hA
  exact omegaToZFSet_ne_empty hA

/-! ## Axiom audit (to be extended with representation theorems) -/

#print axioms natPairAt
#print axioms leftAt
#print axioms rightAt
#print axioms pairRel
#print axioms natPairAt_relWellScoped2
#print axioms leftAt_relWellScoped
#print axioms rightAt_relWellScoped
#print axioms pairRel_relWellScoped
#print axioms natPairAt_represents2
#print axioms leftAt_represents
#print axioms rightAt_represents
#print axioms pairRel_represents
#print axioms left_le_natPair
#print axioms right_le_natPair
#print axioms vOmega_natPairAt_2_3_11_true
#print axioms vOmega_natPairAt_3_2_14_true
#print axioms vOmega_leftAt_11_2_true
#print axioms vOmega_rightAt_11_3_true
#print axioms vOmegaSucc_leftAt_omega_false
#print axioms vOmegaSucc_rightAt_omega_false

end Kether
