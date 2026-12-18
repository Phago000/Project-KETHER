/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.NatPairing
public import Mathlib.Computability.Primrec.Basic

/-!
# Object-language primitive recursion and general primitive-recursive representability

This file defines the object-language primitive-recursion builder `precRel`, proves
its uniform representation theorem, and lifts it to every `Nat.Primrec` function.
The construction decodes the input pair `z, n` with bounded projections, builds a
finite functional graph on `D = n + 1`, and iterates the step relation from `f z`.
-/

@[expose] public section

namespace Kether

universe u

/-! ## Formula helpers -/

/-- Base clause for primitive recursion: the graph maps `0` to some `y` with `Rf z y`. -/
def precBase (Rf : RelBuilder) (z F : Var) : Formula :=
  .q (.q
    (.c (zeroAt (.b (.s .z)))
      (.c (graphMapsAt (liftVar (liftVar F)) (.b (.s .z)) (.b .z))
        (Rf (liftVar (liftVar z)) (.b .z)))))

/-- Step clause for primitive recursion: for `i ∈ n`, every graph edge `i ↦ x`
extends to `i + 1 ↦ y` only when `Rg (pair z (pair i x)) y`. -/
def precStep (Rg : RelBuilder) (z n F : Var) : Formula :=
  allF
    (impF
      (.m (.b .z) (liftVar n))
      (allF
        (impF
          (succAt (.b (.s .z)) (.b .z))
          (allF
            (allF
              (impF
                (.c
                  (graphMapsAt (liftVar (liftVar (liftVar (liftVar F))))
                    (.b (.s (.s (.s .z)))) (.b (.s .z)))
                  (graphMapsAt (liftVar (liftVar (liftVar (liftVar F))))
                    (.b (.s (.s .z))) (.b .z)))
                (.q (.q
                  (.c
                    (natPairAt
                      (.b (.s (.s (.s (.s (.s .z))))))
                      (.b (.s (.s (.s .z))))
                      (.b (.s .z)))
                    (.c
                      (natPairAt
                        (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z))))))
                        (.b (.s .z)) (.b .z))
                      (Rg (.b .z) (.b (.s (.s .z))))))))))))))

/-- Object-language primitive-recursion builder. The input is decoded as
`Nat.pair z n`; a functional graph on `D = n + 1` starts at `f z` and follows
`Rg (pair z (pair i x))` from `i` to `i + 1`; the output is the value at `n`. -/
def precRel (Rf Rg : RelBuilder) (inp out : Var) : Formula :=
  let inp4 : Var := liftVar (liftVar (liftVar (liftVar inp)))
  let out4 : Var := liftVar (liftVar (liftVar (liftVar out)))
  let z : Var := .b (.s (.s (.s .z)))
  let n : Var := .b (.s (.s .z))
  let D : Var := .b (.s .z)
  let F : Var := .b .z
  .q (.q (.q (.q
    (.c (leftAt inp4 z)
      (.c (rightAt inp4 n)
        (.c (succAt n D)
          (.c (funcGraphAt F D)
            (.c (precBase Rf z F)
              (.c (precStep Rg z n F)
                (graphMapsAt F n out4))))))))))

/-! ## Local scope helpers -/

private theorem m_ws {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true) :
    WellScoped d (.m u v) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hu, hv⟩

private theorem c_ws {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp only [WellScoped, Bool.and_eq_true]
  exact ⟨hφ, hψ⟩

private theorem q_ws {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true) :
    WellScoped d (.q φ) = true := by
  simpa only [WellScoped] using hφ

private theorem eval_allF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ : Formula} {h : WellScoped d (allF φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allF φ) h a env ↔ ∀ y : M, Eval E φ h a (pushEnv y env) := by
  have hφ : WellScoped (d + 1) φ = true := by
    simpa only [allF, WellScoped] using h
  have he : (allF_wellScoped hφ : WellScoped d (allF φ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  simpa only [allF, WellScoped] using eval_allF_iff (E := E) (hφ := hφ) a env

private theorem eval_impF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ ψ : Formula} {h : WellScoped d (impF φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (impF φ ψ) h a env ↔
      (Eval E φ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [impF, WellScoped, Bool.and_eq_true] using h
        exact hb.1) a env →
       Eval E ψ (by
        have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
          simpa only [impF, WellScoped, Bool.and_eq_true] using h
        exact hb.2) a env) := by
  have hb : WellScoped d φ = true ∧ WellScoped d ψ = true := by
    simpa only [impF, WellScoped, Bool.and_eq_true] using h
  have he : (impF_wellScoped hb.1 hb.2 : WellScoped d (impF φ ψ) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_impF_iff (E := E) (hφ := hb.1) (hψ := hb.2) a env

private theorem eval_leftAt_iff_any
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (leftAt inp out) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (n : ℕ)
    (hin : (EvalVar inp hi A env).val = vnNat.{u} n) :
    Eval rankMem (leftAt inp out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{u} (Nat.unpair n).1 := by
  have he : (leftAt_relWellScoped hi ho : WellScoped d (leftAt inp out) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact leftAt_represents (γ := γ) hγ hi ho A env n hin

private theorem eval_rightAt_iff_any
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (rightAt inp out) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) (n : ℕ)
    (hin : (EvalVar inp hi A env).val = vnNat.{u} n) :
    Eval rankMem (rightAt inp out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{u} (Nat.unpair n).2 := by
  have he : (rightAt_relWellScoped hi ho : WellScoped d (rightAt inp out) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact rightAt_represents (γ := γ) hγ hi ho A env n hin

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

private theorem evalVar_lift4_any {M : Type u} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {hv4 : WellScopedVar (d + 4) (liftVar (liftVar (liftVar (liftVar v)))) = true}
    (a y0 y1 y2 y3 : M) (env : Fin d → M) :
    EvalVar (liftVar (liftVar (liftVar (liftVar v)))) hv4 a
      (pushEnv y3 (pushEnv y2 (pushEnv y1 (pushEnv y0 env)))) =
      EvalVar v hv a env := by
  rw [evalVar_liftVar_any (hv := liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hv)))]
  rw [evalVar_liftVar_any (hv := liftVar_wellScoped (liftVar_wellScoped hv))]
  rw [evalVar_liftVar_any (hv := liftVar_wellScoped hv)]
  rw [evalVar_liftVar_any (hv := hv)]

private theorem evalVar_bound4_z {M : Type u} {d : ℕ} (a z n D F : M) (env : Fin d → M) :
    EvalVar (.b (.s (.s (.s .z)))) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) a
      (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))) = z := by
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  exact evalVar_bound_zero a z env

private theorem evalVar_bound4_n {M : Type u} {d : ℕ} (a z n D F : M) (env : Fin d → M) :
    EvalVar (.b (.s (.s .z))) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) a
      (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))) = n := by
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  exact evalVar_bound_zero a n (pushEnv z env)

private theorem evalVar_bound4_D {M : Type u} {d : ℕ} (a z n D F : M) (env : Fin d → M) :
    EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) a
      (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))) = D := by
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  exact evalVar_bound_zero a D (pushEnv n (pushEnv z env))

private theorem evalVar_bound4_F {M : Type u} {d : ℕ} (a z n D F : M) (env : Fin d → M) :
    EvalVar (.b .z) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) a
      (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))) = F :=
  evalVar_bound_zero a F (pushEnv D (pushEnv n (pushEnv z env)))

private theorem evalVar_bound6_index5 {M : Type u} {d : ℕ}
    (a z n D F z0 y0 : M) (env : Fin d → M) :
    EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) a
      (pushEnv y0 (pushEnv z0 (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))))) = z := by
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  exact evalVar_bound_zero a z env

private theorem evalVar_bound6_index2 {M : Type u} {d : ℕ}
    (a z n D F z0 y0 : M) (env : Fin d → M) :
    EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) a
      (pushEnv y0 (pushEnv z0 (pushEnv F (pushEnv D (pushEnv n (pushEnv z env)))))) = F := by
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
  exact evalVar_bound_zero a F (pushEnv D (pushEnv n (pushEnv z env)))

private theorem precBase_wellScoped
    {Rf : RelBuilder} (hf : RelWellScoped Rf)
    {d : ℕ} {z F : Var}
    (hz : WellScopedVar d z = true) (hF : WellScopedVar d F = true) :
    WellScoped d (precBase Rf z F) = true := by
  unfold precBase
  apply q_ws
  apply q_ws
  apply c_ws
  · exact zeroAt_wellScoped (by simp [WellScopedVar, Index.toNat])
  · apply c_ws
    · apply graphMapsAt_wellScoped
      · exact liftVar_wellScoped (liftVar_wellScoped hF)
      · simp [WellScopedVar, Index.toNat]
      · simp [WellScopedVar, Index.toNat]
    · exact hf (liftVar_wellScoped (liftVar_wellScoped hz))
        (by simp [WellScopedVar, Index.toNat])

private theorem precStep_wellScoped
    {Rg : RelBuilder} (hg : RelWellScoped Rg)
    {d : ℕ} {z n F : Var}
    (hz : WellScopedVar d z = true) (hn : WellScopedVar d n = true)
    (hF : WellScopedVar d F = true) :
    WellScoped d (precStep Rg z n F) = true := by
  unfold precStep
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hn)
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
    · apply allF_wellScoped
      apply allF_wellScoped
      apply impF_wellScoped
      · apply c_ws
        · apply graphMapsAt_wellScoped
          · exact liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hF)))
          · simp [WellScopedVar, Index.toNat]
          · simp [WellScopedVar, Index.toNat]
        · apply graphMapsAt_wellScoped
          · exact liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hF)))
          · simp [WellScopedVar, Index.toNat]
          · simp [WellScopedVar, Index.toNat]
      · apply q_ws
        apply q_ws
        apply c_ws
        · exact natPairAt_relWellScoped2
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
        · apply c_ws
          · exact natPairAt_relWellScoped2
              (by
                exact liftVar_wellScoped (liftVar_wellScoped
                  (liftVar_wellScoped (liftVar_wellScoped
                    (liftVar_wellScoped (liftVar_wellScoped hz))))))
              (by simp [WellScopedVar, Index.toNat])
              (by simp [WellScopedVar, Index.toNat])
          · exact hg (by simp [WellScopedVar, Index.toNat])
              (by simp [WellScopedVar, Index.toNat])

/-- `precRel` is uniformly well-scoped. -/
theorem precRel_relWellScoped
    {Rf Rg : RelBuilder}
    (hf : RelWellScoped Rf) (hg : RelWellScoped Rg) :
    RelWellScoped (precRel Rf Rg) := by
  intro d inp out hi ho
  unfold precRel
  dsimp only
  apply q_ws
  apply q_ws
  apply q_ws
  apply q_ws
  apply c_ws
  · exact leftAt_relWellScoped
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hi))))
      (by simp [WellScopedVar, Index.toNat])
  · apply c_ws
    · exact rightAt_relWellScoped
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hi))))
        (by simp [WellScopedVar, Index.toNat])
    · apply c_ws
      · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])
      · apply c_ws
        · exact funcGraphAt_wellScoped (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
        · apply c_ws
          · exact precBase_wellScoped hf (by simp [WellScopedVar, Index.toNat])
              (by simp [WellScopedVar, Index.toNat])
          · apply c_ws
            · exact precStep_wellScoped hg (by simp [WellScopedVar, Index.toNat])
                (by simp [WellScopedVar, Index.toNat])
                (by simp [WellScopedVar, Index.toNat])
            · exact graphMapsAt_wellScoped (by simp [WellScopedVar, Index.toNat])
                (by simp [WellScopedVar, Index.toNat])
                (liftVar_wellScoped (liftVar_wellScoped
                  (liftVar_wellScoped (liftVar_wellScoped ho))))

/-! ## Soundness of the primitive-recursion step clause -/

/-- The step clause of `precRel` forces every graph edge to follow `Rg` on
`pair z (pair i x)`. -/
private theorem precStep_sound_aux
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {z n F : Var}
    (hz : WellScopedVar d z = true) (hn : WellScopedVar d n = true)
    (hF : WellScopedVar d F = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (z0 n0 : ℕ)
    (hzv : (EvalVar z hz A env).val = vnNat.{u} z0)
    (hnv : (EvalVar n hn A env).val = vnNat.{u} n0)
    {Fm : RankModel γ} (hFv : EvalVar F hF A env = Fm)
    {Rg : RelBuilder} {hg : RelWellScoped Rg} {g : ℕ → ℕ}
    (hrg : RelRepresents.{u} Rg hg g)
    {hws : WellScoped d (precStep Rg z n F) = true}
    (hstep : Eval rankMem (precStep Rg z n F) hws A env) :
    ∀ i < n0, ∀ x y : ZFSet.{u}, GraphMaps Fm.val (vnNat.{u} i) x →
      GraphMaps Fm.val (vnNat.{u} (i + 1)) y →
      ∀ k : ℕ, x = vnNat.{u} k →
      y = vnNat.{u} (g (Nat.pair z0 (Nat.pair i k))) := by
  intro i hi x y hxmap hymap k hxval
  have hxV : x ∈ ZFSet.vonNeumann γ := (graphMaps_mem_vonNeumann_pub Fm.property hxmap).2
  have hyV : y ∈ ZFSet.vonNeumann γ := (graphMaps_mem_vonNeumann_pub Fm.property hymap).2
  let iv : RankModel γ := ⟨vnNat.{u} i, vnNat_mem_vonNeumann_of_omega0_le hγ i⟩
  let i'v : RankModel γ := ⟨vnNat.{u} (i + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (i + 1)⟩
  let xv : RankModel γ := ⟨x, hxV⟩
  let yv : RankModel γ := ⟨y, hyV⟩
  -- Instantiate `∀ i ∈ n`.
  have hstepA := (eval_allF_iff_any (E := rankMem) (d := d) (a := A) (env := env)).mp hstep
  have hstepB := (eval_impF_iff_any (E := rankMem) (d := d + 1)
    (a := A) (env := pushEnv iv env)).mp (hstepA iv)
  have hiv1 : EvalVar (.b .z) (d := d + 1)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv iv env) = iv :=
    evalVar_bound_zero A iv env
  have hn1 : (EvalVar (liftVar n) (liftVar_wellScoped hn) A
      (pushEnv iv env)).val = vnNat.{u} n0 := by
    rw [evalVar_liftVar_any (hv := hn)]; exact hnv
  have hcond : Eval rankMem (.m (.b .z) (liftVar n))
      (m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hn))
      A (pushEnv iv env) := by
    simp only [Eval]
    change iv.val ∈ (EvalVar (liftVar n) (liftVar_wellScoped hn) A (pushEnv iv env)).val; rw [hn1]
    exact (vnNat_mem_iff i n0).mpr hi
  have hstepC := (eval_allF_iff_any (E := rankMem) (d := d + 1)
    (a := A) (env := pushEnv iv env)).mp (hstepB hcond)
  -- Instantiate `∀ i', succAt i i'`.
  have hstepD := (eval_impF_iff_any (E := rankMem) (d := d + 2)
    (a := A) (env := pushEnv i'v (pushEnv iv env))).mp (hstepC i'v)
  have hiv2 : EvalVar (.b (.s .z)) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env)) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv env
  have hi'v2 : EvalVar (.b .z) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env)) = i'v :=
    evalVar_bound_zero A i'v (pushEnv iv env)
  have hin2 : (EvalVar (.b (.s .z)) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env))).val =
        vnNat.{u} i := by
    rw [hiv2]
  have hsucc : Eval rankMem (succAt (.b (.s .z)) (.b .z))
      (succAt_wellScoped (d := d + 2) (inp := .b (.s .z)) (out := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]))
      A (pushEnv i'v (pushEnv iv env)) := by
    refine (eval_succAt_of_input_any (γ := γ) hγ (d := d + 2) (inp := .b (.s .z)) (out := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A (pushEnv i'v (pushEnv iv env)) i hin2).mpr ?_
    rw [hi'v2]
  have hstepE := hstepD hsucc
  have hstepF := (eval_allF_iff_any (E := rankMem) (d := d + 2)
    (a := A) (env := pushEnv i'v (pushEnv iv env))).mp hstepE
  have hstepG := (eval_allF_iff_any (E := rankMem) (d := d + 3)
    (a := A) (env := pushEnv xv (pushEnv i'v (pushEnv iv env)))).mp (hstepF xv)
  have hstepH := (eval_impF_iff_any (E := rankMem) (d := d + 4)
    (a := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mp (hstepG yv)
  -- Bound-variable evaluations at depth `d + 4`.
  have hy4 : EvalVar (.b .z) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = yv :=
    evalVar_bound_zero A yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))
  have hx4 : EvalVar (.b (.s .z)) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = xv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A xv (pushEnv i'v (pushEnv iv env))
  have hi'4 : EvalVar (.b (.s (.s .z))) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = i'v := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A i'v (pushEnv iv env)
  have hi4 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv env
  have hF4 : EvalVar (liftVar (liftVar (liftVar (liftVar F)))) (d := d + 4) (by
        exact liftVar_wellScoped (liftVar_wellScoped
          (liftVar_wellScoped (liftVar_wellScoped hF)))) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = Fm := by
    rw [evalVar_lift4_any (hv := hF) (a := A) (y0 := iv) (y1 := i'v)
      (y2 := xv) (y3 := yv) (env := env)]
    exact hFv
  have hante : Eval rankMem (.c
        (graphMapsAt (liftVar (liftVar (liftVar (liftVar F)))) (.b (.s (.s (.s .z)))) (.b (.s .z)))
        (graphMapsAt (liftVar (liftVar (liftVar (liftVar F)))) (.b (.s (.s .z))) (.b .z)))
      (c_ws (graphMapsAt_wellScoped (d := d + 4)
          (by
            exact liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hF))))
          (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat]))
        (graphMapsAt_wellScoped (d := d + 4) (by
            exact liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hF))))
          (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])))
      A (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) := by
    simp only [Eval]; constructor
    · refine (eval_graphMapsAt_rankMem_iff_any (d := d + 4)
        (F := liftVar (liftVar (liftVar (liftVar F))))
        (a := .b (.s (.s (.s .z)))) (b := .b (.s .z))
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF))))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mpr ?_
      rw [hF4, hi4, hx4]; exact hxmap
    · refine (eval_graphMapsAt_rankMem_iff_any (d := d + 4)
        (F := liftVar (liftVar (liftVar (liftVar F))))
        (a := .b (.s (.s .z))) (b := .b .z)
        (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF))))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mpr ?_
      rw [hF4, hi'4, hy4]; exact hymap
  have hstepI := hstepH hante
  simp only [Eval] at hstepI; rcases hstepI with ⟨ixv, tv, hp1, hp2, hrgEval⟩
  -- Bound-variable evaluations at depth `d + 6`.
  let env6 : Fin (d + 6) → RankModel γ :=
    pushEnv tv (pushEnv ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))))
  have ht6 : EvalVar (.b .z) (d := d + 6) (by simp [WellScopedVar, Index.toNat]) A env6 = tv :=
    evalVar_bound_zero A tv (pushEnv ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))))
  have hix6 : EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = ixv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))
  have hy6 : EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = yv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]; exact hy4
  have hx6 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = xv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]; exact hx4
  have hi'6 : EvalVar (.b (.s (.s (.s (.s .z))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = i'v := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]; exact hi'4
  have hi6 : EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]; exact hi4
  have hz6 : EvalVar (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z)))))) (d := d + 6)
      (by
        exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped hz)))))) A env6 =
      EvalVar z hz A env := by
    rw [evalVar_lift6_any (hv := hz) (a := A) (z1 := iv) (z2 := i'v) (z3 := xv)
      (z4 := yv) (z5 := ixv) (z6 := tv) (env := env)]
  have hi6val : (EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6).val = vnNat.{u} i := by
    rw [hi6]
  have hx6val : (EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6).val = vnNat.{u} k := by
    rw [hx6]; exact hxval
  have hixval : ixv.val = vnNat.{u} (Nat.pair i k) := by
    have h := (eval_natPairAt_iff_any (γ := γ) hγ (d := d + 6)
      (a := .b (.s (.s (.s (.s (.s .z)))))) (b := .b (.s (.s (.s .z))))
      (o := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A env6 i k hi6val hx6val).mp hp1
    rw [hix6] at h; exact h
  have htval : tv.val = vnNat.{u} (Nat.pair z0 (Nat.pair i k)) := by
    have h := (eval_natPairAt_iff_any (γ := γ) hγ (d := d + 6)
      (a := liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z))))))
      (b := .b (.s .z)) (o := .b .z)
      (by
        exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped hz))))))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A env6 z0 (Nat.pair i k) (by rw [hz6]; exact hzv) (by rw [hix6]; exact hixval)).mp hp2
    rw [ht6] at h; exact h
  have hrgVal := (hrg (γ := γ) hγ (d := d + 6) (i := .b .z) (o := .b (.s (.s .z)))
    (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat]) A env6
    (Nat.pair z0 (Nat.pair i k)) (by rw [ht6]; exact htval)).mp hrgEval
  rw [hy6] at hrgVal; simpa only [yv] using hrgVal

/-! ## Completeness of the primitive-recursion step clause -/

/-- A canonical sequence graph satisfying the step law satisfies the object-language
step clause of `precRel`. -/
private theorem precStep_complete_aux
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {z n F : Var}
    (hz : WellScopedVar d z = true) (hn : WellScopedVar d n = true)
    (hF : WellScopedVar d F = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (z0 n0 : ℕ)
    (hzv : (EvalVar z hz A env).val = vnNat.{u} z0)
    (hnv : (EvalVar n hn A env).val = vnNat.{u} n0)
    {Fm : RankModel γ} (hFv : EvalVar F hF A env = Fm)
    {Rg : RelBuilder} {hg : RelWellScoped Rg} {g : ℕ → ℕ}
    (hrg : RelRepresents.{u} Rg hg g)
    (gfun : ℕ → ℕ)
    (hFgraph : Fm.val = natSeqGraph.{u} gfun (n0 + 1))
    (hstepval : ∀ i < n0, gfun (i + 1) = g (Nat.pair z0 (Nat.pair i (gfun i))))
    {hws : WellScoped d (precStep Rg z n F) = true} :
    Eval rankMem (precStep Rg z n F) hws A env := by
  apply (eval_allF_iff_any (E := rankMem) (d := d) (a := A) (env := env)).mpr; intro iv
  apply (eval_impF_iff_any (E := rankMem) (d := d + 1) (a := A) (env := pushEnv iv env)).mpr
  intro hpre
  have hivmem : iv.val ∈ (EvalVar n hn A env).val := by
    have h := hpre
    simp only [Eval] at h
    change iv.val ∈ (EvalVar (liftVar n) (liftVar_wellScoped hn) A (pushEnv iv env)).val at h
    rw [evalVar_liftVar_any (hv := hn)] at h; simpa only using h
  have hmem : iv.val ∈ vnNat.{u} n0 := by
    rw [← hnv]; exact hivmem
  rcases mem_vnNat_iff.mp hmem with ⟨j, hj, hivval⟩
  apply (eval_allF_iff_any (E := rankMem) (d := d + 1) (a := A) (env := pushEnv iv env)).mpr
  intro i'v; apply (eval_impF_iff_any (E := rankMem) (d := d + 2)
    (a := A) (env := pushEnv i'v (pushEnv iv env))).mpr
  intro hsucc
  have hiv2 : EvalVar (.b (.s .z)) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env)) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv env
  have hi'v2 : EvalVar (.b .z) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env)) = i'v :=
    evalVar_bound_zero A i'v (pushEnv iv env)
  have hin2 : (EvalVar (.b (.s .z)) (d := d + 2)
      (by simp [WellScopedVar, Index.toNat]) A (pushEnv i'v (pushEnv iv env))).val =
        vnNat.{u} j := by
    rw [hiv2]; exact hivval
  have hi'vval : i'v.val = vnNat.{u} (j + 1) := by
    have h := (eval_succAt_of_input_any (γ := γ) hγ (d := d + 2) (inp := .b (.s .z)) (out := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A (pushEnv i'v (pushEnv iv env)) j hin2).mp hsucc
    rw [hi'v2] at h; exact h
  apply (eval_allF_iff_any (E := rankMem) (d := d + 2)
    (a := A) (env := pushEnv i'v (pushEnv iv env))).mpr
  intro xv; apply (eval_allF_iff_any (E := rankMem) (d := d + 3)
    (a := A) (env := pushEnv xv (pushEnv i'v (pushEnv iv env)))).mpr
  intro yv; apply (eval_impF_iff_any (E := rankMem) (d := d + 4)
    (a := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mpr
  intro hante
  have hante' := hante
  simp only [Eval] at hante'; rcases hante' with ⟨hgm1, hgm2⟩
  -- Bound-variable evaluations at depth `d + 4`.
  have hy4 : EvalVar (.b .z) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = yv :=
    evalVar_bound_zero A yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))
  have hx4 : EvalVar (.b (.s .z)) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = xv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A xv (pushEnv i'v (pushEnv iv env))
  have hi'4 : EvalVar (.b (.s (.s .z))) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = i'v := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A i'v (pushEnv iv env)
  have hi4 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 4) (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A iv env
  have hF4 : EvalVar (liftVar (liftVar (liftVar (liftVar F)))) (d := d + 4) (by
        exact liftVar_wellScoped (liftVar_wellScoped
          (liftVar_wellScoped (liftVar_wellScoped hF)))) A
        (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))) = Fm := by
    rw [evalVar_lift4_any (hv := hF) (a := A) (y0 := iv) (y1 := i'v)
      (y2 := xv) (y3 := yv) (env := env)]
    exact hFv
  have hG1 : GraphMaps Fm.val (vnNat.{u} j) xv.val := by
    have h := (eval_graphMapsAt_rankMem_iff_any (d := d + 4)
      (F := liftVar (liftVar (liftVar (liftVar F))))
      (a := .b (.s (.s (.s .z)))) (b := .b (.s .z))
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF))))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mp hgm1
    rw [hF4, hi4, hx4] at h; rw [hivval] at h; exact h
  have hG2 : GraphMaps Fm.val (vnNat.{u} (j + 1)) yv.val := by
    have h := (eval_graphMapsAt_rankMem_iff_any (d := d + 4)
      (F := liftVar (liftVar (liftVar (liftVar F))))
      (a := .b (.s (.s .z))) (b := .b .z)
      (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hF))))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (x := A) (env := pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))).mp hgm2
    rw [hF4, hi'4, hy4] at h; rw [hi'vval] at h; exact h
  have hG1' : GraphMaps (natSeqGraph.{u} gfun (n0 + 1)) (vnNat.{u} j) xv.val := by
    simpa only [hFgraph] using hG1
  have hG2' : GraphMaps (natSeqGraph.{u} gfun (n0 + 1)) (vnNat.{u} (j + 1)) yv.val := by
    simpa only [hFgraph] using hG2
  rcases (graphMaps_natSeqGraph_iff (g := gfun) (m := n0 + 1)).mp hG1' with ⟨i0, hi0, hiv0, hx0⟩
  rcases (graphMaps_natSeqGraph_iff (g := gfun) (m := n0 + 1)).mp hG2' with ⟨i1, hi1, hi'v0, hy0⟩
  have hi0j : i0 = j := (vnNat_injective hiv0).symm
  have hi1j : i1 = j + 1 := (vnNat_injective hi'v0).symm
  rw [hi0j] at hx0; rw [hi1j] at hy0
  let ixv : RankModel γ := ⟨vnNat.{u} (Nat.pair j (gfun j)), vnNat_mem_vonNeumann_of_omega0_le hγ _⟩
  let tv : RankModel γ := ⟨vnNat.{u} (Nat.pair z0 (Nat.pair j (gfun j))),
      vnNat_mem_vonNeumann_of_omega0_le hγ _⟩
  let env6 : Fin (d + 6) → RankModel γ :=
    pushEnv tv (pushEnv ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))))
  have ht6 : EvalVar (.b .z) (d := d + 6) (by simp [WellScopedVar, Index.toNat]) A env6 = tv :=
    evalVar_bound_zero A tv (pushEnv ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env)))))
  have hix6 : EvalVar (.b (.s .z)) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = ixv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    exact evalVar_bound_zero A ixv (pushEnv yv (pushEnv xv (pushEnv i'v (pushEnv iv env))))
  have hy6 : EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = yv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]; exact hy4
  have hx6 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = xv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]; exact hx4
  have hi'6 : EvalVar (.b (.s (.s (.s (.s .z))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = i'v := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]; exact hi'4
  have hi6 : EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6 = iv := by
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
    rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]; exact hi4
  have hz6 : EvalVar (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z)))))) (d := d + 6)
      (by
        exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped hz)))))) A env6 =
      EvalVar z hz A env := by
    rw [evalVar_lift6_any (hv := hz) (a := A) (z1 := iv) (z2 := i'v) (z3 := xv)
      (z4 := yv) (z5 := ixv) (z6 := tv) (env := env)]
  have hi6val : (EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6).val = vnNat.{u} j := by
    rw [hi6]; exact hivval
  have hx6val : (EvalVar (.b (.s (.s (.s .z)))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6).val = vnNat.{u} (gfun j) := by
    rw [hx6]; exact hx0
  have hp1 : Eval rankMem (natPairAt (.b (.s (.s (.s (.s (.s .z))))))
        (.b (.s (.s (.s .z)))) (.b (.s .z)))
      (natPairAt_relWellScoped2 (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]))
      A env6 := by
    refine (eval_natPairAt_iff_any (γ := γ) hγ (d := d + 6)
      (a := .b (.s (.s (.s (.s (.s .z)))))) (b := .b (.s (.s (.s .z))))
      (o := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A env6 j (gfun j) hi6val hx6val).mpr ?_
    rw [hix6]
  have hixval : ixv.val = vnNat.{u} (Nat.pair j (gfun j)) := rfl
  have htval : tv.val = vnNat.{u} (Nat.pair z0 (Nat.pair j (gfun j))) := rfl
  have hp2 : Eval rankMem (natPairAt (liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z))))))
        (.b (.s .z)) (.b .z))
      (natPairAt_relWellScoped2 (by
          exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
              (liftVar_wellScoped (liftVar_wellScoped hz))))))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]))
      A env6 := by
    refine (eval_natPairAt_iff_any (γ := γ) hγ (d := d + 6)
      (a := liftVar (liftVar (liftVar (liftVar (liftVar (liftVar z))))))
      (b := .b (.s .z)) (o := .b .z)
      (by
        exact liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped
            (liftVar_wellScoped (liftVar_wellScoped hz))))))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A env6 z0 (Nat.pair j (gfun j)) (by rw [hz6]; exact hzv) (by rw [hix6])).mpr ?_
    rw [ht6]
  have hstepj : gfun (j + 1) = g (Nat.pair z0 (Nat.pair j (gfun j))) := hstepval j hj
  have hrgval : (EvalVar (.b (.s (.s .z))) (d := d + 6)
      (by simp [WellScopedVar, Index.toNat]) A env6).val =
        vnNat.{u} (g (Nat.pair z0 (Nat.pair j (gfun j)))) := by
    rw [hy6]; rw [hy0, hstepj]
  have hRg : Eval rankMem (Rg (.b .z) (.b (.s (.s .z)))) (hg (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])) A env6 := by
    refine (hrg (γ := γ) hγ (d := d + 6) (i := .b .z) (o := .b (.s (.s .z)))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]) A env6
      (Nat.pair z0 (Nat.pair j (gfun j))) ?_).mpr ?_
    · rw [ht6, htval]
    · exact hrgval
  simp only [Eval]; refine ⟨ixv, tv, ?_, ?_, ?_⟩
  · exact hp1
  · exact hp2
  · exact hRg

/-! ## Representation theorem for primitive recursion -/

/-! ## Representation theorem for primitive recursion -/

/-- Soundness of `precRel` representation. -/
private theorem precRel_represents_sound
    {Rf Rg : RelBuilder}
    {hf : RelWellScoped Rf} {hg : RelWellScoped Rg}
    {f g : ℕ → ℕ}
    (hrf : RelRepresents.{u} Rf hf f)
    (hrg : RelRepresents.{u} Rg hg g)
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (m : ℕ)
    (hin : (EvalVar inp hi A env).val = vnNat.{u} m)
    (h : Eval rankMem (precRel Rf Rg inp out)
      (precRel_relWellScoped hf hg hi ho) A env) :
    (EvalVar out ho A env).val =
      vnNat.{u} (Nat.unpaired (fun z n =>
        n.rec (f z) fun y ih => g (Nat.pair z (Nat.pair y ih))) m) := by
  let z0 : ℕ := (Nat.unpair m).1
  let n0 : ℕ := (Nat.unpair m).2
  have hp_m : Nat.pair z0 n0 = m := by
    simpa only [z0, n0] using Nat.pair_unpair m
  let inp4 : Var := liftVar (liftVar (liftVar (liftVar inp)))
  let out4 : Var := liftVar (liftVar (liftVar (liftVar out)))
  have hi4 : WellScopedVar (d + 4) inp4 = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hi)))
  have ho4 : WellScopedVar (d + 4) out4 = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
  simp only [precRel, Eval] at h
  rcases h with ⟨zv, nv, D, F, hleft, hright, hsucc, hfunc, hbase, hstep, hfinal⟩
  have hin4 : (EvalVar inp4 hi4 A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))).val = vnNat.{u} m := by
    dsimp only [inp4]
    rw [evalVar_lift4_any (hv := hi) (a := A) (y0 := zv) (y1 := nv)
      (y2 := D) (y3 := F) (env := env)]
    exact hin
  have hz4 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) = zv :=
    evalVar_bound4_z A zv nv D F env
  have hn4 : EvalVar (.b (.s (.s .z))) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) = nv :=
    evalVar_bound4_n A zv nv D F env
  have hD4 : EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) = D :=
    evalVar_bound4_D A zv nv D F env
  have hF4 : EvalVar (.b .z) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) = F :=
    evalVar_bound4_F A zv nv D F env
  have hzval : zv.val = vnNat.{u} z0 := by
    have hh := (eval_leftAt_iff_any (γ := γ) hγ (d := d + 4)
      (inp := inp4) (out := .b (.s (.s (.s .z)))) hi4
      (by simp [WellScopedVar, Index.toNat])
      (A := A) (env := pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))
      (n := m) hin4).mp hleft
    rw [hz4] at hh
    exact hh
  have hnval : nv.val = vnNat.{u} n0 := by
    have hh := (eval_rightAt_iff_any (γ := γ) hγ (d := d + 4)
      (inp := inp4) (out := .b (.s (.s .z))) hi4
      (by simp [WellScopedVar, Index.toNat])
      (A := A) (env := pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))
      (n := m) hin4).mp hright
    rw [hn4] at hh
    exact hh
  have hDval : D.val = vnNat.{u} (n0 + 1) := by
    have hh := (eval_succAt_of_input_any (γ := γ) hγ (d := d + 4)
      (inp := .b (.s (.s .z))) (out := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) n0
      (by rw [hn4]; exact hnval)).mp hsucc
    rw [hD4] at hh
    exact hh
  have hFG : IsFuncGraph F.val D.val := by
    have hh := (eval_funcGraphAt_rankMem_iff_any (d := d + 4)
      (F := .b .z) (D := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (x := A) (env := pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))).mp hfunc
    rw [hF4, hD4] at hh
    exact hh
  -- Base clause.
  have hbase0 : GraphMaps F.val (vnNat.{u} 0) (vnNat.{u} (f z0)) := by
    have hb := hbase
    simp only [precBase, Eval] at hb
    rcases hb with ⟨z0m, y0m, hzero, hmapy, hRfE⟩
    let envB : Fin (d + 6) → RankModel γ :=
      pushEnv y0m (pushEnv z0m (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))))
    have hz0e : EvalVar (.b (.s .z)) (d := d + 6)
        (by simp [WellScopedVar, Index.toNat]) A envB = z0m := by
      dsimp only [envB]
      rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
      exact evalVar_bound_zero A z0m (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))
    have hy0e : EvalVar (.b .z) (d := d + 6)
        (by simp [WellScopedVar, Index.toNat]) A envB = y0m := by
      dsimp only [envB]
      exact evalVar_bound_zero A y0m
        (pushEnv z0m (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))))
    have hz0val : z0m.val = vnNat.{u} 0 := by
      have h0 := (eval_zeroAt_rankMem_iff_any (d := d + 6) (v := .b (.s .z))
        (by simp [WellScopedVar, Index.toNat]) (a := A) (env := envB)).mp hzero
      rw [hz0e] at h0
      simpa only [vnNat_zero] using h0
    have hF6 : EvalVar (liftVar (liftVar (.b .z))) (d := d + 6)
        (liftVar_wellScoped (liftVar_wellScoped
          (by simp [WellScopedVar, Index.toNat] :
            WellScopedVar (d + 4) (.b .z) = true))) A envB = F := by
      dsimp only [envB]
      simpa only [liftVar] using evalVar_bound6_index2 A zv nv D F z0m y0m env
    have hy0val : y0m.val = vnNat.{u} (f z0) := by
      have hzin6 : (EvalVar (.b (.s (.s (.s (.s (.s .z)))))) (d := d + 6)
          (by simp [WellScopedVar, Index.toNat]) A envB).val = vnNat.{u} z0 := by
        dsimp only [envB]
        rw [evalVar_bound6_index5 A zv nv D F z0m y0m env]
        exact hzval
      have hr := (hrf (γ := γ) hγ (d := d + 6)
        (i := .b (.s (.s (.s (.s (.s .z)))))) (o := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]) A envB z0 hzin6).mp hRfE
      exact hr
    have hmapy' : GraphMaps F.val z0m.val y0m.val := by
      have h := (eval_graphMapsAt_rankMem_iff_any (d := d + 6)
        (F := liftVar (liftVar (.b .z))) (a := .b (.s .z)) (b := .b .z)
        (liftVar_wellScoped (liftVar_wellScoped
          (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 4) (.b .z) = true)))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := envB)).mp hmapy
      rw [hF6, hz0e, hy0e] at h
      exact h
    rw [hz0val, hy0val] at hmapy'
    exact hmapy'
  -- Step law.
  have hstepLaw := precStep_sound_aux (γ := γ) hγ (d := d + 4)
    (z := .b (.s (.s (.s .z)))) (n := .b (.s (.s .z))) (F := .b .z)
    (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat])
    (by simp [WellScopedVar, Index.toNat])
    A (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) z0 n0
    (by rw [hz4]; exact hzval) (by rw [hn4]; exact hnval) hF4
    (Rg := Rg) (hg := hg) (g := g) hrg hstep
  -- Final graph edge and uniqueness.
  have houtE : EvalVar out4 ho4 A
      (pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env)))) =
      EvalVar out ho A env := by
    dsimp only [out4]
    rw [evalVar_lift4_any (hv := ho) (a := A) (y0 := zv) (y1 := nv)
      (y2 := D) (y3 := F) (env := env)]
  have hmapOut : GraphMaps F.val (vnNat.{u} n0) (EvalVar out ho A env).val := by
    have h := (eval_graphMapsAt_rankMem_iff_any (d := d + 4)
      (F := .b .z) (a := .b (.s (.s .z))) (b := out4)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]) ho4
      (x := A) (env := pushEnv F (pushEnv D (pushEnv nv (pushEnv zv env))))).mp hfinal
    rw [hF4, hn4, houtE] at h
    rw [hnval] at h
    exact h
  have hrec := graphMaps_prec_unique (F := F.val) (n := n0) (c₀ := f z0)
    (fun i k => g (Nat.pair z0 (Nat.pair i k)))
    (by simpa only [hDval] using hFG) hbase0 hstepLaw
    n0 le_rfl (EvalVar out ho A env).val hmapOut
  simpa only [Nat.unpaired] using hrec

/-- Completeness of `precRel` representation. -/
private theorem precRel_represents_complete
    {Rf Rg : RelBuilder}
    {hf : RelWellScoped Rf} {hg : RelWellScoped Rg}
    {f g : ℕ → ℕ}
    (hrf : RelRepresents.{u} Rf hf f)
    (hrg : RelRepresents.{u} Rg hg g)
    {γ : Ordinal.{u}} (hγ : Ordinal.omega0 ≤ γ)
    {d : ℕ} {inp out : Var}
    (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    (A : RankModel γ) (env : Fin d → RankModel γ) (m : ℕ)
    (hin : (EvalVar inp hi A env).val = vnNat.{u} m)
    (hout : (EvalVar out ho A env).val =
      vnNat.{u} (Nat.unpaired (fun z n =>
        n.rec (f z) fun y ih => g (Nat.pair z (Nat.pair y ih))) m)) :
    Eval rankMem (precRel Rf Rg inp out)
      (precRel_relWellScoped hf hg hi ho) A env := by
  let z0 : ℕ := (Nat.unpair m).1
  let n0 : ℕ := (Nat.unpair m).2
  have hp_m : Nat.pair z0 n0 = m := by
    simpa only [z0, n0] using Nat.pair_unpair m
  let inp4 : Var := liftVar (liftVar (liftVar (liftVar inp)))
  let out4 : Var := liftVar (liftVar (liftVar (liftVar out)))
  have hi4 : WellScopedVar (d + 4) inp4 = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped hi)))
  have ho4 : WellScopedVar (d + 4) out4 = true :=
    liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
  let gfun : ℕ → ℕ := fun j =>
    Nat.rec (f z0) (fun y ih => g (Nat.pair z0 (Nat.pair y ih))) j
  let zv : RankModel γ :=
    ⟨vnNat.{u} z0, vnNat_mem_vonNeumann_of_omega0_le hγ z0⟩
  let nv : RankModel γ :=
    ⟨vnNat.{u} n0, vnNat_mem_vonNeumann_of_omega0_le hγ n0⟩
  let Dm : RankModel γ :=
    ⟨vnNat.{u} (n0 + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (n0 + 1)⟩
  let Fm : RankModel γ :=
    ⟨natSeqGraph.{u} gfun (n0 + 1), natSeqGraph_mem_vonNeumann hγ gfun (n0 + 1)⟩
  have hzvval : zv.val = vnNat.{u} z0 := rfl
  let stk : Fin (d + 4) → RankModel γ :=
    pushEnv Fm (pushEnv Dm (pushEnv nv (pushEnv zv env)))
  have hin4 : (EvalVar inp4 hi4 A stk).val = vnNat.{u} m := by
    dsimp only [inp4]
    rw [evalVar_lift4_any (hv := hi) (a := A) (y0 := zv) (y1 := nv)
      (y2 := Dm) (y3 := Fm) (env := env)]
    exact hin
  have hz4 : EvalVar (.b (.s (.s (.s .z)))) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A stk = zv :=
    evalVar_bound4_z A zv nv Dm Fm env
  have hn4 : EvalVar (.b (.s (.s .z))) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A stk = nv :=
    evalVar_bound4_n A zv nv Dm Fm env
  have hD4 : EvalVar (.b (.s .z)) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A stk = Dm :=
    evalVar_bound4_D A zv nv Dm Fm env
  have hF4 : EvalVar (.b .z) (d := d + 4)
      (by simp [WellScopedVar, Index.toNat]) A stk = Fm :=
    evalVar_bound4_F A zv nv Dm Fm env
  have hleft : Eval rankMem (leftAt inp4 (.b (.s (.s (.s .z)))))
      (leftAt_relWellScoped hi4 (by simp [WellScopedVar, Index.toNat])) A stk := by
    refine (eval_leftAt_iff_any (γ := γ) hγ (d := d + 4)
      (inp := inp4) (out := .b (.s (.s (.s .z)))) hi4
      (by simp [WellScopedVar, Index.toNat]) A stk m hin4).mpr ?_
    rw [hz4]
  have hright : Eval rankMem (rightAt inp4 (.b (.s (.s .z))))
      (rightAt_relWellScoped hi4 (by simp [WellScopedVar, Index.toNat])) A stk := by
    refine (eval_rightAt_iff_any (γ := γ) hγ (d := d + 4)
      (inp := inp4) (out := .b (.s (.s .z))) hi4
      (by simp [WellScopedVar, Index.toNat]) A stk m hin4).mpr ?_
    rw [hn4]
  have hsucc : Eval rankMem (succAt (.b (.s (.s .z))) (.b (.s .z)))
      (succAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])) A stk := by
    refine (eval_succAt_of_input_any (γ := γ) hγ (d := d + 4)
      (inp := .b (.s (.s .z))) (out := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]) A stk n0 ?_).mpr ?_
    · rw [hn4]
    · rw [hD4]
  have hfunc : Eval rankMem (funcGraphAt (.b .z) (.b (.s .z)))
      (funcGraphAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])) A stk := by
    refine (eval_funcGraphAt_rankMem_iff_any (d := d + 4)
      (F := .b .z) (D := .b (.s .z))
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]) (x := A) (env := stk)).mpr ?_
    rw [hF4, hD4]
    simpa only [Fm, Dm] using isFuncGraph_natSeqGraph (g := gfun) (n0 + 1)
  -- Base clause for the canonical graph.
  have hbase : Eval rankMem (precBase Rf (.b (.s (.s (.s .z)))) (.b .z))
      (precBase_wellScoped hf (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])) A stk := by
    simp only [precBase, Eval]
    let z0m : RankModel γ :=
      ⟨vnNat.{u} 0, vnNat_mem_vonNeumann_of_omega0_le hγ 0⟩
    let y0m : RankModel γ :=
      ⟨vnNat.{u} (f z0), vnNat_mem_vonNeumann_of_omega0_le hγ (f z0)⟩
    refine ⟨z0m, y0m, ?_, ?_, ?_⟩
    · refine (eval_zeroAt_rankMem_iff_any (d := d + 6) (v := .b (.s .z))
        (by simp [WellScopedVar, Index.toNat]) (a := A)
        (env := pushEnv y0m (pushEnv z0m stk))).mpr ?_
      rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
      rw [evalVar_bound_zero]
      rw [show z0m.val = vnNat.{u} 0 from rfl]
      exact vnNat_zero
    · refine (eval_graphMapsAt_rankMem_iff_any (d := d + 6)
        (F := liftVar (liftVar (.b .z))) (a := .b (.s .z)) (b := .b .z)
        (liftVar_wellScoped (liftVar_wellScoped
          (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 4) (.b .z) = true)))
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (x := A) (env := pushEnv y0m (pushEnv z0m stk))).mpr ?_
      have hF6 : EvalVar (liftVar (liftVar (.b .z))) (d := d + 6)
          (liftVar_wellScoped (liftVar_wellScoped
            (by simp [WellScopedVar, Index.toNat] : WellScopedVar (d + 4) (.b .z) = true))) A
          (pushEnv y0m (pushEnv z0m stk)) = Fm := by
        simpa only [liftVar] using
          (evalVar_bound6_index2 A zv nv Dm Fm z0m y0m env)
      have hz0e : EvalVar (.b (.s .z)) (d := d + 6)
          (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv y0m (pushEnv z0m stk)) = z0m := by
        rw [evalVar_bound_under_push (hv := by simp [WellScopedVar, Index.toNat])]
        exact evalVar_bound_zero A z0m stk
      have hy0e : EvalVar (.b .z) (d := d + 6)
          (by simp [WellScopedVar, Index.toNat]) A
          (pushEnv y0m (pushEnv z0m stk)) = y0m :=
        evalVar_bound_zero A y0m (pushEnv z0m stk)
      rw [hF6, hz0e, hy0e]
      have hg0 : GraphMaps (natSeqGraph.{u} gfun (n0 + 1)) (vnNat.{u} 0)
          (vnNat.{u} (f z0)) := by
        refine (graphMaps_natSeqGraph_iff (g := gfun) (m := n0 + 1)).mpr
          ⟨0, Nat.succ_pos n0, rfl, ?_⟩
        rfl
      exact hg0
    · refine (hrf (γ := γ) hγ (d := d + 6)
        (i := .b (.s (.s (.s (.s (.s .z)))))) (o := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]) A
        (pushEnv y0m (pushEnv z0m stk)) z0 ?_).mpr ?_
      · dsimp only [y0m, z0m]
        rw [evalVar_bound6_index5 A zv nv Dm Fm z0m y0m env]
      · rfl
  -- Step clause for the canonical graph.
  have hstep : Eval rankMem (precStep Rg (.b (.s (.s (.s .z)))) (.b (.s (.s .z))) (.b .z))
      (precStep_wellScoped hg (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])) A stk :=
    precStep_complete_aux (γ := γ) hγ (d := d + 4)
      (z := .b (.s (.s (.s .z)))) (n := .b (.s (.s .z))) (F := .b .z)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat])
      A stk z0 n0 (by rw [hz4]) (by rw [hn4])
      (by rw [hF4]) (Rg := Rg) (hg := hg) (g := g) hrg gfun rfl (by intro i _; rfl)
  -- Final graph edge.
  have hout' : (EvalVar out ho A env).val = vnNat.{u} (gfun n0) := by
    simpa only [gfun, Nat.unpaired] using hout
  have hfinal : Eval rankMem (graphMapsAt (.b .z) (.b (.s (.s .z))) out4)
      (graphMapsAt_wellScoped (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat]) ho4) A stk := by
    refine (eval_graphMapsAt_rankMem_iff_any (d := d + 4)
      (F := .b .z) (a := .b (.s (.s .z))) (b := out4)
      (by simp [WellScopedVar, Index.toNat])
      (by simp [WellScopedVar, Index.toNat]) ho4
      (x := A) (env := stk)).mpr ?_
    rw [hF4, hn4]
    have houtE : EvalVar out4 ho4 A stk = EvalVar out ho A env := by
      dsimp only [out4]
      rw [evalVar_lift4_any (hv := ho) (a := A) (y0 := zv) (y1 := nv)
        (y2 := Dm) (y3 := Fm) (env := env)]
    rw [houtE]
    rw [hD4] at *
    have hgN : GraphMaps (natSeqGraph.{u} gfun (n0 + 1)) (vnNat.{u} n0)
        (EvalVar out ho A env).val := by
      refine (graphMaps_natSeqGraph_iff (g := gfun) (m := n0 + 1)).mpr
        ⟨n0, Nat.lt_succ_self n0, rfl, ?_⟩
      exact hout'
    rw [show Fm.val = natSeqGraph.{u} gfun (n0 + 1) from rfl]
    rw [show nv.val = vnNat.{u} n0 from rfl]
    exact hgN
  simp only [precRel, Eval]
  exact ⟨zv, nv, Dm, Fm, hleft, hright, hsucc, hfunc, hbase, hstep, hfinal⟩

/-- `precRel` represents the primitive-recursion functional. -/
theorem precRel_represents
    {Rf Rg : RelBuilder}
    {hf : RelWellScoped Rf} {hg : RelWellScoped Rg}
    {f g : ℕ → ℕ}
    (hrf : RelRepresents.{u} Rf hf f)
    (hrg : RelRepresents.{u} Rg hg g) :
    RelRepresents.{u}
      (precRel Rf Rg)
      (precRel_relWellScoped hf hg)
      (Nat.unpaired fun z n =>
        n.rec (f z) fun y ih => g (Nat.pair z (Nat.pair y ih))) := by
  intro γ hγ d inp out hi ho A env m hin
  constructor
  · exact precRel_represents_sound (Rf := Rf) (Rg := Rg) (hf := hf) (hg := hg)
      hrf hrg hγ hi ho A env m hin
  · exact precRel_represents_complete (Rf := Rf) (Rg := Rg) (hf := hf) (hg := hg)
      hrf hrg hγ hi ho A env m hin

/-! ## General primitive-recursive representability -/

/-- Every unary `Nat.Primrec` function is represented by a uniform `RelBuilder`. -/
theorem primrec_representable
    (f : ℕ → ℕ) (hf : Nat.Primrec f) :
    ∃ R : RelBuilder, ∃ hws : RelWellScoped R, RelRepresents.{u} R hws f := by
  induction hf with
  | zero =>
      exact ⟨zeroRel, zeroRel_relWellScoped, zeroRel_represents⟩
  | succ =>
      exact ⟨succAt, succAt_relWellScoped, succAt_represents⟩
  | left =>
      exact ⟨leftAt, leftAt_relWellScoped, leftAt_represents⟩
  | right =>
      exact ⟨rightAt, rightAt_relWellScoped, rightAt_represents⟩
  | pair hf hg ihf ihg =>
      rcases ihf with ⟨Rf, hwf, hrf⟩
      rcases ihg with ⟨Rg, hwg, hrg⟩
      exact ⟨pairRel Rf Rg, pairRel_relWellScoped hwf hwg,
        pairRel_represents (h₁ := hwf) (h₂ := hwg) hrf hrg⟩
  | comp hf hg ihf ihg =>
      rcases ihf with ⟨Rf, hwf, hrf⟩
      rcases ihg with ⟨Rg, hwg, hrg⟩
      exact ⟨compRel Rg Rf, compRel_relWellScoped hwg hwf,
        compRel_represents (h₁ := hwg) (h₂ := hwf) hrg hrf⟩
  | prec hf hg ihf ihg =>
      rcases ihf with ⟨Rf, hwf, hrf⟩
      rcases ihg with ⟨Rg, hwg, hrg⟩
      exact ⟨precRel Rf Rg, precRel_relWellScoped hwf hwg,
        precRel_represents (hf := hwf) (hg := hwg) hrf hrg⟩

/-- Typed Mathlib `Primrec` functions on `ℕ` are representable. -/
theorem primrec_typed_representable
    {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ R : RelBuilder, ∃ hws : RelWellScoped R, RelRepresents.{u} R hws f :=
  primrec_representable f (Primrec.nat_iff.mp hf)

/-- The coordinate-swapping function `a, b ↦ (b, a)` on paired inputs is representable. -/
theorem swapPair_representable :
    ∃ R : RelBuilder, ∃ hws : RelWellScoped R,
      RelRepresents.{u} R hws (Nat.unpaired fun a b => Nat.pair b a) := by
  refine ⟨pairRel rightAt leftAt,
    pairRel_relWellScoped rightAt_relWellScoped leftAt_relWellScoped, ?_⟩
  change RelRepresents.{u} (pairRel rightAt leftAt)
    (pairRel_relWellScoped rightAt_relWellScoped leftAt_relWellScoped)
    (fun n => Nat.pair (Nat.unpair n).2 (Nat.unpair n).1)
  exact pairRel_represents (R₁ := rightAt) (R₂ := leftAt)
    (h₁ := rightAt_relWellScoped) (h₂ := leftAt_relWellScoped)
    rightAt_represents leftAt_represents

/-- The parameterized power function `(a, n) ↦ a ^ n` is representable. -/
theorem paramPow_representable :
    ∃ R : RelBuilder, ∃ hws : RelWellScoped R,
      RelRepresents.{u} R hws (Nat.unpaired fun a n => a ^ n) := by
  simpa only using primrec_representable.{u} _ Nat.Primrec.pow

/-- The factorial function `n ↦ n!` is representable. -/
theorem factorial_representable :
    ∃ R : RelBuilder, ∃ hws : RelWellScoped R,
      RelRepresents.{u} R hws Nat.factorial := by
  let g : ℕ → ℕ := fun p => (p.unpair.2.unpair.1 + 1) * p.unpair.2.unpair.2
  have hg : Nat.Primrec g := by
    simpa only [g, Nat.unpaired, Nat.unpair_pair] using
      (Nat.Primrec.comp Nat.Primrec.mul
        (Nat.Primrec.pair
          (Nat.Primrec.comp Nat.Primrec.succ
            (Nat.Primrec.comp Nat.Primrec.left Nat.Primrec.right))
          (Nat.Primrec.comp Nat.Primrec.right Nat.Primrec.right)))
  let f0 : ℕ → ℕ := fun _ => 1
  have hf0 : Nat.Primrec f0 := Nat.Primrec.const 1
  let h : ℕ → ℕ :=
    Nat.unpaired fun z n => n.rec (f0 z) fun y ih => g (Nat.pair z (Nat.pair y ih))
  have hprec : Nat.Primrec h := Nat.Primrec.prec hf0 hg
  have hg_eval : ∀ z y ih : ℕ, g (Nat.pair z (Nat.pair y ih)) = (y + 1) * ih := by
    intro z y ih
    simp only [g, Nat.unpair_pair]
  have h_at : ∀ n : ℕ, h (Nat.pair 0 n) = Nat.rec 1 (fun y ih => (y + 1) * ih) n := by
    intro n
    simp only [h, Nat.unpaired, Nat.unpair_pair, f0, hg_eval]
  have hrec_fact : ∀ n : ℕ, Nat.rec 1 (fun y ih => (y + 1) * ih) n = Nat.factorial n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.rec_add_one, ih, Nat.factorial_succ]
  have hcomp : Nat.Primrec (fun n => h (Nat.pair 0 n)) :=
    Nat.Primrec.comp hprec (Nat.Primrec.pair (Nat.Primrec.const 0) Nat.Primrec.id)
  have hfact : Nat.Primrec Nat.factorial :=
    Nat.Primrec.of_eq hcomp (fun n => by rw [h_at n, hrec_fact n])
  exact primrec_representable Nat.factorial hfact

/-! ## Axiom audit -/

#print axioms precBase
#print axioms precStep
#print axioms precRel
#print axioms precRel_relWellScoped
#print axioms precRel_represents
#print axioms primrec_representable
#print axioms primrec_typed_representable
#print axioms swapPair_representable
#print axioms paramPow_representable
#print axioms factorial_representable

end Kether
