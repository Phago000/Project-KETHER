/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.PrimrecRepresent
public import Mathlib.Computability.PartrecCode

/-!
# Finite ordinals and uniform computable representability

This file defines an object-language predicate for finite von Neumann ordinals,
bridges it to the rank-model semantics of `V_γ` for arbitrary `γ`, and uses a
primitive-recursive bounded evaluator for `Nat.Partrec.Code` to prove that
every total computable function `ℕ → ℕ` is uniformly representable by a
relation builder.
-/

@[expose] public section

namespace Kether

universe u

/-! ## Local well-scopedness helpers -/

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

private theorem q_ws {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true) :
    WellScoped d (.q φ) = true := hφ

/-! ## The finite-ordinal predicate -/

/-- A set `v` is transitive: every element of `v` has all its elements in `v`. -/
def isTransitiveAt (v : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar v))
    (allF (impF (.m (.b .z) (.b (.s .z))) (.m (.b .z) (liftVar (liftVar v))))))

/-- A set `v` is `∈`-connex: any two of its elements are comparable by membership. -/
def isEpsConnexAt (v : Var) : Formula :=
  allF (impF (.m (.b .z) (liftVar v))
    (allF (impF (.m (.b .z) (liftVar (liftVar v)))
      (orF (orF (.m (.b (.s .z)) (.b .z)) (.e (.b (.s .z)) (.b .z)))
        (.m (.b .z) (.b (.s .z)))))))

/-- A set `v` is zero or a successor: `v = ∅` or `v = z ∪ {z}` for some `z ∈ v`. -/
def isZeroOrSuccAt (v : Var) : Formula :=
  orF (zeroAt v) (.q (.c (.m (.b .z) (liftVar v)) (succAt (.b .z) (liftVar v))))

/-- A finite von Neumann ordinal: transitive, `∈`-connex, zero or successor, and
every element is zero or successor. -/
def isFiniteOrdAt (v : Var) : Formula :=
  .c (isTransitiveAt v)
    (.c (isEpsConnexAt v)
      (.c (isZeroOrSuccAt v)
        (allF (impF (.m (.b .z) (liftVar v)) (isZeroOrSuccAt (.b .z))))))

private theorem isTransitiveAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) : WellScoped d (isTransitiveAt v) = true := by
  unfold isTransitiveAt
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact m_ws (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
    · exact m_ws (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped hv))

private theorem isEpsConnexAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) : WellScoped d (isEpsConnexAt v) = true := by
  unfold isEpsConnexAt
  apply allF_wellScoped
  apply impF_wellScoped
  · exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)
  · apply allF_wellScoped
    apply impF_wellScoped
    · exact m_ws (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped hv))
    · apply orF_wellScoped
      · apply orF_wellScoped
        · exact m_ws (by simp [WellScopedVar, Index.toNat])
            (by simp [WellScopedVar, Index.toNat])
        · simp only [WellScoped, Bool.and_eq_true]
          exact ⟨by simp [WellScopedVar, Index.toNat],
            by simp [WellScopedVar, Index.toNat]⟩
      · exact m_ws (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])

private theorem isZeroOrSuccAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) : WellScoped d (isZeroOrSuccAt v) = true := by
  unfold isZeroOrSuccAt
  apply orF_wellScoped
  · exact zeroAt_wellScoped hv
  · apply q_ws
    apply c_ws
    · exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)
    · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)

/-- The finite-ordinal predicate is well-scoped at arbitrary binding depth. -/
theorem isFiniteOrdAt_wellScoped {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) : WellScoped d (isFiniteOrdAt v) = true := by
  unfold isFiniteOrdAt
  apply c_ws
  · exact isTransitiveAt_wellScoped hv
  · apply c_ws
    · exact isEpsConnexAt_wellScoped hv
    · apply c_ws
      · exact isZeroOrSuccAt_wellScoped hv
      · apply allF_wellScoped
        apply impF_wellScoped
        · exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)
        · exact isZeroOrSuccAt_wellScoped (by simp [WellScopedVar, Index.toNat])

/-! ## Bounded evaluation of possibly undefined codes -/

/-- Totalized bounded code evaluation: failure (`none`) is mapped to `0`, and a
returned value `y` is mapped to `y + 1`. This is the `Option` encoding of the
possibly undefined result of `evaln` on the input decoded from `p = Nat.pair k n`. -/
def evalnCodeNat (c : Nat.Partrec.Code) (p : ℕ) : ℕ :=
  Option.casesOn (Nat.Partrec.Code.evaln (Nat.unpair p).1 c (Nat.unpair p).2) 0 Nat.succ

/-- The totalized bounded evaluator is primitive recursive for every code. -/
theorem evalnCodeNat_primrec (c : Nat.Partrec.Code) : Nat.Primrec (evalnCodeNat c) := by
  have h1 : Primrec (fun p : ℕ => (Nat.unpair p).1) := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec (fun p : ℕ => (Nat.unpair p).2) := Primrec.snd.comp Primrec.unpair
  have harg : Primrec (fun p : ℕ => (((Nat.unpair p).1, c), (Nat.unpair p).2)) :=
    Primrec.pair (Primrec.pair h1 (Primrec.const c)) h2
  have ho : Primrec (fun p : ℕ =>
      Nat.Partrec.Code.evaln (Nat.unpair p).1 c (Nat.unpair p).2) :=
    Nat.Partrec.Code.primrec_evaln.comp harg
  have hcases := Primrec.option_casesOn
    (o := fun p : ℕ => Nat.Partrec.Code.evaln (Nat.unpair p).1 c (Nat.unpair p).2)
    (f := fun _ : ℕ => 0) (g := fun (_ : ℕ) (y : ℕ) => Nat.succ y)
    ho (Primrec.const 0) (Primrec.succ.comp₂ Primrec₂.right)
  have hfun : Primrec (evalnCodeNat c) :=
    hcases.of_eq (fun p => by rfl)
  exact Primrec.nat_iff.mp hfun

/-! ## Local semantic helpers -/

private theorem evalVar_bound_zero' {M : Type u} {d : ℕ} (A y : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv A (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem evalVar_bound_one {M : Type u} {d : ℕ} (A x y : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 2) (.b (.s .z)) = true} :
    EvalVar (.b (.s .z)) hv A (pushEnv y (pushEnv x env)) = x := by
  simp only [EvalVar, Index.toNat]
  change pushEnv y (pushEnv x env) (Fin.succ (0 : Fin (d + 1))) = x
  rw [pushEnv_succ, pushEnv_zero]

private theorem evalVar_liftVar_any' {M : Type u} {d : ℕ} {v : Var}
    {hv : WellScopedVar d v = true}
    {hv' : WellScopedVar (d + 1) (liftVar v) = true}
    (A y : M) (env : Fin d → M) :
    EvalVar (liftVar v) hv' A (pushEnv y env) = EvalVar v hv A env := by
  cases v with
  | x => simp [liftVar, EvalVar]
  | b i => simp [liftVar, EvalVar, Index.toNat, pushEnv]

private theorem evalVar_proof_irrel {M : Type u} {d : ℕ} {v : Var}
    (hv hv' : WellScopedVar d v = true) (A : M) (env : Fin d → M) :
    EvalVar v hv A env = EvalVar v hv' A env := by
  cases v with
  | x => rfl
  | b i => simp only [EvalVar]

private theorem eval_allF_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {φ : Formula} {h : WellScoped d (allF φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allF φ) h a env ↔
      ∀ y : M, Eval E φ (by simpa only [allF, WellScoped] using h) a (pushEnv y env) := by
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

private theorem eval_m_rankMem_any {γ : Ordinal.{u}} {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (.m u v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (.m u v) h A env ↔
      (EvalVar u hu A env).val ∈ (EvalVar v hv A env).val := by
  simp only [Eval, rankMem]

private theorem eval_e_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ} {u v : Var}
    (hu : WellScopedVar d u = true) (hv : WellScopedVar d v = true)
    {h : WellScoped d (.e u v) = true} (A : M) (env : Fin d → M) :
    Eval E (.e u v) h A env ↔ EvalVar u hu A env = EvalVar v hv A env := by
  simp only [Eval]

private theorem eval_succAt_iff_any {M : Type u} (E : M → M → Prop) {d : ℕ}
    {inp out : Var} (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (succAt inp out) = true} (A : M) (env : Fin d → M) :
    Eval E (succAt inp out) h A env ↔
      ∀ z : M, E z (EvalVar out ho A env) ↔
        E z (EvalVar inp hi A env) ∨ z = EvalVar inp hi A env := by
  have he : (succAt_wellScoped hi ho : WellScoped d (succAt inp out) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  exact eval_succAt_iff (E := E) hi ho A env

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

private theorem eval_succAt_rankMem_iff_any {γ : Ordinal.{u}} {d : ℕ}
    {inp out : Var} (hi : WellScopedVar d inp = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (succAt inp out) = true} (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (succAt inp out) h A env ↔
      (EvalVar out ho A env).val =
        (EvalVar inp hi A env).val ∪ {(EvalVar inp hi A env).val} := by
  have hbase := eval_succAt_iff_any (E := rankMem) (d := d) hi ho (h := h) A env
  have h' : Eval rankMem (succAt inp out) h A env ↔
      ∀ z : RankModel γ,
        rankMem z (EvalVar out ho A env) ↔
          rankMem z (EvalVar inp hi A env) ∨ z = EvalVar inp hi A env := hbase
  rw [h']
  constructor
  · intro hz
    apply eq_union_singleton_of_rank_forall (EvalVar inp hi A env) (EvalVar out ho A env)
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

/-! ### Semantics of the finite-ordinal predicate -/

private theorem eval_isTransitiveAt_any {γ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (isTransitiveAt v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (isTransitiveAt v) h A env ↔
      ∀ a : RankModel γ, a.val ∈ (EvalVar v hv A env).val →
        ∀ b : RankModel γ, b.val ∈ a.val → b.val ∈ (EvalVar v hv A env).val := by
  let φ : Formula := .m (.b .z) (liftVar v)
  let ψ : Formula := allF (impF (.m (.b .z) (.b (.s .z)))
    (.m (.b .z) (liftVar (liftVar v))))
  have hφ : WellScoped (d + 1) φ = true := by
    dsimp [φ]
    exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)
  have h2 : WellScoped (d + 2) (.m (.b .z) (.b (.s .z))) = true :=
    m_ws (by simp [WellScopedVar, Index.toNat]) (by simp [WellScopedVar, Index.toNat])
  have h3 : WellScoped (d + 2) (.m (.b .z) (liftVar (liftVar v))) = true :=
    m_ws (by simp [WellScopedVar, Index.toNat])
      (liftVar_wellScoped (liftVar_wellScoped hv))
  have hψ : WellScoped (d + 1) ψ = true := by
    dsimp [ψ]
    exact allF_wellScoped (impF_wellScoped h2 h3)
  have hbody : WellScoped (d + 1) (impF φ ψ) = true := impF_wellScoped hφ hψ
  have houter : WellScoped d (allF (impF φ ψ)) = true := allF_wellScoped hbody
  have he : (isTransitiveAt_wellScoped hv : WellScoped d (isTransitiveAt v) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  have he2 : (isTransitiveAt_wellScoped hv : WellScoped d (isTransitiveAt v) = true) = houter :=
    Subsingleton.elim _ _
  rw [he2]
  change Eval rankMem (allF (impF φ ψ)) houter A env ↔ _
  rw [eval_allF_iff_any]
  apply forall_congr'
  intro a
  rw [eval_impF_iff_any]
  rw [eval_m_rankMem_any (u := .b .z) (v := liftVar v) (d := d + 1)
    (hu := by simp [WellScopedVar, Index.toNat]) (hv := liftVar_wellScoped hv)
    (A := A) (env := pushEnv a env)]
  rw [evalVar_bound_zero']
  rw [evalVar_liftVar_any' (hv := hv)]
  apply imp_congr_right
  intro _
  have hψeval : Eval rankMem ψ hψ A (pushEnv a env) ↔
      ∀ b : RankModel γ, b.val ∈ a.val → b.val ∈ (EvalVar v hv A env).val := by
    dsimp [ψ]
    rw [eval_allF_iff_any]
    apply forall_congr'
    intro b
    rw [eval_impF_iff_any]
    rw [eval_m_rankMem_any (u := .b .z) (v := .b (.s .z)) (d := d + 2)
      (hu := by simp [WellScopedVar, Index.toNat])
      (hv := by simp [WellScopedVar, Index.toNat])
      (A := A) (env := pushEnv b (pushEnv a env))]
    rw [evalVar_bound_zero']
    rw [evalVar_bound_one]
    rw [eval_m_rankMem_any (u := .b .z) (v := liftVar (liftVar v)) (d := d + 2)
      (hu := by simp [WellScopedVar, Index.toNat])
      (hv := liftVar_wellScoped (liftVar_wellScoped hv))
      (A := A) (env := pushEnv b (pushEnv a env))]
    rw [evalVar_bound_zero']
    rw [evalVar_liftVar_any' (hv := liftVar_wellScoped hv)]
    rw [evalVar_liftVar_any' (hv := hv)]
  rw [hψeval]

private theorem eval_isEpsConnexAt_any {γ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (isEpsConnexAt v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (isEpsConnexAt v) h A env ↔
      ∀ a : RankModel γ, a.val ∈ (EvalVar v hv A env).val →
        ∀ b : RankModel γ, b.val ∈ (EvalVar v hv A env).val →
          (a.val ∈ b.val ∨ a.val = b.val ∨ b.val ∈ a.val) := by
  let b1 : Formula := .m (.b .z) (liftVar v)
  let b2 : Formula := .m (.b .z) (liftVar (liftVar v))
  let disj : Formula := orF (orF (.m (.b (.s .z)) (.b .z)) (.e (.b (.s .z)) (.b .z)))
    (.m (.b .z) (.b (.s .z)))
  have hb1 : WellScoped (d + 1) b1 = true := by
    dsimp [b1]
    exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)
  have hb2 : WellScoped (d + 2) b2 = true := by
    dsimp [b2]
    exact m_ws (by simp [WellScopedVar, Index.toNat])
      (liftVar_wellScoped (liftVar_wellScoped hv))
  have hdisj : WellScoped (d + 2) disj = true := by
    dsimp [disj]
    apply orF_wellScoped
    · apply orF_wellScoped
      · exact m_ws (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])
      · simp only [WellScoped, Bool.and_eq_true]
        exact ⟨by simp [WellScopedVar, Index.toNat],
          by simp [WellScopedVar, Index.toNat]⟩
    · exact m_ws (by simp [WellScopedVar, Index.toNat])
        (by simp [WellScopedVar, Index.toNat])
  have hinner : WellScoped (d + 1) (allF (impF b2 disj)) = true :=
    allF_wellScoped (impF_wellScoped hb2 hdisj)
  have hbody : WellScoped (d + 1) (impF b1 (allF (impF b2 disj))) = true :=
    impF_wellScoped hb1 hinner
  have houter : WellScoped d (allF (impF b1 (allF (impF b2 disj)))) = true :=
    allF_wellScoped hbody
  have he : (isEpsConnexAt_wellScoped hv : WellScoped d (isEpsConnexAt v) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  have he2 : (isEpsConnexAt_wellScoped hv : WellScoped d (isEpsConnexAt v) = true) = houter :=
    Subsingleton.elim _ _
  rw [he2]
  change Eval rankMem (allF (impF b1 (allF (impF b2 disj)))) houter A env ↔ _
  rw [eval_allF_iff_any]
  apply forall_congr'
  intro a
  rw [eval_impF_iff_any]
  rw [eval_m_rankMem_any (u := .b .z) (v := liftVar v) (d := d + 1)
    (hu := by simp [WellScopedVar, Index.toNat]) (hv := liftVar_wellScoped hv)
    (A := A) (env := pushEnv a env)]
  rw [evalVar_bound_zero']
  rw [evalVar_liftVar_any' (hv := hv)]
  apply imp_congr_right
  intro _
  have hinnerEval : Eval rankMem (allF (impF b2 disj)) hinner A (pushEnv a env) ↔
      ∀ b : RankModel γ, b.val ∈ (EvalVar v hv A env).val →
        (a.val ∈ b.val ∨ a.val = b.val ∨ b.val ∈ a.val) := by
    rw [eval_allF_iff_any]
    apply forall_congr'
    intro b
    rw [eval_impF_iff_any]
    rw [eval_m_rankMem_any (u := .b .z) (v := liftVar (liftVar v)) (d := d + 2)
      (hu := by simp [WellScopedVar, Index.toNat])
      (hv := liftVar_wellScoped (liftVar_wellScoped hv))
      (A := A) (env := pushEnv b (pushEnv a env))]
    rw [evalVar_bound_zero']
    rw [evalVar_liftVar_any' (hv := liftVar_wellScoped hv)]
    rw [evalVar_liftVar_any' (hv := hv)]
    apply imp_congr_right
    intro _
    have hdisjEval : Eval rankMem disj hdisj A (pushEnv b (pushEnv a env)) ↔
        (a.val ∈ b.val ∨ a.val = b.val ∨ b.val ∈ a.val) := by
      dsimp [disj]
      rw [eval_orF_iff_any]
      rw [eval_orF_iff_any]
      rw [eval_m_rankMem_any (u := .b (.s .z)) (v := .b .z) (d := d + 2)
        (hu := by simp [WellScopedVar, Index.toNat])
        (hv := by simp [WellScopedVar, Index.toNat])
        (A := A) (env := pushEnv b (pushEnv a env))]
      rw [eval_e_iff_any rankMem (u := .b (.s .z)) (v := .b .z) (d := d + 2)
        (hu := by simp [WellScopedVar, Index.toNat])
        (hv := by simp [WellScopedVar, Index.toNat])
        (A := A) (env := pushEnv b (pushEnv a env))]
      rw [eval_m_rankMem_any (u := .b .z) (v := .b (.s .z)) (d := d + 2)
        (hu := by simp [WellScopedVar, Index.toNat])
        (hv := by simp [WellScopedVar, Index.toNat])
        (A := A) (env := pushEnv b (pushEnv a env))]
      rw [evalVar_bound_one, evalVar_bound_zero']
      constructor
      · intro h
        rcases h with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl (congrArg Subtype.val h2))
        · exact Or.inr (Or.inr h3)
      · intro h
        rcases h with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Subtype.ext h2))
        · exact Or.inr h3
    rw [hdisjEval]
  rw [hinnerEval]

private theorem eval_isZeroOrSuccAt_any {γ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (isZeroOrSuccAt v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (isZeroOrSuccAt v) h A env ↔
      (EvalVar v hv A env).val = ∅ ∨
        ∃ z : RankModel γ, z.val ∈ (EvalVar v hv A env).val ∧
          (EvalVar v hv A env).val = z.val ∪ {z.val} := by
  have hz : WellScoped d (zeroAt v) = true := zeroAt_wellScoped hv
  have hq : WellScoped d (.q (.c (.m (.b .z) (liftVar v))
      (succAt (.b .z) (liftVar v)))) = true := by
    apply q_ws
    apply c_ws
    · exact m_ws (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)
    · exact succAt_wellScoped (by simp [WellScopedVar, Index.toNat]) (liftVar_wellScoped hv)
  have hor : WellScoped d (orF (zeroAt v) (.q (.c (.m (.b .z) (liftVar v))
      (succAt (.b .z) (liftVar v))))) = true := orF_wellScoped hz hq
  have he : (isZeroOrSuccAt_wellScoped hv : WellScoped d (isZeroOrSuccAt v) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  have he2 : (isZeroOrSuccAt_wellScoped hv : WellScoped d (isZeroOrSuccAt v) = true) = hor :=
    Subsingleton.elim _ _
  rw [he2]
  unfold isZeroOrSuccAt
  rw [eval_orF_iff_any]
  rw [eval_zeroAt_rankMem_iff (hv := hv)]
  apply or_congr (Iff.rfl)
  simp only [Eval]
  apply exists_congr
  intro z
  constructor
  · rintro ⟨hmem, hsucc⟩
    constructor
    · rw [evalVar_bound_zero', evalVar_liftVar_any' (hv := hv)] at hmem
      exact hmem
    · rw [eval_succAt_rankMem_iff_any (d := d + 1)
        (hi := by simp [WellScopedVar, Index.toNat]) (ho := liftVar_wellScoped hv)
        (A := A) (env := pushEnv z env)] at hsucc
      rw [evalVar_bound_zero', evalVar_liftVar_any' (hv := hv)] at hsucc
      exact hsucc
  · rintro ⟨hmem, hsucc⟩
    constructor
    · rw [evalVar_bound_zero', evalVar_liftVar_any' (hv := hv)]
      exact hmem
    · rw [eval_succAt_rankMem_iff_any (d := d + 1)
        (hi := by simp [WellScopedVar, Index.toNat]) (ho := liftVar_wellScoped hv)
        (A := A) (env := pushEnv z env)]
      rw [evalVar_bound_zero', evalVar_liftVar_any' (hv := hv)]
      exact hsucc

private theorem eval_allElemZeroOrSucc_any {γ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (allF (impF (.m (.b .z) (liftVar v))
      (isZeroOrSuccAt (.b .z)))) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (allF (impF (.m (.b .z) (liftVar v))
        (isZeroOrSuccAt (.b .z)))) h A env ↔
      ∀ u : RankModel γ, u.val ∈ (EvalVar v hv A env).val →
        (u.val = ∅ ∨ ∃ z : RankModel γ, z.val ∈ u.val ∧ u.val = z.val ∪ {z.val}) := by
  have hb : WellScopedVar (d + 1) (.b .z) = true := by simp [WellScopedVar, Index.toNat]
  have h1 : WellScoped (d + 1) (.m (.b .z) (liftVar v)) = true :=
    m_ws hb (liftVar_wellScoped hv)
  have h2 : WellScoped (d + 1) (isZeroOrSuccAt (.b .z)) = true :=
    isZeroOrSuccAt_wellScoped hb
  rw [eval_allF_iff_any]
  apply forall_congr'
  intro u
  rw [eval_impF_iff_any]
  rw [eval_m_rankMem_any (u := .b .z) (v := liftVar v) (d := d + 1)
    (hu := hb) (hv := liftVar_wellScoped hv) (A := A) (env := pushEnv u env)]
  rw [evalVar_bound_zero']
  rw [evalVar_liftVar_any' (hv := hv)]
  apply imp_congr_right
  intro _
  rw [eval_isZeroOrSuccAt_any (hv := hb) (A := A) (env := pushEnv u env)]
  rw [evalVar_bound_zero']

/-- ZF-set presentation of the finite-ordinal conditions. -/
private def IsFiniteOrdinalSet (x : ZFSet.{u}) : Prop :=
  (∀ a ∈ x, ∀ b ∈ a, b ∈ x) ∧
  (∀ a ∈ x, ∀ b ∈ x, a ∈ b ∨ a = b ∨ b ∈ a) ∧
  (x = ∅ ∨ ∃ z ∈ x, x = z ∪ {z}) ∧
  (∀ u ∈ x, u = ∅ ∨ ∃ z ∈ u, u = z ∪ {z})

private theorem trans_rankModel_iff {γ : Ordinal.{u}} {x : RankModel γ} :
    (∀ a : RankModel γ, a.val ∈ x.val →
        ∀ b : RankModel γ, b.val ∈ a.val → b.val ∈ x.val) ↔
      (∀ a ∈ x.val, ∀ b ∈ a, b ∈ x.val) := by
  constructor
  · intro h a ha b hb
    have haV : a ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem x.property ha
    have hbV : b ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem haV hb
    exact h ⟨a, haV⟩ ha ⟨b, hbV⟩ hb
  · intro h a ha b hb
    exact h a.val ha b.val hb

private theorem connex_rankModel_iff {γ : Ordinal.{u}} {x : RankModel γ} :
    (∀ a : RankModel γ, a.val ∈ x.val →
        ∀ b : RankModel γ, b.val ∈ x.val →
          (a.val ∈ b.val ∨ a.val = b.val ∨ b.val ∈ a.val)) ↔
      (∀ a ∈ x.val, ∀ b ∈ x.val, a ∈ b ∨ a = b ∨ b ∈ a) := by
  constructor
  · intro h a ha b hb
    have haV : a ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem x.property ha
    have hbV : b ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem x.property hb
    exact h ⟨a, haV⟩ ha ⟨b, hbV⟩ hb
  · intro h a ha b hb
    exact h a.val ha b.val hb

private theorem zeroOrSucc_rankModel_iff {γ : Ordinal.{u}} {x : RankModel γ} :
    (x.val = ∅ ∨ ∃ z : RankModel γ, z.val ∈ x.val ∧ x.val = z.val ∪ {z.val}) ↔
      (x.val = ∅ ∨ ∃ z ∈ x.val, x.val = z ∪ {z}) := by
  constructor
  · rintro (h | ⟨z, hz, heq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z.val, hz, heq⟩
  · rintro (h | ⟨z, hz, heq⟩)
    · exact Or.inl h
    · have hzV : z ∈ ZFSet.vonNeumann γ :=
        (ZFSet.isTransitive_vonNeumann γ).subset_of_mem x.property hz
      exact Or.inr ⟨⟨z, hzV⟩, hz, heq⟩

private theorem elemZeroOrSucc_rankModel_iff {γ : Ordinal.{u}} {x : RankModel γ} :
    (∀ u : RankModel γ, u.val ∈ x.val →
        (u.val = ∅ ∨ ∃ z : RankModel γ, z.val ∈ u.val ∧ u.val = z.val ∪ {z.val})) ↔
      (∀ u ∈ x.val, u = ∅ ∨ ∃ z ∈ u, u = z ∪ {z}) := by
  constructor
  · intro h u hu
    have huV : u ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem x.property hu
    rcases h ⟨u, huV⟩ hu with h0 | ⟨z, hz, heq⟩
    · exact Or.inl h0
    · exact Or.inr ⟨z.val, hz, heq⟩
  · intro h u hu
    rcases h u.val hu with h0 | ⟨z, hz, heq⟩
    · exact Or.inl h0
    · have hzV : z ∈ ZFSet.vonNeumann γ :=
        (ZFSet.isTransitive_vonNeumann γ).subset_of_mem u.property hz
      exact Or.inr ⟨⟨z, hzV⟩, hz, heq⟩

/-- A ZF set satisfies the finite-ordinal conditions exactly when it is a
von Neumann natural. -/
private theorem isFiniteOrdinalSet_iff {x : ZFSet.{u}} :
    IsFiniteOrdinalSet x ↔ ∃ m : ℕ, x = vnNat.{u} m := by
  constructor
  · intro hx
    revert hx
    refine ZFSet.inductionOn x ?_
    intro x ih hx
    rcases hx with ⟨hT, hC, hZS, hElem⟩
    rcases hZS with hxempty | ⟨z, hz, hxeq⟩
    · exact ⟨0, by rw [hxempty, vnNat_zero]⟩
    · have hzT : ∀ a ∈ z, ∀ b ∈ a, b ∈ z := by
        intro a ha b hb
        have hax : a ∈ x := by rw [hxeq]; simp [ha]
        have hbx : b ∈ x := hT a hax b hb
        have hbzx : b ∈ z ∪ {z} := by rwa [← hxeq]
        simp only [ZFSet.mem_union, ZFSet.mem_singleton] at hbzx
        rcases hbzx with hbz | hbz
        · exact hbz
        · exfalso
          have hza : z ∈ a := by rwa [hbz] at hb
          exact (ZFSet.rank_lt_of_mem ha).asymm (ZFSet.rank_lt_of_mem hza)
      have hzC : ∀ a ∈ z, ∀ b ∈ z, a ∈ b ∨ a = b ∨ b ∈ a := by
        intro a ha b hb
        have hax : a ∈ x := by rw [hxeq]; simp [ha]
        have hbx : b ∈ x := by rw [hxeq]; simp [hb]
        exact hC a hax b hbx
      have hzfin : IsFiniteOrdinalSet z :=
        ⟨hzT, hzC, hElem z hz, fun u hu => hElem u (by rw [hxeq]; simp [hu])⟩
      rcases ih z hz hzfin with ⟨m, hm⟩
      exact ⟨m + 1, by rw [hxeq, hm, ← vnNat_succ]⟩
  · rintro ⟨m, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb
      rcases mem_vnNat_iff.mp ha with ⟨i, hi, rfl⟩
      rcases mem_vnNat_iff.mp hb with ⟨j, hj, rfl⟩
      exact mem_vnNat_iff.mpr ⟨j, lt_trans hj hi, rfl⟩
    · intro a ha b hb
      rcases mem_vnNat_iff.mp ha with ⟨i, hi, rfl⟩
      rcases mem_vnNat_iff.mp hb with ⟨j, hj, rfl⟩
      rcases lt_trichotomy i j with hij | hij | hij
      · exact Or.inl (mem_vnNat_iff.mpr ⟨i, hij, rfl⟩)
      · exact Or.inr (Or.inl (by rw [hij]))
      · exact Or.inr (Or.inr (mem_vnNat_iff.mpr ⟨j, hij, rfl⟩))
    · rcases m with _ | m
      · exact Or.inl vnNat_zero
      · exact Or.inr ⟨vnNat m, mem_vnNat_iff.mpr ⟨m, Nat.lt_succ_self m, rfl⟩, vnNat_succ m⟩
    · intro u hu
      rcases mem_vnNat_iff.mp hu with ⟨j, hj, rfl⟩
      rcases j with _ | j
      · exact Or.inl vnNat_zero
      · exact Or.inr ⟨vnNat j, mem_vnNat_iff.mpr ⟨j, Nat.lt_succ_self j, rfl⟩, vnNat_succ j⟩

private theorem eval_isFiniteOrdAt_any {γ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {h : WellScoped d (isFiniteOrdAt v) = true}
    (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (isFiniteOrdAt v) h A env ↔
      (∀ a ∈ (EvalVar v hv A env).val, ∀ b ∈ a, b ∈ (EvalVar v hv A env).val) ∧
      (∀ a ∈ (EvalVar v hv A env).val, ∀ b ∈ (EvalVar v hv A env).val,
        a ∈ b ∨ a = b ∨ b ∈ a) ∧
      ((EvalVar v hv A env).val = ∅ ∨
        ∃ z ∈ (EvalVar v hv A env).val, (EvalVar v hv A env).val = z ∪ {z}) ∧
      (∀ u ∈ (EvalVar v hv A env).val, u = ∅ ∨ ∃ z ∈ u, u = z ∪ {z}) := by
  have he : (isFiniteOrdAt_wellScoped hv : WellScoped d (isFiniteOrdAt v) = true) = h :=
    Subsingleton.elim _ _
  rw [← he]
  unfold isFiniteOrdAt
  simp only [Eval]
  rw [eval_isTransitiveAt_any (hv := hv) (A := A) (env := env)]
  rw [eval_isEpsConnexAt_any (hv := hv) (A := A) (env := env)]
  rw [eval_isZeroOrSuccAt_any (hv := hv) (A := A) (env := env)]
  rw [eval_allElemZeroOrSucc_any (hv := hv) (A := A) (env := env)]
  constructor
  · rintro ⟨hT, hC, hZ, hE⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (trans_rankModel_iff (x := EvalVar v hv A env)).mp hT
    · exact (connex_rankModel_iff (x := EvalVar v hv A env)).mp hC
    · exact (zeroOrSucc_rankModel_iff (x := EvalVar v hv A env)).mp hZ
    · exact (elemZeroOrSucc_rankModel_iff (x := EvalVar v hv A env)).mp hE
  · rintro ⟨hT, hC, hZ, hE⟩
    exact ⟨(trans_rankModel_iff (x := EvalVar v hv A env)).mpr hT,
      (connex_rankModel_iff (x := EvalVar v hv A env)).mpr hC,
      (zeroOrSucc_rankModel_iff (x := EvalVar v hv A env)).mpr hZ,
      (elemZeroOrSucc_rankModel_iff (x := EvalVar v hv A env)).mpr hE⟩

/-- In every rank model `V_γ` (with no assumption on `γ`), the finite-ordinal
predicate holds of an element exactly when that element is a von Neumann
natural. -/
theorem eval_isFiniteOrdAt_rankMem_iff {γ : Ordinal.{u}} {d : ℕ} {v : Var}
    (hv : WellScopedVar d v = true) (A : RankModel γ) (env : Fin d → RankModel γ) :
    Eval rankMem (isFiniteOrdAt v) (isFiniteOrdAt_wellScoped hv) A env ↔
      ∃ m : ℕ, (EvalVar v hv A env).val = vnNat.{u} m := by
  rw [eval_isFiniteOrdAt_any (hv := hv) (h := isFiniteOrdAt_wellScoped hv) (A := A) (env := env)]
  exact isFiniteOrdinalSet_iff

/-! ### Regressions for the infinite ordinals -/

/-- In `V_{ω+1}`, the predicate rejects the infinite ordinal `ω`. -/
theorem vOmegaSucc_isFiniteOrdAt_omega_false :
    ¬ Eval rankMem (isFiniteOrdAt .x)
      (isFiniteOrdAt_wellScoped (d := 0) (v := .x) (by decide))
      (⟨Ordinal.omega0.{0}.toZFSet, by
        show Ordinal.omega0.{0}.toZFSet ∈ ZFSet.vonNeumann (Ordinal.omega0.{0} + 1)
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact lt_add_one _⟩ : RankModel (Ordinal.omega0.{0} + 1))
      Fin.elim0 := by
  intro h
  let A : RankModel (Ordinal.omega0.{0} + 1) :=
    ⟨Ordinal.omega0.{0}.toZFSet, by
      show Ordinal.omega0.{0}.toZFSet ∈ ZFSet.vonNeumann (Ordinal.omega0.{0} + 1)
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact lt_add_one _⟩
  have h' : Eval rankMem (isFiniteOrdAt .x)
      (isFiniteOrdAt_wellScoped (d := 0) (v := .x) (by decide)) A Fin.elim0 := h
  rw [eval_isFiniteOrdAt_rankMem_iff (d := 0) (v := .x) (by decide) A Fin.elim0] at h'
  rcases h' with ⟨m, hm⟩
  have hrank := congrArg ZFSet.rank hm
  simp only [EvalVar, A] at hrank
  rw [Ordinal.rank_toZFSet, rank_vnNat] at hrank
  exact (ne_of_lt (Ordinal.natCast_lt_omega0 m)) hrank.symm

/-- In `V_{ω+2}`, the predicate rejects the successor ordinal `ω + 1`: its
element `ω` is neither zero nor a successor. -/
theorem vOmegaSuccSucc_isFiniteOrdAt_omegaSucc_false :
    ¬ Eval rankMem (isFiniteOrdAt .x)
      (isFiniteOrdAt_wellScoped (d := 0) (v := .x) (by decide))
      (⟨(Ordinal.omega0.{0} + 1).toZFSet, by
        show (Ordinal.omega0.{0} + 1).toZFSet ∈
          ZFSet.vonNeumann ((Ordinal.omega0.{0} + 1) + 1)
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact lt_add_one _⟩ : RankModel ((Ordinal.omega0.{0} + 1) + 1))
      Fin.elim0 := by
  intro h
  let A : RankModel ((Ordinal.omega0.{0} + 1) + 1) :=
    ⟨(Ordinal.omega0.{0} + 1).toZFSet, by
      show (Ordinal.omega0.{0} + 1).toZFSet ∈
        ZFSet.vonNeumann ((Ordinal.omega0.{0} + 1) + 1)
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact lt_add_one _⟩
  have h' : Eval rankMem (isFiniteOrdAt .x)
      (isFiniteOrdAt_wellScoped (d := 0) (v := .x) (by decide)) A Fin.elim0 := h
  rw [eval_isFiniteOrdAt_rankMem_iff (d := 0) (v := .x) (by decide) A Fin.elim0] at h'
  rcases h' with ⟨m, hm⟩
  have hrank := congrArg ZFSet.rank hm
  simp only [EvalVar, A] at hrank
  rw [Ordinal.rank_toZFSet, rank_vnNat] at hrank
  exact (ne_of_lt ((Ordinal.natCast_lt_omega0 m).trans (lt_add_one _))) hrank.symm

/-! ## The bounded-evaluator bridge -/

private theorem evalnCodeNat_pair_succ_iff (c : Nat.Partrec.Code) (k n z : ℕ) :
    evalnCodeNat c (Nat.pair k n) = Nat.succ z ↔
      Nat.Partrec.Code.evaln k c n = some z := by
  cases h : Nat.Partrec.Code.evaln k c n with
  | none => simp [evalnCodeNat, Nat.unpair_pair, h]
  | some w => simp [evalnCodeNat, Nat.unpair_pair, h]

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

/-- Object-language relation for uniform representability of a total computable
function: `out` is a finite ordinal and there are a finite ordinal step bound
`k` and a pair code `p = Nat.pair k inp` such that the bounded evaluator with
relation `Revaln` maps `p` to the successor `out + 1` of `out`. -/
def partrecRel (Revaln : RelBuilder) (inp out : Var) : Formula :=
  .q (.c (isFiniteOrdAt (.b .z))
    (.q (.c (natPairAt (.b (.s .z)) (liftVar (liftVar inp)) (.b .z))
      (.q (.c
        (.c (.m (liftVar (liftVar (liftVar out))) (.b .z))
          (succAt (liftVar (liftVar (liftVar out))) (.b .z)))
        (Revaln (.b (.s .z)) (.b .z)))))))

/-- `partrecRel` is uniformly well-scoped whenever `Revaln` is. -/
theorem partrecRel_relWellScoped {Revaln : RelBuilder} (hws : RelWellScoped Revaln) :
    RelWellScoped (partrecRel Revaln) := by
  intro d inp out hi ho
  unfold partrecRel
  apply q_ws
  apply c_ws
  · exact isFiniteOrdAt_wellScoped (by simp [WellScopedVar, Index.toNat])
  · apply q_ws
    apply c_ws
    · exact natPairAt_relWellScoped2 (d := d + 2)
        (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped hi))
        (by simp [WellScopedVar, Index.toNat])
    · apply q_ws
      apply c_ws
      · apply c_ws
        · exact m_ws (d := d + 3)
            (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
            (by simp [WellScopedVar, Index.toNat])
        · exact succAt_wellScoped (d := d + 3)
            (liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
            (by simp [WellScopedVar, Index.toNat])
      · exact hws (d := d + 3)
          (by simp [WellScopedVar, Index.toNat])
          (by simp [WellScopedVar, Index.toNat])

/-- `partrecRel` represents every total function whose code is represented by
`Revaln` through the totalized bounded evaluator `evalnCodeNat`. -/
theorem partrecRel_represents
    {Revaln : RelBuilder} {hws : RelWellScoped Revaln}
    {c : Nat.Partrec.Code}
    (hrep : RelRepresents.{u} Revaln hws (evalnCodeNat c))
    {f : ℕ → ℕ} (hc : c.eval = ↑f) :
    RelRepresents.{u} (partrecRel Revaln) (partrecRel_relWellScoped hws) f := by
  intro γ hγ d i o hi ho A env n hin
  unfold partrecRel
  simp only [Eval]
  constructor
  · rintro ⟨k, hkord, p, hpair, y1, hinner⟩
    rcases hinner with ⟨⟨hout, hsucc⟩, hrel⟩
    -- The step bound `k` is a natural number `m`.
    have hkord' : ∃ m : ℕ, k.val = vnNat.{u} m := by
      rw [eval_isFiniteOrdAt_rankMem_iff (d := d + 1) (v := .b .z)
        (by simp [WellScopedVar, Index.toNat]) A (pushEnv k env)] at hkord
      simpa only [evalVar_bound_zero'] using hkord
    rcases hkord' with ⟨m, hkm⟩
    -- The encoded input is `Nat.pair m n`.
    have hpair' : p.val = vnNat.{u} (Nat.pair m n) := by
      have hk2 : (EvalVar (.b (.s .z)) (d := d + 2) (by simp [WellScopedVar, Index.toNat])
          A (pushEnv p (pushEnv k env))).val = vnNat.{u} m := by
        rw [evalVar_bound_one]; exact hkm
      have hn2 : (EvalVar (liftVar (liftVar i)) (d := d + 2)
          (liftVar_wellScoped (liftVar_wellScoped hi))
          A (pushEnv p (pushEnv k env))).val = vnNat.{u} n := by
        rw [evalVar_liftVar_any' (hv := liftVar_wellScoped hi),
          evalVar_liftVar_any' (hv := hi)]
        exact hin
      have h := (eval_natPairAt_any (γ := γ) hγ (d := d + 2) (a := .b (.s .z))
        (b := liftVar (liftVar i)) (o := .b .z)
        (by simp [WellScopedVar, Index.toNat])
        (liftVar_wellScoped (liftVar_wellScoped hi))
        (by simp [WellScopedVar, Index.toNat])
        A (pushEnv p (pushEnv k env)) m n hk2 hn2).mp hpair
      simpa only [evalVar_bound_zero'] using h
    -- The output is a finite natural that lies below the successor returned by
    -- the bounded evaluator.
    have hout' : (EvalVar o ho A env).val ∈ y1.val := by
      rw [evalVar_liftVar_any' (hv := liftVar_wellScoped (liftVar_wellScoped ho)),
        evalVar_liftVar_any' (hv := liftVar_wellScoped ho),
        evalVar_liftVar_any' (hv := ho),
        evalVar_bound_zero'] at hout
      exact hout
    have hsucc' : y1.val = (EvalVar o ho A env).val ∪ {(EvalVar o ho A env).val} := by
      rw [eval_succAt_rankMem_iff_any (d := d + 3)
        (hi := liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
        (ho := by simp [WellScopedVar, Index.toNat])
        (A := A) (env := pushEnv y1 (pushEnv p (pushEnv k env)))] at hsucc
      rw [evalVar_liftVar_any' (hv := liftVar_wellScoped (liftVar_wellScoped ho)),
        evalVar_liftVar_any' (hv := liftVar_wellScoped ho),
        evalVar_liftVar_any' (hv := ho),
        evalVar_bound_zero'] at hsucc
      exact hsucc
    -- The bounded evaluator returns the successor of `out`.
    have hpi : WellScopedVar (d + 3) (.b (.s .z)) = true := by
      simp [WellScopedVar, Index.toNat]
    have hzi : WellScopedVar (d + 3) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    have hp_in : (EvalVar (.b (.s .z)) hpi A (pushEnv y1 (pushEnv p (pushEnv k env)))).val =
        vnNat.{u} (Nat.pair m n) := by
      rw [evalVar_bound_one]; exact hpair'
    have hrel' : (EvalVar (.b .z) hzi A (pushEnv y1 (pushEnv p (pushEnv k env)))).val =
        vnNat.{u} (evalnCodeNat c (Nat.pair m n)) := by
      have h := (hrep (γ := γ) hγ (d := d + 3) (i := .b (.s .z)) (o := .b .z)
        hpi hzi A (pushEnv y1 (pushEnv p (pushEnv k env))) (Nat.pair m n) hp_in).mp hrel
      simpa only [evalVar_bound_zero'] using h
    have hy1val : y1.val = vnNat.{u} (evalnCodeNat c (Nat.pair m n)) := by
      simpa only [evalVar_bound_zero'] using hrel'
    have hy_mem : (EvalVar o ho A env).val ∈ vnNat.{u} (evalnCodeNat c (Nat.pair m n)) := by
      rw [← hy1val]; exact hout'
    rcases mem_vnNat_iff.mp hy_mem with ⟨j, hjlt, hjval⟩
    have hq : evalnCodeNat c (Nat.pair m n) = j + 1 := by
      apply vnNat_injective
      rw [vnNat_succ, ← hy1val, hsucc', hjval]
    have hevaln : Nat.Partrec.Code.evaln m c n = some j := by
      rw [← evalnCodeNat_pair_succ_iff c m n j]
      exact hq
    have hjf : j = f n := by
      have hmem : j ∈ c.eval n := Nat.Partrec.Code.evaln_sound hevaln
      rw [hc] at hmem
      simpa using hmem
    rw [hjval, hjf]
  · intro hout
    -- Choose a step bound at which the code evaluates to `f n`.
    have hmem : f n ∈ c.eval n := by
      rw [hc]; simp
    rcases Nat.Partrec.Code.evaln_complete.mp hmem with ⟨k0, hk0⟩
    let k : RankModel γ := ⟨vnNat.{u} k0, vnNat_mem_vonNeumann_of_omega0_le hγ k0⟩
    let p : RankModel γ :=
      ⟨vnNat.{u} (Nat.pair k0 n), vnNat_mem_vonNeumann_of_omega0_le hγ (Nat.pair k0 n)⟩
    let y1 : RankModel γ :=
      ⟨vnNat.{u} (f n + 1), vnNat_mem_vonNeumann_of_omega0_le hγ (f n + 1)⟩
    have hpi : WellScopedVar (d + 3) (.b (.s .z)) = true := by
      simp [WellScopedVar, Index.toNat]
    have hzi : WellScopedVar (d + 3) (.b .z) = true := by
      simp [WellScopedVar, Index.toNat]
    refine ⟨k, ?_, p, ?_, y1, ?_⟩
    · rw [eval_isFiniteOrdAt_rankMem_iff (d := d + 1) (v := .b .z)
        (by simp [WellScopedVar, Index.toNat]) A (pushEnv k env)]
      refine ⟨k0, ?_⟩
      rw [evalVar_bound_zero']
    · rw [eval_natPairAt_any (γ := γ) hγ (d := d + 2) (a := .b (.s .z))
        (b := liftVar (liftVar i)) (o := .b .z)
        (ha := by simp [WellScopedVar, Index.toNat])
        (hb := liftVar_wellScoped (liftVar_wellScoped hi))
        (ho := by simp [WellScopedVar, Index.toNat])
        (A := A) (env := pushEnv p (pushEnv k env)) (m := k0) (n := n)]
      · rw [evalVar_bound_zero']
      · rw [evalVar_bound_one]
      · rw [evalVar_liftVar_any' (hv := liftVar_wellScoped hi),
          evalVar_liftVar_any' (hv := hi)]
        exact hin
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [evalVar_liftVar_any' (hv := liftVar_wellScoped (liftVar_wellScoped ho)),
          evalVar_liftVar_any' (hv := liftVar_wellScoped ho),
          evalVar_liftVar_any' (hv := ho),
          evalVar_bound_zero']
        change (EvalVar o ho A env).val ∈ y1.val
        rw [hout]
        exact mem_vnNat_iff.mpr ⟨f n, Nat.lt_succ_self (f n), rfl⟩
      · rw [eval_succAt_rankMem_iff_any (d := d + 3)
          (hi := liftVar_wellScoped (liftVar_wellScoped (liftVar_wellScoped ho)))
          (ho := by simp [WellScopedVar, Index.toNat])
          (A := A) (env := pushEnv y1 (pushEnv p (pushEnv k env)))]
        rw [evalVar_liftVar_any' (hv := liftVar_wellScoped (liftVar_wellScoped ho)),
          evalVar_liftVar_any' (hv := liftVar_wellScoped ho),
          evalVar_liftVar_any' (hv := ho),
          evalVar_bound_zero']
        dsimp only [y1]
        rw [vnNat_succ, hout]
      · have hp_in : (EvalVar (.b (.s .z)) hpi A (pushEnv y1 (pushEnv p (pushEnv k env)))).val =
            vnNat.{u} (Nat.pair k0 n) := by
          rw [evalVar_bound_one]
        rw [hrep (γ := γ) hγ (d := d + 3) (i := .b (.s .z)) (o := .b .z)
          hpi hzi A (pushEnv y1 (pushEnv p (pushEnv k env))) (Nat.pair k0 n) hp_in]
        rw [evalVar_bound_zero']
        have hk0' : evalnCodeNat c (Nat.pair k0 n) = f n + 1 := by
          rw [evalnCodeNat_pair_succ_iff c k0 n (f n)]
          exact hk0
        rw [hk0']

/-! ## Uniform computable representability -/

/-- Every total computable function `ℕ → ℕ` is uniformly representable by a
relation builder. -/
theorem computable_representable (f : ℕ → ℕ) (hf : Computable f) :
    ∃ R : RelBuilder, ∃ hws : RelWellScoped R, RelRepresents.{u} R hws f := by
  have hpart : Nat.Partrec (f : ℕ →. ℕ) := Partrec.nat_iff.mp (Computable.partrec hf)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hpart
  have hprim : Nat.Primrec (evalnCodeNat c) := evalnCodeNat_primrec c
  obtain ⟨R, hws, hrep⟩ := primrec_representable.{u} (evalnCodeNat c) hprim
  exact ⟨partrecRel R, partrecRel_relWellScoped hws,
    partrecRel_represents (hws := hws) hrep hc⟩

/-! ## Concrete `V_ω` regressions -/

private theorem code_succ_eval : Nat.Partrec.Code.succ.eval = ↑(fun n : ℕ => n + 1) := by
  funext n
  rfl

private theorem code_id_eval : Nat.Partrec.Code.id.eval = ↑(fun n : ℕ => n) := by
  funext n
  simp

/-- In `V_ω`, `partrecRel` accepts the concrete computable function
`Code.succ` at input `5` and output `6`. -/
theorem vOmega_partrecRel_codeSucc_true :
    ∃ (R : RelBuilder) (hws : RelWellScoped R),
      RelRepresents.{0} R hws (evalnCodeNat Nat.Partrec.Code.succ) ∧
      Eval rankMem (partrecRel R (.b .z) .x)
        (partrecRel_relWellScoped hws (d := 1) (by decide) (by decide))
        (⟨vnNat.{0} 6, vnNat_mem_vonNeumann_of_omega0_le le_rfl 6⟩ :
          RankModel (Ordinal.omega0.{0}))
        (pushEnv
          (⟨vnNat.{0} 5, vnNat_mem_vonNeumann_of_omega0_le le_rfl 5⟩ :
            RankModel (Ordinal.omega0.{0}))
          Fin.elim0) := by
  obtain ⟨R, hws, hrep⟩ :=
    primrec_representable.{0} (evalnCodeNat Nat.Partrec.Code.succ)
      (evalnCodeNat_primrec Nat.Partrec.Code.succ)
  refine ⟨R, hws, hrep, ?_⟩
  let A : RankModel (Ordinal.omega0.{0}) :=
    ⟨vnNat.{0} 6, vnNat_mem_vonNeumann_of_omega0_le le_rfl 6⟩
  let e : Fin 1 → RankModel (Ordinal.omega0.{0}) :=
    pushEnv
      ⟨vnNat.{0} 5, vnNat_mem_vonNeumann_of_omega0_le le_rfl 5⟩ Fin.elim0
  have hrepr : RelRepresents.{0} (partrecRel R) (partrecRel_relWellScoped hws)
      (fun n : ℕ => n + 1) :=
    partrecRel_represents.{0} (hws := hws) hrep code_succ_eval
  have h' := (hrepr (γ := Ordinal.omega0.{0}) le_rfl (d := 1) (i := .b .z) (o := .x)
    (by decide) (by decide) A e 5 rfl).mpr (by rfl)
  exact h'

/-- With the input and output variables aliased to the same variable `.x`,
`partrecRel` for `Code.id` accepts the fixed point `5` in `V_ω`. -/
theorem vOmega_partrecRel_alias_true :
    ∃ (R : RelBuilder) (hws : RelWellScoped R),
      RelRepresents.{0} R hws (evalnCodeNat Nat.Partrec.Code.id) ∧
      Eval rankMem (partrecRel R .x .x)
        (partrecRel_relWellScoped hws (d := 0) (i := .x) (o := .x)
          (by decide) (by decide))
        (⟨vnNat.{0} 5, vnNat_mem_vonNeumann_of_omega0_le le_rfl 5⟩ :
          RankModel (Ordinal.omega0.{0}))
        Fin.elim0 := by
  obtain ⟨R, hws, hrep⟩ :=
    primrec_representable.{0} (evalnCodeNat Nat.Partrec.Code.id)
      (evalnCodeNat_primrec Nat.Partrec.Code.id)
  refine ⟨R, hws, hrep, ?_⟩
  let A : RankModel (Ordinal.omega0.{0}) :=
    ⟨vnNat.{0} 5, vnNat_mem_vonNeumann_of_omega0_le le_rfl 5⟩
  let e : Fin 0 → RankModel (Ordinal.omega0.{0}) := Fin.elim0
  have hrepr : RelRepresents.{0} (partrecRel R) (partrecRel_relWellScoped hws)
      (fun n : ℕ => n) :=
    partrecRel_represents.{0} (hws := hws) hrep code_id_eval
  have h' := (hrepr (γ := Ordinal.omega0.{0}) le_rfl (d := 0) (i := .x) (o := .x)
    (by decide) (by decide) A e 5 rfl).mpr (by rfl)
  exact h'

/-- With the input and output variables aliased to `.x`, `partrecRel` for
`Code.succ` rejects the non-fixed point `5` in `V_ω`: it would require
`5 = 5 + 1`. -/
theorem vOmega_partrecRel_alias_false :
    ∃ (R : RelBuilder) (hws : RelWellScoped R),
      RelRepresents.{0} R hws (evalnCodeNat Nat.Partrec.Code.succ) ∧
      ¬ Eval rankMem (partrecRel R .x .x)
        (partrecRel_relWellScoped hws (d := 0) (i := .x) (o := .x)
          (by decide) (by decide))
        (⟨vnNat.{0} 5, vnNat_mem_vonNeumann_of_omega0_le le_rfl 5⟩ :
          RankModel (Ordinal.omega0.{0}))
        Fin.elim0 := by
  obtain ⟨R, hws, hrep⟩ :=
    primrec_representable.{0} (evalnCodeNat Nat.Partrec.Code.succ)
      (evalnCodeNat_primrec Nat.Partrec.Code.succ)
  refine ⟨R, hws, hrep, ?_⟩
  let A : RankModel (Ordinal.omega0.{0}) :=
    ⟨vnNat.{0} 5, vnNat_mem_vonNeumann_of_omega0_le le_rfl 5⟩
  let e : Fin 0 → RankModel (Ordinal.omega0.{0}) := Fin.elim0
  intro h
  have h' : Eval rankMem (partrecRel R .x .x)
      (partrecRel_relWellScoped hws (d := 0) (i := .x) (o := .x)
        (by decide) (by decide)) A e := h
  have hrepr : RelRepresents.{0} (partrecRel R) (partrecRel_relWellScoped hws)
      (fun n : ℕ => n + 1) :=
    partrecRel_represents.{0} (hws := hws) hrep code_succ_eval
  have h'' := (hrepr (γ := Ordinal.omega0.{0}) le_rfl (d := 0) (i := .x) (o := .x)
    (by decide) (by decide) A e 5 rfl).mp h'
  have h5 : (5 : ℕ) = 5 + 1 := vnNat_injective (by simpa only [A, EvalVar] using h'')
  omega

/-! ## Axiom audit -/

#print axioms isTransitiveAt
#print axioms isEpsConnexAt
#print axioms isZeroOrSuccAt
#print axioms isFiniteOrdAt
#print axioms isFiniteOrdAt_wellScoped
#print axioms eval_isFiniteOrdAt_rankMem_iff
#print axioms vOmegaSucc_isFiniteOrdAt_omega_false
#print axioms vOmegaSuccSucc_isFiniteOrdAt_omegaSucc_false
#print axioms evalnCodeNat
#print axioms evalnCodeNat_primrec
#print axioms partrecRel
#print axioms partrecRel_relWellScoped
#print axioms partrecRel_represents
#print axioms computable_representable
#print axioms vOmega_partrecRel_codeSucc_true
#print axioms vOmega_partrecRel_alias_true
#print axioms vOmega_partrecRel_alias_false

end Kether
