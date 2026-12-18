/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.FormulaBuilders

/-!
# Kuratowski ordered pairs

This file develops Kuratowski ordered pairs `⟨a,b⟩ = {{a},{a,b}}` at the level of
`ZFSet`, their object-language translation, rank closure inside `V_ω`, and the
model bridge for `kpairAt`.  Endpoints are allowed to coincide.
-/

@[expose] public section

namespace Kether

universe u

/-- A set whose only element is `a`. -/
def IsSingleton (s a : ZFSet.{u}) : Prop :=
  ∀ t : ZFSet.{u}, t ∈ s ↔ t = a

/-- A set whose elements are exactly `a` and `b` (possibly equal). -/
def IsPairSet (s a b : ZFSet.{u}) : Prop :=
  ∀ t : ZFSet.{u}, t ∈ s ↔ t = a ∨ t = b

/-- `p` is the Kuratowski ordered pair `⟨a,b⟩ = {{a},{a,b}}`. -/
def IsKuratowskiPair (p a b : ZFSet.{u}) : Prop :=
  ∃ s t : ZFSet.{u},
    IsSingleton s a ∧
    IsPairSet t a b ∧
    IsPairSet p s t

/-- Object-language singleton constructor `s = {a}`. -/
def singletonAt (s a : Var) : Formula :=
  allF
    (iffF
      (.m (.b .z) (liftVar s))
      (.e (.b .z) (liftVar a)))

/-- Object-language unordered-pair constructor `s = {a,b}` (endpoints may coincide). -/
def pairSetAt (s a b : Var) : Formula :=
  allF
    (iffF
      (.m (.b .z) (liftVar s))
      (orF
        (.e (.b .z) (liftVar a))
        (.e (.b .z) (liftVar b))))

/-- Object-language Kuratowski ordered pair `p = {{a},{a,b}}`; all outer
parameters are lifted twice, with inner indices `0 = t`, `1 = s`. -/
def kpairAt (p a b : Var) : Formula :=
  let p₂ := liftVar (liftVar p)
  let a₂ := liftVar (liftVar a)
  let b₂ := liftVar (liftVar b)
  .q (.q
    (.c (singletonAt (.b (.s .z)) a₂)
      (.c (pairSetAt (.b .z) a₂ b₂)
        (pairSetAt p₂ (.b (.s .z)) (.b .z)))))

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

private theorem var_one_wellScoped (d : ℕ) :
    WellScopedVar (d + 2) (.b (.s .z)) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem q_wellScoped {d : ℕ} {φ : Formula}
    (h : WellScoped (d + 1) φ = true) : WellScoped d (.q φ) = true := by
  simpa only [WellScoped] using h

private theorem c_wellScoped {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true) :
    WellScoped d (.c φ ψ) = true := by
  simp [WellScoped, hφ, hψ]

private theorem singletonAt_wellScoped_aux {d : ℕ} {s a : Var}
    (hs : WellScopedVar d s = true) (ha : WellScopedVar d a = true) :
    WellScoped d (singletonAt s a) = true := by
  simp only [singletonAt]
  apply allF_wellScoped
  apply iffF_wellScoped
  · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hs)
  · exact atom_e_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped ha)

private theorem pairSetAt_wellScoped_aux {d : ℕ} {s a b : Var}
    (hs : WellScopedVar d s = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (pairSetAt s a b) = true := by
  simp only [pairSetAt]
  apply allF_wellScoped
  apply iffF_wellScoped
  · exact atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hs)
  · apply orF_wellScoped
    · exact atom_e_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped ha)
    · exact atom_e_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hb)

/-- Every singleton predicate has a unique underlying set. -/
theorem isSingleton_iff
    {s a : ZFSet.{u}} :
    IsSingleton s a ↔ s = ({a} : ZFSet.{u}) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro t
    simpa only [ZFSet.mem_singleton] using h t
  · intro h t
    rw [h, ZFSet.mem_singleton]

/-- Every pair-set predicate is the ordinary unordered pair, including `a = b`. -/
theorem isPairSet_iff
    {s a b : ZFSet.{u}} :
    IsPairSet s a b ↔ s = ({a, b} : ZFSet.{u}) := by
  constructor
  · intro h
    apply ZFSet.ext
    intro t
    simpa only [ZFSet.mem_pair] using h t
  · intro h t
    rw [h, ZFSet.mem_pair]

/-- The predicate `IsKuratowskiPair` is exactly equality with `ZFSet.pair`. -/
theorem isKuratowskiPair_iff
    {p a b : ZFSet.{u}} :
    IsKuratowskiPair p a b ↔ p = ZFSet.pair a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    rw [isSingleton_iff] at hs
    rw [isPairSet_iff] at ht hp
    rw [hp, hs, ht, ZFSet.pair]
  · intro h
    refine ⟨{a}, {a, b}, ?_, ?_, ?_⟩
    · rw [isSingleton_iff]
    · rw [isPairSet_iff]
    · rw [isPairSet_iff, h, ZFSet.pair]

/-- Ordered-pair injection, including the degenerate case `a = b`. -/
theorem isKuratowskiPair_inj
    {p a b a' b' : ZFSet.{u}} :
    IsKuratowskiPair p a b →
    IsKuratowskiPair p a' b' →
    a = a' ∧ b = b' := by
  intro h₁ h₂
  rw [isKuratowskiPair_iff] at h₁ h₂
  exact ZFSet.pair_inj.mp (h₁.symm.trans h₂)

private theorem succ_lt_omega0 {o : Ordinal.{u}} (ho : o < Ordinal.omega0.{u}) :
    Order.succ o < Ordinal.omega0.{u} := by
  rcases Ordinal.lt_omega0.mp ho with ⟨n, rfl⟩
  rw [Order.succ_eq_add_one, ← Nat.cast_add_one]
  exact Ordinal.natCast_lt_omega0 (n + 1)

/-- Finite rank is closed under inserting one element. -/
theorem rank_insert_lt_omega0
    {x s : ZFSet.{u}}
    (hx : ZFSet.rank x < Ordinal.omega0.{u})
    (hs : ZFSet.rank s < Ordinal.omega0.{u}) :
    ZFSet.rank (insert x s) < Ordinal.omega0.{u} := by
  rw [ZFSet.rank_insert]
  exact max_lt (succ_lt_omega0 hx) hs

private theorem rank_kpair_lt_omega0_aux
    {a b : ZFSet.{u}}
    (ha : ZFSet.rank a < Ordinal.omega0.{u})
    (hb : ZFSet.rank b < Ordinal.omega0.{u}) :
    ZFSet.rank (ZFSet.pair a b) < Ordinal.omega0.{u} := by
  simp only [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton]
  exact max_lt (succ_lt_omega0 (succ_lt_omega0 ha))
    (succ_lt_omega0 (max_lt (succ_lt_omega0 ha) (succ_lt_omega0 hb)))

/-- The rank of the Kuratowski pair `⟨a,b⟩` is finite whenever `a` and `b` have
finite rank.  (This is not the ordinary pair `{a,b}`.) -/
theorem rank_pair_lt_omega0
    {a b : ZFSet.{u}}
    (ha : ZFSet.rank a < Ordinal.omega0.{u})
    (hb : ZFSet.rank b < Ordinal.omega0.{u}) :
    ZFSet.rank (ZFSet.pair a b) <
      Ordinal.omega0.{u} :=
  rank_kpair_lt_omega0_aux ha hb

/-- A Kuratowski pair of finite-rank sets belongs to every `V_γ`, `ω ≤ γ`. -/
theorem pair_mem_vonNeumann_of_lt_omega0
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    {a b : ZFSet.{u}}
    (ha : ZFSet.rank a < Ordinal.omega0.{u})
    (hb : ZFSet.rank b < Ordinal.omega0.{u}) :
    ZFSet.pair a b ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann]
  exact (rank_pair_lt_omega0 ha hb).trans_le hγ

/-- Kuratowski pairs of von Neumann naturals belong to every `V_γ`, `ω ≤ γ`. -/
theorem pair_vnNat_mem_vonNeumann
    {γ : Ordinal.{u}}
    (hγ : Ordinal.omega0 ≤ γ)
    (i j : ℕ) :
    ZFSet.pair (vnNat.{u} i) (vnNat.{u} j) ∈
      ZFSet.vonNeumann γ :=
  pair_mem_vonNeumann_of_lt_omega0 hγ
    (by rw [rank_vnNat]; exact Ordinal.natCast_lt_omega0 i)
    (by rw [rank_vnNat]; exact Ordinal.natCast_lt_omega0 j)

/-- The object-language singleton constructor is well-scoped at arbitrary depth. -/
theorem singletonAt_wellScoped {d : ℕ} {s a : Var}
    (hs : WellScopedVar d s = true) (ha : WellScopedVar d a = true) :
    WellScoped d (singletonAt s a) = true :=
  singletonAt_wellScoped_aux hs ha

/-- The object-language unordered-pair constructor is well-scoped at arbitrary
depth, with no endpoint-inequality requirement. -/
theorem pairSetAt_wellScoped {d : ℕ} {s a b : Var}
    (hs : WellScopedVar d s = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (pairSetAt s a b) = true :=
  pairSetAt_wellScoped_aux hs ha hb

/-- The object-language Kuratowski pair constructor is well-scoped at arbitrary depth. -/
theorem kpairAt_wellScoped {d : ℕ} {p a b : Var}
    (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) :
    WellScoped d (kpairAt p a b) = true := by
  simp only [kpairAt]
  apply q_wellScoped
  apply q_wellScoped
  apply c_wellScoped
  · apply singletonAt_wellScoped_aux
    · exact var_one_wellScoped d
    · exact liftVar_wellScoped (liftVar_wellScoped ha)
  · apply c_wellScoped
    · apply pairSetAt_wellScoped_aux
      · exact var_zero_wellScoped (d + 1)
      · exact liftVar_wellScoped (liftVar_wellScoped ha)
      · exact liftVar_wellScoped (liftVar_wellScoped hb)
    · apply pairSetAt_wellScoped_aux
      · exact liftVar_wellScoped (liftVar_wellScoped hp)
      · exact var_one_wellScoped d
      · exact var_zero_wellScoped (d + 1)

private theorem evalVar_bound_zero {M : Type u} {d : ℕ} (x y : M) (env : Fin d → M)
    {hv : WellScopedVar (d + 1) (.b .z) = true} :
    EvalVar (.b .z) hv x (pushEnv y env) = y := by
  simp only [EvalVar]
  change pushEnv y env (0 : Fin (d + 1)) = y
  rw [pushEnv_zero]

private theorem evalVar_bound_one {M : Type u} {d : ℕ} (x z₂ z₁ : M)
    (env : Fin d → M)
    {hv : WellScopedVar (d + 2) (.b (.s .z)) = true} :
    EvalVar (.b (.s .z)) hv x (pushEnv z₂ (pushEnv z₁ env)) = z₁ := by
  simp only [EvalVar, Index.toNat]
  change pushEnv z₂ (pushEnv z₁ env) (1 : Fin (d + 2)) = z₁
  rw [show pushEnv z₂ (pushEnv z₁ env) (1 : Fin (d + 2)) =
      (pushEnv z₁ env) 0 from by
    simpa using pushEnv_succ z₂ (pushEnv z₁ env) (0 : Fin (d + 1))]
  rw [pushEnv_zero]

/-- Generic semantics of the singleton constructor over an arbitrary binary
relation. -/
theorem eval_singletonAt_iff
    {M : Type u} (E : M → M → Prop) {d : ℕ}
    {s a : Var} (hs : WellScopedVar d s = true) (ha : WellScopedVar d a = true)
    (x : M) (env : Fin d → M) :
    Eval E (singletonAt s a) (singletonAt_wellScoped hs ha) x env ↔
      ∀ t : M, E t (EvalVar s hs x env) ↔ t = EvalVar a ha x env := by
  classical
  let hM : WellScoped (d + 1) (.m (.b .z) (liftVar s)) = true :=
    atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hs)
  let hE : WellScoped (d + 1) (.e (.b .z) (liftVar a)) = true :=
    atom_e_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped ha)
  let hbody : WellScoped (d + 1)
      (iffF (.m (.b .z) (liftVar s)) (.e (.b .z) (liftVar a))) = true :=
    iffF_wellScoped hM hE
  change Eval E
    (allF
      (iffF
        (.m (.b .z) (liftVar s))
        (.e (.b .z) (liftVar a))))
    (allF_wellScoped hbody)
    x env ↔
    ∀ t : M, E t (EvalVar s hs x env) ↔ t = EvalVar a ha x env
  rw [eval_allF_iff (hφ := hbody)]
  apply forall_congr'
  intro t
  rw [eval_iffF_iff (hφ := hM) (hψ := hE)]
  have hz : EvalVar (.b .z) (d := d + 1) (var_zero_wellScoped d) x
      (pushEnv t env) = t :=
    evalVar_bound_zero (M := M) (d := d) (x := x) (y := t) (env := env)
      (hv := var_zero_wellScoped d)
  simp only [Eval, hz, evalVar_liftVar hs x t env, evalVar_liftVar ha x t env]

/-- Generic semantics of the unordered-pair constructor over an arbitrary binary
relation. -/
theorem eval_pairSetAt_iff
    {M : Type u} (E : M → M → Prop) {d : ℕ}
    {s a b : Var} (hs : WellScopedVar d s = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) (x : M) (env : Fin d → M) :
    Eval E (pairSetAt s a b) (pairSetAt_wellScoped hs ha hb) x env ↔
      ∀ t : M,
        E t (EvalVar s hs x env) ↔
          t = EvalVar a ha x env ∨ t = EvalVar b hb x env := by
  classical
  let hM : WellScoped (d + 1) (.m (.b .z) (liftVar s)) = true :=
    atom_m_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hs)
  let hA : WellScoped (d + 1) (.e (.b .z) (liftVar a)) = true :=
    atom_e_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped ha)
  let hB : WellScoped (d + 1) (.e (.b .z) (liftVar b)) = true :=
    atom_e_wellScoped (var_zero_wellScoped d) (liftVar_wellScoped hb)
  let hO : WellScoped (d + 1)
      (orF (.e (.b .z) (liftVar a)) (.e (.b .z) (liftVar b))) = true :=
    orF_wellScoped hA hB
  let hbody : WellScoped (d + 1)
      (iffF (.m (.b .z) (liftVar s))
        (orF (.e (.b .z) (liftVar a)) (.e (.b .z) (liftVar b)))) = true :=
    iffF_wellScoped hM hO
  change Eval E
    (allF
      (iffF
        (.m (.b .z) (liftVar s))
        (orF
          (.e (.b .z) (liftVar a))
          (.e (.b .z) (liftVar b)))))
    (allF_wellScoped hbody)
    x env ↔
    ∀ t : M,
      E t (EvalVar s hs x env) ↔
        t = EvalVar a ha x env ∨ t = EvalVar b hb x env
  rw [eval_allF_iff (hφ := hbody)]
  apply forall_congr'
  intro t
  rw [eval_iffF_iff (hφ := hM) (hψ := hO)]
  have hz : EvalVar (.b .z) (d := d + 1) (var_zero_wellScoped d) x
      (pushEnv t env) = t :=
    evalVar_bound_zero (M := M) (d := d) (x := x) (y := t) (env := env)
      (hv := var_zero_wellScoped d)
  rw [eval_orF_iff (hφ := hA) (hψ := hB)]
  simp only [Eval, hz, evalVar_liftVar hs x t env, evalVar_liftVar ha x t env,
    evalVar_liftVar hb x t env]

/-- Generic semantics of the Kuratowski pair constructor over an arbitrary binary
relation. -/
theorem eval_kpairAt_iff
    {M : Type u} (E : M → M → Prop) {d : ℕ}
    {p a b : Var} (hp : WellScopedVar d p = true) (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true) (x : M) (env : Fin d → M) :
    Eval E (kpairAt p a b) (kpairAt_wellScoped hp ha hb) x env ↔
      ∃ s t : M,
        (∀ z : M, E z s ↔ z = EvalVar a ha x env) ∧
        (∀ z : M, E z t ↔
          z = EvalVar a ha x env ∨ z = EvalVar b hb x env) ∧
        (∀ z : M, E z (EvalVar p hp x env) ↔ z = s ∨ z = t) := by
  classical
  simp only [kpairAt, Eval]
  have hzs (s t : M) :
      EvalVar (.b (.s .z)) (d := d + 2) (var_one_wellScoped d) x
        (pushEnv t (pushEnv s env)) = s :=
    evalVar_bound_one (M := M) (d := d) (x := x) (z₂ := t) (z₁ := s)
      (env := env) (hv := var_one_wellScoped d)
  have hzt (s t : M) :
      EvalVar (.b .z) (d := d + 2) (var_zero_wellScoped (d + 1)) x
        (pushEnv t (pushEnv s env)) = t :=
    evalVar_bound_zero (M := M) (d := d + 1) (x := x) (y := t)
      (env := pushEnv s env) (hv := var_zero_wellScoped (d + 1))
  have hzA (s t : M) :
      EvalVar (liftVar (liftVar a)) (d := d + 2)
        (liftVar_wellScoped (liftVar_wellScoped ha)) x
        (pushEnv t (pushEnv s env)) = EvalVar a ha x env := by
    rw [evalVar_liftVar (d := d + 1) (v := liftVar a)
      (liftVar_wellScoped ha) x t (pushEnv s env)]
    rw [evalVar_liftVar (v := a) ha x s env]
  have hzB (s t : M) :
      EvalVar (liftVar (liftVar b)) (d := d + 2)
        (liftVar_wellScoped (liftVar_wellScoped hb)) x
        (pushEnv t (pushEnv s env)) = EvalVar b hb x env := by
    rw [evalVar_liftVar (d := d + 1) (v := liftVar b)
      (liftVar_wellScoped hb) x t (pushEnv s env)]
    rw [evalVar_liftVar (v := b) hb x s env]
  have hzP (s t : M) :
      EvalVar (liftVar (liftVar p)) (d := d + 2)
        (liftVar_wellScoped (liftVar_wellScoped hp)) x
        (pushEnv t (pushEnv s env)) = EvalVar p hp x env := by
    rw [evalVar_liftVar (d := d + 1) (v := liftVar p)
      (liftVar_wellScoped hp) x t (pushEnv s env)]
    rw [evalVar_liftVar (v := p) hp x s env]
  constructor
  · rintro ⟨s, t, hs, ht, hp'⟩
    have hAs : ∀ z : M, E z s ↔ z = EvalVar a ha x env := by
      have h := (eval_singletonAt_iff (E := E) (d := d + 2)
        (s := .b (.s .z)) (a := liftVar (liftVar a))
        (var_one_wellScoped d)
        (liftVar_wellScoped (liftVar_wellScoped ha))
        x (pushEnv t (pushEnv s env))).mp hs
      simpa only [hzs s t, hzA s t] using h
    have hAt : ∀ z : M, E z t ↔
        z = EvalVar a ha x env ∨ z = EvalVar b hb x env := by
      have h := (eval_pairSetAt_iff (E := E) (d := d + 2)
        (s := .b .z) (a := liftVar (liftVar a)) (b := liftVar (liftVar b))
        (var_zero_wellScoped (d + 1))
        (liftVar_wellScoped (liftVar_wellScoped ha))
        (liftVar_wellScoped (liftVar_wellScoped hb))
        x (pushEnv t (pushEnv s env))).mp ht
      simpa only [hzt s t, hzA s t, hzB s t] using h
    have hP : ∀ z : M, E z (EvalVar p hp x env) ↔ z = s ∨ z = t := by
      have h := (eval_pairSetAt_iff (E := E) (d := d + 2)
        (s := liftVar (liftVar p)) (a := .b (.s .z)) (b := .b .z)
        (liftVar_wellScoped (liftVar_wellScoped hp))
        (var_one_wellScoped d) (var_zero_wellScoped (d + 1))
        x (pushEnv t (pushEnv s env))).mp hp'
      simpa only [hzP s t, hzs s t, hzt s t] using h
    exact ⟨s, t, hAs, hAt, hP⟩
  · rintro ⟨s, t, hAs, hAt, hP⟩
    refine ⟨s, t, ?_, ?_, ?_⟩
    · apply (eval_singletonAt_iff (E := E) (d := d + 2)
        (s := .b (.s .z)) (a := liftVar (liftVar a))
        (var_one_wellScoped d)
        (liftVar_wellScoped (liftVar_wellScoped ha))
        x (pushEnv t (pushEnv s env))).mpr
      simpa only [hzs s t, hzA s t] using hAs
    · apply (eval_pairSetAt_iff (E := E) (d := d + 2)
        (s := .b .z) (a := liftVar (liftVar a)) (b := liftVar (liftVar b))
        (var_zero_wellScoped (d + 1))
        (liftVar_wellScoped (liftVar_wellScoped ha))
        (liftVar_wellScoped (liftVar_wellScoped hb))
        x (pushEnv t (pushEnv s env))).mpr
      simpa only [hzt s t, hzA s t, hzB s t] using hAt
    · apply (eval_pairSetAt_iff (E := E) (d := d + 2)
        (s := liftVar (liftVar p)) (a := .b (.s .z)) (b := .b .z)
        (liftVar_wellScoped (liftVar_wellScoped hp))
        (var_one_wellScoped d) (var_zero_wellScoped (d + 1))
        x (pushEnv t (pushEnv s env))).mpr
      simpa only [hzP s t, hzs s t, hzt s t] using hP

/-- Rank-model semantics of `kpairAt` for an arbitrary ordinal height `γ`
(with no `ω ≤ γ` or limit assumption). -/
theorem eval_kpairAt_rankMem_iff
    {γ : Ordinal.{u}}
    {d : ℕ}
    {p a b : Var}
    (hp : WellScopedVar d p = true)
    (ha : WellScopedVar d a = true)
    (hb : WellScopedVar d b = true)
    (x : RankModel γ)
    (env : Fin d → RankModel γ) :
    Eval rankMem (kpairAt p a b)
      (kpairAt_wellScoped hp ha hb) x env ↔
    IsKuratowskiPair
      (EvalVar p hp x env).val
      (EvalVar a ha x env).val
      (EvalVar b hb x env).val := by
  classical
  let pv : RankModel γ := EvalVar p hp x env
  let av : RankModel γ := EvalVar a ha x env
  let bv : RankModel γ := EvalVar b hb x env
  change Eval rankMem (kpairAt p a b)
      (kpairAt_wellScoped hp ha hb) x env ↔
    IsKuratowskiPair pv.val av.val bv.val
  rw [eval_kpairAt_iff (E := rankMem) hp ha hb x env]
  constructor
  · rintro ⟨s, t, hA, hB, hP⟩
    have hs_single : IsSingleton s.val av.val := by
      intro u
      constructor
      · intro hu
        have huV : u ∈ ZFSet.vonNeumann γ :=
          (ZFSet.isTransitive_vonNeumann γ).subset_of_mem s.property hu
        have hz := (hA ⟨u, huV⟩).mp hu
        exact congrArg Subtype.val hz
      · intro hu
        rw [hu]
        exact (hA av).mpr rfl
    have ht_pair : IsPairSet t.val av.val bv.val := by
      intro u
      constructor
      · intro hu
        have huV : u ∈ ZFSet.vonNeumann γ :=
          (ZFSet.isTransitive_vonNeumann γ).subset_of_mem t.property hu
        rcases (hB ⟨u, huV⟩).mp hu with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      · rintro (hu | hu)
        · rw [hu]
          exact (hB av).mpr (Or.inl rfl)
        · rw [hu]
          exact (hB bv).mpr (Or.inr rfl)
    have hp_pair : IsPairSet pv.val s.val t.val := by
      intro u
      constructor
      · intro hu
        have huV : u ∈ ZFSet.vonNeumann γ :=
          (ZFSet.isTransitive_vonNeumann γ).subset_of_mem pv.property hu
        rcases (hP ⟨u, huV⟩).mp hu with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (congrArg Subtype.val h)
      · rintro (hu | hu)
        · rw [hu]
          exact (hP s).mpr (Or.inl rfl)
        · rw [hu]
          exact (hP t).mpr (Or.inr rfl)
    exact ⟨s.val, t.val, hs_single, ht_pair, hp_pair⟩
  · rintro ⟨S, T, hS, hT, hP⟩
    have hSp : S ∈ pv.val := (hP S).mpr (Or.inl rfl)
    have hTp : T ∈ pv.val := (hP T).mpr (Or.inr rfl)
    have hSV : S ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem pv.property hSp
    have hTV : T ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem pv.property hTp
    let s : RankModel γ := ⟨S, hSV⟩
    let t : RankModel γ := ⟨T, hTV⟩
    refine ⟨s, t, ?_, ?_, ?_⟩
    · intro z
      constructor
      · intro hz
        exact Subtype.ext ((hS z.val).mp hz)
      · intro hz
        exact (hS z.val).mpr (congrArg Subtype.val hz)
    · intro z
      constructor
      · intro hz
        rcases (hT z.val).mp hz with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · rintro (hz | hz)
        · exact (hT z.val).mpr (Or.inl (congrArg Subtype.val hz))
        · exact (hT z.val).mpr (Or.inr (congrArg Subtype.val hz))
    · intro z
      constructor
      · intro hz
        rcases (hP z.val).mp hz with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · rintro (hz | hz)
        · exact (hP z.val).mpr (Or.inl (congrArg Subtype.val hz))
        · exact (hP z.val).mpr (Or.inr (congrArg Subtype.val hz))

/-- The degenerate Kuratowski pair `⟨0,0⟩ = {{0}}`. -/
theorem isKuratowskiPair_diag_zero :
    IsKuratowskiPair
      ({({vnNat.{0} 0} : ZFSet.{0})} : ZFSet.{0})
      (vnNat.{0} 0)
      (vnNat.{0} 0) := by
  rw [isKuratowskiPair_iff, ZFSet.pair]
  simp only [ZFSet.pair_eq_singleton]

/-- The two ordered pairs `⟨0,1⟩` and `⟨1,0⟩` are distinct. -/
theorem pair_zero_one_ne_one_zero :
    ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 1) ≠
      ZFSet.pair (vnNat.{0} 1) (vnNat.{0} 0) := by
  intro h
  have h01 := (ZFSet.pair_inj.mp h).1
  exact Nat.zero_ne_one (vnNat_injective h01)

/-- In `V_ω`, the object-language constructor accepts the degenerate pair
`⟨0,0⟩`. -/
theorem vOmega_kpair_diag_zero_true :
    Eval rankMem
      (kpairAt .x (.b .z) (.b (.s .z)))
      (kpairAt_wellScoped (by decide) (by decide) (by decide))
      ⟨ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0),
        pair_vnNat_mem_vonNeumann le_rfl 0 0⟩
      (pushEnv
        ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
        (pushEnv
          ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
          Fin.elim0)) := by
  let x0 : RankModel Ordinal.omega0.{0} :=
    ⟨ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0),
      pair_vnNat_mem_vonNeumann le_rfl 0 0⟩
  let a0 : RankModel Ordinal.omega0.{0} :=
    ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
  let b0 : RankModel Ordinal.omega0.{0} :=
    ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
  let env : Fin 2 → RankModel Ordinal.omega0.{0} := pushEnv a0 (pushEnv b0 Fin.elim0)
  change Eval rankMem
    (kpairAt .x (.b .z) (.b (.s .z)))
    (kpairAt_wellScoped (by decide) (by decide) (by decide)) x0 env
  rw [eval_kpairAt_rankMem_iff (hp := by decide) (ha := by decide) (hb := by decide)]
  change IsKuratowskiPair
    (ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 0))
    (vnNat.{0} 0) (vnNat.{0} 0)
  rw [isKuratowskiPair_iff]

/-- In `V_ω`, `kpairAt` rejects the swapped ordered pair: `⟨0,1⟩` is not
`⟨1,0⟩`. -/
theorem vOmega_kpair_swapped_false :
    ¬ Eval rankMem
      (kpairAt .x (.b .z) (.b (.s .z)))
      (kpairAt_wellScoped (by decide) (by decide) (by decide))
      ⟨ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 1),
        pair_vnNat_mem_vonNeumann le_rfl 0 1⟩
      (pushEnv
        ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩
        (pushEnv
          ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
          Fin.elim0)) := by
  let x0 : RankModel Ordinal.omega0.{0} :=
    ⟨ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 1),
      pair_vnNat_mem_vonNeumann le_rfl 0 1⟩
  let a0 : RankModel Ordinal.omega0.{0} :=
    ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le le_rfl 1⟩
  let b0 : RankModel Ordinal.omega0.{0} :=
    ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le le_rfl 0⟩
  let env : Fin 2 → RankModel Ordinal.omega0.{0} := pushEnv a0 (pushEnv b0 Fin.elim0)
  change ¬ Eval rankMem
    (kpairAt .x (.b .z) (.b (.s .z)))
    (kpairAt_wellScoped (by decide) (by decide) (by decide)) x0 env
  intro he
  rw [eval_kpairAt_rankMem_iff (hp := by decide) (ha := by decide) (hb := by decide)] at he
  change IsKuratowskiPair
    (ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 1))
    (vnNat.{0} 1) (vnNat.{0} 0) at he
  have hdiag : IsKuratowskiPair
      (ZFSet.pair (vnNat.{0} 0) (vnNat.{0} 1))
      (vnNat.{0} 0) (vnNat.{0} 1) := by
    rw [isKuratowskiPair_iff]
  have h := isKuratowskiPair_inj he hdiag
  exact Nat.one_ne_zero (vnNat_injective h.1)

/-! ## Axiom audit -/

#print axioms IsSingleton
#print axioms IsPairSet
#print axioms IsKuratowskiPair
#print axioms singletonAt
#print axioms pairSetAt
#print axioms kpairAt
#print axioms isSingleton_iff
#print axioms isPairSet_iff
#print axioms isKuratowskiPair_iff
#print axioms isKuratowskiPair_inj
#print axioms rank_insert_lt_omega0
#print axioms rank_pair_lt_omega0
#print axioms pair_mem_vonNeumann_of_lt_omega0
#print axioms pair_vnNat_mem_vonNeumann
#print axioms singletonAt_wellScoped
#print axioms pairSetAt_wellScoped
#print axioms kpairAt_wellScoped
#print axioms eval_singletonAt_iff
#print axioms eval_pairSetAt_iff
#print axioms eval_kpairAt_iff
#print axioms eval_kpairAt_rankMem_iff
#print axioms isKuratowskiPair_diag_zero
#print axioms pair_zero_one_ne_one_zero
#print axioms vOmega_kpair_diag_zero_true
#print axioms vOmega_kpair_swapped_false

end Kether
