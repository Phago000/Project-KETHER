/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.SignedSatCore
public import Kether.Comparison.Garden.OrigSymbolCode
public import Kether.Comparison.Garden.OrigCNFSyntax

/-!
# M2A: Certified Pure-`{∈}` Natural-Number Arithmetic, Primes, Sequence Coding, and Finite Sums

Implements and certifies pure-`{∈}` (`Kether.Formula`) builders for Level IV:
1. `subAt`, `dvdAt`, `powAt` — subtraction, divisibility, exponentiation on finite ordinals.
2. `isPrimeAt`, `nthPrimeAt` — primality and the `k`-th prime (`OrigSymbolCode.nthPrime`).
3. `minFacAt`, `minFacSplitAt` — least prime factor and maximal-exponent split
   (`OrigCNFSyntax.minFacSplit`).
4. `origEncodeGraphAt` — prime-factorization sequence encoding (`OrigSymbolCode.origEncode`)
   on finite sequence graphs `IsNatSeqGraph`.
5. `eqOrdAt`, `isBijAt`, `finSumAt` — ordinal equality, finite bijection onto a subset of `ω`,
   and native `V_ω` finite-set sum `∑ k ∈ T, k`.

Every compound builder uses finite witness graphs of rank `< ω`, hence works uniformly in every
`RankModel δ` with `Ordinal.omega0 ≤ δ` (no `Order.IsSuccLimit δ` or `ω < δ` needed), with zero
`iffF`, zero `primrec_representable`, zero custom axioms, and explicit affine length bounds
`≤ C + K * d`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

namespace Kether.Garden

open Ordinal Kether

universe u

/-! ## Section 1: Private Variable, Ordinal, and Finite-Graph Helpers -/

private theorem evalVar_v0 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 1) (varAt 0) = true}
    (a y : M) (env : Fin d → M) :
    EvalVar (varAt 0) h a (pushEnv y env) = y :=
  evalVar_varAt_zero a y env

private theorem evalVar_v1 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 2) (varAt 1) = true}
    (a x y : M) (env : Fin d → M) :
    EvalVar (varAt 1) h a (pushEnv y (pushEnv x env)) = x :=
  (evalVar_varAt_succ (k := 0) (by omega) a y (pushEnv x env)).trans
    (evalVar_v0 a x env)

private theorem evalVar_v2 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 3) (varAt 2) = true}
    (a x y z : M) (env : Fin d → M) :
    EvalVar (varAt 2) h a (pushEnv z (pushEnv y (pushEnv x env))) = x :=
  (evalVar_varAt_succ (k := 1) (by omega) a z (pushEnv y (pushEnv x env))).trans
    (evalVar_v1 a x y env)

private theorem evalVar_v3 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 4) (varAt 3) = true}
    (a x y z w : M) (env : Fin d → M) :
    EvalVar (varAt 3) h a (pushEnv w (pushEnv z (pushEnv y (pushEnv x env)))) = x :=
  (evalVar_varAt_succ (k := 2) (by omega) a w _).trans
    (evalVar_v2 a x y z env)

private theorem evalVar_v4 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 5) (varAt 4) = true}
    (a x y1 y2 y3 y4 : M) (env : Fin d → M) :
    EvalVar (varAt 4) h a (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 (pushEnv x env))))) = x :=
  (evalVar_varAt_succ (k := 3) (by omega) a y4 _).trans
    (evalVar_v3 a x y1 y2 y3 env)

private theorem evalVar_v5 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 6) (varAt 5) = true}
    (a x y1 y2 y3 y4 y5 : M) (env : Fin d → M) :
    EvalVar (varAt 5) h a
      (pushEnv y5 (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 (pushEnv x env)))))) = x :=
  (evalVar_varAt_succ (k := 4) (by omega) a y5 _).trans
    (evalVar_v4 a x y1 y2 y3 y4 env)

private theorem evalVar_v6 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 7) (varAt 6) = true}
    (a x y1 y2 y3 y4 y5 y6 : M) (env : Fin d → M) :
    EvalVar (varAt 6) h a
      (pushEnv y6 (pushEnv y5 (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 (pushEnv x env))))))) = x :=
  (evalVar_varAt_succ (k := 5) (by omega) a y6 _).trans
    (evalVar_v5 a x y1 y2 y3 y4 y5 env)

private theorem evalVar_v7 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 8) (varAt 7) = true}
    (a x y1 y2 y3 y4 y5 y6 y7 : M) (env : Fin d → M) :
    EvalVar (varAt 7) h a
      (pushEnv y7 (pushEnv y6 (pushEnv y5 (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 (pushEnv x env)))))))) = x :=
  (evalVar_varAt_succ (k := 6) (by omega) a y7 _).trans
    (evalVar_v6 a x y1 y2 y3 y4 y5 y6 env)

private theorem evalVar_v9 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 10) (varAt 9) = true}
    (a x y1 y2 y3 y4 y5 y6 y7 y8 y9 : M) (env : Fin d → M) :
    EvalVar (varAt 9) h a
      (pushEnv y9 (pushEnv y8 (pushEnv y7 (pushEnv y6 (pushEnv y5 (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 (pushEnv x env)))))))))) = x :=
  (evalVar_varAt_succ (k := 8) (by omega) a y9 _).trans
    ((evalVar_varAt_succ (k := 7) (by omega) a y8 _).trans
      (evalVar_v7 a x y1 y2 y3 y4 y5 y6 y7 env))

private theorem evalVar_liftBy_step {M : Type u} {d n : ℕ} {v : Var}
    (hv : WellScopedVar d v = true)
    {hv' : WellScopedVar (d + (n + 1)) (liftBy (n + 1) v) = true}
    (a y : M) (env : Fin (d + n) → M) :
    EvalVar (liftBy (n + 1) v) hv' a (pushEnv y env) =
      EvalVar (liftBy n v) (ws_liftBy (n := n) hv) a env :=
  evalVar_liftBy_succ (ws_liftBy (n := n) hv) a y env

private theorem encodeVar_varAt_len (k : ℕ) : (encodeVar (varAt k)).length = k + 2 := by
  rw [← varCost, varCost_varAt]

private theorem twoAt_len_le {d : ℕ} {v : Var} (hv : WellScopedVar d v = true) :
    (twoAt v).len ≤ 125 + 8 * d := by
  unfold twoAt
  rw [formula_len_q, formula_len_c]
  have h1 := oneAt_len_le (ws_b0 d)
  have h2 := succAt_len_le (ws_b0 d) (liftVar_wellScoped hv)
  omega

private theorem vnNat_mem_vnNat_iff {i j : ℕ} : vnNat.{0} i ∈ vnNat.{0} j ↔ i < j := by
  rw [mem_vnNat_iff]
  constructor
  · rintro ⟨k, hk, heq⟩
    have := vnNat_injective heq
    omega
  · intro hij
    exact ⟨i, hij, rfl⟩

private theorem insert_self_inj {x y : ZFSet.{0}} (h : insert x x = insert y y) : x = y := by
  have hx : x ∈ y ∨ x = y := by
    have : x ∈ insert y y := h ▸ ZFSet.mem_insert x x
    exact (ZFSet.mem_insert_iff.mp this).symm
  have hy : y ∈ x ∨ y = x := by
    have : y ∈ insert x x := h.symm ▸ ZFSet.mem_insert y y
    exact (ZFSet.mem_insert_iff.mp this).symm
  rcases hx with hxy | hxy
  · rcases hy with hyx | hyx
    · exact False.elim (lt_asymm (ZFSet.rank_lt_of_mem hxy) (ZFSet.rank_lt_of_mem hyx))
    · exact hyx.symm
  · exact hxy

private theorem mem_ambient_of_graphMaps {δ : Ordinal.{0}} {F : RankModel δ} {x y : ZFSet.{0}}
    (h : GraphMaps F.val x y) : y ∈ ZFSet.vonNeumann δ := by
  have hp : ZFSet.pair x y ∈ ZFSet.vonNeumann δ :=
    (ZFSet.isTransitive_vonNeumann δ).subset_of_mem F.property (graphMaps_iff_pair_mem.mp h)
  have hpair : ({x, y} : ZFSet.{0}) ∈ ZFSet.vonNeumann δ :=
    (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hp (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpair (ZFSet.mem_pair.mpr (Or.inr rfl))

private theorem rank_vnNat_lt_omega0 (n : ℕ) : (vnNat.{0} n).rank < Ordinal.omega0 := by
  rw [rank_vnNat]
  exact Ordinal.lt_omega0.mpr ⟨n, rfl⟩

private theorem rank_insert_lt_omega0 {x s : ZFSet.{0}}
    (hx : x.rank < Ordinal.omega0) (hs : s.rank < Ordinal.omega0) :
    (insert x s).rank < Ordinal.omega0 := by
  have hx1 : Order.succ x.rank < Ordinal.omega0 := Ordinal.isSuccLimit_omega0.succ_lt hx
  have hle : (insert x s).rank ≤ max (Order.succ x.rank) s.rank := by
    rw [ZFSet.rank_le_iff]
    intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hzs
    · exact lt_of_lt_of_le (Order.lt_succ _) (le_max_left _ _)
    · exact lt_of_lt_of_le (ZFSet.rank_lt_of_mem hzs) (le_max_right _ _)
  exact lt_of_le_of_lt hle (max_lt hx1 hs)

private theorem rank_kpair_lt_omega0 {x y : ZFSet.{0}}
    (hx : x.rank < Ordinal.omega0) (hy : y.rank < Ordinal.omega0) :
    (ZFSet.pair x y).rank < Ordinal.omega0 := by
  rcases Ordinal.lt_omega0.mp hx with ⟨m, hm⟩
  rcases Ordinal.lt_omega0.mp hy with ⟨n, hn⟩
  have hlt := rank_kpair_lt_of_lt (x := x) (y := y) (α := ((max m n + 1 : ℕ) : Ordinal.{0}))
    (by rw [hm]; exact Nat.cast_lt.mpr (by omega))
    (by rw [hn]; exact Nat.cast_lt.mpr (by omega))
  exact lt_of_lt_of_le hlt (by
    rw [← Nat.cast_add]
    exact le_of_lt (Ordinal.lt_omega0.mpr ⟨max m n + 1 + 3, rfl⟩))

/-- Explicit finite `ZFSet.{0}` graph of `f : ℕ → ℕ` on domain `{0, ..., n - 1}` (rank `< ω`). -/
noncomputable def natSeqGraph (n : ℕ) (f : ℕ → ℕ) : ZFSet.{0} :=
  match n with
  | 0 => ∅
  | k + 1 => insert (ZFSet.pair (vnNat.{0} k) (vnNat.{0} (f k))) (natSeqGraph k f)

theorem mem_natSeqGraph_iff {n : ℕ} {f : ℕ → ℕ} {p : ZFSet.{0}} :
    p ∈ natSeqGraph n f ↔ ∃ i < n, p = ZFSet.pair (vnNat.{0} i) (vnNat.{0} (f i)) := by
  induction n with
  | zero => simp [natSeqGraph]
  | succ k ih =>
      simp only [natSeqGraph, ZFSet.mem_insert_iff, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact Or.inr ⟨i, hlt, rfl⟩
        · exact Or.inl rfl

theorem graphMaps_natSeqGraph_iff {n : ℕ} {f : ℕ → ℕ} {a b : ZFSet.{0}} :
    GraphMaps (natSeqGraph n f) a b ↔ ∃ i < n, a = vnNat.{0} i ∧ b = vnNat.{0} (f i) := by
  rw [graphMaps_iff_pair_mem, mem_natSeqGraph_iff]
  constructor
  · rintro ⟨i, hi, heq⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨i, hi, rfl, rfl⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨i, hi, rfl⟩

theorem graphMaps_natSeqGraph_vnNat_iff {n i : ℕ} {f : ℕ → ℕ} (hi : i < n) {b : ZFSet.{0}} :
    GraphMaps (natSeqGraph n f) (vnNat.{0} i) b ↔ b = vnNat.{0} (f i) := by
  rw [graphMaps_natSeqGraph_iff]
  constructor
  · rintro ⟨j, _, heq, rfl⟩
    have := vnNat_injective heq
    subst this
    rfl
  · rintro rfl
    exact ⟨i, hi, rfl, rfl⟩

theorem isFuncGraph_natSeqGraph (n : ℕ) (f : ℕ → ℕ) :
    IsFuncGraph (natSeqGraph n f) (vnNat.{0} n) := by
  constructor
  · intro p hp
    rcases mem_natSeqGraph_iff.mp hp with ⟨i, hi, rfl⟩
    exact ⟨vnNat.{0} i, vnNat.{0} (f i), mem_vnNat_iff.mpr ⟨i, hi, rfl⟩,
      isKuratowskiPair_iff.mpr rfl⟩
  · intro a ha
    rcases mem_vnNat_iff.mp ha with ⟨i, hi, rfl⟩
    refine ⟨vnNat.{0} (f i), (graphMaps_natSeqGraph_vnNat_iff hi).mpr rfl, ?_⟩
    intro b' hb'
    exact (graphMaps_natSeqGraph_vnNat_iff hi).mp hb'

theorem natSeqGraph_rank_lt_omega0 (n : ℕ) (f : ℕ → ℕ) :
    (natSeqGraph n f).rank < Ordinal.omega0 := by
  induction n with
  | zero =>
      simp only [natSeqGraph, ZFSet.rank_empty]
      exact Ordinal.omega0_pos
  | succ k ih =>
      exact rank_insert_lt_omega0
        (rank_kpair_lt_omega0 (rank_vnNat_lt_omega0 k) (rank_vnNat_lt_omega0 (f k))) ih

theorem natSeqGraph_mem_vonNeumann {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    (n : ℕ) (f : ℕ → ℕ) :
    natSeqGraph n f ∈ ZFSet.vonNeumann δ :=
  ZFSet.mem_vonNeumann.mpr (lt_of_lt_of_le (natSeqGraph_rank_lt_omega0 n f) hωδ)

/-- Canonical `ZFSet.{0}` representation of a finite list of natural numbers as a sequence graph. -/
noncomputable def listToSeqGraph (xs : List ℕ) : ZFSet.{0} :=
  natSeqGraph xs.length (fun i => xs.getD i 0)

/-- Predicate stating that `L` is the graph of the finite natural-number sequence `xs` of length `n`. -/
def IsNatSeqGraph (n : ℕ) (L : ZFSet.{0}) (xs : List ℕ) : Prop :=
  xs.length = n ∧ IsFuncGraph L (vnNat.{0} n) ∧
    ∀ (i : ℕ) (hi : i < xs.length), GraphMaps L (vnNat.{0} i) (vnNat.{0} (xs[i]'hi))

theorem isNatSeqGraph_listToSeqGraph (xs : List ℕ) :
    IsNatSeqGraph xs.length (listToSeqGraph xs) xs := by
  refine ⟨rfl, isFuncGraph_natSeqGraph xs.length _, ?_⟩
  intro i hi
  have h := (graphMaps_natSeqGraph_vnNat_iff (f := fun j => xs.getD j 0) hi).mpr rfl
  dsimp only [listToSeqGraph]
  simpa only [List.getD_eq_getElem _ _ hi] using h

theorem listToSeqGraph_rank_lt_omega0 (xs : List ℕ) :
    (listToSeqGraph xs).rank < Ordinal.omega0 :=
  natSeqGraph_rank_lt_omega0 xs.length _

/-- Explicit finite `ZFSet.{0}` image of a `Finset ℕ` (rank `< ω`). -/
noncomputable def finsetToZFSet (T : Finset ℕ) : ZFSet.{0} :=
  T.toList.foldr (fun k acc => insert (vnNat.{0} k) acc) (∅ : ZFSet.{0})

private theorem mem_listFoldr_vnNat_iff {l : List ℕ} {x : ZFSet.{0}} :
    x ∈ l.foldr (fun k acc => insert (vnNat.{0} k) acc) (∅ : ZFSet.{0}) ↔
      ∃ k ∈ l, x = vnNat.{0} k := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ZFSet.mem_insert_iff, ih]

private theorem rank_listFoldr_vnNat_lt_omega0 (l : List ℕ) :
    (l.foldr (fun k acc => insert (vnNat.{0} k) acc) (∅ : ZFSet.{0})).rank < Ordinal.omega0 := by
  induction l with
  | nil =>
      simp only [List.foldr_nil, ZFSet.rank_empty]
      exact Ordinal.omega0_pos
  | cons a t ih =>
      exact rank_insert_lt_omega0 (rank_vnNat_lt_omega0 a) ih

theorem mem_finsetToZFSet_iff {T : Finset ℕ} {x : ZFSet.{0}} :
    x ∈ finsetToZFSet T ↔ ∃ k ∈ T, x = vnNat.{0} k := by
  unfold finsetToZFSet
  rw [mem_listFoldr_vnNat_iff]
  simp [Finset.mem_toList]

theorem finsetToZFSet_rank_lt_omega0 (T : Finset ℕ) :
    (finsetToZFSet T).rank < Ordinal.omega0 :=
  rank_listFoldr_vnNat_lt_omega0 T.toList

theorem finsetToZFSet_mem_vonNeumann {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ) (T : Finset ℕ) :
    finsetToZFSet T ∈ ZFSet.vonNeumann δ :=
  ZFSet.mem_vonNeumann.mpr (lt_of_lt_of_le (finsetToZFSet_rank_lt_omega0 T) hωδ)

/-! ## Section 2: `subAt` and `dvdAt` -/

/-- `o = a - b` on finite ordinals: `o ∈ ω ∧ b + o = a`. -/
def subAt (a b o : Var) : Formula :=
  .c (isFiniteOrdAt o) (addAt b o a)

theorem subAt_wellScoped {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true) :
    WellScoped d (subAt a b o) = true :=
  ws_c (isFiniteOrdAt_wellScoped ho) (addAt_relWellScoped2 hb ho ha)

theorem subAt_len_le {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true) :
    (subAt a b o).len ≤ 2130 + 84 * d := by
  unfold subAt
  rw [formula_len_c]
  have h1 := isFiniteOrdAt_len_le ho
  have h2 := addAt_len_le hb ho ha
  omega

theorem eval_subAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {a b o : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d o = true) {h : WellScoped d (subAt a b o) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (an bn : ℕ)
    (haval : (EvalVar a ha A env).val = vnNat.{0} an)
    (hbval : (EvalVar b hb A env).val = vnNat.{0} bn) :
    Eval rankMem (subAt a b o) h A env ↔
      ∃ on : ℕ, an = bn + on ∧ (EvalVar o ho A env).val = vnNat.{0} on := by
  unfold subAt at h ⊢
  simp only [eval_c_iff']
  constructor
  · rintro ⟨hfin, hadd⟩
    rcases (eval_isFiniteOrdAt_any ho A env).mp hfin with ⟨on, hoEq⟩
    have hadd' := (eval_addAt_any hωδ hb ho ha A env bn on hbval hoEq).mp hadd
    rw [haval] at hadd'
    exact ⟨on, vnNat_injective hadd', hoEq⟩
  · rintro ⟨on, heq, hoEq⟩
    refine ⟨(eval_isFiniteOrdAt_any ho A env).mpr ⟨on, hoEq⟩, ?_⟩
    rw [eval_addAt_any hωδ hb ho ha A env bn on hbval hoEq, haval, heq]

/-- `d ∣ m` on finite ordinals: `∃ q ∈ ω, d * q = m`. -/
def dvdAt (dv m : Var) : Formula :=
  .q (.c (isFiniteOrdAt (varAt 0)) (mulAt (liftVar dv) (varAt 0) (liftVar m)))

theorem dvdAt_wellScoped {d : ℕ} {dv m : Var}
    (hdv : WellScopedVar d dv = true) (hm : WellScopedVar d m = true) :
    WellScoped d (dvdAt dv m) = true :=
  ws_q (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
    (mulAt_relWellScoped2 (liftVar_wellScoped hdv) (ws_varAt (by omega)) (liftVar_wellScoped hm)))

theorem dvdAt_len_le {d : ℕ} {dv m : Var}
    (hdv : WellScopedVar d dv = true) (hm : WellScopedVar d m = true) :
    (dvdAt dv m).len ≤ 4500 + 144 * d := by
  unfold dvdAt
  rw [formula_len_q, formula_len_c]
  have h1 := isFiniteOrdAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega))
  have h2 := mulAt_len_le (liftVar_wellScoped hdv)
    (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hm)
  omega

theorem eval_dvdAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {dv m : Var}
    (hdv : WellScopedVar d dv = true) (hm : WellScopedVar d m = true)
    {h : WellScoped d (dvdAt dv m) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (dn mn : ℕ)
    (hdval : (EvalVar dv hdv A env).val = vnNat.{0} dn)
    (hmval : (EvalVar m hm A env).val = vnNat.{0} mn) :
    Eval rankMem (dvdAt dv m) h A env ↔ dn ∣ mn := by
  unfold dvdAt at h ⊢
  simp only [Eval]
  constructor
  · rintro ⟨q, hfin, hmul⟩
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A (pushEnv q env)).mp hfin with ⟨qn, hqEq⟩
    rw [evalVar_v0] at hqEq
    have hmul' := (eval_mulAt_any hωδ (liftVar_wellScoped hdv) (ws_varAt (by omega))
      (liftVar_wellScoped hm) A (pushEnv q env) dn qn
      (by rw [evalVar_liftVar_eq hdv, hdval])
      (by rw [evalVar_v0, hqEq])).mp hmul
    rw [evalVar_liftVar_eq hm, hmval] at hmul'
    exact ⟨qn, vnNat_injective hmul'⟩
  · rintro ⟨qn, heq⟩
    let q : RankModel δ := ⟨vnNat.{0} qn, vnNat_mem_vonNeumann_of_omega0_le hωδ qn⟩
    refine ⟨q, ?_, ?_⟩
    · rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)) A (pushEnv q env), evalVar_v0]
      exact ⟨qn, rfl⟩
    · rw [eval_mulAt_any hωδ (liftVar_wellScoped hdv) (ws_varAt (by omega))
        (liftVar_wellScoped hm) A (pushEnv q env) dn qn
        (by rw [evalVar_liftVar_eq hdv, hdval])
        (by rw [evalVar_v0]),
        evalVar_liftVar_eq hm, hmval, heq]

/-! ## Section 3: `powAt` (`o = b ^ e`) -/

/-- `o = b ^ e` on finite ordinals via a finite function graph `F : e + 1 → ω`. -/
def powAt (b e o : Var) : Formula :=
  exN 2 (.c (succAt (liftBy 2 e) (varAt 0))
    (.c (funcGraphAt (varAt 1) (varAt 0))
      (.c (exN 2 (.c (zeroAt (varAt 1)) (.c (oneAt (varAt 0))
            (graphMapsAt (varAt 3) (varAt 1) (varAt 0)))))
        (.c (allF (impF (.m (varAt 0) (liftBy 3 e))
              (allN 3 (impF (succAt (varAt 3) (varAt 2))
                (impF (graphMapsAt (varAt 5) (varAt 3) (varAt 1))
                  (impF (graphMapsAt (varAt 5) (varAt 2) (varAt 0))
                    (mulAt (varAt 1) (liftBy 6 b) (varAt 0))))))))
          (graphMapsAt (varAt 1) (liftBy 2 e) (liftBy 2 o))))))

theorem powAt_wellScoped {d : ℕ} {b e o : Var}
    (hb : WellScopedVar d b = true) (he : WellScopedVar d e = true)
    (ho : WellScopedVar d o = true) :
    WellScoped d (powAt b e o) = true := by
  unfold powAt
  apply ws_exN (n := 2)
  apply ws_c (succAt_wellScoped (ws_liftBy (n := 2) he) (ws_varAt (by omega)))
  apply ws_c (funcGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
  apply ws_c
  · apply ws_exN (n := 2)
    apply ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
    exact ws_c (oneAt_wellScoped (ws_varAt (by omega)))
      (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
  · apply ws_c
    · apply allF_wellScoped
      apply impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) he))
      apply ws_allN (n := 3)
      apply impF_wellScoped (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped
        (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped
        (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      exact mulAt_relWellScoped2 (ws_varAt (by omega)) (ws_liftBy (n := 6) hb) (ws_varAt (by omega))
    · exact graphMapsAt_wellScoped (ws_varAt (by omega))
        (ws_liftBy (n := 2) he) (ws_liftBy (n := 2) ho)

theorem powAt_len_le {d : ℕ} {b e o : Var}
    (hb : WellScopedVar d b = true) (he : WellScopedVar d e = true)
    (ho : WellScopedVar d o = true) :
    (powAt b e o).len ≤ 7200 + 210 * d := by
  unfold powAt
  simp only [exN_len, allN_len, allF_len, impF_len, formula_len_c, formula_len_m]
  have hs1 := succAt_len_le (ws_liftBy (n := 2) he) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hfg := funcGraphAt_len_le (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hz := zeroAt_len_le (ws_varAt (d := d + 4) (k := 1) (by omega))
  have h1 := oneAt_len_le (ws_varAt (d := d + 4) (k := 0) (by omega))
  have hgm1 := graphMapsAt_len_le (ws_varAt (d := d + 4) (k := 3) (by omega))
    (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have hs2 := succAt_len_le (ws_varAt (d := d + 6) (k := 3) (by omega))
    (ws_varAt (d := d + 6) (k := 2) (by omega))
  have hgm2 := graphMapsAt_len_le (ws_varAt (d := d + 6) (k := 5) (by omega))
    (ws_varAt (d := d + 6) (k := 3) (by omega)) (ws_varAt (d := d + 6) (k := 1) (by omega))
  have hgm3 := graphMapsAt_len_le (ws_varAt (d := d + 6) (k := 5) (by omega))
    (ws_varAt (d := d + 6) (k := 2) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega))
  have hmul := mulAt_len_le (ws_varAt (d := d + 6) (k := 1) (by omega))
    (ws_liftBy (n := 6) hb) (ws_varAt (d := d + 6) (k := 0) (by omega))
  have hgm4 := graphMapsAt_len_le (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_liftBy (n := 2) he) (ws_liftBy (n := 2) ho)
  have ee3 := encodeVar_liftBy_of_ws 3 he
  have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
  omega

theorem eval_powAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {b e o : Var}
    (hb : WellScopedVar d b = true) (he : WellScopedVar d e = true)
    (ho : WellScopedVar d o = true) {h : WellScoped d (powAt b e o) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (bn en : ℕ)
    (hbval : (EvalVar b hb A env).val = vnNat.{0} bn)
    (heval : (EvalVar e he A env).val = vnNat.{0} en) :
    Eval rankMem (powAt b e o) h A env ↔ (EvalVar o ho A env).val = vnNat.{0} (bn ^ en) := by
  unfold powAt at h ⊢
  simp only [eval_exN_succ', eval_exN_zero', eval_c_iff', eval_allF_iff',
    eval_allN_succ', eval_allN_zero', eval_impF_iff']
  constructor
  · rintro ⟨F, e1, hsc, hfg, ⟨z0, z1, hz0, h1, hgm0⟩, hstep, hgmOut⟩
    have hsc' := (eval_succAt_any (ws_liftBy (n := 2) he) (ws_varAt (by omega))
      A (pushEnv e1 (pushEnv F env))).mp hsc
    rw [evalVar_v0, evalVar_liftBy_step he, evalVar_liftBy_one he, heval,
      ← vnNat_succ_eq_insert en] at hsc'
    have hfg' := (eval_funcGraphAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega))
      A (pushEnv e1 (pushEnv F env))).mp hfg
    rw [evalVar_v1, evalVar_v0, hsc'] at hfg'
    rw [eval_zeroAt_any (ws_varAt (by omega)), evalVar_v1] at hz0
    rw [eval_oneAt_any (ws_varAt (by omega)), evalVar_v0] at h1
    have h1eq : vnNat.{0} 1 = ({∅} : ZFSet.{0}) := by rw [vnNat_succ, vnNat_zero]; ext z; simp
    have hgm0' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_varAt (by omega))
      A (pushEnv z1 (pushEnv z0 (pushEnv e1 (pushEnv F env))))).mp hgm0
    rw [evalVar_v3, evalVar_v1, evalVar_v0, hz0, h1, ← h1eq, ← vnNat_zero] at hgm0'
    have hind : ∀ i ≤ en, GraphMaps F.val (vnNat.{0} i) (vnNat.{0} (bn ^ i)) := by
      intro i hi
      induction i with
      | zero => simpa [pow_zero] using hgm0'
      | succ i ih =>
          have hprev := ih (by omega)
          rcases hfg'.2 (vnNat.{0} (i + 1)) (vnNat_mem_vnNat_iff.mpr (by omega)) with ⟨v1, hv1, _⟩
          let kr : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωδ i⟩
          let k1r : RankModel δ := ⟨vnNat.{0} (i + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ (i + 1)⟩
          let vr : RankModel δ := ⟨vnNat.{0} (bn ^ i), vnNat_mem_vonNeumann_of_omega0_le hωδ (bn ^ i)⟩
          let v1r : RankModel δ := ⟨v1, mem_ambient_of_graphMaps hv1⟩
          have hmul := hstep kr (by
            change kr.val ∈ _
            rw [evalVar_liftBy_step he, evalVar_liftBy_step he,
              evalVar_liftBy_one he, heval]
            exact vnNat_mem_vnNat_iff.mpr (by omega)) k1r vr v1r
            (by
              rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)),
                evalVar_v3, evalVar_v2]
              exact vnNat_succ_eq_insert i)
            (by
              rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
                evalVar_v5, evalVar_v3, evalVar_v1]
              exact hprev)
            (by
              rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
                evalVar_v5, evalVar_v2, evalVar_v0]
              exact hv1)
          have hmul' := (eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_liftBy (n := 6) hb)
            (ws_varAt (by omega)) A _ (bn ^ i) bn
            (by rw [evalVar_v1])
            (by rw [evalVar_liftBy_step hb, evalVar_liftBy_step hb, evalVar_liftBy_step hb,
              evalVar_liftBy_step hb, evalVar_liftBy_step hb, evalVar_liftBy_one hb, hbval])).mp hmul
          rw [evalVar_v0] at hmul'
          change v1 = vnNat.{0} (bn ^ i * bn) at hmul'
          rw [pow_succ, ← hmul']
          exact hv1
    have hgmOut' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_liftBy (n := 2) he) (ws_liftBy (n := 2) ho)
      A (pushEnv e1 (pushEnv F env))).mp hgmOut
    rw [evalVar_v1, evalVar_liftBy_step he, evalVar_liftBy_one he,
      evalVar_liftBy_step ho, evalVar_liftBy_one ho, heval] at hgmOut'
    rcases hfg'.2 (vnNat.{0} en) (vnNat_mem_vnNat_iff.mpr (by omega)) with ⟨w, _, huniq⟩
    exact (huniq _ hgmOut').trans (huniq _ (hind en le_rfl)).symm
  · intro hoVal
    let F : RankModel δ := ⟨natSeqGraph (en + 1) (fun i => bn ^ i),
      natSeqGraph_mem_vonNeumann hωδ (en + 1) _⟩
    let e1 : RankModel δ := ⟨vnNat.{0} (en + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ (en + 1)⟩
    refine ⟨F, e1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_succAt_any (ws_liftBy (n := 2) he) (ws_varAt (by omega)),
        evalVar_v0, evalVar_liftBy_step he, evalVar_liftBy_one he, heval]
      exact vnNat_succ_eq_insert en
    · rw [eval_funcGraphAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v1, evalVar_v0]
      exact isFuncGraph_natSeqGraph (en + 1) _
    · let z0 : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωδ 0⟩
      let z1 : RankModel δ := ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le hωδ 1⟩
      refine ⟨z0, z1, ?_, ?_, ?_⟩
      · rw [eval_zeroAt_any (ws_varAt (by omega)), evalVar_v1]; exact vnNat_zero
      · rw [eval_oneAt_any (ws_varAt (by omega)), evalVar_v0]
        change vnNat.{0} 1 = {∅}; rw [vnNat_succ, vnNat_zero]; ext z; simp
      · rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_varAt (by omega)), evalVar_v3, evalVar_v1, evalVar_v0]
        dsimp only [z0, z1]
        exact (graphMaps_natSeqGraph_vnNat_iff (by omega)).mpr (by simp [pow_zero])
    · intro kr hkm k1r vr v1r hsc hgm1 hgm2
      change kr.val ∈ _ at hkm
      rw [evalVar_liftBy_step he, evalVar_liftBy_step he,
        evalVar_liftBy_one he, heval] at hkm
      rcases mem_vnNat_iff.mp hkm with ⟨i, hi, hkEq⟩
      rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v3, evalVar_v2, hkEq, ← vnNat_succ_eq_insert i] at hsc
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v5, evalVar_v3, evalVar_v1, hkEq] at hgm1
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v5, evalVar_v2, evalVar_v0, hsc] at hgm2
      have hvEq := (graphMaps_natSeqGraph_vnNat_iff (by omega)).mp hgm1
      have hv1Eq := (graphMaps_natSeqGraph_vnNat_iff (by omega)).mp hgm2
      rw [eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_liftBy (n := 6) hb)
        (ws_varAt (by omega)) A _ (bn ^ i) bn
        (by rw [evalVar_v1]; exact hvEq)
        (by rw [evalVar_liftBy_step hb, evalVar_liftBy_step hb, evalVar_liftBy_step hb,
          evalVar_liftBy_step hb, evalVar_liftBy_step hb, evalVar_liftBy_one hb, hbval]),
        evalVar_v0, hv1Eq, pow_succ]
    · rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
        (ws_liftBy (n := 2) he) (ws_liftBy (n := 2) ho),
        evalVar_v1, evalVar_liftBy_step he, evalVar_liftBy_one he,
        evalVar_liftBy_step ho, evalVar_liftBy_one ho, heval, hoVal]
      exact (graphMaps_natSeqGraph_vnNat_iff (by omega)).mpr rfl

/-! ## Section 4: `isPrimeAt` and `nthPrimeAt` -/

/-- `p` is a finite ordinal `≥ 2` with no proper divisor `d` (`2 ≤ d < p`). -/
def isPrimeAt (p : Var) : Formula :=
  .c (isFiniteOrdAt p)
    (.c (.q (.c (oneAt (varAt 0)) (.m (varAt 0) (liftVar p))))
      (allF (impF (.m (varAt 0) (liftVar p))
        (impF (.n (zeroAt (varAt 0)))
          (impF (.n (oneAt (varAt 0)))
            (.n (dvdAt (varAt 0) (liftVar p))))))))

theorem isPrimeAt_wellScoped {d : ℕ} {p : Var} (hp : WellScopedVar d p = true) :
    WellScoped d (isPrimeAt p) = true := by
  unfold isPrimeAt
  apply ws_c (isFiniteOrdAt_wellScoped hp)
  apply ws_c
  · exact ws_q (ws_c (oneAt_wellScoped (ws_varAt (by omega)))
      (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hp)))
  · apply allF_wellScoped
    apply impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hp))
    apply impF_wellScoped (ws_n (zeroAt_wellScoped (ws_varAt (by omega))))
    apply impF_wellScoped (ws_n (oneAt_wellScoped (ws_varAt (by omega))))
    exact ws_n (dvdAt_wellScoped (ws_varAt (by omega)) (liftVar_wellScoped hp))

theorem isPrimeAt_len_le {d : ℕ} {p : Var} (hp : WellScopedVar d p = true) :
    (isPrimeAt p).len ≤ 5200 + 180 * d := by
  unfold isPrimeAt
  simp only [formula_len_c, formula_len_q, formula_len_m, formula_len_n, allF_len, impF_len]
  have hf := isFiniteOrdAt_len_le hp
  have h1 := oneAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega))
  have hz := zeroAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega))
  have hd := dvdAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hp)
  have ep := encodeVar_liftVar_of_ws hp
  have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
  omega

theorem eval_isPrimeAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {p : Var} (hp : WellScopedVar d p = true)
    {h : WellScoped d (isPrimeAt p) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isPrimeAt p) h A env ↔
      ∃ pn : ℕ, (EvalVar p hp A env).val = vnNat.{0} pn ∧ Nat.Prime pn := by
  unfold isPrimeAt at h ⊢
  simp only [eval_c_iff', eval_allF_iff', eval_impF_iff']
  have h1eq : vnNat.{0} 1 = ({∅} : ZFSet.{0}) := by rw [vnNat_succ, vnNat_zero]; ext z; simp
  constructor
  · rintro ⟨hfin, ⟨u, hu1, hum⟩, hno⟩
    rcases (eval_isFiniteOrdAt_any hp A env).mp hfin with ⟨pn, hpEq⟩
    rw [eval_oneAt_any (ws_varAt (by omega)), evalVar_v0, ← h1eq] at hu1
    change u.val ∈ (EvalVar (liftVar p) _ A (pushEnv u env)).val at hum
    rw [evalVar_liftVar_eq hp, hpEq, hu1, vnNat_mem_vnNat_iff] at hum
    refine ⟨pn, hpEq, Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩⟩
    intro dn h2dn hdnlt hddvd
    let dr : RankModel δ := ⟨vnNat.{0} dn, vnNat_mem_vonNeumann_of_omega0_le hωδ dn⟩
    have hnot := hno dr
      (by
        change dr.val ∈ _
        rw [evalVar_liftVar_eq hp, hpEq]
        exact vnNat_mem_vnNat_iff.mpr hdnlt)
      (by
        intro hz
        have hz' := (eval_zeroAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) A (pushEnv dr env)).mp hz
        rw [evalVar_v0, ← vnNat_zero] at hz'
        have := vnNat_injective hz'; omega)
      (by
        intro ho1
        have ho1' := (eval_oneAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) A (pushEnv dr env)).mp ho1
        rw [evalVar_v0, ← h1eq] at ho1'
        have := vnNat_injective ho1'; omega)
    have hnd' : ¬ dn ∣ pn := fun hdd => hnot
      ((eval_dvdAt_any hωδ (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hp)
        A (pushEnv dr env) dn pn (by rw [evalVar_v0]) (by rw [evalVar_liftVar_eq hp, hpEq])).mpr hdd)
    exact hnd' hddvd
  · rintro ⟨pn, hpEq, hprime⟩
    refine ⟨(eval_isFiniteOrdAt_any hp A env).mpr ⟨pn, hpEq⟩, ?_, ?_⟩
    · let u : RankModel δ := ⟨vnNat.{0} 1, vnNat_mem_vonNeumann_of_omega0_le hωδ 1⟩
      refine ⟨u, ?_, ?_⟩
      · rw [eval_oneAt_any (ws_varAt (by omega)), evalVar_v0]; exact h1eq
      · change u.val ∈ _
        rw [evalVar_liftVar_eq hp, hpEq]
        exact vnNat_mem_vnNat_iff.mpr hprime.one_lt
    · intro dr hdm hnz hn1
      change dr.val ∈ _ at hdm
      rw [evalVar_liftVar_eq hp, hpEq] at hdm
      rcases mem_vnNat_iff.mp hdm with ⟨dn, hdnlt, hdEq⟩
      have hdn0 : dn ≠ 0 := by
        intro h0; apply hnz
        exact (eval_zeroAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) A (pushEnv dr env)).mpr
          (by rw [evalVar_v0, hdEq, h0, vnNat_zero])
      have hdn1 : dn ≠ 1 := by
        intro h1'; apply hn1
        exact (eval_oneAt_any (ws_varAt (d := d + 1) (k := 0) (by omega)) A (pushEnv dr env)).mpr
          (by rw [evalVar_v0, hdEq, h1', h1eq])
      intro hdvd
      have hdvd' := (eval_dvdAt_any hωδ (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hp)
        A (pushEnv dr env) dn pn (by rw [evalVar_v0, hdEq]) (by rw [evalVar_liftVar_eq hp, hpEq])).mp hdvd
      exact (Nat.prime_def_lt'.mp hprime).2 dn (by omega) hdnlt hdvd'

private theorem nthPrime_succ_iff {i m : ℕ} :
    m = nthPrime (i + 1) ↔
      Nat.Prime m ∧ nthPrime i < m ∧ ∀ q, nthPrime i < q → q < m → ¬ Nat.Prime q := by
  have hnext_no : ∀ q, nthPrime i < q → q < nthPrime (i + 1) → ¬ Nat.Prime q := by
    intro q hgt hlt hq
    have hc : nthPrime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
    have hlt' : Nat.count Nat.Prime q < i + 1 :=
      nthPrime_strictMono.lt_iff_lt.mp (by rwa [hc])
    have hle : q ≤ nthPrime i := by
      rw [← hc]
      exact nthPrime_strictMono.monotone (by omega)
    omega
  constructor
  · rintro rfl
    exact ⟨nthPrime_prime (i + 1), nthPrime_strictMono (by omega), hnext_no⟩
  · rintro ⟨hm, hgt, hno⟩
    rcases Nat.lt_trichotomy m (nthPrime (i + 1)) with hlt | heq | hgt'
    · exact False.elim (hnext_no m hgt hlt hm)
    · exact heq
    · exact False.elim (hno (nthPrime (i + 1)) (nthPrime_strictMono (by omega)) hgt'
        (nthPrime_prime (i + 1)))

/-- `p = nthPrime k` (`nthPrime 0 = 2`) via a finite function graph `F : k + 1 → ω`. -/
def nthPrimeAt (k p : Var) : Formula :=
  exN 2 (.c (succAt (liftBy 2 k) (varAt 0))
    (.c (funcGraphAt (varAt 1) (varAt 0))
      (.c (exN 2 (.c (zeroAt (varAt 1)) (.c (twoAt (varAt 0))
            (graphMapsAt (varAt 3) (varAt 1) (varAt 0)))))
        (.c (allF (impF (.m (varAt 0) (liftBy 3 k))
              (allN 3 (impF (succAt (varAt 3) (varAt 2))
                (impF (graphMapsAt (varAt 5) (varAt 3) (varAt 1))
                  (impF (graphMapsAt (varAt 5) (varAt 2) (varAt 0))
                    (.c (isPrimeAt (varAt 0))
                      (.c (.m (varAt 1) (varAt 0))
                        (allF (impF (.m (varAt 0) (varAt 1))
                          (impF (.m (varAt 2) (varAt 0))
                            (.n (isPrimeAt (varAt 0))))))))))))))
          (graphMapsAt (varAt 1) (liftBy 2 k) (liftBy 2 p))))))

theorem nthPrimeAt_wellScoped {d : ℕ} {k p : Var}
    (hk : WellScopedVar d k = true) (hp : WellScopedVar d p = true) :
    WellScoped d (nthPrimeAt k p) = true := by
  unfold nthPrimeAt
  apply ws_exN (n := 2)
  apply ws_c (succAt_wellScoped (ws_liftBy (n := 2) hk) (ws_varAt (by omega)))
  apply ws_c (funcGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
  apply ws_c
  · apply ws_exN (n := 2)
    apply ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
    exact ws_c (twoAt_ws (ws_varAt (by omega)))
      (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
  · apply ws_c
    · apply allF_wellScoped
      apply impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hk))
      apply ws_allN (n := 3)
      apply impF_wellScoped (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped
        (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped
        (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply ws_c (isPrimeAt_wellScoped (ws_varAt (by omega)))
      apply ws_c (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply allF_wellScoped
      apply impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
      exact ws_n (isPrimeAt_wellScoped (ws_varAt (by omega)))
    · exact graphMapsAt_wellScoped (ws_varAt (by omega))
        (ws_liftBy (n := 2) hk) (ws_liftBy (n := 2) hp)

theorem nthPrimeAt_len_le {d : ℕ} {k p : Var}
    (hk : WellScopedVar d k = true) (hp : WellScopedVar d p = true) :
    (nthPrimeAt k p).len ≤ 15000 + 460 * d := by
  unfold nthPrimeAt
  simp only [exN_len, allN_len, allF_len, impF_len, formula_len_c, formula_len_m, formula_len_n]
  have hs1 := succAt_len_le (ws_liftBy (n := 2) hk) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hfg := funcGraphAt_len_le (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hz := zeroAt_len_le (ws_varAt (d := d + 4) (k := 1) (by omega))
  have h2 := twoAt_len_le (ws_varAt (d := d + 4) (k := 0) (by omega))
  have hgm1 := graphMapsAt_len_le (ws_varAt (d := d + 4) (k := 3) (by omega))
    (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have hs2 := succAt_len_le (ws_varAt (d := d + 6) (k := 3) (by omega))
    (ws_varAt (d := d + 6) (k := 2) (by omega))
  have hgm2 := graphMapsAt_len_le (ws_varAt (d := d + 6) (k := 5) (by omega))
    (ws_varAt (d := d + 6) (k := 3) (by omega)) (ws_varAt (d := d + 6) (k := 1) (by omega))
  have hgm3 := graphMapsAt_len_le (ws_varAt (d := d + 6) (k := 5) (by omega))
    (ws_varAt (d := d + 6) (k := 2) (by omega)) (ws_varAt (d := d + 6) (k := 0) (by omega))
  have hp1 := isPrimeAt_len_le (ws_varAt (d := d + 6) (k := 0) (by omega))
  have hp2 := isPrimeAt_len_le (ws_varAt (d := d + 7) (k := 0) (by omega))
  have hgm4 := graphMapsAt_len_le (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_liftBy (n := 2) hk) (ws_liftBy (n := 2) hp)
  have ek3 := encodeVar_liftBy_of_ws 3 hk
  have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
  have ev1 : (encodeVar (varAt 1)).length = 3 := encodeVar_varAt_len 1
  have ev2 : (encodeVar (varAt 2)).length = 4 := encodeVar_varAt_len 2
  omega

theorem eval_nthPrimeAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {k p : Var}
    (hk : WellScopedVar d k = true) (hp : WellScopedVar d p = true)
    {h : WellScoped d (nthPrimeAt k p) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (kn : ℕ)
    (hkval : (EvalVar k hk A env).val = vnNat.{0} kn) :
    Eval rankMem (nthPrimeAt k p) h A env ↔ (EvalVar p hp A env).val = vnNat.{0} (nthPrime kn) := by
  unfold nthPrimeAt at h ⊢
  simp only [eval_exN_succ', eval_exN_zero', eval_c_iff', eval_allF_iff',
    eval_allN_succ', eval_allN_zero', eval_impF_iff']
  constructor
  · rintro ⟨F, k1, hsc, hfg, ⟨z0, p0, hz0, hp0, hgm0⟩, hstep, hgmOut⟩
    have hsc' := (eval_succAt_any (ws_liftBy (n := 2) hk) (ws_varAt (by omega))
      A (pushEnv k1 (pushEnv F env))).mp hsc
    rw [evalVar_v0, evalVar_liftBy_step hk, evalVar_liftBy_one hk, hkval,
      ← vnNat_succ_eq_insert kn] at hsc'
    have hfg' := (eval_funcGraphAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega))
      A (pushEnv k1 (pushEnv F env))).mp hfg
    rw [evalVar_v1, evalVar_v0, hsc'] at hfg'
    rw [eval_zeroAt_any (ws_varAt (by omega)), evalVar_v1] at hz0
    rw [eval_twoAt_any hωδ (ws_varAt (by omega)), evalVar_v0] at hp0
    have hgm0' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_varAt (by omega))
      A (pushEnv p0 (pushEnv z0 (pushEnv k1 (pushEnv F env))))).mp hgm0
    rw [evalVar_v3, evalVar_v1, evalVar_v0, hz0, hp0, ← vnNat_zero, ← nthPrime_zero] at hgm0'
    have hind : ∀ i ≤ kn, GraphMaps F.val (vnNat.{0} i) (vnNat.{0} (nthPrime i)) := by
      intro i hi
      induction i with
      | zero => exact hgm0'
      | succ i ih =>
          have hprev := ih (by omega)
          rcases hfg'.2 (vnNat.{0} (i + 1)) (vnNat_mem_vnNat_iff.mpr (by omega)) with ⟨pi1, hpi1, _⟩
          let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωδ i⟩
          let i1r : RankModel δ := ⟨vnNat.{0} (i + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ (i + 1)⟩
          let pir : RankModel δ := ⟨vnNat.{0} (nthPrime i), vnNat_mem_vonNeumann_of_omega0_le hωδ (nthPrime i)⟩
          let pi1r : RankModel δ := ⟨pi1, mem_ambient_of_graphMaps hpi1⟩
          rcases hstep ir (by
            change ir.val ∈ _
            rw [evalVar_liftBy_step hk, evalVar_liftBy_step hk,
              evalVar_liftBy_one hk, hkval]
            exact vnNat_mem_vnNat_iff.mpr (by omega)) i1r pir pi1r
            (by
              rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)),
                evalVar_v3, evalVar_v2]
              exact vnNat_succ_eq_insert i)
            (by
              rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
                evalVar_v5, evalVar_v3, evalVar_v1]
              exact hprev)
            (by
              rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
                evalVar_v5, evalVar_v2, evalVar_v0]
              exact hpi1) with ⟨hpr, hlt, hno⟩
          rcases (eval_isPrimeAt_any hωδ (ws_varAt (d := d + 6) (k := 0) (by omega)) A _).mp hpr
            with ⟨m, hmEq, hmPrime⟩
          rw [evalVar_v0] at hmEq
          change pi1 = vnNat.{0} m at hmEq
          change pir.val ∈ pi1r.val at hlt
          change vnNat.{0} (nthPrime i) ∈ pi1 at hlt
          rw [hmEq, vnNat_mem_vnNat_iff] at hlt
          have hmEqN : m = nthPrime (i + 1) := nthPrime_succ_iff.mpr ⟨hmPrime, hlt, by
            intro q hqgt hqlt hqprime
            let qr : RankModel δ := ⟨vnNat.{0} q, vnNat_mem_vonNeumann_of_omega0_le hωδ q⟩
            have hnot := hno qr
              (by change qr.val ∈ pi1; rw [hmEq]; exact vnNat_mem_vnNat_iff.mpr hqlt)
              (by change vnNat.{0} (nthPrime i) ∈ qr.val; exact vnNat_mem_vnNat_iff.mpr hqgt)
            exact hnot ((eval_isPrimeAt_any hωδ (ws_varAt (d := d + 7) (k := 0) (by omega)) A _).mpr
              ⟨q, by rw [evalVar_v0], hqprime⟩)⟩
          rw [← hmEqN, ← hmEq]
          exact hpi1
    have hgmOut' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_liftBy (n := 2) hk) (ws_liftBy (n := 2) hp)
      A (pushEnv k1 (pushEnv F env))).mp hgmOut
    rw [evalVar_v1, evalVar_liftBy_step hk, evalVar_liftBy_one hk,
      evalVar_liftBy_step hp, evalVar_liftBy_one hp, hkval] at hgmOut'
    rcases hfg'.2 (vnNat.{0} kn) (vnNat_mem_vnNat_iff.mpr (by omega)) with ⟨w, _, huniq⟩
    exact (huniq _ hgmOut').trans (huniq _ (hind kn le_rfl)).symm
  · intro hpVal
    let F : RankModel δ := ⟨natSeqGraph (kn + 1) nthPrime,
      natSeqGraph_mem_vonNeumann hωδ (kn + 1) _⟩
    let k1 : RankModel δ := ⟨vnNat.{0} (kn + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ (kn + 1)⟩
    refine ⟨F, k1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_succAt_any (ws_liftBy (n := 2) hk) (ws_varAt (by omega)),
        evalVar_v0, evalVar_liftBy_step hk, evalVar_liftBy_one hk, hkval]
      exact vnNat_succ_eq_insert kn
    · rw [eval_funcGraphAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v1, evalVar_v0]
      exact isFuncGraph_natSeqGraph (kn + 1) nthPrime
    · let z0 : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωδ 0⟩
      let p0 : RankModel δ := ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le hωδ 2⟩
      refine ⟨z0, p0, ?_, ?_, ?_⟩
      · rw [eval_zeroAt_any (ws_varAt (by omega)), evalVar_v1]; exact vnNat_zero
      · rw [eval_twoAt_any hωδ (ws_varAt (by omega)), evalVar_v0]
      · rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_varAt (by omega)), evalVar_v3, evalVar_v1, evalVar_v0]
        dsimp only [z0, p0]
        exact (graphMaps_natSeqGraph_vnNat_iff (by omega)).mpr (by simp [nthPrime_zero])
    · intro ir him i1r pir pi1r hsc hgm1 hgm2
      change ir.val ∈ _ at him
      rw [evalVar_liftBy_step hk, evalVar_liftBy_step hk,
        evalVar_liftBy_one hk, hkval] at him
      rcases mem_vnNat_iff.mp him with ⟨i, hi, hiEq⟩
      rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v3, evalVar_v2, hiEq, ← vnNat_succ_eq_insert i] at hsc
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v5, evalVar_v3, evalVar_v1, hiEq] at hgm1
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v5, evalVar_v2, evalVar_v0, hsc] at hgm2
      have hpiEq := (graphMaps_natSeqGraph_vnNat_iff (by omega)).mp hgm1
      have hpi1Eq := (graphMaps_natSeqGraph_vnNat_iff (by omega)).mp hgm2
      have hspec := nthPrime_succ_iff.mp (rfl : nthPrime (i + 1) = nthPrime (i + 1))
      refine ⟨?_, ?_, ?_⟩
      · rw [eval_isPrimeAt_any hωδ (ws_varAt (by omega))]
        exact ⟨nthPrime (i + 1), by rw [evalVar_v0]; exact hpi1Eq, hspec.1⟩
      · change pir.val ∈ pi1r.val
        rw [hpiEq, hpi1Eq, vnNat_mem_vnNat_iff]
        exact hspec.2.1
      · intro qr hq1 hq2
        change qr.val ∈ _ at hq1
        rw [evalVar_v1, hpi1Eq] at hq1
        rcases mem_vnNat_iff.mp hq1 with ⟨q, hqlt, hqEq⟩
        change _ ∈ qr.val at hq2
        rw [evalVar_v2, hpiEq, hqEq, vnNat_mem_vnNat_iff] at hq2
        intro hqp
        rcases (eval_isPrimeAt_any hωδ (ws_varAt (d := d + 7) (k := 0) (by omega)) A _).mp hqp
          with ⟨qn, hqnEq, hqnP⟩
        rw [evalVar_v0, hqEq] at hqnEq
        have := vnNat_injective hqnEq
        subst this
        exact hspec.2.2 q hq2 hqlt hqnP
    · rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
        (ws_liftBy (n := 2) hk) (ws_liftBy (n := 2) hp),
        evalVar_v1, evalVar_liftBy_step hk, evalVar_liftBy_one hk,
        evalVar_liftBy_step hp, evalVar_liftBy_one hp, hkval, hpVal]
      exact (graphMaps_natSeqGraph_vnNat_iff (by omega)).mpr rfl

/-! ## Section 5: `minFacAt` and `minFacSplitAt` -/

/-- `p = m.minFac` for `m ≥ 2`. -/
def minFacAt (m p : Var) : Formula :=
  .c (isPrimeAt p)
    (.c (dvdAt p m)
      (allF (impF (.m (varAt 0) (liftVar p))
        (impF (isPrimeAt (varAt 0))
          (.n (dvdAt (varAt 0) (liftVar m)))))))

theorem minFacAt_wellScoped {d : ℕ} {m p : Var}
    (hm : WellScopedVar d m = true) (hp : WellScopedVar d p = true) :
    WellScoped d (minFacAt m p) = true := by
  unfold minFacAt
  apply ws_c (isPrimeAt_wellScoped hp)
  apply ws_c (dvdAt_wellScoped hp hm)
  apply allF_wellScoped
  apply impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hp))
  apply impF_wellScoped (isPrimeAt_wellScoped (ws_varAt (by omega)))
  exact ws_n (dvdAt_wellScoped (ws_varAt (by omega)) (liftVar_wellScoped hm))

theorem minFacAt_len_le {d : ℕ} {m p : Var}
    (hm : WellScopedVar d m = true) (hp : WellScopedVar d p = true) :
    (minFacAt m p).len ≤ 19800 + 660 * d := by
  unfold minFacAt
  simp only [formula_len_c, formula_len_m, formula_len_n, allF_len, impF_len]
  have hp1 := isPrimeAt_len_le hp
  have hd1 := dvdAt_len_le hp hm
  have hp2 := isPrimeAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega))
  have hd2 := dvdAt_len_le (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hm)
  have ep := encodeVar_liftVar_of_ws hp
  have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
  omega

theorem eval_minFacAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {m p : Var}
    (hm : WellScopedVar d m = true) (hp : WellScopedVar d p = true)
    {h : WellScoped d (minFacAt m p) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (mn : ℕ) (hmn : 2 ≤ mn)
    (hmval : (EvalVar m hm A env).val = vnNat.{0} mn) :
    Eval rankMem (minFacAt m p) h A env ↔ (EvalVar p hp A env).val = vnNat.{0} mn.minFac := by
  have hmfp : Nat.Prime mn.minFac := Nat.minFac_prime (by omega)
  unfold minFacAt at h ⊢
  simp only [eval_c_iff', eval_allF_iff', eval_impF_iff']
  constructor
  · rintro ⟨hpr, hdvd, hmin⟩
    rcases (eval_isPrimeAt_any hωδ hp A env).mp hpr with ⟨pn, hpEq, hpPrime⟩
    have hpdvd : pn ∣ mn :=
      (eval_dvdAt_any hωδ hp hm A env pn mn hpEq hmval).mp hdvd
    have hle : mn.minFac ≤ pn := Nat.minFac_le_of_dvd hpPrime.two_le hpdvd
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      let qr : RankModel δ := ⟨vnNat.{0} mn.minFac, vnNat_mem_vonNeumann_of_omega0_le hωδ mn.minFac⟩
      have hnot := hmin qr
        (by change qr.val ∈ _; rw [evalVar_liftVar_eq hp, hpEq]; exact vnNat_mem_vnNat_iff.mpr hlt)
        ((eval_isPrimeAt_any hωδ (ws_varAt (d := d + 1) (k := 0) (by omega)) A (pushEnv qr env)).mpr
          ⟨mn.minFac, by rw [evalVar_v0], hmfp⟩)
      exact hnot ((eval_dvdAt_any hωδ (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hm)
        A (pushEnv qr env) mn.minFac mn (by rw [evalVar_v0]) (by rw [evalVar_liftVar_eq hm, hmval])).mpr
        (Nat.minFac_dvd mn))
    · rw [hpEq, heq]
  · intro hpEq
    refine ⟨(eval_isPrimeAt_any hωδ hp A env).mpr ⟨mn.minFac, hpEq, hmfp⟩,
      (eval_dvdAt_any hωδ hp hm A env mn.minFac mn hpEq hmval).mpr (Nat.minFac_dvd mn), ?_⟩
    intro qr hqm hqpr
    change qr.val ∈ _ at hqm
    rw [evalVar_liftVar_eq hp, hpEq] at hqm
    rcases mem_vnNat_iff.mp hqm with ⟨q, hqlt, hqEq⟩
    rcases (eval_isPrimeAt_any hωδ (ws_varAt (d := d + 1) (k := 0) (by omega)) A (pushEnv qr env)).mp hqpr
      with ⟨qn, hqnEq, hqnP⟩
    rw [evalVar_v0, hqEq] at hqnEq
    have := vnNat_injective hqnEq
    subst this
    intro hqd
    have hqd' := (eval_dvdAt_any hωδ (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hm)
      A (pushEnv qr env) q mn (by rw [evalVar_v0, hqEq]) (by rw [evalVar_liftVar_eq hm, hmval])).mp hqd
    exact absurd (Nat.minFac_le_of_dvd hqnP.two_le hqd') (by omega)

private theorem minFacSplit_unique {m p v j : ℕ} (hm : 2 ≤ m)
    (hp : p = m.minFac) (hmul : p ^ v * j = m) (hnd : ¬ p ∣ j) :
    v = (minFacSplit m).1 ∧ j = (minFacSplit m).2 := by
  subst hp
  have hs := minFacSplit_spec hm
  have hpr : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
  have heq : m.minFac ^ v * j = m.minFac ^ (minFacSplit m).1 * (minFacSplit m).2 :=
    hmul.trans hs.1
  have hjn0 : j ≠ 0 := fun h => by rw [h, mul_zero] at hmul; omega
  have hj'n0 : (minFacSplit m).2 ≠ 0 := by have := hs.2.2.2; omega
  have hv : v = (minFacSplit m).1 := by
    have hf := congrArg (fun n : ℕ => n.factorization m.minFac) heq
    rw [Nat.factorization_mul (pow_ne_zero v hpr.ne_zero) hjn0,
      Nat.factorization_mul (pow_ne_zero _ hpr.ne_zero) hj'n0,
      add_apply, add_apply,
      Nat.factorization_pow_self hpr, Nat.factorization_pow_self hpr,
      Nat.factorization_eq_zero_of_not_dvd hnd,
      Nat.factorization_eq_zero_of_not_dvd hs.2.1] at hf
    simpa using hf
  refine ⟨hv, ?_⟩
  rw [hv] at heq
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hpr.pos) heq

/-- `(v, j) = minFacSplit m` for `m ≥ 2`: `m = m.minFac ^ v * j ∧ ¬ m.minFac ∣ j`. -/
def minFacSplitAt (m v j : Var) : Formula :=
  exN 2 (.c (minFacAt (liftBy 2 m) (varAt 1))
    (.c (isFiniteOrdAt (liftBy 2 v))
      (.c (isFiniteOrdAt (liftBy 2 j))
        (.c (powAt (varAt 1) (liftBy 2 v) (varAt 0))
          (.c (mulAt (varAt 0) (liftBy 2 j) (liftBy 2 m))
            (.n (dvdAt (varAt 1) (liftBy 2 j))))))))

theorem minFacSplitAt_wellScoped {d : ℕ} {m v j : Var}
    (hm : WellScopedVar d m = true) (hv : WellScopedVar d v = true)
    (hj : WellScopedVar d j = true) :
    WellScoped d (minFacSplitAt m v j) = true := by
  unfold minFacSplitAt
  apply ws_exN (n := 2)
  apply ws_c (minFacAt_wellScoped (ws_liftBy (n := 2) hm) (ws_varAt (by omega)))
  apply ws_c (isFiniteOrdAt_wellScoped (ws_liftBy (n := 2) hv))
  apply ws_c (isFiniteOrdAt_wellScoped (ws_liftBy (n := 2) hj))
  apply ws_c (powAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 2) hv) (ws_varAt (by omega)))
  exact ws_c (mulAt_relWellScoped2 (ws_varAt (by omega)) (ws_liftBy (n := 2) hj) (ws_liftBy (n := 2) hm))
    (ws_n (dvdAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 2) hj)))

theorem minFacSplitAt_len_le {d : ℕ} {m v j : Var}
    (hm : WellScopedVar d m = true) (hv : WellScopedVar d v = true)
    (hj : WellScopedVar d j = true) :
    (minFacSplitAt m v j).len ≤ 40000 + 1250 * d := by
  unfold minFacSplitAt
  simp only [exN_len, formula_len_c, formula_len_n]
  have hmf := minFacAt_len_le (ws_liftBy (n := 2) hm) (ws_varAt (d := d + 2) (k := 1) (by omega))
  have hfv := isFiniteOrdAt_len_le (ws_liftBy (n := 2) hv)
  have hfj := isFiniteOrdAt_len_le (ws_liftBy (n := 2) hj)
  have hpw := powAt_len_le (ws_varAt (d := d + 2) (k := 1) (by omega))
    (ws_liftBy (n := 2) hv) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hml := mulAt_len_le (ws_varAt (d := d + 2) (k := 0) (by omega))
    (ws_liftBy (n := 2) hj) (ws_liftBy (n := 2) hm)
  have hdv := dvdAt_len_le (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_liftBy (n := 2) hj)
  omega

theorem eval_minFacSplitAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {m v j : Var}
    (hm : WellScopedVar d m = true) (hv : WellScopedVar d v = true)
    (hj : WellScopedVar d j = true) {h : WellScoped d (minFacSplitAt m v j) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (mn : ℕ) (hmn : 2 ≤ mn)
    (hmval : (EvalVar m hm A env).val = vnNat.{0} mn) :
    Eval rankMem (minFacSplitAt m v j) h A env ↔
      (EvalVar v hv A env).val = vnNat.{0} (minFacSplit mn).1 ∧
        (EvalVar j hj A env).val = vnNat.{0} (minFacSplit mn).2 := by
  unfold minFacSplitAt at h ⊢
  simp only [eval_exN_succ', eval_exN_zero', eval_c_iff']
  constructor
  · rintro ⟨p, pv, hmf, hfv, hfj, hpw, hml, hnd⟩
    have hpEq := (eval_minFacAt_any hωδ (ws_liftBy (n := 2) hm) (ws_varAt (by omega))
      A (pushEnv pv (pushEnv p env)) mn hmn
      (by rw [evalVar_liftBy_step hm, evalVar_liftBy_one hm, hmval])).mp hmf
    rw [evalVar_v1] at hpEq
    rcases (eval_isFiniteOrdAt_any (ws_liftBy (n := 2) hv) A _).mp hfv with ⟨vn, hvEq⟩
    rw [evalVar_liftBy_step hv, evalVar_liftBy_one hv] at hvEq
    rcases (eval_isFiniteOrdAt_any (ws_liftBy (n := 2) hj) A _).mp hfj with ⟨jn, hjEq⟩
    rw [evalVar_liftBy_step hj, evalVar_liftBy_one hj] at hjEq
    have hpvEq := (eval_powAt_any hωδ (ws_varAt (by omega)) (ws_liftBy (n := 2) hv)
      (ws_varAt (by omega)) A _ mn.minFac vn
      (by rw [evalVar_v1]; exact hpEq)
      (by rw [evalVar_liftBy_step hv, evalVar_liftBy_one hv, hvEq])).mp hpw
    rw [evalVar_v0] at hpvEq
    have hmulEq := (eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_liftBy (n := 2) hj)
      (ws_liftBy (n := 2) hm) A _ (mn.minFac ^ vn) jn
      (by rw [evalVar_v0]; exact hpvEq)
      (by rw [evalVar_liftBy_step hj, evalVar_liftBy_one hj, hjEq])).mp hml
    rw [evalVar_liftBy_step hm, evalVar_liftBy_one hm, hmval] at hmulEq
    have hnd' : ¬ mn.minFac ∣ jn := fun hd => hnd
      ((eval_dvdAt_any hωδ (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_liftBy (n := 2) hj)
        A (pushEnv pv (pushEnv p env)) mn.minFac jn (by rw [evalVar_v1]; exact hpEq)
        (by rw [evalVar_liftBy_step hj, evalVar_liftBy_one hj, hjEq])).mpr hd)
    rcases minFacSplit_unique hmn rfl (vnNat_injective hmulEq).symm hnd' with ⟨hve, hje⟩
    exact ⟨by rw [hvEq, hve], by rw [hjEq, hje]⟩
  · rintro ⟨hvEq, hjEq⟩
    have hs := minFacSplit_spec hmn
    let p : RankModel δ := ⟨vnNat.{0} mn.minFac, vnNat_mem_vonNeumann_of_omega0_le hωδ mn.minFac⟩
    let pv : RankModel δ := ⟨vnNat.{0} (mn.minFac ^ (minFacSplit mn).1),
      vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    refine ⟨p, pv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_minFacAt_any hωδ (ws_liftBy (n := 2) hm) (ws_varAt (by omega))
        A (pushEnv pv (pushEnv p env)) mn hmn
        (by rw [evalVar_liftBy_step hm, evalVar_liftBy_one hm, hmval]), evalVar_v1]
    · rw [eval_isFiniteOrdAt_any (ws_liftBy (n := 2) hv),
        evalVar_liftBy_step hv, evalVar_liftBy_one hv, hvEq]
      exact ⟨(minFacSplit mn).1, rfl⟩
    · rw [eval_isFiniteOrdAt_any (ws_liftBy (n := 2) hj),
        evalVar_liftBy_step hj, evalVar_liftBy_one hj, hjEq]
      exact ⟨(minFacSplit mn).2, rfl⟩
    · rw [eval_powAt_any hωδ (ws_varAt (by omega)) (ws_liftBy (n := 2) hv)
        (ws_varAt (by omega)) A _ mn.minFac (minFacSplit mn).1
        (by rw [evalVar_v1])
        (by rw [evalVar_liftBy_step hv, evalVar_liftBy_one hv, hvEq]), evalVar_v0]
    · rw [eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_liftBy (n := 2) hj)
        (ws_liftBy (n := 2) hm) A _ (mn.minFac ^ (minFacSplit mn).1) (minFacSplit mn).2
        (by rw [evalVar_v0])
        (by rw [evalVar_liftBy_step hj, evalVar_liftBy_one hj, hjEq]),
        evalVar_liftBy_step hm, evalVar_liftBy_one hm, hmval, ← hs.1]
    · intro hd
      exact hs.2.1 ((eval_dvdAt_any hωδ (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_liftBy (n := 2) hj)
        A (pushEnv pv (pushEnv p env)) mn.minFac (minFacSplit mn).2 (by rw [evalVar_v1])
        (by rw [evalVar_liftBy_step hj, evalVar_liftBy_one hj, hjEq])).mp hd)

/-! ## Section 6: `origEncodeGraphAt` (`out = origEncode xs`) -/

private theorem origEncodeProd_append (k : ℕ) (as bs : List ℕ) :
    origEncodeProd k (as ++ bs) =
      origEncodeProd k as * origEncodeProd (k + as.length) bs := by
  induction as generalizing k with
  | nil => simp [origEncodeProd]
  | cons a t ih =>
      simp only [List.cons_append, origEncodeProd, ih (k + 1), List.length_cons]
      have hidx : k + 1 + t.length = k + (t.length + 1) := by omega
      rw [hidx, mul_assoc]

private noncomputable def encodePrefix (xs : List ℕ) : ℕ → ℕ
  | 0 => 2 ^ xs.length
  | i + 1 =>
      if hi : i < xs.length then encodePrefix xs i * nthPrime (i + 1) ^ xs[i]
      else encodePrefix xs i

private theorem encodePrefix_eq (xs : List ℕ) :
    ∀ i ≤ xs.length, encodePrefix xs i = 2 ^ xs.length * origEncodeProd 0 (xs.take i) := by
  intro i hi
  induction i with
  | zero => simp [encodePrefix, origEncodeProd]
  | succ i ih =>
      have hilt : i < xs.length := by omega
      simp only [encodePrefix, hilt, dite_true, ih (by omega)]
      rw [List.take_succ_eq_append_getElem hilt, origEncodeProd_append 0 (xs.take i) [xs[i]]]
      have hlen : (xs.take i).length = i := List.length_take_of_le (by omega)
      simp only [hlen, zero_add, origEncodeProd, mul_one, mul_assoc]

private theorem encodePrefix_full (xs : List ℕ) :
    encodePrefix xs xs.length = origEncode xs + 1 := by
  rw [encodePrefix_eq xs xs.length le_rfl, List.take_length, origEncode_succ]

/-- `out = origEncode xs` for a sequence graph `L` of length `n`. -/
def origEncodeGraphAt (n L out : Var) : Formula :=
  exN 4 (.c (succAt (liftBy 4 n) (varAt 3))
    (.c (funcGraphAt (varAt 2) (varAt 3))
      (.c (exN 2 (.c (zeroAt (varAt 1))
            (.c (twoAt (varAt 0))
              (.c (powAt (varAt 0) (liftBy 6 n) (varAt 3))
                (graphMapsAt (varAt 4) (varAt 1) (varAt 3))))))
        (.c (allF (impF (.m (varAt 0) (liftBy 5 n))
              (allN 6 (impF (succAt (varAt 6) (varAt 5))
                (impF (graphMapsAt (varAt 9) (varAt 6) (varAt 4))
                  (impF (nthPrimeAt (varAt 5) (varAt 3))
                    (impF (graphMapsAt (liftBy 11 L) (varAt 6) (varAt 2))
                      (impF (powAt (varAt 3) (varAt 2) (varAt 1))
                        (impF (mulAt (varAt 4) (varAt 1) (varAt 0))
                          (graphMapsAt (varAt 9) (varAt 5) (varAt 0)))))))))))
          (.c (graphMapsAt (varAt 2) (liftBy 4 n) (varAt 0))
            (succAt (liftBy 4 out) (varAt 0)))))))

theorem origEncodeGraphAt_wellScoped {d : ℕ} {n L out : Var}
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (origEncodeGraphAt n L out) = true := by
  unfold origEncodeGraphAt
  apply ws_exN (n := 4)
  apply ws_c (succAt_wellScoped (ws_liftBy (n := 4) hn) (ws_varAt (by omega)))
  apply ws_c (funcGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
  apply ws_c
  · apply ws_exN (n := 2)
    apply ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
    apply ws_c (twoAt_ws (ws_varAt (by omega)))
    exact ws_c (powAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 6) hn) (ws_varAt (by omega)))
      (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
  · apply ws_c
    · apply allF_wellScoped
      apply impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 5) hn))
      apply ws_allN (n := 6)
      apply impF_wellScoped (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped
        (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped (nthPrimeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped
        (graphMapsAt_wellScoped (ws_liftBy (n := 11) hL) (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped
        (powAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      exact impF_wellScoped
        (mulAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
        (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
    · exact ws_c (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 4) hn) (ws_varAt (by omega)))
        (succAt_wellScoped (ws_liftBy (n := 4) ho) (ws_varAt (by omega)))

theorem origEncodeGraphAt_len_le {d : ℕ} {n L out : Var}
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true)
    (ho : WellScopedVar d out = true) :
    (origEncodeGraphAt n L out).len ≤ 46000 + 1200 * d := by
  unfold origEncodeGraphAt
  simp only [exN_len, allN_len, allF_len, impF_len, formula_len_c, formula_len_m]
  have hs1 := succAt_len_le (ws_liftBy (n := 4) hn) (ws_varAt (d := d + 4) (k := 3) (by omega))
  have hfg := funcGraphAt_len_le (ws_varAt (d := d + 4) (k := 2) (by omega))
    (ws_varAt (d := d + 4) (k := 3) (by omega))
  have hz := zeroAt_len_le (ws_varAt (d := d + 6) (k := 1) (by omega))
  have h2 := twoAt_len_le (ws_varAt (d := d + 6) (k := 0) (by omega))
  have hpw1 := powAt_len_le (ws_varAt (d := d + 6) (k := 0) (by omega))
    (ws_liftBy (n := 6) hn) (ws_varAt (d := d + 6) (k := 3) (by omega))
  have hgm1 := graphMapsAt_len_le (ws_varAt (d := d + 6) (k := 4) (by omega))
    (ws_varAt (d := d + 6) (k := 1) (by omega)) (ws_varAt (d := d + 6) (k := 3) (by omega))
  have hs2 := succAt_len_le (ws_varAt (d := d + 11) (k := 6) (by omega))
    (ws_varAt (d := d + 11) (k := 5) (by omega))
  have hgm2 := graphMapsAt_len_le (ws_varAt (d := d + 11) (k := 9) (by omega))
    (ws_varAt (d := d + 11) (k := 6) (by omega)) (ws_varAt (d := d + 11) (k := 4) (by omega))
  have hnp := nthPrimeAt_len_le (ws_varAt (d := d + 11) (k := 5) (by omega))
    (ws_varAt (d := d + 11) (k := 3) (by omega))
  have hgm3 := graphMapsAt_len_le (ws_liftBy (n := 11) hL)
    (ws_varAt (d := d + 11) (k := 6) (by omega)) (ws_varAt (d := d + 11) (k := 2) (by omega))
  have hpw2 := powAt_len_le (ws_varAt (d := d + 11) (k := 3) (by omega))
    (ws_varAt (d := d + 11) (k := 2) (by omega)) (ws_varAt (d := d + 11) (k := 1) (by omega))
  have hml := mulAt_len_le (ws_varAt (d := d + 11) (k := 4) (by omega))
    (ws_varAt (d := d + 11) (k := 1) (by omega)) (ws_varAt (d := d + 11) (k := 0) (by omega))
  have hgm4 := graphMapsAt_len_le (ws_varAt (d := d + 11) (k := 9) (by omega))
    (ws_varAt (d := d + 11) (k := 5) (by omega)) (ws_varAt (d := d + 11) (k := 0) (by omega))
  have hgm5 := graphMapsAt_len_le (ws_varAt (d := d + 4) (k := 2) (by omega))
    (ws_liftBy (n := 4) hn) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have hs3 := succAt_len_le (ws_liftBy (n := 4) ho) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have en5 := encodeVar_liftBy_of_ws 5 hn
  have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
  omega

private theorem evalVar_liftBy_4 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    (a y1 y2 y3 y4 : M) (env : Fin d → M) :
    EvalVar (liftBy 4 v) (ws_liftBy (n := 4) hv) a (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env)))) =
      EvalVar v hv a env := by
  rw [evalVar_liftBy_step hv, evalVar_liftBy_step hv, evalVar_liftBy_step hv, evalVar_liftBy_one hv]

private theorem evalVar_liftBy_5 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    (a y1 y2 y3 y4 y5 : M) (env : Fin d → M) :
    EvalVar (liftBy 5 v) (ws_liftBy (n := 5) hv) a
      (pushEnv y5 (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env))))) =
      EvalVar v hv a env := by
  rw [evalVar_liftBy_step hv, evalVar_liftBy_4 hv]

private theorem evalVar_liftBy_6 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    (a y1 y2 y3 y4 y5 y6 : M) (env : Fin d → M) :
    EvalVar (liftBy 6 v) (ws_liftBy (n := 6) hv) a
      (pushEnv y6 (pushEnv y5 (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env)))))) =
      EvalVar v hv a env := by
  rw [evalVar_liftBy_step hv, evalVar_liftBy_5 hv]

private theorem evalVar_liftBy_11 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    (a y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : M) (env : Fin d → M) :
    EvalVar (liftBy 11 v) (ws_liftBy (n := 11) hv) a
      (pushEnv y11 (pushEnv y10 (pushEnv y9 (pushEnv y8 (pushEnv y7 (pushEnv y6
        (pushEnv y5 (pushEnv y4 (pushEnv y3 (pushEnv y2 (pushEnv y1 env))))))))))) =
      EvalVar v hv a env := by
  rw [evalVar_liftBy_step hv, evalVar_liftBy_step hv, evalVar_liftBy_step hv,
    evalVar_liftBy_step hv, evalVar_liftBy_step hv, evalVar_liftBy_6 hv]

theorem eval_origEncodeGraphAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {n L out : Var}
    (hn : WellScopedVar d n = true) (hL : WellScopedVar d L = true)
    (ho : WellScopedVar d out = true) {h : WellScoped d (origEncodeGraphAt n L out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (nn : ℕ) (xs : List ℕ)
    (hnval : (EvalVar n hn A env).val = vnNat.{0} nn)
    (hseq : IsNatSeqGraph nn (EvalVar L hL A env).val xs) :
    Eval rankMem (origEncodeGraphAt n L out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (origEncode xs) := by
  have hxlen : xs.length = nn := hseq.1
  unfold origEncodeGraphAt at h ⊢
  simp only [eval_exN_succ', eval_exN_zero', eval_c_iff', eval_allF_iff',
    eval_allN_succ', eval_allN_zero', eval_impF_iff']
  constructor
  · rintro ⟨n1, P, p2n, Pn, hsc1, hfg, ⟨z0, t2, hz0, ht2, hpw0, hgm0⟩, hstep, hgmOut, hscOut⟩
    have hsc1' := (eval_succAt_any (ws_liftBy (n := 4) hn) (ws_varAt (by omega)) A _).mp hsc1
    rw [evalVar_v3, evalVar_liftBy_4 hn, hnval, ← vnNat_succ_eq_insert nn] at hsc1'
    have hfg' := (eval_funcGraphAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hfg
    rw [evalVar_v2, evalVar_v3, hsc1'] at hfg'
    rw [eval_zeroAt_any (ws_varAt (by omega)), evalVar_v1] at hz0
    rw [eval_twoAt_any hωδ (ws_varAt (by omega)), evalVar_v0] at ht2
    have hp2nEq := (eval_powAt_any hωδ (ws_varAt (by omega)) (ws_liftBy (n := 6) hn)
      (ws_varAt (by omega)) A _ 2 nn
      (by rw [evalVar_v0]; exact ht2)
      (by rw [evalVar_liftBy_6 hn, hnval])).mp hpw0
    rw [evalVar_v3] at hp2nEq
    have hgm0' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hgm0
    rw [evalVar_v4, evalVar_v1, evalVar_v3, hz0, hp2nEq, ← vnNat_zero] at hgm0'
    have hind : ∀ i ≤ nn, GraphMaps P.val (vnNat.{0} i) (vnNat.{0} (encodePrefix xs i)) := by
      intro i hi
      induction i with
      | zero => simpa [encodePrefix, hxlen] using hgm0'
      | succ i ih =>
          have hprev := ih (by omega)
          have hilt : i < xs.length := by omega
          let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωδ i⟩
          let i1r : RankModel δ := ⟨vnNat.{0} (i + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ (i + 1)⟩
          let pir : RankModel δ := ⟨vnNat.{0} (encodePrefix xs i), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
          let pnir : RankModel δ := ⟨vnNat.{0} (nthPrime (i + 1)), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
          let xir : RankModel δ := ⟨vnNat.{0} (xs[i]'hilt), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
          let xpowr : RankModel δ := ⟨vnNat.{0} (nthPrime (i + 1) ^ xs[i]'hilt),
            vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
          let prodr : RankModel δ := ⟨vnNat.{0} (encodePrefix xs i * nthPrime (i + 1) ^ xs[i]'hilt),
            vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
          have hgmStep := hstep ir (by
            change ir.val ∈ _
            rw [evalVar_liftBy_5 hn, hnval]
            exact vnNat_mem_vnNat_iff.mpr (by omega)) i1r pir pnir xir xpowr prodr
            (by rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)),
                  evalVar_v6, evalVar_v5]; exact vnNat_succ_eq_insert i)
            (by rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
                  evalVar_v9, evalVar_v6, evalVar_v4]; exact hprev)
            (by rw [eval_nthPrimeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) A _ (i + 1)
                  (by rw [evalVar_v5]), evalVar_v3])
            (by rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 11) hL) (ws_varAt (by omega)) (ws_varAt (by omega)),
                  evalVar_liftBy_11 hL, evalVar_v6, evalVar_v2]
                exact hseq.2.2 i (by omega))
            (by rw [eval_powAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                  A _ (nthPrime (i + 1)) (xs[i]'hilt) (by rw [evalVar_v3]) (by rw [evalVar_v2]),
                  evalVar_v1])
            (by rw [eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
                  A _ (encodePrefix xs i) (nthPrime (i + 1) ^ xs[i]'hilt) (by rw [evalVar_v4]) (by rw [evalVar_v1]),
                  evalVar_v0])
          rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
            evalVar_v9, evalVar_v5, evalVar_v0] at hgmStep
          simpa [encodePrefix, hilt] using hgmStep
    have hgmOut' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_liftBy (n := 4) hn) (ws_varAt (by omega)) A _).mp hgmOut
    rw [evalVar_v2, evalVar_liftBy_4 hn, evalVar_v0, hnval] at hgmOut'
    rcases hfg'.2 (vnNat.{0} nn) (vnNat_mem_vnNat_iff.mpr (by omega)) with ⟨w, _, huniq⟩
    have hPnEq : Pn.val = vnNat.{0} (origEncode xs + 1) := by
      have := (huniq _ hgmOut').trans (huniq _ (hind nn le_rfl)).symm
      rwa [← hxlen, encodePrefix_full] at this
    have hscOut' := (eval_succAt_any (ws_liftBy (n := 4) ho) (ws_varAt (by omega)) A _).mp hscOut
    rw [evalVar_v0, evalVar_liftBy_4 ho, hPnEq, vnNat_succ_eq_insert (origEncode xs)] at hscOut'
    exact insert_self_inj hscOut'.symm
  · intro hoVal
    let n1 : RankModel δ := ⟨vnNat.{0} (nn + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ (nn + 1)⟩
    let P : RankModel δ := ⟨natSeqGraph (nn + 1) (encodePrefix xs),
      natSeqGraph_mem_vonNeumann hωδ (nn + 1) _⟩
    let p2n : RankModel δ := ⟨vnNat.{0} (2 ^ nn), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let Pn : RankModel δ := ⟨vnNat.{0} (origEncode xs + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    refine ⟨n1, P, p2n, Pn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_succAt_any (ws_liftBy (n := 4) hn) (ws_varAt (by omega)),
        evalVar_v3, evalVar_liftBy_4 hn, hnval]
      exact vnNat_succ_eq_insert nn
    · rw [eval_funcGraphAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v2, evalVar_v3]
      exact isFuncGraph_natSeqGraph (nn + 1) _
    · let z0 : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωδ 0⟩
      let t2 : RankModel δ := ⟨vnNat.{0} 2, vnNat_mem_vonNeumann_of_omega0_le hωδ 2⟩
      refine ⟨z0, t2, ?_, ?_, ?_, ?_⟩
      · rw [eval_zeroAt_any (ws_varAt (by omega)), evalVar_v1]; exact vnNat_zero
      · rw [eval_twoAt_any hωδ (ws_varAt (by omega)), evalVar_v0]
      · rw [eval_powAt_any hωδ (ws_varAt (by omega)) (ws_liftBy (n := 6) hn) (ws_varAt (by omega))
          A _ 2 nn (by rw [evalVar_v0]) (by rw [evalVar_liftBy_6 hn, hnval]), evalVar_v3]
      · rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
          evalVar_v4, evalVar_v1, evalVar_v3]
        dsimp only [z0, p2n]
        exact (graphMaps_natSeqGraph_vnNat_iff (by omega)).mpr (by simp [encodePrefix, hxlen])
    · intro ir him i1r pir pnir xir xpowr prodr hsc hgmP hnp hgmL hpw hml
      change ir.val ∈ _ at him
      rw [evalVar_liftBy_5 hn, hnval] at him
      rcases mem_vnNat_iff.mp him with ⟨i, hi, hiEq⟩
      have hilt : i < xs.length := by omega
      rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v6, evalVar_v5, hiEq, ← vnNat_succ_eq_insert i] at hsc
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v9, evalVar_v6, evalVar_v4, hiEq] at hgmP
      have hpiEq := (graphMaps_natSeqGraph_vnNat_iff (by omega)).mp hgmP
      have hpniEq := (eval_nthPrimeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) A _ (i + 1)
        (by rw [evalVar_v5, hsc])).mp hnp
      rw [evalVar_v3] at hpniEq
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 11) hL) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_liftBy_11 hL, evalVar_v6, evalVar_v2, hiEq] at hgmL
      rcases hseq.2.1.2 (vnNat.{0} i) (vnNat_mem_vnNat_iff.mpr hi) with ⟨_, _, huniqL⟩
      have hxiEq : xir.val = vnNat.{0} (xs[i]'hilt) :=
        (huniqL _ hgmL).trans (huniqL _ (hseq.2.2 i hilt)).symm
      have hxpowEq := (eval_powAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        A _ (nthPrime (i + 1)) (xs[i]'hilt)
        (by rw [evalVar_v3]; exact hpniEq) (by rw [evalVar_v2]; exact hxiEq)).mp hpw
      rw [evalVar_v1] at hxpowEq
      have hprodEq := (eval_mulAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        A _ (encodePrefix xs i) (nthPrime (i + 1) ^ xs[i]'hilt)
        (by rw [evalVar_v4]; exact hpiEq) (by rw [evalVar_v1]; exact hxpowEq)).mp hml
      rw [evalVar_v0] at hprodEq
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v9, evalVar_v5, evalVar_v0, hsc, hprodEq]
      exact (graphMaps_natSeqGraph_vnNat_iff (by omega)).mpr (by simp [encodePrefix, hilt])
    · rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_liftBy (n := 4) hn) (ws_varAt (by omega)),
        evalVar_v2, evalVar_liftBy_4 hn, evalVar_v0, hnval]
      exact (graphMaps_natSeqGraph_vnNat_iff (by omega)).mpr (by rw [← hxlen, encodePrefix_full])
    · rw [eval_succAt_any (ws_liftBy (n := 4) ho) (ws_varAt (by omega)),
        evalVar_v0, evalVar_liftBy_4 ho, hoVal]
      dsimp only [Pn]
      exact vnNat_succ_eq_insert (origEncode xs)

/-! ## Section 7: `eqOrdAt`, `isBijAt`, and `finSumAt` -/

/-- Ordinal equality `a = b` via trichotomy (`a ∉ b ∧ b ∉ a`). -/
def eqOrdAt (a b : Var) : Formula :=
  .c (.n (.m a b)) (.n (.m b a))

theorem eqOrdAt_wellScoped {d : ℕ} {a b : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true) :
    WellScoped d (eqOrdAt a b) = true :=
  ws_c (ws_n (ws_m ha hb)) (ws_n (ws_m hb ha))

theorem eqOrdAt_len_le {d : ℕ} {a b : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true) :
    (eqOrdAt a b).len ≤ 12 + 4 * d := by
  unfold eqOrdAt
  simp only [formula_len_c, formula_len_n, formula_len_m]
  have ea := encodeVar_len_of_ws ha
  have eb := encodeVar_len_of_ws hb
  omega

theorem eval_eqOrdAt_any {δ : Ordinal.{0}} {d : ℕ} {a b : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    {h : WellScoped d (eqOrdAt a b) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (an bn : ℕ)
    (haval : (EvalVar a ha A env).val = vnNat.{0} an)
    (hbval : (EvalVar b hb A env).val = vnNat.{0} bn) :
    Eval rankMem (eqOrdAt a b) h A env ↔ an = bn := by
  unfold eqOrdAt at h ⊢
  simp only [Eval, rankMem, haval, hbval, vnNat_mem_vnNat_iff]
  omega

/-- `f` is a bijection from ordinal `n` onto `S`. -/
def isBijAt (f n S : Var) : Formula :=
  .c (funcGraphAt f n)
    (.c (graphRanSubAt f n S)
      (.c (allF (impF (.m (varAt 0) (liftVar n))
            (allF (impF (.m (varAt 0) (liftBy 2 n))
              (allF (impF (graphMapsAt (liftBy 3 f) (varAt 2) (varAt 0))
                (impF (graphMapsAt (liftBy 3 f) (varAt 1) (varAt 0))
                  (eqOrdAt (varAt 2) (varAt 1)))))))))
        (allF (impF (.m (varAt 0) (liftVar S))
          (.q (.c (.m (varAt 0) (liftBy 2 n))
            (graphMapsAt (liftBy 2 f) (varAt 0) (varAt 1))))))))

theorem isBijAt_wellScoped {d : ℕ} {f n S : Var}
    (hf : WellScopedVar d f = true) (hn : WellScopedVar d n = true)
    (hS : WellScopedVar d S = true) :
    WellScoped d (isBijAt f n S) = true := by
  unfold isBijAt
  apply ws_c (funcGraphAt_wellScoped hf hn)
  apply ws_c (graphRanSubAt_wellScoped hf hn hS)
  apply ws_c
  · apply allF_wellScoped
    apply impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hn))
    apply allF_wellScoped
    apply impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 2) hn))
    apply allF_wellScoped
    apply impF_wellScoped
      (graphMapsAt_wellScoped (ws_liftBy (n := 3) hf) (ws_varAt (by omega)) (ws_varAt (by omega)))
    exact impF_wellScoped
      (graphMapsAt_wellScoped (ws_liftBy (n := 3) hf) (ws_varAt (by omega)) (ws_varAt (by omega)))
      (eqOrdAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
  · apply allF_wellScoped
    apply impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped hS))
    exact ws_q (ws_c (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 2) hn))
      (graphMapsAt_wellScoped (ws_liftBy (n := 2) hf) (ws_varAt (by omega)) (ws_varAt (by omega))))

theorem isBijAt_len_le {d : ℕ} {f n S : Var}
    (hf : WellScopedVar d f = true) (hn : WellScopedVar d n = true)
    (hS : WellScopedVar d S = true) :
    (isBijAt f n S).len ≤ 1600 + 60 * d := by
  unfold isBijAt
  simp only [formula_len_c, formula_len_q, formula_len_m, allF_len, impF_len]
  have hfg := funcGraphAt_len_le hf hn
  have hrs := graphRanSubAt_len_le hf hn hS
  have hgm1 := graphMapsAt_len_le (ws_liftBy (n := 3) hf)
    (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have hgm2 := graphMapsAt_len_le (ws_liftBy (n := 3) hf)
    (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have heq := eqOrdAt_len_le (ws_varAt (d := d + 3) (k := 2) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
  have hgm3 := graphMapsAt_len_le (ws_liftBy (n := 2) hf)
    (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_varAt (d := d + 2) (k := 1) (by omega))
  have en1 := encodeVar_liftVar_of_ws hn
  have en2 := encodeVar_liftBy_of_ws 2 hn
  have eS1 := encodeVar_liftVar_of_ws hS
  have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
  omega

theorem eval_isBijAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {f n S : Var}
    (hf : WellScopedVar d f = true) (hn : WellScopedVar d n = true)
    (hS : WellScopedVar d S = true) {h : WellScoped d (isBijAt f n S) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (nn : ℕ)
    (hnval : (EvalVar n hn A env).val = vnNat.{0} nn) :
    Eval rankMem (isBijAt f n S) h A env ↔
      IsFuncGraph (EvalVar f hf A env).val (vnNat.{0} nn) ∧
      (∀ x ∈ vnNat.{0} nn, ∀ y, GraphMaps (EvalVar f hf A env).val x y →
        y ∈ (EvalVar S hS A env).val) ∧
      (∀ i < nn, ∀ j < nn, ∀ y,
        GraphMaps (EvalVar f hf A env).val (vnNat.{0} i) y →
        GraphMaps (EvalVar f hf A env).val (vnNat.{0} j) y → i = j) ∧
      (∀ y ∈ (EvalVar S hS A env).val, ∃ i < nn,
        GraphMaps (EvalVar f hf A env).val (vnNat.{0} i) y) := by
  unfold isBijAt at h ⊢
  simp only [eval_c_iff', eval_allF_iff', eval_impF_iff']
  constructor
  · rintro ⟨hfg, hrs, hinj, hsurj⟩
    have hfg' := (eval_funcGraphAt_rankMem_iff_any hf hn A env).mp hfg
    rw [hnval] at hfg'
    have hrs' := (eval_graphRanSubAt_any hf hn hS A env).mp hrs
    rw [hnval] at hrs'
    refine ⟨hfg', hrs', ?_, ?_⟩
    · intro i hi j hj y hiy hjy
      let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωδ i⟩
      let jr : RankModel δ := ⟨vnNat.{0} j, vnNat_mem_vonNeumann_of_omega0_le hωδ j⟩
      let yr : RankModel δ := ⟨y, mem_ambient_of_graphMaps hiy⟩
      have heq := hinj ir
        (by change ir.val ∈ _; rw [evalVar_liftVar_eq hn, hnval]; exact vnNat_mem_vnNat_iff.mpr hi) jr
        (by change jr.val ∈ _; rw [evalVar_liftBy_step hn, evalVar_liftBy_one hn, hnval]; exact vnNat_mem_vnNat_iff.mpr hj) yr
        (by rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hf) (ws_varAt (by omega)) (ws_varAt (by omega)),
              evalVar_liftBy_step hf, evalVar_liftBy_step hf, evalVar_liftBy_one hf,
              evalVar_v2, evalVar_v0]; exact hiy)
        (by rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hf) (ws_varAt (by omega)) (ws_varAt (by omega)),
              evalVar_liftBy_step hf, evalVar_liftBy_step hf, evalVar_liftBy_one hf,
              evalVar_v1, evalVar_v0]; exact hjy)
      exact (eval_eqOrdAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _ i j
        (by rw [evalVar_v2]) (by rw [evalVar_v1])).mp heq
    · intro y hyS
      let yr : RankModel δ := ⟨y, (ZFSet.isTransitive_vonNeumann δ).subset_of_mem
        (EvalVar S hS A env).property hyS⟩
      rcases hsurj yr (by change yr.val ∈ _; rw [evalVar_liftVar_eq hS]; exact hyS)
        with ⟨ir, him, hgm⟩
      change ir.val ∈ _ at him
      rw [evalVar_liftBy_step hn, evalVar_liftBy_one hn, hnval] at him
      rcases mem_vnNat_iff.mp him with ⟨i, hi, hiEq⟩
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hf) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_liftBy_step hf, evalVar_liftBy_one hf, evalVar_v0, evalVar_v1, hiEq] at hgm
      exact ⟨i, hi, hgm⟩
  · rintro ⟨hfg, hrs, hinj, hsurj⟩
    refine ⟨(eval_funcGraphAt_rankMem_iff_any hf hn A env).mpr (by rwa [hnval]),
      (eval_graphRanSubAt_any hf hn hS A env).mpr (by rwa [hnval]), ?_, ?_⟩
    · intro ir him jr hjm yr hgm1 hgm2
      change ir.val ∈ _ at him; rw [evalVar_liftVar_eq hn, hnval] at him
      rcases mem_vnNat_iff.mp him with ⟨i, hi, hiEq⟩
      change jr.val ∈ _ at hjm; rw [evalVar_liftBy_step hn, evalVar_liftBy_one hn, hnval] at hjm
      rcases mem_vnNat_iff.mp hjm with ⟨j, hj, hjEq⟩
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hf) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_liftBy_step hf, evalVar_liftBy_step hf, evalVar_liftBy_one hf,
        evalVar_v2, evalVar_v0, hiEq] at hgm1
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) hf) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_liftBy_step hf, evalVar_liftBy_step hf, evalVar_liftBy_one hf,
        evalVar_v1, evalVar_v0, hjEq] at hgm2
      exact (eval_eqOrdAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _ i j
        (by rw [evalVar_v2]; exact hiEq) (by rw [evalVar_v1]; exact hjEq)).mpr
        (hinj i hi j hj yr.val hgm1 hgm2)
    · intro yr hyS
      change yr.val ∈ _ at hyS; rw [evalVar_liftVar_eq hS] at hyS
      rcases hsurj yr.val hyS with ⟨i, hi, hgm⟩
      let ir : RankModel δ := ⟨vnNat.{0} i, vnNat_mem_vonNeumann_of_omega0_le hωδ i⟩
      refine ⟨ir, ?_, ?_⟩
      · change ir.val ∈ _; rw [evalVar_liftBy_step hn, evalVar_liftBy_one hn, hnval]
        exact vnNat_mem_vnNat_iff.mpr hi
      · rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hf) (ws_varAt (by omega)) (ws_varAt (by omega)),
          evalVar_liftBy_step hf, evalVar_liftBy_one hf, evalVar_v0, evalVar_v1]
        exact hgm

/-- `out = ∑_{k ∈ S} k` for a finite subset `S ⊆ ω`, via a bijection `f : n ≃ S` and prefix sums `P`. -/
def finSumAt (S out : Var) : Formula :=
  exN 4 (.c (isFiniteOrdAt (varAt 3))
    (.c (isBijAt (varAt 2) (varAt 3) (liftBy 4 S))
      (.c (succAt (varAt 3) (varAt 1))
        (.c (funcGraphAt (varAt 0) (varAt 1))
          (.c (.q (.c (zeroAt (varAt 0))
                (graphMapsAt (varAt 1) (varAt 0) (varAt 0))))
            (.c (allF (impF (.m (varAt 0) (varAt 4))
                  (allN 4 (impF (succAt (varAt 4) (varAt 3))
                    (impF (graphMapsAt (varAt 5) (varAt 4) (varAt 2))
                      (impF (graphMapsAt (varAt 7) (varAt 4) (varAt 1))
                        (impF (graphMapsAt (varAt 5) (varAt 3) (varAt 0))
                          (addAt (varAt 2) (varAt 1) (varAt 0)))))))))
              (graphMapsAt (varAt 0) (varAt 3) (liftBy 4 out))))))))

theorem finSumAt_wellScoped {d : ℕ} {S out : Var}
    (hS : WellScopedVar d S = true) (ho : WellScopedVar d out = true) :
    WellScoped d (finSumAt S out) = true := by
  unfold finSumAt
  apply ws_exN (n := 4)
  apply ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
  apply ws_c (isBijAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hS))
  apply ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
  apply ws_c (funcGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
  apply ws_c
  · exact ws_q (ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
      (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))))
  · apply ws_c
    · apply allF_wellScoped
      apply impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply ws_allN (n := 4)
      apply impF_wellScoped (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped
        (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped
        (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      apply impF_wellScoped
        (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      exact addAt_relWellScoped2 (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
    · exact graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) ho)

theorem finSumAt_len_le {d : ℕ} {S out : Var}
    (hS : WellScopedVar d S = true) (ho : WellScopedVar d out = true) :
    (finSumAt S out).len ≤ 7500 + 210 * d := by
  unfold finSumAt
  simp only [exN_len, allN_len, allF_len, impF_len, formula_len_c, formula_len_q, formula_len_m]
  have hfn := isFiniteOrdAt_len_le (ws_varAt (d := d + 4) (k := 3) (by omega))
  have hbij := isBijAt_len_le (ws_varAt (d := d + 4) (k := 2) (by omega))
    (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_liftBy (n := 4) hS)
  have hs1 := succAt_len_le (ws_varAt (d := d + 4) (k := 3) (by omega))
    (ws_varAt (d := d + 4) (k := 1) (by omega))
  have hfg := funcGraphAt_len_le (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_varAt (d := d + 4) (k := 1) (by omega))
  have hz := zeroAt_len_le (ws_varAt (d := d + 5) (k := 0) (by omega))
  have hgm0 := graphMapsAt_len_le (ws_varAt (d := d + 5) (k := 1) (by omega))
    (ws_varAt (d := d + 5) (k := 0) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega))
  have hs2 := succAt_len_le (ws_varAt (d := d + 9) (k := 4) (by omega))
    (ws_varAt (d := d + 9) (k := 3) (by omega))
  have hgm1 := graphMapsAt_len_le (ws_varAt (d := d + 9) (k := 5) (by omega))
    (ws_varAt (d := d + 9) (k := 4) (by omega)) (ws_varAt (d := d + 9) (k := 2) (by omega))
  have hgm2 := graphMapsAt_len_le (ws_varAt (d := d + 9) (k := 7) (by omega))
    (ws_varAt (d := d + 9) (k := 4) (by omega)) (ws_varAt (d := d + 9) (k := 1) (by omega))
  have hgm3 := graphMapsAt_len_le (ws_varAt (d := d + 9) (k := 5) (by omega))
    (ws_varAt (d := d + 9) (k := 3) (by omega)) (ws_varAt (d := d + 9) (k := 0) (by omega))
  have hadd := addAt_len_le (ws_varAt (d := d + 9) (k := 2) (by omega))
    (ws_varAt (d := d + 9) (k := 1) (by omega)) (ws_varAt (d := d + 9) (k := 0) (by omega))
  have hgm4 := graphMapsAt_len_le (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_varAt (d := d + 4) (k := 3) (by omega)) (ws_liftBy (n := 4) ho)
  have ev0 : (encodeVar (varAt 0)).length = 2 := encodeVar_varAt_len 0
  have ev4 : (encodeVar (varAt 4)).length = 6 := encodeVar_varAt_len 4
  omega

theorem eval_finSumAt_finset_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {S out : Var}
    (hS : WellScopedVar d S = true) (ho : WellScopedVar d out = true)
    {h : WellScoped d (finSumAt S out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (T : Finset ℕ)
    (hSval : (EvalVar S hS A env).val = finsetToZFSet T) :
    Eval rankMem (finSumAt S out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (∑ k ∈ T, k) := by
  unfold finSumAt at h ⊢
  simp only [eval_exN_succ', eval_exN_zero', eval_c_iff', eval_allF_iff',
    eval_allN_succ', eval_allN_zero', eval_impF_iff']
  constructor
  · rintro ⟨n, f, n1, P, hfin, hbij, hsc, hfg, ⟨z0, hz0, hgm0⟩, hstep, hgmOut⟩
    rcases (eval_isFiniteOrdAt_any (ws_varAt (by omega)) A _).mp hfin with ⟨nn, hnEq⟩
    rw [evalVar_v3] at hnEq
    rcases (eval_isBijAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
      (ws_liftBy (n := 4) hS) A _ nn (by rw [evalVar_v3]; exact hnEq)).mp hbij
      with ⟨hfgf, hrsf, hinjf, hsurjf⟩
    rw [evalVar_v2] at hfgf hrsf hinjf hsurjf
    rw [evalVar_liftBy_4 hS, hSval] at hrsf hsurjf
    have hsc' := (eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hsc
    rw [evalVar_v3, evalVar_v1, hnEq, ← vnNat_succ_eq_insert nn] at hsc'
    have hfg' := (eval_funcGraphAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hfg
    rw [evalVar_v0, evalVar_v1, hsc'] at hfg'
    rw [eval_zeroAt_any (ws_varAt (by omega)), evalVar_v0] at hz0
    have hgm0' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_varAt (by omega)) A _).mp hgm0
    rw [evalVar_v1, evalVar_v0, hz0, ← vnNat_zero] at hgm0'
    -- Extract the total function g : ℕ → ℕ represented by f on {0, ..., nn - 1}
    have hex_val : ∀ i < nn, ∃ k ∈ T, GraphMaps f.val (vnNat.{0} i) (vnNat.{0} k) := by
      intro i hi
      rcases hfgf.2 (vnNat.{0} i) (vnNat_mem_vnNat_iff.mpr hi) with ⟨y, hy, _⟩
      rcases mem_finsetToZFSet_iff.mp (hrsf (vnNat.{0} i) (vnNat_mem_vnNat_iff.mpr hi) y hy)
        with ⟨k, hkT, rfl⟩
      exact ⟨k, hkT, hy⟩
    let g : ℕ → ℕ := fun i =>
      if hi : i < nn then (hex_val i hi).choose else 0
    have hg_mem : ∀ i < nn, g i ∈ T := fun i hi => by
      dsimp only [g]; rw [dite_eq_left hi]; exact (hex_val i hi).choose_spec.1
    have hg_map : ∀ i < nn, GraphMaps f.val (vnNat.{0} i) (vnNat.{0} (g i)) := fun i hi => by
      dsimp only [g]; rw [dite_eq_left hi]; exact (hex_val i hi).choose_spec.2
    have hind : ∀ j ≤ nn,
        GraphMaps P.val (vnNat.{0} j) (vnNat.{0} (∑ i ∈ Finset.range j, g i)) := by
      intro j hj
      induction j with
      | zero => simpa using hgm0'
      | succ j ih =>
          have hprev := ih (by omega)
          rcases hfg'.2 (vnNat.{0} (j + 1)) (vnNat_mem_vnNat_iff.mpr (by omega)) with ⟨pj1, hpj1, _⟩
          let jr : RankModel δ := ⟨vnNat.{0} j, vnNat_mem_vonNeumann_of_omega0_le hωδ j⟩
          let j1r : RankModel δ := ⟨vnNat.{0} (j + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ (j + 1)⟩
          let pjr : RankModel δ := ⟨vnNat.{0} (∑ i ∈ Finset.range j, g i),
            vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
          let fjr : RankModel δ := ⟨vnNat.{0} (g j), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
          let pj1r : RankModel δ := ⟨pj1, mem_ambient_of_graphMaps hpj1⟩
          have hadd := hstep jr (by
            change jr.val ∈ _; rw [evalVar_v4, hnEq]; exact vnNat_mem_vnNat_iff.mpr (by omega))
            j1r pjr fjr pj1r
            (by rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)),
                  evalVar_v4, evalVar_v3]; exact vnNat_succ_eq_insert j)
            (by rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
                  evalVar_v5, evalVar_v4, evalVar_v2]; exact hprev)
            (by rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
                  evalVar_v7, evalVar_v4, evalVar_v1]; exact hg_map j (by omega))
            (by rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
                  evalVar_v5, evalVar_v3, evalVar_v0]; exact hpj1)
          have hadd' := (eval_addAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
            A _ (∑ i ∈ Finset.range j, g i) (g j) (by rw [evalVar_v2]) (by rw [evalVar_v1])).mp hadd
          rw [evalVar_v0] at hadd'
          change pj1 = vnNat.{0} ((∑ i ∈ Finset.range j, g i) + g j) at hadd'
          rw [Finset.sum_range_succ, ← hadd']
          exact hpj1
    have hgmOut' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega))
      (ws_varAt (by omega)) (ws_liftBy (n := 4) ho) A _).mp hgmOut
    rw [evalVar_v0, evalVar_v3, evalVar_liftBy_4 ho, hnEq] at hgmOut'
    rcases hfg'.2 (vnNat.{0} nn) (vnNat_mem_vnNat_iff.mpr (by omega)) with ⟨w, _, huniq⟩
    have houtEq : (EvalVar out ho A env).val = vnNat.{0} (∑ i ∈ Finset.range nn, g i) :=
      (huniq _ hgmOut').trans (huniq _ (hind nn le_rfl)).symm
    have hsumEq : ∑ i ∈ Finset.range nn, g i = ∑ k ∈ T, k := by
      refine Finset.sum_bij (fun i _ => g i) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi; exact hg_mem i (Finset.mem_range.mp hi)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := hg_map i₁ (Finset.mem_range.mp hi₁)
        have h2 := hg_map i₂ (Finset.mem_range.mp hi₂)
        rw [← heq] at h2
        exact hinjf i₁ (Finset.mem_range.mp hi₁) i₂ (Finset.mem_range.mp hi₂) _ h1 h2
      · intro k hkT
        have hkS : vnNat.{0} k ∈ finsetToZFSet T := mem_finsetToZFSet_iff.mpr ⟨k, hkT, rfl⟩
        rcases hsurjf _ hkS with ⟨i, hi, him⟩
        refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
        rcases hfgf.2 (vnNat.{0} i) (vnNat_mem_vnNat_iff.mpr hi) with ⟨_, _, huniqF⟩
        exact vnNat_injective ((huniqF _ (hg_map i hi)).trans (huniqF _ him).symm)
    rw [houtEq, hsumEq]
  · intro hoVal
    let e : Fin T.card ≃ T := T.equivFin.symm
    let g : ℕ → ℕ := fun i => if hi : i < T.card then (e ⟨i, hi⟩).val else 0
    let sumP : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, g i
    let n : RankModel δ := ⟨vnNat.{0} T.card, vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let f : RankModel δ := ⟨natSeqGraph T.card g, natSeqGraph_mem_vonNeumann hωδ _ _⟩
    let n1 : RankModel δ := ⟨vnNat.{0} (T.card + 1), vnNat_mem_vonNeumann_of_omega0_le hωδ _⟩
    let P : RankModel δ := ⟨natSeqGraph (T.card + 1) sumP, natSeqGraph_mem_vonNeumann hωδ _ _⟩
    refine ⟨n, f, n1, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), evalVar_v3]
      exact ⟨T.card, rfl⟩
    · rw [eval_isBijAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_liftBy (n := 4) hS) A _ T.card (by rw [evalVar_v3])]
      rw [evalVar_v2, evalVar_liftBy_4 hS, hSval]
      refine ⟨isFuncGraph_natSeqGraph T.card g, ?_, ?_, ?_⟩
      · intro x hx y hxy
        rcases mem_vnNat_iff.mp hx with ⟨i, hi, rfl⟩
        have hyEq := (graphMaps_natSeqGraph_vnNat_iff hi).mp hxy
        rw [hyEq]
        refine mem_finsetToZFSet_iff.mpr ⟨g i, ?_, rfl⟩
        dsimp only [g]; rw [dite_eq_left hi]; exact (e ⟨i, hi⟩).property
      · intro i hi j hj y hiy hjy
        have h1 := (graphMaps_natSeqGraph_vnNat_iff hi).mp hiy
        have h2 := (graphMaps_natSeqGraph_vnNat_iff hj).mp hjy
        have hge : g i = g j := vnNat_injective (h1.symm.trans h2)
        dsimp only [g] at hge
        rw [dite_eq_left hi, dite_eq_left hj] at hge
        have : (⟨i, hi⟩ : Fin T.card) = ⟨j, hj⟩ := e.injective (Subtype.ext hge)
        exact congrArg Fin.val this
      · intro y hyS
        rcases mem_finsetToZFSet_iff.mp hyS with ⟨k, hkT, rfl⟩
        let i : Fin T.card := e.symm ⟨k, hkT⟩
        refine ⟨i.val, i.isLt, (graphMaps_natSeqGraph_vnNat_iff i.isLt).mpr ?_⟩
        dsimp only [g]; rw [dite_eq_left i.isLt]
        simp [i]
    · rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)), evalVar_v3, evalVar_v1]
      exact vnNat_succ_eq_insert T.card
    · rw [eval_funcGraphAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v0, evalVar_v1]
      exact isFuncGraph_natSeqGraph (T.card + 1) sumP
    · let z0 : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωδ 0⟩
      refine ⟨z0, ?_, ?_⟩
      · rw [eval_zeroAt_any (ws_varAt (by omega)), evalVar_v0]; exact vnNat_zero
      · rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
          evalVar_v1, evalVar_v0]
        dsimp only [z0]
        exact (graphMaps_natSeqGraph_vnNat_iff (by omega)).mpr (by simp [sumP])
    · intro jr hjm j1r pjr fjr pj1r hsc hgmP hgmF hgmP1
      change jr.val ∈ _ at hjm; rw [evalVar_v4] at hjm
      rcases mem_vnNat_iff.mp hjm with ⟨j, hj, hjEq⟩
      rw [eval_succAt_any (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v4, evalVar_v3, hjEq, ← vnNat_succ_eq_insert j] at hsc
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v5, evalVar_v4, evalVar_v2, hjEq] at hgmP
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v7, evalVar_v4, evalVar_v1, hjEq] at hgmF
      rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)),
        evalVar_v5, evalVar_v3, evalVar_v0, hsc] at hgmP1
      have hpjEq := (graphMaps_natSeqGraph_vnNat_iff (by omega)).mp hgmP
      have hfjEq := (graphMaps_natSeqGraph_vnNat_iff hj).mp hgmF
      have hpj1Eq := (graphMaps_natSeqGraph_vnNat_iff (by omega)).mp hgmP1
      rw [eval_addAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega))
        A _ (sumP j) (g j) (by rw [evalVar_v2]; exact hpjEq) (by rw [evalVar_v1]; exact hfjEq),
        evalVar_v0, hpj1Eq]
      simp [sumP, Finset.sum_range_succ]
    · rw [eval_graphMapsAt_rankMem_iff_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) ho),
        evalVar_v0, evalVar_v3, evalVar_liftBy_4 ho, hoVal]
      refine (graphMaps_natSeqGraph_vnNat_iff (by omega)).mpr ?_
      congr 1
      change ∑ k ∈ T, k = ∑ i ∈ Finset.range T.card, g i
      rw [← Fin.sum_univ_eq_sum_range]
      symm
      refine Finset.sum_bij (fun (i : Fin T.card) _ => (e i).val) ?_ ?_ ?_ ?_
      · intro i _; exact (e i).property
      · intro i₁ _ i₂ _ heq; exact e.injective (Subtype.ext heq)
      · intro k hkT; exact ⟨e.symm ⟨k, hkT⟩, Finset.mem_univ _, by simp⟩
      · intro i _; dsimp only [g]; rw [dite_eq_left i.isLt]

end Kether.Garden
