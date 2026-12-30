/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.CNFOrd
public import Kether.Comparison.Garden.InaccTower
public import Kether.Comparison.Garden.OrigCNFSyntax
public import Kether.Comparison.Garden.RankBridge
public import Kether.Comparison.Garden.FormulaCore
public import Kether.Comparison.Garden.SignedSatCore

/-!
# Pure-`{∈}` Representation of Cantor Normal Forms and `ε₀` (Milestone M2B)

Certifies the complete pure-`{∈}` (equality-free, `iffF`-free) arithmetic and
order-isomorphism infrastructure for `CNFOrd` and `eps0` inside every limit rank
model `RankModel δ`:
1. `PreCNF.encode` bijection `preCNFOfNat : ℕ → PreCNF` and `cnf_toOrdinal_lt_eps0`.
2. `preCNFAddCodeAt`: node constructor code `out = Nat.pair a b + 1`.
3. `preCNFLtAt`: strictly positive minimal-closure definition of `PreCNF.lt`.
4. `isCNFNfAt`: strictly positive minimal-closure definition of `PreCNF.IsNF`.
5. `omegaPowAddAt`: one-step normal-form addition `ω ^ α + β` matching `OrigCNFSyntax.omegaPowAdd`.
6. `isCNFIsoAt`, `isEps0At`, `cnfToOrdAt`: unique order-isomorphism characterizing
   `(eps0.toZFSet, cnfIsoGraph)` up to exact equality (satisfying Astra P1-2:
   normalization, surjectivity, and uniqueness).
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

namespace Kether.Garden

open Ordinal Kether

universe u

/-! ## Local Variable-Lookup & Ordering Helpers -/

private theorem eval_c_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ ψ : Formula}
    (hφ : WellScoped d φ = true) (hψ : WellScoped d ψ = true)
    {h : WellScoped d (.c φ ψ) = true} (a : M) (env : Fin d → M) :
    Eval E (.c φ ψ) h a env ↔ Eval E φ hφ a env ∧ Eval E ψ hψ a env := by
  have hEq : h = ws_c hφ hψ := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_q_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true)
    {h : WellScoped d (.q φ) = true} (a : M) (env : Fin d → M) :
    Eval E (.q φ) h a env ↔ ∃ y : M, Eval E φ hφ a (pushEnv y env) := by
  have hEq : h = ws_q hφ := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_n_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped d φ = true)
    {h : WellScoped d (.n φ) = true} (a : M) (env : Fin d → M) :
    Eval E (.n φ) h a env ↔ ¬ Eval E φ hφ a env := by
  have hEq : h = ws_n hφ := Subsingleton.elim _ _
  rw [hEq]; rfl

private theorem eval_allF_iff_any {M : Type u} {E : M → M → Prop} {d : ℕ} {φ : Formula}
    (hφ : WellScoped (d + 1) φ = true)
    {h : WellScoped d (allF φ) = true} (a : M) (env : Fin d → M) :
    Eval E (allF φ) h a env ↔ ∀ y : M, Eval E φ hφ a (pushEnv y env) := by
  have hEq : h = allF_wellScoped hφ := Subsingleton.elim _ _
  rw [hEq]
  exact eval_allF_iff (E := E) hφ a env

private theorem ws_b3 (d : ℕ) : WellScopedVar (d + 4) (.b (.s (.s (.s .z)))) = true := by
  simp [WellScopedVar, Index.toNat]

private theorem ev_v0 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 1) (varAt 0) = true}
    (a y0 : M) (env : Fin d → M) : EvalVar (varAt 0) h a (pushEnv y0 env) = y0 :=
  evalVar_varAt_zero a y0 env

private theorem ev_v1 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 2) (varAt 1) = true}
    (a y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 1) h a (pushEnv y0 (pushEnv y1 env)) = y1 :=
  (evalVar_varAt_succ (k := 0) (by omega) a y0 (pushEnv y1 env)).trans (ev_v0 a y1 env)

private theorem ev_v2 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 3) (varAt 2) = true}
    (a y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 2) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 env))) = y2 :=
  (evalVar_varAt_succ (k := 1) (by omega) a y0 _).trans (ev_v1 a y2 y1 env)

private theorem ev_v3 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 4) (varAt 3) = true}
    (a y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 3) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) = y3 :=
  (evalVar_varAt_succ (k := 2) (by omega) a y0 _).trans (ev_v2 a y3 y2 y1 env)

private theorem ev_v4 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 5) (varAt 4) = true}
    (a y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 4) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) = y4 :=
  (evalVar_varAt_succ (k := 3) (by omega) a y0 _).trans (ev_v3 a y4 y3 y2 y1 env)

private theorem ev_v5 {M : Type u} {d : ℕ} {h : WellScopedVar (d + 6) (varAt 5) = true}
    (a y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (varAt 5) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) = y5 :=
  (evalVar_varAt_succ (k := 4) (by omega) a y0 _).trans (ev_v4 a y5 y4 y3 y2 y1 env)

private theorem ev_l2 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 2) (liftBy 2 v) = true}
    (a y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 2 v) h a (pushEnv y0 (pushEnv y1 env)) = EvalVar v hv a env :=
  (evalVar_liftBy_succ (ws_liftBy (n := 1) hv) a y0 _).trans
    (evalVar_liftBy_one hv a y1 env)

private theorem ev_l3 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 3) (liftBy 3 v) = true}
    (a y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 3 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 env))) =
      EvalVar v hv a env :=
  (evalVar_liftBy_succ (ws_liftBy (n := 2) hv) a y0 _).trans
    (ev_l2 hv a y2 y1 env)

private theorem ev_l4 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 4) (liftBy 4 v) = true}
    (a y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 4 v) h a (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 env)))) =
      EvalVar v hv a env :=
  (evalVar_liftBy_succ (ws_liftBy (n := 3) hv) a y0 _).trans
    (ev_l3 hv a y3 y2 y1 env)

private theorem ev_l5 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 5) (liftBy 5 v) = true}
    (a y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 5 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 env))))) =
      EvalVar v hv a env :=
  (evalVar_liftBy_succ (ws_liftBy (n := 4) hv) a y0 _).trans
    (ev_l4 hv a y4 y3 y2 y1 env)

private theorem ev_l6 {M : Type u} {d : ℕ} {v : Var} (hv : WellScopedVar d v = true)
    {h : WellScopedVar (d + 6) (liftBy 6 v) = true}
    (a y5 y4 y3 y2 y1 y0 : M) (env : Fin d → M) :
    EvalVar (liftBy 6 v) h a
      (pushEnv y0 (pushEnv y1 (pushEnv y2 (pushEnv y3 (pushEnv y4 (pushEnv y5 env)))))) =
      EvalVar v hv a env :=
  (evalVar_liftBy_succ (ws_liftBy (n := 5) hv) a y0 _).trans
    (ev_l5 hv a y5 y4 y3 y2 y1 env)

private theorem vnNat_mem_iff_lt {m n : ℕ} :
    vnNat.{0} m ∈ vnNat.{0} n ↔ m < n := by
  rw [vnNat_eq_natCast_toZFSet m, vnNat_eq_natCast_toZFSet n,
    Ordinal.toZFSet_mem_toZFSet_iff]
  exact Nat.cast_lt

private theorem vnNat_eq_of_not_mem {m n : ℕ}
    (h1 : vnNat.{0} m ∉ vnNat.{0} n) (h2 : vnNat.{0} n ∉ vnNat.{0} m) :
    m = n := by
  have h1' : ¬ m < n := fun h => h1 (vnNat_mem_iff_lt.mpr h)
  have h2' : ¬ n < m := fun h => h2 (vnNat_mem_iff_lt.mpr h)
  omega

private theorem toZFSet_eq_of_not_mem {α β : Ordinal.{0}}
    (h1 : α.toZFSet ∉ β.toZFSet) (h2 : β.toZFSet ∉ α.toZFSet) :
    α = β := by
  rcases lt_trichotomy α β with h | h | h
  · exact absurd (Ordinal.toZFSet_mem_toZFSet_iff.mpr h) h1
  · exact h
  · exact absurd (Ordinal.toZFSet_mem_toZFSet_iff.mpr h) h2

private theorem preCNF_cmp_self : ∀ x : PreCNF, PreCNF.cmp x x = .eq
  | .zero => rfl
  | .add a b => by
      simp only [PreCNF.cmp]
      rw [preCNF_cmp_self a, preCNF_cmp_self b]

private theorem preCNF_cmp_eq_iff : ∀ x y : PreCNF, PreCNF.cmp x y = .eq ↔ x = y
  | .zero, .zero => by simp [PreCNF.cmp]
  | .zero, .add _ _ => by simp [PreCNF.cmp]
  | .add _ _, .zero => by simp [PreCNF.cmp]
  | .add a b, .add c d => by
      simp only [PreCNF.cmp]
      cases h : PreCNF.cmp a c with
      | lt =>
          constructor
          · intro hh; cases hh
          · intro hxy
            injection hxy with hac _
            subst hac
            rw [preCNF_cmp_self] at h
            cases h
      | gt =>
          constructor
          · intro hh; cases hh
          · intro hxy
            injection hxy with hac _
            subst hac
            rw [preCNF_cmp_self] at h
            cases h
      | eq =>
          have hac : a = c := (preCNF_cmp_eq_iff a c).mp h
          subst hac
          constructor
          · intro hbd
            rw [(preCNF_cmp_eq_iff b d).mp hbd]
          · intro hxy
            injection hxy with _ hbd
            exact (preCNF_cmp_eq_iff b d).mpr hbd

private theorem preCNF_lt_add_iff (a b c d : PreCNF) :
    PreCNF.lt (.add a b) (.add c d) = true ↔
      PreCNF.lt a c = true ∨ (a = c ∧ PreCNF.lt b d = true) := by
  simp only [PreCNF.lt, PreCNF.cmp]
  cases h : PreCNF.cmp a c with
  | lt => simp
  | gt =>
      constructor
      · intro hh; simp at hh
      · rintro (hh | ⟨rfl, _⟩)
        · simp at hh
        · rw [preCNF_cmp_self] at h; cases h
  | eq =>
      have hac : a = c := (preCNF_cmp_eq_iff a c).mp h
      subst hac
      simp

private theorem preCNF_isNF_add_iff (a b : PreCNF) :
    (PreCNF.add a b).IsNF = true ↔
      a.IsNF = true ∧ b.IsNF = true ∧ PreCNF.headLe a b = true := by
  simp [PreCNF.IsNF, Bool.and_eq_true, and_assoc]

/-! ## Section 1: `PreCNF.encode` Bijection and `eps0` Bounds -/

theorem PreCNF.encode_injective : Function.Injective PreCNF.encode := by
  intro a b h
  have ha := PreCNF.decodeAux_encode a a.encode le_rfl
  have hb := PreCNF.decodeAux_encode b a.encode (le_of_eq h.symm)
  rw [← h] at hb
  rw [ha] at hb
  exact Option.some.inj hb

/-- Canonical inverse of `PreCNF.encode : PreCNF → ℕ`. -/
def preCNFOfNat (n : ℕ) : PreCNF := (PreCNF.decodeAux n n).getD .zero

private theorem decodeAux_exists_eq (n : ℕ) :
    ∀ f : ℕ, n ≤ f → ∃ t : PreCNF, PreCNF.decodeAux f n = some t ∧ t.encode = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro f hf
      cases n with
      | zero =>
          cases f <;> exact ⟨.zero, rfl, rfl⟩
      | succ k =>
          cases f with
          | zero => omega
          | succ f =>
              have h1le : (Nat.unpair k).1 ≤ k := Nat.unpair_left_le k
              have h2le : (Nat.unpair k).2 ≤ k := Nat.unpair_right_le k
              rcases ih (Nat.unpair k).1 (by omega) f (by omega) with ⟨a, ha, hae⟩
              rcases ih (Nat.unpair k).2 (by omega) f (by omega) with ⟨b, hb, hbe⟩
              refine ⟨.add a b, ?_, ?_⟩
              · simp [PreCNF.decodeAux, ha, hb]
              · simp [PreCNF.encode, hae, hbe, Nat.pair_unpair]

theorem preCNFOfNat_encode (t : PreCNF) : preCNFOfNat (PreCNF.encode t) = t := by
  unfold preCNFOfNat
  rw [PreCNF.decodeAux_encode t t.encode le_rfl]
  rfl

theorem encode_preCNFOfNat (n : ℕ) : PreCNF.encode (preCNFOfNat n) = n := by
  rcases decodeAux_exists_eq n n le_rfl with ⟨t, ht, hte⟩
  unfold preCNFOfNat
  rw [ht]
  exact hte

theorem preCNFOfNat_zero : preCNFOfNat 0 = .zero := rfl

theorem preCNFOfNat_pair_succ (a b : ℕ) :
    preCNFOfNat (Nat.pair a b + 1) = .add (preCNFOfNat a) (preCNFOfNat b) := by
  apply PreCNF.encode_injective
  rw [encode_preCNFOfNat, PreCNF.encode, encode_preCNFOfNat, encode_preCNFOfNat]

-- `cnf_toOrdinal_lt_eps0` is already exported from `InaccTower.lean`.

theorem omega0_lt_eps0 : Ordinal.omega0 < eps0 := by
  have hlt : Ordinal.omega0 < omegaTower 2 := by
    simp only [omegaTower, Ordinal.opow_one]
    exact lt_of_le_of_lt (le_of_eq (Ordinal.opow_one Ordinal.omega0).symm)
      ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr Ordinal.one_lt_omega0)
  change Ordinal.omega0 < ⨆ n : ℕ, omegaTower n
  rw [Ordinal.lt_iSup_iff]
  exact ⟨2, hlt⟩

/-! ## Section 2: `preCNFAddCodeAt` (`out = Nat.pair a b + 1`) -/

/-- Pure-`{∈}` formula stating `out = Nat.pair a b + 1`. -/
def preCNFAddCodeAt (a b out : Var) : Formula :=
  .q (.c (natPairAt (liftVar a) (liftVar b) (.b .z))
    (succAt (.b .z) (liftVar out)))

theorem preCNFAddCodeAt_wellScoped {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (preCNFAddCodeAt a b out) = true := by
  unfold preCNFAddCodeAt
  exact ws_q (ws_c
    (natPairAt_relWellScoped2 (liftVar_wellScoped ha) (liftVar_wellScoped hb) (ws_b0 d))
    (succAt_wellScoped (ws_b0 d) (liftVar_wellScoped ho)))

theorem preCNFAddCodeAt_len_le {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    (preCNFAddCodeAt a b out).len ≤ 16600 + 470 * d := by
  unfold preCNFAddCodeAt
  rw [formula_len_q, formula_len_c]
  have h1 := natPairAt_len_le (liftVar_wellScoped ha) (liftVar_wellScoped hb) (ws_b0 d)
  have h2 := succAt_len_le (ws_b0 d) (liftVar_wellScoped ho)
  omega

theorem eval_preCNFAddCodeAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true)
    {h : WellScoped d (preCNFAddCodeAt a b out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) {an bn : ℕ}
    (han : (EvalVar a ha A env).val = vnNat.{0} an)
    (hbn : (EvalVar b hb A env).val = vnNat.{0} bn) :
    Eval rankMem (preCNFAddCodeAt a b out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (Nat.pair an bn + 1) := by
  unfold preCNFAddCodeAt at h ⊢
  simp only [Eval]
  constructor
  · rintro ⟨z, hpair, hsucc⟩
    have hzeq : z.val = vnNat.{0} (Nat.pair an bn) := by
      have hp := (eval_natPairAt_any hωδ (liftVar_wellScoped ha) (liftVar_wellScoped hb)
        (ws_b0 d) A (pushEnv z env) an bn
        (by rw [evalVar_liftVar_eq ha]; exact han)
        (by rw [evalVar_liftVar_eq hb]; exact hbn)).mp hpair
      rwa [evalVar_b0_eq] at hp
    have hseq := (eval_succAt_any (ws_b0 d) (liftVar_wellScoped ho) A (pushEnv z env)).mp hsucc
    rw [evalVar_b0_eq, evalVar_liftVar_eq ho, hzeq, ← vnNat_succ_eq_insert] at hseq
    exact hseq
  · intro hout
    let z : RankModel δ := ⟨vnNat.{0} (Nat.pair an bn),
      vnNat_mem_vonNeumann_of_omega0_le hωδ (Nat.pair an bn)⟩
    refine ⟨z, ?_, ?_⟩
    · apply (eval_natPairAt_any hωδ (liftVar_wellScoped ha) (liftVar_wellScoped hb)
        (ws_b0 d) A (pushEnv z env) an bn
        (by rw [evalVar_liftVar_eq ha]; exact han)
        (by rw [evalVar_liftVar_eq hb]; exact hbn)).mpr
      rw [evalVar_b0_eq]
    · apply (eval_succAt_any (ws_b0 d) (liftVar_wellScoped ho) A (pushEnv z env)).mpr
      rw [evalVar_b0_eq, evalVar_liftVar_eq ho, hout]
      exact vnNat_succ_eq_insert (Nat.pair an bn)

/-! ## Section 3: Strictly Positive Minimal-Closure `preCNFLtAt` -/

/-- Set-theoretic graph of `PreCNF.lt` on `PreCNF.encode` codes. -/
noncomputable def preCNFLtRel : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ x y : PreCNF, PreCNF.lt x y = true ∧
      p = ZFSet.pair (vnNat.{0} x.encode) (vnNat.{0} y.encode))
    (ZFSet.vonNeumann (Ordinal.omega0 + ((3 : ℕ) : Ordinal.{0})))

theorem pair_mem_preCNFLtRel_iff {x y : ZFSet.{0}} :
    ZFSet.pair x y ∈ preCNFLtRel ↔
      ∃ a b : PreCNF, PreCNF.lt a b = true ∧
        x = vnNat.{0} a.encode ∧ y = vnNat.{0} b.encode := by
  unfold preCNFLtRel
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, a, b, hlt, heq⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨a, b, hlt, rfl, rfl⟩
  · rintro ⟨a, b, hlt, rfl, rfl⟩
    refine ⟨?_, a, b, hlt, rfl⟩
    rw [ZFSet.mem_vonNeumann]
    apply rank_kpair_lt_of_lt
    · rw [rank_vnNat]; exact Ordinal.lt_omega0.mpr ⟨a.encode, rfl⟩
    · rw [rank_vnNat]; exact Ordinal.lt_omega0.mpr ⟨b.encode, rfl⟩

theorem preCNFLtRel_rank_le :
    preCNFLtRel.rank ≤ Ordinal.omega0 + ((3 : ℕ) : Ordinal.{0}) := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  exact ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1

theorem preCNFLtRel_mem_ambient {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) : preCNFLtRel ∈ ZFSet.vonNeumann δ :=
  mem_ambient_of_rank_le_add_nat hδlim hωδ (c := 3) preCNFLtRel_rank_le

/-- Strictly positive closure condition for the `PreCNF.lt` relation (3 one-way `→` clauses). -/
def preCNFLtClosedAt (R : Var) : Formula :=
  .c
    (allN 4 (impF
      (.c (zeroAt (varAt 3))
        (.c (isFiniteOrdAt (varAt 2))
          (.c (isFiniteOrdAt (varAt 1))
            (preCNFAddCodeAt (varAt 2) (varAt 1) (varAt 0)))))
      (hasPairAt (varAt 3) (varAt 0) (liftBy 4 R))))
    (.c
      (allN 6 (impF
        (.c (isFiniteOrdAt (varAt 5))
          (.c (isFiniteOrdAt (varAt 4))
            (.c (isFiniteOrdAt (varAt 3))
              (.c (isFiniteOrdAt (varAt 2))
                (.c (preCNFAddCodeAt (varAt 5) (varAt 4) (varAt 1))
                  (.c (preCNFAddCodeAt (varAt 3) (varAt 2) (varAt 0))
                    (hasPairAt (varAt 5) (varAt 3) (liftBy 6 R))))))))
        (hasPairAt (varAt 1) (varAt 0) (liftBy 6 R))))
      (allN 5 (impF
        (.c (isFiniteOrdAt (varAt 4))
          (.c (isFiniteOrdAt (varAt 3))
            (.c (isFiniteOrdAt (varAt 2))
              (.c (preCNFAddCodeAt (varAt 4) (varAt 3) (varAt 1))
                (.c (preCNFAddCodeAt (varAt 4) (varAt 2) (varAt 0))
                  (hasPairAt (varAt 3) (varAt 2) (liftBy 5 R)))))))
        (hasPairAt (varAt 1) (varAt 0) (liftBy 5 R)))))

theorem preCNFLtClosedAt_wellScoped {d : ℕ} {R : Var} (hR : WellScopedVar d R = true) :
    WellScoped d (preCNFLtClosedAt R) = true := by
  unfold preCNFLtClosedAt
  refine ws_c ?_ (ws_c ?_ ?_)
  · apply ws_allN
    refine impF_wellScoped ?_ (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hR))
    exact ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))))
  · apply ws_allN
    refine impF_wellScoped ?_ (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hR))
    exact ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
            (ws_c (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
                (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hR)))))))
  · apply ws_allN
    refine impF_wellScoped ?_ (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hR))
    exact ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (hasPairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hR))))))

theorem preCNFLtClosedAt_len_le {d : ℕ} {R : Var} (hR : WellScopedVar d R = true) :
    (preCNFLtClosedAt R).len ≤ 105000 + 2800 * d := by
  unfold preCNFLtClosedAt
  simp only [formula_len_c, allN_len, impF_len]
  have hz := zeroAt_len_le (d := d + 4) (ws_varAt (k := 3) (by omega))
  have hf1 := isFiniteOrdAt_len_le (d := d + 4) (ws_varAt (k := 2) (by omega))
  have hf2 := isFiniteOrdAt_len_le (d := d + 4) (ws_varAt (k := 1) (by omega))
  have ha1 := preCNFAddCodeAt_len_le (d := d + 4) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hp1 := hasPairAt_len_le (d := d + 4) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 4) hR)
  have hf3 := isFiniteOrdAt_len_le (d := d + 6) (ws_varAt (k := 5) (by omega))
  have hf4 := isFiniteOrdAt_len_le (d := d + 6) (ws_varAt (k := 4) (by omega))
  have hf5 := isFiniteOrdAt_len_le (d := d + 6) (ws_varAt (k := 3) (by omega))
  have hf6 := isFiniteOrdAt_len_le (d := d + 6) (ws_varAt (k := 2) (by omega))
  have ha2 := preCNFAddCodeAt_len_le (d := d + 6) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 1) (by omega))
  have ha3 := preCNFAddCodeAt_len_le (d := d + 6) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have hp2 := hasPairAt_len_le (d := d + 6) (ws_varAt (k := 5) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_liftBy (n := 6) hR)
  have hp3 := hasPairAt_len_le (d := d + 6) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 6) hR)
  have hf7 := isFiniteOrdAt_len_le (d := d + 5) (ws_varAt (k := 4) (by omega))
  have hf8 := isFiniteOrdAt_len_le (d := d + 5) (ws_varAt (k := 3) (by omega))
  have hf9 := isFiniteOrdAt_len_le (d := d + 5) (ws_varAt (k := 2) (by omega))
  have ha4 := preCNFAddCodeAt_len_le (d := d + 5) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 1) (by omega))
  have ha5 := preCNFAddCodeAt_len_le (d := d + 5) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have hp4 := hasPairAt_len_le (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 5) hR)
  have hp5 := hasPairAt_len_le (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hR)
  omega

private theorem eval_preCNFLtClosedAt_any {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 ≤ δ)
    {d : ℕ} {R : Var} (hR : WellScopedVar d R = true)
    {h : WellScoped d (preCNFLtClosedAt R) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (preCNFLtClosedAt R) h A env ↔
      (∀ c d : ℕ, ZFSet.pair (vnNat.{0} 0) (vnNat.{0} (Nat.pair c d + 1)) ∈ (EvalVar R hR A env).val) ∧
      (∀ a b c d : ℕ, ZFSet.pair (vnNat.{0} a) (vnNat.{0} c) ∈ (EvalVar R hR A env).val →
        ZFSet.pair (vnNat.{0} (Nat.pair a b + 1)) (vnNat.{0} (Nat.pair c d + 1)) ∈ (EvalVar R hR A env).val) ∧
      (∀ a b d : ℕ, ZFSet.pair (vnNat.{0} b) (vnNat.{0} d) ∈ (EvalVar R hR A env).val →
        ZFSet.pair (vnNat.{0} (Nat.pair a b + 1)) (vnNat.{0} (Nat.pair a d + 1)) ∈ (EvalVar R hR A env).val) := by
  unfold preCNFLtClosedAt at h ⊢
  simp only [eval_c_iff', eval_allN_succ', eval_allN_zero', eval_impF_iff']
  constructor
  · rintro ⟨hc1, hc2, hc3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c d
      let zr : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le hωδ 0⟩
      let cr : RankModel δ := ⟨vnNat.{0} c, vnNat_mem_vonNeumann_of_omega0_le hωδ c⟩
      let dr : RankModel δ := ⟨vnNat.{0} d, vnNat_mem_vonNeumann_of_omega0_le hωδ d⟩
      let yr : RankModel δ := ⟨vnNat.{0} (Nat.pair c d + 1),
        vnNat_mem_vonNeumann_of_omega0_le hωδ (Nat.pair c d + 1)⟩
      have hres := hc1 zr cr dr yr ⟨by
          rw [eval_zeroAt_any (ws_varAt (by omega)), ev_v3]; exact vnNat_zero,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v2]; exact ⟨c, rfl⟩,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v1]; exact ⟨d, rfl⟩,
        (eval_preCNFAddCodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) A _ (by rw [ev_v2]) (by rw [ev_v1])).mpr (by rw [ev_v0])⟩
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hR),
        ev_v3, ev_v0, ev_l4 hR] at hres
      exact hres
    · intro a b c d hac
      let ar : RankModel δ := ⟨vnNat.{0} a, vnNat_mem_vonNeumann_of_omega0_le hωδ a⟩
      let br : RankModel δ := ⟨vnNat.{0} b, vnNat_mem_vonNeumann_of_omega0_le hωδ b⟩
      let cr : RankModel δ := ⟨vnNat.{0} c, vnNat_mem_vonNeumann_of_omega0_le hωδ c⟩
      let dr : RankModel δ := ⟨vnNat.{0} d, vnNat_mem_vonNeumann_of_omega0_le hωδ d⟩
      let xr : RankModel δ := ⟨vnNat.{0} (Nat.pair a b + 1),
        vnNat_mem_vonNeumann_of_omega0_le hωδ (Nat.pair a b + 1)⟩
      let yr : RankModel δ := ⟨vnNat.{0} (Nat.pair c d + 1),
        vnNat_mem_vonNeumann_of_omega0_le hωδ (Nat.pair c d + 1)⟩
      have hres := hc2 ar br cr dr xr yr ⟨
        by rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v5]; exact ⟨a, rfl⟩,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v4]; exact ⟨b, rfl⟩,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v3]; exact ⟨c, rfl⟩,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v2]; exact ⟨d, rfl⟩,
        (eval_preCNFAddCodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) A _ (by rw [ev_v5]) (by rw [ev_v4])).mpr (by rw [ev_v1]),
        (eval_preCNFAddCodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) A _ (by rw [ev_v3]) (by rw [ev_v2])).mpr (by rw [ev_v0]),
        by
          rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hR),
            ev_v5, ev_v3, ev_l6 hR]
          exact hac⟩
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hR),
        ev_v1, ev_v0, ev_l6 hR] at hres
      exact hres
    · intro a b d hbd
      let ar : RankModel δ := ⟨vnNat.{0} a, vnNat_mem_vonNeumann_of_omega0_le hωδ a⟩
      let br : RankModel δ := ⟨vnNat.{0} b, vnNat_mem_vonNeumann_of_omega0_le hωδ b⟩
      let dr : RankModel δ := ⟨vnNat.{0} d, vnNat_mem_vonNeumann_of_omega0_le hωδ d⟩
      let xr : RankModel δ := ⟨vnNat.{0} (Nat.pair a b + 1),
        vnNat_mem_vonNeumann_of_omega0_le hωδ (Nat.pair a b + 1)⟩
      let yr : RankModel δ := ⟨vnNat.{0} (Nat.pair a d + 1),
        vnNat_mem_vonNeumann_of_omega0_le hωδ (Nat.pair a d + 1)⟩
      have hres := hc3 ar br dr xr yr ⟨
        by rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v4]; exact ⟨a, rfl⟩,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v3]; exact ⟨b, rfl⟩,
        by rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v2]; exact ⟨d, rfl⟩,
        (eval_preCNFAddCodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) A _ (by rw [ev_v4]) (by rw [ev_v3])).mpr (by rw [ev_v1]),
        (eval_preCNFAddCodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
          (ws_varAt (by omega)) A _ (by rw [ev_v4]) (by rw [ev_v2])).mpr (by rw [ev_v0]),
        by
          rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hR),
            ev_v3, ev_v2, ev_l5 hR]
          exact hbd⟩
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hR),
        ev_v1, ev_v0, ev_l5 hR] at hres
      exact hres
  · rintro ⟨hc1, hc2, hc3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro zr cr dr yr ⟨hz, hc, hd, hadd⟩
      rw [eval_zeroAt_any (ws_varAt (by omega)), ev_v3, ← vnNat_zero] at hz
      rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v2] at hc
      rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v1] at hd
      rcases hc with ⟨cn, hcn⟩
      rcases hd with ⟨dn, hdn⟩
      have hyeq := (eval_preCNFAddCodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) A _ (by rw [ev_v2]; exact hcn) (by rw [ev_v1]; exact hdn)).mp hadd
      rw [ev_v0] at hyeq
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 4) hR),
        ev_v3, ev_v0, ev_l4 hR, hz, hyeq]
      exact hc1 cn dn
    · intro ar br cr dr xr yr ⟨ha, hb, hc, hd, hx, hy, hpair⟩
      rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v5] at ha
      rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v4] at hb
      rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v3] at hc
      rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v2] at hd
      rcases ha with ⟨an, han⟩; rcases hb with ⟨bn, hbn⟩
      rcases hc with ⟨cn, hcn⟩; rcases hd with ⟨dn, hdn⟩
      have hxeq := (eval_preCNFAddCodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) A _ (by rw [ev_v5]; exact han) (by rw [ev_v4]; exact hbn)).mp hx
      have hyeq := (eval_preCNFAddCodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) A _ (by rw [ev_v3]; exact hcn) (by rw [ev_v2]; exact hdn)).mp hy
      rw [ev_v1] at hxeq; rw [ev_v0] at hyeq
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hR),
        ev_v5, ev_v3, ev_l6 hR, han, hcn] at hpair
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 6) hR),
        ev_v1, ev_v0, ev_l6 hR, hxeq, hyeq]
      exact hc2 an bn cn dn hpair
    · intro ar br dr xr yr ⟨ha, hb, hd, hx, hy, hpair⟩
      rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v4] at ha
      rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v3] at hb
      rw [eval_isFiniteOrdAt_any (ws_varAt (by omega)), ev_v2] at hd
      rcases ha with ⟨an, han⟩; rcases hb with ⟨bn, hbn⟩; rcases hd with ⟨dn, hdn⟩
      have hxeq := (eval_preCNFAddCodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) A _ (by rw [ev_v4]; exact han) (by rw [ev_v3]; exact hbn)).mp hx
      have hyeq := (eval_preCNFAddCodeAt_any hωδ (ws_varAt (by omega)) (ws_varAt (by omega))
        (ws_varAt (by omega)) A _ (by rw [ev_v4]; exact han) (by rw [ev_v2]; exact hdn)).mp hy
      rw [ev_v1] at hxeq; rw [ev_v0] at hyeq
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hR),
        ev_v3, ev_v2, ev_l5 hR, hbn, hdn] at hpair
      rw [eval_hasPairAt_any (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 5) hR),
        ev_v1, ev_v0, ev_l5 hR, hxeq, hyeq]
      exact hc3 an bn dn hpair

/-- Pure-`{∈}` strictly positive minimal-closure definition of `PreCNF.lt`. -/
def preCNFLtAt (vx vy : Var) : Formula :=
  allF (impF (preCNFLtClosedAt (.b .z)) (hasPairAt (liftVar vx) (liftVar vy) (.b .z)))

theorem preCNFLtAt_wellScoped {d : ℕ} {vx vy : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d vy = true) :
    WellScoped d (preCNFLtAt vx vy) = true := by
  unfold preCNFLtAt
  exact allF_wellScoped (impF_wellScoped (preCNFLtClosedAt_wellScoped (ws_b0 d))
    (hasPairAt_wellScoped (liftVar_wellScoped hx) (liftVar_wellScoped hy) (ws_b0 d)))

theorem preCNFLtAt_len_le {d : ℕ} {vx vy : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d vy = true) :
    (preCNFLtAt vx vy).len ≤ 110000 + 2900 * d := by
  unfold preCNFLtAt
  rw [allF_len, impF_len]
  have h1 := preCNFLtClosedAt_len_le (ws_b0 d)
  have h2 := hasPairAt_len_le (liftVar_wellScoped hx) (liftVar_wellScoped hy) (ws_b0 d)
  omega

theorem eval_preCNFLtAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {vx vy : Var}
    (hx : WellScopedVar d vx = true) (hy : WellScopedVar d vy = true)
    {h : WellScoped d (preCNFLtAt vx vy) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) {xn yn : ℕ}
    (hxn : (EvalVar vx hx A env).val = vnNat.{0} xn)
    (hyn : (EvalVar vy hy A env).val = vnNat.{0} yn) :
    Eval rankMem (preCNFLtAt vx vy) h A env ↔
      PreCNF.lt (preCNFOfNat xn) (preCNFOfNat yn) = true := by
  unfold preCNFLtAt at h ⊢
  simp only [eval_allF_iff', eval_impF_iff']
  constructor
  · intro hall
    let R : RankModel δ := ⟨preCNFLtRel, preCNFLtRel_mem_ambient hδlim hωδ⟩
    have hcl : Eval rankMem (preCNFLtClosedAt (.b .z))
        (preCNFLtClosedAt_wellScoped (ws_b0 d)) A (pushEnv R env) := by
      apply (eval_preCNFLtClosedAt_any (le_of_lt hωδ) (ws_b0 d) A (pushEnv R env)).mpr
      rw [evalVar_b0_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro cn dn
        apply pair_mem_preCNFLtRel_iff.mpr
        refine ⟨.zero, .add (preCNFOfNat cn) (preCNFOfNat dn), rfl, rfl, ?_⟩
        simp [PreCNF.encode, encode_preCNFOfNat]
      · intro an bn cn dn hac
        rcases pair_mem_preCNFLtRel_iff.mp hac with ⟨a0, c0, hlt, hae, hce⟩
        have haeq : a0.encode = an := vnNat_injective hae.symm
        have hceq : c0.encode = cn := vnNat_injective hce.symm
        apply pair_mem_preCNFLtRel_iff.mpr
        refine ⟨.add a0 (preCNFOfNat bn), .add c0 (preCNFOfNat dn),
          (preCNF_lt_add_iff _ _ _ _).mpr (Or.inl hlt), ?_, ?_⟩
        · simp [PreCNF.encode, haeq, encode_preCNFOfNat]
        · simp [PreCNF.encode, hceq, encode_preCNFOfNat]
      · intro an bn dn hbd
        rcases pair_mem_preCNFLtRel_iff.mp hbd with ⟨b0, d0, hlt, hbe, hde⟩
        have hbeq : b0.encode = bn := vnNat_injective hbe.symm
        have hdeq : d0.encode = dn := vnNat_injective hde.symm
        apply pair_mem_preCNFLtRel_iff.mpr
        refine ⟨.add (preCNFOfNat an) b0, .add (preCNFOfNat an) d0,
          (preCNF_lt_add_iff _ _ _ _).mpr (Or.inr ⟨rfl, hlt⟩), ?_, ?_⟩
        · simp [PreCNF.encode, hbeq, encode_preCNFOfNat]
        · simp [PreCNF.encode, hdeq, encode_preCNFOfNat]
    have hmem := hall R hcl
    rw [eval_hasPairAt_any (liftVar_wellScoped hx) (liftVar_wellScoped hy) (ws_b0 d),
      evalVar_liftVar_eq hx, evalVar_liftVar_eq hy, evalVar_b0_eq, hxn, hyn] at hmem
    rcases pair_mem_preCNFLtRel_iff.mp hmem with ⟨a, b, hlt, hae, hbe⟩
    have haeq : xn = a.encode := vnNat_injective hae
    have hbeq : yn = b.encode := vnNat_injective hbe
    rw [haeq, hbeq, preCNFOfNat_encode, preCNFOfNat_encode]
    exact hlt
  · intro hlt R hcl
    rcases (eval_preCNFLtClosedAt_any (le_of_lt hωδ) (ws_b0 d) A (pushEnv R env)).mp hcl
      with ⟨hc1, hc2, hc3⟩
    rw [evalVar_b0_eq] at hc1 hc2 hc3
    have hcomp : ∀ a b : PreCNF, PreCNF.lt a b = true →
        ZFSet.pair (vnNat.{0} a.encode) (vnNat.{0} b.encode) ∈ R.val := by
      intro a
      induction a with
      | zero =>
          intro b hlt'
          cases b with
          | zero => simp [PreCNF.lt, PreCNF.cmp] at hlt'
          | add c d => exact hc1 c.encode d.encode
      | add a1 a2 ih1 ih2 =>
          intro b hlt'
          cases b with
          | zero => simp [PreCNF.lt, PreCNF.cmp] at hlt'
          | add c d =>
              rcases (preCNF_lt_add_iff a1 a2 c d).mp hlt' with hac | ⟨rfl, hbd⟩
              · exact hc2 a1.encode a2.encode c.encode d.encode (ih1 c hac)
              · exact hc3 a1.encode a2.encode d.encode (ih2 d hbd)
    have hmem := hcomp (preCNFOfNat xn) (preCNFOfNat yn) hlt
    rw [encode_preCNFOfNat, encode_preCNFOfNat] at hmem
    rw [eval_hasPairAt_any (liftVar_wellScoped hx) (liftVar_wellScoped hy) (ws_b0 d),
      evalVar_liftVar_eq hx, evalVar_liftVar_eq hy, evalVar_b0_eq, hxn, hyn]
    exact hmem

/-! ## Section 4: Strictly Positive Minimal-Closure `isCNFNfAt` -/

/-- Set of `PreCNF.encode` codes of normal-form `CNFOrd` elements. -/
noncomputable def cnfNfSet : ZFSet.{0} :=
  ZFSet.sep (fun v => ∃ x : CNFOrd, v = vnNat.{0} x.val.encode) Ordinal.omega0.toZFSet

theorem mem_cnfNfSet_iff {v : ZFSet.{0}} :
    v ∈ cnfNfSet ↔ ∃ x : CNFOrd, v = vnNat.{0} x.val.encode := by
  unfold cnfNfSet
  rw [ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨x, rfl⟩
    exact ⟨vnNat_mem_omega0_toZFSet x.val.encode, x, rfl⟩

theorem cnfNfSet_mem_ambient {δ : Ordinal.{0}} (hωδ : Ordinal.omega0 < δ) :
    cnfNfSet ∈ ZFSet.vonNeumann δ := by
  rw [ZFSet.mem_vonNeumann]
  refine lt_of_le_of_lt ?_ hωδ
  rw [ZFSet.rank_le_iff]
  intro v hv
  have hmem := (ZFSet.mem_sep.mp hv).1
  rw [← rank_omega0_toZFSet]
  exact ZFSet.rank_lt_of_mem hmem

/-- Strictly positive closure condition for the set of `CNFOrd` codes (3 clauses). -/
def isCNFNfClosedAt (S : Var) : Formula :=
  .c
    (allF (impF (zeroAt (.b .z)) (.m (.b .z) (liftVar S))))
    (.c
      (allN 3 (impF
        (.c (zeroAt (varAt 2))
          (.c (isFiniteOrdAt (varAt 1))
            (.c (preCNFAddCodeAt (varAt 1) (varAt 2) (varAt 0))
              (.m (varAt 1) (liftBy 3 S)))))
        (.m (varAt 0) (liftBy 3 S))))
      (allN 5 (impF
        (.c (isFiniteOrdAt (varAt 4))
          (.c (isFiniteOrdAt (varAt 3))
            (.c (isFiniteOrdAt (varAt 2))
              (.c (preCNFAddCodeAt (varAt 3) (varAt 2) (varAt 1))
                (.c (preCNFAddCodeAt (varAt 4) (varAt 1) (varAt 0))
                  (.c (.m (varAt 4) (liftBy 5 S))
                    (.c (.m (varAt 1) (liftBy 5 S))
                      (.n (preCNFLtAt (varAt 4) (varAt 3))))))))))
        (.m (varAt 0) (liftBy 5 S)))))

theorem isCNFNfClosedAt_wellScoped {d : ℕ} {S : Var} (hS : WellScopedVar d S = true) :
    WellScoped d (isCNFNfClosedAt S) = true := by
  unfold isCNFNfClosedAt
  refine ws_c ?_ (ws_c ?_ ?_)
  · exact allF_wellScoped (impF_wellScoped (zeroAt_wellScoped (ws_b0 d))
      (ws_m (ws_b0 d) (liftVar_wellScoped hS)))
  · apply ws_allN
    refine impF_wellScoped ?_ (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hS))
    exact ws_c (zeroAt_wellScoped (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hS))))
  · apply ws_allN
    refine impF_wellScoped ?_ (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 5) hS))
    exact ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
          (ws_c (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (ws_c (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
              (ws_c (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 5) hS))
                (ws_c (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 5) hS))
                  (ws_n (preCNFLtAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))))))))))

theorem isCNFNfClosedAt_len_le {d : ℕ} {S : Var} (hS : WellScopedVar d S = true) :
    (isCNFNfClosedAt S).len ≤ 190000 + 4800 * d := by
  unfold isCNFNfClosedAt
  simp only [formula_len_c, allF_len, allN_len, impF_len, formula_len_m, formula_len_n]
  have hz1 := zeroAt_len_le (ws_b0 d)
  have eS1 := encodeVar_liftVar_of_ws hS
  have hz2 := zeroAt_len_le (d := d + 3) (ws_varAt (k := 2) (by omega))
  have hf1 := isFiniteOrdAt_len_le (d := d + 3) (ws_varAt (k := 1) (by omega))
  have ha1 := preCNFAddCodeAt_len_le (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have eS3 := encodeVar_liftBy_of_ws 3 hS
  have hf2 := isFiniteOrdAt_len_le (d := d + 5) (ws_varAt (k := 4) (by omega))
  have hf3 := isFiniteOrdAt_len_le (d := d + 5) (ws_varAt (k := 3) (by omega))
  have hf4 := isFiniteOrdAt_len_le (d := d + 5) (ws_varAt (k := 2) (by omega))
  have ha2 := preCNFAddCodeAt_len_le (d := d + 5) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have ha3 := preCNFAddCodeAt_len_le (d := d + 5) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hlt := preCNFLtAt_len_le (d := d + 5) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
  have eS5 := encodeVar_liftBy_of_ws 5 hS
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  have ev0 : (encodeVar (varAt 0)).length = 2 := by rw [← varCost, varCost_varAt]
  have ev1 : (encodeVar (varAt 1)).length = 3 := by rw [← varCost, varCost_varAt]
  have ev4 : (encodeVar (varAt 4)).length = 6 := by rw [← varCost, varCost_varAt]
  omega

private theorem eval_isCNFNfClosedAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {S : Var} (hS : WellScopedVar d S = true)
    {h : WellScoped d (isCNFNfClosedAt S) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isCNFNfClosedAt S) h A env ↔
      (vnNat.{0} 0 ∈ (EvalVar S hS A env).val) ∧
      (∀ a : ℕ, vnNat.{0} a ∈ (EvalVar S hS A env).val →
        vnNat.{0} (Nat.pair a 0 + 1) ∈ (EvalVar S hS A env).val) ∧
      (∀ a c d : ℕ,
        vnNat.{0} a ∈ (EvalVar S hS A env).val →
        vnNat.{0} (Nat.pair c d + 1) ∈ (EvalVar S hS A env).val →
        ¬ PreCNF.lt (preCNFOfNat a) (preCNFOfNat c) = true →
        vnNat.{0} (Nat.pair a (Nat.pair c d + 1) + 1) ∈ (EvalVar S hS A env).val) := by
  unfold isCNFNfClosedAt at h ⊢
  have h1a := zeroAt_wellScoped (ws_b0 d)
  have h1b := ws_m (ws_b0 d) (liftVar_wellScoped hS)
  have h1_ws := allF_wellScoped (impF_wellScoped h1a h1b)
  have h2_b1 := zeroAt_wellScoped (d := d + 3) (ws_varAt (k := 2) (by omega))
  have h2_b2 := isFiniteOrdAt_wellScoped (d := d + 3) (ws_varAt (k := 1) (by omega))
  have h2_b3 := preCNFAddCodeAt_wellScoped (d := d + 3) (ws_varAt (k := 1) (by omega))
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have h2_b4 := ws_m (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 3) hS)
  have h2_c := ws_m (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 3) hS)
  have h2_ws := ws_allN (impF_wellScoped (ws_c h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4))) h2_c)
  have h3_b1 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 4) (by omega))
  have h3_b2 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega))
  have h3_b3 := isFiniteOrdAt_wellScoped (d := d + 5) (ws_varAt (k := 2) (by omega))
  have h3_b4 := preCNFAddCodeAt_wellScoped (d := d + 5) (ws_varAt (k := 3) (by omega))
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have h3_b5 := preCNFAddCodeAt_wellScoped (d := d + 5) (ws_varAt (k := 4) (by omega))
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h3_b6 := ws_m (d := d + 5) (ws_varAt (k := 4) (by omega)) (ws_liftBy (n := 5) hS)
  have h3_b7 := ws_m (d := d + 5) (ws_varAt (k := 1) (by omega)) (ws_liftBy (n := 5) hS)
  have h3_lt := preCNFLtAt_wellScoped (d := d + 5) (ws_varAt (k := 4) (by omega)) (ws_varAt (k := 3) (by omega))
  have h3_b8 := ws_n h3_lt
  have h3_c := ws_m (d := d + 5) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 5) hS)
  have h3_ws := ws_allN (impF_wellScoped
    (ws_c h3_b1 (ws_c h3_b2 (ws_c h3_b3 (ws_c h3_b4 (ws_c h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8))))))) h3_c)
  rw [eval_c_any h1_ws (ws_c h2_ws h3_ws) A env, eval_c_any h2_ws h3_ws A env]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [eval_allF_iff_any (impF_wellScoped h1a h1b) A env]
    constructor
    · intro hc1
      let zr : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) 0⟩
      have hres := (eval_impF_any h1a h1b A (pushEnv zr env)).mp (hc1 zr)
        ((eval_zeroAt_any (ws_b0 d) A (pushEnv zr env)).mpr (by rw [evalVar_b0_eq]; exact vnNat_zero))
      change (EvalVar (.b .z) (ws_b0 d) A (pushEnv zr env)).val ∈
        (EvalVar (liftVar S) (liftVar_wellScoped hS) A (pushEnv zr env)).val at hres
      rwa [evalVar_b0_eq, evalVar_liftVar_eq hS] at hres
    · intro hc1 zr
      rw [eval_impF_any h1a h1b A (pushEnv zr env)]
      intro hz
      have hzeq := (eval_zeroAt_any (ws_b0 d) A (pushEnv zr env)).mp hz
      rw [evalVar_b0_eq, ← vnNat_zero] at hzeq
      change (EvalVar (.b .z) (ws_b0 d) A (pushEnv zr env)).val ∈
        (EvalVar (liftVar S) (liftVar_wellScoped hS) A (pushEnv zr env)).val
      rw [evalVar_b0_eq, evalVar_liftVar_eq hS, hzeq]
      exact hc1
  · simp only [allN]
    constructor
    · intro hc2 a ha
      let zr : RankModel δ := ⟨vnNat.{0} 0, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) 0⟩
      let ar : RankModel δ := ⟨vnNat.{0} a, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) a⟩
      let yr : RankModel δ := ⟨vnNat.{0} (Nat.pair a 0 + 1),
        vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) (Nat.pair a 0 + 1)⟩
      let env3 := pushEnv yr (pushEnv ar (pushEnv zr env))
      have hz' := (eval_allF_iff_any (allF_wellScoped (allF_wellScoped (impF_wellScoped (ws_c h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4))) h2_c))) A env).mp hc2 zr
      have ha' := (eval_allF_iff_any (allF_wellScoped (impF_wellScoped (ws_c h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4))) h2_c)) A (pushEnv zr env)).mp hz' ar
      have hy' := (eval_allF_iff_any (impF_wellScoped (ws_c h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4))) h2_c) A (pushEnv ar (pushEnv zr env))).mp ha' yr
      have h1 : (EvalVar (varAt 2) (ws_varAt (d := d + 3) (k := 2) (by omega)) A env3).val = vnNat.{0} 0 :=
        congrArg Subtype.val (ev_v2 A zr ar yr env)
      have h2 : (EvalVar (varAt 1) (ws_varAt (d := d + 3) (k := 1) (by omega)) A env3).val = vnNat.{0} a :=
        congrArg Subtype.val (ev_v1 A ar yr (pushEnv zr env))
      have h3 : (EvalVar (varAt 0) (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).val = vnNat.{0} (Nat.pair a 0 + 1) :=
        congrArg Subtype.val (ev_v0 A yr (pushEnv ar (pushEnv zr env)))
      have hres := (eval_impF_any (ws_c h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4))) h2_c A env3).mp hy'
        ((eval_c_any h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4)) A env3).mpr ⟨
          (eval_zeroAt_any _ A env3).mpr (by rw [h1]; exact vnNat_zero),
          (eval_c_any h2_b2 (ws_c h2_b3 h2_b4) A env3).mpr ⟨
            (eval_isFiniteOrdAt_any _ A env3).mpr ⟨a, h2⟩,
            (eval_c_any h2_b3 h2_b4 A env3).mpr ⟨
              (eval_preCNFAddCodeAt_any (le_of_lt hωδ) _ _ _ A env3 h2 h1).mpr h3,
              by change _ ∈ _; rw [h2, ev_l3 hS A zr ar yr env]; exact ha⟩⟩⟩)
      change _ ∈ _ at hres
      rwa [h3, ev_l3 hS A zr ar yr env] at hres
    · intro hc2
      rw [eval_allF_iff_any (allF_wellScoped (allF_wellScoped (impF_wellScoped (ws_c h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4))) h2_c))) A env]
      intro zr
      rw [eval_allF_iff_any (allF_wellScoped (impF_wellScoped (ws_c h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4))) h2_c)) A (pushEnv zr env)]
      intro ar
      rw [eval_allF_iff_any (impF_wellScoped (ws_c h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4))) h2_c) A (pushEnv ar (pushEnv zr env))]
      intro yr
      let env3 := pushEnv yr (pushEnv ar (pushEnv zr env))
      rw [eval_impF_any (ws_c h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4))) h2_c A env3]
      intro hp
      rw [eval_c_any h2_b1 (ws_c h2_b2 (ws_c h2_b3 h2_b4)) A env3] at hp
      rcases hp with ⟨hz, hp⟩
      rw [eval_c_any h2_b2 (ws_c h2_b3 h2_b4) A env3] at hp
      rcases hp with ⟨ha, hp⟩
      rw [eval_c_any h2_b3 h2_b4 A env3] at hp
      rcases hp with ⟨hadd, haS⟩
      have hzeq := (eval_zeroAt_any (ws_varAt (d := d + 3) (k := 2) (by omega)) A env3).mp hz
      rw [← vnNat_zero] at hzeq
      rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 3) (k := 1) (by omega)) A env3).mp ha with ⟨an, han⟩
      have hyeq := (eval_preCNFAddCodeAt_any (le_of_lt hωδ)
        (ws_varAt (d := d + 3) (k := 1) (by omega))
        (ws_varAt (d := d + 3) (k := 2) (by omega))
        (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3 han hzeq).mp hadd
      change (EvalVar (varAt 1) (ws_varAt (d := d + 3) (k := 1) (by omega)) A env3).val ∈
        (EvalVar (liftBy 3 S) (ws_liftBy (n := 3) hS) A env3).val at haS
      change (EvalVar (varAt 0) (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).val ∈
        (EvalVar (liftBy 3 S) (ws_liftBy (n := 3) hS) A env3).val
      rw [han, ev_l3 hS A zr ar yr env] at haS
      rw [hyeq, ev_l3 hS A zr ar yr env]
      exact hc2 an haS
  · simp only [allN]
    have hpre_ws := ws_c h3_b1 (ws_c h3_b2 (ws_c h3_b3 (ws_c h3_b4 (ws_c h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8))))))
    have himp_ws := impF_wellScoped hpre_ws h3_c
    constructor
    · intro hc3 a c dd ha hb hnotlt
      let ar : RankModel δ := ⟨vnNat.{0} a, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) a⟩
      let cr : RankModel δ := ⟨vnNat.{0} c, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) c⟩
      let dr : RankModel δ := ⟨vnNat.{0} dd, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) dd⟩
      let br : RankModel δ := ⟨vnNat.{0} (Nat.pair c dd + 1),
        vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) (Nat.pair c dd + 1)⟩
      let yr : RankModel δ := ⟨vnNat.{0} (Nat.pair a (Nat.pair c dd + 1) + 1),
        vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) (Nat.pair a (Nat.pair c dd + 1) + 1)⟩
      let env5 := pushEnv yr (pushEnv br (pushEnv dr (pushEnv cr (pushEnv ar env))))
      have h1 : (EvalVar (varAt 4) (ws_varAt (d := d + 5) (k := 4) (by omega)) A env5).val = vnNat.{0} a :=
        congrArg Subtype.val (ev_v4 A ar cr dr br yr env)
      have h2 : (EvalVar (varAt 3) (ws_varAt (d := d + 5) (k := 3) (by omega)) A env5).val = vnNat.{0} c :=
        congrArg Subtype.val (ev_v3 A cr dr br yr (pushEnv ar env))
      have h3 : (EvalVar (varAt 2) (ws_varAt (d := d + 5) (k := 2) (by omega)) A env5).val = vnNat.{0} dd :=
        congrArg Subtype.val (ev_v2 A dr br yr (pushEnv cr (pushEnv ar env)))
      have h4 : (EvalVar (varAt 1) (ws_varAt (d := d + 5) (k := 1) (by omega)) A env5).val = vnNat.{0} (Nat.pair c dd + 1) :=
        congrArg Subtype.val (ev_v1 A br yr (pushEnv dr (pushEnv cr (pushEnv ar env))))
      have h5 : (EvalVar (varAt 0) (ws_varAt (d := d + 5) (k := 0) (by omega)) A env5).val = vnNat.{0} (Nat.pair a (Nat.pair c dd + 1) + 1) :=
        congrArg Subtype.val (ev_v0 A yr (pushEnv br (pushEnv dr (pushEnv cr (pushEnv ar env)))))
      have s1 := (eval_allF_iff_any (allF_wellScoped (allF_wellScoped (allF_wellScoped (allF_wellScoped himp_ws)))) A env).mp hc3 ar
      have s2 := (eval_allF_iff_any (allF_wellScoped (allF_wellScoped (allF_wellScoped himp_ws))) A _).mp s1 cr
      have s3 := (eval_allF_iff_any (allF_wellScoped (allF_wellScoped himp_ws)) A _).mp s2 dr
      have s4 := (eval_allF_iff_any (allF_wellScoped himp_ws) A _).mp s3 br
      have s5 := (eval_allF_iff_any himp_ws A _).mp s4 yr
      have hres := (eval_impF_any hpre_ws h3_c A env5).mp s5
        ((eval_c_any h3_b1 (ws_c h3_b2 (ws_c h3_b3 (ws_c h3_b4 (ws_c h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8)))))) A env5).mpr
          ⟨(eval_isFiniteOrdAt_any (ws_varAt (d := d + 5) (k := 4) (by omega)) A env5).mpr ⟨a, h1⟩,
          (eval_c_any h3_b2 (ws_c h3_b3 (ws_c h3_b4 (ws_c h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8))))) A env5).mpr
            ⟨(eval_isFiniteOrdAt_any (ws_varAt (d := d + 5) (k := 3) (by omega)) A env5).mpr ⟨c, h2⟩,
            (eval_c_any h3_b3 (ws_c h3_b4 (ws_c h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8)))) A env5).mpr
              ⟨(eval_isFiniteOrdAt_any (ws_varAt (d := d + 5) (k := 2) (by omega)) A env5).mpr ⟨dd, h3⟩,
              (eval_c_any h3_b4 (ws_c h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8))) A env5).mpr
                ⟨(eval_preCNFAddCodeAt_any (le_of_lt hωδ)
                    (ws_varAt (d := d + 5) (k := 3) (by omega))
                    (ws_varAt (d := d + 5) (k := 2) (by omega))
                    (ws_varAt (d := d + 5) (k := 1) (by omega)) A env5 h2 h3).mpr h4,
                (eval_c_any h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8)) A env5).mpr
                  ⟨(eval_preCNFAddCodeAt_any (le_of_lt hωδ)
                      (ws_varAt (d := d + 5) (k := 4) (by omega))
                      (ws_varAt (d := d + 5) (k := 1) (by omega))
                      (ws_varAt (d := d + 5) (k := 0) (by omega)) A env5 h1 h4).mpr h5,
                  (eval_c_any h3_b6 (ws_c h3_b7 h3_b8) A env5).mpr
                    ⟨by change (EvalVar (varAt 4) (ws_varAt (d := d + 5) (k := 4) (by omega)) A env5).val ∈
                          (EvalVar (liftBy 5 S) (ws_liftBy (n := 5) hS) A env5).val
                        rw [h1, ev_l5 hS A ar cr dr br yr env]; exact ha,
                    (eval_c_any h3_b7 h3_b8 A env5).mpr
                      ⟨by change (EvalVar (varAt 1) (ws_varAt (d := d + 5) (k := 1) (by omega)) A env5).val ∈
                            (EvalVar (liftBy 5 S) (ws_liftBy (n := 5) hS) A env5).val
                          rw [h4, ev_l5 hS A ar cr dr br yr env]; exact hb,
                      (eval_n_any h3_lt A env5).mpr (fun hbad =>
                        hnotlt ((eval_preCNFLtAt_any hδlim hωδ
                          (ws_varAt (d := d + 5) (k := 4) (by omega))
                          (ws_varAt (d := d + 5) (k := 3) (by omega)) A env5 h1 h2).mp hbad))⟩⟩⟩⟩⟩⟩⟩)
      change _ ∈ _ at hres
      rwa [h5, ev_l5 hS A ar cr dr br yr env] at hres
    · intro hc3
      rw [eval_allF_iff_any (allF_wellScoped (allF_wellScoped (allF_wellScoped (allF_wellScoped himp_ws)))) A env]; intro ar
      rw [eval_allF_iff_any (allF_wellScoped (allF_wellScoped (allF_wellScoped himp_ws))) A _]; intro cr
      rw [eval_allF_iff_any (allF_wellScoped (allF_wellScoped himp_ws)) A _]; intro dr
      rw [eval_allF_iff_any (allF_wellScoped himp_ws) A _]; intro br
      rw [eval_allF_iff_any himp_ws A _]; intro yr
      let env5 := pushEnv yr (pushEnv br (pushEnv dr (pushEnv cr (pushEnv ar env))))
      rw [eval_impF_any hpre_ws h3_c A env5]; intro hp
      rw [eval_c_any h3_b1 (ws_c h3_b2 (ws_c h3_b3 (ws_c h3_b4 (ws_c h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8)))))) A env5] at hp; rcases hp with ⟨ha, hp⟩
      rw [eval_c_any h3_b2 (ws_c h3_b3 (ws_c h3_b4 (ws_c h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8))))) A env5] at hp; rcases hp with ⟨hc, hp⟩
      rw [eval_c_any h3_b3 (ws_c h3_b4 (ws_c h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8)))) A env5] at hp; rcases hp with ⟨hd, hp⟩
      rw [eval_c_any h3_b4 (ws_c h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8))) A env5] at hp; rcases hp with ⟨hbadd, hp⟩
      rw [eval_c_any h3_b5 (ws_c h3_b6 (ws_c h3_b7 h3_b8)) A env5] at hp; rcases hp with ⟨hyadd, hp⟩
      rw [eval_c_any h3_b6 (ws_c h3_b7 h3_b8) A env5] at hp; rcases hp with ⟨haS, hp⟩
      rw [eval_c_any h3_b7 h3_b8 A env5] at hp; rcases hp with ⟨hbS, hnotlt⟩
      rw [eval_n_any h3_lt A env5] at hnotlt
      rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 5) (k := 4) (by omega)) A env5).mp ha with ⟨an, han⟩
      rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 5) (k := 3) (by omega)) A env5).mp hc with ⟨cn, hcn⟩
      rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 5) (k := 2) (by omega)) A env5).mp hd with ⟨dn, hdn⟩
      have hbeq := (eval_preCNFAddCodeAt_any (le_of_lt hωδ)
        (ws_varAt (d := d + 5) (k := 3) (by omega))
        (ws_varAt (d := d + 5) (k := 2) (by omega))
        (ws_varAt (d := d + 5) (k := 1) (by omega)) A env5 hcn hdn).mp hbadd
      have hyeq := (eval_preCNFAddCodeAt_any (le_of_lt hωδ)
        (ws_varAt (d := d + 5) (k := 4) (by omega))
        (ws_varAt (d := d + 5) (k := 1) (by omega))
        (ws_varAt (d := d + 5) (k := 0) (by omega)) A env5 han hbeq).mp hyadd
      change (EvalVar (varAt 4) (ws_varAt (d := d + 5) (k := 4) (by omega)) A env5).val ∈
        (EvalVar (liftBy 5 S) (ws_liftBy (n := 5) hS) A env5).val at haS
      change (EvalVar (varAt 1) (ws_varAt (d := d + 5) (k := 1) (by omega)) A env5).val ∈
        (EvalVar (liftBy 5 S) (ws_liftBy (n := 5) hS) A env5).val at hbS
      change (EvalVar (varAt 0) (ws_varAt (d := d + 5) (k := 0) (by omega)) A env5).val ∈
        (EvalVar (liftBy 5 S) (ws_liftBy (n := 5) hS) A env5).val
      rw [han, ev_l5 hS A ar cr dr br yr env] at haS
      rw [hbeq, ev_l5 hS A ar cr dr br yr env] at hbS
      have hnotlt' : ¬ PreCNF.lt (preCNFOfNat an) (preCNFOfNat cn) = true := fun hlt =>
        hnotlt ((eval_preCNFLtAt_any hδlim hωδ
          (ws_varAt (d := d + 5) (k := 4) (by omega))
          (ws_varAt (d := d + 5) (k := 3) (by omega)) A env5 han hcn).mpr hlt)
      rw [hyeq, ev_l5 hS A ar cr dr br yr env]
      exact hc3 an cn dn haS hbS hnotlt'

/-- Pure-`{∈}` strictly positive minimal-closure recognizer for `CNFOrd` codes. -/
def isCNFNfAt (vx : Var) : Formula :=
  .c (isFiniteOrdAt vx)
    (allF (impF (isCNFNfClosedAt (.b .z)) (.m (liftVar vx) (.b .z))))

theorem isCNFNfAt_wellScoped {d : ℕ} {vx : Var} (hx : WellScopedVar d vx = true) :
    WellScoped d (isCNFNfAt vx) = true := by
  unfold isCNFNfAt
  exact ws_c (isFiniteOrdAt_wellScoped hx)
    (allF_wellScoped (impF_wellScoped (isCNFNfClosedAt_wellScoped (ws_b0 d))
      (ws_m (liftVar_wellScoped hx) (ws_b0 d))))

theorem isCNFNfAt_len_le {d : ℕ} {vx : Var} (hx : WellScopedVar d vx = true) :
    (isCNFNfAt vx).len ≤ 200000 + 5000 * d := by
  unfold isCNFNfAt
  rw [formula_len_c, allF_len, impF_len, formula_len_m]
  have h1 := isFiniteOrdAt_len_le hx
  have h2 := isCNFNfClosedAt_len_le (ws_b0 d)
  have e1 := encodeVar_liftVar_of_ws hx
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  omega

theorem eval_isCNFNfAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {vx : Var} (hx : WellScopedVar d vx = true)
    {h : WellScoped d (isCNFNfAt vx) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isCNFNfAt vx) h A env ↔
      ∃ c : CNFOrd, (EvalVar vx hx A env).val = vnNat.{0} c.val.encode := by
  unfold isCNFNfAt at h ⊢
  simp only [eval_c_iff', eval_allF_iff', eval_impF_iff']
  constructor
  · rintro ⟨hfin, hall⟩
    let S : RankModel δ := ⟨cnfNfSet, cnfNfSet_mem_ambient hωδ⟩
    have hcl : Eval rankMem (isCNFNfClosedAt (.b .z))
        (isCNFNfClosedAt_wellScoped (ws_b0 d)) A (pushEnv S env) := by
      apply (eval_isCNFNfClosedAt_any hδlim hωδ (ws_b0 d) A (pushEnv S env)).mpr
      rw [evalVar_b0_eq]
      refine ⟨?_, ?_, ?_⟩
      · exact mem_cnfNfSet_iff.mpr ⟨CNFOrd.zero, rfl⟩
      · intro an haS
        rcases mem_cnfNfSet_iff.mp haS with ⟨a0, hae⟩
        have haeq : a0.val.encode = an := vnNat_injective hae.symm
        have hnf : (PreCNF.add a0.val .zero).IsNF = true :=
          (preCNF_isNF_add_iff _ _).mpr ⟨a0.property, rfl, rfl⟩
        apply mem_cnfNfSet_iff.mpr
        refine ⟨⟨.add a0.val .zero, hnf⟩, ?_⟩
        simp [PreCNF.encode, haeq]
      · intro an cn dn haS hbS hnotlt
        rcases mem_cnfNfSet_iff.mp haS with ⟨a0, hae⟩
        rcases mem_cnfNfSet_iff.mp hbS with ⟨b0, hbe⟩
        have haeq : a0.val.encode = an := vnNat_injective hae.symm
        have hbeq : b0.val.encode = Nat.pair cn dn + 1 := vnNat_injective hbe.symm
        have hbval : b0.val = .add (preCNFOfNat cn) (preCNFOfNat dn) := by
          rw [← preCNFOfNat_encode b0.val, hbeq, preCNFOfNat_pair_succ]
        have hhead : PreCNF.headLe a0.val b0.val = true := by
          rw [hbval]
          have hnot : ¬ PreCNF.lt a0.val (preCNFOfNat cn) = true := by
            simpa [← haeq, preCNFOfNat_encode] using hnotlt
          simp [PreCNF.headLe, PreCNF.le, hnot]
        have hnf : (PreCNF.add a0.val b0.val).IsNF = true :=
          (preCNF_isNF_add_iff _ _).mpr ⟨a0.property, b0.property, hhead⟩
        apply mem_cnfNfSet_iff.mpr
        refine ⟨⟨.add a0.val b0.val, hnf⟩, ?_⟩
        simp [PreCNF.encode, haeq, hbeq]
    have hmem := hall S hcl
    simp only [Eval, rankMem] at hmem
    rw [evalVar_liftVar_eq hx, evalVar_b0_eq] at hmem
    exact mem_cnfNfSet_iff.mp hmem
  · rintro ⟨c, hce⟩
    refine ⟨(eval_isFiniteOrdAt_any hx A env).mpr ⟨c.val.encode, hce⟩, ?_⟩
    intro S hcl
    rcases (eval_isCNFNfClosedAt_any hδlim hωδ (ws_b0 d) A (pushEnv S env)).mp hcl
      with ⟨hc1, hc2, hc3⟩
    rw [evalVar_b0_eq] at hc1 hc2 hc3
    have hcomp : ∀ t : PreCNF, t.IsNF = true → vnNat.{0} t.encode ∈ S.val := by
      intro t
      induction t with
      | zero => intro _; exact hc1
      | add a b iha ihb =>
          intro hnf
          rcases (preCNF_isNF_add_iff a b).mp hnf with ⟨ha, hb, hh⟩
          have haS := iha ha
          have hbS := ihb hb
          cases b with
          | zero => exact hc2 a.encode haS
          | add c d =>
              have hnotlt : ¬ PreCNF.lt (preCNFOfNat a.encode) (preCNFOfNat c.encode) = true := by
                rw [preCNFOfNat_encode, preCNFOfNat_encode]
                simpa [PreCNF.headLe, PreCNF.le] using hh
              exact hc3 a.encode c.encode d.encode haS hbS hnotlt
    simp only [Eval, rankMem]
    rw [evalVar_liftVar_eq hx, evalVar_b0_eq, hce]
    exact hcomp c.val c.property

/-! ## Section 5: One-Step Normal-Form Addition `omegaPowAddAt` -/

/-- Pure-`{∈}` relation encoding `omegaPowAdd α β = out` on `CNFOrd` codes. -/
def omegaPowAddAt (a b out : Var) : Formula :=
  orF
    (exN 2 (.c (isFiniteOrdAt (varAt 1))
      (.c (isFiniteOrdAt (varAt 0))
        (.c (preCNFAddCodeAt (varAt 1) (varAt 0) (liftBy 2 b))
          (.c (preCNFLtAt (liftBy 2 a) (varAt 1))
            (.c (isFiniteOrdAt (liftBy 2 out))
              (.c (.n (.m (liftBy 2 out) (liftBy 2 b)))
                (.n (.m (liftBy 2 b) (liftBy 2 out))))))))))
    (.c
      (allN 2 (impF
        (.c (isFiniteOrdAt (varAt 1))
          (.c (isFiniteOrdAt (varAt 0))
            (preCNFAddCodeAt (varAt 1) (varAt 0) (liftBy 2 b))))
        (.n (preCNFLtAt (liftBy 2 a) (varAt 1)))))
      (preCNFAddCodeAt a b out))

theorem omegaPowAddAt_wellScoped {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    WellScoped d (omegaPowAddAt a b out) = true := by
  unfold omegaPowAddAt
  apply orF_wellScoped
  · apply ws_exN
    exact ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (ws_c (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hb))
          (ws_c (preCNFLtAt_wellScoped (ws_liftBy (n := 2) ha) (ws_varAt (by omega)))
            (ws_c (isFiniteOrdAt_wellScoped (ws_liftBy (n := 2) ho))
              (ws_c (ws_n (ws_m (ws_liftBy (n := 2) ho) (ws_liftBy (n := 2) hb)))
                (ws_n (ws_m (ws_liftBy (n := 2) hb) (ws_liftBy (n := 2) ho))))))))
  · refine ws_c ?_ (preCNFAddCodeAt_wellScoped ha hb ho)
    apply ws_allN
    refine impF_wellScoped ?_ (ws_n (preCNFLtAt_wellScoped (ws_liftBy (n := 2) ha) (ws_varAt (by omega))))
    exact ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
      (ws_c (isFiniteOrdAt_wellScoped (ws_varAt (by omega)))
        (preCNFAddCodeAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 2) hb)))

theorem omegaPowAddAt_len_le {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true) :
    (omegaPowAddAt a b out).len ≤ 300000 + 8000 * d := by
  unfold omegaPowAddAt
  simp only [orF_len, exN_len, allN_len, impF_len, formula_len_c, formula_len_n, formula_len_m]
  have hf1 := isFiniteOrdAt_len_le (d := d + 2) (ws_varAt (k := 1) (by omega))
  have hf2 := isFiniteOrdAt_len_le (d := d + 2) (ws_varAt (k := 0) (by omega))
  have hadd1 := preCNFAddCodeAt_len_le (d := d + 2) (ws_varAt (k := 1) (by omega))
    (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 2) hb)
  have hlt1 := preCNFLtAt_len_le (d := d + 2) (ws_liftBy (n := 2) ha) (ws_varAt (k := 1) (by omega))
  have hf3 := isFiniteOrdAt_len_le (ws_liftBy (n := 2) ho)
  have eo := encodeVar_liftBy_of_ws 2 ho
  have eb := encodeVar_liftBy_of_ws 2 hb
  have hadd2 := preCNFAddCodeAt_len_le ha hb ho
  omega

theorem eval_omegaPowAddAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (hωδ : Ordinal.omega0 < δ) {d : ℕ} {a b out : Var}
    (ha : WellScopedVar d a = true) (hb : WellScopedVar d b = true)
    (ho : WellScopedVar d out = true)
    {h : WellScoped d (omegaPowAddAt a b out) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) (α β : CNFOrd)
    (hav : (EvalVar a ha A env).val = vnNat.{0} α.val.encode)
    (hbv : (EvalVar b hb A env).val = vnNat.{0} β.val.encode) :
    Eval rankMem (omegaPowAddAt a b out) h A env ↔
      (EvalVar out ho A env).val = vnNat.{0} (omegaPowAdd α β).val.encode := by
  unfold omegaPowAddAt at h ⊢
  have hf1_ws := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 1) (by omega))
  have hf2_ws := isFiniteOrdAt_wellScoped (d := d + 2) (ws_varAt (k := 0) (by omega))
  have hadd_ws := preCNFAddCodeAt_wellScoped (d := d + 2) (ws_varAt (k := 1) (by omega))
    (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 2) hb)
  have hlt_ws := preCNFLtAt_wellScoped (d := d + 2) (ws_liftBy (n := 2) ha) (ws_varAt (k := 1) (by omega))
  have hofin_ws := isFiniteOrdAt_wellScoped (d := d + 2) (ws_liftBy (n := 2) ho)
  have hm1_ws := ws_m (d := d + 2) (ws_liftBy (n := 2) ho) (ws_liftBy (n := 2) hb)
  have hm2_ws := ws_m (d := d + 2) (ws_liftBy (n := 2) hb) (ws_liftBy (n := 2) ho)
  have h1_body := ws_c hf1_ws (ws_c hf2_ws (ws_c hadd_ws (ws_c hlt_ws (ws_c hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws))))))
  have h1_ws : WellScoped d (exN 2 (.c (isFiniteOrdAt (varAt 1))
        (.c (isFiniteOrdAt (varAt 0))
          (.c (preCNFAddCodeAt (varAt 1) (varAt 0) (liftBy 2 b))
            (.c (preCNFLtAt (liftBy 2 a) (varAt 1))
              (.c (isFiniteOrdAt (liftBy 2 out))
                (.c (.n (.m (liftBy 2 out) (liftBy 2 b)))
                  (.n (.m (liftBy 2 b) (liftBy 2 out)))))))))) = true :=
    ws_q (ws_q h1_body)
  have h2_pre := ws_c hf1_ws (ws_c hf2_ws hadd_ws)
  have h2_imp := impF_wellScoped h2_pre (ws_n hlt_ws)
  have h2_all : WellScoped d (allN 2 (impF
        (.c (isFiniteOrdAt (varAt 1))
          (.c (isFiniteOrdAt (varAt 0))
            (preCNFAddCodeAt (varAt 1) (varAt 0) (liftBy 2 b))))
        (.n (preCNFLtAt (liftBy 2 a) (varAt 1))))) = true :=
    allF_wellScoped (allF_wellScoped h2_imp)
  have h2_add := preCNFAddCodeAt_wellScoped ha hb ho
  have h2_ws := ws_c h2_all h2_add
  have hcase1_iff : Eval rankMem (exN 2 (.c (isFiniteOrdAt (varAt 1))
        (.c (isFiniteOrdAt (varAt 0))
          (.c (preCNFAddCodeAt (varAt 1) (varAt 0) (liftBy 2 b))
            (.c (preCNFLtAt (liftBy 2 a) (varAt 1))
              (.c (isFiniteOrdAt (liftBy 2 out))
                (.c (.n (.m (liftBy 2 out) (liftBy 2 b)))
                  (.n (.m (liftBy 2 b) (liftBy 2 out)))))))))) h1_ws A env ↔
      (∃ c dd : PreCNF, β.val = .add c dd ∧ PreCNF.lt α.val c = true) ∧
      (EvalVar out ho A env).val = vnNat.{0} β.val.encode := by
    rw [show Eval rankMem (exN 2 _) h1_ws A env ↔ ∃ cr, Eval rankMem (exN 1 _) (ws_q h1_body) A (pushEnv cr env)
      from eval_q_any (ws_q h1_body) A env]
    constructor
    · rintro ⟨cr, hq⟩
      rw [show Eval rankMem (exN 1 _) (ws_q h1_body) A (pushEnv cr env) ↔
          ∃ dr, Eval rankMem _ h1_body A (pushEnv dr (pushEnv cr env))
        from eval_q_any h1_body A (pushEnv cr env)] at hq
      rcases hq with ⟨dr, hbd⟩
      let env2 := pushEnv dr (pushEnv cr env)
      rw [eval_c_any hf1_ws (ws_c hf2_ws (ws_c hadd_ws (ws_c hlt_ws (ws_c hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws)))))) A env2] at hbd; rcases hbd with ⟨hc, hbd⟩
      rw [eval_c_any hf2_ws (ws_c hadd_ws (ws_c hlt_ws (ws_c hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws))))) A env2] at hbd; rcases hbd with ⟨hd, hbd⟩
      rw [eval_c_any hadd_ws (ws_c hlt_ws (ws_c hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws)))) A env2] at hbd; rcases hbd with ⟨hadd, hbd⟩
      rw [eval_c_any hlt_ws (ws_c hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws))) A env2] at hbd; rcases hbd with ⟨hlt, hbd⟩
      rw [eval_c_any hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws)) A env2] at hbd; rcases hbd with ⟨hofin, hbd⟩
      rw [eval_c_any (ws_n hm1_ws) (ws_n hm2_ws) A env2] at hbd; rcases hbd with ⟨hnm1, hnm2⟩
      rw [eval_n_any hm1_ws A env2] at hnm1
      rw [eval_n_any hm2_ws A env2] at hnm2
      rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 1) (by omega)) A env2).mp hc with ⟨cn, hcn⟩
      rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2).mp hd with ⟨dn, hdn⟩
      have hbeq := (eval_preCNFAddCodeAt_any (le_of_lt hωδ)
        (ws_varAt (d := d + 2) (k := 1) (by omega))
        (ws_varAt (d := d + 2) (k := 0) (by omega))
        (ws_liftBy (n := 2) hb) A env2 hcn hdn).mp hadd
      rw [ev_l2 hb A cr dr env, hbv] at hbeq
      have hbval : β.val = .add (preCNFOfNat cn) (preCNFOfNat dn) := by
        rw [← preCNFOfNat_encode β.val, vnNat_injective hbeq, preCNFOfNat_pair_succ]
      have hlt' := (eval_preCNFLtAt_any hδlim hωδ
        (ws_liftBy (n := 2) ha) (ws_varAt (d := d + 2) (k := 1) (by omega)) A env2
        (by rw [ev_l2 ha A cr dr env, hav]) hcn).mp hlt
      rw [preCNFOfNat_encode] at hlt'
      rcases (eval_isFiniteOrdAt_any (ws_liftBy (n := 2) ho) A env2).mp hofin with ⟨on, hon⟩
      rw [ev_l2 ho A cr dr env] at hon
      change ¬ _ ∈ _ at hnm1 hnm2
      rw [ev_l2 ho A cr dr env, ev_l2 hb A cr dr env, hon, hbv] at hnm1 hnm2
      exact ⟨⟨preCNFOfNat cn, preCNFOfNat dn, hbval, hlt'⟩,
        by rw [hon, vnNat_eq_of_not_mem hnm1 hnm2]⟩
    · rintro ⟨⟨c, dd, hβeq, hlt⟩, hout⟩
      let cr : RankModel δ := ⟨vnNat.{0} c.encode,
        vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) c.encode⟩
      let dr : RankModel δ := ⟨vnNat.{0} dd.encode,
        vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) dd.encode⟩
      let env2 := pushEnv dr (pushEnv cr env)
      have h1 : (EvalVar (varAt 1) (ws_varAt (d := d + 2) (k := 1) (by omega)) A env2).val = vnNat.{0} c.encode :=
        congrArg Subtype.val (ev_v1 A cr dr env)
      have h2 : (EvalVar (varAt 0) (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2).val = vnNat.{0} dd.encode :=
        congrArg Subtype.val (ev_v0 A dr (pushEnv cr env))
      refine ⟨cr, (eval_q_any h1_body A (pushEnv cr env)).mpr ⟨dr, ?_⟩⟩
      refine (eval_c_any hf1_ws (ws_c hf2_ws (ws_c hadd_ws (ws_c hlt_ws (ws_c hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws)))))) A env2).mpr
        ⟨(eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 1) (by omega)) A env2).mpr ⟨c.encode, h1⟩,
        (eval_c_any hf2_ws (ws_c hadd_ws (ws_c hlt_ws (ws_c hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws))))) A env2).mpr
          ⟨(eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2).mpr ⟨dd.encode, h2⟩,
          (eval_c_any hadd_ws (ws_c hlt_ws (ws_c hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws)))) A env2).mpr
            ⟨(eval_preCNFAddCodeAt_any (le_of_lt hωδ)
              (ws_varAt (d := d + 2) (k := 1) (by omega))
              (ws_varAt (d := d + 2) (k := 0) (by omega))
              (ws_liftBy (n := 2) hb) A env2 h1 h2).mpr
              (by rw [ev_l2 hb A cr dr env, hbv, hβeq]; rfl),
            (eval_c_any hlt_ws (ws_c hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws))) A env2).mpr
              ⟨(eval_preCNFLtAt_any hδlim hωδ
                (ws_liftBy (n := 2) ha)
                (ws_varAt (d := d + 2) (k := 1) (by omega)) A env2
                (by rw [ev_l2 ha A cr dr env, hav]) h1).mpr (by rw [preCNFOfNat_encode, preCNFOfNat_encode]; exact hlt),
              (eval_c_any hofin_ws (ws_c (ws_n hm1_ws) (ws_n hm2_ws)) A env2).mpr
                ⟨(eval_isFiniteOrdAt_any (ws_liftBy (n := 2) ho) A env2).mpr
                  ⟨β.val.encode, by rw [ev_l2 ho A cr dr env, hout]⟩,
                (eval_c_any (ws_n hm1_ws) (ws_n hm2_ws) A env2).mpr ⟨
                  (eval_n_any hm1_ws A env2).mpr (by
                    change ¬ _ ∈ _; rw [ev_l2 ho A cr dr env, ev_l2 hb A cr dr env, hout, hbv]
                    exact fun hm => lt_irrefl _ (vnNat_mem_iff_lt.mp hm)),
                  (eval_n_any hm2_ws A env2).mpr (by
                    change ¬ _ ∈ _; rw [ev_l2 ho A cr dr env, ev_l2 hb A cr dr env, hout, hbv]
                    exact fun hm => lt_irrefl _ (vnNat_mem_iff_lt.mp hm))⟩⟩⟩⟩⟩⟩
  have hcase2_iff : Eval rankMem (.c (allN 2 (impF
        (.c (isFiniteOrdAt (varAt 1))
          (.c (isFiniteOrdAt (varAt 0))
            (preCNFAddCodeAt (varAt 1) (varAt 0) (liftBy 2 b))))
        (.n (preCNFLtAt (liftBy 2 a) (varAt 1)))))
      (preCNFAddCodeAt a b out)) h2_ws A env ↔
      (¬ ∃ c dd : PreCNF, β.val = .add c dd ∧ PreCNF.lt α.val c = true) ∧
      (EvalVar out ho A env).val = vnNat.{0} (PreCNF.add α.val β.val).encode := by
    rw [eval_c_any h2_all h2_add A env]
    refine and_congr ?_ (eval_preCNFAddCodeAt_any (le_of_lt hωδ) ha hb ho A env hav hbv)
    rw [show Eval rankMem (allN 2 _) h2_all A env ↔
        ∀ cr, Eval rankMem (allN 1 _) (allF_wellScoped h2_imp) A (pushEnv cr env)
      from eval_allF_iff_any (allF_wellScoped h2_imp) A env]
    constructor
    · intro hno ⟨c, dd, hβeq, hlt⟩
      let cr : RankModel δ := ⟨vnNat.{0} c.encode,
        vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) c.encode⟩
      let dr : RankModel δ := ⟨vnNat.{0} dd.encode,
        vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) dd.encode⟩
      let env2 := pushEnv dr (pushEnv cr env)
      have h1 : (EvalVar (varAt 1) (ws_varAt (d := d + 2) (k := 1) (by omega)) A env2).val = vnNat.{0} c.encode :=
        congrArg Subtype.val (ev_v1 A cr dr env)
      have h2 : (EvalVar (varAt 0) (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2).val = vnNat.{0} dd.encode :=
        congrArg Subtype.val (ev_v0 A dr (pushEnv cr env))
      have s1 := (eval_allF_iff_any h2_imp A (pushEnv cr env)).mp (hno cr) dr
      have hnot := (eval_impF_any h2_pre (ws_n hlt_ws) A env2).mp s1
        ((eval_c_any hf1_ws (ws_c hf2_ws hadd_ws) A env2).mpr
          ⟨(eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 1) (by omega)) A env2).mpr ⟨c.encode, h1⟩,
          (eval_c_any hf2_ws hadd_ws A env2).mpr
            ⟨(eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2).mpr ⟨dd.encode, h2⟩,
            (eval_preCNFAddCodeAt_any (le_of_lt hωδ)
              (ws_varAt (d := d + 2) (k := 1) (by omega))
              (ws_varAt (d := d + 2) (k := 0) (by omega))
              (ws_liftBy (n := 2) hb) A env2 h1 h2).mpr
              (by rw [ev_l2 hb A cr dr env, hbv, hβeq]; rfl)⟩⟩)
      exact (eval_n_any hlt_ws A env2).mp hnot
        ((eval_preCNFLtAt_any hδlim hωδ
          (ws_liftBy (n := 2) ha) (ws_varAt (d := d + 2) (k := 1) (by omega)) A env2
          (by rw [ev_l2 ha A cr dr env, hav]) h1).mpr (by rw [preCNFOfNat_encode, preCNFOfNat_encode]; exact hlt))
    · intro hno cr
      rw [show Eval rankMem (allN 1 _) (allF_wellScoped h2_imp) A (pushEnv cr env) ↔
          ∀ dr, Eval rankMem _ h2_imp A (pushEnv dr (pushEnv cr env))
        from eval_allF_iff_any h2_imp A (pushEnv cr env)]; intro dr
      let env2 := pushEnv dr (pushEnv cr env)
      rw [eval_impF_any h2_pre (ws_n hlt_ws) A env2]; intro hp
      rw [eval_c_any hf1_ws (ws_c hf2_ws hadd_ws) A env2] at hp; rcases hp with ⟨hc, hp⟩
      rw [eval_c_any hf2_ws hadd_ws A env2] at hp; rcases hp with ⟨hd, hadd⟩
      rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 1) (by omega)) A env2).mp hc with ⟨cn, hcn⟩
      rcases (eval_isFiniteOrdAt_any (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2).mp hd with ⟨dn, hdn⟩
      have hbeq := (eval_preCNFAddCodeAt_any (le_of_lt hωδ)
        (ws_varAt (d := d + 2) (k := 1) (by omega))
        (ws_varAt (d := d + 2) (k := 0) (by omega))
        (ws_liftBy (n := 2) hb) A env2 hcn hdn).mp hadd
      rw [ev_l2 hb A cr dr env, hbv] at hbeq
      have hbval : β.val = .add (preCNFOfNat cn) (preCNFOfNat dn) := by
        rw [← preCNFOfNat_encode β.val, vnNat_injective hbeq, preCNFOfNat_pair_succ]
      refine (eval_n_any hlt_ws A env2).mpr (fun hlt => ?_)
      have hlt' := (eval_preCNFLtAt_any hδlim hωδ
        (ws_liftBy (n := 2) ha) (ws_varAt (d := d + 2) (k := 1) (by omega)) A env2
        (by rw [ev_l2 ha A cr dr env, hav]) hcn).mp hlt
      rw [preCNFOfNat_encode] at hlt'
      exact hno ⟨preCNFOfNat cn, preCNFOfNat dn, hbval, hlt'⟩
  rw [eval_orF_any h1_ws h2_ws A env, hcase1_iff, hcase2_iff]
  by_cases habs : ∃ c dd : PreCNF, β.val = .add c dd ∧ PreCNF.lt α.val c = true
  · have hres_eq : (omegaPowAdd α β).val = β.val :=
      congrArg Subtype.val (by unfold omegaPowAdd; exact dite_eq_left habs)
    rw [hres_eq]
    constructor
    · rintro (⟨_, hout⟩ | ⟨hno, _⟩)
      · exact hout
      · exact absurd habs hno
    · intro hout
      exact Or.inl ⟨habs, hout⟩
  · have hres_ord : (omegaPowAdd α β).val = PreCNF.add α.val β.val := by
      have hx : omegaPowAdd α β = ⟨PreCNF.add α.val β.val, by
        cases hv : β.val with
        | zero =>
            rw [preCNF_isNF_add_iff]
            exact ⟨α.property, rfl, rfl⟩
        | add c dd =>
            have hb' : (PreCNF.add c dd).IsNF = true := by simpa [hv] using β.property
            rw [preCNF_isNF_add_iff]
            refine ⟨α.property, hb', ?_⟩
            have hlt : ¬ PreCNF.lt α.val c = true := fun hlt => habs ⟨c, dd, hv, hlt⟩
            simp [PreCNF.headLe, PreCNF.le, hlt]⟩ := by
        unfold omegaPowAdd
        exact dite_eq_right habs
      exact congrArg Subtype.val hx
    rw [hres_ord]
    constructor
    · rintro (⟨hyes, _⟩ | ⟨_, hout⟩)
      · exact absurd hyes habs
      · exact hout
    · intro hout
      exact Or.inr ⟨habs, hout⟩

/-! ## Section 6: Unique Order-Isomorphism `isCNFIsoAt`, `isEps0At`, `cnfToOrdAt` -/

/-- Canonical set-theoretic graph of `x.val.encode ↦ x.val.toOrdinal` on `CNFOrd`. -/
noncomputable def cnfIsoGraph : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ x : CNFOrd,
      p = ZFSet.pair (vnNat.{0} x.val.encode) x.val.toOrdinal.toZFSet)
    (ZFSet.vonNeumann (eps0 + ((3 : ℕ) : Ordinal.{0})))

theorem pair_mem_cnfIsoGraph_iff {a b : ZFSet.{0}} :
    ZFSet.pair a b ∈ cnfIsoGraph ↔
      ∃ x : CNFOrd, a = vnNat.{0} x.val.encode ∧ b = x.val.toOrdinal.toZFSet := by
  unfold cnfIsoGraph
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, x, heq⟩
    rcases ZFSet.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact ⟨x, rfl, rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨?_, x, rfl⟩
    rw [ZFSet.mem_vonNeumann]
    apply rank_kpair_lt_of_lt
    · rw [rank_vnNat]
      exact lt_trans (Ordinal.lt_omega0.mpr ⟨x.val.encode, rfl⟩) omega0_lt_eps0
    · rw [Ordinal.rank_toZFSet]
      exact cnf_toOrdinal_lt_eps0 x

theorem cnfIsoGraph_rank_le :
    cnfIsoGraph.rank ≤ eps0 + ((3 : ℕ) : Ordinal.{0}) := by
  rw [ZFSet.rank_le_iff]
  intro p hp
  exact ZFSet.mem_vonNeumann.mp (ZFSet.mem_sep.mp hp).1

theorem cnfIsoGraph_mem_ambient {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (heps : eps0 < δ) : cnfIsoGraph ∈ ZFSet.vonNeumann δ :=
  mem_ambient_of_rank_le_add_nat hδlim heps (c := 3) cnfIsoGraph_rank_le

theorem eps0_toZFSet_mem_ambient {δ : Ordinal.{0}} (heps : eps0 < δ) :
    eps0.toZFSet ∈ ZFSet.vonNeumann δ := by
  rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
  exact heps

/-- Pure-`{∈}` order-isomorphism formula characterizing `(cnfIsoGraph, eps0.toZFSet)` uniquely
(Astra P1-2: normalization, totality/functionality, surjectivity, order-preservation). -/
def isCNFIsoAt (F e : Var) : Formula :=
  .c (isOrdAt e)
    (.c
      (allF (impF (.m (.b .z) (liftVar F))
        (exN 2 (.c (kpairAt (varAt 2) (varAt 1) (varAt 0))
          (.c (isCNFNfAt (varAt 1))
            (.m (varAt 0) (liftBy 3 e)))))))
      (.c
        (allF (impF (isCNFNfAt (.b .z))
          (exN 1 (.c (.m (varAt 0) (liftBy 2 e))
            (.c (graphMapsAt (liftBy 2 F) (varAt 1) (varAt 0))
              (allF (impF (.c (.m (varAt 0) (liftBy 3 e))
                  (graphMapsAt (liftBy 3 F) (varAt 2) (varAt 0)))
                (.c (.n (.m (varAt 1) (varAt 0)))
                  (.n (.m (varAt 0) (varAt 1)))))))))))
        (.c
          (allF (impF (.m (.b .z) (liftVar e))
            (.q (.c (isCNFNfAt (.b .z))
              (graphMapsAt (liftBy 2 F) (.b .z) (.b (.s .z)))))))
          (allN 4 (impF
            (.c (isCNFNfAt (varAt 3))
              (.c (isCNFNfAt (varAt 2))
                (.c (graphMapsAt (liftBy 4 F) (varAt 3) (varAt 1))
                  (.c (graphMapsAt (liftBy 4 F) (varAt 2) (varAt 0))
                    (preCNFLtAt (varAt 3) (varAt 2))))))
            (.m (varAt 1) (varAt 0)))))))

theorem isCNFIsoAt_wellScoped {d : ℕ} {F e : Var}
    (hF : WellScopedVar d F = true) (he : WellScopedVar d e = true) :
    WellScoped d (isCNFIsoAt F e) = true := by
  unfold isCNFIsoAt
  refine ws_c (isOrdAt_wellScoped he) (ws_c ?_ (ws_c ?_ (ws_c ?_ ?_)))
  · apply allF_wellScoped
    refine impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped hF)) ?_
    apply ws_exN
    exact ws_c (kpairAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (isCNFNfAt_wellScoped (ws_varAt (by omega)))
        (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) he)))
  · apply allF_wellScoped
    refine impF_wellScoped (isCNFNfAt_wellScoped (ws_b0 d)) ?_
    apply ws_exN
    refine ws_c (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 2) he))
      (ws_c (graphMapsAt_wellScoped (ws_liftBy (n := 2) hF) (ws_varAt (by omega)) (ws_varAt (by omega))) ?_)
    apply allF_wellScoped
    refine impF_wellScoped
      (ws_c (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) he))
        (graphMapsAt_wellScoped (ws_liftBy (n := 3) hF) (ws_varAt (by omega)) (ws_varAt (by omega)))) ?_
    exact ws_c (ws_n (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))))
      (ws_n (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))))
  · apply allF_wellScoped
    refine impF_wellScoped (ws_m (ws_b0 d) (liftVar_wellScoped he)) ?_
    exact ws_q (ws_c (isCNFNfAt_wellScoped (ws_b0 (d + 1)))
      (graphMapsAt_wellScoped (ws_liftBy (n := 2) hF) (ws_b0 (d + 1)) (ws_b1 d)))
  · apply ws_allN
    refine impF_wellScoped ?_ (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
    exact ws_c (isCNFNfAt_wellScoped (ws_varAt (by omega)))
      (ws_c (isCNFNfAt_wellScoped (ws_varAt (by omega)))
        (ws_c (graphMapsAt_wellScoped (ws_liftBy (n := 4) hF) (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (graphMapsAt_wellScoped (ws_liftBy (n := 4) hF) (ws_varAt (by omega)) (ws_varAt (by omega)))
            (preCNFLtAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega))))))

theorem isCNFIsoAt_len_le {d : ℕ} {F e : Var}
    (hF : WellScopedVar d F = true) (he : WellScopedVar d e = true) :
    (isCNFIsoAt F e).len ≤ 1300000 + 32000 * d := by
  unfold isCNFIsoAt
  simp only [formula_len_c, allF_len, allN_len, exN_len, impF_len, formula_len_m,
    formula_len_n, formula_len_q]
  have h1 := isOrdAt_len_le he
  have hkp := kpairAt_len_le (d := d + 3) (ws_varAt (k := 2) (by omega))
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hnf1 := isCNFNfAt_len_le (d := d + 3) (ws_varAt (k := 1) (by omega))
  have hnf2 := isCNFNfAt_len_le (ws_b0 d)
  have hgm1 := graphMapsAt_len_le (ws_liftBy (n := 2) hF) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have hgm2 := graphMapsAt_len_le (ws_liftBy (n := 3) hF) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have hnf3 := isCNFNfAt_len_le (ws_b0 (d + 1))
  have hgm3 := graphMapsAt_len_le (ws_liftBy (n := 2) hF) (ws_b0 (d + 1)) (ws_b1 d)
  have hnf4 := isCNFNfAt_len_le (d := d + 4) (ws_varAt (k := 3) (by omega))
  have hnf5 := isCNFNfAt_len_le (d := d + 4) (ws_varAt (k := 2) (by omega))
  have hgm4 := graphMapsAt_len_le (ws_liftBy (n := 4) hF) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 1) (by omega))
  have hgm5 := graphMapsAt_len_le (ws_liftBy (n := 4) hF) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have hlt := preCNFLtAt_len_le (d := d + 4) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have eF1 := encodeVar_liftVar_of_ws hF
  have ee1 := encodeVar_liftVar_of_ws he
  have ee2 := encodeVar_liftBy_of_ws 2 he
  have ee3 := encodeVar_liftBy_of_ws 3 he
  have hb0 : (encodeVar (.b .z)).length = 2 := rfl
  have ev0 : (encodeVar (varAt 0)).length = 2 := by rw [← varCost, varCost_varAt]
  have ev1 : (encodeVar (varAt 1)).length = 3 := by rw [← varCost, varCost_varAt]
  omega

theorem eval_isCNFIsoAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (heps : eps0 < δ) {d : ℕ} {F e : Var}
    (hF : WellScopedVar d F = true) (he : WellScopedVar d e = true)
    {h : WellScoped d (isCNFIsoAt F e) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isCNFIsoAt F e) h A env ↔
      (EvalVar e he A env).val = eps0.toZFSet ∧
      (EvalVar F hF A env).val = cnfIsoGraph := by
  have hωδ : Ordinal.omega0 < δ := lt_trans omega0_lt_eps0 heps
  unfold isCNFIsoAt at h ⊢
  have h1_ws := isOrdAt_wellScoped he
  have h2_m := ws_m (ws_b0 d) (liftVar_wellScoped hF)
  have h2_kp := kpairAt_wellScoped (d := d + 3) (ws_varAt (k := 2) (by omega))
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h2_nf := isCNFNfAt_wellScoped (d := d + 3) (ws_varAt (k := 1) (by omega))
  have h2_me := ws_m (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 3) he)
  have h2_body := ws_c h2_kp (ws_c h2_nf h2_me)
  have h2_ws : WellScoped d (allF (impF (.m (.b .z) (liftVar F))
        (exN 2 (.c (kpairAt (varAt 2) (varAt 1) (varAt 0))
          (.c (isCNFNfAt (varAt 1)) (.m (varAt 0) (liftBy 3 e))))))) = true :=
    allF_wellScoped (impF_wellScoped h2_m (ws_q (ws_q h2_body)))
  have h3_nf := isCNFNfAt_wellScoped (ws_b0 d)
  have h3_me1 := ws_m (d := d + 2) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 2) he)
  have h3_gm1 := graphMapsAt_wellScoped (d := d + 2) (ws_liftBy (n := 2) hF)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h3_me2 := ws_m (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 3) he)
  have h3_gm2 := graphMapsAt_wellScoped (d := d + 3) (ws_liftBy (n := 3) hF)
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have h3_n1 := ws_n (ws_m (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega)))
  have h3_n2 := ws_n (ws_m (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega)))
  have h3_u := allF_wellScoped (impF_wellScoped (ws_c h3_me2 h3_gm2) (ws_c h3_n1 h3_n2))
  have h3_body := ws_c h3_me1 (ws_c h3_gm1 h3_u)
  have h3_ws : WellScoped d (allF (impF (isCNFNfAt (.b .z))
        (exN 1 (.c (.m (varAt 0) (liftBy 2 e))
          (.c (graphMapsAt (liftBy 2 F) (varAt 1) (varAt 0))
            (allF (impF (.c (.m (varAt 0) (liftBy 3 e))
                (graphMapsAt (liftBy 3 F) (varAt 2) (varAt 0)))
              (.c (.n (.m (varAt 1) (varAt 0))) (.n (.m (varAt 0) (varAt 1))))))))))) = true :=
    allF_wellScoped (impF_wellScoped h3_nf (ws_q h3_body))
  have h4_me := ws_m (ws_b0 d) (liftVar_wellScoped he)
  have h4_nf := isCNFNfAt_wellScoped (ws_b0 (d + 1))
  have h4_gm := graphMapsAt_wellScoped (ws_liftBy (n := 2) hF) (ws_b0 (d + 1)) (ws_b1 d)
  have h4_ws := allF_wellScoped (impF_wellScoped h4_me (ws_q (ws_c h4_nf h4_gm)))
  have h5_nf1 := isCNFNfAt_wellScoped (d := d + 4) (ws_varAt (k := 3) (by omega))
  have h5_nf2 := isCNFNfAt_wellScoped (d := d + 4) (ws_varAt (k := 2) (by omega))
  have h5_gm1 := graphMapsAt_wellScoped (d := d + 4) (ws_liftBy (n := 4) hF)
    (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 1) (by omega))
  have h5_gm2 := graphMapsAt_wellScoped (d := d + 4) (ws_liftBy (n := 4) hF)
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have h5_lt := preCNFLtAt_wellScoped (d := d + 4) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have h5_pre := ws_c h5_nf1 (ws_c h5_nf2 (ws_c h5_gm1 (ws_c h5_gm2 h5_lt)))
  have h5_m := ws_m (d := d + 4) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h5_imp := impF_wellScoped h5_pre h5_m
  have h5_ws : WellScoped d (allN 4 (impF
        (.c (isCNFNfAt (varAt 3))
          (.c (isCNFNfAt (varAt 2))
            (.c (graphMapsAt (liftBy 4 F) (varAt 3) (varAt 1))
              (.c (graphMapsAt (liftBy 4 F) (varAt 2) (varAt 0))
                (preCNFLtAt (varAt 3) (varAt 2))))))
        (.m (varAt 1) (varAt 0)))) = true :=
    allF_wellScoped (allF_wellScoped (allF_wellScoped (allF_wellScoped h5_imp)))
  rw [eval_c_any h1_ws (ws_c h2_ws (ws_c h3_ws (ws_c h4_ws h5_ws))) A env,
    eval_c_any h2_ws (ws_c h3_ws (ws_c h4_ws h5_ws)) A env,
    eval_c_any h3_ws (ws_c h4_ws h5_ws) A env,
    eval_c_any h4_ws h5_ws A env]
  have h1_iff : Eval rankMem (isOrdAt e) h1_ws A env ↔
      IsOrdSet (EvalVar e he A env).val :=
    eval_isOrdAt_any he A env
  have h2_iff : Eval rankMem (allF (impF (.m (.b .z) (liftVar F))
        (exN 2 (.c (kpairAt (varAt 2) (varAt 1) (varAt 0))
          (.c (isCNFNfAt (varAt 1)) (.m (varAt 0) (liftBy 3 e))))))) h2_ws A env ↔
      ∀ p ∈ (EvalVar F hF A env).val, ∃ (x : CNFOrd) (β : ZFSet.{0}),
        p = ZFSet.pair (vnNat.{0} x.val.encode) β ∧ β ∈ (EvalVar e he A env).val := by
    rw [show Eval rankMem (allF _) h2_ws A env ↔
        ∀ pr, Eval rankMem _ (impF_wellScoped h2_m (ws_q (ws_q h2_body))) A (pushEnv pr env)
      from eval_allF_iff_any (impF_wellScoped h2_m (ws_q (ws_q h2_body))) A env]
    constructor
    · intro hall p hp
      have hpV : p ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar F hF A env).property hp
      let pr : RankModel δ := ⟨p, hpV⟩
      have hq := (eval_impF_any h2_m (ws_q (ws_q h2_body)) A (pushEnv pr env)).mp (hall pr)
        (by change _ ∈ _; rw [evalVar_b0_eq, evalVar_liftVar_eq hF]; exact hp)
      rw [eval_q_any (ws_q h2_body) A (pushEnv pr env)] at hq
      rcases hq with ⟨cr, hq⟩
      rw [eval_q_any h2_body A (pushEnv cr (pushEnv pr env))] at hq
      rcases hq with ⟨βr, hbd⟩
      let env3 := pushEnv βr (pushEnv cr (pushEnv pr env))
      rw [eval_c_any h2_kp (ws_c h2_nf h2_me) A env3] at hbd; rcases hbd with ⟨hkp, hbd⟩
      rw [eval_c_any h2_nf h2_me A env3] at hbd; rcases hbd with ⟨hcnf, hβm⟩
      have hpeq := (eval_kpairAt_any
        (ws_varAt (d := d + 3) (k := 2) (by omega))
        (ws_varAt (d := d + 3) (k := 1) (by omega))
        (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).mp hkp
      rw [ev_v2 A pr cr βr env, ev_v1 A cr βr (pushEnv pr env), ev_v0 A βr (pushEnv cr (pushEnv pr env))] at hpeq
      rcases (eval_isCNFNfAt_any hδlim hωδ (ws_varAt (d := d + 3) (k := 1) (by omega)) A env3).mp hcnf with ⟨x, hxeq⟩
      rw [ev_v1 A cr βr (pushEnv pr env)] at hxeq
      change (EvalVar (varAt 0) (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).val ∈
        (EvalVar (liftBy 3 e) (ws_liftBy (n := 3) he) A env3).val at hβm
      rw [ev_v0 A βr (pushEnv cr (pushEnv pr env)), ev_l3 he A pr cr βr env] at hβm
      exact ⟨x, βr.val, by rw [← hxeq]; exact hpeq, hβm⟩
    · intro hall pr
      rw [eval_impF_any h2_m (ws_q (ws_q h2_body)) A (pushEnv pr env)]; intro hpm
      change _ ∈ _ at hpm; rw [evalVar_b0_eq, evalVar_liftVar_eq hF] at hpm
      rcases hall pr.val hpm with ⟨x, β, hpeq, hβm⟩
      let cr : RankModel δ := ⟨vnNat.{0} x.val.encode,
        vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) x.val.encode⟩
      let βr : RankModel δ := ⟨β,
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar e he A env).property hβm⟩
      let env3 := pushEnv βr (pushEnv cr (pushEnv pr env))
      rw [eval_q_any (ws_q h2_body) A (pushEnv pr env)]
      refine ⟨cr, (eval_q_any h2_body A (pushEnv cr (pushEnv pr env))).mpr ⟨βr, ?_⟩⟩
      exact (eval_c_any h2_kp (ws_c h2_nf h2_me) A env3).mpr ⟨
        (eval_kpairAt_any
          (ws_varAt (d := d + 3) (k := 2) (by omega))
          (ws_varAt (d := d + 3) (k := 1) (by omega))
          (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).mpr (by
          rw [ev_v2 A pr cr βr env, ev_v1 A cr βr (pushEnv pr env), ev_v0 A βr (pushEnv cr (pushEnv pr env))]
          exact hpeq),
        (eval_c_any h2_nf h2_me A env3).mpr ⟨
          (eval_isCNFNfAt_any hδlim hωδ (ws_varAt (d := d + 3) (k := 1) (by omega)) A env3).mpr
            ⟨x, by rw [ev_v1 A cr βr (pushEnv pr env)]⟩,
          by change (EvalVar (varAt 0) (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).val ∈
               (EvalVar (liftBy 3 e) (ws_liftBy (n := 3) he) A env3).val
             rw [ev_v0 A βr (pushEnv cr (pushEnv pr env)), ev_l3 he A pr cr βr env]; exact hβm⟩⟩
  have h3_iff : ∀ α : Ordinal.{0}, (EvalVar e he A env).val = α.toZFSet → α < δ →
      (EvalVar F hF A env).val = (EvalVar F hF A env).val →
      (Eval rankMem (allF (impF (isCNFNfAt (.b .z))
        (exN 1 (.c (.m (varAt 0) (liftBy 2 e))
          (.c (graphMapsAt (liftBy 2 F) (varAt 1) (varAt 0))
            (allF (impF (.c (.m (varAt 0) (liftBy 3 e))
                (graphMapsAt (liftBy 3 F) (varAt 2) (varAt 0)))
              (.c (.n (.m (varAt 1) (varAt 0))) (.n (.m (varAt 0) (varAt 1))))))))))) h3_ws A env ↔
      ∀ x : CNFOrd, ∃ β < α,
        GraphMaps (EvalVar F hF A env).val (vnNat.{0} x.val.encode) β.toZFSet ∧
        ∀ β' < α, GraphMaps (EvalVar F hF A env).val (vnNat.{0} x.val.encode) β'.toZFSet → β' = β) := by
    intro α hαeq hαδ _
    rw [show Eval rankMem (allF _) h3_ws A env ↔
        ∀ cr, Eval rankMem _ (impF_wellScoped h3_nf (ws_q h3_body)) A (pushEnv cr env)
      from eval_allF_iff_any (impF_wellScoped h3_nf (ws_q h3_body)) A env]
    constructor
    · intro hall x
      let cr : RankModel δ := ⟨vnNat.{0} x.val.encode,
        vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) x.val.encode⟩
      have hq := (eval_impF_any h3_nf (ws_q h3_body) A (pushEnv cr env)).mp (hall cr)
        ((eval_isCNFNfAt_any hδlim hωδ (ws_b0 d) A (pushEnv cr env)).mpr ⟨x, by rw [evalVar_b0_eq]⟩)
      rw [eval_q_any h3_body A (pushEnv cr env)] at hq
      rcases hq with ⟨βr, hbd⟩
      let env2 := pushEnv βr (pushEnv cr env)
      rw [eval_c_any h3_me1 (ws_c h3_gm1 h3_u) A env2] at hbd; rcases hbd with ⟨hβm, hbd⟩
      rw [eval_c_any h3_gm1 h3_u A env2] at hbd; rcases hbd with ⟨hβmap, huniq⟩
      change _ ∈ _ at hβm; rw [ev_v0 A βr (pushEnv cr env), ev_l2 he A cr βr env, hαeq] at hβm
      rcases Ordinal.mem_toZFSet_iff.mp hβm with ⟨β, hβα, hβeq⟩
      rw [eval_graphMapsAt_rankMem_iff_any
        (ws_liftBy (n := 2) hF) (ws_varAt (d := d + 2) (k := 1) (by omega))
        (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2, ev_l2 hF A cr βr env,
        ev_v1 A cr βr env, ev_v0 A βr (pushEnv cr env), ← hβeq] at hβmap
      refine ⟨β, hβα, hβmap, ?_⟩
      intro β' hβ'α hβ'map
      have hV' : β'.toZFSet ∈ ZFSet.vonNeumann δ := by
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact lt_trans hβ'α hαδ
      let β'r : RankModel δ := ⟨β'.toZFSet, hV'⟩
      let env3 := pushEnv β'r env2
      have hu := (eval_allF_iff_any (impF_wellScoped (ws_c h3_me2 h3_gm2) (ws_c h3_n1 h3_n2)) A env2).mp huniq β'r
      have hnn := (eval_impF_any (ws_c h3_me2 h3_gm2) (ws_c h3_n1 h3_n2) A env3).mp hu
        ((eval_c_any h3_me2 h3_gm2 A env3).mpr ⟨
          by change (EvalVar (varAt 0) (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).val ∈
               (EvalVar (liftBy 3 e) (ws_liftBy (n := 3) he) A env3).val
             rw [ev_v0 A β'r env2, ev_l3 he A cr βr β'r env, hαeq]
             exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ'α,
          (eval_graphMapsAt_rankMem_iff_any
            (ws_liftBy (n := 3) hF) (ws_varAt (d := d + 3) (k := 2) (by omega))
            (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).mpr (by
            rw [ev_l3 hF A cr βr β'r env, ev_v2 A cr βr β'r env, ev_v0 A β'r env2]; exact hβ'map)⟩)
      rw [eval_c_any h3_n1 h3_n2 A env3] at hnn; rcases hnn with ⟨hn1, hn2⟩
      rw [eval_n_any (ws_m (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))) A env3] at hn1
      rw [eval_n_any (ws_m (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega))) A env3] at hn2
      change ¬ _ ∈ _ at hn1 hn2
      rw [ev_v1 A βr β'r (pushEnv cr env), ev_v0 A β'r env2, ← hβeq] at hn1 hn2
      exact toZFSet_eq_of_not_mem hn2 hn1
    · intro hall cr
      rw [eval_impF_any h3_nf (ws_q h3_body) A (pushEnv cr env)]; intro hcnf
      rcases (eval_isCNFNfAt_any hδlim hωδ (ws_b0 d) A (pushEnv cr env)).mp hcnf with ⟨x, hxeq⟩
      rw [evalVar_b0_eq] at hxeq
      rcases hall x with ⟨β, hβα, hβmap, hβu⟩
      let βr : RankModel δ := ⟨β.toZFSet, by
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact lt_trans hβα hαδ⟩
      let env2 := pushEnv βr (pushEnv cr env)
      rw [eval_q_any h3_body A (pushEnv cr env)]
      refine ⟨βr, (eval_c_any h3_me1 (ws_c h3_gm1 h3_u) A env2).mpr ⟨
        by change (EvalVar (varAt 0) (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2).val ∈
             (EvalVar (liftBy 2 e) (ws_liftBy (n := 2) he) A env2).val
           rw [ev_v0 A βr (pushEnv cr env), ev_l2 he A cr βr env, hαeq]
           exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα,
        (eval_c_any h3_gm1 h3_u A env2).mpr ⟨
          (eval_graphMapsAt_rankMem_iff_any
            (ws_liftBy (n := 2) hF) (ws_varAt (d := d + 2) (k := 1) (by omega))
            (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2).mpr (by
            rw [ev_l2 hF A cr βr env, ev_v1 A cr βr env, ev_v0 A βr (pushEnv cr env), hxeq]; exact hβmap),
          (eval_allF_iff_any (impF_wellScoped (ws_c h3_me2 h3_gm2) (ws_c h3_n1 h3_n2)) A env2).mpr (fun β'r => by
            let env3 := pushEnv β'r env2
            rw [eval_impF_any (ws_c h3_me2 h3_gm2) (ws_c h3_n1 h3_n2) A env3]; intro hp
            rw [eval_c_any h3_me2 h3_gm2 A env3] at hp; rcases hp with ⟨hβ'm, hβ'map⟩
            change _ ∈ _ at hβ'm; rw [ev_v0 A β'r env2, ev_l3 he A cr βr β'r env, hαeq] at hβ'm
            rcases Ordinal.mem_toZFSet_iff.mp hβ'm with ⟨β', hβ'α, hβ'eq⟩
            rw [eval_graphMapsAt_rankMem_iff_any
              (ws_liftBy (n := 3) hF) (ws_varAt (d := d + 3) (k := 2) (by omega))
              (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3,
              ev_l3 hF A cr βr β'r env, ev_v2 A cr βr β'r env, ev_v0 A β'r env2, hxeq, ← hβ'eq] at hβ'map
            have hbeq := hβu β' hβ'α hβ'map
            rw [eval_c_any h3_n1 h3_n2 A env3]
            exact ⟨(eval_n_any (ws_m (d := d + 3) (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))) A env3).mpr (by
                change ¬ _ ∈ _; rw [ev_v1 A βr β'r (pushEnv cr env), ev_v0 A β'r env2, ← hβ'eq, hbeq]
                exact fun hm => lt_irrefl _ (Ordinal.toZFSet_mem_toZFSet_iff.mp hm)),
              (eval_n_any (ws_m (d := d + 3) (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega))) A env3).mpr (by
                change ¬ _ ∈ _; rw [ev_v1 A βr β'r (pushEnv cr env), ev_v0 A β'r env2, ← hβ'eq, hbeq]
                exact fun hm => lt_irrefl _ (Ordinal.toZFSet_mem_toZFSet_iff.mp hm))⟩)⟩⟩⟩
  have h4_iff : ∀ α : Ordinal.{0}, (EvalVar e he A env).val = α.toZFSet → α < δ →
      (Eval rankMem (allF (impF (.m (.b .z) (liftVar e))
        (.q (.c (isCNFNfAt (.b .z))
          (graphMapsAt (liftBy 2 F) (.b .z) (.b (.s .z))))))) h4_ws A env ↔
      ∀ β < α, ∃ x : CNFOrd,
        GraphMaps (EvalVar F hF A env).val (vnNat.{0} x.val.encode) β.toZFSet) := by
    intro α hαeq hαδ
    rw [eval_allF_iff_any (impF_wellScoped h4_me (ws_q (ws_c h4_nf h4_gm))) A env]
    constructor
    · intro hall β hβα
      let βr : RankModel δ := ⟨β.toZFSet, by
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact lt_trans hβα hαδ⟩
      have hq := (eval_impF_any h4_me (ws_q (ws_c h4_nf h4_gm)) A (pushEnv βr env)).mp (hall βr)
        (by change _ ∈ _; rw [evalVar_b0_eq, evalVar_liftVar_eq he, hαeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβα)
      rw [eval_q_any (ws_c h4_nf h4_gm) A (pushEnv βr env)] at hq
      rcases hq with ⟨cr, hbd⟩
      rw [eval_c_any h4_nf h4_gm A (pushEnv cr (pushEnv βr env))] at hbd
      rcases hbd with ⟨hcnf, hcmap⟩
      rcases (eval_isCNFNfAt_any hδlim hωδ (ws_b0 (d + 1)) A (pushEnv cr (pushEnv βr env))).mp hcnf with ⟨x, hxeq⟩
      rw [evalVar_b0_eq] at hxeq
      rw [eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hF) (ws_b0 (d + 1)) (ws_b1 d)
        A (pushEnv cr (pushEnv βr env)),
        ev_l2 hF A βr cr env, evalVar_b0_eq, evalVar_b1_eq, hxeq] at hcmap
      exact ⟨x, hcmap⟩
    · intro hall βr
      rw [eval_impF_any h4_me (ws_q (ws_c h4_nf h4_gm)) A (pushEnv βr env)]; intro hβm
      change _ ∈ _ at hβm; rw [evalVar_b0_eq, evalVar_liftVar_eq he, hαeq] at hβm
      rcases Ordinal.mem_toZFSet_iff.mp hβm with ⟨β, hβα, hβeq⟩
      rcases hall β hβα with ⟨x, hcmap⟩
      let cr : RankModel δ := ⟨vnNat.{0} x.val.encode,
        vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) x.val.encode⟩
      rw [eval_q_any (ws_c h4_nf h4_gm) A (pushEnv βr env)]
      refine ⟨cr, (eval_c_any h4_nf h4_gm A (pushEnv cr (pushEnv βr env))).mpr ⟨
        (eval_isCNFNfAt_any hδlim hωδ (ws_b0 (d + 1)) A (pushEnv cr (pushEnv βr env))).mpr
          ⟨x, by rw [evalVar_b0_eq]⟩,
        (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hF) (ws_b0 (d + 1)) (ws_b1 d)
          A (pushEnv cr (pushEnv βr env))).mpr (by
          rw [ev_l2 hF A βr cr env, evalVar_b0_eq, evalVar_b1_eq, ← hβeq]; exact hcmap)⟩⟩
  have h5_iff : Eval rankMem (allN 4 (impF
        (.c (isCNFNfAt (varAt 3))
          (.c (isCNFNfAt (varAt 2))
            (.c (graphMapsAt (liftBy 4 F) (varAt 3) (varAt 1))
              (.c (graphMapsAt (liftBy 4 F) (varAt 2) (varAt 0))
                (preCNFLtAt (varAt 3) (varAt 2))))))
        (.m (varAt 1) (varAt 0)))) h5_ws A env ↔
      ∀ (x1 x2 : CNFOrd) (β1 β2 : ZFSet.{0}),
        GraphMaps (EvalVar F hF A env).val (vnNat.{0} x1.val.encode) β1 →
        GraphMaps (EvalVar F hF A env).val (vnNat.{0} x2.val.encode) β2 →
        x1 < x2 → β1 ∈ β2 := by
    change Eval rankMem (allF (allF (allF (allF _)))) h5_ws A env ↔ _
    constructor
    · intro hall x1 x2 β1 β2 hm1 hm2 hlt
      have hβ1V : β1 ∈ ZFSet.vonNeumann δ := by
        have hpV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar F hF A env).property (graphMaps_iff_pair_mem.mp hm1)
        have hsV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpV (ZFSet.mem_pair.mpr (Or.inr rfl))
        exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hsV (ZFSet.mem_pair.mpr (Or.inr rfl))
      have hβ2V : β2 ∈ ZFSet.vonNeumann δ := by
        have hpV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem (EvalVar F hF A env).property (graphMaps_iff_pair_mem.mp hm2)
        have hsV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpV (ZFSet.mem_pair.mpr (Or.inr rfl))
        exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hsV (ZFSet.mem_pair.mpr (Or.inr rfl))
      let c1r : RankModel δ := ⟨vnNat.{0} x1.val.encode, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) x1.val.encode⟩
      let c2r : RankModel δ := ⟨vnNat.{0} x2.val.encode, vnNat_mem_vonNeumann_of_omega0_le (le_of_lt hωδ) x2.val.encode⟩
      let β1r : RankModel δ := ⟨β1, hβ1V⟩
      let β2r : RankModel δ := ⟨β2, hβ2V⟩
      let env4 := pushEnv β2r (pushEnv β1r (pushEnv c2r (pushEnv c1r env)))
      have s1 := (eval_allF_iff_any (allF_wellScoped (allF_wellScoped (allF_wellScoped h5_imp))) A env).mp hall c1r
      have s2 := (eval_allF_iff_any (allF_wellScoped (allF_wellScoped h5_imp)) A _).mp s1 c2r
      have s3 := (eval_allF_iff_any (allF_wellScoped h5_imp) A _).mp s2 β1r
      have s4 := (eval_allF_iff_any h5_imp A _).mp s3 β2r
      have e1 : (EvalVar (varAt 3) (ws_varAt (d := d + 4) (k := 3) (by omega)) A env4).val = vnNat.{0} x1.val.encode :=
        congrArg Subtype.val (ev_v3 A c1r c2r β1r β2r env)
      have e2 : (EvalVar (varAt 2) (ws_varAt (d := d + 4) (k := 2) (by omega)) A env4).val = vnNat.{0} x2.val.encode :=
        congrArg Subtype.val (ev_v2 A c2r β1r β2r (pushEnv c1r env))
      have e3 : (EvalVar (varAt 1) (ws_varAt (d := d + 4) (k := 1) (by omega)) A env4).val = β1 :=
        congrArg Subtype.val (ev_v1 A β1r β2r (pushEnv c2r (pushEnv c1r env)))
      have e4 : (EvalVar (varAt 0) (ws_varAt (d := d + 4) (k := 0) (by omega)) A env4).val = β2 :=
        congrArg Subtype.val (ev_v0 A β2r (pushEnv β1r (pushEnv c2r (pushEnv c1r env))))
      have hres := (eval_impF_any h5_pre h5_m A env4).mp s4
        ((eval_c_any h5_nf1 (ws_c h5_nf2 (ws_c h5_gm1 (ws_c h5_gm2 h5_lt))) A env4).mpr
          ⟨(eval_isCNFNfAt_any hδlim hωδ (ws_varAt (d := d + 4) (k := 3) (by omega)) A env4).mpr ⟨x1, e1⟩,
          (eval_c_any h5_nf2 (ws_c h5_gm1 (ws_c h5_gm2 h5_lt)) A env4).mpr
            ⟨(eval_isCNFNfAt_any hδlim hωδ (ws_varAt (d := d + 4) (k := 2) (by omega)) A env4).mpr ⟨x2, e2⟩,
            (eval_c_any h5_gm1 (ws_c h5_gm2 h5_lt) A env4).mpr
              ⟨(eval_graphMapsAt_rankMem_iff_any
                (ws_liftBy (n := 4) hF) (ws_varAt (d := d + 4) (k := 3) (by omega))
                (ws_varAt (d := d + 4) (k := 1) (by omega)) A env4).mpr
                (by rw [ev_l4 hF A c1r c2r β1r β2r env, e1, e3]; exact hm1),
              (eval_c_any h5_gm2 h5_lt A env4).mpr
                ⟨(eval_graphMapsAt_rankMem_iff_any
                  (ws_liftBy (n := 4) hF) (ws_varAt (d := d + 4) (k := 2) (by omega))
                  (ws_varAt (d := d + 4) (k := 0) (by omega)) A env4).mpr
                  (by rw [ev_l4 hF A c1r c2r β1r β2r env, e2, e4]; exact hm2),
                (eval_preCNFLtAt_any hδlim hωδ
                  (ws_varAt (d := d + 4) (k := 3) (by omega))
                  (ws_varAt (d := d + 4) (k := 2) (by omega)) A env4 e1 e2).mpr
                  (by rw [preCNFOfNat_encode, preCNFOfNat_encode]; exact hlt)⟩⟩⟩⟩)
      change _ ∈ _ at hres; rwa [e3, e4] at hres
    · intro hall
      rw [show Eval rankMem (allF (allF (allF (allF (allN 0 _))))) h5_ws A env ↔
          ∀ c1r, Eval rankMem (allF (allF (allF (allN 0 _)))) (allF_wellScoped (allF_wellScoped (allF_wellScoped h5_imp))) A (pushEnv c1r env)
        from eval_allF_iff_any (allF_wellScoped (allF_wellScoped (allF_wellScoped h5_imp))) A env]; intro c1r
      rw [show Eval rankMem (allF (allF (allF (allN 0 _)))) (allF_wellScoped (allF_wellScoped (allF_wellScoped h5_imp))) A (pushEnv c1r env) ↔
          ∀ c2r, Eval rankMem (allF (allF (allN 0 _))) (allF_wellScoped (allF_wellScoped h5_imp)) A (pushEnv c2r (pushEnv c1r env))
        from eval_allF_iff_any (allF_wellScoped (allF_wellScoped h5_imp)) A (pushEnv c1r env)]; intro c2r
      rw [show Eval rankMem (allF (allF (allN 0 _))) (allF_wellScoped (allF_wellScoped h5_imp)) A (pushEnv c2r (pushEnv c1r env)) ↔
          ∀ β1r, Eval rankMem (allF (allN 0 _)) (allF_wellScoped h5_imp) A (pushEnv β1r (pushEnv c2r (pushEnv c1r env)))
        from eval_allF_iff_any (allF_wellScoped h5_imp) A (pushEnv c2r (pushEnv c1r env))]; intro β1r
      rw [show Eval rankMem (allF (allN 0 _)) (allF_wellScoped h5_imp) A (pushEnv β1r (pushEnv c2r (pushEnv c1r env))) ↔
          ∀ β2r, Eval rankMem (allN 0 _) h5_imp A (pushEnv β2r (pushEnv β1r (pushEnv c2r (pushEnv c1r env))))
        from eval_allF_iff_any h5_imp A (pushEnv β1r (pushEnv c2r (pushEnv c1r env)))]; intro β2r
      let env4 := pushEnv β2r (pushEnv β1r (pushEnv c2r (pushEnv c1r env)))
      change Eval rankMem (impF _ _) h5_imp A env4
      rw [eval_impF_any h5_pre h5_m A env4]; intro hp
      rw [eval_c_any h5_nf1 (ws_c h5_nf2 (ws_c h5_gm1 (ws_c h5_gm2 h5_lt))) A env4] at hp; rcases hp with ⟨hc1, hp⟩
      rw [eval_c_any h5_nf2 (ws_c h5_gm1 (ws_c h5_gm2 h5_lt)) A env4] at hp; rcases hp with ⟨hc2, hp⟩
      rw [eval_c_any h5_gm1 (ws_c h5_gm2 h5_lt) A env4] at hp; rcases hp with ⟨hm1, hp⟩
      rw [eval_c_any h5_gm2 h5_lt A env4] at hp; rcases hp with ⟨hm2, hlt⟩
      rcases (eval_isCNFNfAt_any hδlim hωδ (ws_varAt (d := d + 4) (k := 3) (by omega)) A env4).mp hc1 with ⟨x1, hx1⟩
      rcases (eval_isCNFNfAt_any hδlim hωδ (ws_varAt (d := d + 4) (k := 2) (by omega)) A env4).mp hc2 with ⟨x2, hx2⟩
      rw [eval_graphMapsAt_rankMem_iff_any
        (ws_liftBy (n := 4) hF) (ws_varAt (d := d + 4) (k := 3) (by omega))
        (ws_varAt (d := d + 4) (k := 1) (by omega)) A env4, ev_l4 hF A c1r c2r β1r β2r env, hx1] at hm1
      rw [eval_graphMapsAt_rankMem_iff_any
        (ws_liftBy (n := 4) hF) (ws_varAt (d := d + 4) (k := 2) (by omega))
        (ws_varAt (d := d + 4) (k := 0) (by omega)) A env4, ev_l4 hF A c1r c2r β1r β2r env, hx2] at hm2
      have hlt' := (eval_preCNFLtAt_any hδlim hωδ
        (ws_varAt (d := d + 4) (k := 3) (by omega))
        (ws_varAt (d := d + 4) (k := 2) (by omega)) A env4 hx1 hx2).mp hlt
      rw [preCNFOfNat_encode, preCNFOfNat_encode] at hlt'
      change _ ∈ _
      rw [ev_v1 A β1r β2r (pushEnv c2r (pushEnv c1r env)), ev_v0 A β2r (pushEnv β1r (pushEnv c2r (pushEnv c1r env)))]
      exact hall x1 x2 β1r.val β2r.val hm1 hm2 hlt'
  constructor
  · rintro ⟨hord, hdom, htot_raw, hsurj_raw, hmono_raw⟩
    rcases isOrdSet_iff_exists_toZFSet.mp (h1_iff.mp hord) with ⟨α, hαeq⟩
    have hαδ : α < δ := by
      have hm := ZFSet.mem_vonNeumann.mp (EvalVar e he A env).property
      rwa [hαeq, Ordinal.rank_toZFSet] at hm
    have hdom' := h2_iff.mp hdom
    have htot' := (h3_iff α hαeq hαδ rfl).mp htot_raw
    have hsurj' := (h4_iff α hαeq hαδ).mp hsurj_raw
    have hmono' := h5_iff.mp hmono_raw
    let f : CNFOrd → Ordinal.{0} := fun x => (htot' x).choose
    have hf_lt : ∀ x : CNFOrd, f x < α := fun x => (htot' x).choose_spec.1
    have hf_map : ∀ x : CNFOrd, GraphMaps (EvalVar F hF A env).val (vnNat.{0} x.val.encode) (f x).toZFSet :=
      fun x => (htot' x).choose_spec.2.1
    have huniq : ∀ x : CNFOrd, ∀ β < α,
        GraphMaps (EvalVar F hF A env).val (vnNat.{0} x.val.encode) β.toZFSet → β = f x :=
      fun x β hβα hβmap => (htot' x).choose_spec.2.2 β hβα hβmap
    have hsurj : ∀ β < α, ∃ x : CNFOrd, f x = β := by
      intro β hβα
      rcases hsurj' β hβα with ⟨x, hcmap⟩
      exact ⟨x, (huniq x β hβα hcmap).symm⟩
    have hmono : ∀ x y : CNFOrd, x < y → f x < f y :=
      fun x y hxy => Ordinal.toZFSet_mem_toZFSet_iff.mp (hmono' x y _ _ (hf_map x) (hf_map y) hxy)
    have hord_iff : ∀ x y : CNFOrd, x < y ↔ f x < f y := by
      intro x y
      constructor
      · exact hmono x y
      · intro hfy
        rcases cnf_lt_trichotomy x y with h | rfl | h
        · exact h
        · exact absurd hfy (lt_irrefl _)
        · exact absurd (lt_trans hfy (hmono y x h)) (lt_irrefl _)
    have hfx : ∀ x : CNFOrd, f x = x.val.toOrdinal := by
      intro x
      induction x using cnf_wellFounded.induction with
      | h x ih =>
          apply le_antisymm
          · by_contra hnot
            have hlt : x.val.toOrdinal < f x := lt_of_not_ge hnot
            rcases hsurj x.val.toOrdinal (lt_trans hlt (hf_lt x)) with ⟨y, hy⟩
            have hyx : y < x := (hord_iff y x).mpr (by rw [hy]; exact hlt)
            have hord_lt : y.val.toOrdinal < x.val.toOrdinal := (cnf_lt_iff_toOrdinal_lt y x).mp hyx
            rw [← ih y hyx, hy] at hord_lt
            exact lt_irrefl _ hord_lt
          · by_contra hnot
            have hlt : f x < x.val.toOrdinal := lt_of_not_ge hnot
            rcases exists_cnfOrd_of_lt_eps0 (f x) (lt_trans hlt (cnf_toOrdinal_lt_eps0 x)) with ⟨y, hy⟩
            have hyx : y < x := (cnf_lt_iff_toOrdinal_lt y x).mpr (by rw [hy]; exact hlt)
            have hf_lt_xy : f y < f x := hmono y x hyx
            rw [ih y hyx, hy] at hf_lt_xy
            exact lt_irrefl _ hf_lt_xy
    have hαeps : α = eps0 := by
      apply le_antisymm
      · by_contra hnot
        rcases hsurj eps0 (lt_of_not_ge hnot) with ⟨x, hx⟩
        rw [hfx x] at hx
        exact (ne_of_lt (cnf_toOrdinal_lt_eps0 x)) hx
      · by_contra hnot
        rcases exists_cnfOrd_of_lt_eps0 α (lt_of_not_ge hnot) with ⟨x, hx⟩
        have := hf_lt x
        rw [hfx x, hx] at this
        exact lt_irrefl _ this
    refine ⟨by rw [hαeq, hαeps], ?_⟩
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      rcases hdom' p hp with ⟨x, βs, hpeq, hβm⟩
      rw [hαeq] at hβm
      rcases Ordinal.mem_toZFSet_iff.mp hβm with ⟨β, hβα, hβeq⟩
      have hmap : GraphMaps (EvalVar F hF A env).val (vnNat.{0} x.val.encode) β.toZFSet :=
        graphMaps_iff_pair_mem.mpr (by rw [hβeq, ← hpeq]; exact hp)
      have hβval : β = x.val.toOrdinal := (huniq x β hβα hmap).trans (hfx x)
      rw [hpeq, ← hβeq, hβval]
      exact pair_mem_cnfIsoGraph_iff.mpr ⟨x, rfl, rfl⟩
    · intro hp
      rcases (ZFSet.mem_sep.mp hp).2 with ⟨x, rfl⟩
      have hmap := hf_map x
      rw [hfx x] at hmap
      exact graphMaps_iff_pair_mem.mp hmap
  · rintro ⟨heeq, hFeq⟩
    refine ⟨h1_iff.mpr (isOrdSet_iff_exists_toZFSet.mpr ⟨eps0, heeq⟩), ?_, ?_, ?_, ?_⟩
    · apply h2_iff.mpr
      intro p hp
      rw [hFeq] at hp
      rcases (ZFSet.mem_sep.mp hp).2 with ⟨x, hpeq⟩
      exact ⟨x, x.val.toOrdinal.toZFSet, hpeq,
        by rw [heeq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (cnf_toOrdinal_lt_eps0 x)⟩
    · apply (h3_iff eps0 heeq heps rfl).mpr
      intro x
      refine ⟨x.val.toOrdinal, cnf_toOrdinal_lt_eps0 x, ?_, ?_⟩
      · rw [hFeq]; exact graphMaps_iff_pair_mem.mpr (pair_mem_cnfIsoGraph_iff.mpr ⟨x, rfl, rfl⟩)
      · intro β' _ hβ'map
        rw [hFeq] at hβ'map
        rcases pair_mem_cnfIsoGraph_iff.mp (graphMaps_iff_pair_mem.mp hβ'map) with ⟨y, hxy, hyβ⟩
        have hxy_eq : x = y := Subtype.ext (PreCNF.encode_injective (vnNat_injective hxy))
        subst hxy_eq
        rw [← Ordinal.rank_toZFSet β', hyβ, Ordinal.rank_toZFSet]
    · apply (h4_iff eps0 heeq heps).mpr
      intro β hβlt
      rcases exists_cnfOrd_of_lt_eps0 β hβlt with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [hFeq, ← hx]
      exact graphMaps_iff_pair_mem.mpr (pair_mem_cnfIsoGraph_iff.mpr ⟨x, rfl, rfl⟩)
    · apply h5_iff.mpr
      intro x1 x2 β1 β2 hm1 hm2 hlt
      rw [hFeq] at hm1 hm2
      rcases pair_mem_cnfIsoGraph_iff.mp (graphMaps_iff_pair_mem.mp hm1) with ⟨y1, he1, hβ1⟩
      rcases pair_mem_cnfIsoGraph_iff.mp (graphMaps_iff_pair_mem.mp hm2) with ⟨y2, he2, hβ2⟩
      have hx1y : x1 = y1 := Subtype.ext (PreCNF.encode_injective (vnNat_injective he1))
      have hx2y : x2 = y2 := Subtype.ext (PreCNF.encode_injective (vnNat_injective he2))
      subst hx1y; subst hx2y
      rw [hβ1, hβ2]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((cnf_lt_iff_toOrdinal_lt x1 x2).mp hlt)

/-- Pure-`{∈}` definition of `ε₀`: `e = eps0.toZFSet`. -/
def isEps0At (e : Var) : Formula :=
  .q (isCNFIsoAt (.b .z) (liftVar e))

theorem isEps0At_wellScoped {d : ℕ} {e : Var} (he : WellScopedVar d e = true) :
    WellScoped d (isEps0At e) = true :=
  ws_q (isCNFIsoAt_wellScoped (ws_b0 d) (liftVar_wellScoped he))

theorem isEps0At_len_le {d : ℕ} {e : Var} (he : WellScopedVar d e = true) :
    (isEps0At e).len ≤ 1340000 + 32000 * d := by
  unfold isEps0At
  rw [formula_len_q]
  have h1 := isCNFIsoAt_len_le (ws_b0 d) (liftVar_wellScoped he)
  omega

theorem eval_isEps0At_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (heps : eps0 < δ) {d : ℕ} {e : Var} (he : WellScopedVar d e = true)
    {h : WellScoped d (isEps0At e) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isEps0At e) h A env ↔ (EvalVar e he A env).val = eps0.toZFSet := by
  unfold isEps0At at h ⊢
  constructor
  · rintro ⟨Fr, hiso⟩
    have hres := (eval_isCNFIsoAt_any hδlim heps (ws_b0 d) (liftVar_wellScoped he)
      A (pushEnv Fr env)).mp hiso
    rw [evalVar_liftVar_eq he] at hres
    exact hres.1
  · intro heeq
    let Fr : RankModel δ := ⟨cnfIsoGraph, cnfIsoGraph_mem_ambient hδlim heps⟩
    exact ⟨Fr, (eval_isCNFIsoAt_any hδlim heps (ws_b0 d) (liftVar_wellScoped he)
      A (pushEnv Fr env)).mpr ⟨by rw [evalVar_liftVar_eq he]; exact heeq, by rw [evalVar_b0_eq]⟩⟩

/-- Pure-`{∈}` decoding relation `c = vnNat x.val.encode ∧ β = x.val.toOrdinal.toZFSet`. -/
def cnfToOrdAt (c β : Var) : Formula :=
  .q (.q (.c (isCNFIsoAt (.b (.s .z)) (.b .z))
    (graphMapsAt (.b (.s .z)) (liftBy 2 c) (liftBy 2 β))))

theorem cnfToOrdAt_wellScoped {d : ℕ} {c β : Var}
    (hc : WellScopedVar d c = true) (hβ : WellScopedVar d β = true) :
    WellScoped d (cnfToOrdAt c β) = true :=
  ws_q (ws_q (ws_c
    (isCNFIsoAt_wellScoped (ws_b1 d) (ws_b0 (d + 1)))
    (graphMapsAt_wellScoped (ws_b1 d) (ws_liftBy (n := 2) hc) (ws_liftBy (n := 2) hβ))))

theorem cnfToOrdAt_len_le {d : ℕ} {c β : Var}
    (hc : WellScopedVar d c = true) (hβ : WellScopedVar d β = true) :
    (cnfToOrdAt c β).len ≤ 1370000 + 32100 * d := by
  unfold cnfToOrdAt
  simp only [formula_len_q, formula_len_c]
  have h1 := isCNFIsoAt_len_le (ws_b1 d) (ws_b0 (d + 1))
  have h2 := graphMapsAt_len_le (ws_b1 d) (ws_liftBy (n := 2) hc) (ws_liftBy (n := 2) hβ)
  omega

theorem eval_cnfToOrdAt_any {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ)
    (heps : eps0 < δ) {d : ℕ} {c β : Var}
    (hc : WellScopedVar d c = true) (hβ : WellScopedVar d β = true)
    {h : WellScoped d (cnfToOrdAt c β) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (cnfToOrdAt c β) h A env ↔
      ∃ x : CNFOrd, (EvalVar c hc A env).val = vnNat.{0} x.val.encode ∧
        (EvalVar β hβ A env).val = x.val.toOrdinal.toZFSet := by
  unfold cnfToOrdAt at h ⊢
  have hF_ws := isCNFIsoAt_wellScoped (ws_b1 d) (ws_b0 (d + 1))
  have hG_ws := graphMapsAt_wellScoped (ws_b1 d) (ws_liftBy (n := 2) hc) (ws_liftBy (n := 2) hβ)
  rw [eval_q_any (ws_q (ws_c hF_ws hG_ws)) A env]
  constructor
  · rintro ⟨Fr, h1⟩
    rw [eval_q_any (ws_c hF_ws hG_ws) A (pushEnv Fr env)] at h1
    rcases h1 with ⟨er, h2⟩
    rw [eval_c_any hF_ws hG_ws A (pushEnv er (pushEnv Fr env))] at h2
    rcases h2 with ⟨hiso, hmap⟩
    rcases (eval_isCNFIsoAt_any hδlim heps (ws_b1 d) (ws_b0 (d + 1))
      (h := hF_ws) A (pushEnv er (pushEnv Fr env))).mp hiso with ⟨_, hFeq⟩
    rw [evalVar_b1_eq] at hFeq
    have hmap' := (eval_graphMapsAt_rankMem_iff_any (ws_b1 d) (ws_liftBy (n := 2) hc) (ws_liftBy (n := 2) hβ)
      (h := hG_ws) A (pushEnv er (pushEnv Fr env))).mp hmap
    rw [evalVar_b1_eq, ev_l2 hc, ev_l2 hβ, hFeq] at hmap'
    exact pair_mem_cnfIsoGraph_iff.mp (graphMaps_iff_pair_mem.mp hmap')
  · rintro ⟨x, hceq, hβeq⟩
    let Fr : RankModel δ := ⟨cnfIsoGraph, cnfIsoGraph_mem_ambient hδlim heps⟩
    let er : RankModel δ := ⟨eps0.toZFSet, eps0_toZFSet_mem_ambient heps⟩
    refine ⟨Fr, ?_⟩
    rw [eval_q_any (ws_c hF_ws hG_ws) A (pushEnv Fr env)]
    refine ⟨er, ?_⟩
    rw [eval_c_any hF_ws hG_ws A (pushEnv er (pushEnv Fr env))]
    refine ⟨?_, ?_⟩
    · exact (eval_isCNFIsoAt_any hδlim heps (ws_b1 d) (ws_b0 (d + 1))
        (h := hF_ws) A (pushEnv er (pushEnv Fr env))).mpr ⟨by rw [evalVar_b0_eq], by rw [evalVar_b1_eq]⟩
    · exact (eval_graphMapsAt_rankMem_iff_any (ws_b1 d) (ws_liftBy (n := 2) hc) (ws_liftBy (n := 2) hβ)
        (h := hG_ws) A (pushEnv er (pushEnv Fr env))).mpr (by
          rw [evalVar_b1_eq, ev_l2 hc, ev_l2 hβ, hceq, hβeq]
          exact graphMaps_iff_pair_mem.mpr (pair_mem_cnfIsoGraph_iff.mpr ⟨x, rfl, rfl⟩))

end Kether.Garden
