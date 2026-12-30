/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.Grothendieck
public import Kether.Comparison.Garden.CNFOrderAt

/-!
# Pure-`{∈}` Representation of the `ε₀` Inaccessible Tower and Garden Layers (M3A)

Certifies the pure-`{∈}` (equality-free, `iffF`-free) definitions of the `ε₀`
tower of initial strongly inaccessible cardinals `λ_γ = inaccOrd h γ` (`γ ≤ ε₀`),
the ambient cardinal `K = λ_{ε₀} = kappaEps0 h`, the Garden layer universes
`A_γ = gardenU h γ`, the total local universe operator graphs `gardenUFnGraph h γ`,
and the ambient Garden model `(gardenAmbientU h, gardenUFnGraph h eps0)`.

Key insight: since `γ ≤ eps0` is countable, the supremum of `inaccOrd h β` over
`β < γ` has cofinality at most `ℵ₀` and is therefore never inaccessible.  Hence
for every `γ ≤ eps0` (zero, successor, or limit), `inaccOrd h γ` is uniquely
characterized by a single uniform clause: the least initial strongly inaccessible
cardinal strictly above `inaccOrd h β` for all `β < γ`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

namespace Kether.Garden

open Ordinal Kether

universe u

/-! ## Local O(1) Evaluation & Variable-Lookup Combinators -/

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

/-! ## Local Ordinal & Tower Helpers -/

private theorem inaccOrd_zero_loc (h : ∃ κ : Ordinal.{0}, TI κ) :
    inaccOrd h 0 = leastInaccAbove h 0 := by
  unfold inaccOrd
  exact Ordinal.limitRecOn_zero _ _ _

private theorem inaccOrd_add_one_loc (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0}) :
    inaccOrd h (α + 1) = leastInaccAbove h (inaccOrd h α) := by
  unfold inaccOrd
  rw [Ordinal.limitRecOn_add_one]

private theorem inaccOrd_limit_loc (h : ∃ κ : Ordinal.{0}, TI κ) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    inaccOrd h lam = leastInaccAbove h (⨆ β : Set.Iio lam, inaccOrd h β.val) := by
  unfold inaccOrd
  rw [Ordinal.limitRecOn_limit lam _ _ _ hlam]

private theorem leastInaccAbove_le_of_inacc (h : ∃ κ : Ordinal.{0}, TI κ)
    {β μ : Ordinal.{0}} (hβμ : β < μ) (hμlt : μ < leastTI h)
    (hcard : μ.card.IsInaccessible) (hord : μ.card.ord = μ) :
    leastInaccAbove h β ≤ μ := by
  unfold leastInaccAbove
  rw [dite_eq_left (lt_trans hβμ hμlt)]
  exact not_lt.mp (WellFounded.not_lt_min Ordinal.lt_wf
    {α : Ordinal.{0} | β < α ∧ α < leastTI h ∧ α.card.IsInaccessible ∧ α.card.ord = α}
    ⟨hβμ, hμlt, hcard, hord⟩)

private theorem omegaTower_pos_loc (n : ℕ) : 0 < omegaTower n := by
  induction n with
  | zero => simp [omegaTower]
  | succ n _ =>
      change 0 < Ordinal.omega0 ^ omegaTower n
      exact Ordinal.opow_pos _ Ordinal.omega0_pos

private theorem eps0_card_le_aleph0_loc : eps0.card ≤ Cardinal.aleph0 := by
  apply Ordinal.card_iSup_le (ι := ℕ) (c := Cardinal.aleph0)
  · rw [Cardinal.mk_nat]
  · intro n
    induction n with
    | zero => simp [omegaTower]
    | succ n ih =>
        have hpos : omegaTower n ≠ 0 := ne_of_gt (omegaTower_pos_loc n)
        change (Ordinal.omega0 ^ omegaTower n).card ≤ Cardinal.aleph0
        rw [Ordinal.card_omega0_opow hpos]
        exact max_le le_rfl ih

private theorem sup_lt_of_card_isInaccessible {γ α : Ordinal.{0}} (hγ : γ ≤ eps0)
    (hcard : α.card.IsInaccessible) (hord : α.card.ord = α)
    {f : Ordinal.{0} → Ordinal.{0}} (hf : ∀ β < γ, f β < α) :
    (⨆ β : Set.Iio γ, f β.val) < α := by
  have : Small.{0, 1} (Set.Iio γ) := inferInstance
  have hcardlt : γ.card < α.card :=
    lt_of_le_of_lt (le_trans (Ordinal.card_le_card hγ) eps0_card_le_aleph0_loc)
      (Cardinal.isInaccessible_def.mp hcard).1
  have hltcof : Cardinal.lift.{0, 1} (Cardinal.mk (Set.Iio γ)) <
      (Ordinal.lift.{1, 0} α).cof := by
    have hcof : α.cof = α.card := by
      have hreg := hcard.isRegular.cof_ord
      rwa [hord] at hreg
    rw [← Ordinal.lift_cof, hcof, Ordinal.cardinalMk_Iio, Cardinal.lift_id']
    exact Cardinal.lift_lt.mpr hcardlt
  exact Ordinal.lift_iSup_lt_of_lt_cof hltcof (fun β => hf β.val β.property)

private theorem ordinal_add_four_le_of_lt_limit {α δ : Ordinal.{0}}
    (hδlim : Order.IsSuccLimit δ) (hαδ : α < δ) : α + 4 ≤ δ := by
  have h1 := hδlim.succ_lt hαδ
  have h2 := hδlim.succ_lt h1
  have h3 := hδlim.succ_lt h2
  have h4 := hδlim.succ_lt h3
  have heq : Order.succ (Order.succ (Order.succ (Order.succ α))) = α + 4 := by
    simp only [Order.succ_eq_add_one, add_assoc]
    have h4eq : (1 : Ordinal.{0}) + (1 + (1 + 1)) = 4 := by
      rw [show (4 : Ordinal.{0}) = ((4 : ℕ) : Ordinal.{0}) from rfl,
        show (4 : ℕ) = 1 + (1 + (1 + 1)) from rfl]
      simp only [Nat.cast_add, Nat.cast_one]
    rw [h4eq]
  apply le_of_lt
  rwa [← heq]

private theorem toZFSet_add_one_eq_insert (α : Ordinal.{0}) :
    (α + 1).toZFSet = insert α.toZFSet α.toZFSet := by
  apply ZFSet.ext
  intro z
  rw [Ordinal.mem_toZFSet_iff, ZFSet.mem_insert_iff, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hβ
    rcases lt_or_eq_of_le hβ with hlt | rfl
    · exact Or.inr ⟨β, hlt, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact ⟨α, lt_add_one α, rfl⟩
    · exact ⟨β, lt_trans hβ (lt_add_one α), rfl⟩

private theorem mem_toZFSet_add_one_iff {α : Ordinal.{0}} {x : ZFSet.{0}} :
    x ∈ (α + 1).toZFSet ↔ ∃ β ≤ α, x = β.toZFSet := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hβ
    exact ⟨β, hβ, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β, ?_, rfl⟩
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff]
    exact hβ

private theorem eps0_add_one_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) :
    eps0 + 1 < leastTI h := by
  have h1 : eps0 < kappaEps0 h := eps0_lt_kappaEps0 h
  have h2 : eps0 + 1 ≤ kappaEps0 h := by
    simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt h1
  exact lt_of_le_of_lt h2 (kappaEps0_lt_leastTI h)

private theorem le_eps0_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) {γ : Ordinal.{0}}
    (hγ : γ ≤ eps0) : γ < leastTI h :=
  lt_of_le_of_lt hγ (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))

private theorem inaccOrd_le_kappaEps0 (h : ∃ κ : Ordinal.{0}, TI κ) {γ : Ordinal.{0}}
    (hγ : γ ≤ eps0) : inaccOrd h γ ≤ kappaEps0 h := by
  rcases lt_or_eq_of_le hγ with hlt | rfl
  · exact le_of_lt (inaccOrd_lt_kappaEps0 h hlt)
  · exact le_of_eq (inaccOrd_eps0_eq_kappaEps0 h)

private theorem isOrdSet_toZFSet_mem_of_rank_lt {α : Ordinal.{0}} {x : ZFSet.{0}}
    (hx : x ∈ α.toZFSet) : ∃ β < α, x = β.toZFSet := by
  rcases Ordinal.mem_toZFSet_iff.mp hx with ⟨β, hβ, rfl⟩
  exact ⟨β, hβ, rfl⟩

private theorem mem_rankModel_of_pair_mem {δ : Ordinal.{0}} {F x y : ZFSet.{0}}
    (hF : F ∈ ZFSet.vonNeumann δ) (hgm : GraphMaps F x y) :
    y ∈ ZFSet.vonNeumann δ := by
  have hpV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hF (graphMaps_iff_pair_mem.mp hgm)
  have hsV := (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hpV (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hsV (ZFSet.mem_pair.mpr (Or.inr rfl))

private theorem eval_isVonNeumannAt_of_limit {α δ : Ordinal.{0}}
    (hδlim : Order.IsSuccLimit δ) (hαδ : α < δ)
    {d : ℕ} {A M : Var} (hA : WellScopedVar d A = true) (hM : WellScopedVar d M = true)
    {h : WellScoped d (isVonNeumannAt A M) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ)
    (hAeq : (EvalVar A hA A0 env).val = α.toZFSet) :
    Eval rankMem (isVonNeumannAt A M) h A0 env ↔
      (EvalVar M hM A0 env).val = ZFSet.vonNeumann α :=
  eval_isVonNeumannAt_any (ordinal_add_four_le_of_lt_limit hδlim hαδ) hA hM A0 env hAeq

private theorem toZFSet_inj_loc {α β : Ordinal.{0}} (h : α.toZFSet = β.toZFSet) : α = β := by
  have := congrArg ZFSet.rank h
  rwa [Ordinal.rank_toZFSet, Ordinal.rank_toZFSet] at this

/-! ## Section 1: Semantic Graphs, Rank Bounds, and Unified Tower Characterization -/

/-- Bridges `gardenUFnAt`'s condition with pure membership in `α.toZFSet`. -/
theorem mem_toZFSet_iff_eq_rank_lt {α : Ordinal.{0}} {x : ZFSet.{0}} :
    x ∈ α.toZFSet ↔ x = x.rank.toZFSet ∧ x.rank < α := by
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨β, hβα, rfl⟩
    rw [Ordinal.rank_toZFSet]
    exact ⟨rfl, hβα⟩
  · rintro ⟨hx, hlt⟩
    exact ⟨x.rank, hlt, hx.symm⟩

/-- Unified single-clause characterization of `inaccOrd h γ` for every `γ ≤ eps0`. -/
theorem inaccOrd_eq_of_least_inacc_above (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ α : Ordinal.{0}} (hγ : γ ≤ eps0)
    (hcard : α.card.IsInaccessible) (hord : α.card.ord = α)
    (habove : ∀ β < γ, inaccOrd h β < α)
    (hmin : ∀ μ < α, μ.card.IsInaccessible → μ.card.ord = μ →
      ∃ β < γ, μ ≤ inaccOrd h β) :
    α = inaccOrd h γ := by
  have hγTI : γ < leastTI h := le_eps0_lt_leastTI h hγ
  have hgTI : inaccOrd h γ < leastTI h := inaccOrd_lt_leastTI_all h γ hγTI
  have hgcard : (inaccOrd h γ).card.IsInaccessible := inaccOrd_card_isInaccessible_all h γ hγTI
  have hgord : (inaccOrd h γ).card.ord = inaccOrd h γ := inaccOrd_card_ord_eq_all h γ hγTI
  apply le_antisymm
  · by_contra hnot
    have hlt : inaccOrd h γ < α := lt_of_not_ge hnot
    rcases hmin (inaccOrd h γ) hlt hgcard hgord with ⟨β, hβγ, hle⟩
    exact not_lt_of_ge hle (inaccOrd_strictMono_all h hβγ hγTI)
  · by_contra hnot
    have hlt : α < inaccOrd h γ := lt_of_not_ge hnot
    have hαTI : α < leastTI h := lt_trans hlt hgTI
    by_cases h0 : γ = 0
    · subst h0
      rw [inaccOrd_zero_loc] at hlt
      have hpos : (0 : Ordinal.{0}) < α :=
        lt_trans Ordinal.omega0_pos (Grothendieck.omega0_lt_of_card_inaccessible hcard)
      exact not_lt_of_ge (leastInaccAbove_le_of_inacc h hpos hαTI hcard hord) hlt
    · by_cases hsucc : ∃ β : Ordinal.{0}, γ = β + 1
      · rcases hsucc with ⟨β, rfl⟩
        rw [inaccOrd_add_one_loc] at hlt
        have hβα : inaccOrd h β < α := habove β (lt_add_one β)
        exact not_lt_of_ge (leastInaccAbove_le_of_inacc h hβα hαTI hcard hord) hlt
      · have hlim : Order.IsSuccLimit γ := by
          refine ⟨fun hmin0 => h0 (le_antisymm (hmin0 zero_le) zero_le), ?_⟩
          intro b hb
          apply hsucc
          refine ⟨b, ?_⟩
          rw [← Order.succ_eq_add_one]
          exact hb.succ_eq.symm
        rw [inaccOrd_limit_loc h hlim] at hlt
        have hsup : (⨆ β : Set.Iio γ, inaccOrd h β.val) < α :=
          sup_lt_of_card_isInaccessible hγ hcard hord (f := inaccOrd h) habove
        exact not_lt_of_ge (leastInaccAbove_le_of_inacc h hsup hαTI hcard hord) hlt

private theorem inaccOrd_min_below (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ μ : Ordinal.{0}} (hγ : γ ≤ eps0) (hμ : μ < inaccOrd h γ)
    (hcard : μ.card.IsInaccessible) (hord : μ.card.ord = μ) :
    ∃ β < γ, μ ≤ inaccOrd h β := by
  have hγTI : γ < leastTI h := le_eps0_lt_leastTI h hγ
  have hμTI : μ < leastTI h := lt_trans hμ (inaccOrd_lt_leastTI_all h γ hγTI)
  by_contra hall
  push Not at hall
  by_cases h0 : γ = 0
  · subst h0
    rw [inaccOrd_zero_loc] at hμ
    have hpos : (0 : Ordinal.{0}) < μ :=
      lt_trans Ordinal.omega0_pos (Grothendieck.omega0_lt_of_card_inaccessible hcard)
    exact not_lt_of_ge (leastInaccAbove_le_of_inacc h hpos hμTI hcard hord) hμ
  · by_cases hsucc : ∃ β : Ordinal.{0}, γ = β + 1
    · rcases hsucc with ⟨β, rfl⟩
      rw [inaccOrd_add_one_loc] at hμ
      exact not_lt_of_ge (leastInaccAbove_le_of_inacc h (hall β (lt_add_one β)) hμTI hcard hord) hμ
    · have hlim : Order.IsSuccLimit γ := by
        refine ⟨fun hmin0 => h0 (le_antisymm (hmin0 zero_le) zero_le), ?_⟩
        intro b hb
        apply hsucc
        refine ⟨b, ?_⟩
        rw [← Order.succ_eq_add_one]
        exact hb.succ_eq.symm
      rw [inaccOrd_limit_loc h hlim] at hμ
      have hsup : (⨆ β : Set.Iio γ, inaccOrd h β.val) < μ :=
        sup_lt_of_card_isInaccessible hγ hcard hord (f := inaccOrd h) hall
      exact not_lt_of_ge (leastInaccAbove_le_of_inacc h hsup hμTI hcard hord) hμ

/-- Canonical set-theoretic graph of `γ ↦ λ_γ = inaccOrd h γ` on `γ ≤ eps0`. -/
noncomputable def inaccTowerGraph (h : ∃ κ : Ordinal.{0}, TI κ) : ZFSet.{0} :=
  graphOfFn (eps0 + 1).toZFSet (kappaEps0 h + 1).toZFSet
    (fun x => (inaccOrd h x.rank).toZFSet)

private theorem inaccTowerGraph_maps_into (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ x ∈ (eps0 + 1).toZFSet, (inaccOrd h x.rank).toZFSet ∈ (kappaEps0 h + 1).toZFSet := by
  intro x hx
  rcases mem_toZFSet_add_one_iff.mp hx with ⟨γ, hγ, rfl⟩
  rw [Ordinal.rank_toZFSet, Ordinal.toZFSet_mem_toZFSet_iff]
  exact lt_of_le_of_lt (inaccOrd_le_kappaEps0 h hγ) (lt_add_one (kappaEps0 h))

theorem isFuncGraph_inaccTowerGraph (h : ∃ κ : Ordinal.{0}, TI κ) :
    IsFuncGraph (inaccTowerGraph h) (eps0 + 1).toZFSet :=
  isFuncGraph_graphOfFn (inaccTowerGraph_maps_into h)

theorem graphMaps_inaccTowerGraph_iff (h : ∃ κ : Ordinal.{0}, TI κ) {x y : ZFSet.{0}} :
    GraphMaps (inaccTowerGraph h) x y ↔
      ∃ γ ≤ eps0, x = γ.toZFSet ∧ y = (inaccOrd h γ).toZFSet := by
  rw [inaccTowerGraph, graphMaps_graphOfFn_iff (inaccTowerGraph_maps_into h)]
  constructor
  · rintro ⟨hx, rfl⟩
    rcases mem_toZFSet_add_one_iff.mp hx with ⟨γ, hγ, rfl⟩
    rw [Ordinal.rank_toZFSet]
    exact ⟨γ, hγ, rfl, rfl⟩
  · rintro ⟨γ, hγ, rfl, rfl⟩
    refine ⟨mem_toZFSet_add_one_iff.mpr ⟨γ, hγ, rfl⟩, ?_⟩
    rw [Ordinal.rank_toZFSet]

theorem inaccTowerGraph_mem_ambient (h : ∃ κ : Ordinal.{0}, TI κ) {δ : Ordinal.{0}}
    (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ) :
    inaccTowerGraph h ∈ ZFSet.vonNeumann δ := by
  have hD : (eps0 + 1).toZFSet.rank ≤ kappaEps0 h + 1 := by
    rw [Ordinal.rank_toZFSet]
    exact add_le_add_left (le_of_lt (eps0_lt_kappaEps0 h)) 1
  have hB : (kappaEps0 h + 1).toZFSet.rank ≤ kappaEps0 h + 1 := by
    rw [Ordinal.rank_toZFSet]
  have hK1δ : kappaEps0 h + 1 < δ := by
    rw [← Order.succ_eq_add_one]
    exact hδlim.succ_lt hKδ
  exact graphOfFn_mem_ambient hδlim hK1δ hD hB _

/-- Canonical set-theoretic graph of the local universe operator `gardenUFnAt h α` on `A_α`. -/
noncomputable def gardenUFnGraph (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0}) : ZFSet.{0} :=
  graphOfFn (gardenU h α) (gardenU h α) (gardenUFnAt h α)

theorem isFuncGraph_gardenUFnGraph (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α ≤ eps0) : IsFuncGraph (gardenUFnGraph h α) (gardenU h α) :=
  isFuncGraph_graphOfFn (fun x _ => gardenUFnAt_mem_gardenU h (le_eps0_lt_leastTI h hα) x)

theorem graphMaps_gardenUFnGraph_iff (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α ≤ eps0) {x y : ZFSet.{0}} :
    GraphMaps (gardenUFnGraph h α) x y ↔ x ∈ gardenU h α ∧ y = gardenUFnAt h α x :=
  graphMaps_graphOfFn_iff (fun z _ => gardenUFnAt_mem_gardenU h (le_eps0_lt_leastTI h hα) z)

theorem gardenUFnGraph_mem_ambient (h : ∃ κ : Ordinal.{0}, TI κ) {α δ : Ordinal.{0}}
    (hα : α ≤ eps0) (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ) :
    gardenUFnGraph h α ∈ ZFSet.vonNeumann δ := by
  have hU : (gardenU h α).rank ≤ kappaEps0 h := by
    rw [gardenU, ZFSet.rank_vonNeumann]
    exact inaccOrd_le_kappaEps0 h hα
  exact graphOfFn_mem_ambient hδlim hKδ hU hU _

/-! ## Section 2: `isInaccTowerGraphAt` -/

/-- Pure-`{∈}` characterization of `inaccTowerGraph h` on domain `e1 = (ε₀ + 1).toZFSet`. -/
def isInaccTowerGraphAt (H e1 : Var) : Formula :=
  .c (funcGraphAt H e1)
    (allF (impF (.m (varAt 0) (liftVar e1))
      (allF (impF (graphMapsAt (liftBy 2 H) (varAt 1) (varAt 0))
        (.c (isInaccCardAt (varAt 0))
          (.c
            (allF (impF (.m (varAt 0) (varAt 2))
              (allF (impF (graphMapsAt (liftBy 4 H) (varAt 1) (varAt 0))
                (.m (varAt 0) (varAt 2))))))
            (allF (impF (.m (varAt 0) (varAt 1))
              (impF (isInaccCardAt (varAt 0))
                (.q (.c (.m (varAt 0) (varAt 3))
                  (.q (.c (graphMapsAt (liftBy 5 H) (varAt 1) (varAt 0))
                    (.n (.m (varAt 0) (varAt 2))))))))))))))))

theorem isInaccTowerGraphAt_wellScoped {d : ℕ} {H e1 : Var}
    (hH : WellScopedVar d H = true) (he1 : WellScopedVar d e1 = true) :
    WellScoped d (isInaccTowerGraphAt H e1) = true := by
  unfold isInaccTowerGraphAt
  refine ws_c (funcGraphAt_wellScoped hH he1) ?_
  apply allF_wellScoped
  refine impF_wellScoped (ws_m (ws_varAt (by omega)) (liftVar_wellScoped he1)) ?_
  apply allF_wellScoped
  refine impF_wellScoped
    (graphMapsAt_wellScoped (ws_liftBy (n := 2) hH) (ws_varAt (by omega)) (ws_varAt (by omega))) ?_
  refine ws_c (isInaccCardAt_wellScoped (ws_varAt (by omega))) (ws_c ?_ ?_)
  · apply allF_wellScoped
    refine impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))) ?_
    apply allF_wellScoped
    exact impF_wellScoped
      (graphMapsAt_wellScoped (ws_liftBy (n := 4) hH) (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_m (ws_varAt (by omega)) (ws_varAt (by omega)))
  · apply allF_wellScoped
    refine impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))) ?_
    refine impF_wellScoped (isInaccCardAt_wellScoped (ws_varAt (by omega))) ?_
    apply ws_q
    refine ws_c (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))) ?_
    apply ws_q
    exact ws_c
      (graphMapsAt_wellScoped (ws_liftBy (n := 5) hH) (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_n (ws_m (ws_varAt (by omega)) (ws_varAt (by omega))))

theorem isInaccTowerGraphAt_len_le {d : ℕ} {H e1 : Var}
    (hH : WellScopedVar d H = true) (he1 : WellScopedVar d e1 = true) :
    (isInaccTowerGraphAt H e1).len ≤ 5600 + 180 * d := by
  unfold isInaccTowerGraphAt
  simp only [formula_len_c, allF_len, impF_len, formula_len_m, formula_len_q, formula_len_n]
  have h1 := funcGraphAt_len_le hH he1
  have h2 := graphMapsAt_len_le (d := d + 2) (ws_liftBy (n := 2) hH)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h3 := isInaccCardAt_len_le (d := d + 2) (ws_varAt (k := 0) (by omega))
  have h4 := graphMapsAt_len_le (d := d + 4) (ws_liftBy (n := 4) hH)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h5 := isInaccCardAt_len_le (d := d + 3) (ws_varAt (k := 0) (by omega))
  have h6 := graphMapsAt_len_le (d := d + 5) (ws_liftBy (n := 5) hH)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have ee1 := encodeVar_liftVar_of_ws he1
  have ev0 : (encodeVar (varAt 0)).length = 2 := by rw [← varCost, varCost_varAt]
  have ev1 : (encodeVar (varAt 1)).length = 3 := by rw [← varCost, varCost_varAt]
  have ev2 : (encodeVar (varAt 2)).length = 4 := by rw [← varCost, varCost_varAt]
  have ev3 : (encodeVar (varAt 3)).length = 5 := by rw [← varCost, varCost_varAt]
  omega

theorem eval_isInaccTowerGraphAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {H e1 : Var}
    (hH : WellScopedVar d H = true) (he1 : WellScopedVar d e1 = true)
    {hws : WellScoped d (isInaccTowerGraphAt H e1) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (he1eq : (EvalVar e1 he1 A env).val = (eps0 + 1).toZFSet) :
    Eval rankMem (isInaccTowerGraphAt H e1) hws A env ↔
      (EvalVar H hH A env).val = inaccTowerGraph h := by
  unfold isInaccTowerGraphAt at hws ⊢
  have hfg_ws := funcGraphAt_wellScoped hH he1
  have hm_ge := ws_m (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped he1)
  have hgm_gl := graphMapsAt_wellScoped (ws_liftBy (n := 2) hH)
    (ws_varAt (d := d + 2) (k := 1) (by omega)) (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hic_l := isInaccCardAt_wellScoped (ws_varAt (d := d + 2) (k := 0) (by omega))
  have hm_bg := ws_m (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 2) (by omega))
  have hgm_bl := graphMapsAt_wellScoped (ws_liftBy (n := 4) hH)
    (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have hm_ll := ws_m (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_varAt (d := d + 4) (k := 2) (by omega))
  have hsub1 := allF_wellScoped (impF_wellScoped hm_bg (allF_wellScoped (impF_wellScoped hgm_bl hm_ll)))
  have hm_ml := ws_m (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
  have hic_m := isInaccCardAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))
  have hm_bg2 := ws_m (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_varAt (d := d + 4) (k := 3) (by omega))
  have hgm_bl2 := graphMapsAt_wellScoped (ws_liftBy (n := 5) hH)
    (ws_varAt (d := d + 5) (k := 1) (by omega)) (ws_varAt (d := d + 5) (k := 0) (by omega))
  have hn_lm := ws_n (ws_m (ws_varAt (d := d + 5) (k := 0) (by omega))
    (ws_varAt (d := d + 5) (k := 2) (by omega)))
  have hsub2 := allF_wellScoped (impF_wellScoped hm_ml (impF_wellScoped hic_m
    (ws_q (ws_c hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm))))))
  have hbody := allF_wellScoped (impF_wellScoped hm_ge
    (allF_wellScoped (impF_wellScoped hgm_gl (ws_c hic_l (ws_c hsub1 hsub2)))))
  rw [eval_c_any hfg_ws hbody A env]
  constructor
  · rintro ⟨hfg, hall⟩
    have hFG : IsFuncGraph (EvalVar H hH A env).val (eps0 + 1).toZFSet := by
      have := (eval_funcGraphAt_rankMem_iff_any hH he1 (h := hfg_ws) A env).mp hfg
      rwa [he1eq] at this
    have hval : ∀ γ : Ordinal.{0}, γ ≤ eps0 → ∀ lam : ZFSet.{0},
        GraphMaps (EvalVar H hH A env).val γ.toZFSet lam →
        lam = (inaccOrd h γ).toZFSet := by
      intro γ
      induction γ using Ordinal.lt_wf.induction with
      | ind γ ih =>
          intro hγ lam hgm
          have hγV : γ.toZFSet ∈ ZFSet.vonNeumann δ := by
            rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
            exact lt_trans (lt_of_le_of_lt hγ (eps0_lt_kappaEps0 h)) hKδ
          have hlamV : lam ∈ ZFSet.vonNeumann δ :=
            mem_rankModel_of_pair_mem (EvalVar H hH A env).property hgm
          let γr : RankModel δ := ⟨γ.toZFSet, hγV⟩
          let lamr : RankModel δ := ⟨lam, hlamV⟩
          let env1 := pushEnv γr env
          let env2 := pushEnv lamr env1
          have s1 := (eval_allF_iff_any (impF_wellScoped hm_ge
            (allF_wellScoped (impF_wellScoped hgm_gl (ws_c hic_l (ws_c hsub1 hsub2))))) A env).mp hall γr
          have s2 := (eval_impF_any hm_ge
            (allF_wellScoped (impF_wellScoped hgm_gl (ws_c hic_l (ws_c hsub1 hsub2)))) A env1).mp s1
            (by
              change γ.toZFSet ∈ (EvalVar (liftVar e1) _ A env1).val
              rw [evalVar_liftVar_eq he1, he1eq]
              exact mem_toZFSet_add_one_iff.mpr ⟨γ, hγ, rfl⟩)
          have s3 := (eval_allF_iff_any (impF_wellScoped hgm_gl (ws_c hic_l (ws_c hsub1 hsub2))) A env1).mp s2 lamr
          have s4 := (eval_impF_any hgm_gl (ws_c hic_l (ws_c hsub1 hsub2)) A env2).mp s3
            ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hH)
              (ws_varAt (d := d + 2) (k := 1) (by omega))
              (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2).mpr (by
                rw [ev_l2 hH A γr lamr env, ev_v1 A γr lamr env, ev_v0 A lamr env1]
                exact hgm))
          rcases (eval_c_any hic_l (ws_c hsub1 hsub2) A env2).mp s4 with ⟨hic, hsubs⟩
          rcases (eval_c_any hsub1 hsub2 A env2).mp hsubs with ⟨hgt, hleast⟩
          rcases (eval_isInaccCardAt_any hδlim (ws_varAt (d := d + 2) (k := 0) (by omega))
            (h := hic_l) A env2).mp hic with ⟨α, hαδ, hαeq, hαcard, hαord⟩
          rw [ev_v0 A lamr env1] at hαeq
          have habove : ∀ β < γ, inaccOrd h β < α := by
            intro β hβγ
            have hβle : β ≤ eps0 := le_trans (le_of_lt hβγ) hγ
            rcases hFG.2 β.toZFSet (mem_toZFSet_add_one_iff.mpr ⟨β, hβle, rfl⟩) with ⟨lam', hgm', _⟩
            have hlam'eq : lam' = (inaccOrd h β).toZFSet := ih β hβγ hβle lam' hgm'
            have hβV : β.toZFSet ∈ ZFSet.vonNeumann δ :=
              (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hγV (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβγ)
            have hlam'V : lam' ∈ ZFSet.vonNeumann δ :=
              mem_rankModel_of_pair_mem (EvalVar H hH A env).property hgm'
            let βr : RankModel δ := ⟨β.toZFSet, hβV⟩
            let lam'r : RankModel δ := ⟨lam', hlam'V⟩
            let env3 := pushEnv βr env2
            let env4 := pushEnv lam'r env3
            have g1 := (eval_allF_iff_any (impF_wellScoped hm_bg
              (allF_wellScoped (impF_wellScoped hgm_bl hm_ll))) A env2).mp hgt βr
            have g2 := (eval_impF_any hm_bg
              (allF_wellScoped (impF_wellScoped hgm_bl hm_ll)) A env3).mp g1
              (by
                change βr.val ∈ (EvalVar (varAt 2) _ A env3).val
                rw [ev_v2 A γr lamr βr env]
                exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβγ)
            have g3 := (eval_allF_iff_any (impF_wellScoped hgm_bl hm_ll) A env3).mp g2 lam'r
            have g4 := (eval_impF_any hgm_bl hm_ll A env4).mp g3
              ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 4) hH)
                (ws_varAt (d := d + 4) (k := 1) (by omega))
                (ws_varAt (d := d + 4) (k := 0) (by omega)) A env4).mpr (by
                  rw [ev_l4 hH A γr lamr βr lam'r env, ev_v1 A βr lam'r env2, ev_v0 A lam'r env3]
                  exact hgm'))
            change lam'r.val ∈ (EvalVar (varAt 2) _ A env4).val at g4
            rw [ev_v2 A lamr βr lam'r env1, hαeq] at g4
            change lam' ∈ α.toZFSet at g4
            rw [hlam'eq] at g4
            exact Ordinal.toZFSet_mem_toZFSet_iff.mp g4
          have hmin : ∀ μ < α, μ.card.IsInaccessible → μ.card.ord = μ →
              ∃ β < γ, μ ≤ inaccOrd h β := by
            intro μ hμα hμcard hμord
            have hμV : μ.toZFSet ∈ ZFSet.vonNeumann δ := by
              rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
              exact lt_trans hμα hαδ
            let μr : RankModel δ := ⟨μ.toZFSet, hμV⟩
            let env3 := pushEnv μr env2
            have m1 := (eval_allF_iff_any (impF_wellScoped hm_ml (impF_wellScoped hic_m
              (ws_q (ws_c hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm)))))) A env2).mp hleast μr
            have m2 := (eval_impF_any hm_ml (impF_wellScoped hic_m
              (ws_q (ws_c hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm))))) A env3).mp m1
              (by
                change μr.val ∈ (EvalVar (varAt 1) _ A env3).val
                rw [ev_v1 A lamr μr env1, hαeq]
                exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hμα)
            have m3 := (eval_impF_any hic_m
              (ws_q (ws_c hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm)))) A env3).mp m2
              ((eval_isInaccCardAt_any hδlim (ws_varAt (d := d + 3) (k := 0) (by omega))
                (h := hic_m) A env3).mpr ⟨μ, lt_trans hμα hαδ, by rw [ev_v0 A μr env2], hμcard, hμord⟩)
            rcases (eval_q_any (ws_c hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm))) A env3).mp m3 with ⟨βr, m4⟩
            rcases (eval_c_any hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm)) A (pushEnv βr env3)).mp m4 with ⟨hβm, m5⟩
            change βr.val ∈ (EvalVar (varAt 3) _ A (pushEnv βr env3)).val at hβm
            rw [ev_v3 A γr lamr μr βr env] at hβm
            rcases isOrdSet_toZFSet_mem_of_rank_lt hβm with ⟨β, hβγ, hβeq⟩
            rcases (eval_q_any (ws_c hgm_bl2 hn_lm) A (pushEnv βr env3)).mp m5 with ⟨lam'r, m6⟩
            rcases (eval_c_any hgm_bl2 hn_lm A (pushEnv lam'r (pushEnv βr env3))).mp m6 with ⟨hgm', hnmem⟩
            have hgm'' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 5) hH)
              (ws_varAt (d := d + 5) (k := 1) (by omega))
              (ws_varAt (d := d + 5) (k := 0) (by omega)) A (pushEnv lam'r (pushEnv βr env3))).mp hgm'
            rw [ev_l5 hH A γr lamr μr βr lam'r env, ev_v1 A βr lam'r env3,
              ev_v0 A lam'r (pushEnv βr env3), hβeq] at hgm''
            have hlam'eq := ih β hβγ (le_trans (le_of_lt hβγ) hγ) lam'r.val hgm''
            have hnmem' := (eval_n_any (ws_m (ws_varAt (d := d + 5) (k := 0) (by omega))
              (ws_varAt (d := d + 5) (k := 2) (by omega))) A (pushEnv lam'r (pushEnv βr env3))).mp hnmem
            change ¬ lam'r.val ∈ (EvalVar (varAt 2) _ A (pushEnv lam'r (pushEnv βr env3))).val at hnmem'
            rw [ev_v2 A μr βr lam'r env2, hlam'eq] at hnmem'
            exact ⟨β, hβγ, le_of_not_gt (fun hlt => hnmem' (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt))⟩
          have hαis := inaccOrd_eq_of_least_inacc_above h hγ hαcard hαord habove hmin
          change lam = α.toZFSet at hαeq
          rw [hαeq, hαis]
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      rcases hFG.1 p hp with ⟨x, y, hx, hkp⟩
      have hpeq : p = ZFSet.pair x y := isKuratowskiPair_iff.mp hkp
      rcases mem_toZFSet_add_one_iff.mp hx with ⟨γ, hγ, rfl⟩
      have hyeq : y = (inaccOrd h γ).toZFSet := hval γ hγ y ⟨p, hp, hkp⟩
      rw [hpeq, hyeq]
      exact graphMaps_iff_pair_mem.mp ((graphMaps_inaccTowerGraph_iff h).mpr ⟨γ, hγ, rfl, rfl⟩)
    · intro hp
      rw [inaccTowerGraph, mem_graphOfFn_iff (inaccTowerGraph_maps_into h)] at hp
      rcases hp with ⟨x, hx, rfl⟩
      rcases mem_toZFSet_add_one_iff.mp hx with ⟨γ, hγ, rfl⟩
      rw [Ordinal.rank_toZFSet]
      rcases hFG.2 γ.toZFSet hx with ⟨y, hgm, _⟩
      have hyeq : y = (inaccOrd h γ).toZFSet := hval γ hγ y hgm
      rw [← hyeq]
      exact graphMaps_iff_pair_mem.mp hgm
  · intro hHeq
    refine ⟨(eval_funcGraphAt_rankMem_iff_any hH he1 (h := hfg_ws) A env).mpr
      (by rw [hHeq, he1eq]; exact isFuncGraph_inaccTowerGraph h), ?_⟩
    rw [eval_allF_iff_any (impF_wellScoped hm_ge
      (allF_wellScoped (impF_wellScoped hgm_gl (ws_c hic_l (ws_c hsub1 hsub2))))) A env]
    intro γr
    let env1 := pushEnv γr env
    rw [eval_impF_any hm_ge
      (allF_wellScoped (impF_wellScoped hgm_gl (ws_c hic_l (ws_c hsub1 hsub2)))) A env1]
    intro hγm
    change γr.val ∈ (EvalVar (liftVar e1) _ A env1).val at hγm
    rw [evalVar_liftVar_eq he1, he1eq] at hγm
    rcases mem_toZFSet_add_one_iff.mp hγm with ⟨γ, hγ, hγeq⟩
    rw [eval_allF_iff_any (impF_wellScoped hgm_gl (ws_c hic_l (ws_c hsub1 hsub2))) A env1]
    intro lamr
    let env2 := pushEnv lamr env1
    rw [eval_impF_any hgm_gl (ws_c hic_l (ws_c hsub1 hsub2)) A env2]
    intro hgm
    have hgm' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 2) hH)
      (ws_varAt (d := d + 2) (k := 1) (by omega))
      (ws_varAt (d := d + 2) (k := 0) (by omega)) A env2).mp hgm
    rw [ev_l2 hH A γr lamr env, ev_v1 A γr lamr env, ev_v0 A lamr env1, hHeq] at hgm'
    rcases (graphMaps_inaccTowerGraph_iff h).mp hgm' with ⟨γ', hγ', hγ'eq, hlameq⟩
    have hgg : γ = γ' := toZFSet_inj_loc (hγeq.symm.trans hγ'eq)
    subst hgg
    have hγTI : γ < leastTI h := le_eps0_lt_leastTI h hγ
    have hgδ : inaccOrd h γ < δ := lt_of_le_of_lt (inaccOrd_le_kappaEps0 h hγ) hKδ
    rw [eval_c_any hic_l (ws_c hsub1 hsub2) A env2]
    refine ⟨(eval_isInaccCardAt_any hδlim (ws_varAt (d := d + 2) (k := 0) (by omega))
      (h := hic_l) A env2).mpr ⟨inaccOrd h γ, hgδ, by rw [ev_v0 A lamr env1, hlameq],
        inaccOrd_card_isInaccessible_all h γ hγTI, inaccOrd_card_ord_eq_all h γ hγTI⟩, ?_⟩
    rw [eval_c_any hsub1 hsub2 A env2]
    refine ⟨?_, ?_⟩
    · rw [eval_allF_iff_any (impF_wellScoped hm_bg
        (allF_wellScoped (impF_wellScoped hgm_bl hm_ll))) A env2]
      intro βr
      let env3 := pushEnv βr env2
      rw [eval_impF_any hm_bg (allF_wellScoped (impF_wellScoped hgm_bl hm_ll)) A env3]
      intro hβm
      change βr.val ∈ (EvalVar (varAt 2) _ A env3).val at hβm
      rw [ev_v2 A γr lamr βr env, hγeq] at hβm
      rcases isOrdSet_toZFSet_mem_of_rank_lt hβm with ⟨β, hβγ, hβeq⟩
      rw [eval_allF_iff_any (impF_wellScoped hgm_bl hm_ll) A env3]
      intro lam'r
      let env4 := pushEnv lam'r env3
      rw [eval_impF_any hgm_bl hm_ll A env4]
      intro hgm2
      have hgm2' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 4) hH)
        (ws_varAt (d := d + 4) (k := 1) (by omega))
        (ws_varAt (d := d + 4) (k := 0) (by omega)) A env4).mp hgm2
      rw [ev_l4 hH A γr lamr βr lam'r env, ev_v1 A βr lam'r env2, ev_v0 A lam'r env3, hHeq] at hgm2'
      rcases (graphMaps_inaccTowerGraph_iff h).mp hgm2' with ⟨β', _, hβ'eq, hlam'eq⟩
      have hbb : β = β' := toZFSet_inj_loc (hβeq.symm.trans hβ'eq)
      subst hbb
      change lam'r.val ∈ (EvalVar (varAt 2) _ A env4).val
      rw [ev_v2 A lamr βr lam'r env1, hlam'eq, hlameq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (inaccOrd_strictMono_all h hβγ hγTI)
    · rw [eval_allF_iff_any (impF_wellScoped hm_ml (impF_wellScoped hic_m
        (ws_q (ws_c hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm)))))) A env2]
      intro μr
      let env3 := pushEnv μr env2
      rw [eval_impF_any hm_ml (impF_wellScoped hic_m
        (ws_q (ws_c hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm))))) A env3]
      intro hμm
      rw [eval_impF_any hic_m (ws_q (ws_c hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm)))) A env3]
      intro hμic
      change μr.val ∈ (EvalVar (varAt 1) _ A env3).val at hμm
      rw [ev_v1 A lamr μr env1, hlameq] at hμm
      rcases (eval_isInaccCardAt_any hδlim (ws_varAt (d := d + 3) (k := 0) (by omega))
        (h := hic_m) A env3).mp hμic with ⟨μ, _, hμeq, hμcard, hμord⟩
      rw [ev_v0 A μr env2] at hμeq
      have hμlt : μ < inaccOrd h γ := by
        rw [hμeq] at hμm
        exact Ordinal.toZFSet_mem_toZFSet_iff.mp hμm
      rcases inaccOrd_min_below h hγ hμlt hμcard hμord with ⟨β, hβγ, hμle⟩
      have hβle : β ≤ eps0 := le_trans (le_of_lt hβγ) hγ
      have hβV : β.toZFSet ∈ ZFSet.vonNeumann δ := by
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact lt_trans (lt_of_le_of_lt hβle (eps0_lt_kappaEps0 h)) hKδ
      have hl'V : (inaccOrd h β).toZFSet ∈ ZFSet.vonNeumann δ := by
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact lt_of_le_of_lt (inaccOrd_le_kappaEps0 h hβle) hKδ
      let βr : RankModel δ := ⟨β.toZFSet, hβV⟩
      let lam'r : RankModel δ := ⟨(inaccOrd h β).toZFSet, hl'V⟩
      rw [eval_q_any (ws_c hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm))) A env3]
      refine ⟨βr, (eval_c_any hm_bg2 (ws_q (ws_c hgm_bl2 hn_lm)) A (pushEnv βr env3)).mpr ⟨?_, ?_⟩⟩
      · change βr.val ∈ (EvalVar (varAt 3) _ A (pushEnv βr env3)).val
        rw [ev_v3 A γr lamr μr βr env, hγeq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβγ
      · rw [eval_q_any (ws_c hgm_bl2 hn_lm) A (pushEnv βr env3)]
        refine ⟨lam'r, (eval_c_any hgm_bl2 hn_lm A (pushEnv lam'r (pushEnv βr env3))).mpr ⟨?_, ?_⟩⟩
        · exact (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 5) hH)
            (ws_varAt (d := d + 5) (k := 1) (by omega))
            (ws_varAt (d := d + 5) (k := 0) (by omega)) A (pushEnv lam'r (pushEnv βr env3))).mpr (by
              rw [ev_l5 hH A γr lamr μr βr lam'r env, ev_v1 A βr lam'r env3,
                ev_v0 A lam'r (pushEnv βr env3), hHeq]
              exact (graphMaps_inaccTowerGraph_iff h).mpr ⟨β, hβle, rfl, rfl⟩)
        · exact (eval_n_any (ws_m (ws_varAt (d := d + 5) (k := 0) (by omega))
            (ws_varAt (d := d + 5) (k := 2) (by omega))) A (pushEnv lam'r (pushEnv βr env3))).mpr (by
              change ¬ lam'r.val ∈ (EvalVar (varAt 2) _ A (pushEnv lam'r (pushEnv βr env3))).val
              rw [ev_v2 A μr βr lam'r env2, hμeq]
              exact fun hm => not_lt_of_ge hμle (Ordinal.toZFSet_mem_toZFSet_iff.mp hm))

/-! ## Section 3: `isKappaEps0At` and `isGardenAmbientUAt` -/

/-- Pure-`{∈}` definition of `K = λ_{ε₀} = (kappaEps0 h).toZFSet`. -/
def isKappaEps0At (K : Var) : Formula :=
  exN 3 (.c (isEps0At (varAt 2))
    (.c (succAt (varAt 2) (varAt 1))
      (.c (isInaccTowerGraphAt (varAt 0) (varAt 1))
        (graphMapsAt (varAt 0) (varAt 2) (liftBy 3 K)))))

theorem isKappaEps0At_wellScoped {d : ℕ} {K : Var} (hK : WellScopedVar d K = true) :
    WellScoped d (isKappaEps0At K) = true := by
  unfold isKappaEps0At
  apply ws_exN
  exact ws_c (isEps0At_wellScoped (ws_varAt (by omega)))
    (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (isInaccTowerGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
        (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)) (ws_liftBy (n := 3) hK))))

theorem isKappaEps0At_len_le {d : ℕ} {K : Var} (hK : WellScopedVar d K = true) :
    (isKappaEps0At K).len ≤ 1450000 + 33000 * d := by
  unfold isKappaEps0At
  rw [exN_len, formula_len_c, formula_len_c, formula_len_c]
  have h1 := isEps0At_len_le (d := d + 3) (ws_varAt (k := 2) (by omega))
  have h2 := succAt_len_le (d := d + 3) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have h3 := isInaccTowerGraphAt_len_le (d := d + 3)
    (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega))
  have h4 := graphMapsAt_len_le (d := d + 3) (ws_varAt (k := 0) (by omega))
    (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hK)
  omega

theorem eval_isKappaEps0At_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {K : Var} (hK : WellScopedVar d K = true)
    {hws : WellScoped d (isKappaEps0At K) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isKappaEps0At K) hws A env ↔
      (EvalVar K hK A env).val = (kappaEps0 h).toZFSet := by
  have hepsδ : eps0 < δ := lt_trans (eps0_lt_kappaEps0 h) hKδ
  unfold isKappaEps0At at hws ⊢
  have h1 := isEps0At_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega))
  have h2 := succAt_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h3 := isInaccTowerGraphAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h4 := graphMapsAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hK)
  dsimp only [exN] at hws ⊢
  rw [eval_q_any (ws_q (ws_q (ws_c h1 (ws_c h2 (ws_c h3 h4))))) A env]
  constructor
  · rintro ⟨er, s1⟩
    rw [eval_q_any (ws_q (ws_c h1 (ws_c h2 (ws_c h3 h4)))) A (pushEnv er env)] at s1
    rcases s1 with ⟨e1r, s2⟩
    rw [eval_q_any (ws_c h1 (ws_c h2 (ws_c h3 h4))) A (pushEnv e1r (pushEnv er env))] at s2
    rcases s2 with ⟨Hr, s3⟩
    let env3 := pushEnv Hr (pushEnv e1r (pushEnv er env))
    rcases (eval_c_any h1 (ws_c h2 (ws_c h3 h4)) A env3).mp s3 with ⟨he, s4⟩
    rcases (eval_c_any h2 (ws_c h3 h4) A env3).mp s4 with ⟨hs, s5⟩
    rcases (eval_c_any h3 h4 A env3).mp s5 with ⟨hT, hgm⟩
    have heeq := (eval_isEps0At_any hδlim hepsδ (ws_varAt (d := d + 3) (k := 2) (by omega))
      (h := h1) A env3).mp he
    rw [ev_v2 A er e1r Hr env] at heeq
    have hs' := (eval_succAt_any (ws_varAt (d := d + 3) (k := 2) (by omega))
      (ws_varAt (d := d + 3) (k := 1) (by omega)) A env3).mp hs
    rw [ev_v2 A er e1r Hr env, ev_v1 A e1r Hr (pushEnv er env), heeq,
      ← toZFSet_add_one_eq_insert] at hs'
    have hHeq := (eval_isInaccTowerGraphAt_any h hδlim hKδ
      (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
      (hws := h3) A env3 (by rw [ev_v1 A e1r Hr (pushEnv er env), hs'])).mp hT
    rw [ev_v0 A Hr (pushEnv e1r (pushEnv er env))] at hHeq
    have hgm' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := d + 3) (k := 0) (by omega))
      (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hK) A env3).mp hgm
    rw [ev_v0 A Hr (pushEnv e1r (pushEnv er env)), ev_v2 A er e1r Hr env,
      ev_l3 hK A er e1r Hr env, hHeq, heeq] at hgm'
    rcases (graphMaps_inaccTowerGraph_iff h).mp hgm' with ⟨γ, _, hγeq, hKeq⟩
    have : γ = eps0 := toZFSet_inj_loc hγeq.symm
    subst this
    rwa [inaccOrd_eps0_eq_kappaEps0] at hKeq
  · intro hKeq
    let er : RankModel δ := ⟨eps0.toZFSet, eps0_toZFSet_mem_ambient hepsδ⟩
    let e1r : RankModel δ := ⟨(eps0 + 1).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      rw [← Order.succ_eq_add_one]
      exact hδlim.succ_lt hepsδ⟩
    let Hr : RankModel δ := ⟨inaccTowerGraph h, inaccTowerGraph_mem_ambient h hδlim hKδ⟩
    let env3 := pushEnv Hr (pushEnv e1r (pushEnv er env))
    refine ⟨er, ?_⟩
    rw [eval_q_any (ws_q (ws_c h1 (ws_c h2 (ws_c h3 h4)))) A (pushEnv er env)]
    refine ⟨e1r, ?_⟩
    rw [eval_q_any (ws_c h1 (ws_c h2 (ws_c h3 h4))) A (pushEnv e1r (pushEnv er env))]
    refine ⟨Hr, (eval_c_any h1 (ws_c h2 (ws_c h3 h4)) A env3).mpr ⟨?_,
      (eval_c_any h2 (ws_c h3 h4) A env3).mpr ⟨?_,
        (eval_c_any h3 h4 A env3).mpr ⟨?_, ?_⟩⟩⟩⟩
    · exact (eval_isEps0At_any hδlim hepsδ (ws_varAt (d := d + 3) (k := 2) (by omega))
        (h := h1) A env3).mpr (by rw [ev_v2 A er e1r Hr env])
    · exact (eval_succAt_any (ws_varAt (d := d + 3) (k := 2) (by omega))
        (ws_varAt (d := d + 3) (k := 1) (by omega)) A env3).mpr (by
          rw [ev_v2 A er e1r Hr env, ev_v1 A e1r Hr (pushEnv er env)]
          exact toZFSet_add_one_eq_insert eps0)
    · exact (eval_isInaccTowerGraphAt_any h hδlim hKδ
        (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
        (hws := h3) A env3 (by rw [ev_v1 A e1r Hr (pushEnv er env)])).mpr
        (by rw [ev_v0 A Hr (pushEnv e1r (pushEnv er env))])
    · exact (eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := d + 3) (k := 0) (by omega))
        (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hK) A env3).mpr (by
          rw [ev_v0 A Hr (pushEnv e1r (pushEnv er env)), ev_v2 A er e1r Hr env,
            ev_l3 hK A er e1r Hr env, hKeq]
          exact (graphMaps_inaccTowerGraph_iff h).mpr
            ⟨eps0, le_rfl, rfl, by rw [inaccOrd_eps0_eq_kappaEps0]⟩)

/-- Pure-`{∈}` definition of the ambient Garden domain `A = V_K = gardenAmbientU h`. -/
def isGardenAmbientUAt (A : Var) : Formula :=
  .q (.c (isKappaEps0At (.b .z)) (isVonNeumannAt (.b .z) (liftVar A)))

theorem isGardenAmbientUAt_wellScoped {d : ℕ} {A : Var} (hA : WellScopedVar d A = true) :
    WellScoped d (isGardenAmbientUAt A) = true :=
  ws_q (ws_c (isKappaEps0At_wellScoped (ws_b0 d))
    (isVonNeumannAt_wellScoped (ws_b0 d) (liftVar_wellScoped hA)))

theorem isGardenAmbientUAt_len_le {d : ℕ} {A : Var} (hA : WellScopedVar d A = true) :
    (isGardenAmbientUAt A).len ≤ 1490000 + 33200 * d := by
  unfold isGardenAmbientUAt
  rw [formula_len_q, formula_len_c]
  have h1 := isKappaEps0At_len_le (ws_b0 d)
  have h2 := isVonNeumannAt_len_le (ws_b0 d) (liftVar_wellScoped hA)
  omega

theorem eval_isGardenAmbientUAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {A : Var} (hA : WellScopedVar d A = true)
    {hws : WellScoped d (isGardenAmbientUAt A) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isGardenAmbientUAt A) hws A0 env ↔
      (EvalVar A hA A0 env).val = gardenAmbientU h := by
  unfold isGardenAmbientUAt at hws ⊢
  have h1 := isKappaEps0At_wellScoped (ws_b0 d)
  have h2 := isVonNeumannAt_wellScoped (ws_b0 d) (liftVar_wellScoped hA)
  rw [eval_q_any (ws_c h1 h2) A0 env]
  constructor
  · rintro ⟨Kr, hc⟩
    rcases (eval_c_any h1 h2 A0 (pushEnv Kr env)).mp hc with ⟨hK, hV⟩
    have hKeq := (eval_isKappaEps0At_any h hδlim hKδ (ws_b0 d) (hws := h1) A0 (pushEnv Kr env)).mp hK
    rw [evalVar_b0_eq] at hKeq
    have hVeq := (eval_isVonNeumannAt_of_limit hδlim hKδ (ws_b0 d) (liftVar_wellScoped hA)
      (h := h2) A0 (pushEnv Kr env) (by rw [evalVar_b0_eq, hKeq])).mp hV
    rwa [evalVar_liftVar_eq hA] at hVeq
  · intro hAeq
    let Kr : RankModel δ := ⟨(kappaEps0 h).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact hKδ⟩
    refine ⟨Kr, (eval_c_any h1 h2 A0 (pushEnv Kr env)).mpr ⟨?_, ?_⟩⟩
    · exact (eval_isKappaEps0At_any h hδlim hKδ (ws_b0 d) (hws := h1) A0 (pushEnv Kr env)).mpr
        (by rw [evalVar_b0_eq])
    · exact (eval_isVonNeumannAt_of_limit hδlim hKδ (ws_b0 d) (liftVar_wellScoped hA)
        (h := h2) A0 (pushEnv Kr env) (by rw [evalVar_b0_eq])).mpr
        (by rw [evalVar_liftVar_eq hA]; exact hAeq)

/-! ## Section 4: `isGardenUAt`, Shared-Tower `isGardenLayerWithTowerAt`, `isGardenUFnAt`, `isGardenAmbientModelAt` -/

/-- Pure-`{∈}` definition of a Garden layer universe `(α, U) = (γ.toZFSet, gardenU h γ)` (`γ ≤ ε₀`). -/
def isGardenUAt (α U : Var) : Formula :=
  exN 4 (.c (isEps0At (varAt 3))
    (.c (succAt (varAt 3) (varAt 2))
      (.c (.m (liftBy 4 α) (varAt 2))
        (.c (isInaccTowerGraphAt (varAt 1) (varAt 2))
          (.c (graphMapsAt (varAt 1) (liftBy 4 α) (varAt 0))
            (isVonNeumannAt (varAt 0) (liftBy 4 U)))))))

theorem isGardenUAt_wellScoped {d : ℕ} {α U : Var}
    (hα : WellScopedVar d α = true) (hU : WellScopedVar d U = true) :
    WellScoped d (isGardenUAt α U) = true := by
  unfold isGardenUAt
  apply ws_exN
  exact ws_c (isEps0At_wellScoped (ws_varAt (by omega)))
    (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (ws_m (ws_liftBy (n := 4) hα) (ws_varAt (by omega)))
        (ws_c (isInaccTowerGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
          (ws_c (graphMapsAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 4) hα) (ws_varAt (by omega)))
            (isVonNeumannAt_wellScoped (ws_varAt (by omega)) (ws_liftBy (n := 4) hU))))))

theorem isGardenUAt_len_le {d : ℕ} {α U : Var}
    (hα : WellScopedVar d α = true) (hU : WellScopedVar d U = true) :
    (isGardenUAt α U).len ≤ 1480000 + 33000 * d := by
  unfold isGardenUAt
  rw [exN_len, formula_len_c, formula_len_c, formula_len_c, formula_len_c, formula_len_c,
    formula_len_m]
  have h1 := isEps0At_len_le (d := d + 4) (ws_varAt (k := 3) (by omega))
  have h2 := succAt_len_le (d := d + 4) (ws_varAt (k := 3) (by omega)) (ws_varAt (k := 2) (by omega))
  have h3 := isInaccTowerGraphAt_len_le (d := d + 4)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 2) (by omega))
  have h4 := graphMapsAt_len_le (d := d + 4) (ws_varAt (k := 1) (by omega))
    (ws_liftBy (n := 4) hα) (ws_varAt (k := 0) (by omega))
  have h5 := isVonNeumannAt_len_le (d := d + 4) (ws_varAt (k := 0) (by omega)) (ws_liftBy (n := 4) hU)
  have eα := encodeVar_liftBy_of_ws 4 hα
  have ev2 : (encodeVar (varAt 2)).length = 4 := by rw [← varCost, varCost_varAt]
  omega

theorem eval_isGardenUAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {α U : Var}
    (hα : WellScopedVar d α = true) (hU : WellScopedVar d U = true)
    {hws : WellScoped d (isGardenUAt α U) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isGardenUAt α U) hws A env ↔
      ∃ γ ≤ eps0, (EvalVar α hα A env).val = γ.toZFSet ∧
        (EvalVar U hU A env).val = gardenU h γ := by
  have hepsδ : eps0 < δ := lt_trans (eps0_lt_kappaEps0 h) hKδ
  unfold isGardenUAt at hws ⊢
  have h1 := isEps0At_wellScoped (ws_varAt (d := d + 4) (k := 3) (by omega))
  have h2 := succAt_wellScoped (ws_varAt (d := d + 4) (k := 3) (by omega))
    (ws_varAt (d := d + 4) (k := 2) (by omega))
  have h3 := ws_m (ws_liftBy (n := 4) hα) (ws_varAt (d := d + 4) (k := 2) (by omega))
  have h4 := isInaccTowerGraphAt_wellScoped (ws_varAt (d := d + 4) (k := 1) (by omega))
    (ws_varAt (d := d + 4) (k := 2) (by omega))
  have h5 := graphMapsAt_wellScoped (ws_varAt (d := d + 4) (k := 1) (by omega))
    (ws_liftBy (n := 4) hα) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have h6 := isVonNeumannAt_wellScoped (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_liftBy (n := 4) hU)
  dsimp only [exN] at hws ⊢
  rw [eval_q_any (ws_q (ws_q (ws_q (ws_c h1 (ws_c h2 (ws_c h3 (ws_c h4 (ws_c h5 h6)))))))) A env]
  constructor
  · rintro ⟨er, s1⟩
    rw [eval_q_any (ws_q (ws_q (ws_c h1 (ws_c h2 (ws_c h3 (ws_c h4 (ws_c h5 h6))))))) A _] at s1
    rcases s1 with ⟨e1r, s2⟩
    rw [eval_q_any (ws_q (ws_c h1 (ws_c h2 (ws_c h3 (ws_c h4 (ws_c h5 h6)))))) A _] at s2
    rcases s2 with ⟨Hr, s3⟩
    rw [eval_q_any (ws_c h1 (ws_c h2 (ws_c h3 (ws_c h4 (ws_c h5 h6))))) A _] at s3
    rcases s3 with ⟨lamr, s4⟩
    let env4 := pushEnv lamr (pushEnv Hr (pushEnv e1r (pushEnv er env)))
    rcases (eval_c_any h1 (ws_c h2 (ws_c h3 (ws_c h4 (ws_c h5 h6)))) A env4).mp s4 with ⟨he, s5⟩
    rcases (eval_c_any h2 (ws_c h3 (ws_c h4 (ws_c h5 h6))) A env4).mp s5 with ⟨hs, s6⟩
    rcases (eval_c_any h3 (ws_c h4 (ws_c h5 h6)) A env4).mp s6 with ⟨hαm, s7⟩
    rcases (eval_c_any h4 (ws_c h5 h6) A env4).mp s7 with ⟨hT, s8⟩
    rcases (eval_c_any h5 h6 A env4).mp s8 with ⟨hgm, hV⟩
    have heeq := (eval_isEps0At_any hδlim hepsδ (ws_varAt (d := d + 4) (k := 3) (by omega))
      (h := h1) A env4).mp he
    rw [ev_v3 A er e1r Hr lamr env] at heeq
    have hs' := (eval_succAt_any (ws_varAt (d := d + 4) (k := 3) (by omega))
      (ws_varAt (d := d + 4) (k := 2) (by omega)) A env4).mp hs
    rw [ev_v3 A er e1r Hr lamr env, ev_v2 A e1r Hr lamr (pushEnv er env), heeq,
      ← toZFSet_add_one_eq_insert] at hs'
    change (EvalVar (liftBy 4 α) _ A env4).val ∈ (EvalVar (varAt 2) _ A env4).val at hαm
    rw [ev_l4 hα A er e1r Hr lamr env, ev_v2 A e1r Hr lamr (pushEnv er env), hs'] at hαm
    rcases mem_toZFSet_add_one_iff.mp hαm with ⟨γ, hγ, hαeq⟩
    have hHeq := (eval_isInaccTowerGraphAt_any h hδlim hKδ
      (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega))
      (hws := h4) A env4 (by rw [ev_v2 A e1r Hr lamr (pushEnv er env), hs'])).mp hT
    rw [ev_v1 A Hr lamr (pushEnv e1r (pushEnv er env))] at hHeq
    have hgm' := (eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := d + 4) (k := 1) (by omega))
      (ws_liftBy (n := 4) hα) (ws_varAt (d := d + 4) (k := 0) (by omega)) A env4).mp hgm
    rw [ev_v1 A Hr lamr (pushEnv e1r (pushEnv er env)), ev_l4 hα A er e1r Hr lamr env,
      ev_v0 A lamr (pushEnv Hr (pushEnv e1r (pushEnv er env))), hHeq, hαeq] at hgm'
    rcases (graphMaps_inaccTowerGraph_iff h).mp hgm' with ⟨γ', _, hγ'eq, hlameq⟩
    have hgg : γ = γ' := toZFSet_inj_loc hγ'eq
    subst hgg
    have hgδ : inaccOrd h γ < δ := lt_of_le_of_lt (inaccOrd_le_kappaEps0 h hγ) hKδ
    have hVeq := (eval_isVonNeumannAt_of_limit hδlim hgδ
      (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) hU)
      (h := h6) A env4 (by rw [ev_v0 A lamr (pushEnv Hr (pushEnv e1r (pushEnv er env))), hlameq])).mp hV
    rw [ev_l4 hU A er e1r Hr lamr env] at hVeq
    exact ⟨γ, hγ, hαeq, hVeq⟩
  · rintro ⟨γ, hγ, hαeq, hUeq⟩
    let er : RankModel δ := ⟨eps0.toZFSet, eps0_toZFSet_mem_ambient hepsδ⟩
    let e1r : RankModel δ := ⟨(eps0 + 1).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet, ← Order.succ_eq_add_one]
      exact hδlim.succ_lt hepsδ⟩
    let Hr : RankModel δ := ⟨inaccTowerGraph h, inaccTowerGraph_mem_ambient h hδlim hKδ⟩
    have hgδ : inaccOrd h γ < δ := lt_of_le_of_lt (inaccOrd_le_kappaEps0 h hγ) hKδ
    let lamr : RankModel δ := ⟨(inaccOrd h γ).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact hgδ⟩
    let env4 := pushEnv lamr (pushEnv Hr (pushEnv e1r (pushEnv er env)))
    refine ⟨er, ?_⟩
    rw [eval_q_any (ws_q (ws_q (ws_c h1 (ws_c h2 (ws_c h3 (ws_c h4 (ws_c h5 h6))))))) A _]
    refine ⟨e1r, ?_⟩
    rw [eval_q_any (ws_q (ws_c h1 (ws_c h2 (ws_c h3 (ws_c h4 (ws_c h5 h6)))))) A _]
    refine ⟨Hr, ?_⟩
    rw [eval_q_any (ws_c h1 (ws_c h2 (ws_c h3 (ws_c h4 (ws_c h5 h6))))) A _]
    refine ⟨lamr, (eval_c_any h1 (ws_c h2 (ws_c h3 (ws_c h4 (ws_c h5 h6)))) A env4).mpr ⟨?_,
      (eval_c_any h2 (ws_c h3 (ws_c h4 (ws_c h5 h6))) A env4).mpr ⟨?_,
        (eval_c_any h3 (ws_c h4 (ws_c h5 h6)) A env4).mpr ⟨?_,
          (eval_c_any h4 (ws_c h5 h6) A env4).mpr ⟨?_,
            (eval_c_any h5 h6 A env4).mpr ⟨?_, ?_⟩⟩⟩⟩⟩⟩
    · exact (eval_isEps0At_any hδlim hepsδ (ws_varAt (d := d + 4) (k := 3) (by omega))
        (h := h1) A env4).mpr (by rw [ev_v3 A er e1r Hr lamr env])
    · exact (eval_succAt_any (ws_varAt (d := d + 4) (k := 3) (by omega))
        (ws_varAt (d := d + 4) (k := 2) (by omega)) A env4).mpr (by
          rw [ev_v3 A er e1r Hr lamr env, ev_v2 A e1r Hr lamr (pushEnv er env)]
          exact toZFSet_add_one_eq_insert eps0)
    · change (EvalVar (liftBy 4 α) _ A env4).val ∈ (EvalVar (varAt 2) _ A env4).val
      rw [ev_l4 hα A er e1r Hr lamr env, ev_v2 A e1r Hr lamr (pushEnv er env), hαeq]
      exact mem_toZFSet_add_one_iff.mpr ⟨γ, hγ, rfl⟩
    · exact (eval_isInaccTowerGraphAt_any h hδlim hKδ
        (ws_varAt (d := d + 4) (k := 1) (by omega)) (ws_varAt (d := d + 4) (k := 2) (by omega))
        (hws := h4) A env4 (by rw [ev_v2 A e1r Hr lamr (pushEnv er env)])).mpr
        (by rw [ev_v1 A Hr lamr (pushEnv e1r (pushEnv er env))])
    · exact (eval_graphMapsAt_rankMem_iff_any (ws_varAt (d := d + 4) (k := 1) (by omega))
        (ws_liftBy (n := 4) hα) (ws_varAt (d := d + 4) (k := 0) (by omega)) A env4).mpr (by
          rw [ev_v1 A Hr lamr (pushEnv e1r (pushEnv er env)), ev_l4 hα A er e1r Hr lamr env,
            ev_v0 A lamr (pushEnv Hr (pushEnv e1r (pushEnv er env))), hαeq]
          exact (graphMaps_inaccTowerGraph_iff h).mpr ⟨γ, hγ, rfl, rfl⟩)
    · exact (eval_isVonNeumannAt_of_limit hδlim hgδ
        (ws_varAt (d := d + 4) (k := 0) (by omega)) (ws_liftBy (n := 4) hU)
        (h := h6) A env4 (by rw [ev_v0 A lamr (pushEnv Hr (pushEnv e1r (pushEnv er env)))])).mpr
        (by rw [ev_l4 hU A er e1r Hr lamr env]; exact hUeq)

/-- Reusable Garden layer predicate parameterized by a shared tower graph `H`.
Avoids duplicating `isEps0At` and `isInaccTowerGraphAt` across multi-step formulas. -/
def isGardenLayerWithTowerAt (H α U uFn : Var) : Formula :=
  .q (.c (graphMapsAt (liftVar H) (liftVar α) (varAt 0))
    (.c (isVonNeumannAt (varAt 0) (liftVar U))
      (.c (funcGraphAt (liftVar uFn) (liftVar U))
        (allF (impF (.m (varAt 0) (liftBy 2 U))
          (allF (impF (graphMapsAt (liftBy 3 uFn) (varAt 1) (varAt 0))
            (.c (impF (.m (varAt 1) (liftBy 3 α))
                  (.q (.c (graphMapsAt (liftBy 4 H) (varAt 2) (varAt 0))
                    (isVonNeumannAt (varAt 0) (varAt 1)))))
              (impF (.n (.m (varAt 1) (liftBy 3 α)))
                    (zeroAt (varAt 0)))))))))))

theorem isGardenLayerWithTowerAt_wellScoped {d : ℕ} {H α U uFn : Var}
    (hH : WellScopedVar d H = true) (hα : WellScopedVar d α = true)
    (hU : WellScopedVar d U = true) (huFn : WellScopedVar d uFn = true) :
    WellScoped d (isGardenLayerWithTowerAt H α U uFn) = true := by
  unfold isGardenLayerWithTowerAt
  apply ws_q
  refine ws_c (graphMapsAt_wellScoped (liftVar_wellScoped hH) (liftVar_wellScoped hα) (ws_varAt (by omega))) ?_
  refine ws_c (isVonNeumannAt_wellScoped (ws_varAt (by omega)) (liftVar_wellScoped hU)) ?_
  refine ws_c (funcGraphAt_wellScoped (liftVar_wellScoped huFn) (liftVar_wellScoped hU)) ?_
  apply allF_wellScoped
  refine impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 2) hU)) ?_
  apply allF_wellScoped
  refine impF_wellScoped
    (graphMapsAt_wellScoped (ws_liftBy (n := 3) huFn) (ws_varAt (by omega)) (ws_varAt (by omega))) ?_
  refine ws_c ?_ ?_
  · refine impF_wellScoped (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hα)) ?_
    apply ws_q
    exact ws_c
      (graphMapsAt_wellScoped (ws_liftBy (n := 4) hH) (ws_varAt (by omega)) (ws_varAt (by omega)))
      (isVonNeumannAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
  · exact impF_wellScoped (ws_n (ws_m (ws_varAt (by omega)) (ws_liftBy (n := 3) hα)))
      (zeroAt_wellScoped (ws_varAt (by omega)))

theorem isGardenLayerWithTowerAt_len_le {d : ℕ} {H α U uFn : Var}
    (hH : WellScopedVar d H = true) (hα : WellScopedVar d α = true)
    (hU : WellScopedVar d U = true) (huFn : WellScopedVar d uFn = true) :
    (isGardenLayerWithTowerAt H α U uFn).len ≤ 8000 + 300 * d := by
  unfold isGardenLayerWithTowerAt
  simp only [formula_len_q, formula_len_c, allF_len, impF_len, formula_len_m, formula_len_n]
  have h1 := graphMapsAt_len_le (d := d + 1) (liftVar_wellScoped hH) (liftVar_wellScoped hα)
    (ws_varAt (k := 0) (by omega))
  have h2 := isVonNeumannAt_len_le (d := d + 1) (ws_varAt (k := 0) (by omega)) (liftVar_wellScoped hU)
  have h3 := funcGraphAt_len_le (d := d + 1) (liftVar_wellScoped huFn) (liftVar_wellScoped hU)
  have h4 := graphMapsAt_len_le (d := d + 3) (ws_liftBy (n := 3) huFn)
    (ws_varAt (k := 1) (by omega)) (ws_varAt (k := 0) (by omega))
  have h5 := graphMapsAt_len_le (d := d + 4) (ws_liftBy (n := 4) hH)
    (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 0) (by omega))
  have h6 := isVonNeumannAt_len_le (d := d + 4)
    (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega))
  have h7 := zeroAt_len_le (d := d + 3) (ws_varAt (k := 0) (by omega))
  have eU2 := encodeVar_liftBy_of_ws 2 hU
  have eα3 := encodeVar_liftBy_of_ws 3 hα
  have ev0 : (encodeVar (varAt 0)).length = 2 := by rw [← varCost, varCost_varAt]
  have ev1 : (encodeVar (varAt 1)).length = 3 := by rw [← varCost, varCost_varAt]
  omega

theorem eval_isGardenLayerWithTowerAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {H α U uFn : Var}
    (hH : WellScopedVar d H = true) (hα : WellScopedVar d α = true)
    (hU : WellScopedVar d U = true) (huFn : WellScopedVar d uFn = true)
    {hws : WellScoped d (isGardenLayerWithTowerAt H α U uFn) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ)
    (hHeq : (EvalVar H hH A env).val = inaccTowerGraph h) :
    Eval rankMem (isGardenLayerWithTowerAt H α U uFn) hws A env ↔
      ∃ γ ≤ eps0, (EvalVar α hα A env).val = γ.toZFSet ∧
        (EvalVar U hU A env).val = gardenU h γ ∧
        (EvalVar uFn huFn A env).val = gardenUFnGraph h γ := by
  unfold isGardenLayerWithTowerAt at hws ⊢
  have h1 := graphMapsAt_wellScoped (liftVar_wellScoped hH) (liftVar_wellScoped hα)
    (ws_varAt (d := d + 1) (k := 0) (by omega))
  have h2 := isVonNeumannAt_wellScoped (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hU)
  have h3 := funcGraphAt_wellScoped (liftVar_wellScoped huFn) (liftVar_wellScoped hU)
  have hm_xU := ws_m (ws_varAt (d := d + 2) (k := 0) (by omega)) (ws_liftBy (n := 2) hU)
  have hgm_u := graphMapsAt_wellScoped (ws_liftBy (n := 3) huFn)
    (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_varAt (d := d + 3) (k := 0) (by omega))
  have hm_xα := ws_m (ws_varAt (d := d + 3) (k := 1) (by omega)) (ws_liftBy (n := 3) hα)
  have hgm_H := graphMapsAt_wellScoped (ws_liftBy (n := 4) hH)
    (ws_varAt (d := d + 4) (k := 2) (by omega)) (ws_varAt (d := d + 4) (k := 0) (by omega))
  have hvn_y := isVonNeumannAt_wellScoped (ws_varAt (d := d + 4) (k := 0) (by omega))
    (ws_varAt (d := d + 4) (k := 1) (by omega))
  have hbr1 := impF_wellScoped hm_xα (ws_q (ws_c hgm_H hvn_y))
  have hbr2 := impF_wellScoped (ws_n hm_xα) (zeroAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega)))
  have h4 := allF_wellScoped (impF_wellScoped hm_xU (allF_wellScoped (impF_wellScoped hgm_u (ws_c hbr1 hbr2))))
  rw [eval_q_any (ws_c h1 (ws_c h2 (ws_c h3 h4))) A env]
  constructor
  · rintro ⟨lamr, s1⟩
    let env1 := pushEnv lamr env
    rcases (eval_c_any h1 (ws_c h2 (ws_c h3 h4)) A env1).mp s1 with ⟨hgm, s2⟩
    rcases (eval_c_any h2 (ws_c h3 h4) A env1).mp s2 with ⟨hvn, s3⟩
    rcases (eval_c_any h3 h4 A env1).mp s3 with ⟨hfg, hall⟩
    have hgm' := (eval_graphMapsAt_rankMem_iff_any (liftVar_wellScoped hH) (liftVar_wellScoped hα)
      (ws_varAt (d := d + 1) (k := 0) (by omega)) A env1).mp hgm
    rw [evalVar_liftVar_eq hH, evalVar_liftVar_eq hα, ev_v0 A lamr env, hHeq] at hgm'
    rcases (graphMaps_inaccTowerGraph_iff h).mp hgm' with ⟨γ, hγ, hαeq, hlameq⟩
    have hgδ : inaccOrd h γ < δ := lt_of_le_of_lt (inaccOrd_le_kappaEps0 h hγ) hKδ
    have hUeq := (eval_isVonNeumannAt_of_limit hδlim hgδ
      (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hU)
      (h := h2) A env1 (by rw [ev_v0 A lamr env, hlameq])).mp hvn
    rw [evalVar_liftVar_eq hU] at hUeq
    have hFG : IsFuncGraph (EvalVar uFn huFn A env).val (gardenU h γ) := by
      have := (eval_funcGraphAt_rankMem_iff_any (liftVar_wellScoped huFn) (liftVar_wellScoped hU)
        (h := h3) A env1).mp hfg
      rwa [evalVar_liftVar_eq huFn, evalVar_liftVar_eq hU, hUeq] at this
    have hval : ∀ x ∈ gardenU h γ, ∀ y : ZFSet.{0},
        GraphMaps (EvalVar uFn huFn A env).val x y → y = gardenUFnAt h γ x := by
      intro x hx y hxy
      have hUmem : gardenU h γ ∈ ZFSet.vonNeumann δ := by
        rw [gardenU, ← hUeq]; exact (EvalVar U hU A env).property
      have hxV : x ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hUmem hx
      have hyV : y ∈ ZFSet.vonNeumann δ :=
        mem_rankModel_of_pair_mem (EvalVar uFn huFn A env).property hxy
      let xr : RankModel δ := ⟨x, hxV⟩
      let yr : RankModel δ := ⟨y, hyV⟩
      let env2 := pushEnv xr env1
      let env3 := pushEnv yr env2
      have g1 := (eval_allF_iff_any (impF_wellScoped hm_xU
        (allF_wellScoped (impF_wellScoped hgm_u (ws_c hbr1 hbr2)))) A env1).mp hall xr
      have g2 := (eval_impF_any hm_xU (allF_wellScoped (impF_wellScoped hgm_u (ws_c hbr1 hbr2))) A env2).mp g1
        (by
          change xr.val ∈ (EvalVar (liftBy 2 U) _ A env2).val
          rw [ev_l2 hU A lamr xr env, hUeq]; exact hx)
      have g3 := (eval_allF_iff_any (impF_wellScoped hgm_u (ws_c hbr1 hbr2)) A env2).mp g2 yr
      have g4 := (eval_impF_any hgm_u (ws_c hbr1 hbr2) A env3).mp g3
        ((eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) huFn)
          (ws_varAt (d := d + 3) (k := 1) (by omega))
          (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).mpr (by
            rw [ev_l3 huFn A lamr xr yr env, ev_v1 A xr yr env1, ev_v0 A yr env2]
            exact hxy))
      rcases (eval_c_any hbr1 hbr2 A env3).mp g4 with ⟨hb1, hb2⟩
      by_cases hxγ : x ∈ γ.toZFSet
      · have hq := (eval_impF_any hm_xα (ws_q (ws_c hgm_H hvn_y)) A env3).mp hb1
          (by
            change xr.val ∈ (EvalVar (liftBy 3 α) _ A env3).val
            rw [ev_l3 hα A lamr xr yr env, hαeq]
            exact hxγ)
        rcases (eval_q_any (ws_c hgm_H hvn_y) A env3).mp hq with ⟨lxr, hq2⟩
        rcases (eval_c_any hgm_H hvn_y A (pushEnv lxr env3)).mp hq2 with ⟨hgm2, hvn2⟩
        have hgm2' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 4) hH)
          (ws_varAt (d := d + 4) (k := 2) (by omega))
          (ws_varAt (d := d + 4) (k := 0) (by omega)) A (pushEnv lxr env3)).mp hgm2
        rw [ev_l4 hH A lamr xr yr lxr env, ev_v2 A xr yr lxr env1,
          ev_v0 A lxr env3, hHeq] at hgm2'
        rcases (graphMaps_inaccTowerGraph_iff h).mp hgm2' with ⟨β, hβ, hxeq, hlxeq⟩
        have hβδ : inaccOrd h β < δ := lt_of_le_of_lt (inaccOrd_le_kappaEps0 h hβ) hKδ
        have hyeq := (eval_isVonNeumannAt_of_limit hδlim hβδ
          (ws_varAt (d := d + 4) (k := 0) (by omega))
          (ws_varAt (d := d + 4) (k := 1) (by omega))
          (h := hvn_y) A (pushEnv lxr env3) (by rw [ev_v0 A lxr env3, hlxeq])).mp hvn2
        rw [ev_v1 A yr lxr env2] at hyeq
        have hβγ : β < γ := by
          change x = β.toZFSet at hxeq
          rw [hxeq] at hxγ
          exact Ordinal.toZFSet_mem_toZFSet_iff.mp hxγ
        change y = ZFSet.vonNeumann (inaccOrd h β) at hyeq
        change x = β.toZFSet at hxeq
        rw [hyeq, hxeq, gardenUFnAt_toZFSet_of_lt h hβγ, gardenU]
      · have hz := (eval_impF_any (ws_n hm_xα)
          (zeroAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))) A env3).mp hb2
          ((eval_n_any hm_xα A env3).mpr (by
            change ¬ xr.val ∈ (EvalVar (liftBy 3 α) _ A env3).val
            rw [ev_l3 hα A lamr xr yr env, hαeq]
            exact hxγ))
        have hyeq := (eval_zeroAt_any (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).mp hz
        rw [ev_v0 A yr env2] at hyeq
        change y = ∅ at hyeq
        rw [hyeq, gardenUFnAt_default h γ (by rwa [← mem_toZFSet_iff_eq_rank_lt])]
    have huFneq : (EvalVar uFn huFn A env).val = gardenUFnGraph h γ := by
      apply ZFSet.ext
      intro p
      constructor
      · intro hp
        rcases hFG.1 p hp with ⟨x, y, hx, hkp⟩
        have hpeq : p = ZFSet.pair x y := isKuratowskiPair_iff.mp hkp
        have hyeq := hval x hx y ⟨p, hp, hkp⟩
        rw [hpeq, hyeq]
        exact graphMaps_iff_pair_mem.mp ((graphMaps_gardenUFnGraph_iff h hγ).mpr ⟨hx, rfl⟩)
      · intro hp
        rw [gardenUFnGraph, mem_graphOfFn_iff
          (fun x _ => gardenUFnAt_mem_gardenU h (le_eps0_lt_leastTI h hγ) x)] at hp
        rcases hp with ⟨x, hx, rfl⟩
        rcases hFG.2 x hx with ⟨y, hgm, _⟩
        have hyeq := hval x hx y hgm
        rw [← hyeq]
        exact graphMaps_iff_pair_mem.mp hgm
    exact ⟨γ, hγ, hαeq, hUeq, huFneq⟩
  · rintro ⟨γ, hγ, hαeq, hUeq, huFneq⟩
    have hgδ : inaccOrd h γ < δ := lt_of_le_of_lt (inaccOrd_le_kappaEps0 h hγ) hKδ
    let lamr : RankModel δ := ⟨(inaccOrd h γ).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact hgδ⟩
    let env1 := pushEnv lamr env
    refine ⟨lamr, (eval_c_any h1 (ws_c h2 (ws_c h3 h4)) A env1).mpr ⟨?_,
      (eval_c_any h2 (ws_c h3 h4) A env1).mpr ⟨?_,
        (eval_c_any h3 h4 A env1).mpr ⟨?_, ?_⟩⟩⟩⟩
    · exact (eval_graphMapsAt_rankMem_iff_any (liftVar_wellScoped hH) (liftVar_wellScoped hα)
        (ws_varAt (d := d + 1) (k := 0) (by omega)) A env1).mpr (by
          rw [evalVar_liftVar_eq hH, evalVar_liftVar_eq hα, ev_v0 A lamr env, hHeq, hαeq]
          exact (graphMaps_inaccTowerGraph_iff h).mpr ⟨γ, hγ, rfl, rfl⟩)
    · exact (eval_isVonNeumannAt_of_limit hδlim hgδ
        (ws_varAt (d := d + 1) (k := 0) (by omega)) (liftVar_wellScoped hU)
        (h := h2) A env1 (by rw [ev_v0 A lamr env])).mpr
        (by rw [evalVar_liftVar_eq hU]; exact hUeq)
    · exact (eval_funcGraphAt_rankMem_iff_any (liftVar_wellScoped huFn) (liftVar_wellScoped hU)
        (h := h3) A env1).mpr (by
          rw [evalVar_liftVar_eq huFn, evalVar_liftVar_eq hU, hUeq, huFneq]
          exact isFuncGraph_gardenUFnGraph h hγ)
    · rw [eval_allF_iff_any (impF_wellScoped hm_xU
        (allF_wellScoped (impF_wellScoped hgm_u (ws_c hbr1 hbr2)))) A env1]
      intro xr
      let env2 := pushEnv xr env1
      rw [eval_impF_any hm_xU (allF_wellScoped (impF_wellScoped hgm_u (ws_c hbr1 hbr2))) A env2]
      intro hxm
      change xr.val ∈ (EvalVar (liftBy 2 U) _ A env2).val at hxm
      rw [ev_l2 hU A lamr xr env, hUeq] at hxm
      rw [eval_allF_iff_any (impF_wellScoped hgm_u (ws_c hbr1 hbr2)) A env2]
      intro yr
      let env3 := pushEnv yr env2
      rw [eval_impF_any hgm_u (ws_c hbr1 hbr2) A env3]
      intro hgm
      have hgm' := (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 3) huFn)
        (ws_varAt (d := d + 3) (k := 1) (by omega))
        (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).mp hgm
      rw [ev_l3 huFn A lamr xr yr env, ev_v1 A xr yr env1, ev_v0 A yr env2, huFneq] at hgm'
      have hyeq : yr.val = gardenUFnAt h γ xr.val := ((graphMaps_gardenUFnGraph_iff h hγ).mp hgm').2
      rw [eval_c_any hbr1 hbr2 A env3]
      constructor
      · rw [eval_impF_any hm_xα (ws_q (ws_c hgm_H hvn_y)) A env3]
        intro hxγ
        change xr.val ∈ (EvalVar (liftBy 3 α) _ A env3).val at hxγ
        rw [ev_l3 hα A lamr xr yr env, hαeq] at hxγ
        rcases isOrdSet_toZFSet_mem_of_rank_lt hxγ with ⟨β, hβγ, hxeq⟩
        have hβle : β ≤ eps0 := le_trans (le_of_lt hβγ) hγ
        have hβδ : inaccOrd h β < δ := lt_of_le_of_lt (inaccOrd_le_kappaEps0 h hβle) hKδ
        let lxr : RankModel δ := ⟨(inaccOrd h β).toZFSet, by
          rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]; exact hβδ⟩
        rw [eval_q_any (ws_c hgm_H hvn_y) A env3]
        refine ⟨lxr, (eval_c_any hgm_H hvn_y A (pushEnv lxr env3)).mpr ⟨?_, ?_⟩⟩
        · exact (eval_graphMapsAt_rankMem_iff_any (ws_liftBy (n := 4) hH)
            (ws_varAt (d := d + 4) (k := 2) (by omega))
            (ws_varAt (d := d + 4) (k := 0) (by omega)) A (pushEnv lxr env3)).mpr (by
              rw [ev_l4 hH A lamr xr yr lxr env, ev_v2 A xr yr lxr env1,
                ev_v0 A lxr env3, hHeq, hxeq]
              exact (graphMaps_inaccTowerGraph_iff h).mpr ⟨β, hβle, rfl, rfl⟩)
        · exact (eval_isVonNeumannAt_of_limit hδlim hβδ
            (ws_varAt (d := d + 4) (k := 0) (by omega))
            (ws_varAt (d := d + 4) (k := 1) (by omega))
            (h := hvn_y) A (pushEnv lxr env3) (by rw [ev_v0 A lxr env3])).mpr (by
              rw [ev_v1 A yr lxr env2, hyeq, hxeq, gardenUFnAt_toZFSet_of_lt h hβγ, gardenU])
      · rw [eval_impF_any (ws_n hm_xα)
          (zeroAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))) A env3]
        intro hnxγ
        have hnot : xr.val ∉ γ.toZFSet := by
          intro hm
          apply (eval_n_any hm_xα A env3).mp hnxγ
          change xr.val ∈ (EvalVar (liftBy 3 α) _ A env3).val
          rw [ev_l3 hα A lamr xr yr env, hαeq]
          exact hm
        exact (eval_zeroAt_any (ws_varAt (d := d + 3) (k := 0) (by omega)) A env3).mpr (by
          rw [ev_v0 A yr env2, hyeq, gardenUFnAt_default h γ (by rwa [← mem_toZFSet_iff_eq_rank_lt])])

/-- Pure-`{∈}` definition of a Garden layer `(α, U, uFn) = (γ.toZFSet, gardenU h γ, gardenUFnGraph h γ)`. -/
def isGardenUFnAt (α U uFn : Var) : Formula :=
  exN 3 (.c (isEps0At (varAt 2))
    (.c (succAt (varAt 2) (varAt 1))
      (.c (isInaccTowerGraphAt (varAt 0) (varAt 1))
        (isGardenLayerWithTowerAt (varAt 0) (liftBy 3 α) (liftBy 3 U) (liftBy 3 uFn)))))

theorem isGardenUFnAt_wellScoped {d : ℕ} {α U uFn : Var}
    (hα : WellScopedVar d α = true) (hU : WellScopedVar d U = true)
    (huFn : WellScopedVar d uFn = true) :
    WellScoped d (isGardenUFnAt α U uFn) = true := by
  unfold isGardenUFnAt
  apply ws_exN
  exact ws_c (isEps0At_wellScoped (ws_varAt (by omega)))
    (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (isInaccTowerGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
        (isGardenLayerWithTowerAt_wellScoped (ws_varAt (by omega))
          (ws_liftBy (n := 3) hα) (ws_liftBy (n := 3) hU) (ws_liftBy (n := 3) huFn))))

theorem isGardenUFnAt_len_le {d : ℕ} {α U uFn : Var}
    (hα : WellScopedVar d α = true) (hU : WellScopedVar d U = true)
    (huFn : WellScopedVar d uFn = true) :
    (isGardenUFnAt α U uFn).len ≤ 1452000 + 33000 * d := by
  unfold isGardenUFnAt
  rw [exN_len, formula_len_c, formula_len_c, formula_len_c]
  have h1 := isEps0At_len_le (d := d + 3) (ws_varAt (k := 2) (by omega))
  have h2 := succAt_len_le (d := d + 3) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have h3 := isInaccTowerGraphAt_len_le (d := d + 3)
    (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega))
  have h4 := isGardenLayerWithTowerAt_len_le (d := d + 3) (ws_varAt (k := 0) (by omega))
    (ws_liftBy (n := 3) hα) (ws_liftBy (n := 3) hU) (ws_liftBy (n := 3) huFn)
  omega

theorem eval_isGardenUFnAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {α U uFn : Var}
    (hα : WellScopedVar d α = true) (hU : WellScopedVar d U = true)
    (huFn : WellScopedVar d uFn = true)
    {hws : WellScoped d (isGardenUFnAt α U uFn) = true}
    (A : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isGardenUFnAt α U uFn) hws A env ↔
      ∃ γ ≤ eps0, (EvalVar α hα A env).val = γ.toZFSet ∧
        (EvalVar U hU A env).val = gardenU h γ ∧
        (EvalVar uFn huFn A env).val = gardenUFnGraph h γ := by
  have hepsδ : eps0 < δ := lt_trans (eps0_lt_kappaEps0 h) hKδ
  unfold isGardenUFnAt at hws ⊢
  have h1 := isEps0At_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega))
  have h2 := succAt_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h3 := isInaccTowerGraphAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h4 := isGardenLayerWithTowerAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_liftBy (n := 3) hα) (ws_liftBy (n := 3) hU) (ws_liftBy (n := 3) huFn)
  dsimp only [exN] at hws ⊢
  rw [eval_q_any (ws_q (ws_q (ws_c h1 (ws_c h2 (ws_c h3 h4))))) A env]
  constructor
  · rintro ⟨er, s1⟩
    rw [eval_q_any (ws_q (ws_c h1 (ws_c h2 (ws_c h3 h4)))) A _] at s1
    rcases s1 with ⟨e1r, s2⟩
    rw [eval_q_any (ws_c h1 (ws_c h2 (ws_c h3 h4))) A _] at s2
    rcases s2 with ⟨Hr, s3⟩
    let env3 := pushEnv Hr (pushEnv e1r (pushEnv er env))
    rcases (eval_c_any h1 (ws_c h2 (ws_c h3 h4)) A env3).mp s3 with ⟨he, s4⟩
    rcases (eval_c_any h2 (ws_c h3 h4) A env3).mp s4 with ⟨hs, s5⟩
    rcases (eval_c_any h3 h4 A env3).mp s5 with ⟨hT, hL⟩
    have heeq := (eval_isEps0At_any hδlim hepsδ (ws_varAt (d := d + 3) (k := 2) (by omega))
      (h := h1) A env3).mp he
    rw [ev_v2 A er e1r Hr env] at heeq
    have hs' := (eval_succAt_any (ws_varAt (d := d + 3) (k := 2) (by omega))
      (ws_varAt (d := d + 3) (k := 1) (by omega)) A env3).mp hs
    rw [ev_v2 A er e1r Hr env, ev_v1 A e1r Hr (pushEnv er env), heeq,
      ← toZFSet_add_one_eq_insert] at hs'
    have hHeq := (eval_isInaccTowerGraphAt_any h hδlim hKδ
      (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
      (hws := h3) A env3 (by rw [ev_v1 A e1r Hr (pushEnv er env), hs'])).mp hT
    have hres := (eval_isGardenLayerWithTowerAt_any h hδlim hKδ
      (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_liftBy (n := 3) hα)
      (ws_liftBy (n := 3) hU) (ws_liftBy (n := 3) huFn) (hws := h4) A env3 hHeq).mp hL
    rwa [ev_l3 hα A er e1r Hr env, ev_l3 hU A er e1r Hr env, ev_l3 huFn A er e1r Hr env] at hres
  · rintro ⟨γ, hγ, hαeq, hUeq, huFneq⟩
    let er : RankModel δ := ⟨eps0.toZFSet, eps0_toZFSet_mem_ambient hepsδ⟩
    let e1r : RankModel δ := ⟨(eps0 + 1).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet, ← Order.succ_eq_add_one]
      exact hδlim.succ_lt hepsδ⟩
    let Hr : RankModel δ := ⟨inaccTowerGraph h, inaccTowerGraph_mem_ambient h hδlim hKδ⟩
    let env3 := pushEnv Hr (pushEnv e1r (pushEnv er env))
    refine ⟨er, ?_⟩
    rw [eval_q_any (ws_q (ws_c h1 (ws_c h2 (ws_c h3 h4)))) A _]
    refine ⟨e1r, ?_⟩
    rw [eval_q_any (ws_c h1 (ws_c h2 (ws_c h3 h4))) A _]
    refine ⟨Hr, (eval_c_any h1 (ws_c h2 (ws_c h3 h4)) A env3).mpr ⟨?_,
      (eval_c_any h2 (ws_c h3 h4) A env3).mpr ⟨?_,
        (eval_c_any h3 h4 A env3).mpr ⟨?_, ?_⟩⟩⟩⟩
    · exact (eval_isEps0At_any hδlim hepsδ (ws_varAt (d := d + 3) (k := 2) (by omega))
        (h := h1) A env3).mpr (by rw [ev_v2 A er e1r Hr env])
    · exact (eval_succAt_any (ws_varAt (d := d + 3) (k := 2) (by omega))
        (ws_varAt (d := d + 3) (k := 1) (by omega)) A env3).mpr (by
          rw [ev_v2 A er e1r Hr env, ev_v1 A e1r Hr (pushEnv er env)]
          exact toZFSet_add_one_eq_insert eps0)
    · exact (eval_isInaccTowerGraphAt_any h hδlim hKδ
        (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
        (hws := h3) A env3 (by rw [ev_v1 A e1r Hr (pushEnv er env)])).mpr
        (by rw [ev_v0 A Hr (pushEnv e1r (pushEnv er env))])
    · exact (eval_isGardenLayerWithTowerAt_any h hδlim hKδ
        (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_liftBy (n := 3) hα)
        (ws_liftBy (n := 3) hU) (ws_liftBy (n := 3) huFn) (hws := h4) A env3
        (by rw [ev_v0 A Hr (pushEnv e1r (pushEnv er env))])).mpr
        ⟨γ, hγ, by rw [ev_l3 hα A er e1r Hr env]; exact hαeq,
          by rw [ev_l3 hU A er e1r Hr env]; exact hUeq,
          by rw [ev_l3 huFn A er e1r Hr env]; exact huFneq⟩

/-- Pure-`{∈}` definition of the ambient Garden model `(gardenAmbientU h, gardenUFnGraph h eps0)`.
Instantiates `isEps0At` and `isInaccTowerGraphAt` only once. -/
def isGardenAmbientModelAt (A uFn : Var) : Formula :=
  exN 3 (.c (isEps0At (varAt 2))
    (.c (succAt (varAt 2) (varAt 1))
      (.c (isInaccTowerGraphAt (varAt 0) (varAt 1))
        (isGardenLayerWithTowerAt (varAt 0) (varAt 2) (liftBy 3 A) (liftBy 3 uFn)))))

theorem isGardenAmbientModelAt_wellScoped {d : ℕ} {A uFn : Var}
    (hA : WellScopedVar d A = true) (huFn : WellScopedVar d uFn = true) :
    WellScoped d (isGardenAmbientModelAt A uFn) = true := by
  unfold isGardenAmbientModelAt
  apply ws_exN
  exact ws_c (isEps0At_wellScoped (ws_varAt (by omega)))
    (ws_c (succAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
      (ws_c (isInaccTowerGraphAt_wellScoped (ws_varAt (by omega)) (ws_varAt (by omega)))
        (isGardenLayerWithTowerAt_wellScoped (ws_varAt (by omega))
          (ws_varAt (by omega)) (ws_liftBy (n := 3) hA) (ws_liftBy (n := 3) huFn))))

theorem isGardenAmbientModelAt_len_le {d : ℕ} {A uFn : Var}
    (hA : WellScopedVar d A = true) (huFn : WellScopedVar d uFn = true) :
    (isGardenAmbientModelAt A uFn).len ≤ 1452000 + 33000 * d := by
  unfold isGardenAmbientModelAt
  rw [exN_len, formula_len_c, formula_len_c, formula_len_c]
  have h1 := isEps0At_len_le (d := d + 3) (ws_varAt (k := 2) (by omega))
  have h2 := succAt_len_le (d := d + 3) (ws_varAt (k := 2) (by omega)) (ws_varAt (k := 1) (by omega))
  have h3 := isInaccTowerGraphAt_len_le (d := d + 3)
    (ws_varAt (k := 0) (by omega)) (ws_varAt (k := 1) (by omega))
  have h4 := isGardenLayerWithTowerAt_len_le (d := d + 3) (ws_varAt (k := 0) (by omega))
    (ws_varAt (k := 2) (by omega)) (ws_liftBy (n := 3) hA) (ws_liftBy (n := 3) huFn)
  omega

theorem eval_isGardenAmbientModelAt_any (h : ∃ κ : Ordinal.{0}, TI κ)
    {δ : Ordinal.{0}} (hδlim : Order.IsSuccLimit δ) (hKδ : kappaEps0 h < δ)
    {d : ℕ} {A uFn : Var}
    (hA : WellScopedVar d A = true) (huFn : WellScopedVar d uFn = true)
    {hws : WellScoped d (isGardenAmbientModelAt A uFn) = true}
    (A0 : RankModel δ) (env : Fin d → RankModel δ) :
    Eval rankMem (isGardenAmbientModelAt A uFn) hws A0 env ↔
      (EvalVar A hA A0 env).val = gardenAmbientU h ∧
        (EvalVar uFn huFn A0 env).val = gardenUFnGraph h eps0 := by
  have hepsδ : eps0 < δ := lt_trans (eps0_lt_kappaEps0 h) hKδ
  have hUeps : gardenU h eps0 = gardenAmbientU h := by
    rw [gardenU, gardenAmbientU, inaccOrd_eps0_eq_kappaEps0]
  unfold isGardenAmbientModelAt at hws ⊢
  have h1 := isEps0At_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega))
  have h2 := succAt_wellScoped (ws_varAt (d := d + 3) (k := 2) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h3 := isInaccTowerGraphAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 1) (by omega))
  have h4 := isGardenLayerWithTowerAt_wellScoped (ws_varAt (d := d + 3) (k := 0) (by omega))
    (ws_varAt (d := d + 3) (k := 2) (by omega)) (ws_liftBy (n := 3) hA) (ws_liftBy (n := 3) huFn)
  dsimp only [exN] at hws ⊢
  rw [eval_q_any (ws_q (ws_q (ws_c h1 (ws_c h2 (ws_c h3 h4))))) A0 env]
  constructor
  · rintro ⟨er, s1⟩
    rw [eval_q_any (ws_q (ws_c h1 (ws_c h2 (ws_c h3 h4)))) A0 _] at s1
    rcases s1 with ⟨e1r, s2⟩
    rw [eval_q_any (ws_c h1 (ws_c h2 (ws_c h3 h4))) A0 _] at s2
    rcases s2 with ⟨Hr, s3⟩
    let env3 := pushEnv Hr (pushEnv e1r (pushEnv er env))
    rcases (eval_c_any h1 (ws_c h2 (ws_c h3 h4)) A0 env3).mp s3 with ⟨he, s4⟩
    rcases (eval_c_any h2 (ws_c h3 h4) A0 env3).mp s4 with ⟨hs, s5⟩
    rcases (eval_c_any h3 h4 A0 env3).mp s5 with ⟨hT, hL⟩
    have heeq := (eval_isEps0At_any hδlim hepsδ (ws_varAt (d := d + 3) (k := 2) (by omega))
      (h := h1) A0 env3).mp he
    rw [ev_v2 A0 er e1r Hr env] at heeq
    have hs' := (eval_succAt_any (ws_varAt (d := d + 3) (k := 2) (by omega))
      (ws_varAt (d := d + 3) (k := 1) (by omega)) A0 env3).mp hs
    rw [ev_v2 A0 er e1r Hr env, ev_v1 A0 e1r Hr (pushEnv er env), heeq,
      ← toZFSet_add_one_eq_insert] at hs'
    have hHeq := (eval_isInaccTowerGraphAt_any h hδlim hKδ
      (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
      (hws := h3) A0 env3 (by rw [ev_v1 A0 e1r Hr (pushEnv er env), hs'])).mp hT
    rcases (eval_isGardenLayerWithTowerAt_any h hδlim hKδ
      (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega))
      (ws_liftBy (n := 3) hA) (ws_liftBy (n := 3) huFn) (hws := h4) A0 env3 hHeq).mp hL
      with ⟨γ, _, hγeq, hAeq, huFneq⟩
    rw [ev_v2 A0 er e1r Hr env, heeq] at hγeq
    have hgg : γ = eps0 := toZFSet_inj_loc hγeq.symm
    subst hgg
    rw [ev_l3 hA A0 er e1r Hr env, hUeps] at hAeq
    rw [ev_l3 huFn A0 er e1r Hr env] at huFneq
    exact ⟨hAeq, huFneq⟩
  · rintro ⟨hAeq, huFneq⟩
    let er : RankModel δ := ⟨eps0.toZFSet, eps0_toZFSet_mem_ambient hepsδ⟩
    let e1r : RankModel δ := ⟨(eps0 + 1).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet, ← Order.succ_eq_add_one]
      exact hδlim.succ_lt hepsδ⟩
    let Hr : RankModel δ := ⟨inaccTowerGraph h, inaccTowerGraph_mem_ambient h hδlim hKδ⟩
    let env3 := pushEnv Hr (pushEnv e1r (pushEnv er env))
    refine ⟨er, ?_⟩
    rw [eval_q_any (ws_q (ws_c h1 (ws_c h2 (ws_c h3 h4)))) A0 _]
    refine ⟨e1r, ?_⟩
    rw [eval_q_any (ws_c h1 (ws_c h2 (ws_c h3 h4))) A0 _]
    refine ⟨Hr, (eval_c_any h1 (ws_c h2 (ws_c h3 h4)) A0 env3).mpr ⟨?_,
      (eval_c_any h2 (ws_c h3 h4) A0 env3).mpr ⟨?_,
        (eval_c_any h3 h4 A0 env3).mpr ⟨?_, ?_⟩⟩⟩⟩
    · exact (eval_isEps0At_any hδlim hepsδ (ws_varAt (d := d + 3) (k := 2) (by omega))
        (h := h1) A0 env3).mpr (by rw [ev_v2 A0 er e1r Hr env])
    · exact (eval_succAt_any (ws_varAt (d := d + 3) (k := 2) (by omega))
        (ws_varAt (d := d + 3) (k := 1) (by omega)) A0 env3).mpr (by
          rw [ev_v2 A0 er e1r Hr env, ev_v1 A0 e1r Hr (pushEnv er env)]
          exact toZFSet_add_one_eq_insert eps0)
    · exact (eval_isInaccTowerGraphAt_any h hδlim hKδ
        (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 1) (by omega))
        (hws := h3) A0 env3 (by rw [ev_v1 A0 e1r Hr (pushEnv er env)])).mpr
        (by rw [ev_v0 A0 Hr (pushEnv e1r (pushEnv er env))])
    · exact (eval_isGardenLayerWithTowerAt_any h hδlim hKδ
        (ws_varAt (d := d + 3) (k := 0) (by omega)) (ws_varAt (d := d + 3) (k := 2) (by omega))
        (ws_liftBy (n := 3) hA) (ws_liftBy (n := 3) huFn) (hws := h4) A0 env3
        (by rw [ev_v0 A0 Hr (pushEnv e1r (pushEnv er env))])).mpr
        ⟨eps0, le_rfl, by rw [ev_v2 A0 er e1r Hr env],
          by rw [ev_l3 hA A0 er e1r Hr env, hUeps]; exact hAeq,
          by rw [ev_l3 huFn A0 er e1r Hr env]; exact huFneq⟩

end Kether.Garden
