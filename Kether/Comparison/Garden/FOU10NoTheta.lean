/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.Grothendieck
public import Kether.Comparison.Garden.KnuthUp
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# The 10-character `{=, ∈, U}` benchmark without `Θ`

This file defines the `Θ`-free 10-character de Bruijn prefix language over
`{=, ∈, U}`, evaluates it over the Garden ambient domain
`(gardenAmbientU h, ∈, gardenUFnAt h eps0)`, and establishes candidate finiteness,
the compactness triple for `FOUNoThetaStep`, and the ten-step value
`FOU10_NoTheta`.
-/

@[expose] public section

namespace Kether.Garden

/-! ## 10-character `{=, ∈, U}` de Bruijn prefix syntax -/

/-- A unary numeral index for bound-variable constants. -/
inductive FOUIndex : Type
  | z : FOUIndex
  | s : FOUIndex → FOUIndex
  deriving DecidableEq, Repr

namespace FOUIndex

/-- The finite value of an index. -/
def toNat : FOUIndex → ℕ
  | .z => 0
  | .s i => i.toNat + 1

end FOUIndex

/-- Terms of the `Θ`-free language: a variable, a numeral constant, and unary `U`. -/
inductive FOUTerm : Type
  | x : FOUTerm
  | b : FOUIndex → FOUTerm
  | u : FOUTerm → FOUTerm
  deriving DecidableEq, Repr

/-- Formulas: equality, membership, negation, conjunction, and existential quantification. -/
inductive FOUFormula : Type
  | e : FOUTerm → FOUTerm → FOUFormula
  | m : FOUTerm → FOUTerm → FOUFormula
  | n : FOUFormula → FOUFormula
  | c : FOUFormula → FOUFormula → FOUFormula
  | q : FOUFormula → FOUFormula
  deriving DecidableEq, Repr

/-- The ten-character alphabet of the `Θ`-free prefix language. -/
def fouAlphabetSet : Finset Char :=
  {'x', 'b', 's', 'z', 'u', 'e', 'm', 'n', 'c', 'q'}

/-- The alphabet has exactly ten letters. -/
theorem fouAlphabetSet_card : fouAlphabetSet.card = 10 := by decide

/-- Prefix code of a unary index. -/
def encodeFOUIdx : FOUIndex → List Char
  | .z => ['z']
  | .s i => 's' :: encodeFOUIdx i

/-- Prefix code of a term. -/
def encodeFOUTerm : FOUTerm → List Char
  | .x => ['x']
  | .b i => 'b' :: encodeFOUIdx i
  | .u t => 'u' :: encodeFOUTerm t

namespace FOUFormula

/-- Prefix code of a formula. -/
def encode : FOUFormula → List Char
  | .e t₁ t₂ => 'e' :: encodeFOUTerm t₁ ++ encodeFOUTerm t₂
  | .m t₁ t₂ => 'm' :: encodeFOUTerm t₁ ++ encodeFOUTerm t₂
  | .n φ => 'n' :: encode φ
  | .c φ ψ => 'c' :: encode φ ++ encode ψ
  | .q φ => 'q' :: encode φ

/-- The length of a formula's prefix code. -/
def len (φ : FOUFormula) : ℕ := φ.encode.length

end FOUFormula

/-- The scope of a term: `d` is the number of active quantifiers. -/
def WellScopedFOUTerm (d : ℕ) : FOUTerm → Bool
  | .x => true
  | .b i => decide (i.toNat < d)
  | .u t => WellScopedFOUTerm d t

/-- The scope of a formula: quantifiers add one bound variable. -/
def WellScopedFOU (d : ℕ) : FOUFormula → Bool
  | .e t₁ t₂ => WellScopedFOUTerm d t₁ && WellScopedFOUTerm d t₂
  | .m t₁ t₂ => WellScopedFOUTerm d t₁ && WellScopedFOUTerm d t₂
  | .n φ => WellScopedFOU d φ
  | .c φ ψ => WellScopedFOU d φ && WellScopedFOU d ψ
  | .q φ => WellScopedFOU (d + 1) φ

/-- The set of formulas whose code has length at most `n`. -/
def fouFormulasLe (n : ℕ) : Set FOUFormula := {φ | φ.len ≤ n}

private theorem isPrefix_cons_iff {α : Type} {a : α} {as bs : List α} :
    (a :: as) <+: (a :: bs) ↔ as <+: bs := by
  constructor
  · rintro ⟨t, ht⟩
    simp only [List.cons_append, List.cons.injEq] at ht
    exact ⟨t, ht.2⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by simp [ht]⟩

private theorem not_prefix_append_false {α : Type} {a b c d : List α}
    (h : (a ++ c) <+: (b ++ d)) (hab : ¬ a <+: b) (hba : ¬ b <+: a) : False := by
  rcases h with ⟨t, ht⟩
  induction a generalizing b t with
  | nil => exact hab ⟨b, by simp⟩
  | cons x xs ih =>
      cases b with
      | nil => exact hba ⟨x :: xs, by simp⟩
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at ht
          rcases ht with ⟨rfl, ht⟩
          refine ih (b := ys) ?_ ?_ t ht
          · intro hp
            exact hab (isPrefix_cons_iff.2 hp)
          · intro hp
            exact hba (isPrefix_cons_iff.2 hp)

/-- Index codes are prefix-free. -/
theorem fouEncodeIdx_prefix_inj : ∀ i j : FOUIndex,
    encodeFOUIdx i <+: encodeFOUIdx j → i = j
  | .z, .z, _ => rfl
  | .z, .s _, h => by simp [encodeFOUIdx] at h
  | .s _, .z, h => by simp [encodeFOUIdx] at h
  | .s i, .s j, h => by
      apply congrArg FOUIndex.s
      exact fouEncodeIdx_prefix_inj i j (by simpa [encodeFOUIdx] using h)

/-- Term codes are prefix-free. -/
theorem fouEncodeTerm_prefix_inj : ∀ t₁ t₂ : FOUTerm,
    encodeFOUTerm t₁ <+: encodeFOUTerm t₂ → t₁ = t₂
  | .x, .x, _ => rfl
  | .x, .b _, h => by simp [encodeFOUTerm] at h
  | .x, .u _, h => by simp [encodeFOUTerm] at h
  | .b _, .x, h => by simp [encodeFOUTerm] at h
  | .b i, .b j, h => by
      apply congrArg FOUTerm.b
      exact fouEncodeIdx_prefix_inj i j (by simpa [encodeFOUTerm] using h)
  | .b _, .u _, h => by simp [encodeFOUTerm] at h
  | .u _, .x, h => by simp [encodeFOUTerm] at h
  | .u _, .b _, h => by simp [encodeFOUTerm] at h
  | .u t, .u s, h => by
      apply congrArg FOUTerm.u
      exact fouEncodeTerm_prefix_inj t s (by simpa [encodeFOUTerm] using h)

private theorem term_append_prefix_eq {t₁ t₂ : FOUTerm} {u v : List Char}
    (h : (encodeFOUTerm t₁ ++ u) <+: (encodeFOUTerm t₂ ++ v)) : t₁ = t₂ := by
  by_cases hpre : encodeFOUTerm t₁ <+: encodeFOUTerm t₂
  · exact fouEncodeTerm_prefix_inj t₁ t₂ hpre
  · have hrev : ¬ encodeFOUTerm t₂ <+: encodeFOUTerm t₁ := by
      intro hp
      apply hpre
      have heq := fouEncodeTerm_prefix_inj t₂ t₁ hp
      exact ⟨[], by simp [heq]⟩
    exact False.elim (not_prefix_append_false h hpre hrev)

private theorem fouEncode_append_eq_aux : ∀ (n : ℕ) (φ ψ : FOUFormula) (u v : List Char),
    φ.len + ψ.len ≤ n → φ.encode ++ u = ψ.encode ++ v → φ = ψ := by
  intro n
  induction n with
  | zero =>
      intro φ ψ u v hle _
      cases φ <;> cases ψ <;> simp [FOUFormula.len, FOUFormula.encode] at hle
  | succ n ih =>
      intro φ ψ u v hle hv
      cases φ with
      | e t₁ t₂ =>
          cases ψ with
          | e s₁ s₂ =>
              simp only [FOUFormula.encode, List.cons_append, List.cons.injEq,
                List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              have ht₁ : t₁ = s₁ := term_append_prefix_eq
                (u := encodeFOUTerm t₂ ++ u) (v := encodeFOUTerm s₂ ++ v)
                ⟨[], by simpa using hv⟩
              subst ht₁
              have htail : encodeFOUTerm t₂ ++ u = encodeFOUTerm s₂ ++ v := by
                simpa using hv
              have ht₂ : t₂ = s₂ := term_append_prefix_eq
                (u := u) (v := v) ⟨[], by simpa using htail⟩
              subst ht₂
              rfl
          | m _ _ => simp [FOUFormula.encode] at hv
          | n _ => simp [FOUFormula.encode] at hv
          | c _ _ => simp [FOUFormula.encode] at hv
          | q _ => simp [FOUFormula.encode] at hv
      | m t₁ t₂ =>
          cases ψ with
          | e _ _ => simp [FOUFormula.encode] at hv
          | m s₁ s₂ =>
              simp only [FOUFormula.encode, List.cons_append, List.cons.injEq,
                List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              have ht₁ : t₁ = s₁ := term_append_prefix_eq
                (u := encodeFOUTerm t₂ ++ u) (v := encodeFOUTerm s₂ ++ v)
                ⟨[], by simpa using hv⟩
              subst ht₁
              have htail : encodeFOUTerm t₂ ++ u = encodeFOUTerm s₂ ++ v := by
                simpa using hv
              have ht₂ : t₂ = s₂ := term_append_prefix_eq
                (u := u) (v := v) ⟨[], by simpa using htail⟩
              subst ht₂
              rfl
          | n _ => simp [FOUFormula.encode] at hv
          | c _ _ => simp [FOUFormula.encode] at hv
          | q _ => simp [FOUFormula.encode] at hv
      | n a =>
          cases ψ with
          | e _ _ => simp [FOUFormula.encode] at hv
          | m _ _ => simp [FOUFormula.encode] at hv
          | n b =>
              simp only [FOUFormula.encode, List.cons_append, List.cons.injEq] at hv
              rcases hv with ⟨_, hv⟩
              have hle'' : a.len + b.len ≤ n := by
                simp only [FOUFormula.len, FOUFormula.encode, List.length_cons] at hle ⊢
                omega
              exact congrArg FOUFormula.n (ih a b u v hle'' hv)
          | c _ _ => simp [FOUFormula.encode] at hv
          | q _ => simp [FOUFormula.encode] at hv
      | c a b =>
          cases ψ with
          | e _ _ => simp [FOUFormula.encode] at hv
          | m _ _ => simp [FOUFormula.encode] at hv
          | n _ => simp [FOUFormula.encode] at hv
          | c c d =>
              simp only [FOUFormula.encode, List.cons_append, List.cons.injEq,
                List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              have hle1 : a.len + c.len ≤ n := by
                simp only [FOUFormula.len, FOUFormula.encode, List.length_cons,
                  List.length_append] at hle ⊢
                omega
              have hac : a = c :=
                ih a c (FOUFormula.encode b ++ u) (FOUFormula.encode d ++ v) hle1 hv
              subst hac
              have htail : FOUFormula.encode b ++ u = FOUFormula.encode d ++ v := by
                simpa using hv
              have hle2 : b.len + d.len ≤ n := by
                simp only [FOUFormula.len, FOUFormula.encode, List.length_cons,
                  List.length_append] at hle ⊢
                omega
              exact congrArg (FOUFormula.c a) (ih b d u v hle2 htail)
          | q _ => simp [FOUFormula.encode] at hv
      | q a =>
          cases ψ with
          | e _ _ => simp [FOUFormula.encode] at hv
          | m _ _ => simp [FOUFormula.encode] at hv
          | n _ => simp [FOUFormula.encode] at hv
          | c _ _ => simp [FOUFormula.encode] at hv
          | q b =>
              simp only [FOUFormula.encode, List.cons_append, List.cons.injEq] at hv
              rcases hv with ⟨_, hv⟩
              have hle'' : a.len + b.len ≤ n := by
                simp only [FOUFormula.len, FOUFormula.encode, List.length_cons] at hle ⊢
                omega
              exact congrArg FOUFormula.q (ih a b u v hle'' hv)

/-- Formula codes are prefix-free: if one code is a prefix of another, the formulas agree. -/
theorem fouEncode_prefix_inj : ∀ φ ψ : FOUFormula,
    φ.encode <+: ψ.encode → φ = ψ := by
  intro φ ψ h
  rcases h with ⟨t, ht⟩
  exact fouEncode_append_eq_aux (φ.len + ψ.len) φ ψ t [] le_rfl (by simpa using ht)

/-- Formula encoding is injective. -/
theorem fouEncode_injective : Function.Injective FOUFormula.encode := by
  intro φ ψ h
  exact fouEncode_prefix_inj φ ψ ⟨[], by simp [h]⟩

private theorem encodeFOUIdx_mem_alphabet {i : FOUIndex} {c : Char}
    (hc : c ∈ encodeFOUIdx i) : c ∈ fouAlphabetSet := by
  induction i with
  | z =>
      have hc : c = 'z' := by simpa [encodeFOUIdx] using hc
      rw [hc]
      simp [fouAlphabetSet]
  | s i ih =>
      simp only [encodeFOUIdx, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [fouAlphabetSet]
      · exact ih hc

private theorem encodeFOUTerm_mem_alphabet {t : FOUTerm} {c : Char}
    (hc : c ∈ encodeFOUTerm t) : c ∈ fouAlphabetSet := by
  induction t with
  | x =>
      have hc : c = 'x' := by simpa [encodeFOUTerm] using hc
      rw [hc]
      simp [fouAlphabetSet]
  | b i =>
      simp only [encodeFOUTerm, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [fouAlphabetSet]
      · exact encodeFOUIdx_mem_alphabet hc
  | u t ih =>
      simp only [encodeFOUTerm, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [fouAlphabetSet]
      · exact ih hc

/-- Every character of a formula code belongs to the ten-letter alphabet. -/
theorem fouEncode_mem_alphabet (φ : FOUFormula) {c : Char}
    (hc : c ∈ φ.encode) : c ∈ fouAlphabetSet := by
  induction φ with
  | e t₁ t₂ =>
      simp only [FOUFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with hc | hc
      · rcases hc with hc | hc
        · rw [hc]; simp [fouAlphabetSet]
        · exact encodeFOUTerm_mem_alphabet hc
      · exact encodeFOUTerm_mem_alphabet hc
  | m t₁ t₂ =>
      simp only [FOUFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with hc | hc
      · rcases hc with hc | hc
        · rw [hc]; simp [fouAlphabetSet]
        · exact encodeFOUTerm_mem_alphabet hc
      · exact encodeFOUTerm_mem_alphabet hc
  | n φ ih =>
      simp only [FOUFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [fouAlphabetSet]
      · exact ih hc
  | c φ ψ ihφ ihψ =>
      simp only [FOUFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with hc | hc
      · rcases hc with hc | hc
        · rw [hc]; simp [fouAlphabetSet]
        · exact ihφ hc
      · exact ihψ hc
  | q φ ih =>
      simp only [FOUFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [fouAlphabetSet]
      · exact ih hc

/-- Every term code is nonempty. -/
theorem one_le_encodeFOUTerm_len (t : FOUTerm) : 1 ≤ (encodeFOUTerm t).length := by
  induction t <;> simp [encodeFOUTerm]

/-- Every formula code has length at least three. -/
theorem three_le_fouLen (φ : FOUFormula) : 3 ≤ φ.len := by
  induction φ with
  | e t₁ t₂ =>
      have h1 := one_le_encodeFOUTerm_len t₁
      have h2 := one_le_encodeFOUTerm_len t₂
      simp only [FOUFormula.len, FOUFormula.encode, List.length_cons, List.length_append]
      omega
  | m t₁ t₂ =>
      have h1 := one_le_encodeFOUTerm_len t₁
      have h2 := one_le_encodeFOUTerm_len t₂
      simp only [FOUFormula.len, FOUFormula.encode, List.length_cons, List.length_append]
      omega
  | n φ ih =>
      simp only [FOUFormula.len] at ih ⊢
      simp only [FOUFormula.encode, List.length_cons]
      omega
  | c φ ψ ihφ ihψ =>
      simp only [FOUFormula.len] at ihφ ihψ ⊢
      simp only [FOUFormula.encode, List.length_cons, List.length_append]
      omega
  | q φ ih =>
      simp only [FOUFormula.len] at ih ⊢
      simp only [FOUFormula.encode, List.length_cons]
      omega

private def fouStringsLe : ℕ → Finset (List Char)
  | 0 => {[]}
  | n + 1 =>
      fouStringsLe n ∪
        (fouStringsLe n).biUnion (fun s => fouAlphabetSet.image (fun c => c :: s))

private theorem mem_fouStringsLe {n : ℕ} {s : List Char} :
    s ∈ fouStringsLe n ↔ (∀ c ∈ s, c ∈ fouAlphabetSet) ∧ s.length ≤ n := by
  induction n generalizing s with
  | zero =>
      simp only [fouStringsLe, Finset.mem_singleton]
      constructor
      · intro hs
        subst hs
        simp
      · rintro ⟨_, hlen⟩
        exact List.length_eq_zero_iff.mp (by omega)
  | succ n ih =>
      simp only [fouStringsLe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro h
        rcases h with h | ⟨t, ht, c, hc, rfl⟩
        · exact ⟨(ih.mp h).1, by have := (ih.mp h).2; omega⟩
        · refine ⟨?_, ?_⟩
          · intro d hd
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd
            · exact hc
            · exact (ih.mp ht).1 d hd
          · simp only [List.length_cons]
            have := (ih.mp ht).2
            omega
      · rintro ⟨halpha, hlen⟩
        cases s with
        | nil =>
            left
            exact ih.mpr ⟨by simp, by simp⟩
        | cons c t =>
            right
            refine ⟨t, ?_, c, halpha c (by simp), rfl⟩
            apply ih.mpr
            constructor
            · intro d hd
              exact halpha d (by simp [hd])
            · simp only [List.length_cons] at hlen
              omega

/-- There are only finitely many formulas with code length at most `n`. -/
theorem finite_fouFormulasLe (n : ℕ) : (fouFormulasLe n).Finite := by
  have hlist : ((fouStringsLe n : Finset (List Char)) : Set (List Char)).Finite :=
    Finset.finite_toSet _
  have hpre : (FOUFormula.encode ⁻¹' ((fouStringsLe n : Finset (List Char)) : Set _)).Finite :=
    hlist.preimage (by
      intro φ _ ψ _ h
      exact fouEncode_injective h)
  refine hpre.subset ?_
  intro φ hφ
  exact (mem_fouStringsLe).2 ⟨fun c hc => fouEncode_mem_alphabet φ hc, hφ⟩

/-! ## Semantics over `(gardenAmbientU h, ∈, gardenUFnAt h eps0)` -/

/-- `ω₀` lies strictly below the ambient Garden ordinal `kappaEps0 h`. -/
theorem omega0_lt_kappaEps0 (h : ∃ κ : Ordinal.{0}, TI κ) :
    Ordinal.omega0 < kappaEps0 h := by
  have heps : eps0 < leastTI h := lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h)
  have hcard : (kappaEps0 h).card.IsInaccessible := by
    rw [← inaccOrd_eps0_eq_kappaEps0 h]
    exact inaccOrd_card_isInaccessible_all h eps0 heps
  exact Grothendieck.omega0_lt_of_card_inaccessible hcard

/-- Every finite von Neumann ordinal belongs to `gardenAmbientU h`. -/
theorem vnNat_mem_gardenAmbientU (h : ∃ κ : Ordinal.{0}, TI κ) (k : ℕ) :
    vnNat.{0} k ∈ gardenAmbientU h :=
  vnNat_mem_vonNeumann_of_omega0_le (le_of_lt (omega0_lt_kappaEps0 h)) k

/-- Evaluation of a well-scoped term over `(gardenAmbientU h, ∈, gardenUFnAt h eps0)`. -/
noncomputable def FOUNoThetaEvalTerm (h : ∃ κ : Ordinal.{0}, TI κ) {d : ℕ} :
    (t : FOUTerm) → WellScopedFOUTerm d t = true →
      ZFSet.{0} → (Fin d → ZFSet.{0}) → ZFSet.{0}
  | .x, _, a, _ => a
  | .b i, ht, _, env => env ⟨i.toNat, of_decide_eq_true ht⟩
  | .u t, ht, a, env => gardenUFnAt h eps0 (FOUNoThetaEvalTerm h t ht a env)

/-- Evaluation of a well-scoped formula over `(gardenAmbientU h, ∈, gardenUFnAt h eps0)`. -/
noncomputable def FOUNoThetaEval (h : ∃ κ : Ordinal.{0}, TI κ) {d : ℕ} :
    (φ : FOUFormula) → WellScopedFOU d φ = true →
      ZFSet.{0} → (Fin d → ZFSet.{0}) → Prop
  | .e t₁ t₂, hws, a, env =>
      FOUNoThetaEvalTerm h t₁ ((Bool.and_eq_true _ _).mp hws).1 a env =
        FOUNoThetaEvalTerm h t₂ ((Bool.and_eq_true _ _).mp hws).2 a env
  | .m t₁ t₂, hws, a, env =>
      FOUNoThetaEvalTerm h t₁ ((Bool.and_eq_true _ _).mp hws).1 a env ∈
        FOUNoThetaEvalTerm h t₂ ((Bool.and_eq_true _ _).mp hws).2 a env
  | .n φ, hws, a, env => ¬ FOUNoThetaEval h φ hws a env
  | .c φ ψ, hws, a, env =>
      FOUNoThetaEval h φ ((Bool.and_eq_true _ _).mp hws).1 a env ∧
        FOUNoThetaEval h ψ ((Bool.and_eq_true _ _).mp hws).2 a env
  | .q φ, hws, a, env =>
      ∃ y ∈ gardenAmbientU h, FOUNoThetaEval h φ hws a (pushEnv y env)

/-- Term evaluation stays inside `gardenAmbientU h` when inputs lie in `gardenAmbientU h`. -/
theorem fouNoThetaEvalTerm_mem (h : ∃ κ : Ordinal.{0}, TI κ) {d : ℕ} (t : FOUTerm)
    (ht : WellScopedFOUTerm d t = true) {a : ZFSet.{0}} (ha : a ∈ gardenAmbientU h)
    {env : Fin d → ZFSet.{0}} (henv : ∀ i, env i ∈ gardenAmbientU h) :
    FOUNoThetaEvalTerm h t ht a env ∈ gardenAmbientU h := by
  induction t with
  | x => exact ha
  | b i => exact henv ⟨i.toNat, of_decide_eq_true ht⟩
  | u t _ => exact gardenUFnAt_mem_ambient h _

/-- Term evaluation does not depend on the proof of well-scopedness. -/
theorem fouNoThetaEvalTerm_proof_irrel (h : ∃ κ : Ordinal.{0}, TI κ) {d : ℕ} (t : FOUTerm)
    (h₁ h₂ : WellScopedFOUTerm d t = true) (a : ZFSet.{0}) (env : Fin d → ZFSet.{0}) :
    FOUNoThetaEvalTerm h t h₁ a env = FOUNoThetaEvalTerm h t h₂ a env := by
  induction t with
  | x => rfl
  | b i => exact congrArg env (Fin.ext rfl)
  | u t ih => exact congrArg (gardenUFnAt h eps0) (ih h₁ h₂)

/-- Formula evaluation does not depend on the proof of well-scopedness. -/
theorem fouNoThetaEval_proof_irrel (h : ∃ κ : Ordinal.{0}, TI κ) {d : ℕ} (φ : FOUFormula)
    (h₁ h₂ : WellScopedFOU d φ = true) (a : ZFSet.{0}) (env : Fin d → ZFSet.{0}) :
    FOUNoThetaEval h φ h₁ a env ↔ FOUNoThetaEval h φ h₂ a env := by
  induction φ generalizing d <;> simp only [FOUNoThetaEval]

/-! ## Naming, candidate finiteness, step function, and `FOU10_NoTheta` -/

/-- A closed formula names `k` when its truth set in `gardenAmbientU h` is `{vnNat k}`. -/
def FOUNoThetaName (h : ∃ κ : Ordinal.{0}, TI κ) (φ : FOUFormula) (k : ℕ) : Prop :=
  ∃ hws : WellScopedFOU 0 φ = true,
    ∀ a ∈ gardenAmbientU h, FOUNoThetaEval h φ hws a Fin.elim0 ↔ a = vnNat.{0} k

/-- Uniqueness of the number named by a formula. -/
theorem fouNoThetaName_unique (h : ∃ κ : Ordinal.{0}, TI κ) (φ : FOUFormula) :
    Set.Subsingleton {k : ℕ | FOUNoThetaName h φ k} := by
  intro k hk l hl
  rcases hk with ⟨hwk, Hk⟩
  rcases hl with ⟨hwl, Hl⟩
  have hkMem : vnNat.{0} k ∈ gardenAmbientU h := vnNat_mem_gardenAmbientU h k
  have hEk : FOUNoThetaEval h φ hwk (vnNat.{0} k) Fin.elim0 := (Hk _ hkMem).2 rfl
  have hEl : FOUNoThetaEval h φ hwl (vnNat.{0} k) Fin.elim0 :=
    (fouNoThetaEval_proof_irrel h φ hwk hwl _ _).1 hEk
  exact vnNat_injective ((Hl _ hkMem).1 hEl)

/-- The numbers named by formulas whose code length is at most `n`. -/
def FOUNoThetaCandidates (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) : Set ℕ :=
  {k | ∃ φ : FOUFormula, φ.len ≤ n ∧ FOUNoThetaName h φ k}

/-- Only finitely many numbers are named by formulas of bounded length. -/
theorem finite_fouNoThetaCandidates (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) :
    (FOUNoThetaCandidates h n).Finite := by
  have hfin : (⋃ φ ∈ fouFormulasLe n, {k : ℕ | FOUNoThetaName h φ k}).Finite :=
    (finite_fouFormulasLe n).biUnion
      (fun φ _ => Set.Subsingleton.finite (fouNoThetaName_unique h φ))
  refine hfin.subset ?_
  intro k hk
  rcases hk with ⟨φ, hlen, hname⟩
  simp only [Set.mem_iUnion]
  exact ⟨φ, hlen, hname⟩

/-- The `Θ`-free benchmark step at code bound `n`. -/
noncomputable def FOUNoThetaStep (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) : ℕ :=
  1 + sSup (insert 0 (FOUNoThetaCandidates h n))

/-- Every step value is at least one. -/
theorem one_le_fouNoThetaStep (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) :
    1 ≤ FOUNoThetaStep h n := by
  unfold FOUNoThetaStep
  omega

/-- Every named value at length bound `n` is strictly below the benchmark step. -/
theorem lt_fouNoThetaStep_of_name (h : ∃ κ : Ordinal.{0}, TI κ) {n k : ℕ}
    (φ : FOUFormula) (hlen : φ.len ≤ n) (hname : FOUNoThetaName h φ k) :
    k < FOUNoThetaStep h n := by
  have hfin : (insert 0 (FOUNoThetaCandidates h n)).Finite :=
    (finite_fouNoThetaCandidates h n).insert 0
  have hk : k ∈ insert 0 (FOUNoThetaCandidates h n) := Or.inr ⟨φ, hlen, hname⟩
  have hle : k ≤ sSup (insert 0 (FOUNoThetaCandidates h n)) :=
    le_csSup hfin.bddAbove hk
  unfold FOUNoThetaStep
  omega

/-- A step is at most `m` iff every candidate (including the padding zero) is below `m`. -/
theorem fouNoThetaStep_le_iff (h : ∃ κ : Ordinal.{0}, TI κ) (n m : ℕ) :
    FOUNoThetaStep h n ≤ m ↔ ∀ k ∈ insert 0 (FOUNoThetaCandidates h n), k < m := by
  let S := insert 0 (FOUNoThetaCandidates h n)
  have hfin : S.Finite := (finite_fouNoThetaCandidates h n).insert 0
  have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
  constructor
  · intro hle k hk
    have hk' : k ≤ sSup S := le_csSup hfin.bddAbove hk
    unfold FOUNoThetaStep at hle
    change 1 + sSup S ≤ m at hle
    omega
  · intro hlt
    have h0 : 0 < m := hlt 0 (Or.inl rfl)
    have hsup : sSup S ≤ m - 1 := by
      apply csSup_le hne
      intro k hk
      have hk' : k < m := hlt k hk
      omega
    unfold FOUNoThetaStep
    change 1 + sSup S ≤ m
    omega

/-- The predecessor of a step is zero or is itself a named candidate. -/
theorem pred_fouNoThetaStep_eq_zero_or_mem (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) :
    FOUNoThetaStep h n - 1 = 0 ∨ FOUNoThetaStep h n - 1 ∈ FOUNoThetaCandidates h n := by
  let S := insert 0 (FOUNoThetaCandidates h n)
  have hfin : S.Finite := (finite_fouNoThetaCandidates h n).insert 0
  have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
  have hstep : FOUNoThetaStep h n - 1 = sSup S := by
    unfold FOUNoThetaStep
    change 1 + sSup S - 1 = sSup S
    omega
  rw [hstep]
  by_cases hzero : sSup S = 0
  · exact Or.inl hzero
  · right
    have hmem : sSup S ∈ S := Nat.sSup_mem hne hfin.bddAbove
    rcases hmem with h0 | hc
    · exact False.elim (hzero h0)
    · exact hc

/-- The benchmark step is monotone in the code-length bound. -/
theorem fouNoThetaStep_mono (h : ∃ κ : Ordinal.{0}, TI κ) {n m : ℕ} (hnm : n ≤ m) :
    FOUNoThetaStep h n ≤ FOUNoThetaStep h m := by
  rw [fouNoThetaStep_le_iff]
  intro k hk
  rcases hk with hk0 | hk
  · rw [hk0]
    exact one_le_fouNoThetaStep h m
  · rcases hk with ⟨φ, hlen, hname⟩
    exact lt_fouNoThetaStep_of_name h φ (le_trans hlen hnm) hname

/-- The ten-step `Θ`-free benchmark starting from `hyper10`. -/
noncomputable def FOU10_NoTheta (h : ∃ κ : Ordinal.{0}, TI κ) : ℕ :=
  (FOUNoThetaStep h)^[10] hyper10

/-- `FOU10_NoTheta` is at least one. -/
theorem one_le_fou10_noTheta (h : ∃ κ : Ordinal.{0}, TI κ) :
    1 ≤ FOU10_NoTheta h := by
  unfold FOU10_NoTheta
  rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply']
  exact one_le_fouNoThetaStep h _

end Kether.Garden
