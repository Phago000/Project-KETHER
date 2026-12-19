/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Syntax
public import Mathlib.Data.Nat.Pairing

/-!
# Object-language pairing codes for syntax and minimum binding depth

This file implements the Level II.1.1 pairing-code layer for the Kether object
language.  Variables are mapped to natural numbers (`codeVar`), formulas are
mapped to natural numbers by a tagged `Nat.pair` encoding (`codeFormula`), and
the code is decoded by strong recursion (`decodeFormula`).  We prove that the
encoding is injective, that decoding inverts encoding, and that scope validity
at depth `d` is exactly the bound `minDepth φ ≤ d`.

Every formula has a positive code, and the codes of immediate subformulas are
strictly smaller than the code of their parent.  The tag distinguishes the five
constructors and the code is a pairing code, not a node count: for example the
six-character `zeroFormula` has `zeroFormula.len = 6`.
-/

@[expose] public section

namespace Kether

/-! ## Variables and natural-number indices -/

/-- The unary index with natural-number value `n`. -/
def ofNatIdx : ℕ → Index
  | 0 => .z
  | n + 1 => .s (ofNatIdx n)

/-- The code of a variable: `0` for the free variable and `i.toNat + 1` for a
bound variable. -/
def codeVar : Var → ℕ
  | .x => 0
  | .b i => i.toNat + 1

/-- Decode a variable code. -/
def decodeVar : ℕ → Var
  | 0 => .x
  | n + 1 => .b (ofNatIdx n)

theorem toNat_ofNatIdx (n : ℕ) : (ofNatIdx n).toNat = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNatIdx, Index.toNat, ih]

theorem ofNatIdx_toNat (i : Index) : ofNatIdx i.toNat = i := by
  induction i with
  | z => rfl
  | s i ih => simp [Index.toNat, ofNatIdx, ih]

theorem decodeVar_codeVar (v : Var) : decodeVar (codeVar v) = v := by
  cases v with
  | x => rfl
  | b i => simp [codeVar, decodeVar, ofNatIdx_toNat]

theorem codeVar_decodeVar (n : ℕ) : codeVar (decodeVar n) = n := by
  cases n with
  | zero => rfl
  | succ n => simp [decodeVar, codeVar, toNat_ofNatIdx]

theorem codeVar_injective : Function.Injective codeVar := by
  intro v w h
  cases v with
  | x =>
      cases w with
      | x => rfl
      | b j => simp [codeVar] at h
  | b i =>
      cases w with
      | x => simp [codeVar] at h
      | b j =>
          simp only [codeVar] at h
          have hij : i.toNat = j.toNat := Nat.succ.inj h
          have hIdx : i = j := by
            calc
            i = ofNatIdx i.toNat := (ofNatIdx_toNat i).symm
            _ = ofNatIdx j.toNat := by rw [hij]
            _ = j := ofNatIdx_toNat j
          exact congrArg Var.b hIdx

/-- The canonical prefix encoding of a variable has one symbol more than its
code: `b` contributes the bound-variable marker and `s`/`z` encode the index. -/
private theorem encodeIdx_length_eq (i : Index) : (encodeIdx i).length = i.toNat + 1 := by
  induction i with
  | z => rfl
  | s i ih =>
      simp only [encodeIdx, List.length_cons, Index.toNat, ih]

theorem encodeVar_length_eq (v : Var) : (encodeVar v).length = codeVar v + 1 := by
  cases v with
  | x => rfl
  | b i => simp [encodeVar, codeVar, encodeIdx_length_eq]

theorem wellScopedVar_iff_codeVar_le (d : ℕ) (v : Var) :
    WellScopedVar d v = true ↔ codeVar v ≤ d := by
  cases v with
  | x => simp [WellScopedVar, codeVar]
  | b i =>
      simp only [WellScopedVar, codeVar, decide_eq_true_eq]
      omega

/-! ## Tagged pairing of formula codes -/

/-- Tagged pairing: the tag `t` is stored in the left component of a
`Nat.pair` and the payload `p` in the right component, with an outer `+ 1` so
that every tagged code is nonzero. -/
def tagPair (t p : ℕ) : ℕ := 1 + Nat.pair t p

theorem tagPair_ne_zero (t p : ℕ) : tagPair t p ≠ 0 := by
  unfold tagPair
  omega

theorem tagPair_injective : Function.Injective (fun x : ℕ × ℕ => tagPair x.1 x.2) := by
  rintro ⟨t, p⟩ ⟨t', p'⟩ h
  simp only [tagPair] at h
  have h' : Nat.pair t p = Nat.pair t' p' := by omega
  have hp := Nat.pair_eq_pair.mp h'
  exact Prod.ext hp.1 hp.2

theorem lt_tagPair_right (t p : ℕ) : p < tagPair t p := by
  unfold tagPair
  have h : p ≤ Nat.pair t p := Nat.right_le_pair t p
  omega

theorem left_lt_tagPair_pair (t a b : ℕ) : a < tagPair t (Nat.pair a b) := by
  have h₁ : a ≤ Nat.pair a b := Nat.left_le_pair a b
  have h₂ : Nat.pair a b ≤ Nat.pair t (Nat.pair a b) := Nat.right_le_pair t (Nat.pair a b)
  unfold tagPair
  omega

theorem right_lt_tagPair_pair (t a b : ℕ) : b < tagPair t (Nat.pair a b) := by
  have h₁ : b ≤ Nat.pair a b := Nat.right_le_pair a b
  have h₂ : Nat.pair a b ≤ Nat.pair t (Nat.pair a b) := Nat.right_le_pair t (Nat.pair a b)
  unfold tagPair
  omega

/-- Pairing code of a formula.  The five constructors receive tags `0` through
`4`; binary constructors pair the two subcodes in the payload. -/
def codeFormula : Formula → ℕ
  | .e u v => tagPair 0 (Nat.pair (codeVar u) (codeVar v))
  | .m u v => tagPair 1 (Nat.pair (codeVar u) (codeVar v))
  | .n φ => tagPair 2 (codeFormula φ)
  | .c φ ψ => tagPair 3 (Nat.pair (codeFormula φ) (codeFormula ψ))
  | .q φ => tagPair 4 (codeFormula φ)

theorem codeFormula_ne_zero (φ : Formula) : codeFormula φ ≠ 0 := by
  cases φ <;> exact tagPair_ne_zero _ _

theorem codeFormula_n_lt (φ : Formula) : codeFormula φ < codeFormula (.n φ) := by
  simpa only [codeFormula] using lt_tagPair_right 2 (codeFormula φ)

theorem codeFormula_c_left_lt (φ ψ : Formula) :
    codeFormula φ < codeFormula (.c φ ψ) := by
  simpa only [codeFormula] using
    left_lt_tagPair_pair 3 (codeFormula φ) (codeFormula ψ)

theorem codeFormula_c_right_lt (φ ψ : Formula) :
    codeFormula ψ < codeFormula (.c φ ψ) := by
  simpa only [codeFormula] using
    right_lt_tagPair_pair 3 (codeFormula φ) (codeFormula ψ)

theorem codeFormula_q_lt (φ : Formula) : codeFormula φ < codeFormula (.q φ) := by
  simpa only [codeFormula] using lt_tagPair_right 4 (codeFormula φ)

/-- Minimum binding depth of a formula.  Free variables contribute depth `0`,
bound variables contribute `i.toNat + 1`, and each quantifier consumes one
unit of depth. -/
def minDepth : Formula → ℕ
  | .e u v => max (codeVar u) (codeVar v)
  | .m u v => max (codeVar u) (codeVar v)
  | .n φ => minDepth φ
  | .c φ ψ => max (minDepth φ) (minDepth ψ)
  | .q φ => Nat.pred (minDepth φ)

private theorem pred_le_iff_le_succ (m d : ℕ) : Nat.pred m ≤ d ↔ m ≤ d + 1 := by
  cases m with
  | zero => simp
  | succ m => simp

theorem wellScoped_iff_minDepth_le (d : ℕ) (φ : Formula) :
    WellScoped d φ = true ↔ minDepth φ ≤ d := by
  induction φ generalizing d with
  | e u v =>
      simp [WellScoped, minDepth, wellScopedVar_iff_codeVar_le, Nat.max_le]
  | m u v =>
      simp [WellScoped, minDepth, wellScopedVar_iff_codeVar_le, Nat.max_le]
  | n φ ih => simpa [WellScoped, minDepth] using ih d
  | c φ ψ ihφ ihψ =>
      simp [WellScoped, minDepth, ihφ d, ihψ d, Nat.max_le]
  | q φ ih =>
      rw [WellScoped, minDepth, ih (d + 1)]
      exact (pred_le_iff_le_succ (minDepth φ) d).symm

/-! ## Decoding pairing codes -/

private theorem unpair_fst_le (n : ℕ) : (Nat.unpair n).1 ≤ n := by
  calc
    (Nat.unpair n).1 ≤ Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 :=
      Nat.left_le_pair _ _
    _ = n := Nat.pair_unpair n

private theorem unpair_snd_le (n : ℕ) : (Nat.unpair n).2 ≤ n := by
  calc
    (Nat.unpair n).2 ≤ Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 :=
      Nat.right_le_pair _ _
    _ = n := Nat.pair_unpair n

/-- Decode a formula code by strong recursion on the code.  The outer `+ 1`
is stripped first, the tag is read from `Nat.unpair`, and the payload is
decoded recursively. -/
def decodeFormula : ℕ → Option Formula
  | 0 => none
  | k + 1 =>
      let t := (Nat.unpair k).1
      let p := (Nat.unpair k).2
      match t with
      | 0 => some (.e (decodeVar (Nat.unpair p).1) (decodeVar (Nat.unpair p).2))
      | 1 => some (.m (decodeVar (Nat.unpair p).1) (decodeVar (Nat.unpair p).2))
      | 2 => (decodeFormula p).map .n
      | 3 =>
          match decodeFormula (Nat.unpair p).1, decodeFormula (Nat.unpair p).2 with
          | some φ, some ψ => some (.c φ ψ)
          | _, _ => none
      | 4 => (decodeFormula p).map .q
      | _ => none
termination_by c => c
decreasing_by
  all_goals
    simp_wf
    have h₁ : (Nat.unpair k).2 ≤ k := unpair_snd_le k
    have h₂ : (Nat.unpair (Nat.unpair k).2).1 ≤ (Nat.unpair k).2 :=
      unpair_fst_le (Nat.unpair k).2
    have h₃ : (Nat.unpair (Nat.unpair k).2).2 ≤ (Nat.unpair k).2 :=
      unpair_snd_le (Nat.unpair k).2
    omega

private theorem tagPair_eq_succ_pair (t p : ℕ) :
    tagPair t p = (Nat.pair t p).succ := by
  unfold tagPair
  omega

private theorem decodeFormula_tagPair_zero (a b : ℕ) :
    decodeFormula (tagPair 0 (Nat.pair a b)) =
      some (.e (decodeVar a) (decodeVar b)) := by
  rw [tagPair_eq_succ_pair, decodeFormula.eq_2]
  simp [Nat.unpair_pair]

private theorem decodeFormula_tagPair_one (a b : ℕ) :
    decodeFormula (tagPair 1 (Nat.pair a b)) =
      some (.m (decodeVar a) (decodeVar b)) := by
  rw [tagPair_eq_succ_pair, decodeFormula.eq_2]
  simp [Nat.unpair_pair]

private theorem decodeFormula_tagPair_two (p : ℕ) :
    decodeFormula (tagPair 2 p) = (decodeFormula p).map .n := by
  rw [tagPair_eq_succ_pair, decodeFormula.eq_2]
  simp [Nat.unpair_pair]

private theorem decodeFormula_tagPair_three (a b : ℕ) :
    decodeFormula (tagPair 3 (Nat.pair a b)) =
      match decodeFormula a, decodeFormula b with
      | some φ, some ψ => some (.c φ ψ)
      | _, _ => none := by
  rw [tagPair_eq_succ_pair, decodeFormula.eq_2]
  simp [Nat.unpair_pair]
  rfl

private theorem decodeFormula_tagPair_four (p : ℕ) :
    decodeFormula (tagPair 4 p) = (decodeFormula p).map .q := by
  rw [tagPair_eq_succ_pair, decodeFormula.eq_2]
  simp [Nat.unpair_pair]

theorem decodeFormula_zero : decodeFormula 0 = none :=
  decodeFormula.eq_1

theorem decodeFormula_badTag {t p : ℕ} (ht : 5 ≤ t) :
    decodeFormula (tagPair t p) = none := by
  rcases t with _ | _ | _ | _ | _ | t
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [tagPair_eq_succ_pair, decodeFormula.eq_2]
    simp [Nat.unpair_pair]

theorem decodeFormula_codeFormula (φ : Formula) :
    decodeFormula (codeFormula φ) = some φ := by
  induction φ with
  | e u v =>
      rw [codeFormula, decodeFormula_tagPair_zero, decodeVar_codeVar, decodeVar_codeVar]
  | m u v =>
      rw [codeFormula, decodeFormula_tagPair_one, decodeVar_codeVar, decodeVar_codeVar]
  | n φ ih =>
      rw [codeFormula, decodeFormula_tagPair_two, ih]
      rfl
  | c φ ψ ihφ ihψ =>
      rw [codeFormula, decodeFormula_tagPair_three, ihφ, ihψ]
  | q φ ih =>
      rw [codeFormula, decodeFormula_tagPair_four, ih]
      rfl

theorem codeFormula_of_decodeFormula_eq_some {c : ℕ} {φ : Formula}
    (h : decodeFormula c = some φ) : codeFormula φ = c := by
  revert φ
  induction c using Nat.strong_induction_on with
  | ind c ih =>
      intro φ h
      cases c with
      | zero => simp [decodeFormula_zero] at h
      | succ k =>
          rw [decodeFormula.eq_2] at h
          generalize ht : (Nat.unpair k).1 = t at h
          generalize hp : (Nat.unpair k).2 = p at h
          have hkpair : Nat.pair t p = k := by
            rw [← ht, ← hp]
            exact Nat.pair_unpair k
          dsimp only at h
          rcases t with _ | _ | _ | _ | _ | t
          all_goals simp only [Nat.reduceAdd] at hkpair h ⊢
          · have hφ : φ = .e (decodeVar (Nat.unpair p).1)
                (decodeVar (Nat.unpair p).2) := by
              simpa using h.symm
            subst φ
            rw [codeFormula, codeVar_decodeVar, codeVar_decodeVar, Nat.pair_unpair]
            unfold tagPair
            rw [← hkpair]
            omega
          · have hφ : φ = .m (decodeVar (Nat.unpair p).1)
                (decodeVar (Nat.unpair p).2) := by
              simpa using h.symm
            subst φ
            rw [codeFormula, codeVar_decodeVar, codeVar_decodeVar, Nat.pair_unpair]
            unfold tagPair
            rw [← hkpair]
            omega
          · cases hd : decodeFormula p with
            | none => simp [hd] at h
            | some ψ =>
                simp only [hd, Option.map_some, Option.some.injEq] at h
                have hφ : φ = .n ψ := by simpa using h.symm
                subst φ
                have hp_le : p ≤ k := by
                  calc
                    p ≤ Nat.pair 2 p := Nat.right_le_pair 2 p
                    _ = k := by simpa using hkpair
                have hlt : p < k + 1 := by omega
                rw [codeFormula, ih p hlt hd]
                unfold tagPair
                rw [← hkpair]
                omega
          · cases h1 : decodeFormula (Nat.unpair p).1 with
            | none => simp [h1] at h
            | some ψ₁ =>
                cases h2 : decodeFormula (Nat.unpair p).2 with
                | none => simp [h1, h2] at h
                | some ψ₂ =>
                    simp only [h1, h2, Option.some.injEq] at h
                    have hφ : φ = .c ψ₁ ψ₂ := by simpa using h.symm
                    subst φ
                    have hp_le : p ≤ k := by
                      calc
                        p ≤ Nat.pair 3 p := Nat.right_le_pair 3 p
                        _ = k := by simpa using hkpair
                    have hlt1 : (Nat.unpair p).1 < k + 1 := by
                      have := unpair_fst_le p
                      omega
                    have hlt2 : (Nat.unpair p).2 < k + 1 := by
                      have := unpair_snd_le p
                      omega
                    rw [codeFormula, ih _ hlt1 h1, ih _ hlt2 h2, Nat.pair_unpair p]
                    unfold tagPair
                    rw [← hkpair]
                    omega
          · cases hd : decodeFormula p with
            | none => simp [hd] at h
            | some ψ =>
                simp only [hd, Option.map_some, Option.some.injEq] at h
                have hφ : φ = .q ψ := by simpa using h.symm
                subst φ
                have hp_le : p ≤ k := by
                  calc
                    p ≤ Nat.pair 4 p := Nat.right_le_pair 4 p
                    _ = k := by simpa using hkpair
                have hlt : p < k + 1 := by omega
                rw [codeFormula, ih p hlt hd]
                unfold tagPair
                rw [← hkpair]
                omega
          · simp at h

theorem decodeFormula_eq_some_iff {c : ℕ} {φ : Formula} :
    decodeFormula c = some φ ↔ codeFormula φ = c := by
  constructor
  · exact codeFormula_of_decodeFormula_eq_some
  · intro h
    rw [← h]
    exact decodeFormula_codeFormula φ

theorem codeFormula_injective : Function.Injective codeFormula := by
  intro φ ψ h
  have hφ := decodeFormula_codeFormula φ
  have hψ := decodeFormula_codeFormula ψ
  rw [h] at hφ
  rw [hψ] at hφ
  exact Option.some.inj hφ.symm

/-! ## Directed regression examples -/

/-- Constructor regression: the `e` tag and its variable payload. -/
theorem codeRegression_e : codeFormula (.e (.b (.s .z)) .x) = 37 := by
  decide

/-- Constructor regression: the `m` tag and its variable payload. -/
theorem codeRegression_m : codeFormula (.m (.b (.s .z)) .x) = 38 := by
  decide

/-- Constructor regression: the `n` tag and its subcode payload. -/
theorem codeRegression_n : codeFormula (.n (.e .x .x)) = 8 := by
  decide

/-- Constructor regression: the `c` tag and its paired subcode payload. -/
theorem codeRegression_c : codeFormula (.c (.e .x .x) (.m .x .x)) = 104 := by
  decide

/-- Constructor regression: the `q` tag and its subcode payload. -/
theorem codeRegression_q : codeFormula (.q (.e .x .x)) = 22 := by
  decide

/-- Decoder regression for the `e` constructor. -/
theorem decodeRegression_e :
    decodeFormula 37 = some (.e (.b (.s .z)) .x) := by
  rw [decodeFormula_eq_some_iff]
  decide

/-- Decoder regression for the `m` constructor. -/
theorem decodeRegression_m :
    decodeFormula 38 = some (.m (.b (.s .z)) .x) := by
  rw [decodeFormula_eq_some_iff]
  decide

/-- Decoder regression for the `n` constructor. -/
theorem decodeRegression_n :
    decodeFormula 8 = some (.n (.e .x .x)) := by
  rw [decodeFormula_eq_some_iff]
  decide

/-- Decoder regression for the `c` constructor. -/
theorem decodeRegression_c :
    decodeFormula 104 = some (.c (.e .x .x) (.m .x .x)) := by
  rw [decodeFormula_eq_some_iff]
  decide

/-- Decoder regression for the `q` constructor. -/
theorem decodeRegression_q :
    decodeFormula 22 = some (.q (.e .x .x)) := by
  rw [decodeFormula_eq_some_iff]
  decide

/-- Decoder regression: zero is not a code. -/
theorem codeRegression_decode_zero : decodeFormula 0 = none :=
  decodeFormula_zero

/-- Decoder regression: a tag outside `0..4` is rejected. -/
theorem codeRegression_decode_badTag : decodeFormula 31 = none := by
  have h : (31 : ℕ) = tagPair 5 0 := by decide
  rw [h]
  exact decodeFormula_badTag (by decide)

/-- Character-length regression: the variable `b (s z)` has three symbols, not
two (one bound-variable marker plus two index symbols). -/
theorem codeRegression_encodeVar_length :
    (encodeVar (.b (.s .z))).length = 3 := by
  rw [encodeVar_length_eq]
  decide

/-- Character-length regression: `zeroFormula` has four constructors but six
characters, so `Formula.len` is a character count, not a node count. -/
theorem codeRegression_zeroFormula_len : zeroFormula.len = 6 := by
  decide

/-- Code of `zeroFormula` (the `"nqmbzx"` example from `SPEC.md`). -/
theorem codeRegression_zeroFormula_code : codeFormula zeroFormula = 1684 := by
  decide

/-- Decoding the `zeroFormula` code returns `zeroFormula`. -/
theorem codeRegression_zeroFormula_decode :
    decodeFormula 1684 = some zeroFormula := by
  rw [decodeFormula_eq_some_iff]
  decide

/-- Injectivity regression: different tags give different codes. -/
theorem codeRegression_distinct_tags :
    codeFormula (.e .x .x) ≠ codeFormula (.m .x .x) := by
  decide

/-- Depth regression: `zeroFormula` has minimum binding depth zero. -/
theorem codeRegression_minDepth_zeroFormula : minDepth zeroFormula = 0 := by
  decide

/-- Depth regression: two enclosing quantifiers lower the minimum depth from
three to one. -/
theorem codeRegression_minDepth_nested :
    minDepth (.q (.q (.c (.e (.b (.s (.s .z))) .x) (.m .x .x)))) = 1 := by
  decide

/-! ## Axiom audit -/

#print axioms ofNatIdx
#print axioms codeVar
#print axioms decodeVar
#print axioms tagPair
#print axioms codeFormula
#print axioms minDepth
#print axioms decodeFormula
#print axioms toNat_ofNatIdx
#print axioms ofNatIdx_toNat
#print axioms decodeVar_codeVar
#print axioms codeVar_decodeVar
#print axioms codeVar_injective
#print axioms encodeVar_length_eq
#print axioms wellScopedVar_iff_codeVar_le
#print axioms tagPair_ne_zero
#print axioms tagPair_injective
#print axioms lt_tagPair_right
#print axioms left_lt_tagPair_pair
#print axioms right_lt_tagPair_pair
#print axioms codeFormula_ne_zero
#print axioms codeFormula_n_lt
#print axioms codeFormula_c_left_lt
#print axioms codeFormula_c_right_lt
#print axioms codeFormula_q_lt
#print axioms wellScoped_iff_minDepth_le
#print axioms decodeFormula_zero
#print axioms decodeFormula_badTag
#print axioms decodeFormula_codeFormula
#print axioms codeFormula_of_decodeFormula_eq_some
#print axioms decodeFormula_eq_some_iff
#print axioms codeFormula_injective
#print axioms codeRegression_e
#print axioms codeRegression_m
#print axioms codeRegression_n
#print axioms codeRegression_c
#print axioms codeRegression_q
#print axioms decodeRegression_e
#print axioms decodeRegression_m
#print axioms decodeRegression_n
#print axioms decodeRegression_c
#print axioms decodeRegression_q
#print axioms codeRegression_decode_zero
#print axioms codeRegression_decode_badTag
#print axioms codeRegression_encodeVar_length
#print axioms codeRegression_zeroFormula_len
#print axioms codeRegression_zeroFormula_code
#print axioms codeRegression_zeroFormula_decode
#print axioms codeRegression_distinct_tags
#print axioms codeRegression_minDepth_zeroFormula
#print axioms codeRegression_minDepth_nested

end Kether
