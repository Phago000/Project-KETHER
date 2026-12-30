/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Codes for the original language symbols

The original four-tuple presentation of the symbols is encoded by a prime
factorisation coding.  Injectivity on symbol lists is obtained by reading the
multiplicities at `2` (the length) and at the increasing sequence of primes
`3, 5, 7, …` (the list entries).
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section

namespace Kether.Garden

open Nat

/-- The `k`-th prime number, with `nthPrime 0 = 2`. -/
noncomputable def nthPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime k

theorem nthPrime_zero : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two

theorem nthPrime_one : nthPrime 1 = 3 := Nat.nth_prime_one_eq_three

theorem nthPrime_prime (k : ℕ) : Nat.Prime (nthPrime k) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem nthPrime_injective : Function.Injective nthPrime :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

private theorem nthPrime_succ_ne_two (k : ℕ) : nthPrime (k + 1) ≠ 2 := by
  intro h
  have hlt := nthPrime_strictMono (show 0 < k + 1 by omega)
  rw [nthPrime_zero, h] at hlt
  exact lt_irrefl 2 hlt

private theorem factor_gcd_pow_prime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (x : ℕ) :
    (q ^ x).factorization p = if q = p then x else 0 := by
  by_cases h : q = p
  · subst h
    simpa using (Nat.factorization_pow_self (p := q) (n := x) hp)
  · rw [ite_eq_right h]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hd' : p ∣ q := hp.dvd_of_dvd_pow hd
    exact h ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd').symm

/-- The prime-factor product attached to a list of exponents. -/
noncomputable def origEncodeProd : ℕ → List ℕ → ℕ
  | _, [] => 1
  | k, x :: xs => nthPrime (k + 1) ^ x * origEncodeProd (k + 1) xs

/-- The original code of a list of natural numbers. -/
noncomputable def origEncode (a : List ℕ) : ℕ :=
  2 ^ a.length * origEncodeProd 0 a - 1

private theorem origEncodeProd_pos (k : ℕ) (xs : List ℕ) : 0 < origEncodeProd k xs := by
  induction xs generalizing k with
  | nil => simp [origEncodeProd]
  | cons x xs ih =>
      simp only [origEncodeProd]
      exact Nat.mul_pos (Nat.pow_pos (nthPrime_prime (k + 1)).pos) (ih (k + 1))

private theorem origEncodeProd_ne_zero (k : ℕ) (xs : List ℕ) : origEncodeProd k xs ≠ 0 :=
  Nat.ne_of_gt (origEncodeProd_pos k xs)

theorem origEncode_succ (a : List ℕ) :
    origEncode a + 1 = 2 ^ a.length * origEncodeProd 0 a := by
  unfold origEncode
  have h : 0 < 2 ^ a.length * origEncodeProd 0 a :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (origEncodeProd_pos 0 a)
  omega

private theorem origEncodeProd_factorization_two (k : ℕ) (xs : List ℕ) :
    (origEncodeProd k xs).factorization 2 = 0 := by
  induction xs generalizing k with
  | nil => simp [origEncodeProd]
  | cons x xs ih =>
      simp only [origEncodeProd]
      rw [Nat.factorization_mul (pow_ne_zero x (nthPrime_prime (k + 1)).ne_zero)
        (origEncodeProd_ne_zero (k + 1) xs), add_apply]
      rw [factor_gcd_pow_prime Nat.prime_two (nthPrime_prime (k + 1)) x,
        ite_eq_right (nthPrime_succ_ne_two k), zero_add, ih (k + 1)]

private theorem origEncodeProd_factorization_eq_zero (k : ℕ) (xs : List ℕ) {p : ℕ}
    (hp : Nat.Prime p) (h : ∀ i < xs.length, nthPrime (k + i + 1) ≠ p) :
    (origEncodeProd k xs).factorization p = 0 := by
  induction xs generalizing k with
  | nil => simp [origEncodeProd]
  | cons x xs ih =>
      simp only [origEncodeProd]
      rw [Nat.factorization_mul (pow_ne_zero x (nthPrime_prime (k + 1)).ne_zero)
        (origEncodeProd_ne_zero (k + 1) xs), add_apply]
      rw [factor_gcd_pow_prime hp (nthPrime_prime (k + 1)) x]
      have h0 : nthPrime (k + 1) ≠ p := h 0 (by simp)
      rw [ite_eq_right h0, zero_add]
      apply ih (k + 1)
      intro i hi
      have hh := h (i + 1) (by simp [hi])
      have hidx : k + (i + 1) + 1 = k + 1 + i + 1 := by omega
      rwa [hidx] at hh

private theorem origEncodeProd_factorization_nth (k : ℕ) (xs : List ℕ) (i : ℕ) :
    (origEncodeProd k xs).factorization (nthPrime (k + i + 1)) =
      if hi : i < xs.length then xs[i] else 0 := by
  induction xs generalizing k i with
  | nil => simp [origEncodeProd]
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [origEncodeProd, Nat.add_zero]
          rw [Nat.factorization_mul (pow_ne_zero x (nthPrime_prime (k + 1)).ne_zero)
            (origEncodeProd_ne_zero (k + 1) xs), add_apply]
          rw [factor_gcd_pow_prime (nthPrime_prime (k + 1))
            (nthPrime_prime (k + 1)) x, ite_eq_left rfl]
          rw [origEncodeProd_factorization_eq_zero (k + 1) xs
            (nthPrime_prime (k + 1)) (by
              intro j _ heq
              have := nthPrime_injective heq
              omega)]
          simp
      | succ j =>
          simp only [origEncodeProd]
          rw [Nat.factorization_mul (pow_ne_zero x (nthPrime_prime (k + 1)).ne_zero)
            (origEncodeProd_ne_zero (k + 1) xs), add_apply]
          rw [factor_gcd_pow_prime (nthPrime_prime (k + (j + 1) + 1))
            (nthPrime_prime (k + 1)) x]
          have hne : nthPrime (k + 1) ≠ nthPrime (k + (j + 1) + 1) := by
            intro heq
            have := nthPrime_injective heq
            omega
          rw [ite_eq_right hne, zero_add]
          have hidx : k + (j + 1) + 1 = k + 1 + j + 1 := by omega
          rw [hidx, ih (k + 1) j]
          by_cases hj : j < xs.length
          · have h1 : j + 1 < (x :: xs).length := by simp [hj]
            rw [dite_eq_left hj, dite_eq_left h1]
            simp
          · have h1 : ¬ j + 1 < (x :: xs).length := by simp [hj]
            rw [dite_eq_right hj, dite_eq_right h1]

private theorem origEncode_factorization_two (a : List ℕ) :
    (origEncode a + 1).factorization 2 = a.length := by
  rw [origEncode_succ]
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (origEncodeProd_ne_zero 0 a),
    add_apply]
  rw [Nat.factorization_pow_self Nat.prime_two, origEncodeProd_factorization_two 0 a]
  simp

private theorem origEncode_factorization_nth (a : List ℕ) (i : ℕ) :
    (origEncode a + 1).factorization (nthPrime (i + 1)) =
      if hi : i < a.length then a[i] else 0 := by
  rw [origEncode_succ]
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (origEncodeProd_ne_zero 0 a),
    add_apply]
  have h2 : (2 ^ a.length).factorization (nthPrime (i + 1)) = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hd' : nthPrime (i + 1) ∣ 2 := (nthPrime_prime (i + 1)).dvd_of_dvd_pow hd
    have hle : nthPrime (i + 1) ≤ 2 := Nat.le_of_dvd (by decide) hd'
    have hge : 3 ≤ nthPrime (i + 1) := by
      have := nthPrime_strictMono.monotone (show 1 ≤ i + 1 by omega)
      rwa [nthPrime_one] at this
    omega
  rw [h2, zero_add]
  simpa using origEncodeProd_factorization_nth 0 a i

theorem origEncode_injective : Function.Injective origEncode := by
  intro a b h
  have hf : origEncode a + 1 = origEncode b + 1 := congrArg (fun n : ℕ => n + 1) h
  have hlen : a.length = b.length := by
    have := congrArg (fun n : ℕ => n.factorization 2) hf
    simpa [origEncode_factorization_two] using this
  refine List.ext_getElem hlen ?_
  intro i ha hb
  have := congrArg (fun n : ℕ => n.factorization (nthPrime (i + 1))) hf
  simp only [origEncode_factorization_nth] at this
  rw [dite_eq_left ha, dite_eq_left hb] at this
  exact this

/-- The thirteen original symbol forms. -/
inductive OrigSymbol : Type
  | bot : OrigSymbol
  | imp : OrigSymbol
  | neg : OrigSymbol
  | ex : OrigSymbol
  | lp : OrigSymbol
  | rp : OrigSymbol
  | const : ℕ → OrigSymbol
  | var : ℕ → OrigSymbol
  | univ : OrigSymbol
  | theta : OrigSymbol
  | func : ℕ → ℕ → OrigSymbol
  | mem : OrigSymbol
  | rel : ℕ → ℕ → OrigSymbol
  deriving DecidableEq, Repr

/-- The original four-tuple code of a symbol, flattened. -/
def symTuple : OrigSymbol → List ℕ
  | .bot => [0, 0, 0, 0]
  | .imp => [1, 0, 0, 0]
  | .neg => [2, 0, 0, 0]
  | .ex => [3, 0, 0, 0]
  | .lp => [4, 0, 0, 0]
  | .rp => [5, 0, 0, 0]
  | .const i => [6, 0, i, 0]
  | .var i => [7, 1, i, 0]
  | .univ => [8, 2, 0, 1]
  | .theta => [8, 3, 0, 1]
  | .func a i => [8, 4, i, a]
  | .mem => [9, 5, 0, 2]
  | .rel a i => [9, 6, i, a]

theorem symTuple_injective : Function.Injective symTuple := by
  intro s t h
  cases s <;> cases t <;> simp [symTuple] at h ⊢ <;> omega

/-- The original symbol code. -/
noncomputable def symCode (s : OrigSymbol) : ℕ := origEncode (symTuple s)

theorem symCode_injective : Function.Injective symCode := by
  intro s t h
  exact symTuple_injective (origEncode_injective h)

end Kether.Garden
