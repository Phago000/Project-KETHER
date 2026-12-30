/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Tactic.NormNum

/-!
# Knuth up-arrows and the Stage 1 starting point

`knuthUp k a b` is the `k`-arrow operation.  The recursion is structural in the
arrow level, using function iteration in the right argument.
-/
set_option linter.style.longLine false
@[expose] public section

namespace Kether.Garden

/-- Knuth's upward-arrow operation, recursively defined in the arrow level. -/
def knuthUp : ℕ → ℕ → ℕ → ℕ
  | 0 => fun a b => a * b
  | k + 1 => fun a b => (knuthUp k a)^[b] 1

/-- The genuine Stage 1 starting value `10 ↑↑↑↑↑↑↑↑↑↑ 10`. -/
def hyper10 : ℕ := knuthUp 10 10 10

/-- Zero arrows are multiplication. -/
theorem knuthUp_zero (a b : ℕ) : knuthUp 0 a b = a * b := rfl

/-- A positive level sends zero to one. -/
theorem knuthUp_succ_zero (k a : ℕ) : knuthUp (k + 1) a 0 = 1 := rfl

/-- The recursion step in the right argument at a positive level. -/
theorem knuthUp_succ_succ (k a b : ℕ) :
    knuthUp (k + 1) a (b + 1) = knuthUp k a (knuthUp (k + 1) a b) := by
  simp only [knuthUp, Function.iterate_succ_apply']

/-- One arrow is exponentiation. -/
theorem knuthUp_one_eq_pow (a b : ℕ) : knuthUp 1 a b = a ^ b := by
  induction b with
  | zero => simp [knuthUp]
  | succ b ih =>
      rw [knuthUp_succ_succ, knuthUp_zero, ih, Nat.pow_succ]
      exact Nat.mul_comm _ _

/-- The sanity value `2 ↑↑ 3 = 16`. -/
theorem knuthUp_two_three_eq : knuthUp 2 2 3 = 16 := by decide

private theorem knuthUp_one (a : ℕ) (k : ℕ) : knuthUp k a 1 = a := by
  cases k with
  | zero => simp [knuthUp]
  | succ k =>
      rw [knuthUp_succ_succ, knuthUp_succ_zero]
      exact knuthUp_one a k

private theorem iterate_one_add_le {f : ℕ → ℕ}
    (hf : ∀ z : ℕ, 1 ≤ z → z + 1 ≤ f z) :
    ∀ n : ℕ, n + 1 ≤ f^[n] 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hpos : 1 ≤ f^[n] 1 := by omega
      exact le_trans (by omega) (hf (f^[n] 1) hpos)

private theorem knuthUp_succ_le_self {a : ℕ} (ha : 2 ≤ a) (k : ℕ) :
    ∀ {x : ℕ}, 1 ≤ x → x + 1 ≤ knuthUp k a x := by
  induction k with
  | zero =>
      intro x hx
      simp only [knuthUp]
      have hmul : 2 * x ≤ a * x := Nat.mul_le_mul_right x ha
      omega
  | succ k ih =>
      intro x _
      exact iterate_one_add_le (fun z hz => ih hz) x

private theorem iterate_one_mono {f : ℕ → ℕ}
    (hf : ∀ z : ℕ, 1 ≤ z → z + 1 ≤ f z) :
    Monotone (fun n : ℕ => f^[n] 1) := by
  intro x y hxy
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih =>
      refine le_trans ih ?_
      change f^[y] 1 ≤ f^[y + 1] 1
      rw [Function.iterate_succ_apply']
      have hpos : 1 ≤ f^[y] 1 := by
        exact le_trans (by omega) (iterate_one_add_le hf y)
      exact le_trans (Nat.le_succ _) (hf _ hpos)

/-- At a fixed level with base at least two, the right argument is monotone. -/
theorem knuthUp_succ_mono_right {k a : ℕ} (ha : 2 ≤ a) {b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) : knuthUp (k + 1) a b₁ ≤ knuthUp (k + 1) a b₂ := by
  exact iterate_one_mono (fun z hz => knuthUp_succ_le_self ha k hz) hb

private theorem knuthUp_mono {a : ℕ} (ha : 2 ≤ a) (k : ℕ) :
    Monotone (fun x : ℕ => knuthUp k a x) := by
  cases k with
  | zero =>
      intro x y hxy
      exact Nat.mul_le_mul_left a hxy
  | succ k =>
      simpa only [knuthUp] using
        iterate_one_mono (fun z hz => knuthUp_succ_le_self ha k hz)

/-- For a base at least one, every value with positive right argument is positive. -/
theorem knuthUp_ge_one {k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ knuthUp k a b := by
  induction k generalizing b with
  | zero =>
      simp only [knuthUp]
      simpa using Nat.mul_le_mul ha hb
  | succ k ih =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.mpr (by omega : 0 < b)
      clear hb
      induction d with
      | zero =>
          rw [knuthUp_one]
          exact ha
      | succ d ihd =>
          rw [knuthUp_succ_succ]
          exact ih ihd

/-- Useful comparison of iterates when two step functions agree above two. -/
private theorem iterate_step_le {f g : ℕ → ℕ} (_hf : Monotone f) (hg : Monotone g)
    (hfg : ∀ x : ℕ, 2 ≤ x → f x ≤ g x) (h1 : f 1 = g 1)
    (hf2 : ∀ n : ℕ, 1 ≤ n → 2 ≤ f^[n] 1) :
    ∀ n : ℕ, f^[n + 1] 1 ≤ g^[n + 1] 1 := by
  intro n
  induction n with
  | zero =>
      rw [Function.iterate_one, Function.iterate_one, h1]
  | succ n ih =>
      change f^[n + 2] 1 ≤ g^[n + 2] 1
      calc
        f^[n + 2] 1 = f (f^[n + 1] 1) := by
          rw [show n + 2 = (n + 1) + 1 by omega, Function.iterate_succ_apply']
        _ ≤ g (f^[n + 1] 1) := hfg _ (hf2 (n + 1) (by omega))
        _ ≤ g (g^[n + 1] 1) := hg ih
        _ = g^[n + 2] 1 := (Function.iterate_succ_apply' g (n + 1) 1).symm

/-- Higher arrow levels dominate lower ones when both arguments are at least two. -/
theorem knuthUp_mono_level {k a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    knuthUp k a b ≤ knuthUp (k + 1) a b := by
  induction k generalizing b with
  | zero =>
      simpa [knuthUp_zero, knuthUp_one_eq_pow] using
        Nat.mul_le_pow (by omega : a ≠ 1) b
  | succ k ih =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.mpr (by omega : 0 < b)
      let f : ℕ → ℕ := fun x => knuthUp k a x
      let g : ℕ → ℕ := fun x => knuthUp (k + 1) a x
      have hf : Monotone f := knuthUp_mono ha k
      have hg : Monotone g := knuthUp_mono ha (k + 1)
      have hfg : ∀ x : ℕ, 2 ≤ x → f x ≤ g x := by
        intro x hx
        exact ih hx
      have h1 : f 1 = g 1 := by
        simp only [f, g, knuthUp_one]
      have hf2 : ∀ m : ℕ, 1 ≤ m → 2 ≤ f^[m] 1 := by
        intro m hm
        have h := knuthUp_succ_mono_right (k := k) ha hm
        have hone : knuthUp (k + 1) a 1 = a := knuthUp_one a (k + 1)
        change 2 ≤ knuthUp (k + 1) a m
        omega
      exact iterate_step_le hf hg hfg h1 hf2 n

private theorem knuthUp_level_mono {k l a b : ℕ} (hkl : k ≤ l)
    (ha : 2 ≤ a) (hb : 2 ≤ b) : knuthUp k a b ≤ knuthUp l a b := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact le_trans ih (knuthUp_mono_level ha hb)

private theorem iterate_one_strictMono {f : ℕ → ℕ}
    (hf : ∀ z : ℕ, 1 ≤ z → z + 1 ≤ f z) :
    StrictMono (fun n : ℕ => f^[n] 1) := by
  intro x y hxy
  have hxstep : f^[x] 1 < f^[x + 1] 1 := by
    rw [Function.iterate_succ_apply']
    have hpos : 1 ≤ f^[x] 1 := by
      exact le_trans (by omega) (iterate_one_add_le hf x)
    exact hf _ hpos
  exact lt_of_lt_of_le hxstep (iterate_one_mono hf (Nat.succ_le_of_lt hxy))

private theorem knuthUp_succ_strictMono_right {k a : ℕ} (ha : 2 ≤ a) :
    StrictMono (fun b : ℕ => knuthUp (k + 1) a b) := by
  simpa only [knuthUp] using
    iterate_one_strictMono (fun z hz => knuthUp_succ_le_self ha k hz)

/-- A googol is strictly below the genuine Stage 1 starting value. -/
theorem googol_lt_hyper10 : 10 ^ 100 < hyper10 := by
  have hpow : knuthUp 1 10 100 = 10 ^ 100 := knuthUp_one_eq_pow 10 100
  have h1 : knuthUp 2 10 1 = 10 := by
    rw [knuthUp_succ_succ, knuthUp_succ_zero, knuthUp_one_eq_pow]
    norm_num
  have h2 : knuthUp 2 10 2 = 10 ^ 10 := by
    rw [knuthUp_succ_succ, h1, knuthUp_one_eq_pow]
  have hExp : 100 < knuthUp 2 10 2 := by
    rw [h2]
    norm_num
  have hlt : knuthUp 1 10 100 < knuthUp 2 10 3 := by
    have hstep := knuthUp_succ_strictMono_right (k := 0) (a := 10) (by norm_num) hExp
    exact hstep.trans_eq (knuthUp_succ_succ 1 10 2).symm
  calc
    10 ^ 100 = knuthUp 1 10 100 := hpow.symm
    _ < knuthUp 2 10 3 := hlt
    _ ≤ knuthUp 2 10 10 :=
      knuthUp_succ_mono_right (k := 1) (a := 10) (by norm_num) (by norm_num)
    _ ≤ knuthUp 10 10 10 := knuthUp_level_mono (by norm_num) (by norm_num) (by norm_num)
    _ = hyper10 := rfl

end Kether.Garden
