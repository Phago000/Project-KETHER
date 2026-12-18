/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.FiniteGraphs
public import Kether.ArithmeticTemplates

/-!
# Compositional length and binding-cost calculus for set templates

This file computes the exact symbol length and exact `bindXCost` of the
object-language arithmetic, ordered-pair and finite-graph templates.  Every
compound template is analysed only from the cost laws of its syntactic
constituents; no compound template is ever evaluated by `decide`.

The generic formulas are stated for arbitrary variable arguments.  Two
depth-one specializations recover the constants `252` and `24` of
`doubleFormula` as a cross-check, and two further specializations compute the
exact actual argument costs encountered inside `iterOneAt doubleAt`.
-/

@[expose] public section

namespace Kether

universe u

/-! ## Primitive syntax and variable lifting -/

/-- Symbol length of an equality atom. -/
theorem formula_len_e (u v : Var) :
    (Formula.e u v).len =
      1 + (encodeVar u).length + (encodeVar v).length := by
  simp only [Formula.len, encode, List.length_cons, List.length_append]
  omega

/-- Symbol length of a membership atom. -/
theorem formula_len_m (u v : Var) :
    (Formula.m u v).len =
      1 + (encodeVar u).length + (encodeVar v).length := by
  simp only [Formula.len, encode, List.length_cons, List.length_append]
  omega

/-- Symbol length of a negation. -/
theorem formula_len_n (φ : Formula) :
    (Formula.n φ).len = φ.len + 1 := by
  simp only [Formula.len, encode, List.length_cons]

/-- Symbol length of a conjunction. -/
theorem formula_len_c (φ ψ : Formula) :
    (Formula.c φ ψ).len = φ.len + ψ.len + 1 := by
  simp only [Formula.len, encode, List.length_cons, List.length_append]
  omega

/-- Symbol length of an existential quantifier. -/
theorem formula_len_q (φ : Formula) :
    (Formula.q φ).len = φ.len + 1 := by
  simp only [Formula.len, encode, List.length_cons]

/-- The free variable `x` is encoded by one symbol. -/
theorem encodeVar_liftVar_x :
    (encodeVar (liftVar .x)).length = 1 := by
  decide

/-- Lifting a bound variable adds one `s` symbol. -/
theorem encodeVar_liftVar_b (i : Index) :
    (encodeVar (liftVar (.b i))).length =
      (encodeVar (.b i)).length + 1 := by
  rfl

/-- The extra binding cost is invariant under lifting. -/
theorem bindXVarCost_liftVar (d : ℕ) (v : Var) :
    bindXVarCost d (liftVar v) = bindXVarCost d v := by
  cases v <;> rfl

/-- At depth `d+1`, lifting the free variable costs `d+2`. -/
theorem bindXVarCost_liftVar_x (d : ℕ) :
    bindXVarCost (d + 1) (liftVar .x) = d + 2 := by
  rfl

/-- Lifting a bound variable never incurs a binding cost. -/
theorem bindXVarCost_liftVar_b (d : ℕ) (i : Index) :
    bindXVarCost (d + 1) (liftVar (.b i)) = 0 := by
  rfl

/-- Length of the concrete bound variable `b z`. -/
private theorem encodeVar_b_z_length :
    (encodeVar (.b .z)).length = 2 := by
  rfl

/-- Increasing the unary index of a concrete bound variable adds one symbol. -/
private theorem encodeVar_b_s_length (i : Index) :
    (encodeVar (.b (.s i))).length =
      (encodeVar (.b i)).length + 1 := by
  rfl

/-- Binding cost of any bound variable is zero. -/
private theorem bindXVarCost_bound (d : ℕ) (i : Index) :
    bindXVarCost d (.b i) = 0 := by
  rfl

/-- Binding cost of the free variable at depth `d`. -/
private theorem bindXVarCost_free (d : ℕ) :
    bindXVarCost d .x = d + 1 := by
  rfl

/-- Lifting the free variable is the identity. -/
private theorem liftVar_x_eq : liftVar .x = .x := by
  rfl

/-- Lifting a bound variable increments its unary index. -/
private theorem liftVar_bound_eq (i : Index) :
    liftVar (.b i) = .b (.s i) := by
  rfl

/-! ## Logical connectives -/

/-- Exact length of a classical disjunction. -/
theorem orF_len (φ ψ : Formula) :
    (orF φ ψ).len = φ.len + ψ.len + 4 := by
  simp only [orF, formula_len_n, formula_len_c]
  omega

/-- Exact binding cost of a classical disjunction. -/
theorem orF_bindXCost (d : ℕ) (φ ψ : Formula) :
    bindXCost d (orF φ ψ) = bindXCost d φ + bindXCost d ψ := by
  simp only [orF, bindXCost]

/-- Exact length of a classical implication. -/
theorem impF_len (φ ψ : Formula) :
    (impF φ ψ).len = φ.len + ψ.len + 3 := by
  simp only [impF, formula_len_n, formula_len_c]
  omega

/-- Exact binding cost of a classical implication. -/
theorem impF_bindXCost (d : ℕ) (φ ψ : Formula) :
    bindXCost d (impF φ ψ) = bindXCost d φ + bindXCost d ψ := by
  simp only [impF, bindXCost]

/-- Exact length of a classical biconditional. -/
theorem iffF_len (φ ψ : Formula) :
    (iffF φ ψ).len = 2 * φ.len + 2 * ψ.len + 7 := by
  simp only [iffF, formula_len_c, impF_len]
  omega

/-- Exact binding cost of a classical biconditional. -/
theorem iffF_bindXCost (d : ℕ) (φ ψ : Formula) :
    bindXCost d (iffF φ ψ) =
      2 * bindXCost d φ + 2 * bindXCost d ψ := by
  simp only [iffF, impF_bindXCost, bindXCost]
  omega

/-- Exact length of a universal quantifier. -/
theorem allF_len (φ : Formula) :
    (allF φ).len = φ.len + 3 := by
  simp only [allF, formula_len_n, formula_len_q]

/-- Exact binding cost of a universal quantifier. -/
theorem allF_bindXCost (d : ℕ) (φ : Formula) :
    bindXCost d (allF φ) = bindXCost (d + 1) φ := by
  simp only [allF, bindXCost]

/-! ## Arithmetic and set templates -/

/-- Exact length of `succAt` for arbitrary variables. -/
theorem succAt_len (inp out : Var) :
    (succAt inp out).len =
      36 + 4 * (encodeVar (liftVar inp)).length +
        2 * (encodeVar (liftVar out)).length := by
  simp only [succAt, allF_len, iffF_len, orF_len, formula_len_m, formula_len_e,
    encodeVar_b_z_length]
  omega

/-- Exact binding cost of `succAt` for arbitrary variables. -/
theorem succAt_bindXCost (d : ℕ) (inp out : Var) :
    bindXCost d (succAt inp out) =
      4 * bindXVarCost (d + 1) inp + 2 * bindXVarCost (d + 1) out := by
  simp only [succAt, allF_bindXCost, iffF_bindXCost, orF_bindXCost, bindXCost,
    bindXVarCost_liftVar, bindXVarCost_bound]
  omega

/-- Exact length of `singletonAt` for arbitrary variables. -/
theorem singletonAt_len (s a : Var) :
    (singletonAt s a).len =
      22 + 2 * (encodeVar (liftVar s)).length +
        2 * (encodeVar (liftVar a)).length := by
  simp only [singletonAt, allF_len, iffF_len, formula_len_m, formula_len_e,
    encodeVar_b_z_length]
  omega

/-- Exact binding cost of `singletonAt` for arbitrary variables. -/
theorem singletonAt_bindXCost (d : ℕ) (s a : Var) :
    bindXCost d (singletonAt s a) =
      2 * bindXVarCost (d + 1) s + 2 * bindXVarCost (d + 1) a := by
  simp only [singletonAt, allF_bindXCost, iffF_bindXCost, bindXCost,
    bindXVarCost_liftVar, bindXVarCost_bound]
  omega

/-- Exact length of `pairSetAt` for arbitrary variables. -/
theorem pairSetAt_len (s a b : Var) :
    (pairSetAt s a b).len =
      36 + 2 * (encodeVar (liftVar s)).length +
        2 * (encodeVar (liftVar a)).length +
        2 * (encodeVar (liftVar b)).length := by
  simp only [pairSetAt, allF_len, iffF_len, orF_len, formula_len_m, formula_len_e,
    encodeVar_b_z_length]
  omega

/-- Exact binding cost of `pairSetAt` for arbitrary variables. -/
theorem pairSetAt_bindXCost (d : ℕ) (s a b : Var) :
    bindXCost d (pairSetAt s a b) =
      2 * bindXVarCost (d + 1) s + 2 * bindXVarCost (d + 1) a +
        2 * bindXVarCost (d + 1) b := by
  simp only [pairSetAt, allF_bindXCost, iffF_bindXCost, orF_bindXCost, bindXCost,
    bindXVarCost_liftVar, bindXVarCost_bound]
  omega

/-! ## Lower-level arithmetic templates -/

/-- Exact length of `subsetAt` for arbitrary variables. -/
theorem subsetAt_len (u v : Var) :
    (subsetAt u v).len =
      12 + (encodeVar (liftVar u)).length +
        (encodeVar (liftVar v)).length := by
  simp only [subsetAt, allF_len, impF_len, formula_len_m, encodeVar_b_z_length]
  omega

/-- Exact binding cost of `subsetAt` for arbitrary variables. -/
theorem subsetAt_bindXCost (d : ℕ) (u v : Var) :
    bindXCost d (subsetAt u v) =
      bindXVarCost (d + 1) u + bindXVarCost (d + 1) v := by
  simp only [subsetAt, allF_bindXCost, impF_bindXCost, bindXCost,
    bindXVarCost_liftVar, bindXVarCost_bound]
  omega

/-- Exact length of `transAt` for arbitrary variables. -/
theorem transAt_len (u : Var) :
    (transAt u).len =
      24 + (encodeVar (liftVar u)).length +
        (encodeVar (liftVar^[2] u)).length := by
  simp only [transAt, allF_len, impF_len, formula_len_m, encodeVar_b_z_length,
    encodeVar_b_s_length, Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

/-- Exact binding cost of `transAt` for arbitrary variables. -/
theorem transAt_bindXCost (d : ℕ) (u : Var) :
    bindXCost d (transAt u) =
      bindXVarCost (d + 1) u + bindXVarCost (d + 2) u := by
  simp only [transAt, allF_bindXCost, impF_bindXCost, bindXCost,
    bindXVarCost_liftVar, bindXVarCost_bound, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Exact length of `ordinalAt` for arbitrary variables. -/
theorem ordinalAt_len (u : Var) :
    (ordinalAt u).len =
      65 + 2 * (encodeVar (liftVar u)).length +
        (encodeVar (liftVar^[2] u)).length := by
  simp only [ordinalAt, formula_len_c, transAt_len, allF_len, impF_len,
    formula_len_m, encodeVar_b_z_length, encodeVar_b_s_length,
    liftVar_bound_eq, Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

/-- Exact binding cost of `ordinalAt` for arbitrary variables. -/
theorem ordinalAt_bindXCost (d : ℕ) (u : Var) :
    bindXCost d (ordinalAt u) =
      2 * bindXVarCost (d + 1) u + bindXVarCost (d + 2) u := by
  simp only [ordinalAt, bindXCost, transAt_bindXCost, allF_bindXCost,
    impF_bindXCost, bindXVarCost_liftVar, bindXVarCost_bound,
    Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Exact length of `unorderedPairAt` for arbitrary variables. -/
theorem unorderedPairAt_len (p a b : Var) :
    (unorderedPairAt p a b).len =
      39 + 2 * (encodeVar (liftVar p)).length +
        ((encodeVar a).length + 2 * (encodeVar (liftVar a)).length) +
        ((encodeVar b).length + 2 * (encodeVar (liftVar b)).length) := by
  simp only [unorderedPairAt, formula_len_c, formula_len_n, allF_len, iffF_len,
    orF_len, formula_len_m, formula_len_e, encodeVar_b_z_length]
  omega

/-- Exact binding cost of `unorderedPairAt` for arbitrary variables. -/
theorem unorderedPairAt_bindXCost (d : ℕ) (p a b : Var) :
    bindXCost d (unorderedPairAt p a b) =
      2 * bindXVarCost (d + 1) p +
        (bindXVarCost d a + 2 * bindXVarCost (d + 1) a) +
        (bindXVarCost d b + 2 * bindXVarCost (d + 1) b) := by
  simp only [unorderedPairAt, bindXCost, allF_bindXCost, iffF_bindXCost,
    orF_bindXCost, bindXVarCost_liftVar, bindXVarCost_bound,
    Nat.add_assoc]
  omega

/-- Exact length of `blockAt` for arbitrary variables. -/
theorem blockAt_len (p y out : Var) :
    (blockAt p y out).len =
      74 + 2 * (encodeVar (liftVar^[3] p)).length +
        2 * (encodeVar (liftVar^[2] y)).length +
        (encodeVar (liftVar^[2] out)).length := by
  simp only [blockAt, formula_len_c, formula_len_m, formula_len_n, formula_len_q,
    unorderedPairAt_len, encodeVar_b_z_length, encodeVar_b_s_length,
    liftVar_bound_eq, Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

/-- Exact binding cost of `blockAt` for arbitrary variables. -/
theorem blockAt_bindXCost (d : ℕ) (p y out : Var) :
    bindXCost d (blockAt p y out) =
      2 * bindXVarCost (d + 3) p +
        2 * bindXVarCost (d + 2) y +
        bindXVarCost (d + 2) out := by
  simp only [blockAt, bindXCost, unorderedPairAt_bindXCost, bindXVarCost_liftVar,
    bindXVarCost_bound, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Exact length of `coveredOnceAt` for arbitrary variables. -/
theorem coveredOnceAt_len (t M : Var) :
    (coveredOnceAt t M).len =
      28 + (encodeVar (liftVar t)).length +
        (encodeVar (liftVar^[2] t)).length +
        (encodeVar (liftVar M)).length +
        (encodeVar (liftVar^[2] M)).length := by
  simp only [coveredOnceAt, formula_len_c, formula_len_m, formula_len_e,
    formula_len_q, allF_len, impF_len, encodeVar_b_z_length,
    encodeVar_b_s_length, Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  omega

/-- Exact binding cost of `coveredOnceAt` for arbitrary variables. -/
theorem coveredOnceAt_bindXCost (d : ℕ) (t M : Var) :
    bindXCost d (coveredOnceAt t M) =
      bindXVarCost (d + 1) t + bindXVarCost (d + 2) t +
        bindXVarCost (d + 1) M + bindXVarCost (d + 2) M := by
  simp only [coveredOnceAt, bindXCost, allF_bindXCost, impF_bindXCost,
    bindXVarCost_liftVar, bindXVarCost_bound, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Exact length of `matchingAt` for arbitrary variables. -/
theorem matchingAt_len (M y out : Var) :
    (matchingAt M y out).len =
      151 +
        ((encodeVar (liftVar M)).length +
          (encodeVar (liftVar^[2] M)).length +
          (encodeVar (liftVar^[3] M)).length) +
        ((encodeVar (liftVar y)).length +
          2 * (encodeVar (liftVar^[3] y)).length) +
        (2 * (encodeVar (liftVar out)).length +
          (encodeVar (liftVar^[3] out)).length) := by
  simp only [matchingAt, formula_len_c, allF_len, impF_len, subsetAt_len,
    blockAt_len, coveredOnceAt_len, formula_len_m, encodeVar_b_z_length,
    encodeVar_b_s_length, liftVar_bound_eq, Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  omega

/-- Exact binding cost of `matchingAt` for arbitrary variables. -/
theorem matchingAt_bindXCost (d : ℕ) (M y out : Var) :
    bindXCost d (matchingAt M y out) =
      (bindXVarCost (d + 1) M + bindXVarCost (d + 2) M +
        bindXVarCost (d + 3) M) +
      (bindXVarCost (d + 1) y + 2 * bindXVarCost (d + 3) y) +
      (2 * bindXVarCost (d + 1) out + bindXVarCost (d + 3) out) := by
  simp only [matchingAt, bindXCost, allF_bindXCost, impF_bindXCost,
    subsetAt_bindXCost, blockAt_bindXCost, coveredOnceAt_bindXCost,
    bindXVarCost_liftVar, bindXVarCost_bound, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Exact length of `doubleAt` for arbitrary variables. -/
theorem doubleAt_len (y out : Var) :
    (doubleAt y out).len =
      230 +
        ((encodeVar (liftVar^[2] y)).length +
          2 * (encodeVar (liftVar^[4] y)).length) +
        (2 * (encodeVar (liftVar out)).length +
          3 * (encodeVar (liftVar^[2] out)).length +
          (encodeVar (liftVar^[4] out)).length) := by
  simp only [doubleAt, formula_len_c, formula_len_q, ordinalAt_len,
    matchingAt_len, encodeVar_b_z_length, encodeVar_b_s_length,
    liftVar_bound_eq, Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  omega

/-- Exact binding cost of `doubleAt` for arbitrary variables. -/
theorem doubleAt_bindXCost (d : ℕ) (y out : Var) :
    bindXCost d (doubleAt y out) =
      (bindXVarCost (d + 2) y + 2 * bindXVarCost (d + 4) y) +
      (2 * bindXVarCost (d + 1) out + 3 * bindXVarCost (d + 2) out +
        bindXVarCost (d + 4) out) := by
  simp only [doubleAt, bindXCost, ordinalAt_bindXCost, matchingAt_bindXCost,
    bindXVarCost_liftVar, bindXVarCost_bound, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Exact length of `kpairAt` for arbitrary variables. -/
theorem kpairAt_len (p a b : Var) :
    (kpairAt p a b).len =
      126 + 2 * (encodeVar (liftVar^[3] p)).length +
        4 * (encodeVar (liftVar^[3] a)).length +
        2 * (encodeVar (liftVar^[3] b)).length := by
  simp only [kpairAt, formula_len_c, formula_len_q, singletonAt_len, pairSetAt_len,
    encodeVar_b_z_length, encodeVar_b_s_length, liftVar_bound_eq,
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

/-- Exact binding cost of `kpairAt` for arbitrary variables. -/
theorem kpairAt_bindXCost (d : ℕ) (p a b : Var) :
    bindXCost d (kpairAt p a b) =
      2 * bindXVarCost (d + 3) p +
        4 * bindXVarCost (d + 3) a +
        2 * bindXVarCost (d + 3) b := by
  simp only [kpairAt, bindXCost, singletonAt_bindXCost, pairSetAt_bindXCost,
    bindXVarCost_liftVar, bindXVarCost_bound, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Exact length of `graphMapsAt` for arbitrary variables. -/
theorem graphMapsAt_len (F a b : Var) :
    (graphMapsAt F a b).len =
      141 + (encodeVar (liftVar F)).length +
        4 * (encodeVar (liftVar^[4] a)).length +
        2 * (encodeVar (liftVar^[4] b)).length := by
  simp only [graphMapsAt, formula_len_q, formula_len_c, formula_len_m,
    kpairAt_len, encodeVar_b_z_length, encodeVar_b_s_length, liftVar_bound_eq,
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

/-- Exact binding cost of `graphMapsAt` for arbitrary variables. -/
theorem graphMapsAt_bindXCost (d : ℕ) (F a b : Var) :
    bindXCost d (graphMapsAt F a b) =
      bindXVarCost (d + 1) F +
        4 * bindXVarCost (d + 4) a +
        2 * bindXVarCost (d + 4) b := by
  simp only [graphMapsAt, bindXCost, kpairAt_bindXCost, bindXVarCost_liftVar,
    bindXVarCost_bound, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- Exact length of `funcGraphAt` for arbitrary variables. -/
theorem funcGraphAt_len (F D : Var) :
    (funcGraphAt F D).len =
      580 + (encodeVar (liftVar F)).length +
        (encodeVar (liftVar^[3] F)).length +
        (encodeVar (liftVar^[4] F)).length +
        (encodeVar (liftVar D)).length +
        (encodeVar (liftVar^[3] D)).length := by
  simp only [funcGraphAt, formula_len_c, formula_len_m,
    formula_len_e, formula_len_q, allF_len, impF_len,
    graphMapsAt_len, kpairAt_len, encodeVar_b_z_length, encodeVar_b_s_length,
    liftVar_bound_eq, Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  omega

/-- Exact binding cost of `funcGraphAt` for arbitrary variables. -/
theorem funcGraphAt_bindXCost (d : ℕ) (F D : Var) :
    bindXCost d (funcGraphAt F D) =
      (bindXVarCost (d + 1) F + bindXVarCost (d + 3) F +
        bindXVarCost (d + 4) F) +
      (bindXVarCost (d + 1) D + bindXVarCost (d + 3) D) := by
  simp only [funcGraphAt, bindXCost, allF_bindXCost, impF_bindXCost,
    graphMapsAt_bindXCost, kpairAt_bindXCost, bindXVarCost_liftVar,
    bindXVarCost_bound, Nat.add_assoc, Nat.reduceAdd]
  omega

/-! ## Depth-one cross-checks and the actual inner argument of `iterOneAt doubleAt` -/

/-- Cross-check: the compositional formula gives length `252` for `doubleFormula`. -/
theorem doubleAt_toDepth1_len_eq :
    (doubleAt (.b .z) .x).len = 252 := by
  rw [doubleAt_len]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    liftVar_bound_eq, liftVar_x_eq, encodeVar, encodeIdx,
    List.length_cons, List.length_nil]

/-- Cross-check: the compositional formula gives binding cost `24` for `doubleFormula`. -/
theorem doubleAt_toDepth1_bindXCost_eq :
    bindXCost 1 (doubleAt (.b .z) .x) = 24 := by
  rw [doubleAt_bindXCost]
  simp only [bindXVarCost]

/-- Exact length of the actual inner argument `doubleAt (b 1) (b 0)` of `iterOneAt doubleAt`. -/
theorem doubleAt_bound_len :
    (doubleAt (.b (.s .z)) (.b .z)).len = 273 := by
  rw [doubleAt_len]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    liftVar_bound_eq, encodeVar, encodeIdx, List.length_cons,
    List.length_nil]

/-- The actual inner argument `doubleAt (b 1) (b 0)` incurs no binding cost at any depth. -/
theorem doubleAt_bound_bindXCost (d : ℕ) :
    bindXCost d (doubleAt (.b (.s .z)) (.b .z)) = 0 := by
  rw [doubleAt_bindXCost]
  simp only [bindXVarCost]

/-! ## Axiom audit -/

#print axioms formula_len_e
#print axioms formula_len_m
#print axioms formula_len_n
#print axioms formula_len_c
#print axioms formula_len_q
#print axioms encodeVar_liftVar_x
#print axioms encodeVar_liftVar_b
#print axioms bindXVarCost_liftVar
#print axioms bindXVarCost_liftVar_x
#print axioms bindXVarCost_liftVar_b
#print axioms orF_len
#print axioms orF_bindXCost
#print axioms impF_len
#print axioms impF_bindXCost
#print axioms iffF_len
#print axioms iffF_bindXCost
#print axioms allF_len
#print axioms allF_bindXCost
#print axioms succAt_len
#print axioms succAt_bindXCost
#print axioms singletonAt_len
#print axioms singletonAt_bindXCost
#print axioms pairSetAt_len
#print axioms pairSetAt_bindXCost
#print axioms subsetAt_len
#print axioms subsetAt_bindXCost
#print axioms transAt_len
#print axioms transAt_bindXCost
#print axioms ordinalAt_len
#print axioms ordinalAt_bindXCost
#print axioms unorderedPairAt_len
#print axioms unorderedPairAt_bindXCost
#print axioms blockAt_len
#print axioms blockAt_bindXCost
#print axioms coveredOnceAt_len
#print axioms coveredOnceAt_bindXCost
#print axioms matchingAt_len
#print axioms matchingAt_bindXCost
#print axioms doubleAt_len
#print axioms doubleAt_bindXCost
#print axioms kpairAt_len
#print axioms kpairAt_bindXCost
#print axioms graphMapsAt_len
#print axioms graphMapsAt_bindXCost
#print axioms funcGraphAt_len
#print axioms funcGraphAt_bindXCost
#print axioms doubleAt_toDepth1_len_eq
#print axioms doubleAt_toDepth1_bindXCost_eq
#print axioms doubleAt_bound_len
#print axioms doubleAt_bound_bindXCost

end Kether
