/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden

/-!
# Project KETHER Level IV (`v0.2.0`) — Transitive Axiom & Signature Audit

Checks exact signatures and prints transitive axiom dependencies (`#print axioms`)
for every public Level IV flagship theorem (Theorems A–G, corollaries, and core
encoding certificates). Every theorem must depend solely on Lean's standard
foundation `{propext, Classical.choice, Quot.sound}` (or a subset thereof), with
zero `sorryAx` and zero custom axioms.
-/

open Kether Kether.Garden

-- Theorem A: Literal multi-variable Henkin obstruction
#print axioms Kether.Garden.literal_multivar_henkin_inconsistent

-- Theorem B: Arbitrary-choice unboundedness (coherent WO & general Henkin₁)
#print axioms Kether.Garden.exists_wo_henkin1_exceeding_any_bound
#print axioms Kether.Garden.exists_henkin1_family_exceeding_any_bound

-- Theorem C: Anti-collapse & semantic preservation (Q_σ truth recovery + WO(U(0)))
#print axioms Kether.Garden.henkin1_recovers_sentence_truth
#print axioms Kether.Garden.origWOU0_strict_wellOrder_of_henkin1
#print axioms Kether.Garden.origWOU0_strict_wellOrder_of_wo
#print axioms Kether.Garden.origWOU0_strict_wellOrder_origHenkinAt

-- Theorem D: Five-term interpretation hierarchy
#print axioms Kether.Garden.garden_five_term_chain
#print axioms Kether.Garden.exists_wo_realizing_origLNGN_WOInf

-- M0/M1/M2/M3/M4 foundational coding & semantic certificates
#print axioms Kether.Garden.origMetaCode_injective
#print axioms Kether.Garden.origFormulaCode_injective
#print axioms Kether.Garden.hyper10At_len_le
#print axioms Kether.Garden.eval_hyper10At_rankMem_iff
#print axioms Kether.Garden.eval_isCNFIsoAt_any
#print axioms Kether.Garden.eval_isGardenAmbientModelAt_any
#print axioms Kether.Garden.eval_origSatAt_any
#print axioms Kether.Garden.eval_isThetaOfWOAt_any
#print axioms Kether.Garden.garden_uniform_domination_bridge

-- Theorem E: Uniform pure-{∈} representation (validity, length < googol, naming)
#print axioms Kether.Garden.fou10NoThetaFormula_valid
#print axioms Kether.Garden.fou10NoThetaFormula_len_le
#print axioms Kether.Garden.fou10NoThetaFormula_len_lt
#print axioms Kether.Garden.fou10NoThetaFormula_names
#print axioms Kether.Garden.origLngnWOInfFormula_valid
#print axioms Kether.Garden.origLngnWOInfFormula_len_le
#print axioms Kether.Garden.origLngnWOInfFormula_len_lt
#print axioms Kether.Garden.origLngnWOInfFormula_names

-- Theorem F: Concrete simultaneous domination & transitivity corollaries
#print axioms Kether.Garden.fou10_noTheta_concrete_domination
#print axioms Kether.Garden.origLngnWOInf_concrete_domination
#print axioms Kether.Garden.garden_concrete_simultaneous_domination
#print axioms Kether.Garden.origLngnInf_concrete_domination
#print axioms Kether.Garden.origLngnValid_concrete_domination
#print axioms Kether.Garden.gardenCanonical_concrete_domination

-- Theorem G: Existential single-model domination corollaries
#print axioms Kether.Garden.exists_wo_model_dominated_by_kether
#print axioms Kether.Garden.exists_henkin1_model_dominated_by_kether
