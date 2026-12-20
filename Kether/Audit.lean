/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module
public import Kether.BinaryDiagonal
public import Kether.TowerGrowth
public import Kether.Uncomputability
public import Kether.LadderDomination
public import Kether.OmegaSeparation
public import Kether.DefBaseDomination
/-!
# Level I, Level I+, Level II & Level III independent core audit
This module is a read-only audit surface for the thirty-seven audited core
modules of Level I, Level I+, Level II and Level III. It imports the core
modules directly and prints the axiom dependencies of 172 selected core
definitions and theorems (86 Level I + 24 Level I+ + 32 Level II + 30 Level III),
grouped by layer. It introduces no definitions or proofs of its own, and
deliberately does not import `Kether.lean` or `Kether.SmokeTest`. Keeping this
audit in a separate module leaves the main `import Kether` entry point silent.
-/
namespace Kether
/-! ## Syntax (5) -/
#print axioms encode
#print axioms WellScoped
#print axioms encode_injective
#print axioms finite_formulasLe
#print axioms ncard_formulasLe_le
/-! ## Semantics (5) -/
#print axioms Eval
#print axioms Name
#print axioms eval_iff_realize
#print axioms name_unique
#print axioms zeroFormula_names_zero
/-! ## Diagonal (6) -/
#print axioms Candidates
#print axioms D
#print axioms finite_candidates
#print axioms lt_D_of_name
#print axioms D_not_mem_candidates
#print axioms lt_len_of_name_D
/-! ## OneFormula (3) -/
#print axioms oneFormula
#print axioms oneFormula_names_one
#print axioms two_le_D_of_twenty_le
/-! ## Binding (5) -/
#print axioms bindX
#print axioms bindStep
#print axioms name_bindStep
#print axioms bindStep_len
#print axioms bindStep_cost
/-! ## FormulaBuilders (5) -/
#print axioms allF
#print axioms succAt
#print axioms eval_succAt_iff
#print axioms name_succ
#print axioms succFormula_len
/-! ## Matching (4) -/
#print axioms IsMatching
#print axioms standardMatching
#print axioms exists_isMatching_iff_of_isOrdinal
#print axioms nonOrdinal_matching_counterexample
/-! ## ArithmeticTemplates (5) -/
#print axioms ordinalAt
#print axioms doubleAt
#print axioms eval_doubleFormula_iff
#print axioms name_double
#print axioms doubleFormula_len
/-! ## BinaryNumerals (3) -/
#print axioms binaryFormula
#print axioms binaryFormula_valid
#print axioms binaryFormula_names
/-! ## BinaryCosts (4) -/
#print axioms bindPotential
#print axioms binaryFormula_potential
#print axioms binaryFormula_len_two_pow
#print axioms oneFormula_bindPotential
/-! ## BinaryDiagonal (4) -/
#print axioms D_gt_binary_of_len_le
#print axioms D_gt_binary_log_budget
#print axioms D_gt_two_pow_binary
#print axioms D_gt_exp_of_budget
/-! ## RelationBuilders (5) -/
#print axioms RelWellScoped
#print axioms RelRepresents
#print axioms compRel
#print axioms name_of_relRepresents
#print axioms compRel_represents
/-! ## GrowthTransfer (4) -/
#print axioms iterBindStep
#print axioms D_gt_of_rel_two_pow
#print axioms D_gt_of_rel_budget
#print axioms D_gt_of_rel_iter_budget
/-! ## OrderedPairs (5) -/
#print axioms IsKuratowskiPair
#print axioms kpairAt
#print axioms isKuratowskiPair_inj
#print axioms rank_pair_lt_omega0
#print axioms eval_kpairAt_rankMem_iff
/-! ## FiniteGraphs (6) -/
#print axioms IsFuncGraph
#print axioms natSeqGraph
#print axioms funcGraphAt
#print axioms isFuncGraph_natSeqGraph
#print axioms graphMaps_iter_unique
#print axioms eval_funcGraphAt_rankMem_iff
/-! ## GraphCosts (4) -/
#print axioms doubleAt_toDepth1_len_eq
#print axioms doubleAt_toDepth1_bindXCost_eq
#print axioms doubleAt_bound_len
#print axioms funcGraphAt_len
/-! ## ObjectIteration (5) -/
#print axioms zeroAt
#print axioms oneAt
#print axioms iterOneAt
#print axioms toDepth1_iterOneAt_len
#print axioms iterOneAt_represents
/-! ## TowerGrowth (8) -/
#print axioms exp2At
#print axioms tower2
#print axioms tower2At
#print axioms exp2At_represents
#print axioms tower2At_represents
#print axioms D_gt_two_pow_budget
#print axioms D_gt_tower2_budget
#print axioms D_gt_pentation_budget
/-! ## BinaryRelations (2) -/
#print axioms RelRepresents2
#print axioms graphMaps_prec_unique
/-! ## ArithmeticOps (2) -/
#print axioms addAt_represents2
#print axioms mulAt_represents2
/-! ## NatPairing (5) -/
#print axioms natPairAt
#print axioms natPairAt_represents2
#print axioms leftAt_represents
#print axioms rightAt_represents
#print axioms pairRel_represents
/-! ## PrimrecRepresent (4) -/
#print axioms precRel
#print axioms precRel_represents
#print axioms primrec_representable
#print axioms factorial_representable
/-! ## ComputableRepresent (5) -/
#print axioms isFiniteOrdAt
#print axioms eval_isFiniteOrdAt_rankMem_iff
#print axioms partrecRel
#print axioms partrecRel_represents
#print axioms computable_representable
/-! ## Uncomputability (6) -/
#print axioms exists_log_budget_bound
#print axioms D_eventually_dominates_rel
#print axioms D_eventually_dominates_primrec
#print axioms D_eventually_dominates_computable
#print axioms D_not_computable
#print axioms D_omega_not_computable
/-! ## SyntaxCode (4) -/
#print axioms codeFormula
#print axioms decodeFormula_codeFormula
#print axioms decodeFormula_eq_some_iff
#print axioms codeFormula_injective
/-! ## SyntaxPrimrec (4) -/
#print axioms isFormulaCode_representable
#print axioms lenCode_representable
#print axioms wellScopedCode_representable
#print axioms wellScopedCode_eq_one_iff
/-! ## EnvRank (4) -/
#print axioms envGraph
#print axioms truthSet
#print axioms truthSet_mem_vonNeumann
#print axioms uniform_rank_slack_six
/-! ## InternalSat (4) -/
#print axioms isSatTableAt
#print axioms eval_isSatTableAt_unique
#print axioms eval_isSatTableAt_truthSet
#print axioms eval_satZeroAt_iff
/-! ## RankLocate (4) -/
#print axioms isMaxLimitOrdAt
#print axioms isVGammaAt
#print axioms eval_isRankSeqAt_rankMem_iff
#print axioms eval_isVGammaAt_rankMem_iff
/-! ## JumpDomination (4) -/
#print axioms jumpAt
#print axioms eval_jumpAt_iff
#print axioms name_bindStep_jumpAt
#print axioms uniform_plus_omega_domination
/-! ## LadderLocate (4) -/
#print axioms isVGammaPlusAt
#print axioms dStepAt
#print axioms eval_isVGammaPlusAt_rankMem_iff
#print axioms eval_dStepAt_iff
/-! ## LadderDomination (4) -/
#print axioms ladderMax
#print axioms exists_eq_ladderMax
#print axioms uniform_ladder_iteration_domination
#print axioms uniform_ladder_iteration_domination_forall
/-! ## ReflectionSyntax (6) -/
#print axioms ReflFormula
#print axioms ReflSat
#print axioms truncPred
#print axioms elementaryEquiv_iff_rfree
#print axioms TI
#print axioms TI_iff_LRefl
/-! ## LeastTI (6) -/
#print axioms leastTI
#print axioms leastTI_TI
#print axioms leastTI_le
#print axioms TI.isInaccessible
#print axioms leastTI_add_omega0_lt
#print axioms leastTI_isInaccessible
/-! ## FiniteReflection (6) -/
#print axioms theoryPred
#print axioms truncPred_sep_theoryPred_eq
#print axioms reflectionSentence
#print axioms reflectionSentence_holds_at_TI
#print axioms TI.finiteReflection
#print axioms finiteReflection
/-! ## OmegaSeparation (6) -/
#print axioms TruncatedSat
#print axioms TI.truncatedSat_reflect
#print axioms sepReflSentence
#print axioms sepSentence_iff
#print axioms sepSentence_false_below_leastTI
#print axioms omegaSeparation
/-! ## DefBaseDomination (6) -/
#print axioms DefinableOrd
#print axioms def_addω
#print axioms defSimRel
#print axioms def_dom
#print axioms TI.def_plusω_dom
#print axioms def_plusω_dom
end Kether
