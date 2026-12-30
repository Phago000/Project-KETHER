/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.CNFOrd
public import Kether.Comparison.Garden.KnuthUp
public import Kether.Comparison.Garden.OrigSymbolCode
public import Kether.Comparison.Garden.OrigCNFSyntax
public import Kether.Comparison.Garden.OrigMetaCode
public import Kether.Comparison.Garden.OrigEval
public import Kether.Comparison.Garden.InaccReflect
public import Kether.Comparison.Garden.InaccTower
public import Kether.Comparison.Garden.Grothendieck
public import Kether.Comparison.Garden.OrigHenkin
public import Kether.Comparison.Garden.FOU10NoTheta
public import Kether.Comparison.Garden.OrigWOU0
public import Kether.Comparison.Garden.GardenTargets
public import Kether.Comparison.Garden.RankBridge
public import Kether.Comparison.Garden.FormulaCore
public import Kether.Comparison.Garden.SignedSatCore
public import Kether.Comparison.Garden.Hyper10Formula
public import Kether.Comparison.Garden.NatArithAt
public import Kether.Comparison.Garden.CNFOrderAt
public import Kether.Comparison.Garden.OrigCnfAndSeqAt
public import Kether.Comparison.Garden.OrigSyntaxAt
public import Kether.Comparison.Garden.GardenTowerAt
public import Kether.Comparison.Garden.OrigSatAt
public import Kether.Comparison.Garden.FOUDomination
public import Kether.Comparison.Garden.OrigDomination

/-!
# Project KETHER Level IV (`v0.2.0` — `Comparison/Garden`)

Additive public aggregator for the Level IV pure-`{∈}` internalization and concrete
comparison of the Large Number Garden Number (`LNGN` / `FOU10_NoTheta`) hierarchy
against Project KETHER (`K_0(10^100)`, `ketherMirrorNumber`, and `ketherNumber`).

## Principal Results (`LEVEL4_SPEC.md`, Theorems A–G)

- **Theorem A (`Kether.Garden.literal_multivar_henkin_inconsistent`)**:
  Inconsistency of the literal multi-variable Henkin choice schema on any transitive
  universe with at least two elements.
- **Theorem B (`Kether.Garden.exists_wo_henkin1_exceeding_any_bound`,
  `Kether.Garden.exists_henkin1_family_exceeding_any_bound`)**:
  Uniform arbitrary-choice unboundedness even under coherent well-order-induced
  `Henkin₁` witness selectors, with 10-step fixed-budget persistence (`B ≤ hyper10`).
- **Theorem C (`Kether.Garden.henkin1_recovers_sentence_truth`,
  `Kether.Garden.origWOU0_strict_wellOrder_of_henkin1`)**:
  Anti-collapse witnesses — singleton-witness truth recovery via `Q_σ` and genuine
  set-sized strict well-ordering of `U(0)` at layer `1`.
- **Theorem D (`Kether.Garden.garden_five_term_chain`)**:
  `GardenCanonical h ≤ OrigLNGN_Valid h ≤ OrigLNGN_Inf h ≤ OrigLNGN_WOInf h ≤ OrigLNGN h`.
- **Theorem E (`Kether.Garden.fou10NoThetaFormula_names`,
  `Kether.Garden.origLngnWOInfFormula_names`, plus `*_valid` and `*_len_lt`)**:
  Fixed, parameter-free pure-`{∈}` 9-character `Kether.Formula`s (independent of `h`
  and `δ`, with `.len < googol`) uniformly naming `FOU10_NoTheta h` and
  `OrigLNGN_WOInf h` in every limit rank model `(V_δ, ∈)` with `kappaEps0 h < δ`.
- **Theorem F (`Kether.Garden.garden_concrete_simultaneous_domination`)**:
  `max (FOU10_NoTheta h) (OrigLNGN_WOInf h) < min (KetherHier h 0 googol) (min ...)`
  (strictly below `K_0(10^100)`, `ketherMirrorNumber h`, and `ketherNumber h`),
  with transitivity corollaries for `OrigLNGN_Inf`, `OrigLNGN_Valid`, and
  `GardenCanonical`.
- **Theorem G (`Kether.Garden.exists_wo_model_dominated_by_kether`,
  `Kether.Garden.exists_henkin1_model_dominated_by_kether`)**:
  Existential single-model domination realized by a coherent strict well-order `R`
  on `V_K` (and hence by a valid `Henkin₁` family).
-/
