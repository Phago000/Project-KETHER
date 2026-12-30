# Project KETHER

[![Lean 4.37.0](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](https://lean-lang.org/)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25800710.svg)](https://doi.org/10.5281/zenodo.25800710)
[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/Phago000/Project-KETHER/blob/main/colab/Project_KETHER_Independent_Verify.ipynb)

A Lean 4.37.0 / Mathlib4 formalization of a 9-character first-order set-theoretic naming hierarchy $D_\gamma(n)$, internalized Tarski truth over finite-function environments, uniform $+\omega$ ladder domination, and reflection and separation results at the least Totally Indescribable ordinal $\kappa_0$.

Every module in the repository compiles with zero `sorry`, zero `native_decide`, and zero custom `axiom` declarations. The frozen v0.1.0 core (38 modules, 32,799 lines of Lean; 1,194 unique public declarations) and the purely additive v0.2.0 Level IV extension (`Kether/Comparison/Garden/`, 27 Lean files, 30,965 lines; 34 audited Level IV declarations in `Kether/AuditLevel4.lean`) depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The mathematical specifications are in [SPEC.md](SPEC.md) (Levels 0–III) and [LEVEL4_SPEC.md](LEVEL4_SPEC.md) (Level IV).

## The object language

Naming formulas live in a minimal 9-character prefix syntax for first-order set theory (`Kether/Syntax.lean`), using only `x`, `b`, `s`, `z`, `e` (`=`), `m` (`∈`), `n` (`¬`), `c` (`∧`), and `q` (`∃`), with unit cost per character and no constant or function symbols.

Semantics (`Kether/Semantics.lean`) is defined by `Eval`, which requires an explicit `WellScoped d φ = true` proof rather than falling back to a default domain element. `eval_iff_realize` proves equivalence with Mathlib's `FirstOrder.Language.BoundedFormula.Realize` over the rank model $M_\gamma = \{a : \mathrm{ZFSet} \mid a \in V_\gamma\}$.

For any ordinal $\gamma \ge \omega$, `Name γ hγ φ k` holds when the von Neumann natural $\bar{k}$ is the unique element of the entire domain $V_\gamma$ satisfying $\varphi$. Using a proved finiteness bound (`finite_candidates` in `Kether/Diagonal.lean`), define

$$S_\gamma(n) := \{ k \in \mathbb{N} \mid \exists \varphi,\ |\varphi| \le n \land \mathrm{Name}_\gamma(\varphi, k) \}, \qquad D_\gamma(n) := 1 + \max(\{0\} \cup S_\gamma(n)).$$

The reflection language $\{\in, R\}$ introduced in Level III (`Kether/ReflectionSyntax.lean`) is kept separate from the 9-character syntax and is never available to `Name` or $D_\gamma$.

## Main theorems

**Level I (syntax, semantics, binary numerals, fast growth)**
- `encode_injective`, `finite_formulasLe`, `ncard_formulasLe_le` (`Kether/Syntax.lean`)
- `eval_iff_realize`, `name_unique` (`Kether/Semantics.lean`)
- `lt_D_of_name`, `D_not_mem_candidates` (`Kether/Diagonal.lean`)
- Uniform $O(\log n)$ binary numeral naming across all $\gamma \ge \omega$, plus explicit exponential, power-tower, and pentation bounds (`Kether/BinaryNumerals.lean`, `Kether/TowerGrowth.lean`)

**Level I+ (computable domination)**
- `D_eventually_dominates_computable` and `D_omega_not_computable` (`Kether/Uncomputability.lean`): for any $\gamma \ge \omega$, $D_\gamma$ eventually strictly dominates every Mathlib `Computable` function $f : \mathbb{N} \to \mathbb{N}$ and is uncomputable.

**Level II (internal truth and uniform $+\omega$ domination)**
- `eval_isSatTableAt_truthSet`, `eval_isSatTableAt_unique`, `eval_satZeroAt_iff` (`Kether/InternalSat.lean`): internal Tarski truth table over finite-function environments with uniform finite rank slack $c = 6$ (valid in any $V_\delta$ with $\beta + 6 \le \delta$, without assuming $\delta$ is a limit ordinal).
- `uniform_plus_omega_domination` (`Kether/JumpDomination.lean`):

$$\exists C : \mathbb{N},\ \forall \gamma\ \text{limit},\ \forall n \ge C,\ D_\gamma(n) < D_{\gamma+\omega}(n).$$

- `uniform_ladder_iteration_domination_forall` (`Kether/LadderDomination.lean`):

$$\exists C : \mathbb{N},\ \forall \gamma\ \text{limit},\ \forall n \ge C,\ \forall m \le n,\ \forall k \le n,\ (D_{\gamma+m})^{[k]}(n) < D_{\gamma+\omega}(n).$$

**Level III (Totally Indescribable reflection and separation)**

All Level III results take the large-cardinal assumption `h : ∃ κ : Ordinal.{u}, TI κ` as an explicit hypothesis, where `TI κ` follows Harvey Friedman's first-order relation-expansion formulation (`Kether/ReflectionSyntax.lean`). Let $\kappa_0 := \mathrm{leastTI}\ h$.

- `leastTI_isInaccessible` (`Kether/LeastTI.lean`): $\kappa_0$ is a strongly inaccessible cardinal (`Cardinal.IsInaccessible`).
- `finiteReflection` (`Kether/FiniteReflection.lean`): for every $M \in \mathbb{N}$, there exists $\alpha < \kappa_0$ such that $V_{\alpha+m} \equiv_{\mathcal{L}_\in} V_{\kappa_0+m}$ for all $m \le M$.
- `omegaSeparation` (`Kether/OmegaSeparation.lean`): for every $\alpha < \kappa_0$, $\neg(V_{\alpha+\omega} \equiv_{\mathcal{L}_\in} V_{\kappa_0+\omega})$.
- `def_plusω_dom` (`Kether/DefBaseDomination.lean`): for every $\alpha < \kappa_0$ definable without parameters in $V_{\kappa_0+\omega}$ by a 9-character formula, there exists $C_\alpha \in \mathbb{N}$ such that $D_{\alpha+\omega}(n) < D_{\kappa_0+\omega}(n)$ for all $n \ge C_\alpha$.

**Level IV (`v0.2.0` — Comparison/Garden, purely additive)**

All Level IV files live under `Kether/Comparison/Garden/` with `Kether/Comparison/Garden.lean`, `Kether/AuditLevel4.lean`, and [LEVEL4_SPEC.md](LEVEL4_SPEC.md), leaving all 50 frozen v0.1.0 files byte-identical.

- `literal_multivar_henkin_inconsistent` (`Kether/Comparison/Garden/OrigHenkin.lean`, no large-cardinal hypothesis): on any domain of cardinality $\ge 2$, no total function satisfies the literal multivariable Henkin witness axiom.
- `exists_wo_henkin1_exceeding_any_bound` and `exists_henkin1_family_exceeding_any_bound` (`Kether/Comparison/Garden/GardenTargets.lean`): uniform arbitrary-choice unboundedness — for every $N \in \mathbb{N}$, there exists a coherent well-order of $V_K$ (and a valid weak $\mathrm{Henkin}_1$ family) whose 10-step `OrigLNGN_With` strictly exceeds $N$.
- `henkin1_recovers_sentence_truth` and `origWOU0_strict_wellOrder_of_henkin1` (`Kether/Comparison/Garden/OrigHenkin.lean`, `Kether/Comparison/Garden/OrigWOU0.lean`): per-sentence truth recovery for closed $\Theta$-free sentences and a genuine external strict well-order of $U(0)$ at layer 1.
- `garden_five_term_chain` (`Kether/Comparison/Garden/GardenTargets.lean`): five-term interpretation hierarchy `GardenCanonical h ≤ OrigLNGN_Valid h ≤ OrigLNGN_Inf h ≤ OrigLNGN_WOInf h ≤ OrigLNGN h`, with `exists_wo_realizing_origLNGN_WOInf`.
- `garden_concrete_simultaneous_domination` (`Kether/Comparison/Garden/OrigDomination.lean`, conditional on `h : ∃ κ : Ordinal.{0}, TI κ`): via fixed parameter-free pure-`{∈}` formulas of length $< 10^{100}$,
  `max (FOU10_NoTheta h) (OrigLNGN_WOInf h) < min (D (leastTI h) (10^100)) (min (ketherMirrorNumber h) (ketherNumber h))`,
  with existential single-model corollaries `exists_wo_model_dominated_by_kether` and `exists_henkin1_model_dominated_by_kether`.

## Kether's Mirror and The Kether Number

`Kether/KetherNumber.lean` defines the hierarchy $K_\alpha(n) := D_{\kappa_0 + \omega \cdot \alpha}(n)$ (`KetherHier h α n`) and two specific numbers parameterized by `h : ∃ κ : Ordinal.{u}, TI κ`:

- **Kether's Mirror** (咎数): `ketherMirrorNumber h`, defined as $D_{\kappa_0 + \omega}(10^{100})$, using $J(n) := K_1(n) = D_{\kappa_0 + \omega}(n)$.
- **The Kether Number** (凯瑟数): `ketherNumber h`, defined as $\mathrm{Keth}^{[10]}(10^{100})$, where $\mathrm{Keth}(n) := K_n(n) = D_{\kappa_0 + \omega \cdot n}(n)$.

Proved properties in `Kether/KetherNumber.lean` include:
- `ketherMirrorFn_not_computable`, `ketherDiagFn_not_computable`
- `ketherMirrorFn_dominates_definable_base`: $J$ eventually dominates $D_{\alpha+\omega}$ for every $\alpha < \kappa_0$ definable in $V_{\kappa_0+\omega}$
- `ketherHier_step_strict_lt`: uniform $C$ with $K_m(n) < K_{m+1}(n)$ for all $m$ and all $n \ge C$
- `ketherDiagFn_dominates_mirror_iter`: $\mathrm{Keth}(n)$ eventually dominates $J^{[k]}(n)$ for all $k \le n$
- `ketherDiagFn_dominates_fixed_level_iter`: for any fixed $m$, $\mathrm{Keth}(n)$ eventually dominates $(D_{\kappa_0+\omega\cdot m + j})^{[k]}(n)$ for all $j, k \le n$

## Layout and milestone tags

| Place | Contents |
| :--- | :--- |
| `Kether/` | 38 frozen v0.1.0 core modules (32,799 lines), `Audit.lean` (172 checks), `SmokeTest.lean`, plus additive Level IV (`Comparison/Garden/`, 27 Lean files, 30,965 lines, and `AuditLevel4.lean` with 34 checks) |
| `Kether.lean` | Frozen v0.1.0 root import file |
| `SPEC.md` | Frozen mathematical specification (Levels 0–III, v0.1) |
| `LEVEL4_SPEC.md` | Level IV (Comparison/Garden) specification and explicit semantic boundaries (v0.2.0) |
| `colab/` | Standalone Python notebook for v0.1.0 clean-VM verification on Google Colab (Level IV notebook and 0-DIFF log attached to the [v0.2.0 Release](https://github.com/Phago000/Project-KETHER/releases/tag/v0.2.0)) |

Five annotated milestone tags mark the audited checkpoints of the history:

| Tag | Commit | Core modules | Unique public decls | `Audit.lean` |
| :--- | :--- | :---: | :---: | :---: |
| `kether-level0-v0.1` | `7f8db1d` | — | — | — |
| `kether-level1-v0.1` | `60f7de9` | 18 | 441 | 86 |
| `kether-level1plus-v0.1` | `d30934f` | 24 | 530 | 110 |
| `kether-level2-v0.1` | `d5efdf0` | 32 | 910 | 142 |
| `kether-level3-v0.1` | `92044d0` | 37 | 1,174 | 172 |

`main` adds `Kether/KetherNumber.lean` (20 declarations, bringing the total to 38 core modules and 1,194 unique public declarations), `LICENSE`, this README, and the Colab verification notebook.

## Scope and assumptions

- **Explicit large-cardinal hypothesis.** Every Level III and `KetherNumber.lean` declaration takes `h : ∃ κ : Ordinal.{u}, TI κ` as an explicit parameter. ZFC does not prove the existence of a Totally Indescribable cardinal.
- **Set models vs. proper-class $V$.** Inside set-sized ZFC models, $\kappa_0$ sits strictly above the least strongly inaccessible, Mahlo, and weakly compact cardinals (as well as $\varepsilon_0$-sequences of Grothendieck universes below $\kappa_0$), so $D_{\kappa_0+\omega}$ and $\mathrm{Keth}^{[10]}(10^{100})$ sit well above first-order definability restricted to $V_\omega$, $V_{\kappa_{\mathrm{inacc}}}$, or $V_{\kappa_{\mathrm{Mahlo}}}$. Against informal definitions quantified over the entire proper-class universe $V$ (such as Rayo's 2007 FOST over $V$, or proper-class / higher-order extensions), assuming $\kappa_0 \in V$ lets a short formula over $V$ compute `ketherNumber`, so proper-class Rayo($10^{100}$) dominates any fixed set-model $V_{\kappa_0+\omega\cdot n}$. By Tarski's undefinability theorem, full satisfaction over the proper class $V$ cannot be defined as a ZFC set function; this repository stays inside formalized `ZFSet` models so that every proof checks in Lean 4 without leaving standard axioms.
- **`TI` bound `2 ≤ r`.** Restricting `TI` in `ReflectionSyntax.lean` to `2 ≤ r` is equivalent to including `r = 0, 1` via relativization to $V_\kappa$ and $V_{\kappa+1}$ inside $V_{\kappa+2}$.
- **Definable-base scope.** `def_plusω_dom` applies to the countable set of parameter-free 9-character definable ordinals $\alpha < \kappa_0$ in $V_{\kappa_0+\omega}$; the threshold $C_\alpha$ depends on the length of the defining formula.
- **Level IV scope and boundaries.** Theorem A (`literal_multivar_henkin_inconsistent`) requires no large-cardinal hypothesis; Theorems B–G are explicitly conditional on `h : ∃ κ : Ordinal.{0}, TI κ`. Unboundedness across varying coherent well-orders / weak $\mathrm{Henkin}_1$ families is not logical independence from ZFC; per-sentence truth recovery is not a uniform internal Tarski truth predicate; `garden_concrete_simultaneous_domination` dominates `FOU10_NoTheta` and `OrigLNGN_WOInf` (plus its lower chain), not the arbitrary fixed-choice `OrigLNGN h`; and `exists_*_model_dominated_by_kether` are existential corollaries. See [LEVEL4_SPEC.md](LEVEL4_SPEC.md) for all five explicit source-fidelity specifications.
- **Axioms and `Classical.choose`.** Across all 38 v0.1.0 core modules, 205 of the 1,194 unique public declarations use no axioms and the remaining 989 use subsets of `{propext, Classical.choice, Quot.sound}`. All 34 audited Level IV theorems in `Kether/AuditLevel4.lean` likewise depend strictly on subsets of `{propext, Classical.choice, Quot.sound}` (zero custom axioms, zero `sorry`). One private finiteness helper in `Kether/Diagonal.lean:39` calls `Classical.choose` directly; Levels I+ through III and `KetherNumber.lean` contain no explicit `Classical.choose` calls. `D_mono` appears only in `Kether/Diagonal.lean` and is never used in any domination theorem.

## Building and verification

Requires Lean `v4.37.0` (pinned in `lean-toolchain` and `lake-manifest.json`):

```bash
git clone https://github.com/Phago000/Project-KETHER.git
cd Project-KETHER
lake exe cache get
lake build
lake env lean Kether/Audit.lean
lake env lean Kether/KetherNumber.lean
# Level IV (v0.2.0 — Comparison/Garden):
lake build +Kether.Comparison.Garden +Kether.AuditLevel4
lake env lean Kether/AuditLevel4.lean
```

To reproduce the full check on a clean Linux x86_64 VM without installing Lean locally, open [colab/Project_KETHER_Independent_Verify.ipynb](colab/Project_KETHER_Independent_Verify.ipynb) in Google Colab. The notebook verifies the 5 annotated tags, checks SHA-256 hashes of all 45 audited files, scans for forbidden keywords (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, and `D_mono` isolation), builds the project with live output, and checks `Kether/Audit.lean` (172 declarations), `Kether/KetherNumber.lean` (20 declarations), and all 38 core modules.

## License

This project is licensed under the Apache License 2.0. See [LICENSE](LICENSE) for details.
