# Project KETHER (*Kether Reflection Hierarchy*)

[![Lean 4](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.37.0-informational.svg)](https://github.com/leanprover-community/mathlib4)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification--axiom-audit)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#verification--axiom-audit)
[![License](https://img.shields.io/badge/License-Apache_2.0-orange.svg)](LICENSE)
[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/Phago000/Project-KETHER/blob/main/colab/Project_KETHER_Independent_Verify.ipynb)

**Project KETHER** (*Route A++*) is an end-to-end, machine-checked **Lean 4.37.0 / Mathlib4** formalization of a minimal 9-character first-order set-theoretic naming hierarchy $D_\gamma(n)$, internalized Tarski truth with uniform finite rank slack, uniform cross-ordinal $+\omega$ finite-ladder iteration domination, Totally Indescribable ($\mathrm{TI}$) reflection phase transitions at the least $\mathrm{TI}$ ordinal $\kappa_0$, and two flagship large numbers: **Kether's Mirror** (`ketherMirrorNumber`) and **The Kether Number** (`ketherNumber`).

> **Zero `sorry` · Zero custom global `axiom` · Zero `native_decide` · 38 core modules (34,200+ LOC, 1,194 unique public declarations) · Independently cross-OS 0-DIFF verified on Linux x86_64.**

---

## 1. Core Design: The Frozen 9-Character Object Language $\mathcal{L}_\in$

Every naming formula in Project KETHER lives inside a strictly isolated, parameter-free 9-character prefix syntax (`Kether/Syntax.lean`, frozen in [`SPEC.md`](SPEC.md)):

- **Alphabet (size 9, unit cost per symbol):** `x` (unique free variable), `b` (bound variable prefix), `s` / `z` (unary de Bruijn relative index), `e` (`=`), `m` (`∈`), `n` (`¬`), `c` (`∧`), `q` (`∃`).
- **Proof-guarded semantics (`Kether/Semantics.lean`):** Evaluation `Eval` requires an explicit `WellScoped d φ = true` proof (no default domain element fallback) and is proven equivalent to Mathlib's `FirstOrder.Language.BoundedFormula.Realize` (`eval_iff_realize`).
- **Full-domain unique naming (`Kether/Diagonal.lean`):** For any ordinal $\gamma \ge \omega$, a valid formula $\varphi$ names $k \in \mathbb{N}$ in $V_\gamma$ iff the von Neumann natural $\bar{k}$ is the **unique** element of the entire domain $V_\gamma$ satisfying $\varphi$.
- **Diagonal function:** Using a verified finiteness proof (`Set.Finite`),
  $$S_\gamma(n) := \big\{ k \in \mathbb{N} \mid \exists \varphi,\ |\varphi| \le n \land \mathrm{Name}_\gamma(\varphi, k) \big\}, \qquad D_\gamma(n) := 1 + \max\big(\{0\} \cup S_\gamma(n)\big).$$
- **Strict language isolation:** The reflection language $\mathcal{L}_{\mathrm{refl}} = \{\in, R\}$ used in Level III (`Kether/ReflectionSyntax.lean`) is completely isolated from the 9-character naming language $\mathcal{L}_\in$.

---

## 2. Flagship Large Numbers (`Kether/KetherNumber.lean`)

All large-cardinal assumptions are passed strictly as **explicit theorem/definition hypotheses** `h : ∃ κ : Ordinal.{u}, TI κ` — never asserted as global axioms. Let $\kappa_0 := \mathrm{leastTI}\ h$ be the least Totally Indescribable ordinal (machine-checked strongly inaccessible in `Kether/LeastTI.lean`).

Define the **Kether Reflection Hierarchy**:
$$K_\alpha(n) := \mathrm{KetherHier}\ h\ \alpha\ n := D_{\kappa_0 + \omega \cdot \alpha}(n).$$

| Name | Lean Identifier | Formula | Role |
| :--- | :--- | :--- | :--- |
| **Kether's Mirror** (咎数) | `ketherMirrorNumber h` | $J(10^{100}) := D_{\kappa_0 + \omega}(10^{100})$ | Single-step benchmark sitting right on the $+\omega$ elementary-equivalence phase-transition cliff above $V_{\kappa_0}$ |
| **The Kether Number** (凯瑟数) | `ketherNumber h` | $\mathrm{Keth}^{[10]}(10^{100})$, where $\mathrm{Keth}(n) := D_{\kappa_0 + \omega \cdot n}(n)$ | Ten-fold order-ladder diagonal flagship: each step feeds the previous output simultaneously into both model height ($\kappa_0 + \omega \cdot x$) and symbol budget ($x$) |

### Machine-Checked Properties of `ketherMirrorFn` & `ketherDiagFn`
- **Computable domination & uncomputability:** Both $J$ and $\mathrm{Keth}$ eventually strictly dominate every Mathlib `Computable` function $f : \mathbb{N} \to \mathbb{N}$ and are not computable (`ketherMirrorFn_not_computable`, `ketherDiagFn_not_computable`).
- **Definable-base domination:** For every $\alpha < \kappa_0$ definable without parameters in $V_{\kappa_0 + \omega}$ by a 9-character formula, $\exists C_\alpha,\ \forall n \ge C_\alpha,\ D_{\alpha + \omega}(n) < J(n)$ (`ketherMirrorFn_dominates_definable_base`).
- **Uniform step monotonicity:** $\exists C,\ \forall m\, n,\ C \le n \to K_m(n) < K_{m+1}(n)$ (`ketherHier_step_strict_lt`).
- **Iterated domination:** $\mathrm{Keth}(n)$ eventually strictly dominates $J^{[k]}(n)$ for all $k \le n$ (`ketherDiagFn_dominates_mirror_iter`), and for every fixed $m \in \mathbb{N}$, dominates $(D_{\kappa_0 + \omega \cdot m + j})^{[k]}(n)$ for all $j, k \le n$ (`ketherDiagFn_dominates_fixed_level_iter`).

---

## 3. Architecture & Audited Milestone History (38 Core Modules)

All five milestone tags are **annotated Git tags** independently verified on Linux x86_64 against Windows builds with **0-DIFF**:

| Milestone Tag | Commit | Scope | Modules | Public Decls | `Audit.lean` Surface |
| :--- | :--- | :--- | :---: | :---: | :---: |
| `kether-level0-v0.1` | `7f8db1d` | Spec lock & smoke tests | — | — | — |
| `kether-level1-v0.1` | `60f7de9` | 9-char AST, proof-guarded `Eval`, Mathlib bridge, `D_γ`, uniform $O(\log n)$ binary numerals, tower & pentation bounds | 18 | 441 | 86 |
| `kether-level1plus-v0.1` | `d30934f` | `Nat.Primrec` & `Computable` representability; `D_eventually_dominates_computable` & `D_omega_not_computable` (zero `D_mono`) | 24 | 530 | 110 |
| `kether-level2-v0.1` | `d5efdf0` | Gödel syntax coding, finite-function environments, uniform rank-slack $c=6$ internal Tarski truth table, uniform $+\omega$ & finite-ladder iteration domination across all limit ordinals | 32 | 910 | 142 |
| `kether-level3-v0.1` | `92044d0` | Isolated `LRefl` & `TI`, `leastTI` strong inaccessibility, simultaneous finite-level reflection, $+\omega$ elementary-equivalence separation, definable-base domination | 37 | 1,174 | 172 |
| **Capstone (`main`)** | *HEAD* | `Kether/KetherNumber.lean` (`KetherHier`, `ketherMirrorNumber`, `ketherNumber`, 20/20 cross-OS 0-DIFF) | **38** | **1,194** | **172 + 20** |

### Key Verified Theorems Across Levels
- **Level I+ (`Kether/Uncomputability.lean`):**
  - `D_eventually_dominates_computable` & `D_omega_not_computable`
- **Level II (`Kether/InternalSat.lean`, `Kether/JumpDomination.lean`, `Kether/LadderDomination.lean`):**
  - `eval_isSatTableAt_truthSet` & `eval_isSatTableAt_unique` (uniform rank slack $c = 6$, no circularity, no limit-ordinal assumption on ambient $\delta \ge \beta + 6$)
  - `uniform_plus_omega_domination`: $\exists C : \mathbb{N},\ \forall \gamma\text{ limit},\ \forall n \ge C,\ D_\gamma(n) < D_{\gamma+\omega}(n)$
  - `uniform_ladder_iteration_domination_forall`: $\exists C : \mathbb{N},\ \forall \gamma\text{ limit},\ \forall n \ge C,\ \forall m \le n,\ \forall k \le n,\ (D_{\gamma+m})^{[k]}(n) < D_{\gamma+\omega}(n)$
- **Level III (`Kether/ReflectionSyntax.lean` → `Kether/DefBaseDomination.lean`):**
  - `leastTI_isInaccessible`: $\kappa_0$ is a strongly inaccessible cardinal (`Cardinal.IsInaccessible`)
  - `finiteReflection`: $\forall M : \mathbb{N},\ \exists \alpha < \kappa_0,\ \forall m \le M,\ V_{\alpha+m} \equiv_{\mathcal{L}_\in} V_{\kappa_0+m}$
  - `omegaSeparation`: $\forall \alpha < \kappa_0,\ \neg(V_{\alpha+\omega} \equiv_{\mathcal{L}_\in} V_{\kappa_0+\omega})$
  - `def_plusω_dom`: $\forall \alpha < \kappa_0,\ \mathrm{DefinableOrd}\ (\kappa_0 + \omega)\ \alpha \to \exists C_\alpha,\ \forall n \ge C_\alpha,\ D_{\alpha+\omega}(n) < D_{\kappa_0+\omega}(n)$

---

## 4. Epistemic Calibration & Honest Scope Disclosures

Project KETHER adheres to strict epistemic discipline (`SPEC.md §1`):

1. **Conditional Large-Cardinal Hypothesis:** Every Level III and `KetherNumber.lean` theorem takes `h : ∃ κ : Ordinal.{u}, TI κ` as an explicit hypothesis. ZFC alone cannot prove the existence of a Totally Indescribable cardinal.
2. **Set Models vs. Proper-Class $V$ Comparisons:**
   - **Within set-sized ZFC models:** Because a Totally Indescribable cardinal $\kappa_0$ sits strictly above the least strongly inaccessible, hyper-inaccessible, Mahlo, and weakly compact cardinals (as well as $\varepsilon_0$-sequences of Grothendieck universes below $\kappa_0$), $V_{\kappa_0+\omega}$ and the 10-fold diagonal ladder $\mathrm{Keth}^{[10]}(10^{100})$ strictly exceed set-model realizations of first-order definability restricted to $V_\omega$, $V_{\kappa_{\mathrm{inacc}}}$, or $V_{\kappa_{\mathrm{Mahlo}}}$.
   - **Against informal proper-class $V$ definitions (e.g., Rayo's 2007 FOST over the entire proper class $V$, or higher-order/class-theory extensions such as MK / canonical LNGN over proper classes):** If the ambient proper-class universe $V$ is assumed to contain $\kappa_0$, then computing `ketherNumber` is expressible by a short first-order formula over $V$, so informal proper-class Rayo($10^{100}$) dominates any single fixed set-model $V_{\kappa_0+\omega \cdot n}$ function. By Tarski's undefinability theorem, full satisfaction over the proper class $V$ cannot be defined as a ZFC set function; Project KETHER stays strictly inside formalized `ZFSet` models so that every theorem is 100% machine-checked in Lean 4 without leaving standard axioms.
3. **`TI` Definition Bound (`2 ≤ r`):** Restricting `TI` to `2 ≤ r` in `ReflectionSyntax.lean` is mathematically equivalent to allowing `r = 0, 1` (via relativization to $V_\kappa$ / $V_{\kappa+1}$ inside $V_{\kappa+2}$), and `leastTI_isInaccessible` rules out vacuity.
4. **Countable Definable Scope & Non-Uniform $C_\alpha$:** `def_plusω_dom` / `ketherMirrorFn_dominates_definable_base` covers the countable set of parameter-free 9-character definable ordinals $\alpha < \kappa_0$ in $V_{\kappa_0+\omega}$, and its threshold $C_\alpha$ depends on the length of the defining formula for $\alpha$.
5. **Axiom & `Classical.choose` Transparency:** All 1,194 unique public declarations across all 38 modules depend **exclusively** on `{propext, Classical.choice, Quot.sound}` (with 206 zero-axiom declarations). One private finiteness helper in `Kether/Diagonal.lean:39` uses `Classical.choose` directly; Levels I+, II, III, and `KetherNumber.lean` contain **0** explicit `Classical.choose` calls. `D_mono` is isolated strictly to `Kether/Diagonal.lean` and never invoked in any domination proof.

---

## 5. Verification & Axiom Audit

### One-Click Independent Verification in Google Colab
Click the **Open in Colab** badge at the top of this README — or open [`colab/Project_KETHER_Independent_Verify.ipynb`](colab/Project_KETHER_Independent_Verify.ipynb) — to independently verify the entire repository from scratch on a clean Linux x86_64 VM (with live streaming build logs):
- Verifies all **5 annotated Git tags** and **45/45 audited file SHA-256 hashes**;
- Runs static forbidden-pattern scans (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `D_mono` isolation);
- Installs pinned Lean `v4.37.0`, downloads Mathlib cache, builds the full project;
- Re-checks `Kether/Audit.lean` (**172/172 0-DIFF**, normalized SHA-256 `695B4BBD2F4842B8969F3B5DBBAAC44E9574BA71E76018400C5CE0A34CEC25DE`), `Kether/KetherNumber.lean` (**20/20 0-DIFF**, normalized SHA-256 `D6C09AF80D1D3C33ED3B6A63A9EF118C378616ADD2D87FE920594C773F865A8D`), and all **38/38** core modules.

### Local Verification (Lean `v4.37.0`)
```bash
git clone https://github.com/Phago000/Project-KETHER.git
cd Project-KETHER
lake exe cache get
lake build
lake env lean Kether/Audit.lean
lake env lean Kether/KetherNumber.lean
```

---

## License

Released under the [Apache License 2.0](LICENSE).
