# Project KETHER — Mathematical & Formal Specification (v0.1)

**Project:** KETHER (*Kether Reflection Hierarchy*)  
**Status:** Frozen v0.1 (Approved by PM, Neon, and Astra)  
**Toolchain Lock:** Lean `v4.37.0` / Mathlib4 `v4.37.0` (`rev b19a33db3379b26e9dd8e640ee93c4f0548fca0a`)  
**Change Policy:** Only the human project owner (PM) may amend this file. No AI builder or agent may weaken or modify definitions in `SPEC.md` to make proofs pass.

---

## 1. Epistemic Discipline & Axiom Whitelist

### 1.1 Verification Status Labels
Every mathematical claim in this repository must carry one of four labels:
- `Proposed`: Design goal or conjecture.
- `Paper proof`: Informal/rigorous mathematical argument, not machine-checked.
- `Verified`: Compiled with zero `sorry` by the local Lean 4 kernel.
- `Audited`: Independently reviewed against `SPEC.md` and cleared by `#print axioms`.

### 1.2 Permitted Lean Axioms
All `Verified` / `Audited` core theorems may depend **only** on the standard Lean 4 / Mathlib axiom whitelist:
- `propext`
- `Classical.choice`
- `Quot.sound`

**Strictly forbidden:** `sorryAx`, custom global `axiom` declarations, and native evaluation axioms (`Lean.ofReduceBool`, `Lean.trustCompiler`; `native_decide` is banned in core proofs).  
Any large-cardinal assumption (Level III) **must** be passed as an explicit theorem hypothesis, never asserted as a global `axiom`.

---

## 2. Object Language & 9-Character Prefix Syntax

### 2.1 Minimal First-Order Set Theory
- **Non-logical symbols:** Only binary membership `∈`.
- **Logical primitives:** Equality `=`, negation `¬`, conjunction `∧`, existential quantification `∃`.
- **No free constants:** Numerals, ordinals, $V_\gamma$, satisfaction predicates, and arithmetic operations are **not** primitive symbols.

### 2.2 Strict Language Isolation (Naming vs. Reflection)
The reflection language $\{\in, R\}$ (Section 4.3) is used **exclusively** to state the large-cardinal property.  
The unary predicate $R$, its interpretation, and all reflection-specific parameters are **strictly unavailable** to the nine-character numeral-naming language. All object-language definitions and macros used for naming must ultimately expand completely into the original nine-character alphabet.

### 2.3 Inductive AST & Canonical Encoding
Define unindexed inductive types:
- `Index ::= z | s Index` (representing $0, 1, 2, \dots$)
- `Var ::= x | b Index` (`x` = unique free variable; `b i` = bound variable with de Bruijn **relative index** `i`, where `b z` binds to the innermost `∃`)
- `Formula ::= e Var Var | m Var Var | n Formula | c Formula Formula | q Formula`

**Alphabet** ($\Sigma$, size $9$; every character has cost $1$):  
`x`, `b`, `s`, `z`, `e` (`=`), `m` (`∈`), `n` (`¬`), `c` (`∧`), `q` (`∃`).

**Prefix encoding** `encode : Formula → List Char`:
- `encodeIdx z = ['z']`, `encodeIdx (s i) = 's' :: encodeIdx i`
- `encodeVar x = ['x']`, `encodeVar (b i) = 'b' :: encodeIdx i`
- `encode (e u v) = 'e' :: encodeVar u ++ encodeVar v`
- `encode (m u v) = 'm' :: encodeVar u ++ encodeVar v`
- `encode (n φ)   = 'n' :: encode φ`
- `encode (c φ ψ) = 'c' :: encode φ ++ encode ψ`
- `encode (q φ)   = 'q' :: encode φ`

**Symbol cost:** $|\varphi| := (\mathrm{encode}\ \varphi).\mathrm{length} \in \mathbb{N}$.  
(Example: `e x x` $\mapsto$ `"exx"`, length 3; `n (q (m (b z) x))` $\mapsto$ `"nqmbzx"`, length 6.)

### 2.4 Scope Validity
Define `WellScoped (d : ℕ) : Formula → Bool`:
- `WellScopedVar d x = true`
- `WellScopedVar d (b i) = (toNat i < d)`
- `WellScoped d (e u v) = WellScopedVar d u && WellScopedVar d v`
- `WellScoped d (m u v) = WellScopedVar d u && WellScopedVar d v`
- `WellScoped d (n φ)   = WellScoped d φ`
- `WellScoped d (c φ ψ) = WellScoped d φ && WellScoped d ψ`
- `WellScoped d (q φ)   = WellScoped (d + 1) φ`

A formula $\varphi$ is **valid** iff `WellScoped 0 φ = true`.  
*(Note: Syntactic occurrence of `x` is intentionally NOT required; in any domain with $\ge 2$ elements, sentences without `x` cannot uniquely name an element.)*

---

## 3. Semantics, Mathlib Bridge & Naming

### 3.1 Models
For any ordinal $\gamma$, let $V_\gamma := \mathrm{ZFSet.vonNeumann}\ \gamma$, and let the domain type be $M_\gamma := \{ a : \mathrm{ZFSet} \mid a \in V_\gamma \}$ equipped with restricted membership $\in$.  
Standard models for the large-number function require $\gamma \ge \omega$; finite models $V_1, \dots, V_4$ are used for unit audits only.

### 3.2 Proof-Guarded Semantics & Mathlib Equivalence
- The semantic evaluator `Eval` **must require a proof of well-scopedness** `h : WellScoped d φ = true` (or use the equivalent well-scoped subtype) at the corresponding binding depth `d`.
- **No arbitrary default domain element** may be used to interpret an out-of-scope bound variable.
- Semantic evaluation returns `Prop` (not necessarily a computable `Bool`).
- Bridge translator `translate` converts any `φ` with `h : WellScoped d φ = true` to Mathlib's `FirstOrder.Language.BoundedFormula LSet Unit d` using Mathlib's de Bruijn **levels** via index reversal:
  - `x ↦ Sum.inl ()`
  - `b i ↦ Sum.inr ⟨d - 1 - toNat i, _⟩`
- **Mandatory Bridge Theorem:** `Eval M φ h a env ↔ BoundedFormula.Realize (translate φ h) (fun _ => a) (reverse env)`.

### 3.3 von Neumann Naturals & Unique Naming
Define $\bar{0} = \emptyset$ and $\overline{k+1} = \bar{k} \cup \{\bar{k}\}$ in `ZFSet` (all $\bar{k} \in V_\gamma$ for $\gamma \ge \omega$).  
Define the naming relation for $\gamma \ge \omega$:
$$\mathrm{Name}_\gamma(\varphi, k) :\iff \exists h : \mathrm{WellScoped}\ 0\ \varphi = \mathrm{true},\ \forall a \in V_\gamma,\ \big(\mathrm{Eval}\ M_\gamma\ \varphi\ h\ a\ \mathrm{Fin.elim0} \iff a = \bar{k}\big).$$
Uniqueness is strictly over the **entire domain $V_\gamma$**, not merely over natural numbers.

---

## 4. Core Function & Kether Reflection Hierarchy (Route A++)

### 4.1 Candidate Set & Function $D_\gamma$
For $\gamma \ge \omega$ and $n \in \mathbb{N}$:
$$S_\gamma(n) := \big\{ k \in \mathbb{N} \mid \exists \varphi,\ |\varphi| \le n \;\land\; \mathrm{Name}_\gamma(\varphi, k) \big\}.$$
Using a verified proof that $S_\gamma(n)$ is finite (`Set.Finite` / `Finset`), define:
$$D_\gamma(n) := 1 + \max\big(\{0\} \cup S_\gamma(n)\big).$$
*(Implementation must use proved finiteness, never relying on Mathlib's default `sSup = 0` for unbounded sets.)*

### 4.2 Standard Jump Operator & Hierarchy
- **Step operator:** $\mathcal{J}(\gamma) := \gamma + \omega$ (for infinite limit ordinals $\gamma \ge \omega$).
- **Hierarchy addresses:** $\Gamma_\alpha(\gamma) := \gamma + \omega \cdot \alpha$, and $K_{\gamma,\alpha}(n) := D_{\gamma + \omega \cdot \alpha}(n)$.

### 4.3 Canonical Reflection Base (Level III)
Following Harvey Friedman's first-order relation-expansion characterization, an ordinal $\kappa$ is **Totally Indescribable**, written $\mathrm{TI}(\kappa)$, iff for all $r \ge 2$, all $R \subseteq V_\kappa$, and all first-order sentences $\varphi$ in the reflection language $\{\in, R\}$:
$$(V_{\kappa+r}, \in, R) \models \varphi \implies \exists \alpha < \kappa,\ (V_{\alpha+r}, \in, R \cap V_\alpha) \models \varphi.$$
Under the explicit hypothesis `h : ∃ κ, TI κ`, define $\kappa_0 := \min\{\kappa \mid \mathrm{TI}(\kappa)\}$ and $K_\alpha(n) := D_{\kappa_0 + \omega \cdot \alpha}(n)$.  
**Anti-smuggling rule:** No canonical number definition may select an arbitrary large ordinal address $\alpha$ to encode hidden numeric information.

---

## 5. Verification Roadmap (Current Status: All `Proposed`)

- **Level I (5 files: `Syntax`, `Semantics`, `Diagonal`, `Numerals`, `Audit`)**
  - Prefix encoding injectivity (`encode` injective), prefix decoding correctness, alphabet membership (`|Σ| = 9`), unconditional `3 ≤ len φ`, finiteness of `{φ | |φ| ≤ n}` and separate cardinality bound $\le \sum_{i=0}^{n} 9^i$.
  - Proof-guarded semantics & Mathlib equivalence bridge.
  - Uniqueness of naming, finiteness of $S_\gamma(n)$, $D_\gamma(n) > 0$, monotonicity ($m \le n \Rightarrow D_\gamma(m) \le D_\gamma(n)$).
  - **Uniform Sublinear Numeral Naming:**
    $$\exists a, b \in \mathbb{N},\ \exists \nu : \mathbb{N} \to \mathrm{Formula},\ \forall n \in \mathbb{N},\ |\nu(n)| \le a + b\lceil\log_2(n+1)\rceil \;\land\; \forall \gamma \ge \omega,\ \mathrm{Name}_\gamma(\nu(n), n)$$
    where $a, b$ and $\nu$ do not depend on $\gamma$ (preferring an explicit recursive computable $\nu$), yielding unboundedness of $D_\gamma$.
  - Toy model audits ($V_1 \dots V_4$) & axiom-clean $V_\omega$ instantiation.
- **Level I+ (Optional Independent Research Track — `Proposed`)**
  - Prove $D_\omega$ eventually strictly dominates every total computable function $f : \mathbb{N} \to \mathbb{N}$, and deduce that $D_\omega$ is uncomputable.
- **Level II (`InternalSat`, `Jump`)**
  - Internalized satisfaction via finite-function environments with uniform finite rank slack ($\exists c < \omega,\ \forall m < \omega,\ T_m \in V_{\gamma+m+c}$).
  - Uniform $+\omega$ domination: $\exists C \in \mathbb{N},\ \forall \gamma \ge \omega\text{ limit},\ \forall n \ge C,\ D_{\gamma+\omega}(n) > D_\gamma(n)$.
  - **Strengthened Finite-Ladder Iteration Domination** (with $D_\beta^{[0]}(n) := n$):
    $$\exists C \in \mathbb{N},\ \forall \gamma \ge \omega\text{ limit},\ \forall n \ge C,\ D_{\gamma+\omega}(n) > \max_{\substack{0 \le m \le n \\ 0 \le k \le n}} D_{\gamma+m}^{[k]}(n).$$
- **Level III (`Indescribable`, `Reflection`)**
  - Finite-level reflection: $\forall M < \omega,\ \exists \alpha < \kappa_0,\ \forall m \le M,\ V_{\alpha+m} \equiv V_{\kappa_0+m}$.
  - Limit-step separation: $\forall \alpha < \kappa_0,\ V_{\alpha+\omega} \not\equiv V_{\kappa_0+\omega}$.
  - Definable-base domination: $\forall \alpha < \kappa_0,\ \mathrm{Definable}_{V_{\kappa_0+\omega}}(\alpha) \Rightarrow \exists C_\alpha \in \mathbb{N},\ \forall n \ge C_\alpha,\ D_{\kappa_0+\omega}(n) > D_{\alpha+\omega}(n)$.
- **Level IV (`Comparison/Garden` — Independent Research Track)**
  - Source audit of `LNGN-Historical`, `LNGN-Source`, and `Garden-Canonical` (no comparison claims until structural, semantic, and length certificates are all `Audited`).
