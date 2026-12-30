# Project KETHER — Level IV (`v0.2.0`) Technical Specification (`Comparison/Garden`)

**Status:** Frozen v0.2.0-pre (Dual-Reviewed by Neon High Red-Team & Astra 6.3)  
**Frozen Base Commit:** `e0797e8` (`master`, `Project-KETHER v0.1.0`, DOI `10.5281/zenodo.25468085`)  
**Toolchain Lock:** Lean `v4.37.0` / Mathlib4 `v4.37.0` (`rev b19a33db3379b26e9dd8e640ee93c4f0548fca0a`)  
**License:** Apache-2.0

---

## 0. Hard Guardrails, Allowlist & Engineering Discipline

### 0.1 Frozen Core & Additive Allowlist
- **0-byte diff** on all 50 existing tracked files (41 `.lean` files + 9 config/doc files) in `D:\KETHER-Lab\Projects\Kether` during development (including `SPEC.md`, `Kether.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and all 40 existing `Kether/*.lean` files).
- **Permitted new files (allowlist):**
  - `LEVEL4_SPEC.md`
  - `Kether/Comparison/Garden.lean`
  - `Kether/Comparison/Garden/*.lean`
  - `Kether/AuditLevel4.lean`
- **Build & verification commands (no modifications to `lakefile.toml` during dev):**
  - Single-file direct check (workers & root): `lake env lean <file>.lean` (`LEAN_NUM_THREADS=3`, exit 0, 0 diagnostics, `≤ 15.0s` hard ceiling with precompiled upstream `.olean`s on this workstation).
  - Milestone integration build (root only, never concurrent): `lake build +Kether.Comparison.Garden.<Module>` and `lake build +Kether.AuditLevel4`.

### 0.2 Epistemic, Axiom & Source-Hygiene Policy
- **Permitted transitive kernel axioms:** `{propext, Classical.choice, Quot.sound}` only (verified by `#print axioms` on every public Level IV declaration in `Kether/AuditLevel4.lean`).
- **Forbidden in authored Level IV source (comment-stripped static scan = 0 hits):** `sorry`, `admit`, `sorryAx`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `Classical.choose`, `HEq`, `WellFounded.fix`, `Acc.rec`, `cast`.
- **Large-cardinal parameter:** `h : ∃ κ : Ordinal.{0}, TI κ` (`Kether.TI.{0}`) is strictly a local theorem parameter on all Garden-tower/domination theorems (Theorems B–G), never a global `axiom`; Theorem A (`literal_multivar_henkin_inconsistent`) and pure syntax/coding certificates require no large-cardinal hypothesis.
- **Strict `SPEC.md §2.1–2.2` Language Isolation:** All Level IV naming formulas live in Kether's frozen **9-character pure `{∈}` prefix syntax** (`Kether.Formula`: `x, b, s, z, e, m, n, c, q`). No object-language `U`, `Θ`, `R`, or free constants are added.
- **Gen-6 Lean 4.37 Performance Rules:**
  - Default `200000` heartbeats (`0` `set_option maxHeartbeats`);
  - Minimize linter suppressions (match Kether's clean `weak.linter.mathlibStandardSet = true` hygiene);
  - No `ChoraRelComb`-style record wrappers whose `.form` projections unfold across `@[expose] public section`;
  - Use `*_eval_gen` / `*_len_le_gen` and monomorphic affine depth bounds `L_f(d) ≤ C_f + K_f * d` truncated layerwise (`norm_num`/`omega`); never use `decide` on compound formula `.len`;
  - Never call `PrimrecRepresent.primrec_representable` (or `lenCode_representable`/`wellScopedCode_representable`) inside length-certified formulas;
  - `∀ G` minimal closure uses **strictly positive signed truth/falsity clauses `G(b, P, ρ)` ($b \in \{0, 1\}$)** (one-way `→`, zero `iffF`, `≤ 2` quantifiers per `def`);
  - `400–700 LOC` target module size; strict ≤ 2 concurrent `Gemini Helium (High)` workers with disjoint write sets and zero concurrent `lake build`.

---

## 1. Disambiguated Notation & Semantic Conventions (P0-6 Frozen)

### 1.1 Ordinal Tower & Ambient Rank Heights
For `h : ∃ κ : Ordinal.{0}, TI κ`:
- $\tau := \mathrm{Kether.leastTI}.\{0\}\ h$ (the least Totally Indescribable ordinal; proved strongly inaccessible & initial in `Kether/LeastTI.lean`).
- $\lambda_\alpha := \mathrm{gardenInacc}\ h\ \alpha$ (transfinite iteration of `leastInaccAbove h`):
  - $\lambda_0 := \mathrm{leastInaccAbove}\ h\ 0$,
  - $\lambda_{\alpha+1} := \mathrm{leastInaccAbove}\ h\ \lambda_\alpha$,
  - for limit $\eta$: $\lambda_\eta := \mathrm{leastInaccAbove}\ h\ (\sup_{\beta < \eta} \lambda_\beta)$ (**strictly non-continuous at countable limits**, so every $\lambda_\alpha$ is genuinely strongly inaccessible with $\lambda_\alpha.\mathrm{card}.\mathrm{ord} = \lambda_\alpha$).
- $K := \lambda_{\varepsilon_0} = \mathrm{kappaEps0}\ h := \mathrm{leastInaccAbove}\ h\ (\sup_{\alpha < \varepsilon_0} \lambda_\alpha) < \tau$.
- Layer universes: $A_\alpha := V_{\lambda_\alpha} = \mathrm{ZFSet.vonNeumann}\ \lambda_\alpha$ ($\alpha < \varepsilon_0$), and ambient Garden domain $A := V_K \in V_\tau$.
- **Uniform naming height:** Any limit ordinal $\delta$ satisfying $K < \delta$ (so $K + \omega \le \delta$, covering simultaneously $\delta = \tau$, $\delta = \tau + \omega$, and $\delta = \tau + \omega \cdot 10^{100}$).
- **Rank invariant (P1-3):** Every internally encoded witness (assignment graphs, satisfaction tables, layerwise Henkin functions, well-orders $R \subseteq A \times A$) satisfies finite overhead $\mathrm{rank}(X) \le K + c_X < K + \omega \le \delta$, discharged via shared lemmas `rank_lt_limit_of_le_add_nat` and `mem_ambient_of_rank_le_add_nat`.

### 1.2 Total Local Universe Operator $u_\alpha$ (Astra §4.1)
For $\alpha < \varepsilon_0$, the local universe operator $u_\alpha : \mathrm{ZFSet}.\{0\} \to \mathrm{ZFSet}.\{0\}$ is total on `ZFSet.{0}` (and maps $A_\alpha \to A_\alpha$):
$$u_\alpha(x) := \begin{cases} A_\beta, & \text{if } \exists \beta < \alpha,\ x = \beta.\mathrm{toZFSet}, \\ \emptyset, & \text{otherwise.} \end{cases}$$
Specifically, non-ordinals, ordinals $\ge \alpha$ (including $\alpha$ itself and ordinals in $[\alpha, \lambda_\alpha)$), and out-of-range sets map deterministically to $\emptyset \in A_\alpha$.

### 1.3 Source-Faithful Japanese Syntax, Coding & Aggregation (P0-6)
Ported verbatim from `Chora/OrigCNFSyntax`, `OrigSymbolCode`, `OrigMetaCode`, `OrigEval`, grounded in `LNGN_Japanese_Original_Wikitext.txt`:
- **CNF address map:** `origCnf : ℕ → CNFOrd` via exact prime-factorization recursion (all 8 regressions including `origCnf 17 = ω`, surjective onto `< ε₀`). Write $\alpha(i) := (\mathrm{origCnf}\ i).\mathrm{val}.\mathrm{toOrdinal} < \varepsilon_0$.
- **Duplicate addresses:** Distinct addresses $i \neq j$ with $\alpha(i) = \alpha(j)$ share the exact same ordinal-layer interpretation $(A_{\alpha(i)}, u_{\alpha(i)}, \Theta_{\alpha(i)})$.
- **13-kind 4-tuple `OrigSymbol`**, `origEncode a = 2^a.length * ∏ p_{k+1}^{a_k} - 1`, verbatim unparenthesized membership atoms `toTokens (.mem t₁ t₂) = toTokensTerm t₁ ++ [.mem] ++ toTokensTerm t₂` (matching Japanese original L97 `\ulcorner c_0 \urcorner \ulcorner \in \urcorner \ulcorner x_1 \urcorner`, strictly tighter than Chora `v0.1.0`'s outer-parenthesized `.mem`), parenthesized `.imp`/`.neg`/`.ex`/`.univ`/`.theta`, and `origMetaCode_injective`.
- **Extra signature symbols:** `const i`, `func a i`, `rel a i` take trivial `∅` / `False` interpretations (per JP original L76).
- **Universal-closure capture-avoiding `OrigDefIn_With` (vs literal JP L171):** Literal Japanese L171 defines `IsDefinition(P)` syntactically as $\exists x_0\,(P \land \forall x_1\,(P[x_1/x_0] \to x_1 = x_0))$, where $\forall x_1$ captures any free occurrence of $x_1$ in $P$ if $x_1 \in \mathrm{FV}(P)$. Our `OrigDefIn_With h Θ_fam i P m` adopts the standard **capture-avoiding semantic uniqueness** together with **universal closure** over all remaining free variables: for every `env : ℕ → ZFSet.{0}` into $A_{\alpha(i)}$, $\exists! a \in A_{\alpha(i)},\ \mathrm{OrigEvalWith}\ A_{\alpha(i)}\ u_{\alpha(i)}\ (\vec{\Theta}\ \alpha(i))\ P\ (\mathrm{update}\ \mathrm{env}\ 0\ a)$ and `vnNat m` witnesses it (equivalently, $\forall \mathrm{env} \in A_{\alpha(i)}^\omega,\ \forall a \in A_{\alpha(i)},\ \mathrm{OrigEvalWith}\ \dots\ (\mathrm{update}\ \mathrm{env}\ 0\ a) \leftrightarrow a = \overline{m}$). This agrees identically with literal L171–L173 whenever $x_1 \notin \mathrm{FV}(P)$ (in particular for all intended single-variable definitions $\mathrm{FV}(P) \subseteq \{0\}$), while intentionally avoiding accidental $x_1$-capture on multi-variable formulas.
- **Aggregation rule (distinct numerical outputs, JP original L173):**
  $$\mathrm{Cand}(n) := \{ m \in \mathbb{N} \mid \exists i < n,\ \exists P : \mathrm{OrigFormula},\ \mathrm{origMetaCode}\ P < n \land \mathrm{DefIn}(i, P, m) \},$$
  $$\mathrm{StepSum}(n) := \sum_{m \in \mathrm{Cand}(n).\mathrm{toFinset}} m, \qquad \mathrm{Number} := \mathrm{StepSum}^{[10]}(\mathrm{hyper10}),$$
  where $\mathrm{hyper10} := \mathrm{knuthUp}\ 10\ 10\ 10 = 10 \uparrow^{10} 10$.
- **Required M0 evaluator hygiene lemmas:** `origEvalWith_congr_freeVars`, `origEvalWith_thetaFree_independent`, `origEvalWith_closed_independent`, `origEvalWith_singleton_freeVars`, `origMetaCode_injective`.

---

## 2. Three Completion Semantics & Five-Term Interpretation Hierarchy

For $\alpha < \varepsilon_0$ and a $\Theta$-free formula $P$ (`hasTheta P = false`), let
$$W_\alpha(P) := \{ a \in A_\alpha \mid \mathrm{OrigEvalWith}\ A_\alpha\ u_\alpha\ (\lambda\_.\emptyset)\ P\ (\lambda\_.\ a) \}.$$

1. **Weak `Henkin₁` completion (`IsHenkin1Valid h α Θ`):**
   $\Theta : \mathrm{ZFSet}.\{0\} \to \mathrm{ZFSet}.\{0\}$ maps $A_\alpha \to A_\alpha$ and for every `P : OrigFormula` and `j : ℕ`, if `hasTheta P = false`, `freeVars P ⊆ {j}`, and $W_\alpha(P) \neq \emptyset$, then $\Theta(\overline{\mathrm{origMetaCode}(P)}) \in W_\alpha(P)$.  
   *(No forced default on invalid/empty/closed/multi-var/`Θ` codes; by `origEvalWith_closed_independent`, `freeVars P ⊆ {j}` and `freeVars P = {j}` determine the exact same class of valid functions.)*
2. **Coherent well-order-induced `Henkin₁` completion (`thetaOfWellOrder h R α`):**
   Given a strict well-order $R \subseteq A \times A$ on $A = V_K$:
   $$\Theta_\alpha^R(c) := \begin{cases} \min_R W_\alpha(P), & \text{if } \exists P, j,\ \mathrm{hasTheta}\ P = \mathrm{false} \land \mathrm{freeVars}\ P = \{j\} \land c = \overline{\mathrm{origMetaCode}(P)} \land W_\alpha(P) \neq \emptyset, \\ \emptyset, & \text{otherwise.} \end{cases}$$
   When $R_0$ is `WellOrderingRel` restricted to $A = V_K$, $\Theta_\alpha^{R_0} = \mathrm{origHenkinAt}\ h\ \alpha$ extensionally (matching the global-well-order reference selector `OrigLNGN h` under the verbatim unparenthesized-`∈` coding).
3. **Five-Term Hierarchy (non-interchange of `min` and iteration frozen):**
   - `GardenCanonical h` ($C$): `hasTheta P = false` restriction of `OrigDefIn_With`.
   - `OrigLNGN_Valid h` ($V$): `OrigDefIn_Valid h i P m := ∀ Θ, IsHenkin1Valid h (α(i)) Θ → OrigDefIn_With h (const Θ) i P m`.
   - `OrigLNGN_Inf h` ($I$): $\min \{ \mathrm{OrigLNGN\_With}(h, \vec{\Theta}) \mid \mathrm{IsHenkin1ValidFamily}(h, \vec{\Theta}) \}$ (minimizing over ONE fixed ordinal-indexed family across all 10 steps).
   - `OrigLNGN_WOInf h` ($\mathrm{WOInf}$): $\min \{ \mathrm{OrigLNGN\_With}(h, \vec{\Theta}^R) \mid \mathrm{IsStrictWellOrderOn}(R, A) \}$ (minimizing over ONE fixed ambient well-order $R$ of $V_K$ across all 10 steps).
   - `OrigLNGN h` ($O$): Global-`WellOrderingRel`-induced single-model reference value `OrigLNGN_With h (origHenkinAt h)` (under Kether Level IV's verbatim unparenthesized-`∈` coding).
4. **Historical FOU benchmark (`FOU10_NoTheta h`):**
   10-character `{=, ∈, U}` de Bruijn syntax (no `Θ`) evaluated over $(V_K, \in, u_K)$ (with $u_K(\beta.\mathrm{toZFSet}) = A_\beta$ for $\beta < \varepsilon_0$, else $\emptyset$), 10-step forward iteration from `hyper10` (explicitly labeled as a Kether-defined `Θ`-free FOU benchmark, not conflated with the Japanese coding).

---

## 3. Principal Flagship Theorems (Theorems A–G)

Let $B(h) := \min\big(D_\tau(10^{100}),\ \min(\mathrm{ketherMirrorNumber}\ h,\ \mathrm{ketherNumber}\ h)\big)$.

- **Theorem A (`literal_multivar_henkin_inconsistent`):** Any domain with $\ge 2$ distinct elements admits no literal multi-variable Henkin selector (`P ≡ x₀ = x₁`).
- **Theorem B (`exists_wo_henkin1_exceeding_any_bound` & `exists_henkin1_family_exceeding_any_bound`):**  
  $$\forall N : \mathbb{N},\ \exists R,\ \mathrm{IsStrictWellOrderOn}(R, V_K) \land N < \mathrm{OrigLNGN\_With}(h, \vec{\Theta}^R)$$
  proved via the nontrivial witness formula `origNonempty0` ($P(x_0) \equiv \exists x_1\,(x_1 \in x_0)$, i.e., $x_0 \neq \emptyset$, whose witness set is $U(0) \setminus \{\emptyset\} \ni \overline{M}$ for every $M \ge 1$) combined with `promotedWellOrderOn` and an explicit **10-step fixed-budget persistence lemma** ($B_0 \le \mathrm{hyper10}$, $\forall n \ge B_0,\ F_{\vec{\Theta}^R}(n) \ge \max(N+1, B_0)$). Public wording: *No natural-number bound independent of the Henkin interpretation can dominate all admissible (even coherent well-order-induced) single-model Garden values.*
- **Theorem C (Anti-Collapse & Semantic Preservation):**
  1. `henkin1_recovers_sentence_truth`: for every `Θ`-free sentence $\sigma$ and every `IsHenkin1Valid h α Θ`, $\Theta(\overline{\mathrm{origMetaCode}(Q_\sigma)}) = \overline{1} \iff \mathcal{A}_\alpha \models \sigma$.
  2. `origWOU0_strict_wellOrder_of_henkin1`: for every `IsHenkin1Valid h 1 Θ`, $\Theta(\overline{\mathrm{origMetaCode}(\mathrm{origWOU0Formula})}) \in A_1$ is an **external** strict well-order of $A_0$ (reflecting full subsets of $A_0$ inside $A_1$).
- **Theorem D (`garden_five_term_chain`):**
  $$\mathrm{GardenCanonical}\ h \le \mathrm{OrigLNGN\_Valid}\ h \le \mathrm{OrigLNGN\_Inf}\ h \le \mathrm{OrigLNGN\_WOInf}\ h \le \mathrm{OrigLNGN}\ h.$$
- **Theorem E (Uniform Pure-`{∈}` Representation):** Fixed parameter-free `Kether.Formula`s `fou10NoThetaFormula` and `origLngnWOInfFormula` (independent of `h` and `δ`) satisfying `.len < 10 ^ 100` and naming `FOU10_NoTheta h` and `OrigLNGN_WOInf h` respectively in $(V_\delta, \in)$ for every limit ordinal $\delta > K$.
- **Theorem F (`garden_concrete_simultaneous_domination`):**
  $$\max(\mathrm{FOU10\_NoTheta}\ h,\ \mathrm{OrigLNGN\_WOInf}\ h) < B(h),$$
  with `GardenCanonical h`, `OrigLNGN_Valid h`, `OrigLNGN_Inf h < B(h)` as immediate transitivity corollaries. *(Concrete `ketherMirrorNumber h < ketherNumber h` is explicitly out of scope for `v0.2.0`.)*
- **Theorem G (`exists_wo_model_dominated_by_kether`):**
  $$\exists R,\ \mathrm{IsStrictWellOrderOn}(R, V_K) \land \mathrm{OrigLNGN\_With}(h, \vec{\Theta}^R) < B(h).$$

---

## 4. Source-Fidelity Matrix (Japanese Original → Kether Level IV)

| Japanese Original (`LNGN_Japanese_Original_Wikitext.txt`) | Kether Level IV Formalization | Repair / Calibration Note |
|---|---|---|
| `CNF : ℕ → ε₀` (L158–167) | `origCnf` (verbatim prime recursion) | Exact match; 8 kernel regressions verified |
| 13-kind `Symbol`, `Encode`, `MetaCode`, `t₁ ∈ t₂` (L45–112) | `OrigSymbol`, `origEncode`, `toTokens`, `origMetaCode` | Exact match incl. unparenthesized `t₁ ∈ t₂` (L97); `origMetaCode_injective` proved |
| `c_i, f_{a,i}, r_{a,i}` (L76) | Interpreted as `∅` / `False` | Matches JP author's explicit note L76 |
| `Henkin_{i,P}` (L117) | `IsHenkin1Valid` / `thetaOfWellOrder` | Multi-var schema proved inconsistent (Thm A); repaired to unary `Θ`-free `Henkin₁` |
| $T = \mathrm{ZF}_L \cup \{U_1, U_2, U_3\}$ (L124–133) | Standard inaccessible tower $A_\alpha = V_{\lambda_\alpha}$ ($\alpha < \varepsilon_0$) | Explicit local $u_\alpha$ totality (§1.2); explicit `h : ∃ κ, TI κ` parameter |
| `IsDefinition(P)`, `Definable(m, i, P)` (L171–173) | Capture-avoiding universal-closure `OrigDefIn_With` | Agrees with L171–173 when $x_1 \notin \mathrm{FV}(P)$ (incl. all $\mathrm{FV}(P) \subseteq \{0\}$); intentionally avoids $\forall x_1$ variable capture of free $x_1$ via semantic `Function.update` and closes extra free variables universally |
| $f(n)$ sum over `m`, $f^{10}(10\uparrow^{10}10)$ (L173–183) | Distinct-`m` `Finset.sum id`, 10-step from `hyper10` | Exact match; fixed-family minimization for `Inf`/`WOInf` |
| Historical FOU benchmark | `FOU10_NoTheta` | Clearly labeled as Kether's `Θ`-free 10-char FOU benchmark |

---

## 5. Execution DAG & Milestone Exit Criteria

| Milestone | Mode | Main Deliverables | Exit Criterion |
|---|---|---|---|
| **M0** | Root (Neon) | Meta-layer port (`InaccReflect`, `CNFOrd`, `KnuthUp`, `InaccTower`, `Grothendieck`, `OrigCNFSyntax`, `OrigSymbolCode`, `OrigMetaCode`, `OrigEval`, `OrigHenkin`, `OrigHenkinWitnesses`, `GardenTargets`) | Theorems A, B (incl. 10-step persistence + WO version), C (`Q_σ` + `WO(U(0))`), D (5-term chain), `FOU10_NoTheta` all compile (`lake build`, 0 warnings) |
| **M0.5** | Root (Neon) | High-risk vertical slice: finite rank overhead lemmas `< K + ω`, `ZFSet.{0}` smallness/graph transport (`ω → A_α`, `R ⊆ A × A`), signed minimal-closure satisfaction prototype `G(b, P, ρ)` with negation + quantifier, and `iterOneAt` `hyper10` recurrence check | All 4 risks verified cleanly in ≤ 15s/file, 200k heartbeats |
| **M1** | Root / 1 Worker | Affine cost calculus (`varCost`, `L_f(d) ≤ C_f + K_f * d`), length lemmas for reused Kether builders (`addAt`/`mulAt`/`natPairAt`/`isFiniteOrdAt`/`isVonNeumannAt`), `hyper10At` (`< 20,000` chars) | Concrete `hyper10Formula.len < 25000` & semantic proof |
| **M2A ∥ M2B** | 2× Helium (High) | M2A: 9-char arithmetic, prime/padic, `origEncodeAt`, Japanese syntax/token tree; M2B: canonical `PreCNF` domain + order-isomorphism graph to `ε₀` + duplicate-address bridge + `finSumAt` | Both pass `lake env lean` ≤ 15s, Root merges & `lake build` |
| **M3A → M3B** | Helium (High) + Root | M3A: Pure-`{∈}` `Inacc*(λ)` (direct 2-clause or external repl), tower graph $H$, $U_\alpha$, $V_K$ uniform at limit $\delta > K$; M3B: signed `FOU10_NoTheta` satisfaction + 10-step binary tree → first concrete $10^{100}$ domination theorem | `fou10NoTheta_lt_B` compiles cleanly |
| **M4A → M4B** | Helium (High) + Root | M4A: signed `OrigSat` minimal closure (`G(b, P, ρ)`) for `useTheta = false/true` + `thetaOfWellOrder` in pure `{∈}`; M4B: `origStepSumAt`, 10-step binary tree, `min_R` over well-orders of $V_K$ → Theorems E, F, G | All Theorems A–G compile cleanly |
| **M5** | Root (Neon) | `Kether/Comparison/Garden.lean`, `Kether/AuditLevel4.lean` (`#print axioms` on every public decl), static scan, frozen-41 0-byte diff check, timing table, dual red-team pack (Neon + Astra 6.3) | Full audit PASS, ready for `v0.2.0` seal |
