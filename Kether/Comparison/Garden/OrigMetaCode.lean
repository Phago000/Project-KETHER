/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.Comparison.Garden.OrigSymbolCode

/-!
# Original syntax and its prefix code

The set_option linter.flexible false in
mutual inductive types `OrigTerm` / `OrigTermList` and the formula type
`OrigFormula` are serialised into lists of original symbols.  The serialisation
is prefix-free (with the length proviso for argument lists), hence the symbol
code induces an injective meta-code on formulas.  The final definitions compute
the occurrence of the `θ` symbol and the finite set of free variables.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section

namespace Kether.Garden

set_option linter.flexible false in
mutual
inductive OrigTerm : Type
  | var : ℕ → OrigTerm
  | const : ℕ → OrigTerm
  | univ : OrigTerm → OrigTerm
  | theta : OrigTerm → OrigTerm
  | func : ℕ → OrigTermList → OrigTerm
  deriving DecidableEq, Repr

inductive OrigTermList : Type
  | nil : OrigTermList
  | cons : OrigTerm → OrigTermList → OrigTermList
  deriving DecidableEq, Repr
end

inductive OrigFormula : Type
  | bot : OrigFormula
  | mem : OrigTerm → OrigTerm → OrigFormula
  | rel : ℕ → OrigTermList → OrigFormula
  | neg : OrigFormula → OrigFormula
  | imp : OrigFormula → OrigFormula → OrigFormula
  | ex : ℕ → OrigFormula → OrigFormula
  deriving DecidableEq, Repr

/-- The length of an argument list. -/
def OrigTermList.len : OrigTermList → ℕ
  | .nil => 0
  | .cons _ ts => ts.len + 1

set_option linter.flexible false in
mutual
/-- Token list of a term. -/
def toTokensTerm : OrigTerm → List OrigSymbol
  | .var i => [.var i]
  | .const i => [.const i]
  | .univ t => [.univ, .lp] ++ toTokensTerm t ++ [.rp]
  | .theta t => [.theta, .lp] ++ toTokensTerm t ++ [.rp]
  | .func i args => [.func args.len i] ++ toTokensTermList args

/-- Token list of an argument list; every argument is parenthesised. -/
def toTokensTermList : OrigTermList → List OrigSymbol
  | .nil => []
  | .cons t ts => [.lp] ++ toTokensTerm t ++ [.rp] ++ toTokensTermList ts
end

/-- Token list of a formula, in the original notation (unparenthesized `t₁ ∈ t₂` per JP L97). -/
def toTokens : OrigFormula → List OrigSymbol
  | .bot => [.bot]
  | .mem t₁ t₂ => toTokensTerm t₁ ++ [.mem] ++ toTokensTerm t₂
  | .rel i args => [.rel args.len i] ++ toTokensTermList args
  | .neg P => [.neg, .lp] ++ toTokens P ++ [.rp]
  | .imp P Q => [.lp] ++ toTokens P ++ [.imp] ++ toTokens Q ++ [.rp]
  | .ex i P => [.ex, .var i, .lp] ++ toTokens P ++ [.rp]

/-- Symbols that can start a term token list. -/
def isTermHead : OrigSymbol → Bool
  | .var _ | .const _ | .univ | .theta | .func _ _ => true
  | _ => false

/-- Symbols that can start a formula token list. -/
def isFormulaHead : OrigSymbol → Bool
  | .bot | .lp | .rel _ _ | .neg | .ex | .var _ | .const _ | .univ | .theta | .func _ _ => true
  | _ => false

theorem toTokensTerm_head_mem (t : OrigTerm) :
    ∃ (s : OrigSymbol) (rest : List OrigSymbol),
      toTokensTerm t = s :: rest ∧ isTermHead s = true := by
  cases t <;> simp [toTokensTerm, isTermHead]

theorem toTokens_head_mem (P : OrigFormula) :
    ∃ (s : OrigSymbol) (rest : List OrigSymbol),
      toTokens P = s :: rest ∧ isFormulaHead s = true := by
  cases P with
  | mem t₁ t₂ =>
      obtain ⟨s, rest, hTok, hs⟩ := toTokensTerm_head_mem t₁
      refine ⟨s, rest ++ [.mem] ++ toTokensTerm t₂, by simp [toTokens, hTok], ?_⟩
      cases s <;> simp [isTermHead, isFormulaHead] at hs ⊢
  | _ => simp [toTokens, isFormulaHead]

private theorem toTokensTerm_ne_head {t : OrigTerm} {s : OrigSymbol} {u v : List OrigSymbol}
    (hs : isTermHead s = false) (h : toTokensTerm t ++ u = s :: v) : False := by
  obtain ⟨s', rest, hTok, hs'⟩ := toTokensTerm_head_mem t
  rw [hTok] at h
  injection h with hss _
  subst hss
  simp [hs] at hs'

set_option linter.flexible false in
mutual
theorem toTokensTerm_append_inj :
    ∀ (t₁ t₂ : OrigTerm) (xs ys : List OrigSymbol),
      toTokensTerm t₁ ++ xs = toTokensTerm t₂ ++ ys → t₁ = t₂ ∧ xs = ys := by
  intro t₁ t₂ xs ys h
  cases t₁ <;> cases t₂ <;> simp [toTokensTerm] at h
  case var.var i j =>
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  case const.const i j =>
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  case univ.univ t t' =>
      obtain ⟨ht, hs⟩ := toTokensTerm_append_inj t t' (OrigSymbol.rp :: xs)
        (OrigSymbol.rp :: ys) h
      injection hs with _ hs
      subst ht
      exact ⟨rfl, hs⟩
  case theta.theta t t' =>
      obtain ⟨ht, hs⟩ := toTokensTerm_append_inj t t' (OrigSymbol.rp :: xs)
        (OrigSymbol.rp :: ys) h
      injection hs with _ hs
      subst ht
      exact ⟨rfl, hs⟩
  case func.func i args j args' =>
      obtain ⟨⟨hlen, hi⟩, htl⟩ := h
      obtain ⟨hargs, hxy⟩ := toTokensTermList_append_inj args args' xs ys hlen htl
      subst hi
      subst hargs
      exact ⟨rfl, hxy⟩

theorem toTokensTermList_append_inj :
    ∀ (ts₁ ts₂ : OrigTermList) (xs ys : List OrigSymbol),
      ts₁.len = ts₂.len →
      toTokensTermList ts₁ ++ xs = toTokensTermList ts₂ ++ ys → ts₁ = ts₂ ∧ xs = ys := by
  intro ts₁ ts₂ xs ys hlen h
  cases ts₁ <;> cases ts₂ <;> simp [toTokensTermList, OrigTermList.len] at h hlen
  case nil.nil =>
      exact ⟨rfl, h⟩
  case cons.cons t ts t' ts' =>
      obtain ⟨ht, hrest⟩ := toTokensTerm_append_inj t t'
        (OrigSymbol.rp :: (toTokensTermList ts ++ xs))
        (OrigSymbol.rp :: (toTokensTermList ts' ++ ys)) h
      injection hrest with _ hrest
      have hlen' : ts.len = ts'.len := by omega
      obtain ⟨hts, hxy⟩ := toTokensTermList_append_inj ts ts' xs ys hlen' hrest
      subst ht
      subst hts
      exact ⟨rfl, hxy⟩

theorem toTokens_append_inj :
    ∀ (P Q : OrigFormula) (xs ys : List OrigSymbol),
      toTokens P ++ xs = toTokens Q ++ ys → P = Q ∧ xs = ys := by
  intro P Q xs ys h
  cases P <;> cases Q <;> simp [toTokens, toTokensTermList] at h
  case bot.bot =>
      exact ⟨rfl, h⟩
  case bot.mem t₁ t₂ =>
      exact (toTokensTerm_ne_head rfl h.symm).elim
  case mem.bot t₁ t₂ =>
      exact (toTokensTerm_ne_head rfl h).elim
  case mem.mem t₁ t₂ t₁' t₂' =>
      obtain ⟨h₁, hrest⟩ := toTokensTerm_append_inj t₁ t₁'
        (OrigSymbol.mem :: (toTokensTerm t₂ ++ xs))
        (OrigSymbol.mem :: (toTokensTerm t₂' ++ ys)) h
      injection hrest with _ hrest
      obtain ⟨h₂, htail⟩ := toTokensTerm_append_inj t₂ t₂' xs ys hrest
      subst h₁
      subst h₂
      exact ⟨rfl, htail⟩
  case mem.rel t₁ t₂ i args =>
      exact (toTokensTerm_ne_head rfl h).elim
  case mem.neg t₁ t₂ Q =>
      exact (toTokensTerm_ne_head rfl h).elim
  case mem.imp t₁ t₂ P Q =>
      exact (toTokensTerm_ne_head rfl h).elim
  case mem.ex t₁ t₂ j Q =>
      exact (toTokensTerm_ne_head rfl h).elim
  case rel.mem i args t₁ t₂ =>
      exact (toTokensTerm_ne_head rfl h.symm).elim
  case rel.rel i args j args' =>
      obtain ⟨⟨hlen, hi⟩, htl⟩ := h
      obtain ⟨hargs, hxy⟩ := toTokensTermList_append_inj args args' xs ys hlen htl
      subst hi
      subst hargs
      exact ⟨rfl, hxy⟩
  case neg.mem P t₁ t₂ =>
      exact (toTokensTerm_ne_head rfl h.symm).elim
  case neg.neg P Q =>
      obtain ⟨hP, hrest⟩ := toTokens_append_inj P Q (OrigSymbol.rp :: xs)
        (OrigSymbol.rp :: ys) h
      injection hrest with _ hrest
      subst hP
      exact ⟨rfl, hrest⟩
  case imp.mem P Q t₁ t₂ =>
      exact (toTokensTerm_ne_head rfl h.symm).elim
  case imp.imp P Q P' Q' =>
      obtain ⟨hP, hrest⟩ := toTokens_append_inj P P'
        (OrigSymbol.imp :: (toTokens Q ++ OrigSymbol.rp :: xs))
        (OrigSymbol.imp :: (toTokens Q' ++ OrigSymbol.rp :: ys)) h
      injection hrest with _ hrest
      obtain ⟨hQ, htail⟩ := toTokens_append_inj Q Q'
        (OrigSymbol.rp :: xs) (OrigSymbol.rp :: ys) hrest
      injection htail with _ htail
      subst hP
      subst hQ
      exact ⟨rfl, htail⟩
  case ex.mem i P t₁ t₂ =>
      exact (toTokensTerm_ne_head rfl h.symm).elim
  case ex.ex i P j Q =>
      rcases h with ⟨hij, hrest⟩
      obtain ⟨hP, htail⟩ := toTokens_append_inj P Q (OrigSymbol.rp :: xs)
        (OrigSymbol.rp :: ys) hrest
      injection htail with _ htail
      subst hij
      subst hP
      exact ⟨rfl, htail⟩
end

theorem toTokens_injective : Function.Injective toTokens := by
  intro P Q h
  have h' : toTokens P ++ ([] : List OrigSymbol) = toTokens Q ++ [] := by simpa using h
  exact (toTokens_append_inj P Q [] [] h').1

/-- The meta-code of a formula, obtained from its symbol token list. -/
noncomputable def origMetaCode (P : OrigFormula) : ℕ :=
  origEncode ((toTokens P).map symCode)

theorem origMetaCode_injective : Function.Injective origMetaCode := by
  intro P Q h
  unfold origMetaCode at h
  have h₁ : (toTokens P).map symCode = (toTokens Q).map symCode := origEncode_injective h
  have h₂ : toTokens P = toTokens Q :=
    (List.map_injective_iff.2 symCode_injective) h₁
  exact toTokens_injective h₂

theorem finite_origFormulas_metaCode_lt (n : ℕ) :
    {P : OrigFormula | origMetaCode P < n}.Finite := by
  have hinj : Set.InjOn origMetaCode (origMetaCode ⁻¹' {m : ℕ | m < n}) := by
    intro P _ Q _ hPQ
    exact origMetaCode_injective hPQ
  exact Set.Finite.preimage hinj (Set.finite_lt_nat n)

set_option linter.flexible false in
mutual
/-- Whether a term contains a `θ` symbol. -/
def hasThetaTerm : OrigTerm → Bool
  | .var _ => false
  | .const _ => false
  | .univ t => hasThetaTerm t
  | .theta _ => true
  | .func _ args => hasThetaTermList args

/-- Whether an argument list contains a `θ` symbol. -/
def hasThetaTermList : OrigTermList → Bool
  | .nil => false
  | .cons t ts => hasThetaTerm t || hasThetaTermList ts

/-- Whether a formula contains a `θ` symbol. -/
def hasTheta : OrigFormula → Bool
  | .bot => false
  | .mem t₁ t₂ => hasThetaTerm t₁ || hasThetaTerm t₂
  | .rel _ args => hasThetaTermList args
  | .neg P => hasTheta P
  | .imp P Q => hasTheta P || hasTheta Q
  | .ex _ P => hasTheta P
end

set_option linter.flexible false in
mutual
/-- The free variables of a term. -/
def freeVarsTerm : OrigTerm → Finset ℕ
  | .var i => {i}
  | .const _ => ∅
  | .univ t => freeVarsTerm t
  | .theta t => freeVarsTerm t
  | .func _ args => freeVarsTermList args

/-- The free variables of an argument list. -/
def freeVarsTermList : OrigTermList → Finset ℕ
  | .nil => ∅
  | .cons t ts => freeVarsTerm t ∪ freeVarsTermList ts

/-- The free variables of a formula; an existential quantifier erases its variable. -/
def freeVars : OrigFormula → Finset ℕ
  | .bot => ∅
  | .mem t₁ t₂ => freeVarsTerm t₁ ∪ freeVarsTerm t₂
  | .rel _ args => freeVarsTermList args
  | .neg P => freeVars P
  | .imp P Q => freeVars P ∪ freeVars Q
  | .ex i P => (freeVars P).erase i
end

end Kether.Garden
