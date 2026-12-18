/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.List

/-!
# Kether object-language syntax

This file implements the unindexed syntax of the nine-character first-order
object language from `SPEC.md`, its canonical prefix encoding, scope validity,
a fuel-based prefix decoder, and the finite-counting bounds for Level I.1.
-/

public section

namespace Kether

/-- Unary de Bruijn indices, represented as an offset from `z`. -/
inductive Index : Type
  | z
  | s (i : Index)
  deriving DecidableEq, Repr

namespace Index

/-- Interpret an index as a natural number. -/
@[expose]
def toNat : Index → ℕ
  | z => 0
  | s i => toNat i + 1

end Index

/-- Variables: one distinguished free variable, or a bound variable. -/
inductive Var : Type
  | x
  | b (i : Index)
  deriving DecidableEq, Repr

/-- Unindexed formulas of the Kether object language. -/
inductive Formula : Type
  | e (u v : Var)
  | m (u v : Var)
  | n (φ : Formula)
  | c (φ ψ : Formula)
  | q (φ : Formula)
  deriving DecidableEq, Repr

/-- Prefix code of an index. -/
@[expose]
def encodeIdx : Index → List Char
  | .z => ['z']
  | .s i => 's' :: encodeIdx i

/-- Prefix code of a variable. -/
@[expose]
def encodeVar : Var → List Char
  | .x => ['x']
  | .b i => 'b' :: encodeIdx i

/-- Canonical prefix encoding of a formula. -/
@[expose]
def encode : Formula → List Char
  | .e u v => 'e' :: encodeVar u ++ encodeVar v
  | .m u v => 'm' :: encodeVar u ++ encodeVar v
  | .n φ => 'n' :: encode φ
  | .c φ ψ => 'c' :: encode φ ++ encode ψ
  | .q φ => 'q' :: encode φ

/-- Symbol cost of a formula: the length of its canonical encoding. -/
@[expose]
def Formula.len (φ : Formula) : ℕ := (encode φ).length

/-- Scope validity of a variable at binding depth `d`. -/
@[expose]
def WellScopedVar (d : ℕ) : Var → Bool
  | .x => true
  | .b i => decide (Index.toNat i < d)

/-- Scope validity of a formula at binding depth `d`. -/
@[expose]
def WellScoped (d : ℕ) : Formula → Bool
  | .e u v => WellScopedVar d u && WellScopedVar d v
  | .m u v => WellScopedVar d u && WellScopedVar d v
  | .n φ => WellScoped d φ
  | .c φ ψ => WellScoped d φ && WellScoped d ψ
  | .q φ => WellScoped (d + 1) φ

/-- The nine-character alphabet of `SPEC.md`. -/
@[expose]
def alphabet : Finset Char := {'x', 'b', 's', 'z', 'e', 'm', 'n', 'c', 'q'}

private theorem encodeIdx_mem_alphabet (i : Index) {c : Char} (hc : c ∈ encodeIdx i) :
    c ∈ alphabet := by
  induction i with
  | z =>
      simp only [encodeIdx, ↓Char.isValue, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp [alphabet]
  | s i ih =>
      simp only [encodeIdx, ↓Char.isValue, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [alphabet]
      · exact ih hc

private theorem encodeVar_mem_alphabet (v : Var) {c : Char} (hc : c ∈ encodeVar v) :
    c ∈ alphabet := by
  cases v with
  | x =>
      simp only [encodeVar, ↓Char.isValue, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp [alphabet]
  | b i =>
      simp only [encodeVar, ↓Char.isValue, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [alphabet]
      · exact encodeIdx_mem_alphabet i hc

theorem alphabet_card : alphabet.card = 9 := by
  decide

theorem encode_mem_alphabet (φ : Formula) {c : Char} (hc : c ∈ encode φ) :
    c ∈ alphabet := by
  induction φ with
  | e u v =>
      simp only [encode, ↓Char.isValue, List.cons_append, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [alphabet]
      · exact encodeVar_mem_alphabet u hc
      · exact encodeVar_mem_alphabet v hc
  | m u v =>
      simp only [encode, ↓Char.isValue, List.cons_append, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [alphabet]
      · exact encodeVar_mem_alphabet u hc
      · exact encodeVar_mem_alphabet v hc
  | n φ ih =>
      simp only [encode, ↓Char.isValue, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [alphabet]
      · exact ih hc
  | c φ ψ ihφ ihψ =>
      simp only [encode, ↓Char.isValue, List.cons_append, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [alphabet]
      · exact ihφ hc
      · exact ihψ hc
  | q φ ih =>
      simp only [encode, ↓Char.isValue, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [alphabet]
      · exact ih hc

private theorem encodeIdx_length_pos (i : Index) : 0 < (encodeIdx i).length := by
  cases i <;> simp [encodeIdx]

private theorem encodeVar_length_pos (v : Var) : 0 < (encodeVar v).length := by
  cases v <;> simp [encodeVar]

theorem three_le_len (φ : Formula) : 3 ≤ φ.len := by
  induction φ with
  | e u v =>
      have hu := encodeVar_length_pos u
      have hv := encodeVar_length_pos v
      simp [Formula.len, encode]
      omega
  | m u v =>
      have hu := encodeVar_length_pos u
      have hv := encodeVar_length_pos v
      simp [Formula.len, encode]
      omega
  | n φ ih =>
      have ih' : 3 ≤ (encode φ).length := by simpa [Formula.len] using ih
      simp [Formula.len, encode]
      omega
  | c φ ψ ihφ ihψ =>
      have ihφ' : 3 ≤ (encode φ).length := by simpa [Formula.len] using ihφ
      have ihψ' : 3 ≤ (encode ψ).length := by simpa [Formula.len] using ihψ
      simp [Formula.len, encode]
      omega
  | q φ ih =>
      have ih' : 3 ≤ (encode φ).length := by simpa [Formula.len] using ih
      simp [Formula.len, encode]
      omega

/-- Fuel-driven decoder for indices.  Each recursive call consumes one character. -/
def decodeIndexFuel : ℕ → List Char → Option (Index × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, 'z' :: rest => some (.z, rest)
  | f + 1, 's' :: rest =>
      match decodeIndexFuel f rest with
      | some (i, tail) => some (.s i, tail)
      | none => none
  | _ + 1, _ :: _ => none

/-- Fuel-driven decoder for variables. -/
def decodeVarFuel : ℕ → List Char → Option (Var × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, 'x' :: rest => some (.x, rest)
  | f + 1, 'b' :: rest =>
      match decodeIndexFuel f rest with
      | some (i, tail) => some (.b i, tail)
      | none => none
  | _ + 1, _ :: _ => none

/-- Fuel-driven prefix decoder for formulas. -/
def decodeFuel : ℕ → List Char → Option (Formula × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, 'e' :: rest =>
      match decodeVarFuel f rest with
      | some (u, rest₁) =>
          match decodeVarFuel f rest₁ with
          | some (v, rest₂) => some (.e u v, rest₂)
          | none => none
      | none => none
  | f + 1, 'm' :: rest =>
      match decodeVarFuel f rest with
      | some (u, rest₁) =>
          match decodeVarFuel f rest₁ with
          | some (v, rest₂) => some (.m u v, rest₂)
          | none => none
      | none => none
  | f + 1, 'n' :: rest =>
      match decodeFuel f rest with
      | some (φ, tail) => some (.n φ, tail)
      | none => none
  | f + 1, 'c' :: rest =>
      match decodeFuel f rest with
      | some (φ, rest₁) =>
          match decodeFuel f rest₁ with
          | some (ψ, rest₂) => some (.c φ ψ, rest₂)
          | none => none
      | none => none
  | f + 1, 'q' :: rest =>
      match decodeFuel f rest with
      | some (φ, tail) => some (.q φ, tail)
      | none => none
  | _ + 1, _ :: _ => none

/-- Decode a complete prefix formula, taking fuel equal to the input length. -/
def decodeAux (s : List Char) : Option (Formula × List Char) := decodeFuel s.length s

private theorem decodeIndexFuel_encodeIdx_append : ∀ (i : Index) (s : List Char) (fuel : ℕ),
    (encodeIdx i).length ≤ fuel →
      decodeIndexFuel fuel (encodeIdx i ++ s) = some (i, s) := by
  intro i
  induction i with
  | z =>
      intro s fuel hf
      cases fuel with
      | zero => simp [encodeIdx] at hf
      | succ f => simp [encodeIdx, decodeIndexFuel]
  | s i ih =>
      intro s fuel hf
      cases fuel with
      | zero => simp [encodeIdx] at hf
      | succ f =>
          have hf' : (encodeIdx i).length ≤ f := by
            simp [encodeIdx] at hf
            omega
          simp [encodeIdx, decodeIndexFuel, ih s f hf']

private theorem decodeVarFuel_encodeVar_append : ∀ (v : Var) (s : List Char) (fuel : ℕ),
    (encodeVar v).length ≤ fuel →
      decodeVarFuel fuel (encodeVar v ++ s) = some (v, s) := by
  intro v
  induction v with
  | x =>
      intro s fuel hf
      cases fuel with
      | zero => simp [encodeVar] at hf
      | succ f => simp [encodeVar, decodeVarFuel]
  | b i =>
      intro s fuel hf
      cases fuel with
      | zero => simp [encodeVar] at hf
      | succ f =>
          have hf' : (encodeIdx i).length ≤ f := by
            simp [encodeVar] at hf
            omega
          simp [encodeVar, decodeVarFuel, decodeIndexFuel_encodeIdx_append i s f hf']

private theorem decodeFuel_encode_append : ∀ (φ : Formula) (s : List Char) (fuel : ℕ),
    (encode φ).length ≤ fuel → decodeFuel fuel (encode φ ++ s) = some (φ, s) := by
  intro φ
  induction φ with
  | e u v =>
      intro s fuel hf
      cases fuel with
      | zero => simp [encode] at hf
      | succ f =>
          have hu : (encodeVar u).length ≤ f := by
            simp [encode] at hf
            omega
          have hv : (encodeVar v).length ≤ f := by
            simp [encode] at hf
            omega
          have hrest : encode (.e u v) ++ s =
              'e' :: (encodeVar u ++ (encodeVar v ++ s)) := by
            simp [encode, List.append_assoc]
          rw [hrest]
          simp [decodeFuel, decodeVarFuel_encodeVar_append u (encodeVar v ++ s) f hu,
            decodeVarFuel_encodeVar_append v s f hv]
  | m u v =>
      intro s fuel hf
      cases fuel with
      | zero => simp [encode] at hf
      | succ f =>
          have hu : (encodeVar u).length ≤ f := by
            simp [encode] at hf
            omega
          have hv : (encodeVar v).length ≤ f := by
            simp [encode] at hf
            omega
          have hrest : encode (.m u v) ++ s =
              'm' :: (encodeVar u ++ (encodeVar v ++ s)) := by
            simp [encode, List.append_assoc]
          rw [hrest]
          simp [decodeFuel, decodeVarFuel_encodeVar_append u (encodeVar v ++ s) f hu,
            decodeVarFuel_encodeVar_append v s f hv]
  | n φ ih =>
      intro s fuel hf
      cases fuel with
      | zero => simp [encode] at hf
      | succ f =>
          have hφ : (encode φ).length ≤ f := by
            simp [encode] at hf
            omega
          simp [encode, decodeFuel, ih s f hφ]
  | c φ ψ ihφ ihψ =>
      intro s fuel hf
      cases fuel with
      | zero => simp [encode] at hf
      | succ f =>
          have hφ : (encode φ).length ≤ f := by
            simp [encode] at hf
            omega
          have hψ : (encode ψ).length ≤ f := by
            simp [encode] at hf
            omega
          have hrest : encode (.c φ ψ) ++ s =
              'c' :: (encode φ ++ (encode ψ ++ s)) := by
            simp [encode, List.append_assoc]
          rw [hrest]
          simp [decodeFuel, ihφ (encode ψ ++ s) f hφ, ihψ s f hψ]
  | q φ ih =>
      intro s fuel hf
      cases fuel with
      | zero => simp [encode] at hf
      | succ f =>
          have hφ : (encode φ).length ≤ f := by
            simp [encode] at hf
            omega
          simp [encode, decodeFuel, ih s f hφ]

theorem decodeAux_encode_append (φ : Formula) (s : List Char) :
    decodeAux (encode φ ++ s) = some (φ, s) := by
  unfold decodeAux
  exact decodeFuel_encode_append φ s (encode φ ++ s).length (by simp)

private theorem decodeIndexFuel_sound : ∀ {fuel : ℕ} {s : List Char} {i : Index} {t : List Char},
    decodeIndexFuel fuel s = some (i, t) → s = encodeIdx i ++ t := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i t h
      simp [decodeIndexFuel] at h
  | succ f ih =>
      intro s i t h
      cases s with
      | nil => simp [decodeIndexFuel] at h
      | cons c rest =>
          by_cases hz : c = 'z'
          · subst c
            simp only [decodeIndexFuel, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [encodeIdx]
          · by_cases hs : c = 's'
            · subst c
              simp only [decodeIndexFuel] at h
              cases hd : decodeIndexFuel f rest with
              | none => simp [hd] at h
              | some p =>
                  rcases p with ⟨j, tail⟩
                  simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  simp [encodeIdx, ih hd]
            · simp [decodeIndexFuel] at h

private theorem decodeVarFuel_sound : ∀ {fuel : ℕ} {s : List Char} {v : Var} {t : List Char},
    decodeVarFuel fuel s = some (v, t) → s = encodeVar v ++ t := by
  intro fuel
  induction fuel with
  | zero =>
      intro s v t h
      simp [decodeVarFuel] at h
  | succ f ih =>
      intro s v t h
      cases s with
      | nil => simp [decodeVarFuel] at h
      | cons c rest =>
          by_cases hx : c = 'x'
          · subst c
            simp only [decodeVarFuel, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [encodeVar]
          · by_cases hb : c = 'b'
            · subst c
              simp only [decodeVarFuel] at h
              cases hd : decodeIndexFuel f rest with
              | none => simp [hd] at h
              | some p =>
                  rcases p with ⟨j, tail⟩
                  simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  simp [encodeVar, decodeIndexFuel_sound hd]
            · simp [decodeVarFuel] at h

private theorem decodeFuel_sound : ∀ {fuel : ℕ} {s : List Char} {φ : Formula} {t : List Char},
    decodeFuel fuel s = some (φ, t) → s = encode φ ++ t := by
  intro fuel
  induction fuel with
  | zero =>
      intro s φ t h
      simp [decodeFuel] at h
  | succ f ih =>
      intro s φ t h
      cases s with
      | nil => simp [decodeFuel] at h
      | cons c rest =>
          by_cases he : c = 'e'
          · subst c
            simp only [decodeFuel] at h
            cases hu : decodeVarFuel f rest with
            | none => simp [hu] at h
            | some pu =>
                rcases pu with ⟨u, rest₁⟩
                simp only [hu] at h
                cases hv : decodeVarFuel f rest₁ with
                | none => simp [hv] at h
                | some pv =>
                    rcases pv with ⟨v, rest₂⟩
                    simp only [hv, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    simp [encode, decodeVarFuel_sound hu, decodeVarFuel_sound hv,
                      List.append_assoc]
          · by_cases hm : c = 'm'
            · subst c
              simp only [decodeFuel] at h
              cases hu : decodeVarFuel f rest with
              | none => simp [hu] at h
              | some pu =>
                  rcases pu with ⟨u, rest₁⟩
                  simp only [hu] at h
                  cases hv : decodeVarFuel f rest₁ with
                  | none => simp [hv] at h
                  | some pv =>
                      rcases pv with ⟨v, rest₂⟩
                      simp only [hv, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      simp [encode, decodeVarFuel_sound hu, decodeVarFuel_sound hv,
                        List.append_assoc]
            · by_cases hn : c = 'n'
              · subst c
                simp only [decodeFuel] at h
                cases hd : decodeFuel f rest with
                | none => simp [hd] at h
                | some p =>
                    rcases p with ⟨ψ, tail⟩
                    simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    simp [encode, ih hd]
              · by_cases hcc : c = 'c'
                · subst c
                  simp only [decodeFuel] at h
                  cases hd₁ : decodeFuel f rest with
                  | none => simp [hd₁] at h
                  | some p₁ =>
                      rcases p₁ with ⟨ψ₁, rest₁⟩
                      simp only [hd₁] at h
                      cases hd₂ : decodeFuel f rest₁ with
                      | none => simp [hd₂] at h
                      | some p₂ =>
                          rcases p₂ with ⟨ψ₂, rest₂⟩
                          simp only [hd₂, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          simp [encode, ih hd₁, ih hd₂, List.append_assoc]
                · by_cases hq : c = 'q'
                  · subst c
                    simp only [decodeFuel] at h
                    cases hd : decodeFuel f rest with
                    | none => simp [hd] at h
                    | some p =>
                        rcases p with ⟨ψ, tail⟩
                        simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        simp [encode, ih hd]
                  · simp [decodeFuel] at h

theorem decodeAux_sound {s t : List Char} {φ : Formula}
    (h : decodeAux s = some (φ, t)) : s = encode φ ++ t := by
  unfold decodeAux at h
  exact decodeFuel_sound h

theorem encode_injective : Function.Injective encode := by
  intro φ ψ h
  have hφ := decodeAux_encode_append φ []
  have hψ := decodeAux_encode_append ψ []
  simp only [List.append_nil] at hφ hψ
  have hd : decodeAux (encode φ) = decodeAux (encode ψ) := congrArg decodeAux h
  rw [hφ, hψ] at hd
  have hpair : (φ, ([] : List Char)) = (ψ, []) := Option.some.inj hd
  exact congrArg Prod.fst hpair

/-- The set of formulas whose symbol cost is at most `n`. -/
@[expose]
def FormulasLe (n : ℕ) : Set Formula := {φ | φ.len ≤ n}

/-- View an encoded formula as a word over the nine-character alphabet subtype. -/
private def liftEncoded (φ : Formula) : List {c : Char // c ∈ alphabet} :=
  (encode φ).pmap (fun c hc => ⟨c, hc⟩) (fun _ hc => encode_mem_alphabet φ hc)

private lemma map_val_liftEncoded (φ : Formula) :
    (liftEncoded φ).map Subtype.val = encode φ := by
  dsimp [liftEncoded]
  rw [List.map_pmap, List.pmap_eq_self]
  intro a h
  rfl

private lemma length_liftEncoded (φ : Formula) : (liftEncoded φ).length = φ.len := by
  simp [liftEncoded, Formula.len]

private lemma liftEncoded_injective : Function.Injective liftEncoded := by
  intro φ ψ h
  apply encode_injective
  calc
    encode φ = (liftEncoded φ).map Subtype.val := (map_val_liftEncoded φ).symm
    _ = (liftEncoded ψ).map Subtype.val := by rw [h]
    _ = encode ψ := map_val_liftEncoded ψ

private lemma card_boundedLists_le (α : Type) [Fintype α] (n : ℕ) :
    (List.finite_length_le α n).toFinset.card ≤
      ∑ i ∈ Finset.range (n + 1), (Fintype.card α) ^ i := by
  let F := (List.finite_length_le α n).toFinset
  have hmem : ∀ l ∈ F, List.length l ∈ Finset.range (n + 1) := by
    intro l hl
    have hlen : l.length ≤ n := by
      simpa [F] using hl
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)
  have hcard : F.card = ∑ i ∈ Finset.range (n + 1), (F.filter fun l => l.length = i).card := by
    simpa [Finset.card_filter] using
      (Finset.card_eq_sum_card_fiberwise (s := F) (t := Finset.range (n + 1))
        (f := List.length) hmem)
  calc
    F.card = ∑ i ∈ Finset.range (n + 1), (F.filter fun l => l.length = i).card := hcard
    _ ≤ ∑ i ∈ Finset.range (n + 1), (Fintype.card α) ^ i := by
      refine Finset.sum_le_sum ?_
      intro i hi
      simpa using (Finset.card_filter_length_eq_le (α := α) (T := F) (s := i))

theorem finite_formulasLe (n : ℕ) : (FormulasLe n).Finite := by
  let α := {c : Char // c ∈ alphabet}
  let F : Finset (List α) := (List.finite_length_le α n).toFinset
  have hmaps : ∀ φ ∈ FormulasLe n, liftEncoded φ ∈ (F : Set (List α)) := by
    intro φ hφ
    change φ.len ≤ n at hφ
    have hlen : (liftEncoded φ).length ≤ n := by
      simpa [length_liftEncoded] using hφ
    change liftEncoded φ ∈ F
    rw [Set.Finite.mem_toFinset]
    exact hlen
  have hfin : (F : Set (List α)).Finite := Finset.finite_toSet F
  have hpre : (liftEncoded ⁻¹' (F : Set (List α))).Finite :=
    hfin.preimage (fun _ _ _ _ h => liftEncoded_injective h)
  exact hpre.subset hmaps

theorem ncard_formulasLe_le (n : ℕ) :
    (FormulasLe n).ncard ≤ ∑ i ∈ Finset.range (n + 1), 9 ^ i := by
  let α := {c : Char // c ∈ alphabet}
  let F : Finset (List α) := (List.finite_length_le α n).toFinset
  have hmaps : ∀ φ ∈ FormulasLe n, liftEncoded φ ∈ (F : Set (List α)) := by
    intro φ hφ
    change φ.len ≤ n at hφ
    have hlen : (liftEncoded φ).length ≤ n := by
      simpa [length_liftEncoded] using hφ
    change liftEncoded φ ∈ F
    rw [Set.Finite.mem_toFinset]
    exact hlen
  have hinj : Set.InjOn liftEncoded (FormulasLe n) :=
    fun _ _ _ _ h => liftEncoded_injective h
  have hle : (FormulasLe n).ncard ≤ (F : Set (List α)).ncard :=
    Set.ncard_le_ncard_of_injOn liftEncoded hmaps hinj (Finset.finite_toSet F)
  rw [Set.ncard_coe_finset] at hle
  have hbound : F.card ≤ ∑ i ∈ Finset.range (n + 1), (Fintype.card α) ^ i :=
    card_boundedLists_le α n
  have hcardα : Fintype.card α = 9 := by
    simp [α, alphabet_card]
  simpa [hcardα] using hle.trans hbound

/-- Example from `SPEC.md`: the formula with code `"nqmbzx"`. -/
@[expose]
def zeroFormula : Formula := .n (.q (.m (.b .z) .x))

theorem zeroFormula_encode : encode zeroFormula = "nqmbzx".toList := by
  decide

theorem zeroFormula_len : zeroFormula.len = 6 := by
  decide

theorem zeroFormula_valid : WellScoped 0 zeroFormula = true := by
  decide

/-- Negative regression A: a naked bound variable at depth zero. -/
@[expose]
def badFreeBound : Formula := .e (.b .z) .x

theorem badFreeBound_encode : encode badFreeBound = "ebzx".toList := by
  decide

theorem badFreeBound_invalid : WellScoped 0 badFreeBound = false := by
  decide

/-- Negative regression B: a bound variable one level beyond its scope. -/
@[expose]
def badOobBound : Formula := .q (.e (.b (.s .z)) .x)

theorem badOobBound_encode : encode badOobBound = "qebszx".toList := by
  decide

theorem badOobBound_invalid : WellScoped 0 badOobBound = false := by
  decide

/-- Positive regression C: nested binders with relative indices. -/
@[expose]
def nestedBound : Formula := .q (.q (.m (.b (.s .z)) (.b .z)))

theorem nestedBound_encode : encode nestedBound = "qqmbszbz".toList := by
  decide

theorem nestedBound_valid : WellScoped 0 nestedBound = true := by
  decide

/-! ## Axiom audit -/

#print axioms alphabet_card
#print axioms encode_mem_alphabet
#print axioms three_le_len
#print axioms decodeAux_encode_append
#print axioms decodeAux_sound
#print axioms encode_injective
#print axioms finite_formulasLe
#print axioms ncard_formulasLe_le
#print axioms zeroFormula_encode
#print axioms zeroFormula_len
#print axioms zeroFormula_valid
#print axioms badFreeBound_encode
#print axioms badFreeBound_invalid
#print axioms badOobBound_encode
#print axioms badOobBound_invalid
#print axioms nestedBound_encode
#print axioms nestedBound_valid

end Kether
