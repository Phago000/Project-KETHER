/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module

public import Kether.SyntaxCode
public import Kether.PrimrecRepresent
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.GetD

/-!
# Primitive-recursive syntax codes and object-language representability

This file implements the bottom-up table of formula codes and proves that
validity, exact character length and minimum binding depth are primitive
recursive.  The four numeric interfaces are then represented uniformly in the
object language via `primrec_representable`.
-/

@[expose] public section

namespace Kether

universe u

/-! ## Packed table entries -/

/-- Pack a validity flag, a length and a minimum binding depth. -/
def packEntry (v l d : ℕ) : ℕ := Nat.pair v (Nat.pair l d)

/-- Validity flag of a packed entry (`1` for a valid formula code). -/
def entryValid (e : ℕ) : ℕ := (Nat.unpair e).1

/-- Exact character length stored in a packed entry. -/
def entryLen (e : ℕ) : ℕ := (Nat.unpair (Nat.unpair e).2).1

/-- Minimum binding depth stored in a packed entry. -/
def entryMinDepth (e : ℕ) : ℕ := (Nat.unpair (Nat.unpair e).2).2

/-! ## One bottom-up syntax step -/

/-- Successor-step filler: given the table of entries below `k`, compute the
packed entry at code `k + 1`.  Invalid codes produce `0`. -/
def syntaxStepSucc (tbl : List ℕ) (k : ℕ) : ℕ :=
  let t := (Nat.unpair k).1
  let p := (Nat.unpair k).2
  if t = 0 ∨ t = 1 then
    packEntry 1 ((Nat.unpair p).1 + (Nat.unpair p).2 + 3)
      (max (Nat.unpair p).1 (Nat.unpair p).2)
  else if t = 2 then
    let e := tbl.getD p 0
    if entryValid e = 1 then packEntry 1 (entryLen e + 1) (entryMinDepth e) else 0
  else if t = 3 then
    let e1 := tbl.getD (Nat.unpair p).1 0
    let e2 := tbl.getD (Nat.unpair p).2 0
    if entryValid e1 = 1 ∧ entryValid e2 = 1 then
      packEntry 1 (entryLen e1 + entryLen e2 + 1)
        (max (entryMinDepth e1) (entryMinDepth e2))
    else 0
  else if t = 4 then
    let e := tbl.getD p 0
    if entryValid e = 1 then
      packEntry 1 (entryLen e + 1) (Nat.pred (entryMinDepth e))
    else 0
  else 0

/-- One bottom-up filling step: code `0` gives `0`; code `k + 1` is filled by
`syntaxStepSucc`. -/
def syntaxStep (tbl : List ℕ) (c : ℕ) : ℕ :=
  match c with
  | 0 => 0
  | k + 1 => syntaxStepSucc tbl k

/-- The table after filling all codes below `n`. -/
def syntaxTable : ℕ → List ℕ
  | 0 => []
  | n + 1 => (syntaxTable n).concat (syntaxStep (syntaxTable n) n)

/-- The packed table entry at code `c`. -/
def syntaxEntry (c : ℕ) : ℕ := syntaxStep (syntaxTable c) c

/-! ## Numeric interfaces -/

/-- `1` exactly for codes of well-formed formulas. -/
def isFormulaCode (c : ℕ) : ℕ := entryValid (syntaxEntry c)

/-- Exact character length of a valid formula code, or `0` for invalid codes. -/
def lenCode (c : ℕ) : ℕ := entryLen (syntaxEntry c)

/-- Minimum binding depth of a valid formula code, or `0` for invalid codes. -/
def minDepthCode (c : ℕ) : ℕ := entryMinDepth (syntaxEntry c)

/-- Well-scoped test: both validity and the minimum-depth bound are required. -/
def wellScopedCode (d c : ℕ) : ℕ :=
  if isFormulaCode c = 1 ∧ minDepthCode c ≤ d then 1 else 0

/-! ## Entry arithmetic -/

private theorem entryValid_packEntry (v l d : ℕ) : entryValid (packEntry v l d) = v := by
  simp [entryValid, packEntry, Nat.unpair_pair]

private theorem entryLen_packEntry (v l d : ℕ) : entryLen (packEntry v l d) = l := by
  simp [entryLen, packEntry, Nat.unpair_pair]

private theorem entryMinDepth_packEntry (v l d : ℕ) : entryMinDepth (packEntry v l d) = d := by
  simp [entryMinDepth, packEntry, Nat.unpair_pair]

private theorem entryValid_zero : entryValid 0 = 0 := by
  simp [entryValid, Nat.unpair_zero]

private theorem entryValid_primrec : Primrec entryValid := Primrec.fst.comp Primrec.unpair
private theorem entryLen_primrec : Primrec entryLen :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
private theorem entryMinDepth_primrec : Primrec entryMinDepth :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

private theorem syntaxStepSucc_primrec : Primrec₂ syntaxStepSucc := by
  change Primrec (fun q : List ℕ × ℕ => syntaxStepSucc q.1 q.2)
  unfold syntaxStepSucc
  dsimp only
  let tF : Primrec (fun q : List ℕ × ℕ => (Nat.unpair q.2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  let pF : Primrec (fun q : List ℕ × ℕ => (Nat.unpair q.2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  let uF : Primrec (fun q : List ℕ × ℕ => (Nat.unpair ((Nat.unpair q.2).2)).1) :=
    Primrec.fst.comp (Primrec.unpair.comp pF)
  let vF : Primrec (fun q : List ℕ × ℕ => (Nat.unpair ((Nat.unpair q.2).2)).2) :=
    Primrec.snd.comp (Primrec.unpair.comp pF)
  have hSum := Primrec₂.comp Primrec.nat_add uF vF
  have hSum3 := Primrec₂.comp Primrec.nat_add hSum (Primrec.const 3)
  have hMax := Primrec₂.comp (f := max) Primrec.nat_max uF vF
  have hPackBase :=
    Primrec₂.comp (f := Nat.pair) Primrec₂.natPair (Primrec.const 1)
      (Primrec₂.comp (f := Nat.pair) Primrec₂.natPair hSum3 hMax)
  have hE := Primrec₂.comp (f := fun (l : List ℕ) (n : ℕ) => l.getD n 0)
    (Primrec.list_getD (0 : ℕ)) Primrec.fst pF
  have hValidE := Primrec.comp entryValid_primrec hE
  have hCond2 : PrimrecPred
      (fun q : List ℕ × ℕ => entryValid (q.1.getD ((Nat.unpair q.2).2) 0) = 1) :=
    Primrec.eq.comp hValidE (Primrec.const 1)
  have hLenE := Primrec.comp entryLen_primrec hE
  have hMinE := Primrec.comp entryMinDepth_primrec hE
  have hLenE1 := Primrec₂.comp Primrec.nat_add hLenE (Primrec.const 1)
  have hPack2 :=
    Primrec₂.comp (f := Nat.pair) Primrec₂.natPair (Primrec.const 1)
      (Primrec₂.comp (f := Nat.pair) Primrec₂.natPair hLenE1 hMinE)
  have hBranch2 := Primrec.ite hCond2 hPack2 (Primrec.const 0)
  have hE1 := Primrec₂.comp (f := fun (l : List ℕ) (n : ℕ) => l.getD n 0)
    (Primrec.list_getD (0 : ℕ)) Primrec.fst uF
  have hE2 := Primrec₂.comp (f := fun (l : List ℕ) (n : ℕ) => l.getD n 0)
    (Primrec.list_getD (0 : ℕ)) Primrec.fst vF
  have hV1 := Primrec.comp entryValid_primrec hE1
  have hV2 := Primrec.comp entryValid_primrec hE2
  have hCond3 := PrimrecPred.and (Primrec.eq.comp hV1 (Primrec.const 1))
    (Primrec.eq.comp hV2 (Primrec.const 1))
  have hL1 := Primrec.comp entryLen_primrec hE1
  have hL2 := Primrec.comp entryLen_primrec hE2
  have hM1 := Primrec.comp entryMinDepth_primrec hE1
  have hM2 := Primrec.comp entryMinDepth_primrec hE2
  have hLen3 := Primrec₂.comp Primrec.nat_add
    (Primrec₂.comp Primrec.nat_add hL1 hL2) (Primrec.const 1)
  have hMax3 := Primrec₂.comp (f := max) Primrec.nat_max hM1 hM2
  have hPack3 :=
    Primrec₂.comp (f := Nat.pair) Primrec₂.natPair (Primrec.const 1)
      (Primrec₂.comp (f := Nat.pair) Primrec₂.natPair hLen3 hMax3)
  have hBranch3 := Primrec.ite hCond3 hPack3 (Primrec.const 0)
  have hPredE := Primrec.comp Primrec.pred hMinE
  have hPack4 :=
    Primrec₂.comp (f := Nat.pair) Primrec₂.natPair (Primrec.const 1)
      (Primrec₂.comp (f := Nat.pair) Primrec₂.natPair hLenE1 hPredE)
  have hBranch4 := Primrec.ite hCond2 hPack4 (Primrec.const 0)
  have ht0 := Primrec.eq.comp tF (Primrec.const 0)
  have ht1 := Primrec.eq.comp tF (Primrec.const 1)
  have ht2 := Primrec.eq.comp tF (Primrec.const 2)
  have ht3 := Primrec.eq.comp tF (Primrec.const 3)
  have ht4 := Primrec.eq.comp tF (Primrec.const 4)
  have htail := Primrec.ite ht2 hBranch2
    (Primrec.ite ht3 hBranch3 (Primrec.ite ht4 hBranch4 (Primrec.const 0)))
  have hhead := Primrec.ite (PrimrecPred.or ht0 ht1) hPackBase htail
  exact hhead

/-! ## Primitive recursiveness of the table and interfaces -/

private theorem syntaxStep_primrec : Primrec₂ syntaxStep := by
  have hzero : Primrec (fun _ : List ℕ => (0 : ℕ)) := Primrec.const 0
  have hsucc : Primrec₂ (fun (tbl : List ℕ) (k : ℕ) => syntaxStepSucc tbl k) :=
    syntaxStepSucc_primrec
  have hcases := Primrec.nat_casesOn' hzero hsucc
  exact Primrec₂.of_eq hcases (fun tbl c => by cases c <;> rfl)

private theorem syntaxTable_primrec : Primrec syntaxTable := by
  have hstep : Primrec₂ (fun (n : ℕ) (tbl : List ℕ) =>
      tbl ++ [syntaxStep tbl n]) :=
    Primrec₂.comp₂ (f := fun (l : List ℕ) (a : ℕ) => l ++ [a])
      Primrec.list_concat Primrec₂.right
      (syntaxStep_primrec.comp₂ Primrec₂.right Primrec₂.left)
  have hrec : Primrec (Nat.rec ([] : List ℕ)
      (fun (n : ℕ) (tbl : List ℕ) => tbl ++ [syntaxStep tbl n])) :=
    Primrec.nat_rec₁ ([] : List ℕ) hstep
  refine Primrec.of_eq hrec ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [ih, syntaxTable, List.concat_eq_append]

private theorem syntaxEntry_primrec : Primrec syntaxEntry := by
  have h : Primrec (fun c : ℕ => syntaxStep (syntaxTable c) c) :=
    Primrec₂.comp (f := fun (tbl : List ℕ) (c : ℕ) => syntaxStep tbl c)
      syntaxStep_primrec syntaxTable_primrec Primrec.id
  exact h

/-! ## Table invariants -/

/-- The table after filling below `n` has exactly `n` entries. -/
theorem syntaxTable_length (n : ℕ) : (syntaxTable n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [syntaxTable, ih]

/-- Every earlier table entry equals the corresponding `syntaxEntry`. -/
theorem syntaxTable_getD_lt {n i : ℕ} (hi : i < n) :
    (syntaxTable n).getD i 0 = syntaxEntry i := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hi' : i < n
      · rw [syntaxTable, List.concat_eq_append,
          List.getD_append _ _ _ _ (by simpa [syntaxTable_length] using hi')]
        exact ih hi'
      · have hieq : i = n := by omega
        subst i
        rw [syntaxTable, List.concat_eq_append,
          List.getD_append_right _ _ _ _ (by simp [syntaxTable_length])]
        simp [syntaxEntry, syntaxTable_length]

/-! ## Exact decoding specification -/

private theorem tagPair_eq_pair_add_one (t p : ℕ) :
    tagPair t p = Nat.pair t p + 1 := by
  unfold tagPair
  omega

private theorem decode_tagPair_zero (p : ℕ) :
    decodeFormula (tagPair 0 p) =
      some (.e (decodeVar (Nat.unpair p).1) (decodeVar (Nat.unpair p).2)) := by
  rw [tagPair_eq_pair_add_one, decodeFormula.eq_2]
  simp [Nat.unpair_pair]

private theorem decode_tagPair_one (p : ℕ) :
    decodeFormula (tagPair 1 p) =
      some (.m (decodeVar (Nat.unpair p).1) (decodeVar (Nat.unpair p).2)) := by
  rw [tagPair_eq_pair_add_one, decodeFormula.eq_2]
  simp [Nat.unpair_pair]

private theorem decode_tagPair_two (p : ℕ) :
    decodeFormula (tagPair 2 p) = (decodeFormula p).map .n := by
  rw [tagPair_eq_pair_add_one, decodeFormula.eq_2]
  simp [Nat.unpair_pair]

private theorem decode_tagPair_three (p : ℕ) :
    decodeFormula (tagPair 3 p) =
      (match decodeFormula (Nat.unpair p).1, decodeFormula (Nat.unpair p).2 with
        | some φ, some ψ => some (.c φ ψ)
        | _, _ => none) := by
  rw [tagPair_eq_pair_add_one, decodeFormula.eq_2]
  simp [Nat.unpair_pair]
  rfl

private theorem decode_tagPair_four (p : ℕ) :
    decodeFormula (tagPair 4 p) = (decodeFormula p).map .q := by
  rw [tagPair_eq_pair_add_one, decodeFormula.eq_2]
  simp [Nat.unpair_pair]

/-- The table entry at `c` is exactly the packed specification of
`decodeFormula c`, or zero when the code is invalid. -/
theorem syntaxEntry_spec (c : ℕ) :
    match decodeFormula c with
    | some φ => syntaxEntry c = packEntry 1 φ.len (minDepth φ)
    | none => syntaxEntry c = 0 := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · subst c
        simp [syntaxEntry, syntaxStep, decodeFormula_zero]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hcpos)
        change (match decodeFormula (k + 1) with
          | some φ => syntaxStepSucc (syntaxTable (k + 1)) k = packEntry 1 φ.len (minDepth φ)
          | none => syntaxStepSucc (syntaxTable (k + 1)) k = 0)
        generalize ht : (Nat.unpair k).1 = t
        generalize hp : (Nat.unpair k).2 = p
        have hkpair : Nat.pair t p = k := by
          have h := Nat.pair_unpair k
          rw [ht, hp] at h
          exact h
        have hkplus : k + 1 = tagPair t p := by
          unfold tagPair
          omega
        have hp_lt : p < k + 1 := by
          have h := Nat.right_le_pair t p
          omega
        have htable : (syntaxTable (k + 1)).getD p 0 = syntaxEntry p :=
          syntaxTable_getD_lt hp_lt
        by_cases ht5 : 5 ≤ t
        · have h0 : t ≠ 0 := by omega
          have h1 : t ≠ 1 := by omega
          have h2 : t ≠ 2 := by omega
          have h3 : t ≠ 3 := by omega
          have h4 : t ≠ 4 := by omega
          have hdec : decodeFormula (k + 1) = none := by
            rw [hkplus]
            exact decodeFormula_badTag ht5
          rw [hdec]
          simp [syntaxStepSucc, ht, h0, h1, h2, h3, h4]
        · have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · have hdec : decodeFormula (k + 1) =
                some (.e (decodeVar (Nat.unpair p).1) (decodeVar (Nat.unpair p).2)) := by
              rw [hkplus, decode_tagPair_zero]
            rw [hdec]
            simp only [syntaxStepSucc, ht, hp]
            simp [Formula.len, encode, encodeVar_length_eq, codeVar_decodeVar, minDepth,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          · have hdec : decodeFormula (k + 1) =
                some (.m (decodeVar (Nat.unpair p).1) (decodeVar (Nat.unpair p).2)) := by
              rw [hkplus, decode_tagPair_one]
            rw [hdec]
            simp only [syntaxStepSucc, ht, hp]
            simp [Formula.len, encode, encodeVar_length_eq, codeVar_decodeVar, minDepth,
              Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          · have hdec : decodeFormula (k + 1) = (decodeFormula p).map .n := by
              rw [hkplus, decode_tagPair_two]
            rw [hdec]
            rcases hdp : decodeFormula p with _ | φ
            · have hsp := ih p hp_lt
              rw [hdp] at hsp
              simp only at hsp
              simp only [syntaxStepSucc, ht, hp]
              rw [htable, hsp]
              simp [entryValid_zero]
            · have hsp := ih p hp_lt
              rw [hdp] at hsp
              simp only at hsp
              simp only [syntaxStepSucc, ht, hp]
              rw [htable, hsp]
              simp [entryValid_packEntry, entryLen_packEntry,
                entryMinDepth_packEntry, Formula.len, encode, minDepth]
          · -- t = 3
            have hp_le : p ≤ k := by
              have h := Nat.right_le_pair 3 p
              omega
            have ha_lt : (Nat.unpair p).1 < k + 1 := by
              have h := Nat.left_le_pair (Nat.unpair p).1 (Nat.unpair p).2
              have hpair := Nat.pair_unpair p
              omega
            have hb_lt : (Nat.unpair p).2 < k + 1 := by
              have h := Nat.right_le_pair (Nat.unpair p).1 (Nat.unpair p).2
              have hpair := Nat.pair_unpair p
              omega
            have hta : (syntaxTable (k + 1)).getD (Nat.unpair p).1 0 =
                syntaxEntry (Nat.unpair p).1 := syntaxTable_getD_lt ha_lt
            have htb : (syntaxTable (k + 1)).getD (Nat.unpair p).2 0 =
                syntaxEntry (Nat.unpair p).2 := syntaxTable_getD_lt hb_lt
            have hdec : decodeFormula (k + 1) =
                (match decodeFormula (Nat.unpair p).1, decodeFormula (Nat.unpair p).2 with
                  | some φ, some ψ => some (.c φ ψ)
                  | _, _ => none) := by
              rw [hkplus, decode_tagPair_three]
            rw [hdec]
            rcases hda : decodeFormula (Nat.unpair p).1 with _ | φ <;>
              rcases hdb : decodeFormula (Nat.unpair p).2 with _ | ψ
            · have hsa := ih (Nat.unpair p).1 ha_lt
              have hsb := ih (Nat.unpair p).2 hb_lt
              rw [hda] at hsa
              rw [hdb] at hsb
              simp only at hsa hsb
              simp only [syntaxStepSucc, ht, hp]
              rw [hta, hsa, htb, hsb]
              simp [entryValid_zero]
            · have hsa := ih (Nat.unpair p).1 ha_lt
              have hsb := ih (Nat.unpair p).2 hb_lt
              rw [hda] at hsa
              rw [hdb] at hsb
              simp only at hsa hsb
              simp only [syntaxStepSucc, ht, hp]
              rw [hta, hsa, htb, hsb]
              simp [entryValid_zero, entryValid_packEntry]
            · have hsa := ih (Nat.unpair p).1 ha_lt
              have hsb := ih (Nat.unpair p).2 hb_lt
              rw [hda] at hsa
              rw [hdb] at hsb
              simp only at hsa hsb
              simp only [syntaxStepSucc, ht, hp]
              rw [hta, hsa, htb, hsb]
              simp [entryValid_zero, entryValid_packEntry]
            · have hsa := ih (Nat.unpair p).1 ha_lt
              have hsb := ih (Nat.unpair p).2 hb_lt
              rw [hda] at hsa
              rw [hdb] at hsb
              simp only at hsa hsb
              simp only [syntaxStepSucc, ht, hp]
              rw [hta, hsa, htb, hsb]
              simp [entryValid_packEntry, entryLen_packEntry, entryMinDepth_packEntry,
                Formula.len, encode, minDepth, Nat.add_assoc]
          · -- t = 4
            have hdec : decodeFormula (k + 1) = (decodeFormula p).map .q := by
              rw [hkplus, decode_tagPair_four]
            rw [hdec]
            rcases hdp : decodeFormula p with _ | φ
            · have hsp := ih p hp_lt
              rw [hdp] at hsp
              simp only at hsp
              simp only [syntaxStepSucc, ht, hp]
              rw [htable, hsp]
              simp [entryValid_zero]
            · have hsp := ih p hp_lt
              rw [hdp] at hsp
              simp only at hsp
              simp only [syntaxStepSucc, ht, hp]
              rw [htable, hsp]
              simp [entryValid_packEntry, entryLen_packEntry,
                entryMinDepth_packEntry, Formula.len, encode, minDepth]

private theorem isFormulaCode_aux : Primrec isFormulaCode := by
  change Primrec (fun c : ℕ => entryValid (syntaxEntry c))
  exact Primrec.comp entryValid_primrec syntaxEntry_primrec

private theorem lenCode_aux : Primrec lenCode := by
  change Primrec (fun c : ℕ => entryLen (syntaxEntry c))
  exact Primrec.comp entryLen_primrec syntaxEntry_primrec

private theorem minDepthCode_aux : Primrec minDepthCode := by
  change Primrec (fun c : ℕ => entryMinDepth (syntaxEntry c))
  exact Primrec.comp entryMinDepth_primrec syntaxEntry_primrec

private theorem wellScopedCode_aux : Primrec₂ wellScopedCode := by
  change Primrec (fun p : ℕ × ℕ => wellScopedCode p.1 p.2)
  unfold wellScopedCode
  have hIs : Primrec (fun p : ℕ × ℕ => isFormulaCode p.2) :=
    isFormulaCode_aux.comp Primrec.snd
  have hMin : Primrec (fun p : ℕ × ℕ => minDepthCode p.2) :=
    minDepthCode_aux.comp Primrec.snd
  have hc : PrimrecPred (fun p : ℕ × ℕ =>
      isFormulaCode p.2 = 1 ∧ minDepthCode p.2 ≤ p.1) :=
    PrimrecPred.and (Primrec.eq.comp hIs (Primrec.const 1))
      (Primrec.nat_le.comp hMin Primrec.fst)
  exact Primrec.ite hc (Primrec.const 1) (Primrec.const 0)

/-- The validity test is primitive recursive. -/
theorem isFormulaCode_primrec : Nat.Primrec isFormulaCode :=
  Primrec.nat_iff.mp isFormulaCode_aux

/-- Exact character length is primitive recursive. -/
theorem lenCode_primrec : Nat.Primrec lenCode :=
  Primrec.nat_iff.mp lenCode_aux

/-- Minimum binding depth is primitive recursive. -/
theorem minDepthCode_primrec : Nat.Primrec minDepthCode :=
  Primrec.nat_iff.mp minDepthCode_aux

/-- The depth-first well-scoped test is primitive recursive. -/
theorem wellScopedCode_primrec : Nat.Primrec (Nat.unpaired wellScopedCode) :=
  Primrec₂.unpaired'.2 wellScopedCode_aux

/-! ## Object-language representability -/

theorem isFormulaCode_representable :
    ∃ (R : RelBuilder) (hws : RelWellScoped R),
      RelRepresents.{u} R hws isFormulaCode :=
  primrec_representable.{u} isFormulaCode isFormulaCode_primrec

theorem lenCode_representable :
    ∃ (R : RelBuilder) (hws : RelWellScoped R),
      RelRepresents.{u} R hws lenCode :=
  primrec_representable.{u} lenCode lenCode_primrec

theorem wellScopedCode_representable :
    ∃ (R : RelBuilder) (hws : RelWellScoped R),
      RelRepresents.{u} R hws (Nat.unpaired wellScopedCode) :=
  primrec_representable.{u} (Nat.unpaired wellScopedCode) wellScopedCode_primrec

/-! ## Exact specifications and invalid-code rejection -/

private theorem syntaxEntry_of_decode_none {c : ℕ} (h : decodeFormula c = none) :
    syntaxEntry c = 0 := by
  have hspec := syntaxEntry_spec c
  rw [h] at hspec
  simpa using hspec

private theorem syntaxEntry_of_decode_some {c : ℕ} {φ : Formula}
    (h : decodeFormula c = some φ) :
    syntaxEntry c = packEntry 1 φ.len (minDepth φ) := by
  have hspec := syntaxEntry_spec c
  rw [h] at hspec
  simpa using hspec

private theorem syntaxEntry_codeFormula (φ : Formula) :
    syntaxEntry (codeFormula φ) = packEntry 1 φ.len (minDepth φ) :=
  syntaxEntry_of_decode_some (decodeFormula_codeFormula φ)

theorem isFormulaCode_eq_one_iff (c : ℕ) :
    isFormulaCode c = 1 ↔ ∃ φ : Formula, codeFormula φ = c := by
  constructor
  · intro h
    cases hd : decodeFormula c with
    | none =>
        have hs : syntaxEntry c = 0 := syntaxEntry_of_decode_none hd
        simp [isFormulaCode, hs, entryValid_zero] at h
    | some φ => exact ⟨φ, codeFormula_of_decodeFormula_eq_some hd⟩
  · rintro ⟨φ, rfl⟩
    simp [isFormulaCode, syntaxEntry_codeFormula, entryValid_packEntry]

theorem isFormulaCode_eq_zero_iff (c : ℕ) :
    isFormulaCode c = 0 ↔ decodeFormula c = none := by
  constructor
  · intro h
    cases hd : decodeFormula c with
    | none => rfl
    | some φ =>
        have h1 : isFormulaCode c = 1 :=
          (isFormulaCode_eq_one_iff c).mpr
            ⟨φ, codeFormula_of_decodeFormula_eq_some hd⟩
        omega
  · intro hd
    simp [isFormulaCode, syntaxEntry_of_decode_none hd, entryValid_zero]

theorem isFormulaCode_codeFormula (φ : Formula) :
    isFormulaCode (codeFormula φ) = 1 := by
  rw [isFormulaCode_eq_one_iff]
  exact ⟨φ, rfl⟩

theorem lenCode_codeFormula (φ : Formula) :
    lenCode (codeFormula φ) = φ.len := by
  simp [lenCode, syntaxEntry_codeFormula, entryLen_packEntry]

theorem lenCode_of_invalid {c : ℕ} (h : decodeFormula c = none) :
    lenCode c = 0 := by
  simp [lenCode, syntaxEntry_of_decode_none h, entryLen, Nat.unpair_zero]

theorem minDepthCode_codeFormula (φ : Formula) :
    minDepthCode (codeFormula φ) = minDepth φ := by
  simp [minDepthCode, syntaxEntry_codeFormula, entryMinDepth_packEntry]

theorem wellScopedCode_codeFormula (d : ℕ) (φ : Formula) :
    wellScopedCode d (codeFormula φ) = if WellScoped d φ then 1 else 0 := by
  unfold wellScopedCode
  rw [isFormulaCode_codeFormula, minDepthCode_codeFormula]
  by_cases hws : WellScoped d φ = true
  · have hle : minDepth φ ≤ d := (wellScoped_iff_minDepth_le d φ).mp hws
    simp [hws, hle]
  · have hgt : ¬ minDepth φ ≤ d := by
      intro hle
      exact hws ((wellScoped_iff_minDepth_le d φ).mpr hle)
    simp [hws, hgt]

theorem wellScopedCode_eq_one_iff (d c : ℕ) :
    wellScopedCode d c = 1 ↔
      ∃ φ : Formula, codeFormula φ = c ∧ WellScoped d φ = true := by
  constructor
  · intro h
    unfold wellScopedCode at h
    by_cases hc : isFormulaCode c = 1 ∧ minDepthCode c ≤ d
    · have hIs : isFormulaCode c = 1 := hc.1
      have hmin : minDepthCode c ≤ d := hc.2
      rw [isFormulaCode_eq_one_iff] at hIs
      obtain ⟨φ, hφ⟩ := hIs
      refine ⟨φ, hφ, ?_⟩
      have hmin' : minDepth φ ≤ d := by
        rw [← hφ, minDepthCode_codeFormula] at hmin
        exact hmin
      exact (wellScoped_iff_minDepth_le d φ).mpr hmin'
    · simp [hc] at h
  · rintro ⟨φ, rfl, hws⟩
    rw [wellScopedCode_codeFormula]
    simp [hws]

theorem wellScopedCode_of_invalid (d : ℕ) {c : ℕ}
    (h : decodeFormula c = none) : wellScopedCode d c = 0 := by
  have hz : isFormulaCode c = 0 := (isFormulaCode_eq_zero_iff c).mpr h
  simp [wellScopedCode, hz]

/-! ## Directed regression tests -/

theorem lenCodeRegression_e :
    isFormulaCode (codeFormula (.e .x (.b .z))) = 1 ∧
      lenCode (codeFormula (.e .x (.b .z))) = 4 ∧
      minDepthCode (codeFormula (.e .x (.b .z))) = 1 := by
  simp [isFormulaCode_codeFormula, lenCode_codeFormula, minDepthCode_codeFormula,
    Formula.len, encode, encodeVar_length_eq, codeVar, Index.toNat, minDepth]

theorem lenCodeRegression_m :
    isFormulaCode (codeFormula (.m .x (.b .z))) = 1 ∧
      lenCode (codeFormula (.m .x (.b .z))) = 4 ∧
      minDepthCode (codeFormula (.m .x (.b .z))) = 1 := by
  simp [isFormulaCode_codeFormula, lenCode_codeFormula, minDepthCode_codeFormula,
    Formula.len, encode, encodeVar_length_eq, codeVar, Index.toNat, minDepth]

theorem lenCodeRegression_n :
    isFormulaCode (codeFormula (.n (.e .x .x))) = 1 ∧
      lenCode (codeFormula (.n (.e .x .x))) = 4 ∧
      minDepthCode (codeFormula (.n (.e .x .x))) = 0 := by
  simp [isFormulaCode_codeFormula, lenCode_codeFormula, minDepthCode_codeFormula,
    Formula.len, encode, encodeVar_length_eq, codeVar, minDepth]

theorem lenCodeRegression_c :
    isFormulaCode (codeFormula (.c (.e .x .x) (.m .x .x))) = 1 ∧
      lenCode (codeFormula (.c (.e .x .x) (.m .x .x))) = 7 ∧
      minDepthCode (codeFormula (.c (.e .x .x) (.m .x .x))) = 0 := by
  simp [isFormulaCode_codeFormula, lenCode_codeFormula, minDepthCode_codeFormula,
    Formula.len, encode, encodeVar_length_eq, codeVar, minDepth]

theorem lenCodeRegression_q :
    isFormulaCode (codeFormula (.q (.e .x .x))) = 1 ∧
      lenCode (codeFormula (.q (.e .x .x))) = 4 ∧
      minDepthCode (codeFormula (.q (.e .x .x))) = 0 := by
  simp [isFormulaCode_codeFormula, lenCode_codeFormula, minDepthCode_codeFormula,
    Formula.len, encode, encodeVar_length_eq, codeVar, minDepth]

theorem codeRegression_var_len :
    (encodeVar (.b (.s .z))).length = 3 := by
  rw [encodeVar_length_eq]
  rfl

theorem codeRegression_zeroFormula_lenCode :
    lenCode (codeFormula zeroFormula) = 6 := by
  rw [lenCode_codeFormula]
  exact codeRegression_zeroFormula_len

theorem codeRegression_nested_depth :
    wellScopedCode 1 (codeFormula
        (.c (.e .x (.b .z)) (.m (.b (.s .z)) .x))) = 0 ∧
      wellScopedCode 2 (codeFormula
        (.c (.e .x (.b .z)) (.m (.b (.s .z)) .x))) = 1 ∧
      wellScopedCode 0 (codeFormula
        (.q (.q (.c (.e .x (.b .z)) (.m (.b (.s .z)) .x))))) = 1 := by
  simp [wellScopedCode_codeFormula, WellScoped, WellScopedVar, Index.toNat]

private theorem invalid_pair (c : ℕ) (h : decodeFormula c = none) :
    isFormulaCode c = 0 ∧ wellScopedCode 0 c = 0 :=
  ⟨(isFormulaCode_eq_zero_iff c).mpr h, wellScopedCode_of_invalid 0 h⟩

theorem codeRegression_invalid_zero :
    isFormulaCode 0 = 0 ∧ wellScopedCode 0 0 = 0 :=
  invalid_pair 0 decodeFormula_zero

theorem codeRegression_invalid_badTag :
    isFormulaCode (tagPair 5 0) = 0 ∧ wellScopedCode 0 (tagPair 5 0) = 0 :=
  invalid_pair (tagPair 5 0) (decodeFormula_badTag (by decide))

theorem codeRegression_invalid_badUnary :
    isFormulaCode (tagPair 2 0) = 0 ∧
      wellScopedCode 0 (tagPair 2 0) = 0 := by
  have h : decodeFormula (tagPair 2 0) = none := by
    rw [decode_tagPair_two, decodeFormula_zero]
    rfl
  exact invalid_pair (tagPair 2 0) h

theorem codeRegression_invalid_badBinaryRight :
    isFormulaCode (tagPair 3 (Nat.pair (codeFormula (.e .x .x)) 0)) = 0 ∧
      wellScopedCode 0 (tagPair 3 (Nat.pair (codeFormula (.e .x .x)) 0)) = 0 := by
  have h : decodeFormula (tagPair 3 (Nat.pair (codeFormula (.e .x .x)) 0)) = none := by
    rw [decode_tagPair_three]
    simp [decodeFormula_codeFormula, decodeFormula_zero]
  exact invalid_pair _ h

theorem codeRegression_invalid_badQuantifier :
    isFormulaCode (tagPair 4 0) = 0 ∧
      wellScopedCode 0 (tagPair 4 0) = 0 := by
  have h : decodeFormula (tagPair 4 0) = none := by
    rw [decode_tagPair_four, decodeFormula_zero]
    rfl
  exact invalid_pair (tagPair 4 0) h

/-! ## Axiom audit -/


/-! ## Axiom audit -/

#print axioms packEntry
#print axioms entryValid
#print axioms entryLen
#print axioms entryMinDepth
#print axioms syntaxStepSucc
#print axioms syntaxStep
#print axioms syntaxTable
#print axioms syntaxEntry
#print axioms isFormulaCode
#print axioms lenCode
#print axioms minDepthCode
#print axioms wellScopedCode
#print axioms syntaxTable_length
#print axioms syntaxTable_getD_lt
#print axioms syntaxEntry_spec
#print axioms isFormulaCode_primrec
#print axioms lenCode_primrec
#print axioms minDepthCode_primrec
#print axioms wellScopedCode_primrec
#print axioms isFormulaCode_representable
#print axioms lenCode_representable
#print axioms wellScopedCode_representable
#print axioms isFormulaCode_eq_one_iff
#print axioms isFormulaCode_eq_zero_iff
#print axioms isFormulaCode_codeFormula
#print axioms lenCode_codeFormula
#print axioms lenCode_of_invalid
#print axioms minDepthCode_codeFormula
#print axioms wellScopedCode_codeFormula
#print axioms wellScopedCode_eq_one_iff
#print axioms wellScopedCode_of_invalid
#print axioms lenCodeRegression_e
#print axioms lenCodeRegression_m
#print axioms lenCodeRegression_n
#print axioms lenCodeRegression_c
#print axioms lenCodeRegression_q
#print axioms codeRegression_var_len
#print axioms codeRegression_zeroFormula_lenCode
#print axioms codeRegression_nested_depth
#print axioms codeRegression_invalid_zero
#print axioms codeRegression_invalid_badTag
#print axioms codeRegression_invalid_badUnary
#print axioms codeRegression_invalid_badBinaryRight
#print axioms codeRegression_invalid_badQuantifier

end Kether
