/-
Copyright (c) 2026 Project KETHER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project KETHER
-/
module
public import Mathlib.SetTheory.Ordinal.Principal
public import Mathlib.Data.Nat.Pairing

/-!
# Cantor normal form ordinals below epsilon-zero
`PreCNF` is the binary exponent-sum tree; `CNFOrd` selects the normal forms.
Comparison is a structural three-way recursion, and the bridge to Mathlib's
ordinals identifies it with ordinal comparison.  Three-valued comparison is
used so that the definition remains purely structural.
-/
set_option linter.style.longLine false
@[expose] public section

namespace Kether.Garden
inductive PreCNF : Type
  | zero : PreCNF
  | add : PreCNF → PreCNF → PreCNF
  deriving DecidableEq, Repr
namespace PreCNF
def cmp : PreCNF → PreCNF → Ordering
  | zero, zero => .eq
  | zero, add _ _ => .lt
  | add _ _, zero => .gt
  | add a b, add c d =>
      match cmp a c with
      | .lt => .lt
      | .gt => .gt
      | .eq => cmp b d
def lt (x y : PreCNF) : Bool := cmp x y == .lt
def le (x y : PreCNF) : Bool := !lt y x
def headLe (a b : PreCNF) : Bool :=
  match b with
  | zero => true
  | add c _ => le c a
def IsNF : PreCNF → Bool
  | zero => true
  | add a b => a.IsNF && b.IsNF && headLe a b
def size : PreCNF → ℕ
  | zero => 1
  | add a b => 1 + size a + size b
private theorem cmp_self : ∀ x : PreCNF, cmp x x = .eq
  | zero => rfl
  | add a b => by
      simp only [cmp]
      rw [cmp_self a]
      exact cmp_self b
private theorem cmp_eq_iff : ∀ x y : PreCNF, cmp x y = .eq ↔ x = y
  | zero, zero => by simp [cmp]
  | zero, add _ _ => by simp [cmp]
  | add _ _, zero => by simp [cmp]
  | add a b, add c d => by
      simp only [cmp]
      cases h : cmp a c with
      | lt =>
          constructor
          · intro hh
            cases hh
          · intro hxy
            have hac : a = c := by injection hxy
            have hc : cmp a c = .eq := by rw [hac, cmp_self]
            rw [h] at hc
            cases hc
      | gt =>
          constructor
          · intro hh
            cases hh
          · intro hxy
            have hac : a = c := by injection hxy
            have hc : cmp a c = .eq := by rw [hac, cmp_self]
            rw [h] at hc
            cases hc
      | eq =>
          have hac : a = c := (cmp_eq_iff a c).1 h
          subst hac
          constructor
          · intro hbd
            have hb : b = d := (cmp_eq_iff b d).1 hbd
            rw [hb]
          · intro hxy
            injection hxy with _ hbd
            exact (cmp_eq_iff b d).2 hbd
private theorem cmp_swap : ∀ x y : PreCNF, cmp x y = Ordering.swap (cmp y x)
  | zero, zero => rfl
  | zero, add _ _ => rfl
  | add _ _, zero => rfl
  | add a b, add c d => by
      have hswap_a : cmp c a = (cmp a c).swap := by
        have h := cmp_swap a c
        simpa using congrArg Ordering.swap h.symm
      have hswap_b : cmp d b = (cmp b d).swap := by
        have h := cmp_swap b d
        simpa using congrArg Ordering.swap h.symm
      simp only [cmp]
      cases h1 : cmp a c with
      | lt =>
          have h2 : cmp c a = .gt := by simp [hswap_a, h1]
          simp [h2, Ordering.swap]
      | gt =>
          have h2 : cmp c a = .lt := by simp [hswap_a, h1]
          simp [h2, Ordering.swap]
      | eq =>
          have h2 : cmp c a = .eq := by simp [hswap_a, h1]
          simp only [h2]
          rw [hswap_b]
          exact (Ordering.swap_swap (o := cmp b d)).symm
private theorem lt_zero_false (a : PreCNF) : lt a zero = false := by
  cases a <;> simp [lt, cmp]
private theorem size_pos (x : PreCNF) : 0 < size x := by
  cases x <;> simp [size]
noncomputable def toOrdinal : PreCNF → Ordinal.{0}
  | zero => 0
  | add a b => Ordinal.omega0 ^ a.toOrdinal + b.toOrdinal
end PreCNF
noncomputable def omegaTower : ℕ → Ordinal.{0}
  | 0 => 1
  | k + 1 => Ordinal.omega0 ^ (omegaTower k)
private theorem omega_pow_add_lt_iff {A B C D : Ordinal.{0}}
    (hB : B < Ordinal.omega0 ^ (A + 1))
    (hD : D < Ordinal.omega0 ^ (C + 1)) :
    Ordinal.omega0 ^ A + B < Ordinal.omega0 ^ C + D ↔
      A < C ∨ (A = C ∧ B < D) := by
  constructor
  · intro h
    rcases lt_trichotomy A C with hAC | hAC | hCA
    · exact Or.inl hAC
    · subst hAC
      exact Or.inr ⟨rfl, (add_lt_add_iff_left (Ordinal.omega0 ^ A)).1 h⟩
    · exfalso
      have hA1 : Order.succ C ≤ A := (Order.succ_le_iff).2 hCA
      have hDlt : D < Ordinal.omega0 ^ A := by
        exact hD.trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos hA1)
      have hleft : Ordinal.omega0 ^ C + D < Ordinal.omega0 ^ A :=
        (Ordinal.isPrincipal_add_omega0_opow A)
          ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hCA) hDlt
      have hright : Ordinal.omega0 ^ A < Ordinal.omega0 ^ C + D :=
        lt_of_le_of_lt le_self_add h
      exact lt_asymm hleft hright
  · rintro (hAC | ⟨rfl, hBD⟩)
    · have hA1 : Order.succ A ≤ C := (Order.succ_le_iff).2 hAC
      have hBlt : B < Ordinal.omega0 ^ C :=
        hB.trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos hA1)
      have hAlt : Ordinal.omega0 ^ A < Ordinal.omega0 ^ C :=
        (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hAC
      have hleft : Ordinal.omega0 ^ A + B < Ordinal.omega0 ^ C :=
        (Ordinal.isPrincipal_add_omega0_opow C) hAlt hBlt
      exact lt_of_lt_of_le hleft le_self_add
    · exact (add_lt_add_iff_left (Ordinal.omega0 ^ A)).2 hBD
namespace PreCNF
private theorem isNF_add_iff (a b : PreCNF) :
    (add a b).IsNF = true ↔ a.IsNF = true ∧ b.IsNF = true ∧ headLe a b = true := by
  simp [IsNF, Bool.and_eq_true, and_assoc]
end PreCNF
namespace PreCNF
private theorem cnf_correct_up_to (n : ℕ) :
    (∀ x y : PreCNF, size x + size y ≤ n → x.IsNF = true → y.IsNF = true →
      (x.lt y = true ↔ x.toOrdinal < y.toOrdinal)) ∧
    (∀ a b : PreCNF, size a + size b ≤ n → a.IsNF = true → b.IsNF = true →
      headLe a b = true → b.toOrdinal < Ordinal.omega0 ^ (a.toOrdinal + 1)) := by
  induction n with
  | zero =>
      constructor
      · intro x y hle _ _
        have hx := size_pos x
        have hy := size_pos y
        omega
      · intro a b hle _ _ _
        have ha := size_pos a
        have hb := size_pos b
        omega
  | succ n ih =>
      constructor
      · intro x y hle hx hy
        cases x with
        | zero =>
            cases y with
            | zero => simp [PreCNF.lt, PreCNF.cmp, PreCNF.toOrdinal]
            | add c d =>
                have hpos : (0 : Ordinal.{0}) <
                    Ordinal.omega0 ^ c.toOrdinal + d.toOrdinal :=
                  lt_of_lt_of_le (Ordinal.opow_pos _ Ordinal.omega0_pos) le_self_add
                simp [PreCNF.lt, PreCNF.cmp, PreCNF.toOrdinal, hpos]
        | add a b =>
            cases y with
            | zero =>
                simp [PreCNF.lt, PreCNF.cmp, PreCNF.toOrdinal]
            | add c d =>
                have hxall := (isNF_add_iff a b).1 hx
                have hyall := (isNF_add_iff c d).1 hy
                have ha := hxall.1
                have hb := hxall.2.1
                have hhab := hxall.2.2
                have hc := hyall.1
                have hd := hyall.2.1
                have hhcd := hyall.2.2
                have hle_ac : size a + size c ≤ n := by
                  simp only [size] at hle
                  omega
                have hle_ca : size c + size a ≤ n := by
                  simp only [size] at hle
                  omega
                have hle_bd : size b + size d ≤ n := by
                  simp only [size] at hle
                  omega
                have hle_ab : size a + size b ≤ n := by
                  simp only [size] at hle
                  omega
                have hle_cd : size c + size d ≤ n := by
                  simp only [size] at hle
                  omega
                have hac := ih.1 a c hle_ac ha hc
                have hca := ih.1 c a hle_ca hc ha
                have hbd := ih.1 b d hle_bd hb hd
                have hbnd := ih.2 a b hle_ab ha hb hhab
                have hdbnd := ih.2 c d hle_cd hc hd hhcd
                have hord := omega_pow_add_lt_iff hbnd hdbnd
                change (PreCNF.lt (PreCNF.add a b) (PreCNF.add c d) = true) ↔
                  Ordinal.omega0 ^ a.toOrdinal + b.toOrdinal <
                    Ordinal.omega0 ^ c.toOrdinal + d.toOrdinal
                rw [hord]
                cases hcmp : cmp a c with
                | lt =>
                    have hAC : a.toOrdinal < c.toOrdinal :=
                      hac.1 (by simpa [PreCNF.lt] using hcmp)
                    simp [PreCNF.lt, PreCNF.cmp, hcmp, hAC]
                | gt =>
                    have hswap : cmp c a = .lt := by
                      have hs := cmp_swap c a
                      rw [hcmp] at hs
                      simpa [Ordering.swap] using hs
                    have hCA : c.toOrdinal < a.toOrdinal :=
                      hca.1 (by simpa [PreCNF.lt] using hswap)
                    have hR : ¬ (a.toOrdinal < c.toOrdinal ∨
                        (a.toOrdinal = c.toOrdinal ∧ b.toOrdinal < d.toOrdinal)) := by
                      rintro (hlt | ⟨heq, _⟩)
                      · exact (not_lt_of_gt hCA) hlt
                      · exact hCA.ne' heq
                    have hL : ¬ (PreCNF.lt (PreCNF.add a b) (PreCNF.add c d) = true) := by
                      simp [PreCNF.lt, PreCNF.cmp, hcmp]
                    exact iff_of_false hL hR
                | eq =>
                    have hac_eq : a = c := (cmp_eq_iff a c).1 hcmp
                    subst c
                    simpa [PreCNF.lt, PreCNF.cmp, cmp_self a] using hbd
      · intro a b hle ha hb hH
        cases b with
        | zero =>
            simpa [PreCNF.toOrdinal] using
              (Ordinal.opow_pos (a.toOrdinal + 1) Ordinal.omega0_pos)
        | add c d =>
            have hball := (isNF_add_iff c d).1 hb
            have hc := hball.1
            have hd := hball.2.1
            have hhcd := hball.2.2
            have hle_ac : size a + size c ≤ n := by
              simp only [size] at hle
              omega
            have hle_cd : size c + size d ≤ n := by
              simp only [size] at hle
              omega
            have hlt_ac_false : a.lt c = false := by
              simpa [headLe, le] using hH
            have hnotAC : ¬ a.toOrdinal < c.toOrdinal := by
              intro hlt
              have hltt : a.lt c = true := (ih.1 a c hle_ac ha hc).2 hlt
              rw [hlt_ac_false] at hltt
              cases hltt
            have hCAle : c.toOrdinal ≤ a.toOrdinal := le_of_not_gt hnotAC
            have hDlt : d.toOrdinal < Ordinal.omega0 ^ (c.toOrdinal + 1) :=
              ih.2 c d hle_cd hc hd hhcd
            have hle_succ : c.toOrdinal + 1 ≤ a.toOrdinal + 1 :=
              add_le_add_left hCAle 1
            have hDlt' : d.toOrdinal < Ordinal.omega0 ^ (a.toOrdinal + 1) :=
              hDlt.trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos hle_succ)
            have hAltSucc : a.toOrdinal < a.toOrdinal + 1 := by
              change a.toOrdinal < Order.succ a.toOrdinal
              exact Order.lt_succ _
            have hClt : c.toOrdinal < a.toOrdinal + 1 := lt_of_le_of_lt hCAle hAltSucc
            have hPowClt : Ordinal.omega0 ^ c.toOrdinal <
                Ordinal.omega0 ^ (a.toOrdinal + 1) :=
              (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hClt
            have hsum := (Ordinal.isPrincipal_add_omega0_opow (a.toOrdinal + 1))
              hPowClt hDlt'
            simpa [PreCNF.toOrdinal] using hsum
end PreCNF
def CNFOrd : Type := { x : PreCNF // x.IsNF = true }
namespace CNFOrd
instance : LT CNFOrd := ⟨fun x y => PreCNF.lt x.val y.val = true⟩
instance : LE CNFOrd := ⟨fun x y => x.val.toOrdinal ≤ y.val.toOrdinal⟩
instance : DecidableRel (fun x y : CNFOrd => x < y) :=
  fun x y => inferInstanceAs (Decidable (PreCNF.lt x.val y.val = true))
end CNFOrd
theorem cnf_lt_iff_toOrdinal_lt (x y : CNFOrd) :
    x < y ↔ x.val.toOrdinal < y.val.toOrdinal := by
  exact (PreCNF.cnf_correct_up_to (PreCNF.size x.val + PreCNF.size y.val)).1
    x.val y.val le_rfl x.property y.property
theorem cnf_toOrdinal_injective :
    Function.Injective (fun x : CNFOrd => x.val.toOrdinal) := by
  intro x y hxy
  change x.val.toOrdinal = y.val.toOrdinal at hxy
  have hne_lt : PreCNF.cmp x.val y.val ≠ .lt := by
    intro hc
    have hlt : x < y := by
      change PreCNF.lt x.val y.val = true
      simp [PreCNF.lt, hc]
    have hord := (cnf_lt_iff_toOrdinal_lt x y).1 hlt
    rw [hxy] at hord
    exact lt_irrefl _ hord
  have hne_gt : PreCNF.cmp x.val y.val ≠ .gt := by
    intro hc
    have hswap : PreCNF.cmp y.val x.val = .lt := by
      have hs := PreCNF.cmp_swap y.val x.val
      rw [hc] at hs
      simpa [Ordering.swap] using hs
    have hlt : y < x := by
      change PreCNF.lt y.val x.val = true
      simp [PreCNF.lt, hswap]
    have hord := (cnf_lt_iff_toOrdinal_lt y x).1 hlt
    rw [hxy] at hord
    exact lt_irrefl _ hord
  have hcmp : PreCNF.cmp x.val y.val = .eq := by
    cases h : PreCNF.cmp x.val y.val with
    | eq => rfl
    | lt => exact absurd h hne_lt
    | gt => exact absurd h hne_gt
  exact Subtype.ext ((PreCNF.cmp_eq_iff x.val y.val).1 hcmp)
theorem cnf_lt_trichotomy (x y : CNFOrd) : x < y ∨ x = y ∨ y < x := by
  rcases lt_trichotomy x.val.toOrdinal y.val.toOrdinal with h | h | h
  · exact Or.inl ((cnf_lt_iff_toOrdinal_lt x y).2 h)
  · exact Or.inr (Or.inl (cnf_toOrdinal_injective h))
  · exact Or.inr (Or.inr ((cnf_lt_iff_toOrdinal_lt y x).2 h))
theorem cnf_lt_trans {x y z : CNFOrd} (hxy : x < y) (hyz : y < z) : x < z := (cnf_lt_iff_toOrdinal_lt x z).2 (lt_trans ((cnf_lt_iff_toOrdinal_lt x y).1 hxy) ((cnf_lt_iff_toOrdinal_lt y z).1 hyz))
theorem cnf_wellFounded : WellFounded (· < · : CNFOrd → CNFOrd → Prop) := by
  have h : WellFounded (InvImage (· < · : Ordinal.{0} → Ordinal.{0} → Prop)
      (fun x : CNFOrd => x.val.toOrdinal)) :=
    InvImage.wf (fun x : CNFOrd => x.val.toOrdinal) Ordinal.lt_wf
  exact WellFounded.mono h (fun x y hxy => (cnf_lt_iff_toOrdinal_lt x y).1 hxy)
namespace PreCNF
private theorem omegaTower_mono : Monotone omegaTower := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
      calc omegaTower a ≤ omegaTower k := ih
        _ ≤ Ordinal.omega0 ^ omegaTower k := Ordinal.right_le_opow _ Ordinal.one_lt_omega0
        _ = omegaTower (k + 1) := rfl
private theorem exists_lt_omegaTower : ∀ x : PreCNF, x.IsNF = true → ∃ k : ℕ, x.toOrdinal < omegaTower k
  | zero, _ => ⟨0, by simp [toOrdinal, omegaTower]⟩
  | add a b, hx => by
      have hxall := (isNF_add_iff a b).1 hx
      rcases exists_lt_omegaTower a hxall.1 with ⟨ka, hka⟩
      rcases exists_lt_omegaTower b hxall.2.1 with ⟨kb, hkb⟩
      let m := max ka kb
      have hma : a.toOrdinal < omegaTower m := hka.trans_le (omegaTower_mono (le_max_left ka kb))
      have hmb : b.toOrdinal < omegaTower m := hkb.trans_le (omegaTower_mono (le_max_right ka kb))
      refine ⟨m + 1, ?_⟩
      have hpow : Ordinal.omega0 ^ a.toOrdinal < Ordinal.omega0 ^ omegaTower m :=
        (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hma
      have hble : b.toOrdinal < Ordinal.omega0 ^ omegaTower m := hmb.trans_le (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
      simpa [toOrdinal, omegaTower] using (Ordinal.isPrincipal_add_omega0_opow (omegaTower m)) hpow hble
end PreCNF
theorem cnf_toOrdinal_lt_omegaTower (x : CNFOrd) : ∃ k : ℕ, x.val.toOrdinal < omegaTower k :=
  PreCNF.exists_lt_omegaTower x.val x.property
namespace PreCNF
def succTree : PreCNF → PreCNF
  | zero => add zero zero
  | add a b => add a (succTree b)
theorem succTree_toOrdinal (x : PreCNF) : x.succTree.toOrdinal = x.toOrdinal + 1 := by
  induction x with
  | zero => simp [succTree, toOrdinal]
  | add a b iha ihb => simp [succTree, toOrdinal, ihb, add_assoc]
theorem succTree_isNF : ∀ x : PreCNF, x.IsNF = true → x.succTree.IsNF = true
  | zero, _ => by simp [succTree, IsNF, headLe]
  | add a b, hx => by
      have hxall := (isNF_add_iff a b).1 hx
      have ha := hxall.1
      have hb := hxall.2.1
      have hh := hxall.2.2
      have hbNF := succTree_isNF b hb
      have hhead : headLe a (succTree b) = true := by
        cases b with
        | zero => simp [succTree, headLe, le, lt_zero_false]
        | add c d => simpa [succTree, headLe] using hh
      exact (isNF_add_iff a (succTree b)).2 ⟨ha, hbNF, hhead⟩
end PreCNF
namespace CNFOrd
def zero : CNFOrd := ⟨PreCNF.zero, rfl⟩
def one : CNFOrd := ⟨PreCNF.add PreCNF.zero PreCNF.zero, by simp [PreCNF.IsNF, PreCNF.headLe]⟩
def omega : CNFOrd := ⟨PreCNF.add (PreCNF.add PreCNF.zero PreCNF.zero) PreCNF.zero, by simp [PreCNF.IsNF, PreCNF.headLe]⟩
def succ (x : CNFOrd) : CNFOrd :=
  ⟨PreCNF.succTree x.val, PreCNF.succTree_isNF x.val x.property⟩
def ofNat : ℕ → CNFOrd
  | 0 => zero
  | n + 1 => succ (ofNat n)
theorem zero_toOrdinal : zero.val.toOrdinal = 0 := rfl
theorem one_toOrdinal : one.val.toOrdinal = 1 := by simp [one, PreCNF.toOrdinal]
theorem omega_toOrdinal : omega.val.toOrdinal = Ordinal.omega0 := by simp [omega, PreCNF.toOrdinal, Ordinal.opow_one]
theorem succ_toOrdinal (x : CNFOrd) : x.succ.val.toOrdinal = x.val.toOrdinal + 1 := by
  change (PreCNF.succTree x.val).toOrdinal = x.val.toOrdinal + 1
  exact PreCNF.succTree_toOrdinal x.val
theorem ofNat_toOrdinal (n : ℕ) : (ofNat n).val.toOrdinal = (n : Ordinal.{0}) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (ofNat (n + 1)).val.toOrdinal = ((n + 1 : ℕ) : Ordinal.{0})
      simp [ofNat, succ_toOrdinal, ih]
end CNFOrd
namespace PreCNF
def encode : PreCNF → ℕ
  | zero => 0
  | add a b => Nat.pair (encode a) (encode b) + 1
def decodeAux : ℕ → ℕ → Option PreCNF
  | 0, 0 => some zero
  | 0, _ + 1 => none
  | _ + 1, 0 => some zero
  | f + 1, n + 1 =>
      let p := Nat.unpair n
      match decodeAux f p.1, decodeAux f p.2 with
      | some a, some b => some (add a b)
      | _, _ => none
theorem decodeAux_encode : ∀ (t : PreCNF) (f : ℕ), encode t ≤ f → decodeAux f (encode t) = some t
  | zero, f, _ => by cases f <;> rfl
  | add a b, f, hf => by
      cases f with
      | zero => simp [encode] at hf
      | succ f =>
          have hsum : encode a + encode b ≤ f := by
            have hp := Nat.add_le_pair (encode a) (encode b)
            simp only [encode] at hf
            omega
          have ha : encode a ≤ f := by omega
          have hb : encode b ≤ f := by omega
          have hda := decodeAux_encode a f ha
          have hdb := decodeAux_encode b f hb
          simp [encode, decodeAux, Nat.unpair_pair, hda, hdb]
end PreCNF
def cnfOfNat (n : ℕ) : CNFOrd :=
  match PreCNF.decodeAux n n with
  | some p => if h : p.IsNF = true then ⟨p, h⟩ else CNFOrd.zero
  | none => CNFOrd.zero
theorem cnfOfNat_surjective : Function.Surjective cnfOfNat := by
  intro x
  refine ⟨PreCNF.encode x.val, ?_⟩
  have hdec : PreCNF.decodeAux (PreCNF.encode x.val) (PreCNF.encode x.val) = some x.val :=
    PreCNF.decodeAux_encode x.val (PreCNF.encode x.val) le_rfl
  simp only [cnfOfNat, hdec]
  exact dite_eq_left x.property

end Kether.Garden
