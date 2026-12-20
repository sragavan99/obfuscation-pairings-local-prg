module

public import Obfuscation.Lib.FE1.TerminalSelectorFormSlots
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's polynomial-time signed-integer arithmetic,
list lookup and Boolean branching, and Mathlib's `Fin.sum_univ_two`.
Checks the two signed shift terms and payload term of the live selector form.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalFormCorrectionInput := (ℕ × ℕ) × TerminalFormSlot × TerminalFormSlot × TerminalFormSlot
abbrev TerminalFormCorrectionInputEncoding := encProd (encProd encUnary encUnary)
  (encProd TerminalFormSlotEncoding (encProd TerminalFormSlotEncoding TerminalFormSlotEncoding))

def terminalFormShiftCorrection (inner : ℕ) (p : TerminalFormCorrectionInput) : ℤ :=
  let q := p.2.1
  let (x, y) := p.2.2
  (if x = [1, q.getD 0 0, q.getD 1 0, q.getD 2 0, q.getD 4 0, q.getD 5 0, inner, 1] ∧
      y = [1, q.getD 0 0, q.getD 1 0, q.getD 3 0, q.getD 4 0, inner, 0] then -(p.1.1 : ℤ) else 0) +
  (if x = [1, q.getD 0 0, q.getD 1 0, q.getD 2 0, q.getD 4 0, q.getD 5 0, inner, 0] ∧
      y = [1, q.getD 0 0, q.getD 1 0, q.getD 3 0, q.getD 4 0, inner, 1] then -1 else 0)

theorem terminalFormShiftCorrection_polyTime (inner : ℕ) :
    ComputableInPolyTime (terminalFormShiftCorrection inner) TerminalFormCorrectionInputEncoding encIntBin := by
  let h := id' (encIn := TerminalFormCorrectionInputEncoding)
  let q (j : ℕ) := listGetDWithInput h.snd'.fst' (const j) 0
  let left (shift : ℕ) := cons' (const 1) (cons' (q 0) (cons' (q 1) (cons' (q 2)
    (cons' (q 4) (cons' (q 5) (cons' (const inner) (const [shift])))))))
  let right (shift : ℕ) := cons' (const 1) (cons' (q 0) (cons' (q 1) (cons' (q 3)
    (cons' (q 4) (cons' (const inner) (const [shift]))))))
  let test (l r : ℕ) := decide_and (decide_eq' h.snd'.snd'.fst' (left l)) (decide_eq' h.snd'.snd'.snd' (right r))
  let base := intBin_neg.comp (intBin_natCast_unary.comp h.fst'.fst')
  exact intBin_add' (ite_decide (test 1 0) base (const 0))
    (ite_decide (test 0 1) (const (-1)) (const 0))

def terminalFormPayloadCorrection (p : TerminalFormCorrectionInput) : ℤ :=
  let q := p.2.1
  let (x, y) := p.2.2
  let width := p.1.2
  let bit := q.getD 4 0
  if q.getD 5 0 = 0 ∧ bit ≠ 0 then
    if bit ≤ width then
      if x = [2, q.getD 0 0, q.getD 1 0, q.getD 2 0, bit - 1] ∧ y = [0] then 1 else 0
    else
      if x = [0] ∧ y = [2, q.getD 0 0, q.getD 1 0, q.getD 3 0, bit - 1 - width] then 1 else 0
  else 0

theorem terminalFormPayloadCorrection_polyTime :
    ComputableInPolyTime terminalFormPayloadCorrection TerminalFormCorrectionInputEncoding encIntBin := by
  let h := id' (encIn := TerminalFormCorrectionInputEncoding)
  let q (j : ℕ) := listGetDWithInput h.snd'.fst' (const j) 0
  let w := h.fst'.snd'
  let pos := unary_sub' (q 4) (const 1)
  let left := cons' (const 2) (cons' (q 0) (cons' (q 1) (cons' (q 2) (cons' pos (const [])))))
  let right := cons' (const 2) (cons' (q 0) (cons' (q 1) (cons' (q 3)
    (cons' (unary_sub' pos w) (const [])))))
  let x := h.snd'.snd'.fst'
  let y := h.snd'.snd'.snd'
  let payload₁ := decide_and (decide_eq' x left) (decide_eq' y (const [0]))
  let payload₂ := decide_and (decide_eq' x (const [0])) (decide_eq' y right)
  let write₁ := ite_decide payload₁ (const (encOut := encIntBin) (1 : ℤ)) (const 0)
  let write₂ := ite_decide payload₂ (const (encOut := encIntBin) (1 : ℤ)) (const 0)
  let payload := ite_decide (unary_le' (q 4) w) write₁ write₂
  have nonzero : ComputableInPolyTime (fun p : TerminalFormCorrectionInput => decide (p.2.1.getD 4 0 ≠ 0))
      TerminalFormCorrectionInputEncoding encBool :=
    (bool_not.comp (decide_eq' (q 4) (const 0))).of_enc_eq fun _ => by simp
  let guard := decide_and (decide_eq' (q 5) (const 0)) nonzero
  exact ite_decide guard payload (const 0)

def terminalFormCorrection (p : TerminalFormCorrectionInput) : ℤ :=
  terminalFormShiftCorrection 0 p + terminalFormShiftCorrection 1 p + terminalFormPayloadCorrection p

theorem terminalFormCorrection_polyTime :
    ComputableInPolyTime terminalFormCorrection TerminalFormCorrectionInputEncoding encIntBin :=
  intBin_add' (intBin_add' (terminalFormShiftCorrection_polyTime 0) (terminalFormShiftCorrection_polyTime 1))
    terminalFormPayloadCorrection_polyTime

variable {F : def_pairing} {κ r g c : ℕ}

private theorem bool_of_toNat {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all [Bool.toNat]

private theorem terminalLeftSlotRaw_injective :
    Function.Injective (@terminalLeftSlotRaw F κ r g c) := by
  intro a b e
  cases a <;> cases b <;>
    simp_all [terminalLeftSlotRaw, Fin.ext_iff, Prod.ext_iff]
  exact bool_of_toNat e.2.2.2.2.2.2

private theorem terminalRightSlotRaw_injective :
    Function.Injective (@terminalRightSlotRaw F κ r g c) := by
  intro a b e
  cases a <;> cases b <;>
    simp_all [terminalRightSlotRaw, Fin.ext_iff, Prod.ext_iff]
  exact bool_of_toNat e.2.2.2.2.2

private theorem leftRaw_getD {x : Option (SelectorLeftSlot F κ r (Fin g) (Fin c))}
    (a : SelectorLeftSlot F κ r (Fin g) (Fin c)) :
    (x.map terminalLeftSlotRaw).getD [] = terminalLeftSlotRaw a ↔ x = some a := by
  cases x with
  | none => cases a <;> simp [terminalLeftSlotRaw]
  | some b => simp only [Option.map_some, Option.getD_some, Option.some.injEq, terminalLeftSlotRaw_injective.eq_iff]

private theorem rightRaw_getD {y : Option (SelectorRightSlot F κ r (Fin g) (Fin c))}
    (a : SelectorRightSlot F κ r (Fin g) (Fin c)) :
    (y.map terminalRightSlotRaw).getD [] = terminalRightSlotRaw a ↔ y = some a := by
  cases y with
  | none => cases a <;> simp [terminalRightSlotRaw]
  | some b => simp only [Option.map_some, Option.getD_some, Option.some.injEq, terminalRightSlotRaw_injective.eq_iff]

set_option maxHeartbeats 950000 in
theorem terminalFormCorrection_eq
    (slot : SelectorOutputSlot F κ r (Fin g) (Fin c))
    (left : Option (SelectorLeftSlot F κ r (Fin g) (Fin c)))
    (right : Option (SelectorRightSlot F κ r (Fin g) (Fin c))) :
    terminalFormCorrection ((digitBase r, SelectorPayWidth F κ), terminalOutputSlotRaw slot,
      (left.map terminalLeftSlotRaw).getD [], (right.map terminalRightSlotRaw).getD []) =
      (left.bind (fun x => right.map (selectorCorrection slot x))).getD 0 := by
  rcases slot with ⟨pair, guess, bit, out⟩
  let x := (left.map terminalLeftSlotRaw).getD []
  let y := (right.map terminalRightSlotRaw).getD []
  have shift (inner : Fin 2) : terminalFormShiftCorrection inner.val
      ((digitBase r, SelectorPayWidth F κ), terminalOutputSlotRaw (pair, guess, bit, out), x, y) =
        (if left = some (.matrix pair guess.1 bit out inner true) ∧ right = some (.column pair guess.2 bit inner false)
          then -(digitBase r : ℤ) else 0) +
        (if left = some (.matrix pair guess.1 bit out inner false) ∧ right = some (.column pair guess.2 bit inner true)
          then -1 else 0) := by
    let a := terminalLeftSlotRaw (.matrix pair guess.1 bit out inner true)
    let a' := terminalLeftSlotRaw (.matrix pair guess.1 bit out inner false)
    let b := terminalRightSlotRaw (.column pair guess.2 bit inner false)
    let b' := terminalRightSlotRaw (.column pair guess.2 bit inner true)
    change (if x = a ∧ y = b then _ else _) + (if x = a' ∧ y = b' then _ else _) = _
    simp only [x, y, leftRaw_getD, rightRaw_getD, a, a', b, b']
  have payload : terminalFormPayloadCorrection
      ((digitBase r, SelectorPayWidth F κ), terminalOutputSlotRaw (pair, guess, bit, out), x, y) =
      (if out = 0 then
        match selectorPayloadSlot bit with
        | none => 0
        | some (.inl i) => if left = some (.payload pair guess.1 i) ∧ right = some .one then 1 else 0
        | some (.inr i) => if left = some .one ∧ right = some (.payload pair guess.2 i) then 1 else 0
      else 0) := by
    have hout : out.val = 0 ↔ out = 0 := by
      change out.val = (0 : Fin 2).val ↔ out = 0
      exact Fin.ext_iff.symm
    by_cases hOut : out = 0
    · have hOut' := hout.mpr hOut
      dsimp only [terminalFormPayloadCorrection, terminalOutputSlotRaw]
      change (if out.val = 0 ∧ bit.val ≠ 0 then _ else _) = _
      have hg : (out.val = 0 ∧ bit.val ≠ 0) ↔ bit.val ≠ 0 := and_iff_right hOut'
      rw [if_congr hg rfl rfl, ite_eq_left hOut]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      unfold selectorPayloadSlot
      by_cases hBit : bit.val = 0
      · simp [hBit]
      · rw [dite_eq_right hBit, ite_eq_left hBit]
        by_cases hHi : bit.val ≤ SelectorPayWidth F κ
        · rw [dite_eq_left hHi, ite_eq_left hHi]
          let lhs := terminalLeftSlotRaw (F := F) (κ := κ) (.payload pair guess.1 ⟨bit.val - 1, by omega⟩)
          let rhs := terminalRightSlotRaw (F := F) (κ := κ) (r := r) (g := g) (c := c) .one
          change (if x = lhs ∧ y = rhs then _ else _) = _
          simp only [x, y, lhs, rhs, leftRaw_getD, rightRaw_getD]
        · rw [dite_eq_right hHi, ite_eq_right hHi]
          let lhs := terminalLeftSlotRaw (F := F) (κ := κ) (r := r) (g := g) (c := c) .one
          let rhs := terminalRightSlotRaw (F := F) (κ := κ) (.payload pair guess.2 ⟨bit.val - 1 - SelectorPayWidth F κ, by
            have h := bit.isLt
            change bit.val < 1 + 2 * SelectorPayWidth F κ at h
            omega⟩)
          change (if x = lhs ∧ y = rhs then _ else _) = _
          simp only [x, y, lhs, rhs, leftRaw_getD, rightRaw_getD]
    · change (if out.val = 0 ∧ bit.val ≠ 0 then _ else _) = _
      rw [ite_eq_right (fun h => hOut (hout.mp h.1)), ite_eq_right hOut]
  unfold terminalFormCorrection
  change terminalFormShiftCorrection (0 : Fin 2).val _ + terminalFormShiftCorrection (1 : Fin 2).val _ + _ = _
  rw [shift, shift, payload]
  cases left <;> cases right <;> simp [selectorCorrection, Fin.sum_univ_two]
  all_goals first | rfl | (split <;> simp_all)

end Obfuscation.FE1

end
