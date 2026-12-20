module

public import Obfuscation.Lib.FE1.TerminalSelectorFormSlots
public import Obfuscation.Lib.FE1.PaddedNativeParserWidths
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Checks the exact selector-entry enumeration on any serialized selector
whose next level contains its entries. A zero grid or matching count
takes the empty product without expanding the other binary dimensions.
Outside Lean: cslib-frontier's bounded binary-to-unary conversion and
arithmetic and list composition laws; Mathlib's product monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime Bilinear

abbrev PaddedSlotDimensionsInput := (ℕ × ℕ × ℕ) × RawSelector

abbrev paddedSlotDimensionsEncoding : PaddedSlotDimensionsInput ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary encUnary)) rawSelectorEncoding

/-- Decode the three loop bounds under a supplied unary limit. The two
payload widths come from the pairing implementation. -/
def paddedSlotDimensions (p : PaddedSlotDimensionsInput) : TerminalFormDimensions :=
  let grids := p.2.1.getD 2 0
  let matchings := p.2.1.getD 3 0
  let base := digitBase (p.2.1.getD 1 0)
  if grids * matchings = 0 then ((0, 0), (0, p.1.2.1, p.1.2.2))
  else ((min p.1.1 grids, min p.1.1 matchings), (min p.1.1 base, p.1.2.1, p.1.2.2))

theorem paddedSlotDimensions_polyTime :
    ComputableInPolyTime paddedSlotDimensions paddedSlotDimensionsEncoding TerminalFormDimensionsEncoding := by
  let p := id' (encIn := paddedSlotDimensionsEncoding)
  have number (i : ℕ) := listGetD_binary (encA := encNat) 0 p.snd'.fst' (const i)
  have grid := number 2
  have matching := number 3
  have base := computable_exactDigitBase.comp (number 1)
  have cap := p.fst'.fst'
  have payload := p.fst'.snd'
  have empty := binary_le.comp ((binary_mul' grid matching).prod (const 0))
  let zero := const (encIn := paddedSlotDimensionsEncoding) (encOut := encUnary) 0
  have noSlots := (zero.prod zero).prod (zero.prod payload)
  have slots := ((binary_min_unary' cap grid).prod (binary_min_unary' cap matching)).prod
    ((binary_min_unary' cap base).prod payload)
  refine (empty.ite noSlots slots).of_enc_eq ?_
  intro input
  simp only [paddedSlotDimensions, Function.comp_def, decide_eq_true_eq, Nat.le_zero_eq,
    TerminalFormDimensionsEncoding]

def paddedSelectorEntrySlots (left : Bool) (p : PaddedSlotDimensionsInput) : List TerminalFormSlot :=
  terminalFormSlots left (paddedSlotDimensions p)

theorem paddedSelectorEntrySlots_polyTime (left : Bool) :
    ComputableInPolyTime (paddedSelectorEntrySlots left) paddedSlotDimensionsEncoding TerminalFormSlotsEncoding :=
  (terminalFormSlots_polyTime left).comp paddedSlotDimensions_polyTime

private theorem selectorMass_le_of_count (F : def_pairing) (κ : ℕ) (S : SelectionInstructions)
    {upper : ℕ} (left : Bool)
    (hCount : (if left then S.leftCount F κ else S.rightCount F κ) ≤ upper) :
    S.triples * S.digitBase ≤ upper := by
  let mass := S.triples * S.digitBase
  have hL : 0 < 8 * SelectorPayloadLength F κ + SelectorPayWidth F κ := by
    change 0 < 8 * (1 + 2 * SelectorPayWidth F κ) + SelectorPayWidth F κ
    omega
  have hR : 0 < 4 * SelectorPayloadLength F κ + SelectorPayWidth F κ := by
    change 0 < 4 * (1 + 2 * SelectorPayWidth F κ) + SelectorPayWidth F κ
    omega
  cases left
  · simp only [Bool.false_eq_true, ite_false, SelectionInstructions.rightCount] at hCount
    have h := Nat.mul_le_mul_left mass (show 1 ≤ 4 * SelectorPayloadLength F κ + SelectorPayWidth F κ from hR)
    rw [Nat.mul_one] at h
    exact h.trans ((Nat.le_add_left _ _).trans hCount)
  · simp only [ite_true, SelectionInstructions.leftCount] at hCount
    have h := Nat.mul_le_mul_left mass (show 1 ≤ 8 * SelectorPayloadLength F κ + SelectorPayWidth F κ from hL)
    rw [Nat.mul_one] at h
    exact h.trans ((Nat.le_add_left _ _).trans hCount)

private theorem paddedSlotDimensions_eq (F : def_pairing) (κ upper : ℕ) (S : SelectionInstructions)
    (triplePos : 0 < S.triples) (mass : S.triples * S.digitBase ≤ upper) :
    paddedSlotDimensions ((upper, SelectorPayloadLength F κ, SelectorPayWidth F κ), S.raw) =
      terminalFormDimensions F κ S := by
  have basePos : 0 < S.digitBase := Nat.two_pow_pos _
  have hg : 0 < S.grids := Nat.pos_of_ne_zero fun hg => by simp [SelectionInstructions.triples, hg] at triplePos
  have hm : 0 < S.matchings := Nat.pos_of_ne_zero fun hm => by simp [SelectionInstructions.triples, hm] at triplePos
  have triplesLe := (Nat.le_mul_of_pos_right S.triples basePos).trans mass
  have gridsLe := (Nat.le_mul_of_pos_right S.grids hm).trans triplesLe
  have matchingsLe := (Nat.le_mul_of_pos_left S.matchings hg).trans triplesLe
  have baseLe := (Nat.le_mul_of_pos_left S.digitBase triplePos).trans mass
  have nonzero : S.grids * S.matchings ≠ 0 := triplePos.ne'
  simp only [paddedSlotDimensions, terminalFormDimensions, SelectionInstructions.raw, List.getD_cons_zero,
    List.getD_cons_succ, ite_eq_right nonzero,
    Nat.min_eq_right gridsLe, Nat.min_eq_right matchingsLe, Nat.min_eq_right baseLe]

private theorem paddedEmptySlots_eq (left : Bool) (F : def_pairing) (κ upper : ℕ)
    (S : SelectionInstructions) (empty : S.triples = 0) :
    paddedSelectorEntrySlots left ((upper, SelectorPayloadLength F κ, SelectorPayWidth F κ), S.raw) =
      terminalFormSlots left (terminalFormDimensions F κ S) := by
  change S.grids * S.matchings = 0 at empty
  have h := Nat.mul_eq_zero.mp empty
  simp only [paddedSelectorEntrySlots, paddedSlotDimensions, SelectionInstructions.raw, List.getD_cons_zero,
    List.getD_cons_succ, empty, ite_true]
  rcases h with h | h
  · simp [terminalFormSlots, terminalFormPrefix, terminalCoordinates, terminalFormDimensions, h]
  · simp [terminalFormSlots, terminalFormPrefix, terminalCoordinates, terminalFormDimensions, h]

theorem paddedSelectorEntrySlots_left_eq (F : def_pairing) (κ upper : ℕ) (S : SelectionInstructions)
    (hCount : S.leftCount F κ ≤ upper) :
    paddedSelectorEntrySlots true ((upper, SelectorPayloadLength F κ, SelectorPayWidth F κ), S.raw) =
      (S.leftOrder F κ).map terminalLeftSlotRaw := by
  rw [← terminalFormLeftSlots_eq]
  by_cases empty : S.triples = 0
  · exact paddedEmptySlots_eq true F κ upper S empty
  · unfold paddedSelectorEntrySlots
    rw [paddedSlotDimensions_eq F κ upper S (Nat.pos_of_ne_zero empty) (selectorMass_le_of_count F κ S true hCount)]

theorem paddedSelectorEntrySlots_right_eq (F : def_pairing) (κ upper : ℕ) (S : SelectionInstructions)
    (hCount : S.rightCount F κ ≤ upper) :
    paddedSelectorEntrySlots false ((upper, SelectorPayloadLength F κ, SelectorPayWidth F κ), S.raw) =
      (S.rightOrder F κ).map terminalRightSlotRaw := by
  rw [← terminalFormRightSlots_eq]
  by_cases empty : S.triples = 0
  · exact paddedEmptySlots_eq false F κ upper S empty
  · unfold paddedSelectorEntrySlots
    rw [paddedSlotDimensions_eq F κ upper S (Nat.pos_of_ne_zero empty) (selectorMass_le_of_count F κ S false hCount)]

end Obfuscation.FE1.PublicWorkNetwork

end
