module

public import Obfuscation.Lib.FE1.TerminalSelectorHeaders
public import Obfuscation.Lib.FE1.OrderSelectorSlots
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's polynomial-time `range`, `mapWithInput`,
`flatMapWithInput`, `cons'`, and list concatenation. Checks numeric selector
slots in the frozen order for both appended lists and for output columns.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalFormDimensions := (ℕ × ℕ) × (ℕ × ℕ × ℕ)
abbrev TerminalFormDimensionsEncoding :=
  encProd (encProd encUnary encUnary) (encProd encUnary (encProd encUnary encUnary))

abbrev TerminalFormSlot := List ℕ
abbrev TerminalFormSlotEncoding := encList encUnary
abbrev TerminalFormSlotsEncoding := encList TerminalFormSlotEncoding

/-- Enumerate nested initial segments in lexicographic order. -/
def terminalCoordinates {A : Type} : List (A → ℕ) → A → List (List ℕ)
  | [], _ => [[]]
  | size :: sizes, input => (List.range (size input)).flatMap fun i =>
      (terminalCoordinates sizes input).map (List.cons i)

theorem terminalCoordinates_polyTime {A : Type} {enc : A ↪ List Bool} (sizes : List (A → ℕ))
    (hSizes : ∀ size ∈ sizes, ComputableInPolyTime size enc encUnary) :
    ComputableInPolyTime (terminalCoordinates sizes) enc TerminalFormSlotsEncoding := by
  induction sizes with
  | nil => exact const [[]]
  | cons size sizes ih =>
    have space := range.comp (hSizes size (List.mem_cons_self ..))
    have tail := ih (fun f hf => hSizes f (List.mem_cons_of_mem _ hf))
    let input := encProd enc encUnary
    let h := fst input TerminalFormSlotEncoding
    let fields := snd input TerminalFormSlotEncoding
    have expand := mapWithInput (f := fun (p : A × ℕ) rest => p.2 :: rest)
      (tail.comp (fst enc encUnary)) (cons' h.snd' fields)
    exact flatMapWithInput (f := fun p i => (terminalCoordinates sizes p).map (List.cons i)) space expand

def terminalFormPrefix (p : TerminalFormDimensions) : List TerminalFormSlot :=
  terminalCoordinates [(·.1.1), (·.1.2), (·.2.1)] p

private theorem terminalFormPrefix_polyTime :
    ComputableInPolyTime terminalFormPrefix TerminalFormDimensionsEncoding TerminalFormSlotsEncoding := by
  apply terminalCoordinates_polyTime
  intro f hf
  let h := id' (encIn := TerminalFormDimensionsEncoding)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact h.fst'.fst'
  · exact h.fst'.snd'
  · exact h.snd'.fst'

def terminalFormSlotTails (isLeft : Bool) (p : TerminalFormDimensions) : List TerminalFormSlot :=
  terminalCoordinates ((·.2.2.1) :: (if isLeft then [fun _ => 2] else []) ++ [fun _ => 2, fun _ => 2]) p

private theorem terminalFormSlotTails_polyTime (isLeft : Bool) :
    ComputableInPolyTime (terminalFormSlotTails isLeft) TerminalFormDimensionsEncoding TerminalFormSlotsEncoding := by
  apply terminalCoordinates_polyTime
  intro f hf
  cases isLeft <;> simp at hf <;> rcases hf with rfl | rfl
  all_goals first | exact (id' (encIn := TerminalFormDimensionsEncoding)).snd'.snd'.fst' | exact const 2

def terminalFormSlots (isLeft : Bool) (p : TerminalFormDimensions) : List TerminalFormSlot :=
  [0] :: (terminalFormPrefix p).flatMap fun head =>
    ((terminalFormSlotTails isLeft p).map fun tail => 1 :: (head ++ tail)) ++
      (List.range p.2.2.2).map fun bit => 2 :: (head ++ [bit])

theorem terminalFormSlots_polyTime (isLeft : Bool) :
    ComputableInPolyTime (terminalFormSlots isLeft) TerminalFormDimensionsEncoding TerminalFormSlotsEncoding := by
  let pad := encProd TerminalFormDimensionsEncoding TerminalFormSlotEncoding
  let h := id' (encIn := pad)
  let p := fst pad TerminalFormSlotEncoding
  let tail := snd pad TerminalFormSlotEncoding
  let bp := fst pad encUnary
  let bit := snd pad encUnary
  have terms := mapWithInput (f := fun (q : TerminalFormDimensions × TerminalFormSlot) tl => 1 :: (q.2 ++ tl))
    ((terminalFormSlotTails_polyTime isLeft).comp h.fst')
    (cons' (const 1) (listAppend' p.snd' tail))
  have payloads := mapWithInput (f := fun (q : TerminalFormDimensions × TerminalFormSlot) b => 2 :: (q.2 ++ [b]))
    (range.comp h.fst'.snd'.snd'.snd')
    (cons' (const 2) (listAppend' bp.snd' (cons' bit (const []))))
  have all := flatMapWithInput
    (f := fun (q : TerminalFormDimensions) head =>
      ((terminalFormSlotTails isLeft q).map fun tail => 1 :: (head ++ tail)) ++
        (List.range q.2.2.2).map fun bit => 2 :: (head ++ [bit]))
    terminalFormPrefix_polyTime (listAppend' terms payloads)
  exact cons' (const [0]) all

def terminalFormOutputSlots (p : TerminalFormDimensions) : List TerminalFormSlot :=
  terminalCoordinates [(·.1.1), (·.1.2), (·.2.1), (·.2.1), (·.2.2.1), (fun _ => 2)] p

theorem terminalFormOutputSlots_polyTime :
    ComputableInPolyTime terminalFormOutputSlots TerminalFormDimensionsEncoding TerminalFormSlotsEncoding := by
  apply terminalCoordinates_polyTime
  intro f hf
  let h := id' (encIn := TerminalFormDimensionsEncoding)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.fst'.fst'
  · exact h.fst'.snd'
  · exact h.snd'.fst'
  · exact h.snd'.fst'
  · exact h.snd'.snd'.fst'
  · exact const 2

def terminalFormDimensions (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) : TerminalFormDimensions :=
  ((node.grids, node.matchings), (node.digitBase, SelectorPayloadLength F κ, SelectorPayWidth F κ))

def terminalLeftSlotRaw {F : def_pairing} {κ r g c : ℕ} : SelectorLeftSlot F κ r (Fin g) (Fin c) → TerminalFormSlot
  | .one => [0]
  | .matrix p d b o i s => [1, p.1.val, p.2.val, d.val, b.val, o.val, i.val, s.toNat]
  | .payload p d b => [2, p.1.val, p.2.val, d.val, b.val]

def terminalRightSlotRaw {F : def_pairing} {κ r g c : ℕ} : SelectorRightSlot F κ r (Fin g) (Fin c) → TerminalFormSlot
  | .one => [0]
  | .column p d b i s => [1, p.1.val, p.2.val, d.val, b.val, i.val, s.toNat]
  | .payload p d b => [2, p.1.val, p.2.val, d.val, b.val]

def terminalOutputSlotRaw {F : def_pairing} {κ r g c : ℕ} (s : SelectorOutputSlot F κ r (Fin g) (Fin c)) :
    TerminalFormSlot := [s.1.1.val, s.1.2.val, s.2.1.1.val, s.2.1.2.val, s.2.2.1.val, s.2.2.2.val]

private theorem range_eq_finRange_map (w : ℕ) : List.range w = (List.finRange w).map Fin.val := by simp

set_option maxHeartbeats 900000 in
theorem terminalFormOutputSlots_eq (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :
    terminalFormOutputSlots (terminalFormDimensions F κ node) = (node.outputOrder F κ).map terminalOutputSlotRaw := by
  simp only [terminalFormOutputSlots, terminalFormDimensions, terminalCoordinates, SelectionInstructions.outputOrder,
    selectorOutputOrder, selectorTripleOrder, selectorGuessOrder, range_eq_finRange_map, List.flatMap_map,
    List.flatMap_assoc, List.map_flatMap, List.map_map, List.map_cons, List.map_nil, terminalOutputSlotRaw, Function.comp_def]
  rfl

set_option maxHeartbeats 900000 in
theorem terminalFormLeftSlots_eq (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :
    terminalFormSlots true (terminalFormDimensions F κ node) = (node.leftOrder F κ).map terminalLeftSlotRaw := by
  simp only [terminalFormSlots, terminalFormPrefix, terminalFormSlotTails, terminalFormDimensions,
    terminalCoordinates, SelectionInstructions.leftOrder, selectorLeftOrder, selectorTripleOrder, ite_true,
    List.cons_append, List.nil_append, range_eq_finRange_map, List.map_cons, List.map_nil, List.append_nil,
    List.flatMap_map, List.flatMap_assoc, List.map_flatMap, List.map_append, List.map_map, List.flatMap_cons,
    List.flatMap_nil, terminalLeftSlotRaw, Function.comp_def]
  rfl

set_option maxHeartbeats 900000 in
theorem terminalFormRightSlots_eq (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :
    terminalFormSlots false (terminalFormDimensions F κ node) = (node.rightOrder F κ).map terminalRightSlotRaw := by
  simp only [terminalFormSlots, terminalFormPrefix, terminalFormSlotTails, terminalFormDimensions,
    terminalCoordinates, SelectionInstructions.rightOrder, selectorRightOrder, selectorTripleOrder, Bool.false_eq_true, ite_false,
    List.cons_append, List.nil_append, range_eq_finRange_map, List.map_cons, List.map_nil, List.append_nil,
    List.flatMap_map, List.flatMap_assoc, List.map_flatMap, List.map_append, List.map_map, List.flatMap_cons,
    List.flatMap_nil, terminalRightSlotRaw, Function.comp_def]
  rfl

end Obfuscation.FE1

end
