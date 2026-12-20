module

public import Obfuscation.Defs.ExpGarbling.Evaluation
import Obfuscation.Sanity.Pairing
import Mathlib.Data.Fin.VecNotation

/-! Exact checks of the interval endpoints, padded rows and exponent evaluator. -/

public section

namespace Obfuscation.ExpGarbling

open Routing

-- The last column in one use and the first in the next cannot overlap.
example : (padColumn (ellP := 2) 0 31 4).val = 159 ∧
    (padColumn (ellP := 2) 1 0 0).val = 160 ∧
    (padColumn (ellP := 2) 5 31 4).val = wB 2 - 1 := by decide

-- The deleted colour is the chosen port, even when it is in the interior.
example : (otherColourCode ![true, false, true, false, true, true] 2).val = 25 ∧
    (otherColourCode ![true, false, false, false, true, true] 2).val = 25 := by decide

private def inputSite : Position 1 := ⟨.computation, 0⟩
private def outgoingSite : Position 1 := ⟨.outgoing 0 0, 0⟩
private def incomingSite : Position 1 := ⟨.incoming 0 0, 1⟩
private def outputSite : Position 1 := ⟨.computation, 1⟩

private def firstInputGate (v : Position 1) (h : 0 < (predecessors v).length)
    (f : Bool → Bool) : Gate v where
  arity := 1
  arity_le := by decide
  inputs := fun _ => ⟨0, h⟩
  inOrder := by intro i j hlt; omega
  table := fun x => f (x 0)

private theorem isPredecessorNonempty (v : Position 1)
    (h : v = outgoingSite ∨ v = incomingSite ∨ v = outputSite) :
    0 < (predecessors v).length := by
  rcases h with h | h | h <;> subst v <;>
    unfold predecessors incidentOrder <;> rw [List.length_insertionSort] <;> decide

-- This path uses the forward turn between two sites and reads one output twice.
private def toyLayout : Layout 1 1 2 where
  cell v :=
    if h : v = outgoingSite then
      h ▸ .gate (firstInputGate outgoingSite (isPredecessorNonempty _ (.inl rfl)) id)
    else if h : v = incomingSite then
      h ▸ .gate (firstInputGate incomingSite
        (isPredecessorNonempty _ (.inr (.inl rfl))) id)
    else if h : v = outputSite then
      h ▸ .gate (firstInputGate outputSite
        (isPredecessorNonempty _ (.inr (.inr rfl))) (!·))
    else if v = inputSite then .input 0 else .zero
  output _ := outputSite

-- Both raw label pairs at every wire are (2,1), and the mask equals one.
private def toyMatrix : OutputMatrix 2 (wireCoinCount 1 2) (M 1) := fun r t _ _ =>
  let k := t.val % 9
  let coin := k == 1 || k == 2 || k == 5 || k == 6 || k == 8
  if r = 0 then true else !coin

-- B has first row 3 and second row 1, so its rows collide modulo two.
private def toyB : def_bits (NB 2) := fun t =>
  decide (t.val < wB 2 * 2) || t.val % 2 == 0

private abbrev toyX : def_bits 1 := fun _ => false

private def toyExponent : Site 1 → Scalar 1 2 → ℕ :=
  transcriptExponent toyLayout toyMatrix (Nat.le_refl _) toyX toyB

-- An unused colour row and unused source band are zero.
set_option maxRecDepth 8192 in
example : toyExponent outgoingSite.site (scalarIndex outgoingSite.track (.gate 2 4)) = 0 ∧
    toyExponent outgoingSite.site (scalarIndex outgoingSite.track (.source 4)) = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem toyExponent_colour :
    toyExponent outgoingSite.site (scalarIndex outgoingSite.track (.gate 1 4)) = 8 := by
  have cell : toyLayout.cell outgoingSite = .gate (firstInputGate outgoingSite
    (isPredecessorNonempty _ (.inl rfl)) id) := by simp [toyLayout]
  have band : scalarBand (scalarIndex outgoingSite.track (.gate 1 4 : ScalarBand 2)) =
    .gate 1 4 := by decide
  unfold toyExponent transcriptExponent scalarExponent
  simp only [band]
  change (match toyLayout.cell outgoingSite with
    | .gate g => if 1 < 2 ^ g.arity then
      gateRowExponent (wireCoins toyMatrix (Nat.le_refl _)) (matrixB toyB) g
        (colourWord g.arity 1) 4 else 0
    | _ => 0) = 8
  rw [cell]
  simp only [firstInputGate, Nat.reducePow, Nat.one_lt_ofNat, ite_true, gateRowExponent]
  simp [Gate.input, predecessors, predecessorTable, outgoingSite, incidentOrder]
  decide +kernel

set_option maxRecDepth 8192 in
example : toyExponent incomingSite.site (scalarIndex incomingSite.track .mask) = 0 ∧
    toyExponent outputSite.site (scalarIndex outputSite.track .mask) = 1 := by decide +kernel

private noncomputable abbrev pairing := Obfuscation.Sanity.twoElementPairing
private noncomputable def toyOpened : OpenedTranscript pairing 0 () 1 2 :=
  openedTranscript pairing 0 () toyB toyExponent

private theorem toyPairGenerator (i : Fin 2) (column : Fin (wB 2)) :
    pairing.pairing 0 () (pairing.generator .one 0 ()) (toyOpened.powerB i column) =
      bracketElement pairing .target 0 () (matrixB toyB i column : pairing.Scalar 0 ()) := by
  rw [show pairing.generator .one 0 () = bracketElement pairing .one 0 () 1 by
    simp [bracketElement]]
  change pairing.pairing 0 () (bracketElement pairing .one 0 () 1)
      (bracketElement pairing .two 0 () (matrixB toyB i column : pairing.Scalar 0 ())) = _
  rw [pair_bracketElement, one_mul]

private def toyActive : Position 1 → Label 2 := fun v =>
  label (wireCoins toyMatrix (Nat.le_refl _)) v false

-- The zero-width extension still keeps a separately indexed mask and colour.
example : labelColour (label (ellP := 0) (fun _ _ => true) inputSite false) = true := by decide

-- The two matrix entries collide as group elements even with different raw words.
example : matrixB toyB 0 0 = 3 ∧ matrixB toyB 1 0 = 1 ∧
    (toyOpened.powerB 0 0 : ZMod 2) = toyOpened.powerB 1 0 := by decide +kernel

example : ∀ i, labelWord (toyActive inputSite) i =
    labelWord (label (wireCoins toyMatrix (Nat.le_refl _)) inputSite true) i := by decide

-- Each track has five slots at ℓp = 1. Set one label bit in each of the first two
-- tracks, for opposite values of b, and set only the outgoing track's mask bit.
private def distinctCoinMatrix : OutputMatrix 1 (wireCoinCount 1 1) (M 1) :=
  fun _ t column row => column == 0 && row == 1 && (t.val == 0 || t.val == 7 || t.val == 9)

example :
    let compute : Position 1 := ⟨.computation, gridSite 1 0⟩
    let outgoing : Position 1 := ⟨.outgoing 0 0, compute.site⟩
    let coins := wireCoins distinctCoinMatrix (Nat.le_refl _)
    labelWord (label coins compute false) 0 0 = true ∧
    labelWord (label coins compute true) 0 0 = false ∧
    labelWord (label coins outgoing false) 0 0 = false ∧
    labelWord (label coins outgoing true) 0 0 = true ∧
    wireMask coins compute = false ∧ wireMask coins outgoing = true := by decide

-- Without pad removal the selected colour power is zero modulo two. The
-- actual local gate step reads colour one from the same row after removal.
set_option maxRecDepth 8192 in
example :
    readBit pairing 0 () (toyOpened.scalars outgoingSite.site
      (scalarIndex outgoingSite.track (.gate 1 4))) = false ∧
    labelColour (decodeLabelStep pairing 0 () toyLayout toyOpened toyActive outgoingSite) = true := by
  constructor
  · change readBit pairing 0 () (bracketElement pairing .target 0 ()
      (toyExponent outgoingSite.site (scalarIndex outgoingSite.track (.gate 1 4)) :
        pairing.Scalar 0 ())) = false
    rw [toyExponent_colour]
    decide +kernel
  · have cell : toyLayout.cell outgoingSite = .gate (firstInputGate outgoingSite
        (isPredecessorNonempty _ (.inl rfl)) id) := by simp [toyLayout]
    unfold labelColour decodeLabelStep
    rw [cell]
    unfold gateBitPower
    simp [firstInputGate, Gate.input, predecessors, predecessorTable, outgoingSite, incidentOrder]
    change readBit pairing 0 ()
      (bracketElement pairing .target 0 ()
        (toyExponent outgoingSite.site (scalarIndex outgoingSite.track (.gate 1 4)) :
          pairing.Scalar 0 ()) -
        ∑ j : Fin 1, padPower pairing 0 () toyOpened.powerB (toyActive inputSite)
          (padColumn 0 (otherColourCode (fun _ : Fin 1 => labelColour (toyActive inputSite)) j) 4)) = true
    rw [toyExponent_colour, Fin.sum_univ_one]
    simp only [padPower, Fin.sum_univ_two, toyPairGenerator]
    decide +kernel

end Obfuscation.ExpGarbling

end
