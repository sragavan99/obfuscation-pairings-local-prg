module

public import Obfuscation.Lib.FE1.TerminalShapeCircuits
public import Obfuscation.Lib.FE1.QuadSimulatorCircuit

/-!
Outside Lean: Mathlib's finite cardinalities and monotonicity of natural
arithmetic, and Lean's dependent function application.
Checks the padded terminal quadratic computation at every bounded live shape,
with the same success bit, encoded public key, secret columns and ciphertext
as the native simulator.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

/-- All legal native pairs of row widths and the number of forms. -/
abbrev TerminalQuadShape (U V Q : ℕ) := Fin (U + 1) × Fin (V + 1) × Fin (Q + 1)

namespace TerminalQuadShape

variable {U V Q u v q : ℕ}

def ofFits (hu : u ≤ U) (hv : v ≤ V) (hq : q ≤ Q) : TerminalQuadShape U V Q :=
  (⟨u, Nat.lt_succ_of_le hu⟩, ⟨v, Nat.lt_succ_of_le hv⟩, ⟨q, Nat.lt_succ_of_le hq⟩)

abbrev left (shape : TerminalQuadShape U V Q) : ℕ := shape.1.val
abbrev right (shape : TerminalQuadShape U V Q) : ℕ := shape.2.1.val
abbrev keys (shape : TerminalQuadShape U V Q) : ℕ := shape.2.2.val

theorem left_le (shape : TerminalQuadShape U V Q) : shape.left ≤ U :=
  Nat.le_of_lt_succ shape.1.isLt

theorem right_le (shape : TerminalQuadShape U V Q) : shape.right ≤ V :=
  Nat.le_of_lt_succ shape.2.1.isLt

theorem keys_le (shape : TerminalQuadShape U V Q) : shape.keys ≤ Q :=
  Nat.le_of_lt_succ shape.2.2.isLt

end TerminalQuadShape

theorem terminalQuadViewLength_mono (F : def_pairing) (κ : ℕ)
    {u U v V q Q : ℕ} (hu : u ≤ U) (hv : v ≤ V) (hq : q ≤ Q) :
    quadViewLength F κ u v q ≤ quadViewLength F κ U V Q := by
  dsimp only [quadViewLength, quadPublicKeyLength, quadCiphertextLength, groupMatrixLength]
  gcongr

theorem terminalQuadSimulatorGates_mono (F : def_pairing) (κ : ℕ)
    {u U v V q Q unit unit' : ℕ} (hu : u ≤ U) (hv : v ≤ V) (hq : q ≤ Q) (hUnit : unit ≤ unit') :
    quadSimulatorGates F κ u v q unit ≤ quadSimulatorGates F κ U V Q unit' := by
  dsimp only [quadSimulatorGates, quadSimulatorKeyGates, quadViewLength,
    quadPublicKeyLength, quadCiphertextLength, groupMatrixLength]
  gcongr

/-- One terminal block can hold any native encoded result up to these dimensions. -/
abbrev terminalQuadResultWidth (F : def_pairing) (κ U V Q : ℕ) :=
  1 + quadViewLength F κ U V Q

theorem TerminalQuadShape.resultWidth_le {U V Q : ℕ} (shape : TerminalQuadShape U V Q)
    (F : def_pairing) (κ : ℕ) :
    terminalQuadResultWidth F κ shape.left shape.right shape.keys ≤ terminalQuadResultWidth F κ U V Q :=
  Nat.add_le_add_left (terminalQuadViewLength_mono F κ shape.left_le shape.right_le shape.keys_le) _

/-- Read the occupied prefix of a terminal result exactly at the selected shape. -/
theorem terminalDecodeQuadResult_pad {F : def_pairing} {κ U V Q : ℕ} (shape : TerminalQuadShape U V Q)
    (result : Option (def_bits (quadViewLength F κ shape.left shape.right shape.keys))) :
    decodeQuadSimulatorResult
      (terminalPadWord (m := terminalQuadResultWidth F κ U V Q) (encodeQuadSimulatorResult result) ∘
        Fin.castLE (shape.resultWidth_le F κ)) = result := by
  rw [terminalPadWord_prefix, decode_encodeQuadSimulatorResult]

/-- Cost including the shape tests, the simulator gates and the result multiplexers. -/
def terminalQuadGateBound (F : def_pairing) (κ U V Q w guardCost formCost powerCost rawCost : ℕ) : ℕ :=
  (U + 1) * ((V + 1) * (Q + 1)) *
    (guardCost +
      quadSimulatorGates F κ U V Q (quadProcessorUnit F κ + formCost + powerCost +
        (rawCost + F.gateBound κ + (F.scalarLength κ + w * (22 * (F.scalarLength κ + 1) + 3)))) +
      4 * terminalQuadResultWidth F κ U V Q)

set_option maxHeartbeats 700000 in
/-- Compile forms, powers and raw fair-word wires for a live native shape. -/
theorem terminalQuad_computes {α : Type} {n w : ℕ} {F : def_pairing} {κ U V Q : ℕ}
    {src : α → def_bits n} (K : QuadProcessor F κ src) (live : α → TerminalQuadShape U V Q)
    (forms : (s : TerminalQuadShape U V Q) → (x : α) → Fin s.keys → QuadForm (K.Scalar x) s.left s.right)
    (powers : (s : TerminalQuadShape U V Q) → (x : α) → Fin s.keys → K.Group .two x)
    (tape : (s : TerminalQuadShape U V Q) → α → QuadSimulatorSlot s.left s.right → def_bits w)
    {guardCost formCost powerCost rawCost : ℕ}
    (guard : ∀ s, QuadComputes src (fun x (_ : Fin 1) => decide (live x = s)) guardCost)
    (readForm : ∀ s q i, K.ScalarComputes (fun x => forms s x q i) formCost)
    (readPower : ∀ s q, K.GroupComputes .two (fun x => powers s x q) powerCost)
    (readTape : ∀ s i, QuadComputes src (fun x => tape s x i) rawCost) :
    QuadComputes src (fun x => terminalPadWord (m := terminalQuadResultWidth F κ U V Q)
      (encodeQuadSimulatorResult (quadSimulatorBounded (forms (live x) x) (powers (live x) x) (tape (live x) x))))
      (terminalQuadGateBound F κ U V Q w guardCost formCost powerCost rawCost) := by
  let unit := quadProcessorUnit F κ + formCost + powerCost +
    (rawCost + F.gateBound κ + (F.scalarLength κ + w * (22 * (F.scalarLength κ + 1) + 3)))
  let result (s : TerminalQuadShape U V Q) (x : α) : def_bits (terminalQuadResultWidth F κ U V Q) :=
    terminalPadWord (encodeQuadSimulatorResult (quadSimulatorBounded (forms s x) (powers s x) (tape s x)))
  have hBranch (s : TerminalQuadShape U V Q) : QuadComputes src (result s)
      (quadSimulatorGates F κ U V Q unit) :=
    (terminalPadWord_computes (quadSimulatorBounded_computes K (readForm s) (readPower s) (readTape s))).budget
      (terminalQuadSimulatorGates_mono F κ s.left_le s.right_le s.keys_le le_rfl)
  simpa only [result, terminalQuadGateBound, Fintype.card_prod, Fintype.card_fin, unit] using
    terminalShape_computes live result guard hBranch

end Obfuscation.FE1

end
