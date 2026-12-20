module

public import Obfuscation.Lib.FE1.TerminalWiringCircuit
public import Obfuscation.Lib.TrackC.QuadCircuitCalculus
import Obfuscation.Lib.SPRG.CompiledWiringLaw

/-!
Outside Lean: cslib's `Circuit.eval_wiring`, cslib-frontier's
`BitString.block_apply`, `BitString.block_blocksEquiv_symm` and
`BitString.blocksEquiv_symm_apply`, and Mathlib's finite append and product laws.
Checks the live public address and truth-table inputs to every descent root.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Sharing

variable {C : Configuration} {I : Instance}

abbrev TerminalWiringData (C : Configuration) (I : Instance) :=
  C.CompiledWirings I × MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I)

def terminalWiringSource (data : TerminalWiringData C I) : def_bits (C.terminalWiringInputWidth I) :=
  encodeWiredTerminalInput data.1 data.2

abbrev TerminalRoot (C : Configuration) (I : Instance) :=
  Fin (rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity)

/-- The share, row and component used at one root address are fixed by the template. -/
def terminalRootCoordinate (C : Configuration) (I : Instance)
    (root : TerminalRoot C I) (p : Fin C.levels) (row : Fin (C.matrixSide I)) :
    Fin (C.shares I) × Fin (C.matrixSide I) × Fin C.generator.arity :=
  let template := ((rootOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity).symm root).1
  let slot := paddedTemplateSlot template p.divNat
  (slot.1, OutputMatrix.rowPermutation (C.gridLog I) (Routing.offsetCode slot.2.2) row, p.modNat)

/-- The offset of one bit of the compiled row, keeping the public framing out of the row. -/
def terminalRowWire (C : Configuration) (I : Instance)
    (share : Fin (C.shares I)) (row : Fin (C.matrixSide I))
    (bit : Fin (SPRG.rowWidth (C.nativeLength I) C.generator.arity)) : Fin (C.terminalWiringInputWidth I) :=
  Fin.castAdd (slotInputWidth C I) (finProdFinEquiv (share,
    Fin.natAdd (SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent) (finProdFinEquiv (row, bit))))

private theorem terminalRowWire_read (data : TerminalWiringData C I)
    (share : Fin (C.shares I)) (row : Fin (C.matrixSide I))
    (bit : Fin (SPRG.rowWidth (C.nativeLength I) C.generator.arity)) :
    terminalWiringSource data (terminalRowWire C I share row bit) =
      BitString.block (bitsRight (n := SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent)
        (data.1 share)) row bit := by
  simp only [terminalWiringSource, encodeShareTerminalInput, terminalRowWire, bitsAppend, Fin.append_left,
    BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply, BitString.block_apply]
  rfl

/-- The raw little-endian address is the contiguous field named by the root read. -/
def terminalRootAddressWire (C : Configuration) (I : Instance)
    (root : TerminalRoot C I) (p : Fin C.levels) (row : Fin (C.matrixSide I))
    (bit : Fin (SPRG.addressWidth (C.nativeLength I))) : Fin (C.terminalWiringInputWidth I) :=
  let ix := terminalRootCoordinate C I root p row
  terminalRowWire C I ix.1 ix.2.1 (Fin.castAdd (2 ^ C.generator.arity) (finProdFinEquiv (ix.2.2, bit)))

/-- Reading the projected address and using the frozen decoder gives the root map. -/
theorem terminalRootAddressWire_decode (data : TerminalWiringData C I)
    (root : TerminalRoot C I) (p : Fin C.levels) (row : Fin (C.matrixSide I)) :
    SPRG.readAddress (C.nativeLength_pos I) (terminalWiringSource data ∘ terminalRootAddressWire C I root p row) =
      rootAddress (C.rows I data.1) (C.nativeLength_pos I) root p row := by
  let ix := terminalRootCoordinate C I root p row
  let address : def_bits (SPRG.addressWidth (C.nativeLength I)) := fun bit =>
    terminalWiringSource data (terminalRootAddressWire C I root p row bit)
  change SPRG.readAddress (C.nativeLength_pos I) address = _
  have hp : p.modNat.val < (C.rows I data.1 ix.1 ix.2.1).arity := p.modNat.isLt
  unfold rootAddress patternAddress
  change _ = if ha : p.modNat.val < (C.rows I data.1 ix.1 ix.2.1).arity then
    (C.rows I data.1 ix.1 ix.2.1).addresses ⟨p.modNat.val, ha⟩ else ⟨0, C.nativeLength_pos I⟩
  rw [dite_eq_left hp]
  unfold Configuration.rows SPRG.readSlotRow SPRG.readRow
  dsimp only
  apply congrArg (SPRG.readAddress (C.nativeLength_pos I))
  funext bit
  exact terminalRowWire_read data ix.1 ix.2.1 (Fin.castAdd (2 ^ C.generator.arity)
    (finProdFinEquiv (ix.2.2, bit)))

/-- Each root address field can be used directly as a circuit output with no gates. -/
theorem terminalRootAddress_project (root : TerminalRoot C I) (p : Fin C.levels) (row : Fin (C.matrixSide I)) :
    QuadComputes terminalWiringSource
      (fun data => terminalWiringSource data ∘ terminalRootAddressWire C I root p row) 0 :=
  QuadComputes.project _

/-- The truth-table entry on a fixed root pattern is also an input wire. -/
def terminalPatternWire (C : Configuration) (I : Instance)
    (template : Template (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I))
    (pattern : RootPattern C.generator.arity) (row : Fin (C.matrixSide I)) (p : Fin 6) :
    Fin (C.terminalWiringInputWidth I) :=
  let slot := paddedTemplateSlot template p
  let row' := OutputMatrix.rowPermutation (C.gridLog I) (Routing.offsetCode slot.2.2) row
  let value := BitString.equivFin C.generator.arity (fun i => pattern (finProdFinEquiv (p, i)))
  terminalRowWire C I slot.1 row' (Fin.natAdd (C.generator.arity * SPRG.addressWidth (C.nativeLength I)) value)

/-- The projected truth-table bit agrees with the frozen pattern evaluator. -/
theorem terminalPatternWire_read (data : TerminalWiringData C I)
    (cell : SharingCell (C.matrixSide I))
    (template : Template (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I))
    (pattern : RootPattern C.generator.arity) (p : Fin 6) :
    terminalWiringSource data (terminalPatternWire C I template pattern cell.1 p) =
      patternSlotBit (C.rows I data.1) cell template pattern p := by
  unfold terminalPatternWire patternSlotBit Configuration.rows SPRG.readSlotRow SPRG.readRow
  simp only [dite_true]
  exact terminalRowWire_read data _ _ _

end Obfuscation.FE1

end
