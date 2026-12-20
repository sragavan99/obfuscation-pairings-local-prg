module

public import Obfuscation.Lib.FE1.PaddedJointCoordinates
public import Obfuscation.Lib.FE1.PaddedRootAdviceSlots
public import Obfuscation.Lib.FE1.TerminalPlanAddresses

/-!
Checks the uniform list of six wiring addresses for a fixed root pattern,
with the native slot order, row permutation, and truth-table bit index.
Outside Lean: cslib-frontier's polynomial-time map, product and unary
arithmetic machines, and Lean's `List.map_ofFn` and finite index equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Sharing Turing.MultiTapeTM ComputableInPolyTime

abbrev RootPatternWiresInput := Shape × ℕ × ℕ
abbrev rootPatternWiresInputEncoding : RootPatternWiresInput ↪ List Bool :=
  encProd shapeEncoding (encProd encUnary encUnary)

def rawRootPatternWire (C : Configuration) (pattern : RootPattern C.generator.arity)
    (i : Fin 6) (p : RootPatternWiresInput) : ℕ :=
  let I := instanceOfShape p.1
  let slot := rawRootTemplateSlotAt (rootAdviceDimensions C p.1) p.2.1 i.val
  let row := jointMovedCoordinate true (C.gridLog I) slot.2.2 (C.matrixSide I) p.2.2
  let value := (BitString.equivFin C.generator.arity (fun j => pattern (finProdFinEquiv (i, j)))).val
  slot.1 * C.wiringWidth I + (SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent +
    (row * SPRG.rowWidth (C.nativeLength I) C.generator.arity +
      (C.generator.arity * SPRG.addressWidth (C.nativeLength I) + value)))

private theorem computable_rawRootPatternWire (C : Configuration) (pattern : RootPattern C.generator.arity)
    (i : Fin 6) :
    ComputableInPolyTime (rawRootPatternWire C pattern i) rootPatternWiresInputEncoding encUnary := by
  let p := id' (encIn := rootPatternWiresInputEncoding)
  let shape := p.fst'
  let d := (computable_rootAdviceDimensions C).comp shape
  let slot := computable_rawRootTemplateSlotAt.comp ((d.prod p.snd'.fst').prod (const i.val))
  let moved := jointMovedCoordinate_polyTime true ((computable_gridLog C).comp shape) slot.snd'.snd'
    ((computable_matrixSide C).comp shape) p.snd'.snd'
  let value := (BitString.equivFin C.generator.arity (fun j => pattern (finProdFinEquiv (i, j)))).val
  have shareOffset := unary_mul' slot.fst' ((computable_wiringWidth C).comp shape)
  have rowOffset := unary_mul' moved ((jointRowWidth_polyTime C).comp shape)
  have truthOffset := unary_add' (unary_mul' (const C.generator.arity)
    ((jointAddressWidth_polyTime C).comp shape)) (const value)
  exact unary_add' shareOffset (unary_add' ((jointPublicFieldWidth_polyTime C).comp shape)
    (unary_add' rowOffset truthOffset))

def rawRootPatternWires (C : Configuration) (pattern : RootPattern C.generator.arity)
    (p : RootPatternWiresInput) : List ℕ :=
  List.ofFn fun i : Fin 6 => rawRootPatternWire C pattern i p

theorem computable_rawRootPatternWires (C : Configuration) (pattern : RootPattern C.generator.arity) :
    ComputableInPolyTime (rawRootPatternWires C pattern) rootPatternWiresInputEncoding (encList encUnary) := by
  refine (mapConst (List.finRange 6) (fun i _ => computable_rawRootPatternWire C pattern i)).of_enc_eq ?_
  intro p
  simp only [rawRootPatternWires, List.finRange, List.map_ofFn]
  rfl

theorem rawRootPatternWires_eq (C : Configuration) (I : Instance)
    (template : Template (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I))
    (pattern : RootPattern C.generator.arity) (row : Fin (C.matrixSide I)) :
    rawRootPatternWires C pattern ((I.security, I.messageWidth, I.functionCap),
      (templateOrdinal _ _ _ _ _ template).val, row.val) =
      List.ofFn (fun i : Fin 6 => (terminalPatternWire C I template pattern row i).val) := by
  apply congrArg List.ofFn
  funext i
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold rawRootPatternWire rootAdviceDimensions
  dsimp only
  rw [hI, rawRootTemplateSlotAt_eq]
  simp only [rawRootSlot, jointOffsetCode_eq, jointRowCoordinate_eq, terminalPatternWire]
  let slot := paddedTemplateSlot template i
  let moved := OutputMatrix.rowPermutation (C.gridLog I) (Routing.offsetCode slot.2.2) row
  let value := BitString.equivFin C.generator.arity (fun j => pattern (finProdFinEquiv (i, j)))
  let bit : Fin (SPRG.rowWidth (C.nativeLength I) C.generator.arity) :=
    Fin.natAdd (C.generator.arity * SPRG.addressWidth (C.nativeLength I)) value
  exact (jointTerminalRowWire_eq C I slot.1 moved bit).symm

end Obfuscation.FE1.PublicWorkNetwork

end
