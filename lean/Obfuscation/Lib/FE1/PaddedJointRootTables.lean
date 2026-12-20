module

public import Obfuscation.Lib.FE1.PaddedJointInstructionAdvice
public import Obfuscation.Lib.FE1.PaddedRootAdviceSlots
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Checks polynomial-time production of the frozen root address ports and the
literal table, in their root, round, coordinate and address order.
Outside Lean: cslib-frontier's `mapWithInput`, `binary_testBit_binary`,
`unary_div_const` and `unary_mod'`, and Lean's `List.map_ofFn`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Sharing Cslib Turing.MultiTapeTM ComputableInPolyTime

private abbrev RootRoundInput := (Shape × ℕ) × ℕ
private abbrev rootRoundInputEncoding := encProd (encProd shapeEncoding encUnary) encUnary
private abbrev RootCellInput := (RootRoundInput × ℕ) × ℕ
private abbrev rootCellInputEncoding := encProd (encProd rootRoundInputEncoding encUnary) encUnary

private def jointRootRoundSlot (C : Configuration) (p : RootRoundInput) : RawRootSlot :=
  rawRootTemplateSlotAt (rootAdviceDimensions C p.1.1) (p.1.2 / 2 ^ (6 * C.generator.arity))
    (p.2 / C.generator.arity)

private theorem jointRootRoundSlot_polyTime (C : Configuration) :
    ComputableInPolyTime (jointRootRoundSlot C) rootRoundInputEncoding rawRootSlotEncoding := by
  let p := id' (encIn := rootRoundInputEncoding)
  let dims := (computable_rootAdviceDimensions C).comp p.fst'.fst'
  let template := (unary_div_const (2 ^ (6 * C.generator.arity))).comp p.fst'.snd'
  let slot := (unary_div_const C.generator.arity).comp p.snd'
  have time := computable_rawRootTemplateSlotAt.comp ((dims.prod template).prod slot)
  exact time.of_enc_eq (fun _ => rfl)

private theorem jointRootRoundSlot_eq (C : Configuration) (I : Instance)
    (root : TerminalRoot C I) (round : Fin C.levels) :
    jointRootRoundSlot C (((I.security, I.messageWidth, I.functionCap), root.val), round.val) =
      rawRootSlot (paddedTemplateSlot ((rootOrdinal _ _ _ _ _ C.generator.arity).symm root).1 round.divNat) := by
  let t := ((rootOrdinal _ _ _ _ _ C.generator.arity).symm root).1
  have hRoot := congrArg Prod.fst (jointRootOrdinalPair_eq root)
  change root.val / 2 ^ (6 * C.generator.arity) = (templateOrdinal _ _ _ _ _ t).val at hRoot
  let d : RootAdviceDimensions := (C.gridLog I, C.scalarTapeWidth I, C.groupW I, C.sharingIndex I,
    C.formulaBound I, I.messageWidth, C.matrixSide I)
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  change rawRootTemplateSlotAt (rootAdviceDimensions C (I.security, I.messageWidth, I.functionCap))
    (root.val / 2 ^ (6 * C.generator.arity)) round.divNat.val = _
  rw [hRoot]
  have hDims : rootAdviceDimensions C (I.security, I.messageWidth, I.functionCap) = d := by
    unfold rootAdviceDimensions d
    rw [hI]
  rw [hDims]
  exact rawRootTemplateSlotAt_eq t round.divNat

private def jointRootWireAt (C : Configuration) (p : RootCellInput) : ℕ :=
  let shape := p.1.1.1.1
  let I := instanceOfShape shape
  let round := p.1.1.2
  let row := p.1.2
  let bit := p.2
  let slot := jointRootRoundSlot C p.1.1
  let moved := jointMovedCoordinate true (C.gridLog I) slot.2.2 (C.matrixSide I) row
  slot.1 * C.wiringWidth I +
    (SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent +
      (moved * SPRG.rowWidth (C.nativeLength I) C.generator.arity +
        ((round % C.generator.arity) * SPRG.addressWidth (C.nativeLength I) + bit)))

private theorem jointRootWireAt_polyTime (C : Configuration) :
    ComputableInPolyTime (jointRootWireAt C) rootCellInputEncoding encUnary := by
  let p := id' (encIn := rootCellInputEncoding)
  let shape := p.fst'.fst'.fst'.fst'
  let slot := (jointRootRoundSlot_polyTime C).comp p.fst'.fst'
  let moved := jointMovedCoordinate_polyTime true ((computable_gridLog C).comp shape) slot.snd'.snd'
    ((computable_matrixSide C).comp shape) p.fst'.snd'
  let component := unary_mod' p.fst'.fst'.snd' (const C.generator.arity)
  let addr := unary_add' (unary_mul' component ((jointAddressWidth_polyTime C).comp shape)) p.snd'
  let row := unary_mul' moved ((jointRowWidth_polyTime C).comp shape)
  let share := unary_mul' slot.fst' ((computable_wiringWidth C).comp shape)
  exact unary_add' share (unary_add' ((jointPublicFieldWidth_polyTime C).comp shape) (unary_add' row addr))

private theorem jointRootWireAt_eq (C : Configuration) (I : Instance)
    (root : TerminalRoot C I) (round : Fin C.levels) (row : Fin (C.matrixSide I))
    (bit : Fin (SPRG.addressWidth (C.nativeLength I))) :
    jointRootWireAt C (((((I.security, I.messageWidth, I.functionCap), root.val), round.val), row.val), bit.val) =
      (terminalRootAddressWire C I root round row bit).val := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold jointRootWireAt
  simp only [hI, jointRootRoundSlot_eq, rawRootSlot, jointOffsetCode_eq, jointRowCoordinate_eq,
    terminalRootCoordinate, jointTerminalRootAddressWire_eq]
  rfl

private def jointRootWireTable (C : Configuration) (shape : Shape) : TerminalAddressWires :=
  let I := instanceOfShape shape
  let dims := rootAdviceDimensions C shape
  (List.range (dims.roots C.generator.arity)).map fun root =>
    (List.range C.levels).map fun round =>
      (List.range (C.matrixSide I)).map fun row =>
        (List.range (SPRG.addressWidth (C.nativeLength I))).map fun bit =>
          jointRootWireAt C ((((shape, root), round), row), bit)

private theorem jointRootWireTable_polyTime (C : Configuration) :
    ComputableInPolyTime (jointRootWireTable C) shapeEncoding TerminalAddressWiresEncoding := by
  let row := id' (encIn := encProd rootRoundInputEncoding encUnary)
  have bits := jointRangeMap_polyTime ((jointAddressWidth_polyTime C).comp row.fst'.fst'.fst')
    (jointRootWireAt_polyTime C)
  let round := id' (encIn := rootRoundInputEncoding)
  have rows := jointRangeMap_polyTime ((computable_matrixSide C).comp round.fst'.fst') bits
  have rounds := jointRangeMap_polyTime (const C.levels) rows
  have machine := jointRangeMap_polyTime (jointRoots_polyTime C) rounds
  exact machine.of_enc_eq (fun _ => rfl)

private theorem jointRootWireTable_eq (C : Configuration) (I : Instance) :
    jointRootWireTable C (I.security, I.messageWidth, I.functionCap) = terminalRootWireTable C I := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold jointRootWireTable terminalRootWireTable
  simp only [rootAdviceDimensions, RootAdviceDimensions.roots, hI, ← Routing.ofFn_val_eq_range, List.map_ofFn]
  apply congrArg List.ofFn
  funext root
  apply congrArg List.ofFn
  funext round
  apply congrArg List.ofFn
  funext row
  apply congrArg List.ofFn
  funext port
  exact jointRootWireAt_eq C I root round row port

private def jointRootLiteralAt (C : Configuration) (p : RootCellInput) : RawPointer :=
  let shape := p.1.1.1.1
  let I := instanceOfShape shape
  let root := p.1.1.1.2
  let round := p.1.1.2
  let addr := p.1.2
  let col := p.2
  let slot := jointRootRoundSlot C p.1.1
  let moved := jointMovedCoordinate false (C.gridLog I) slot.2.2 (C.matrixSide I) col
  let pattern := root % 2 ^ (6 * C.generator.arity)
  (BitPointer.seed slot.1 slot.2.1 moved addr (pattern.testBit round)).raw

private theorem jointRootLiteralAt_polyTime (C : Configuration) :
    ComputableInPolyTime (jointRootLiteralAt C) rootCellInputEncoding rawPointerEncoding := by
  let p := id' (encIn := rootCellInputEncoding)
  let shape := p.fst'.fst'.fst'.fst'
  let slot := (jointRootRoundSlot_polyTime C).comp p.fst'.fst'
  let moved := jointMovedCoordinate_polyTime false ((computable_gridLog C).comp shape) slot.snd'.snd'
    ((computable_matrixSide C).comp shape) p.snd'
  let pattern := unary_mod' p.fst'.fst'.fst'.snd' (const (2 ^ (6 * C.generator.arity)))
  let bit := binary_testBit_binary (unary_to_binary.comp pattern) (unary_to_binary.comp p.fst'.fst'.snd')
  exact jointSeedPointer_polyTime slot.fst' slot.snd'.fst' moved p.fst'.snd' bit

private theorem jointRootLiteralAt_eq (C : Configuration) (I : Instance)
    (root : TerminalRoot C I) (round : Fin C.levels) (addr : Fin (C.nativeLength I))
    (col : Fin (C.matrixSide I)) :
    jointRootLiteralAt C (((((I.security, I.messageWidth, I.functionCap), root.val), round.val), addr.val), col.val) =
      (rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
        (C.formulaBound I) C.generator.arity (C.nativeLength I) root round addr col).raw := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  have bit := jointRootPatternBit_eq root round
  unfold jointRootLiteralAt
  simp only [hI, jointRootRoundSlot_eq, rawRootSlot, jointOffsetCode_eq, jointColumnCoordinate_eq]
  change (BitPointer.seed _ _ _ _ ((rootOrdinalPair (2 ^ (6 * C.generator.arity)) root.val).2.testBit round.val)).raw = _
  rw [bit]
  rfl

private def jointRootLiteralTable (C : Configuration) (shape : Shape) : TerminalLiteralTable :=
  let I := instanceOfShape shape
  let dims := rootAdviceDimensions C shape
  (List.range (dims.roots C.generator.arity)).map fun root =>
    (List.range C.levels).map fun round =>
      (List.range (C.nativeLength I)).map fun addr =>
        (List.range (C.matrixSide I)).map fun col =>
          jointRootLiteralAt C ((((shape, root), round), addr), col)

private theorem jointRootLiteralTable_polyTime (C : Configuration) :
    ComputableInPolyTime (jointRootLiteralTable C) shapeEncoding TerminalLiteralTableEncoding := by
  let addr := id' (encIn := encProd rootRoundInputEncoding encUnary)
  have cols := jointRangeMap_polyTime ((computable_matrixSide C).comp addr.fst'.fst'.fst')
    (jointRootLiteralAt_polyTime C)
  let round := id' (encIn := rootRoundInputEncoding)
  have addrs := jointRangeMap_polyTime ((computable_nativeLength C).comp round.fst'.fst') cols
  have rounds := jointRangeMap_polyTime (const C.levels) addrs
  have machine := jointRangeMap_polyTime (jointRoots_polyTime C) rounds
  exact machine.of_enc_eq (fun _ => rfl)

private theorem jointRootLiteralTable_eq (C : Configuration) (I : Instance) :
    jointRootLiteralTable C (I.security, I.messageWidth, I.functionCap) =
      terminalLiteralTable (rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I) C.generator.arity (C.nativeLength I)) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold jointRootLiteralTable terminalLiteralTable terminalRootLiteralTable
  simp only [rootAdviceDimensions, RootAdviceDimensions.roots, hI, ← Routing.ofFn_val_eq_range, List.map_ofFn]
  apply congrArg List.ofFn
  funext root
  apply congrArg List.ofFn
  funext round
  apply congrArg List.ofFn
  funext addr
  apply congrArg List.ofFn
  funext col
  exact jointRootLiteralAt_eq C I root round addr col

theorem jointRootWireTable_exact_polyTime (C : Configuration) : JointRootWiresTime C := by
  refine (jointRootWireTable_polyTime C).of_enc_eq ?_
  intro p
  rcases p with ⟨μ, n, c⟩
  rw [jointRootWireTable_eq C ⟨μ, n, c⟩]
  rfl

theorem jointRootLiteralTable_exact_polyTime (C : Configuration) : JointRootLiteralsTime C := by
  refine (jointRootLiteralTable_polyTime C).of_enc_eq ?_
  intro p
  rcases p with ⟨μ, n, c⟩
  rw [jointRootLiteralTable_eq C ⟨μ, n, c⟩]
  rfl

end Obfuscation.FE1

end
