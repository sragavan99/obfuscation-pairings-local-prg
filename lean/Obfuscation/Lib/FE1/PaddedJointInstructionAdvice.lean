module

public import Obfuscation.Lib.FE1.PaddedJointCoordinates
public import Obfuscation.Lib.FE1.PaddedJointSeedPointers
public import Obfuscation.Lib.FE1.PaddedJointWirings
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Checks uniform production of the complete terminal advice from its root
wiring and literal table machines, and the native wiring input with unused
slots filled by false.
Outside Lean: cslib-frontier's `bitsReplicate`, `bitsAppend`, and
`BitString.ofFn_blocksEquiv_symm`, and Mathlib's `Nat.ceilDiv_eq_add_pred_div`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Bilinear Cslib Turing.MultiTapeTM ComputableInPolyTime

theorem jointRoots_polyTime (C : Configuration) :
    ComputableInPolyTime (fun p =>
      let I := instanceOfShape p
      rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I) C.generator.arity) shapeEncoding encUnary := by
  have h := (computable_rootAdviceRootCount C.generator.arity).comp (computable_rootAdviceDimensions C)
  exact h.of_enc_eq (fun _ => rfl)

private theorem jointForestDimensions_polyTime (C : Configuration) (hk : 0 < C.levels) :
    ComputableInPolyTime (fun p =>
      let I := instanceOfShape p
      let s := constructionSchedule hk C.alpha_pos
      (rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I) C.generator.arity,
        C.matrixSide I, C.matrixSide I ⌈/⌉ s.B (C.matrixSide I) (firstRound hk)))
      shapeEncoding (encProd encUnary (encProd encUnary encUnary)) := by
  simp only [Nat.ceilDiv_eq_add_pred_div]
  let width := computable_matrixSide C
  let bucket := jointBucketWidth_polyTime C hk (firstRound hk)
  let count := unary_div' (unary_sub' (unary_add' width bucket) (const 1)) bucket
  exact (jointRoots_polyTime C).prod (width.prod count)

abbrev JointRootWiresTime (C : Configuration) : Prop :=
  ComputableInPolyTime (fun p => terminalRootWireTable C (instanceOfShape p))
    shapeEncoding TerminalAddressWiresEncoding

abbrev JointRootLiteralsTime (C : Configuration) : Prop :=
  ComputableInPolyTime (fun p =>
    let I := instanceOfShape p
    terminalLiteralTable (rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I) C.generator.arity (C.nativeLength I)))
    shapeEncoding TerminalLiteralTableEncoding

theorem jointTerminalLayoutAdvice_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels)
    (hWires : JointRootWiresTime C) :
    ComputableInPolyTime (fun p => terminalLayoutAdvice C (instanceOfShape p) hk)
      shapeEncoding TerminalLayoutAdviceEncoding := by
  let m := computable_nativeLength C
  let plan := (jointForestDimensions_polyTime C hk).prod
    ((unary_sub' m (const 1)).prod (hWires.prod (jointRoundTable_polyTime C valid hk)))
  let selector := (jointPayloadLength_polyTime C valid).prod
    ((jointPayWidth_polyTime C valid).prod (computable_drawBits C))
  let encryption := (computable_encryptionPrefixWidth C).prod
    ((computable_rootBlocks C).prod (computable_nativeRootColumns C))
  let count := unary_mul' (jointRoots_polyTime C) ((unary_pow 2).comp (computable_matrixSide C))
  let direct := m.prod ((jointDirect_polyTime C hk).prod count)
  exact plan.prod (selector.prod (encryption.prod (direct.prod (jointRecipeRoundTable_polyTime C hk))))

theorem jointTerminalLiveAdvice_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels)
    (hWires : JointRootWiresTime C) :
    ComputableInPolyTime (fun p => terminalLiveLevelAdvice C (instanceOfShape p) hk)
      shapeEncoding TerminalLiveLevelAdviceEncoding := by
  have geometry := (unary_sub' (computable_nativeLength C) (const 1)).prod hWires
  have forest := (jointForestDimensions_polyTime C hk).prod (jointRoundTable_polyTime C valid hk)
  have advice := geometry.prod (forest.prod (jointDirect_polyTime C hk))
  apply (advice.prod (jointRecipeRoundTable_polyTime C hk)).of_enc_eq
  intro p
  simp only [terminalLiveLevelAdvice, terminalLiveForestAdvice, TerminalRoot, Fintype.card_fin]

theorem jointTerminalInstructionAdvice_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels)
    (hWires : JointRootWiresTime C) (hLiterals : JointRootLiteralsTime C) :
    ComputableInPolyTime (fun p => terminalInstructionAdvice C (instanceOfShape p) hk)
      shapeEncoding TerminalInstructionAdviceEncoding :=
  ((jointTerminalLiveAdvice_polyTime C valid hk hWires).prod (jointTerminalLayoutAdvice_polyTime C valid hk hWires)).prod
    ((hLiterals.prod (jointSeedPointers_polyTime C)).prod
      ((jointBucketWidth_polyTime C hk (firstRound hk)).prod (jointOrderBits_polyTime C)))

def paddedJointWiringSource (C : Configuration) (p : PrinterInput) : List Bool :=
  p.2 ++ List.replicate (slotInputWidth C (instanceOfShape p.1)) false

theorem paddedJointWiringSource_polyTime (C : Configuration) :
    ComputableInPolyTime (paddedJointWiringSource C) printerEncoding encBits := by
  let p := id' (encIn := printerEncoding)
  let shares := (computable_shares C).comp p.fst'
  let types := (computable_matrixTypes C).comp p.fst'
  let side := (computable_matrixSide C).comp p.fst'
  exact p.snd'.bitsAppend ((bitsReplicate false).comp (unary_mul' shares (unary_mul' types (unary_mul' side side))))

theorem paddedJointWiringSource_eq (C : Configuration) (I : Instance) (wires : C.CompiledWirings I) :
    paddedJointWiringSource C
      ((I.security, I.messageWidth, I.functionCap), (List.finRange (C.shares I)).flatMap (List.ofFn ∘ wires)) =
      List.ofFn (terminalWiringSource (wires, fun _ _ _ _ => false)) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  let packed : def_bits (C.shares I * C.wiringWidth I) := BitString.blocksEquiv.symm wires
  let slots : def_bits (slotInputWidth C I) :=
    BitString.blocksEquiv.symm fun _ : Fin (C.shares I) => encodeSlotColumns (fun _ _ _ => false)
  have hPacked : List.ofFn packed =
      (List.finRange (C.shares I)).flatMap (List.ofFn ∘ wires) := by
    unfold packed
    rw [BitString.ofFn_blocksEquiv_symm, List.ofFn_eq_map, List.flatten_eq_flatMap, List.flatMap_map]
    rfl
  have hSlots : List.ofFn slots = List.replicate (slotInputWidth C I) false := by
    rw [← List.ofFn_const]
    apply congrArg List.ofFn
    funext i
    simp only [slots, BitString.blocksEquiv_symm_apply, encodeSlotColumns]
  change (List.finRange (C.shares I)).flatMap (List.ofFn ∘ wires) ++
    List.replicate (slotInputWidth C (instanceOfShape (I.security, I.messageWidth, I.functionCap))) false =
      List.ofFn (Fin.append packed slots)
  rw [hI, List.ofFn_fin_append, hPacked, hSlots]

end Obfuscation.FE1

end
