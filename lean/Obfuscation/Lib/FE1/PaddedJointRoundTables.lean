module

public import Obfuscation.Lib.FE1.PaddedJointSchedule
public import Obfuscation.Lib.FE1.TerminalInstructionMachine
public import Obfuscation.Lib.FE1.PublicWorkKeyDimensions
public import Obfuscation.Lib.FE1.PublicWorkTapeWidth
import Obfuscation.Lib.FE1.PairingCircuitSpecialization
import Obfuscation.Lib.FE1.SelectorDigitsLaw
import Obfuscation.Lib.Bilinear.PartitionProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
Checks the uniform production of the terminal recipe table and the table of
partition descriptions, matching counts, and weighted invocations.
Outside Lean: Lean's `List.ofFn_eq_map` and cslib-frontier's `optionSome`,
`mapConst`, `length_list`, and `unary_pow_clog_const`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Bilinear Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

theorem jointOrderBits_polyTime (C : Configuration) :
    ComputableInPolyTime (fun p => C.orderBits (instanceOfShape p)) shapeEncoding encUnary :=
  unary_add' (unary_mul' (const C.implementation.upperOrderCoefficient) (computable_groupIndex C)) (const 1)

theorem jointPayWidth_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p => SelectorPayWidth C.pairing (C.groupIndex (instanceOfShape p)))
      shapeEncoding encUnary := by
  let elem := (computable_pairingWidths valid.2.1).2.2
  let g₁ := (elem .one).comp (computable_groupIndex C)
  let g₂ := (elem .two).comp (computable_groupIndex C)
  exact unary_add' (unary_add' g₂ (unary_mul' (const 2) g₁)) (const 3)

theorem jointPayloadLength_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p => SelectorPayloadLength C.pairing (C.groupIndex (instanceOfShape p)))
      shapeEncoding encUnary :=
  unary_add' (const 1) (unary_mul' (const 2) (jointPayWidth_polyTime C valid))

private theorem jointWeightedInvocations_polyTime (C : Configuration) (valid : C.Valid)
    (hk : 0 < C.levels) (step : Step C.levels) :
    ComputableInPolyTime
      (fun p => weightedInvocations (C.pairing.elementLength .one (C.groupIndex (instanceOfShape p)))
        (C.pairing.elementLength .two (C.groupIndex (instanceOfShape p)))
        ((constructionSchedule hk C.alpha_pos).r (C.matrixSide (instanceOfShape p)) step))
      shapeEncoding encUnary := by
  let r := jointMatchingWidth_polyTime C hk step
  let digit := unary_pow_clog_const (unary_add' r (const 1)) 2 4
  exact unary_mul' (unary_mul' (const 4) (jointPayloadLength_polyTime C valid)) ((unary_pow 2).comp digit)

theorem jointRecipeRoundTable_polyTime (C : Configuration) (hk : 0 < C.levels) :
    ComputableInPolyTime
      (fun p => terminalRecipeRoundTable (M := C.matrixSide (instanceOfShape p))
        (constructionSchedule hk C.alpha_pos))
      shapeEncoding (encList (encProd encUnary encUnary)) := by
  unfold terminalRecipeRoundTable
  simp only [List.ofFn_eq_map]
  apply mapConst (List.finRange C.levels)
  intro round _
  apply (jointBucketWidth_polyTime C hk round).prod
  split
  · exact jointMatchingWidth_polyTime C hk _
  · exact const 0

private theorem jointChildParameters_polyTime (C : Configuration) (valid : C.Valid)
    (hk : 0 < C.levels) (step : Step C.levels) :
    ComputableInPolyTime
      (fun p =>
        let I := instanceOfShape p
        terminalChildParameters (M := C.matrixSide I) (m := C.nativeLength I)
          (constructionSchedule hk C.alpha_pos) step (C.pairing.elementLength .one (C.groupIndex I))
          (C.pairing.elementLength .two (C.groupIndex I)) (C.orderBits I))
      shapeEncoding TerminalChildParametersEncoding := by
  let B := jointBucketWidth_polyTime C hk step.round
  let next := jointBucketWidth_polyTime C hk step.next
  let r := jointMatchingWidth_polyTime C hk step
  let part := partitionProgram_polyTime.comp (B.prod r)
  let matching := (length_list (encList (encProd encNat encNat))).comp part.snd'
  let sizes := (computable_nativeLength C).prod
    (matching.prod ((jointWeightedInvocations_polyTime C valid hk step).prod (jointOrderBits_polyTime C)))
  refine ((B.prod (next.prod part)).prod sizes).of_enc_eq ?_
  intro p
  congr 1
  let I := instanceOfShape p
  let s := constructionSchedule hk C.alpha_pos
  let P := roundPartition (M := C.matrixSide I) s step
  have exactPart := partitionProgram_eq (s.B (C.matrixSide I) step.round) (s.r (C.matrixSide I) step)
  have exactCount : (partitionDescription P).2.length = matchingCount s step (C.matrixSide I) := by
    simpa only [partitionDescription, selectorNodeMatchingOrder, List.length_map, List.length_attach] using
      (selectorNodeMatchingOrder_length (C.matrixSide I) s step)
  change terminalChildParameters (M := C.matrixSide I) (m := C.nativeLength I) s step
    (C.pairing.elementLength .one (C.groupIndex I)) (C.pairing.elementLength .two (C.groupIndex I))
    (C.orderBits I) =
    ((s.B (C.matrixSide I) step.round, s.B (C.matrixSide I) step.next,
      partitionProgram (s.B (C.matrixSide I) step.round, s.r (C.matrixSide I) step)),
      C.nativeLength I,
      (partitionProgram (s.B (C.matrixSide I) step.round, s.r (C.matrixSide I) step)).2.length, _, _)
  rw [exactPart]
  change _ = (_, _, (partitionDescription P).2.length, _, _)
  rw [exactCount]
  rfl

theorem jointRoundTable_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels) :
    ComputableInPolyTime
      (fun p =>
        let I := instanceOfShape p
        terminalRoundTable (M := C.matrixSide I) (m := C.nativeLength I)
          (constructionSchedule hk C.alpha_pos) (C.pairing.elementLength .one (C.groupIndex I))
          (C.pairing.elementLength .two (C.groupIndex I)) (C.orderBits I))
      shapeEncoding TerminalRoundTableEncoding := by
  simp only [terminalRoundTable, List.ofFn_eq_map]
  apply mapConst (List.finRange C.levels)
  intro round _
  split
  · exact (optionSome TerminalChildParametersEncoding).comp (jointChildParameters_polyTime C valid hk _)
  · exact const none

end Obfuscation.FE1

end
