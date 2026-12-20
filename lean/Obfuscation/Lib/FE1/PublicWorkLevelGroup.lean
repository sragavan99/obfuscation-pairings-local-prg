module

public import Obfuscation.Lib.FE1.PublicWorkMachine
public import Obfuscation.Lib.FE1.PublicWorkPowerB
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.List

/-!
Checks reading the group description from a serialized level public key
and uniform specialization of the scalar-reduction circuit to that group.
Outside Lean: cslib-frontier's `BitString.ofFn_ofList_eq_take`,
`ComputableInPolyTime.bitsTakeWithInput`, `bitsReplicate`, and the
polynomial-time product and composition rules.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-- Interpret the initial description field of a serialized level key. -/
def groupFromLevelWord (C : Configuration) (p : PrinterInput) :
    EncodedGroup C.pairing (C.groupIndex (instanceOfShape p.1)) :=
  ⟨BitString.ofList _ p.2⟩

theorem groupFromLevelWord_eq {C : Configuration} {I : Instance} (pk : PublicKey C I) (t : Fin C.levels) :
    groupFromLevelWord C ((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels t)) =
      (pk.quad t).group := by
  cases I
  change EncodedGroup.mk (BitString.ofList _ (List.ofFn (pk.levels t))) =
    EncodedGroup.mk (bitsLeft (pk.levels t))
  congr 1
  funext i
  simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, bitsLeft,
    dite_eq_left (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)), Option.getD_some]
  rfl

theorem computable_groupFromLevelWord_description (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p : PrinterInput => List.ofFn (groupFromLevelWord C p).description)
      printerEncoding encBits := by
  have index := (computable_groupIndex C).comp (fst shapeEncoding encBits)
  have width := (computable_pairingWidths valid.2.1).1.comp index
  have word := snd shapeEncoding encBits
  simpa only [groupFromLevelWord, BitString.ofFn_ofList_eq_take, Function.comp_apply] using
    bitsTakeWithInput (ComputableInPolyTime.bitsAppend word ((bitsReplicate false).comp width)) width

theorem computable_levelReduction (C : Configuration) (valid : C.Valid) (R : ScalarFamily)
    (hR : ComputableInPolyTime (fun a => (R a).code) ScalarArithmetic.parameterEncoding Boolean.encCode) :
    ComputableInPolyTime (fun p : PrinterInput =>
      (R (powerBParameters (groupFromLevelWord C p) (C.scalarTapeWidth (instanceOfShape p.1)))).code)
      printerEncoding Boolean.encCode := by
  have shape := fst shapeEncoding encBits
  have index := (computable_groupIndex C).comp shape
  have scalar := (computable_pairingWidths valid.2.1).2.1.comp index
  have description := computable_groupFromLevelWord_description C valid
  have order := EncodedGroup.computable_order valid.2.1 index description
  exact hR.comp (((computable_drawBits C).comp shape).prod
    ((const 0 (encOut := encUnary)).prod (scalar.prod order)))

end Obfuscation.FE1.PublicWorkNetwork

end
