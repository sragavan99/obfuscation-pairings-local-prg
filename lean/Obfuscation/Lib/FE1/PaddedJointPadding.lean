module

public import Obfuscation.Lib.FE1.PaddedBudgetMachine
import Obfuscation.Lib.FE1.SymmetricUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.BitString.List.Binary

/-!
Checks the polynomial-time padding of the native joint issuance words.
Outside Lean: cslib-frontier's `bitsLow`, `bitsReplicate`, `bitsTakeWithInput`,
`length_bits`, `unary_to_binary`, `unary_clog_const`, `BitString.lowBits_eq_ofFn`
and `BitString.ofFn_ofList_eq_take`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev PaddedJointInput := FEParameters × List Bool × List Bool

abbrev paddedJointInputEncoding : PaddedJointInput ↪ List Bool :=
  encProd feParameterEncoding (encProd encBits encBits)

def paddedJointScale (p : FEParameters) : ℕ := p.1 + p.2.1 + p.2.2.1

theorem paddedJointScale_polyTime : ComputableInPolyTime paddedJointScale feParameterEncoding encUnary := by
  let p := id' (encIn := feParameterEncoding)
  exact unary_add' (unary_add' p.fst' p.snd'.fst') p.snd'.snd'.fst'

theorem bitWordOfLength_polyTime {α : Type} {enc : α ↪ List Bool}
    {width : α → ℕ} {word : α → List Bool}
    (hWidth : ComputableInPolyTime width enc encUnary) (hWord : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun p => List.ofFn (BitString.ofList (width p) (word p))) enc encBits := by
  exact (bitsTakeWithInput (hWord.bitsAppend ((bitsReplicate false).comp hWidth)) hWidth).of_enc_eq
    fun p => congrArg encBits (BitString.ofFn_ofList_eq_take (width p) (word p))

theorem padFunctionalKey_polyTime {α : Type} {enc : α ↪ List Bool}
    {bound : α → ℕ} {word : α → List Bool}
    (hBound : ComputableInPolyTime bound enc encUnary) (hWord : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun p => padFunctionalKey (bound p) (word p)) enc encBits := by
  have hWidth := (unary_clog_const 2).comp (unary_add' hBound (const 1))
  have hLength := unary_to_binary.comp (length_bits.comp hWord)
  have hLow : ComputableInPolyTime
      (fun p => List.ofFn (pairingNatWord (functionalKeyLengthWidth (bound p)) (word p).length)) enc encBits :=
    (bitsLow hWidth hLength).of_enc_eq (fun p => congrArg encBits
      (BitString.lowBits_eq_ofFn (functionalKeyLengthWidth (bound p)) (word p).length).symm)
  exact hLow.bitsAppend (bitWordOfLength_polyTime hBound hWord)

def paddedJointMachine (C : Configuration) (A : ℕ) (keyBound : Polynomial ℕ)
    (native : PaddedJointInput → List Bool × List Bool) (p : PaddedJointInput) : List Bool × List Bool :=
  (List.ofFn (BitString.ofList (paddedBudgetWidth C.generator A 1 p.1) (native p).1),
    padFunctionalKey (keyBound.eval (paddedJointScale p.1)) (native p).2)

theorem paddedJointMachine_polyTime (C : Configuration) (A : ℕ) (keyBound : Polynomial ℕ)
    {native : PaddedJointInput → List Bool × List Bool}
    (hNative : ComputableInPolyTime native paddedJointInputEncoding (encProd encBits encBits)) :
    ComputableInPolyTime (paddedJointMachine C A keyBound native) paddedJointInputEncoding (encProd encBits encBits) := by
  let parameters := fst feParameterEncoding (encProd encBits encBits)
  exact (bitWordOfLength_polyTime ((paddedBudgetWidth_polyTime C.generator A 1).comp parameters) hNative.fst').prod
    (padFunctionalKey_polyTime ((computable_natPolynomial keyBound).comp (paddedJointScale_polyTime.comp parameters)) hNative.snd')

theorem paddedJointMachine_eq (C : Configuration) (valid : C.Valid) (A : ℕ) (keyBound : Polynomial ℕ)
    (native : PaddedJointInput → List Bool × List Bool) (p : PaddedJointInput) :
    paddedJointMachine C A keyBound native p =
      (List.ofFn (BitString.ofList
        (Nat.floor (FEBudget p.1.1 p.1.2.1 p.1.2.2.1 A (saving C.generator))) (native p).1),
        padFunctionalKey (keyBound.eval (paddedJointScale p.1)) (native p).2) := by
  have width := paddedBudgetWidth_eq C.generator valid.1 A 1 p.1
  simp only [Nat.cast_one, one_mul] at width
  unfold paddedJointMachine
  rw [BitString.ofFn_ofList_eq_take, BitString.ofFn_ofList_eq_take, width]

end Obfuscation.FE1

end
