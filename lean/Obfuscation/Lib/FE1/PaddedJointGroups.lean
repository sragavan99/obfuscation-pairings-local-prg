module

public import Obfuscation.Lib.FE1.PaddedJointPadding
public import Obfuscation.Lib.FE1.PublicWorkMachine
import Obfuscation.Lib.FE1.PairingCircuitSpecialization
import Obfuscation.Lib.SPRG.TapePrefixCircuits
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-!
Checks the setup tape widths and the polynomial-time group setup using the
pairing implementation's sampler circuit at each level.
Outside Lean: cslib-frontier's `Decoder.decode_enc`, `Decoder.computableInPolyTime`,
`computableInPolyTime_evalCircuitOutputs`, `evalCircuitOutputs_code`,
and the polynomial-time bit-string and unary arithmetic composition laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Cslib Cslib.Circuits Cslib.Complexity
  Turing.MultiTapeTM ComputableInPolyTime

private def pairingSetupSamplerWord {F : def_pairing} (P : Theorem.PairingImplementation F) (κ : ℕ) : List Bool :=
  SPRG.samplerWord (P.setupCircuit κ)

private theorem pairingSetupSamplerWord_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F}
    (valid : P.Valid) : ComputableInPolyTime (pairingSetupSamplerWord P) encUnary encBits := by
  apply (listGetDWithInput ((Decoder.list Decoder.bits).computableInPolyTime.comp valid.2.2.2.2.2.2.2)
    (const 1) []).of_enc_eq
  intro k
  simp only [Function.comp_apply, Theorem.PairingImplementation.circuitWords, Decoder.decode_enc]
  rfl

private def pairingSetupSamplerField {F : def_pairing} (P : Theorem.PairingImplementation F)
    (i κ : ℕ) : List Bool := ((Decoder.list Decoder.bits).decode (pairingSetupSamplerWord P κ)).getD i []

private theorem pairingSetupSamplerField_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F}
    (valid : P.Valid) (i : ℕ) : ComputableInPolyTime (pairingSetupSamplerField P i) encUnary encBits :=
  listGetDWithInput ((Decoder.list Decoder.bits).computableInPolyTime.comp (pairingSetupSamplerWord_polyTime valid))
    (const i) []

theorem pairingSetupCoins_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F}
    (valid : P.Valid) : ComputableInPolyTime (fun κ => (P.setupCircuit κ).coins) encUnary encUnary := by
  apply (length_bits.comp (pairingSetupSamplerField_polyTime valid 1)).of_enc_eq
  intro κ
  simp only [Function.comp_apply, pairingSetupSamplerField, pairingSetupSamplerWord, SPRG.samplerWord,
    Decoder.decode_enc, List.getD_cons_succ, List.getD_cons_zero, encUnary_apply, List.length_replicate]

theorem pairingSetupCode_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F}
    (valid : P.Valid) : ComputableInPolyTime (fun κ => (P.setupCircuit κ).circuit.code) encUnary Boolean.encCode := by
  apply (Compiler.computable_projectCodeDecoder.comp (pairingSetupSamplerField_polyTime valid 2)).of_enc_eq
  intro κ
  simp only [Function.comp_apply, pairingSetupSamplerField, pairingSetupSamplerWord, SPRG.samplerWord,
    Decoder.decode_enc, List.getD_cons_succ, List.getD_cons_zero, circuitWord]

theorem paddedJointIndexWidth_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p => C.indexTapeWidth (instanceOfShape p)) shapeEncoding encUnary :=
  unary_mul' (computable_shares C)
    ((SPRG.computable_idSampler_coins valid.1.2.2.2.1).comp (computable_nativeLength C))

theorem paddedJointGroupWidth_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p => C.groupTapeWidth (instanceOfShape p)) shapeEncoding encUnary :=
  (pairingSetupCoins_polyTime valid.2.1).comp (computable_groupIndex C)

theorem paddedJointPrefixWidth_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p => C.setupPrefixWidth (instanceOfShape p)) shapeEncoding encUnary :=
  unary_add' (paddedJointIndexWidth_polyTime C valid)
    (unary_mul' (const C.levels) (paddedJointGroupWidth_polyTime C valid))

theorem tapeWord_polyTime {α : Type} {enc : α ↪ List Bool} {word : α → List Bool} {width start : α → ℕ}
    (hWord : ComputableInPolyTime word enc encBits) (hWidth : ComputableInPolyTime width enc encUnary)
    (hStart : ComputableInPolyTime start enc encUnary) :
    ComputableInPolyTime (fun p => List.ofFn (tapeWord (width p) (start p) (word p))) enc encBits :=
  bitWordOfLength_polyTime hWidth (bitsDropWithInput hWord hStart)

def paddedJointGroupTape (C : Configuration) (p : PrinterInput) (t : ℕ) :
    def_bits (C.groupTapeWidth (instanceOfShape p.1)) :=
  let I := instanceOfShape p.1
  tapeWord (C.groupTapeWidth I) (C.indexTapeWidth I + t * C.groupTapeWidth I) p.2

def paddedJointGroupWord (C : Configuration) (t : ℕ) (p : PrinterInput) : List Bool :=
  evalCircuitOutputs (C.implementation.setupCircuit (C.groupIndex (instanceOfShape p.1))).circuit.code
    (List.ofFn (paddedJointGroupTape C p t))

theorem paddedJointGroupWord_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedJointGroupWord C t) printerEncoding encBits := by
  let p := id' (encIn := printerEncoding)
  let group := (paddedJointGroupWidth_polyTime C valid).comp p.fst'
  let index := (paddedJointIndexWidth_polyTime C valid).comp p.fst'
  let k := (computable_groupIndex C).comp p.fst'
  have tape := tapeWord_polyTime p.snd' group (unary_add' index (unary_mul' (const t) group))
  exact computableInPolyTime_evalCircuitOutputs ((pairingSetupCode_polyTime valid.2.1).comp k) tape

theorem paddedJointGroupWord_eq (C : Configuration) (valid : C.Valid) (p : PrinterInput) (t : ℕ) :
    paddedJointGroupWord C t p = List.ofFn (C.pairing.encodeDesc (C.groupIndex (instanceOfShape p.1))
      (C.implementation.setupDescription _ (paddedJointGroupTape C p t))) := by
  let κ := C.groupIndex (instanceOfShape p.1)
  let tape : def_bits (C.implementation.setupCircuit κ).coins := paddedJointGroupTape C p t
  have input : List.ofFn (bitsAppend Fin.elim0 tape) = List.ofFn tape := by
    rw [bitsAppend, List.ofFn_fin_append]
    simp
  calc
    paddedJointGroupWord C t p =
        evalCircuitOutputs (C.implementation.setupCircuit κ).circuit.code (List.ofFn (bitsAppend Fin.elim0 tape)) := by
      rw [input]
      rfl
    _ = List.ofFn (evalCircuit (C.implementation.setupCircuit κ).circuit (bitsAppend Fin.elim0 tape)) :=
      evalCircuitOutputs_code _ _
    _ = _ := congrArg List.ofFn (valid.2.1.2.2.2.2.1 κ tape)

end Obfuscation.FE1

end
