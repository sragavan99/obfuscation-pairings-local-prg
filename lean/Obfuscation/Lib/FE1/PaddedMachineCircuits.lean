module

public import Obfuscation.Lib.FE1.PaddedCircuitUniform
public import Obfuscation.Lib.FE1.PaddedCircuitPrinter
import Obfuscation.Lib.Univ.ProgramCode

/-!
Checks the exact joint, encryption, decryption and compiler circuit
interfaces from their respective polynomial-time word algorithms.
Outside Lean: cslib-frontier's word slicing, product and list composition
laws, and the typed circuit constructor `Circuit.ofCode_code`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime Compiler
open PublicWorkNetwork

abbrev PaddedEncryptInput := FEParameters × List Bool × List Bool × List Bool
abbrev paddedEncryptInputEncoding : PaddedEncryptInput ↪ List Bool :=
  encProd feParameterEncoding (encProd encBits (encProd encBits encBits))

abbrev PaddedDecryptInput := FEParameters × List Bool × List Bool
abbrev paddedDecryptInputEncoding : PaddedDecryptInput ↪ List Bool :=
  encProd feParameterEncoding (encProd encBits encBits)

/-- The positive-shape FE circuits, with the precise public arities. -/
abbrev PaddedCircuitsAt (C : Configuration) (A : ℕ) (key tail : Polynomial ℕ) (p : FEParameters) :=
  PaddedFECircuits (paddedInstance p) p.2.2.2 (paddedWidth C A p) (paddedKeyWidth key p)
    (paddedSetupWidth C tail p) (paddedCap C A p)

/-- The compiler circuit word is padded as function code for the next compiler level. -/
def paddedCompilerOutput (C : Configuration) (A : ℕ) (nativePrinter : PrinterInput → List Bool)
    (p : PaddedPrinterInput) : List Bool :=
  let width := paddedWidth C A p.1
  encodePadded (paddedCap C A p.1) (p.1.2.1 + width) width
    (paddedEncryptionPrinterCode C A nativePrinter p)

theorem paddedCompilerOutput_polyTime (C : Configuration) (valid : C.Valid) (A : ℕ)
    {nativePrinter : PrinterInput → List Bool}
    (hPrint : ComputableInPolyTime nativePrinter printerEncoding encBits) :
    ComputableInPolyTime (paddedCompilerOutput C A nativePrinter) paddedPrinterEncoding encBits := by
  let p := fst feParameterEncoding encBits
  have width := (paddedWidth_polyTime C valid A).comp p
  have cap := (paddedCap_polyTime C valid A).comp p
  exact computable_encodePadded cap (unary_add' p.snd'.fst' width) width
    (paddedEncryptionPrinterCode_polyTime C valid A hPrint)

/-- Recover the circuit represented by the public printer at the specified arities. -/
def paddedCompileEnc (C : Configuration) (A : ℕ) (nativePrinter : PrinterInput → List Bool)
    (p : FEParameters) (key : def_bits (paddedWidth C A p)) :
    def_circuit (p.2.1 + paddedWidth C A p) (paddedWidth C A p) :=
  let width := paddedWidth C A p
  (Circuit.ofCode (p.2.1 + width) width (paddedEncryptionPrinterCode C A nativePrinter (p, List.ofFn key))).getD
    (resizeCircuit (p.2.1 + width) width)

theorem paddedCompileEnc_eq_of_code (C : Configuration) (A : ℕ)
    (nativePrinter : PrinterInput → List Bool) (p : FEParameters) (key : def_bits (paddedWidth C A p))
    (circuit : def_circuit (p.2.1 + paddedWidth C A p) (paddedWidth C A p))
    (code : paddedEncryptionPrinterCode C A nativePrinter (p, List.ofFn key) = circuit.code) :
    paddedCompileEnc C A nativePrinter p key = circuit := by
  dsimp only [paddedCompileEnc]
  rw [code, Circuit.ofCode_code, Option.getD_some]

set_option maxHeartbeats 1500000 in
/-- One selection of circuits implements all four algorithms and exposes
its uniform code printers. -/
structure PaddedMachineCircuits (C : Configuration) (A : ℕ) (key tail : Polynomial ℕ)
    (runJoint : PaddedJointInput → List Bool × List Bool) (runEnc : PaddedEncryptInput → List Bool)
    (runDec : PaddedDecryptInput → List Bool) (nativePrinter : PrinterInput → List Bool) where
  circuits : ∀ p : FEParameters, PaddedCircuitsAt C A key tail p
  jointPrinter : ComputableInPolyTime (fun p => (circuits p).joint.code) feParameterEncoding Boolean.encCode
  encPrinter : ComputableInPolyTime (fun p => (circuits p).enc.code) feParameterEncoding Boolean.encCode
  decPrinter : ComputableInPolyTime (fun p => (circuits p).dec.code) feParameterEncoding Boolean.encCode
  compPrinter : ComputableInPolyTime (fun p => (circuits p).comp.code) feParameterEncoding Boolean.encCode
  joint_eval : ∀ (p : FEParameters) (f : def_bits (codeLength p.2.2.1 p.2.1 p.2.2.2))
      (j : def_bits (paddedSetupWidth C tail p)),
    let word := runJoint (p, List.ofFn f, List.ofFn j)
    evalCircuit (circuits p).joint (bitsAppend (n := codeLength p.2.2.1 p.2.1 p.2.2.2)
      (m := paddedSetupWidth C tail p) f j) =
      BitString.ofList (paddedWidth C A p + paddedKeyWidth key p) (word.1 ++ word.2)
  enc_eval : ∀ (p : FEParameters) (pk : def_bits (paddedWidth C A p)) (x : def_bits p.2.1) (r : def_bits (paddedWidth C A p)),
    evalCircuit (circuits p).enc (bitsAppend (n := paddedWidth C A p + p.2.1)
      (m := paddedWidth C A p) (bitsAppend pk x) r) =
      BitString.ofList (paddedWidth C A p) (runEnc (p, List.ofFn pk, List.ofFn x, List.ofFn r))
  dec_eval : ∀ (p : FEParameters) (sk : def_bits (paddedKeyWidth key p)) (ct : def_bits (paddedWidth C A p)),
    evalCircuit (circuits p).dec (bitsAppend (n := paddedKeyWidth key p) (m := paddedWidth C A p) sk ct) =
      BitString.ofList p.2.2.2 (runDec (p, List.ofFn sk, List.ofFn ct))
  comp_eval : ∀ (p : FEParameters) (pk : def_bits (paddedWidth C A p)),
    evalCircuit (circuits p).comp pk =
      BitString.ofList (codeLength (paddedCap C A p) (p.2.1 + paddedWidth C A p) (paddedWidth C A p))
        (paddedCompilerOutput C A nativePrinter (p, List.ofFn pk))
  compileEnc_eq : ∀ p pk, (circuits p).compileEnc pk = paddedCompileEnc C A nativePrinter p pk

set_option maxHeartbeats 1100000 in
theorem exists_paddedMachineCircuits (C : Configuration) (valid : C.Valid) (A : ℕ)
    (key tail : Polynomial ℕ) {runJoint : PaddedJointInput → List Bool × List Bool}
    {runEnc : PaddedEncryptInput → List Bool} {runDec : PaddedDecryptInput → List Bool}
    {nativePrinter : PrinterInput → List Bool}
    (hJoint : ComputableInPolyTime runJoint paddedJointInputEncoding (encProd encBits encBits))
    (hEnc : ComputableInPolyTime runEnc paddedEncryptInputEncoding encBits)
    (hDec : ComputableInPolyTime runDec paddedDecryptInputEncoding encBits)
    (hPrint : ComputableInPolyTime nativePrinter printerEncoding encBits) :
    Nonempty (PaddedMachineCircuits C A key tail runJoint runEnc runDec nativePrinter) := by
  let param := fst feParameterEncoding encBits
  let word := snd feParameterEncoding encBits
  let p := id' (encIn := feParameterEncoding)
  have width := paddedWidth_polyTime C valid A
  have cap := paddedCap_polyTime C valid A
  have keyWidth := paddedKeyWidth_polyTime key
  have setupWidth := paddedSetupWidth_polyTime C valid tail
  have fnCodeWidth := codeLength_polyTime p.snd'.snd'.fst' p.snd'.fst' p.snd'.snd'.snd'
  have before := fnCodeWidth.comp param
  have j := hJoint.comp (param.prod ((bitsTakeWithInput word before).prod (bitsDropWithInput word before)))
  obtain ⟨J, Jcode, Jeval⟩ := exists_paddedWordCircuit (unary_add' fnCodeWidth setupWidth)
    (unary_add' width keyWidth) (ComputableInPolyTime.bitsAppend j.fst' j.snd')
  have widthOnWord := width.comp param
  have message := param.snd'.fst'
  have e := hEnc.comp (param.prod ((bitsTakeWithInput word widthOnWord).prod
    ((bitsTakeWithInput (bitsDropWithInput word widthOnWord) message).prod
      (bitsDropWithInput word (unary_add' widthOnWord message)))))
  obtain ⟨En, Ecode, Eeval⟩ := exists_paddedWordCircuit (unary_add' (unary_add' width p.snd'.fst') width) width e
  have keyOnWord := keyWidth.comp param
  have d := hDec.comp (param.prod ((bitsTakeWithInput word keyOnWord).prod (bitsDropWithInput word keyOnWord)))
  obtain ⟨D, Dcode, Deval⟩ := exists_paddedWordCircuit (unary_add' keyWidth width) p.snd'.snd'.snd' d
  obtain ⟨Comp, Ccode, Ceval⟩ := exists_paddedWordCircuit width
    (codeLength_polyTime cap (unary_add' p.snd'.fst' width) width)
    (paddedCompilerOutput_polyTime C valid A hPrint)
  refine ⟨⟨fun p => ⟨J p, En p, D p, paddedCompileEnc C A nativePrinter p, Comp p⟩,
    Jcode, Ecode, Dcode, Ccode, ?_, ?_, ?_, Ceval, fun _ _ => rfl⟩⟩
  · intro p f j
    simpa only [bitsAppend, BitString.ofList, List.ofFn_fin_append, Function.comp_def, List.length_ofFn,
      List.take_left', List.drop_left'] using Jeval p (bitsAppend f j)
  · intro p pk x r
    have afterPk : (List.ofFn pk ++ (List.ofFn x ++ List.ofFn r)).drop (paddedWidth C A p) =
        List.ofFn x ++ List.ofFn r := by rw [List.drop_left' List.length_ofFn]
    have afterX : (List.ofFn pk ++ List.ofFn x ++ List.ofFn r).drop (paddedWidth C A p + p.2.1) =
        List.ofFn r := by rw [List.drop_left' (by simp)]
    have beforePk : (List.ofFn pk ++ (List.ofFn x ++ List.ofFn r)).take (paddedWidth C A p) =
        List.ofFn pk := by rw [List.take_left' List.length_ofFn]
    have beforeX : (List.ofFn x ++ List.ofFn r).take p.2.1 = List.ofFn x := by
      rw [List.take_left' List.length_ofFn]
    have needed := Eeval p (bitsAppend (bitsAppend pk x) r)
    simp only [bitsAppend, List.ofFn_fin_append, Function.comp_def] at needed
    change _ = BitString.ofList _ (runEnc (p,
      (List.ofFn pk ++ List.ofFn x ++ List.ofFn r).take (paddedWidth C A p),
      ((List.ofFn pk ++ List.ofFn x ++ List.ofFn r).drop (paddedWidth C A p)).take p.2.1,
      (List.ofFn pk ++ List.ofFn x ++ List.ofFn r).drop (paddedWidth C A p + p.2.1))) at needed
    rw [afterX, List.append_assoc, beforePk, afterPk, beforeX] at needed
    exact needed
  · intro p sk ct
    simpa only [bitsAppend, List.ofFn_fin_append, Function.comp_def, List.length_ofFn,
      List.take_left', List.drop_left'] using Deval p (bitsAppend sk ct)

end Obfuscation.FE1

end
