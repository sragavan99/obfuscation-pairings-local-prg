module

public import Obfuscation.Lib.FE1.PaddedMachineCorrectness
public import Obfuscation.Lib.FE1.PaddedZeroInput
import Obfuscation.Lib.Univ.ProgramCode

/-!
Checks the positive-shape polynomial running times and description
printer, and bounds joint, decryption and compiler circuit resources for
both branches of the FE family.
Outside Lean: cslib-frontier's list and unary arithmetic machines,
circuit-code and bit-string length equations, and polynomial-time
composition.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime
open PublicWorkNetwork Compiler

variable {C : Configuration} {A : ℕ} {keyBound tailBound : Polynomial ℕ}
variable {runJoint : PaddedJointInput → List Bool × List Bool}
variable {runEnc : PaddedEncryptInput → List Bool}
variable {runDec : PaddedDecryptInput → List Bool}
variable {printNative : PrinterInput → List Bool}

/-- One common upper bound for the five numeric bounds of FE efficiency. -/
def feResourceCharge {mu N tau o : ℕ} (E : def_fe_1key mu N tau o) : ℕ :=
  circuitSize E.joint.circuit + circuitSize E.dec + E.joint.coins + E.keyLen + circuitSize E.comp

theorem efficient_of_resourceCharge {mu N tau o e : ℕ} (E : def_fe_1key mu N tau o)
    (bound : feResourceCharge E ≤ (mu + N + tau) ^ e)
    (compares : ∀ (f : BoundedCircuit tau N o) j,
      let pk := (FEJoint E f j).1
      ∃ h : circuitSize (E.compileEnc pk) ≤ E.encSizeCap,
        evalCircuit E.comp pk = def_code ⟨E.compileEnc pk, h⟩) : FEEfficient E e := by
  unfold feResourceCharge at bound
  exact ⟨by omega, by omega, by omega, by omega, by omega, compares⟩

theorem feResourceCharge_polyTime {α : Type} {enc : α ↪ List Bool} {mu N tau o : α → ℕ}
    {E : ∀ p, def_fe_1key (mu p) (N p) (tau p) (o p)}
    (fnCode : ComputableInPolyTime (fun p => codeLength (tau p) (N p) (o p)) enc encUnary)
    (pkLen : ComputableInPolyTime (fun p => (E p).pkLen) enc encUnary)
    (keyLen : ComputableInPolyTime (fun p => (E p).keyLen) enc encUnary)
    (ctLen : ComputableInPolyTime (fun p => (E p).ctLen) enc encUnary)
    (coins : ComputableInPolyTime (fun p => (E p).joint.coins) enc encUnary)
    (joint : ComputableInPolyTime (fun p => (E p).joint.circuit.code) enc Boolean.encCode)
    (dec : ComputableInPolyTime (fun p => (E p).dec.code) enc Boolean.encCode)
    (comp : ComputableInPolyTime (fun p => (E p).comp.code) enc Boolean.encCode) :
    ComputableInPolyTime (fun p => feResourceCharge (E p)) enc encUnary := by
  have hJoint := rawCircuitSize_polyTime (unary_add' fnCode coins) joint
  have hDec := rawCircuitSize_polyTime (unary_add' keyLen ctLen) dec
  have hComp := rawCircuitSize_polyTime pkLen comp
  refine (unary_add' (unary_add' (unary_add' (unary_add' hJoint hDec) coins) keyLen) hComp).of_enc_eq ?_
  intro p
  simp only [feResourceCharge, rawCircuitSize_code]

namespace PaddedMachineCircuits

variable (M : PaddedMachineCircuits C A keyBound tailBound runJoint runEnc runDec printNative)

theorem resourceCharge_polyTime (valid : C.Valid) :
    ComputableInPolyTime (fun p => feResourceCharge (M.scheme p)) feParameterEncoding encUnary := by
  let p := id' (encIn := feParameterEncoding)
  have width := paddedWidth_polyTime C valid A
  exact feResourceCharge_polyTime (E := M.scheme)
    (codeLength_polyTime p.snd'.snd'.fst' p.snd'.fst' p.snd'.snd'.snd')
    width (paddedKeyWidth_polyTime keyBound) width (paddedSetupWidth_polyTime C valid tailBound)
    M.jointPrinter M.decPrinter M.compPrinter

theorem descriptions_polyTime (valid : C.Valid) :
    ComputableInPolyTime (fun p => FECircuitDescriptions (M.scheme p)) feParameterEncoding encBits := by
  let E : FEFamily := fun mu N tau o => M.scheme (mu, N, tau, o)
  have width := paddedWidth_polyTime C valid A
  exact feDescriptions_polyTime (E := E) width (paddedKeyWidth_polyTime keyBound)
    width (paddedSetupWidth_polyTime C valid tailBound) width (paddedCap_polyTime C valid A)
    M.jointPrinter M.decPrinter M.compPrinter (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem compares (p : FEParameters)
    (printed : ∀ (f : BoundedCircuit p.2.2.1 p.2.1 p.2.2.2) (j : def_bits (paddedSetupWidth C tailBound p)),
      let pk := (FEJoint (M.scheme p) f j).1
      paddedEncryptionPrinterCode C A printNative (p, List.ofFn pk) = ((M.scheme p).compileEnc pk).code)
    (size : ∀ (f : BoundedCircuit p.2.2.1 p.2.1 p.2.2.2) (j : def_bits (paddedSetupWidth C tailBound p)),
      circuitSize ((M.scheme p).compileEnc (FEJoint (M.scheme p) f j).1) ≤ paddedCap C A p) :
    ∀ (f : BoundedCircuit p.2.2.1 p.2.1 p.2.2.2) (j : def_bits (paddedSetupWidth C tailBound p)),
      let pk := (FEJoint (M.scheme p) f j).1
      ∃ h : circuitSize ((M.scheme p).compileEnc pk) ≤ (M.scheme p).encSizeCap,
        evalCircuit (M.scheme p).comp pk = def_code ⟨(M.scheme p).compileEnc pk, h⟩ := by
  intro f j
  let pk : def_bits (paddedWidth C A p) := (FEJoint (M.scheme p) f j).1
  have h := size f j
  refine ⟨h, ?_⟩
  have eval := M.comp_eval p pk
  change evalCircuit (M.circuits p).comp pk = BitString.ofList _
    (encodePadded (paddedCap C A p) (p.2.1 + paddedWidth C A p) (paddedWidth C A p)
      (paddedEncryptionPrinterCode C A printNative (p, List.ofFn pk))) at eval
  have hPrint : paddedEncryptionPrinterCode C A printNative (p, List.ofFn pk) =
      ((M.scheme p).compileEnc pk).code := printed f j
  let bounded : BoundedCircuit (paddedCap C A p) (p.2.1 + paddedWidth C A p) (paddedWidth C A p) :=
    ⟨(M.scheme p).compileEnc pk, h⟩
  have word := (congrArg (encodePadded (paddedCap C A p) (p.2.1 + paddedWidth C A p)
    (paddedWidth C A p)) hPrint).trans (encodePadded_code bounded)
  exact eval.trans ((congrArg (BitString.ofList _) word).trans (BitString.ofList_ofFn _))

theorem polynomialTime (valid : C.Valid)
    (spec : PaddedMachineSpecifications C A keyBound tailBound runJoint runEnc runDec)
    (positive : ∀ p : FEParameters, 0 < p.1 → 0 < p.2.1 → 0 < p.2.2.1 → C.ValidInstance (paddedInstance p))
    (hJoint : ComputableInPolyTime runJoint paddedJointInputEncoding (encProd encBits encBits))
    (hEnc : ComputableInPolyTime runEnc paddedEncryptInputEncoding encBits)
    (hDec : ComputableInPolyTime runDec paddedDecryptInputEncoding encBits)
    (hPrint : ComputableInPolyTime printNative printerEncoding encBits)
    (printed : ∀ p : FEParameters, C.ValidInstance (paddedInstance p) →
      ∀ (f : BoundedCircuit p.2.2.1 p.2.1 p.2.2.2) (j : def_bits (paddedSetupWidth C tailBound p)),
        let pk := (FEJoint (M.scheme p) f j).1
        paddedEncryptionPrinterCode C A printNative (p, List.ofFn pk) = ((M.scheme p).compileEnc pk).code) :
    PaddedFEPolynomialTime (fun mu N tau o => M.scheme (mu, N, tau, o)) := by
  let print := fun p => Circuit.encCode circuitGateEncoding (paddedEncryptionPrinterCode C A printNative p)
  have printTime := computable_projectCodeWord.comp (paddedEncryptionPrinterCode_polyTime C valid A hPrint)
  refine ⟨runJoint, hJoint, runEnc, hEnc, runDec, hDec, print, printTime, ?_⟩
  intro mu N tau o hMu hN hTau
  let p : FEParameters := (mu, N, tau, o)
  have shape := positive p hMu hN hTau
  refine ⟨fun f j => ?_, fun pk x r => ?_, fun key ct => ?_⟩
  · have h := M.joint_eq spec p shape f j
    have hSetup := spec.joint p shape f j
    have hPrint := congrArg (Circuit.encCode circuitGateEncoding) (printed p shape f j)
    exact ⟨hSetup.trans (congrArg₂ Prod.mk (congrArg List.ofFn h.1.symm) h.2.symm), hPrint⟩
  · exact (spec.enc p shape pk x r).trans (congrArg List.ofFn (M.enc_eq spec p shape pk x r).symm)
  · exact (spec.dec p shape key ct).trans (congrArg List.ofFn (M.dec_eq spec p shape key ct).symm)

end PaddedMachineCircuits

/-- The zero-input realization's resource exponent is fixed before the shape. -/
theorem exists_emptyInputEfficiency (D : ZeroDecoder)
    (hD : ComputableInPolyTime (fun p : ℕ × ℕ => (D p.1 p.2).code) zeroDecoderParameters Boolean.encCode) :
    ∃ e, ∀ mu tau o, 0 < mu → 0 < tau → Nonempty (BoundedCircuit tau 0 o) →
      FEEfficient (emptyInputFEWith mu tau o (D tau o)) e := by
  let E := fun p : FEParameters => emptyInputFEWith p.1 p.2.2.1 p.2.2.2 (D p.2.2.1 p.2.2.2)
  let p := id' (encIn := feParameterEncoding)
  have hLen := codeLength_polyTime p.snd'.snd'.fst' (const 0) p.snd'.snd'.snd'
  have hDec := hD.comp p.snd'.snd'
  have hJoint : ComputableInPolyTime (fun p => (E p).joint.circuit.code) feParameterEncoding Boolean.encCode :=
    emptyInputJointCode_polyTime D
  have hComp : ComputableInPolyTime (fun p => (E p).comp.code) feParameterEncoding Boolean.encCode :=
    const (E (0, 0, 0, 0)).comp.code
  have h := feResourceCharge_polyTime (E := E) hLen (const 0) hLen (const 0) (const 0) hJoint hDec hComp
  obtain ⟨e, he⟩ := exists_feResourceExponent h
  exact ⟨e, fun mu tau o hMu hTau f =>
    efficient_of_resourceCharge (E (mu, 0, tau, o)) (he mu 0 tau o hMu hTau f)
      (emptyInputFEWith_comp D mu tau o)⟩

end Obfuscation.FE1

end
