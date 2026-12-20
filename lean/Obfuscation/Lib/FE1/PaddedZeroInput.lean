module

public import Obfuscation.Lib.FE1.PaddedCircuitUniform
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import Obfuscation.Lib.CompilerTapeEvaluation

/-!
Checks a uniform circuit realization for evaluating the function code at
the compiler-only zero-input shape. The same realization has the frozen
zero-input setup, encryption and public compiler interfaces.
Outside Lean: cslib-frontier's Boolean circuit evaluation machine and
`evalCircuitOutputs_code`, the uniform circuit compiler and the polynomial
composition rules for products and unary arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Compiler

abbrev ZeroDecoder := ∀ tau o, def_circuit (codeLength tau 0 o) o

abbrev zeroDecoderParameters : (ℕ × ℕ) ↪ List Bool := encProd encUnary encUnary

theorem exists_uniformZeroDecoder :
    ∃ decoder : ZeroDecoder,
      ComputableInPolyTime (fun p : ℕ × ℕ => (decoder p.1 p.2).code) zeroDecoderParameters Boolean.encCode ∧
      ∀ tau o (f : BoundedCircuit tau 0 o), evalCircuit (decoder tau o) (def_code f) = evalCircuit f.val Fin.elim0 := by
  let a := fst encUnary encUnary
  let b := snd encUnary encUnary
  let word := snd zeroDecoderParameters encBits
  have run := computableInPolyTime_evalCircuitOutputs (computable_decodePadded.comp word) (const [])
  obtain ⟨C, Cprint, hEval⟩ := exists_paddedWordCircuit (codeLength_polyTime a (const 0) b) b run
  refine ⟨fun tau o => C (tau, o), Cprint, fun tau o f => ?_⟩
  have h := hEval (tau, o) (def_code f)
  change evalCircuit (C (tau, o)) (def_code f) =
    BitString.ofList o (evalCircuitOutputs (decodePadded (List.ofFn (def_code f))) []) at h
  have empty : List.ofFn (Fin.elim0 : def_bits 0) = [] := List.ofFn_zero
  rw [decodePadded_code, ← empty, evalCircuitOutputs_code, BitString.ofList_ofFn] at h
  exact h

theorem emptyInputFEWith_correct (D : ZeroDecoder)
    (hD : ∀ tau o (f : BoundedCircuit tau 0 o), evalCircuit (D tau o) (def_code f) = evalCircuit f.val Fin.elim0)
    (mu tau o : ℕ) : FECorrect (emptyInputFEWith mu tau o (D tau o)) := by
  intro f x j r
  have key : (FEJoint (emptyInputFEWith mu tau o (D tau o)) f j).2 = def_code f := by
    funext i
    change Fin (codeLength tau 0 o) at i
    change def_bits 0 at j
    change bitsAppend (def_code f) j ((Fin.cast (Nat.zero_add _)) (Fin.natAdd 0 i)) = _
    have index : Fin.cast (Nat.zero_add _) (Fin.natAdd 0 i) = Fin.castAdd 0 i :=
      Fin.ext (by simp)
    rw [index]
    exact Fin.append_left _ _ i
  have ct : FEEnc (emptyInputFEWith mu tau o (D tau o))
      (FEJoint (emptyInputFEWith mu tau o (D tau o)) f j).1 x r = x :=
    funext fun i => i.elim0
  dsimp only
  rw [ct, key]
  change evalCircuit (D tau o) (bitsAppend (n := codeLength tau 0 o) (m := 0) (def_code f) x) = _
  have empty : bitsAppend (n := codeLength tau 0 o) (m := 0) (def_code f) x = def_code f := by
    funext i
    have castEq : i = Fin.castAdd 0 i := Fin.ext rfl
    exact (congrArg (bitsAppend (def_code f) x) castEq).trans (Fin.append_left _ _ i)
  rw [empty, hD]
  rw [show x = (Fin.elim0 : def_bits 0) from Subsingleton.elim _ _]

theorem emptyInputFEWith_succinct (D : ZeroDecoder) (mu tau o A : ℕ)
    {delta : ℝ} (positive : 0 < delta) (leOne : delta ≤ 1) :
    FESuccinct (emptyInputFEWith mu tau o (D tau o)) A delta := by
  have nonneg : 0 ≤ FEBudget mu 0 tau A delta := by unfold FEBudget; positivity
  have hZero : ((0 : ℕ) : ℝ) ≤ FEBudget mu 0 tau A delta := by simpa using nonneg
  refine ⟨positive, leOne, hZero, hZero, hZero, fun f j => ⟨hZero, fun x r => ?_⟩⟩
  funext i
  exact i.elim0

theorem emptyInputFEWith_comp (D : ZeroDecoder) (mu tau o : ℕ)
    (f : BoundedCircuit tau 0 o) (j : def_bits 0) :
    let E := emptyInputFEWith mu tau o (D tau o)
    let pk := (FEJoint E f j).1
    ∃ h : circuitSize (E.compileEnc pk) ≤ E.encSizeCap, evalCircuit E.comp pk = def_code ⟨E.compileEnc pk, h⟩ := by
  intro E pk
  refine ⟨show circuitSize emptyInputCircuit ≤ 0 from by decide, ?_⟩
  change evalCircuit (Compiler.literal _) pk = _
  exact eval_literal _ _

theorem emptyInputJointCode_polyTime (D : ZeroDecoder) :
    ComputableInPolyTime (fun p : FEParameters =>
      (emptyInputFEWith p.1 p.2.2.1 p.2.2.2 (D p.2.2.1 p.2.2.2)).joint.circuit.code)
      feParameterEncoding Boolean.encCode := by
  let pars := id' (encIn := feParameterEncoding)
  have hN := codeLength_polyTime pars.snd'.snd'.fst' (const 0) pars.snd'.snd'.snd'
  refine (computable_wiresCode (const 0) hN).of_enc_eq ?_
  intro p
  apply congrArg Boolean.encCode
  change (Circuit.wiring Boolean.signature (Fin.cast (Nat.zero_add (codeLength p.2.2.1 0 p.2.2.2)))).code =
      wiresCode 0 (codeLength p.2.2.1 0 p.2.2.2)
  unfold wiresCode
  simpa only [Nat.zero_add] using
    (@Circuit.code_wiring_eq_map Boolean.signature (codeLength p.2.2.1 0 p.2.2.2)
      (0 + codeLength p.2.2.1 0 p.2.2.2) (Fin.cast (Nat.zero_add _)) (fun j => 0 + j) (fun _ => by simp))

/-- Uniform descriptions for the zero-input branch. -/
theorem emptyInputDescriptions_polyTime (D : ZeroDecoder)
    (hD : ComputableInPolyTime (fun p : ℕ × ℕ => (D p.1 p.2).code) zeroDecoderParameters Boolean.encCode) :
    ComputableInPolyTime (fun p : FEParameters =>
      FECircuitDescriptions (emptyInputFEWith p.1 p.2.2.1 p.2.2.2 (D p.2.2.1 p.2.2.2)))
      feParameterEncoding encBits := by
  let pars := id' (encIn := feParameterEncoding)
  have hN := codeLength_polyTime pars.snd'.snd'.fst' (const 0) pars.snd'.snd'.snd'
  let family := fun (p : FEParameters) => emptyInputFEWith p.1 p.2.2.1 p.2.2.2 (D p.2.2.1 p.2.2.2)
  have hJoint := emptyInputJointCode_polyTime D
  have hComp : ComputableInPolyTime (fun p => (family p).comp.code)
      feParameterEncoding Boolean.encCode := const (family (0, 0, 0, 0)).comp.code
  have hDec := hD.comp pars.snd'.snd'
  let numbers := const (encIn := feParameterEncoding) (encOut := encNat) 0
  have widths := cons' numbers (cons' (unary_to_binary.comp hN)
    (cons' numbers (cons' numbers (cons' numbers (cons' numbers (const []))))))
  let serial := Compiler.computable_projectCodeWord
  have words := cons' (serial.comp hJoint) (cons' (serial.comp hDec) (cons' (serial.comp hComp) (const [])))
  have serialize {α : Type} {enc : α ↪ List Bool} {f : FEParameters → α}
      (h : ComputableInPolyTime f feParameterEncoding enc) :
      ComputableInPolyTime (fun p => enc (f p)) feParameterEncoding encBits :=
    h.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bitsAppend (serialize widths) (serialize words)).of_enc_eq fun _ => rfl

end Obfuscation.FE1

end
