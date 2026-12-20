module

public import Obfuscation.Defs.FE1.EncodedGroup
public import Obfuscation.Lib.CircuitSize
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant
public import Obfuscation.Defs.Theorem.PairingImplementation
import Obfuscation.Lib.CompilerProof.UniformCircuitCode
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.WordConstant.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Boolean.WordConstant.PolyTime`
(`wordConstCode_eq_bits`, `computableInPolyTime_wordConstCode`),
`CslibFrontier.Computability.Circuit.Encoding.Combinators`
(`computableInPolyTime_code_id`, `computableInPolyTime_code_append`,
`computableInPolyTime_code_comp`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder`
(`Decoder.list`, `Decoder.bits`, `Decoder.unary`, `Decoder.decode_enc`),
`CslibFrontier.Computability.Circuit.Boolean.EvaluationTime`
(`computableInPolyTime_evalCircuitOutputs`, `evalCircuitOutputs_code`), and
`CslibFrontier.Foundations.Data.BitString.Binary` (`testBit_equivFin`, `lsbValue_ofFn`).
This file checks the circuit operations with the public group description wired in,
including their Boolean semantics, constant gate overhead and uniform code generation.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-- Feed constant prefix bits to a circuit and keep its remaining input ports. -/
def fixCircuitPrefix {d n o : ℕ} (front : def_bits d) (C : def_circuit (d + n) o) :
    def_circuit n o :=
  C.comp ((Boolean.wordConstCircuit n front).append (Circuit.id Boolean.signature n))

/-- Feed constant suffix bits to a circuit and keep its preceding input ports. -/
def fixCircuitSuffix {d n o : ℕ} (suffix : def_bits d) (C : def_circuit (n + d) o) :
    def_circuit n o :=
  C.comp ((Circuit.id Boolean.signature n).append (Boolean.wordConstCircuit n suffix))

@[simp] theorem eval_fixCircuitPrefix {d n o : ℕ} (front : def_bits d) (C : def_circuit (d + n) o)
    (x : def_bits n) : evalCircuit (fixCircuitPrefix front C) x = evalCircuit C (bitsAppend front x) := by
  simp [fixCircuitPrefix, Circuit.eval_comp, Circuit.eval_append, Circuit.id]

@[simp] theorem eval_fixCircuitSuffix {d n o : ℕ} (suffix : def_bits d) (C : def_circuit (n + d) o)
    (x : def_bits n) : evalCircuit (fixCircuitSuffix suffix C) x = evalCircuit C (bitsAppend x suffix) := by
  simp [fixCircuitSuffix, Circuit.eval_comp, Circuit.eval_append, Circuit.id]

@[simp] theorem circuitGateCost_wordConst {d : ℕ} (n : ℕ) (word : def_bits d) :
    circuitGateCost (Boolean.wordConstCircuit n word) = 2 := rfl

@[simp] theorem circuitGateCost_fixCircuitPrefix {d n o : ℕ} (front : def_bits d)
    (C : def_circuit (d + n) o) : circuitGateCost (fixCircuitPrefix front C) = circuitGateCost C + 2 := by
  simp [fixCircuitPrefix, Circuit.id, Nat.add_comm]

@[simp] theorem circuitGateCost_fixCircuitSuffix {d n o : ℕ} (suffix : def_bits d)
    (C : def_circuit (n + d) o) : circuitGateCost (fixCircuitSuffix suffix C) = circuitGateCost C + 2 := by
  simp [fixCircuitSuffix, Circuit.id, Nat.add_comm]

theorem circuitSize_fixCircuitPrefix_le {d n o : ℕ} (front : def_bits d) (C : def_circuit (d + n) o) :
    circuitSize (fixCircuitPrefix front C) ≤ circuitSize C + 2 := by
  simp only [circuitSize_eq_ports_add_gateCost, circuitGateCost_fixCircuitPrefix]
  omega

theorem circuitSize_fixCircuitSuffix_le {d n o : ℕ} (suffix : def_bits d) (C : def_circuit (n + d) o) :
    circuitSize (fixCircuitSuffix suffix C) ≤ circuitSize C + 2 := by
  simp only [circuitSize_eq_ports_add_gateCost, circuitGateCost_fixCircuitSuffix]
  omega

private theorem computable_wordConst {α : Type} {enc : α ↪ List Bool} {d n : α → ℕ}
    {word : ∀ a, def_bits (d a)} (hd : ComputableInPolyTime d enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hWord : ComputableInPolyTime (fun a => List.ofFn (word a)) enc encBits) :
    ComputableInPolyTime (fun a => (Boolean.wordConstCircuit (n a) (word a)).code) enc Boolean.encCode := by
  refine (Boolean.computableInPolyTime_wordConstCode (unary_to_binary.comp hn) hd
    (bitsToNat.comp hWord)).of_enc_eq ?_
  intro a
  apply congrArg Boolean.encCode
  rw [Boolean.wordConstCode_eq_bits]
  apply congrArg (fun bits : def_bits (d a) => (Boolean.wordConstCircuit (n a) bits).code)
  funext j
  simp only [Function.comp_apply]
  rw [ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn]
  exact (BitString.testBit_equivFin (word a) j).symm

/-- The specialized prefix circuit prints from unary widths, the original code and the bit list. -/
theorem computable_fixCircuitPrefix {α : Type} {enc : α ↪ List Bool} {d n o : α → ℕ}
    {front : ∀ a, def_bits (d a)} {C : ∀ a, def_circuit (d a + n a) (o a)}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hPrefix : ComputableInPolyTime (fun a => List.ofFn (front a)) enc encBits)
    (hC : ComputableInPolyTime (fun a => (C a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (fixCircuitPrefix (front a) (C a)).code) enc Boolean.encCode := by
  have hArity := unary_to_binary.comp hn
  exact Circuit.computableInPolyTime_code_comp hArity hC
    (Circuit.computableInPolyTime_code_append hArity (computable_wordConst hd hn hPrefix)
      (Circuit.computableInPolyTime_code_id hn))

/-- The specialized suffix circuit prints from unary widths, the original code and the bit list. -/
theorem computable_fixCircuitSuffix {α : Type} {enc : α ↪ List Bool} {d n o : α → ℕ}
    {suffix : ∀ a, def_bits (d a)} {C : ∀ a, def_circuit (n a + d a) (o a)}
    (hd : ComputableInPolyTime d enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hSuffix : ComputableInPolyTime (fun a => List.ofFn (suffix a)) enc encBits)
    (hC : ComputableInPolyTime (fun a => (C a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (fixCircuitSuffix (suffix a) (C a)).code) enc Boolean.encCode := by
  have hArity := unary_to_binary.comp hn
  exact Circuit.computableInPolyTime_code_comp hArity hC
    (Circuit.computableInPolyTime_code_append hArity (Circuit.computableInPolyTime_code_id hn)
      (computable_wordConst hd hn hSuffix))

private def pairingWordFields {F : def_pairing} (P : Theorem.PairingImplementation F) (κ : ℕ) :
    List (List Bool) := (Decoder.list Decoder.bits).decode (P.circuitWords κ)

private theorem computable_pairingField {F : def_pairing} {P : Theorem.PairingImplementation F}
    (valid : P.Valid) (i : ℕ) :
    ComputableInPolyTime (fun κ => (pairingWordFields P κ).getD i []) encUnary encBits :=
  listGetDWithInput ((Decoder.list Decoder.bits).computableInPolyTime.comp valid.2.2.2.2.2.2.2)
    (const i) []

/-- The implementation's unary parameter printer supplies the three field widths. -/
theorem computable_pairingWidths {F : def_pairing} {P : Theorem.PairingImplementation F}
    (valid : P.Valid) :
    ComputableInPolyTime F.descriptionLength encUnary encUnary ∧
    ComputableInPolyTime F.scalarLength encUnary encUnary ∧
    ∀ s, ComputableInPolyTime (F.elementLength s) encUnary encUnary := by
  let dims κ := (Decoder.list Decoder.unary).decode ((pairingWordFields P κ).getD 0 [])
  have hd : ComputableInPolyTime dims encUnary (encList encUnary) :=
    (Decoder.list Decoder.unary).computableInPolyTime.comp (computable_pairingField valid 0)
  have extract (i : ℕ) := listGetDWithInput hd (const i) 0
  have eq (κ : ℕ) : dims κ = [F.descriptionLength κ, F.scalarLength κ,
      F.elementLength .one κ, F.elementLength .two κ, F.elementLength .target κ] := by
    simp only [dims, pairingWordFields, Theorem.PairingImplementation.circuitWords, Decoder.decode_enc,
      List.cons_append, List.getD_cons_zero]
  refine ⟨(extract 0).of_enc_eq fun κ => ?_, (extract 1).of_enc_eq fun κ => ?_, fun s => ?_⟩
  · rw [eq]
    rfl
  · rw [eq]
    rfl
  · cases s with
    | one => exact (extract 2).of_enc_eq (fun κ => by rw [eq]; rfl)
    | two => exact (extract 3).of_enc_eq (fun κ => by rw [eq]; rfl)
    | target => exact (extract 4).of_enc_eq (fun κ => by rw [eq]; rfl)

private theorem computable_pairingCode {F : def_pairing} {P : Theorem.PairingImplementation F}
    (valid : P.Valid) (i : ℕ) :
    ComputableInPolyTime (fun κ => Compiler.projectCodeDecoder.decode ((pairingWordFields P κ).getD i []))
      encUnary Boolean.encCode :=
  Compiler.computable_projectCodeDecoder.comp (computable_pairingField valid i)

/-- The implementation's printer uniformly supplies the order and pairing circuits. -/
theorem computable_pairingOrderAndPair {F : def_pairing} {P : Theorem.PairingImplementation F}
    (valid : P.Valid) :
    ComputableInPolyTime (fun κ => (F.orderCircuit κ).code) encUnary Boolean.encCode ∧
      ComputableInPolyTime (fun κ => (F.pairCircuit κ).code) encUnary Boolean.encCode := by
  constructor
  · apply (computable_pairingCode valid 2).of_enc_eq
    intro κ
    simp only [pairingWordFields, Theorem.PairingImplementation.circuitWords, Decoder.decode_enc]
    change Boolean.encCode _ = Boolean.encCode (Compiler.projectCodeDecoder.decode (Circuit.encCode circuitGateEncoding _))
    rw [Decoder.decode_enc]
  · apply (computable_pairingCode valid 3).of_enc_eq
    intro κ
    simp only [pairingWordFields, Theorem.PairingImplementation.circuitWords, Decoder.decode_enc]
    change Boolean.encCode _ = Boolean.encCode (Compiler.projectCodeDecoder.decode (Circuit.encCode circuitGateEncoding _))
    rw [Decoder.decode_enc]

/-- The implementation's printer supplies each of its five circuit codes on any fixed side. -/
theorem computable_pairingOperations {F : def_pairing} {P : Theorem.PairingImplementation F}
    (valid : P.Valid) (s : PairingSide) :
    ComputableInPolyTime (fun κ => (F.operations κ s).zero.code) encUnary Boolean.encCode ∧
    ComputableInPolyTime (fun κ => (F.operations κ s).generator.code) encUnary Boolean.encCode ∧
    ComputableInPolyTime (fun κ => (F.operations κ s).add.code) encUnary Boolean.encCode ∧
    ComputableInPolyTime (fun κ => (F.operations κ s).neg.code) encUnary Boolean.encCode ∧
    ComputableInPolyTime (fun κ => (F.operations κ s).smul.code) encUnary Boolean.encCode := by
  let offset := match s with
    | .one => 4
    | .two => 9
    | .target => 14
  refine ⟨(computable_pairingCode valid offset).of_enc_eq (fun κ => ?_),
    (computable_pairingCode valid (offset + 1)).of_enc_eq (fun κ => ?_),
    (computable_pairingCode valid (offset + 2)).of_enc_eq (fun κ => ?_),
    (computable_pairingCode valid (offset + 3)).of_enc_eq (fun κ => ?_),
    (computable_pairingCode valid (offset + 4)).of_enc_eq (fun κ => ?_)⟩ <;>
    cases s <;> simp only [offset, pairingWordFields, Theorem.PairingImplementation.circuitWords,
      Decoder.decode_enc, Theorem.operationWords] <;>
    change Boolean.encCode _ = Boolean.encCode (Compiler.projectCodeDecoder.decode (Circuit.encCode circuitGateEncoding _)) <;>
    rw [Decoder.decode_enc]

namespace EncodedGroup

variable {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ)

def addCircuit (s : PairingSide) :
    def_circuit (F.elementLength s κ + F.elementLength s κ) (F.elementLength s κ) :=
  fixCircuitPrefix G.description (F.operations κ s).add

def negCircuit (s : PairingSide) : def_circuit (F.elementLength s κ) (F.elementLength s κ) :=
  fixCircuitPrefix G.description (F.operations κ s).neg

def smulCircuit (s : PairingSide) :
    def_circuit (F.scalarLength κ + F.elementLength s κ) (F.elementLength s κ) :=
  fixCircuitPrefix G.description (F.operations κ s).smul

def bracketCircuit (s : PairingSide) : def_circuit (F.scalarLength κ) (F.elementLength s κ) :=
  fixCircuitSuffix (G.generator s) (G.smulCircuit s)

def pairCircuit :
    def_circuit (F.elementLength .one κ + F.elementLength .two κ) (F.elementLength .target κ) :=
  fixCircuitPrefix G.description (F.pairCircuit κ)

@[simp] theorem eval_addCircuit (s : PairingSide) (x y : G.Word s) :
    evalCircuit (G.addCircuit s) (bitsAppend x y) = G.add s x y := by simp [addCircuit, EncodedGroup.add]

@[simp] theorem eval_negCircuit (s : PairingSide) (x : G.Word s) :
    evalCircuit (G.negCircuit s) x = G.neg s x := by simp [negCircuit, EncodedGroup.neg]

@[simp] theorem eval_smulCircuit (s : PairingSide) (a : G.Scalar) (x : G.Word s) :
    evalCircuit (G.smulCircuit s) (bitsAppend (pairingNatWord _ a.val) x) = G.smul s a x := by
  simp [smulCircuit, EncodedGroup.smul]

@[simp] theorem eval_bracketCircuit (s : PairingSide) (a : G.Scalar) :
    evalCircuit (G.bracketCircuit s) (pairingNatWord _ a.val) = G.bracket s a := by
  simp [bracketCircuit, EncodedGroup.bracket]

@[simp] theorem eval_pairCircuit (x : G.Word .one) (y : G.Word .two) :
    evalCircuit G.pairCircuit (bitsAppend x y) = G.pair x y := by simp [pairCircuit, EncodedGroup.pair]

theorem circuitSize_addCircuit_le (s : PairingSide) :
    circuitSize (G.addCircuit s) ≤ F.gateBound κ + 2 :=
  (circuitSize_fixCircuitPrefix_le _ _).trans (Nat.add_le_add_right (F.operations κ s).addSize 2)

theorem circuitSize_negCircuit_le (s : PairingSide) :
    circuitSize (G.negCircuit s) ≤ F.gateBound κ + 2 :=
  (circuitSize_fixCircuitPrefix_le _ _).trans (Nat.add_le_add_right (F.operations κ s).negSize 2)

theorem circuitSize_smulCircuit_le (s : PairingSide) :
    circuitSize (G.smulCircuit s) ≤ F.gateBound κ + 2 :=
  (circuitSize_fixCircuitPrefix_le _ _).trans (Nat.add_le_add_right (F.operations κ s).smulSize 2)

theorem circuitSize_bracketCircuit_le (s : PairingSide) :
    circuitSize (G.bracketCircuit s) ≤ F.gateBound κ + 4 := by
  exact (circuitSize_fixCircuitSuffix_le _ _).trans (Nat.add_le_add_right (G.circuitSize_smulCircuit_le s) 2)

theorem circuitSize_pairCircuit_le : circuitSize G.pairCircuit ≤ F.gateBound κ + 2 :=
  (circuitSize_fixCircuitPrefix_le _ _).trans (Nat.add_le_add_right (F.pairSize κ) 2)

/-- A description word and the pairing printer suffice to compute the modulus in binary. -/
theorem computable_order {α : Type} {enc : α ↪ List Bool} {F : def_pairing}
    {P : Theorem.PairingImplementation F} {κ : α → ℕ} {group : ∀ a, EncodedGroup F (κ a)}
    (valid : P.Valid) (hκ : ComputableInPolyTime κ enc encUnary)
    (hDescription : ComputableInPolyTime (fun a => List.ofFn (group a).description) enc encBits) :
    ComputableInPolyTime (fun a => (group a).order) enc encNat := by
  have code := (computable_pairingOrderAndPair valid).1.comp hκ
  refine (bitsToNat.comp (Complexity.computableInPolyTime_evalCircuitOutputs code hDescription)).of_enc_eq ?_
  intro a
  apply congrArg encNat
  simp only [EncodedGroup.order, Function.comp_apply, Complexity.evalCircuitOutputs_code]
  rw [ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn]

/-- Specialize the group circuit codes uniformly in the index and supplied description word. -/
theorem computable_specializedCodes {α : Type} {enc : α ↪ List Bool} {F : def_pairing}
    {P : Theorem.PairingImplementation F} {κ : α → ℕ} {group : ∀ a, EncodedGroup F (κ a)}
    (valid : P.Valid) (s : PairingSide) (hκ : ComputableInPolyTime κ enc encUnary)
    (hDescription : ComputableInPolyTime (fun a => List.ofFn (group a).description) enc encBits) :
    ComputableInPolyTime (fun a => ((group a).addCircuit s).code) enc Boolean.encCode ∧
      ComputableInPolyTime (fun a => ((group a).smulCircuit s).code) enc Boolean.encCode ∧
      ComputableInPolyTime (fun a => ((group a).bracketCircuit s).code) enc Boolean.encCode := by
  obtain ⟨hD, hScalar, hElement⟩ := computable_pairingWidths valid
  obtain ⟨_, hGenerator, hAdd, _, hSmul⟩ := computable_pairingOperations valid s
  have hD' := hD.comp hκ
  have hS := hScalar.comp hκ
  have hE := (hElement s).comp hκ
  have hAdd' : ComputableInPolyTime (fun a => ((group a).addCircuit s).code) enc Boolean.encCode :=
    computable_fixCircuitPrefix hD' (unary_add' hE hE) hDescription (hAdd.comp hκ)
  have hSmul' : ComputableInPolyTime (fun a => ((group a).smulCircuit s).code) enc Boolean.encCode :=
    computable_fixCircuitPrefix hD' (unary_add' hS hE) hDescription (hSmul.comp hκ)
  have hGen' : ComputableInPolyTime (fun a => List.ofFn ((group a).generator s)) enc encBits :=
    (Complexity.computableInPolyTime_evalCircuitOutputs (hGenerator.comp hκ) hDescription).of_enc_eq
      (fun a => congrArg encBits (Complexity.evalCircuitOutputs_code _ _).symm)
  exact ⟨hAdd', hSmul', computable_fixCircuitSuffix hE hS hGen' hSmul'⟩

end EncodedGroup

end Obfuscation.FE1

end
