module

public import Obfuscation.Lib.FE1.SelectorRepairCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List

/-!
Outside Lean: the cslib-frontier polynomial-time bit and natural operations (`bitsLow`,
`bitsToNat`, `bitsReplicate`, `bitsAppend`, `binary_xor'`, `binary_mod'`, `binary_two_pow`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives`
(`Internal.DecoderWords.undelimit_degree`), cslib's `Encoding.length_undelimit_le`,
`CslibFrontier.Foundations.Data.BitString.List` (`BitString.ofFn_ofList`),
and Mathlib's `ZMod.natCast_zmod_val` and `ZMod.val_natCast`.
This file checks the local circuits for the shifted selector digit, scalar mask expressions,
and serialization of the encoded group words in the selector payload.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

variable {F : def_pairing} {κ : ℕ}

/-- A scalar draw consumes one tape word, without any dependency on another operand. -/
theorem eval_groupScalarDraw (G : EncodedGroup F κ) {w : ℕ}
    (C : def_circuit (w + 0) (F.scalarLength κ))
    (hC : ∀ x : def_bits w, evalCircuit C (bitsAppend x Fin.elim0) =
      pairingNatWord (F.scalarLength κ) ((BitString.equivFin w x).val % G.order))
    (x : def_bits w) : evalCircuit C (bitsAppend x Fin.elim0) = scalarWord (G.draw x) := by
  rw [hC]
  simp [scalarWord, EncodedGroup.draw, modPDraw, ZMod.val_natCast]

/-- A binary scalar circuit applied to canonical operand words emits the canonical result. -/
theorem eval_groupScalarOp (op : ScalarArithmetic.Operation) (G : EncodedGroup F κ) (positive : 0 < G.order)
    (C : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ))
    (hC : ∀ x y : def_bits (F.scalarLength κ),
      evalCircuit C (bitsAppend x y) = pairingNatWord (F.scalarLength κ)
        (op.residue G.order (BitString.equivFin _ x).val (BitString.equivFin _ y).val))
    (x y : G.Scalar) :
    evalCircuit C (bitsAppend (scalarWord x) (scalarWord y)) = scalarWord (op.apply x y) := by
  let _ : NeZero G.order := ⟨Nat.ne_of_gt positive⟩
  rw [hC, ScalarArithmetic.val_pairingNatWord (x.val_lt.trans G.order_fits),
    ScalarArithmetic.val_pairingNatWord (y.val_lt.trans G.order_fits),
    op.residue_eq_val positive, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

namespace SelectorDigitCircuit

/-- The scalar width, digit width, modulus, and public guess. -/
abbrev Parameters := ℕ × ℕ × ℕ × ℕ

def parameterEncoding : Parameters ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encNat encNat))

def digitWidth (p : Parameters) : ℕ := p.2.1

def scalarWidth (p : Parameters) : ℕ := p.1

/-- The high share uses the digit in the high place. The other uses store the digit itself. -/
def digitValue (high : Bool) (e digit : ℕ) : ℕ :=
  if high then 2 ^ e * digit else digit

private def compute (high : Bool) (q : Parameters × List Bool) : List Bool :=
  BitString.lowBits (scalarWidth q.1)
    (digitValue high (digitWidth q.1) (q.1.2.2.2 ^^^ ofBits q.2) % q.1.2.2.1)

private theorem computable_compute (high : Bool) :
    ComputableInPolyTime (compute high) (encProd parameterEncoding encBits) encBits := by
  have hArg := fst parameterEncoding encBits
  have hWidth := fst' hArg
  have hDigit := fst' (snd' hArg)
  have hP := fst' (snd' (snd' hArg))
  have hGuess := snd' (snd' (snd' hArg))
  have hShifted := binary_xor' hGuess (bitsToNat.comp (snd parameterEncoding encBits))
  cases high
  · exact bitsLow hWidth (binary_mod' hShifted hP)
  · exact bitsLow hWidth (binary_mod' (binary_mul' (binary_two_pow.comp hDigit) hShifted) hP)

/-- A single local digit circuit uses the shift word as its dynamic input. It handles the
high-place scalar used in a high share and the unscaled scalar used in the other entries. -/
theorem exists_digitCircuit (high : Bool) :
    ∃ (C : ∀ q : Parameters, def_circuit (digitWidth q) (scalarWidth q)) (K E : ℕ),
      ComputableInPolyTime (fun q => (C q).code) parameterEncoding Boolean.encCode ∧
      (∀ q, circuitSize (C q) ≤ K * (digitWidth q + 2 * scalarWidth q + (parameterEncoding q).length + 1) ^ E) ∧
      ∀ {F : def_pairing} {κ r : ℕ} (G : EncodedGroup F κ) (guess shift : SelectorDigit r),
        evalCircuit (C (F.scalarLength κ, Bilinear.digitExponent r, G.order, guess.val))
          (pairingNatWord _ shift.val) =
          scalarWord (digitValue high (Bilinear.digitExponent r) (xorSelectorDigit guess shift).val : G.Scalar) := by
  have hDigit : ComputableInPolyTime digitWidth parameterEncoding encUnary := fst' (snd' id')
  have hScalar : ComputableInPolyTime scalarWidth parameterEncoding encUnary := fst' id'
  obtain ⟨C, K, E, hPrint, hSize, hEval⟩ := exists_widthCircuit hDigit hScalar (computable_compute high)
    (fun _ _ _ => BitString.length_lowBits _ _)
  refine ⟨C, K, E, hPrint, hSize, ?_⟩
  intro F' κ' r G guess shift
  have h := hEval (F'.scalarLength κ', Bilinear.digitExponent r, G.order, guess.val)
    (pairingNatWord (Bilinear.digitExponent r) shift.val)
  have hShift : ofBits (List.ofFn (pairingNatWord (Bilinear.digitExponent r) shift.val)) = shift.val := by
    rw [ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn,
      ScalarArithmetic.val_pairingNatWord shift.isLt]
  apply List.ofFn_injective
  simp only [compute, scalarWidth, digitWidth, hShift, BitString.lowBits_eq_ofFn] at h
  simp only [scalarWord, xorSelectorDigit, ZMod.val_natCast]
  exact h

end SelectorDigitCircuit

/-- A masked row exponent consumes a row scalar, a digit scalar and a mask scalar. -/
def selectorRowExponentCircuit {w : ℕ} (M A : def_circuit (w + w) w) : def_circuit ((w + w) + w) w :=
  A.comp (M.parallel (Circuit.id Boolean.signature w))

theorem eval_selectorRowExponentCircuit (G : EncodedGroup F κ) (op : ScalarArithmetic.Operation)
    (M A : def_circuit (F.scalarLength κ + F.scalarLength κ) (F.scalarLength κ))
    (hM : ∀ x y : G.Scalar, evalCircuit M (bitsAppend (scalarWord x) (scalarWord y)) = scalarWord (x * y))
    (hA : ∀ x y : G.Scalar, evalCircuit A (bitsAppend (scalarWord x) (scalarWord y)) = scalarWord (op.apply x y))
    (row digit mask : G.Scalar) :
    evalCircuit (selectorRowExponentCircuit M A) (bitsAppend (bitsAppend (scalarWord row) (scalarWord digit))
      (scalarWord mask)) = scalarWord (op.apply (row * digit) mask) := by
  simp only [selectorRowExponentCircuit, Circuit.eval_comp, Circuit.eval_parallel, Function.comp_def]
  simp only [Fin.append_left, Fin.append_right, Circuit.id, Circuit.eval_wiring, Function.comp_id,
    evalCircuit] at hM hA ⊢
  rw [hM, hA]

theorem gateCost_selectorRowExponentCircuit {w : ℕ} (M A : def_circuit (w + w) w) :
    circuitGateCost (selectorRowExponentCircuit M A) = circuitGateCost M + circuitGateCost A := by
  simp [selectorRowExponentCircuit, Circuit.parallel, Circuit.id]

theorem computable_selectorRowExponentCircuit {α : Type} {enc : α ↪ List Bool} {w : α → ℕ}
    {M A : ∀ a, def_circuit (w a + w a) (w a)} (hw : ComputableInPolyTime w enc encUnary)
    (hM : ComputableInPolyTime (fun a => (M a).code) enc Boolean.encCode)
    (hA : ComputableInPolyTime (fun a => (A a).code) enc Boolean.encCode) :
    ComputableInPolyTime (fun a => (selectorRowExponentCircuit (M a) (A a)).code) enc Boolean.encCode := by
  have hRow := unary_add' hw hw
  exact Circuit.computableInPolyTime_code_comp (unary_to_binary.comp (unary_add' hRow hw)) hA
    (computable_circuitParallel hRow hw hM (Circuit.computableInPolyTime_code_id hw))

/-- The written selector group field uses the already encoded group word. -/
private def serializeSelectorElement (p : ℕ × List Bool) : List Bool :=
  let raw := Encoding.undelimit p.2
  raw ++ true :: List.replicate (p.1 - raw.length) false

private theorem computable_serializeSelectorElement :
    ComputableInPolyTime serializeSelectorElement (encProd encUnary encBits) encBits := by
  have hRaw := Internal.DecoderWords.undelimit_degree.computableInPolyTime.comp (snd encUnary encBits)
  have hPad := (bitsReplicate false).comp (unary_sub' (fst encUnary encBits) (length_bits_comp hRaw))
  exact ComputableInPolyTime.bitsAppend hRaw (ComputableInPolyTime.bitsAppend (const [true]) hPad)

private theorem serializeSelectorElement_length (n : ℕ) (word : List Bool) (exactLength : word.length = n) :
    (serializeSelectorElement (n, word)).length = n + 1 := by
  have h := Encoding.length_undelimit_le word
  simp only [serializeSelectorElement, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- The same serialization circuit works for either group side and every public key. -/
theorem exists_selectorWriteElementCircuit :
    ∃ (C : ∀ n, def_circuit n (n + 1)) (K E : ℕ),
      ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode ∧
      (∀ n, circuitSize (C n) ≤ K * (4 * n + 3) ^ E) ∧
      ∀ (F : def_pairing) (κ : ℕ) (s : PairingSide) (word : def_bits (F.elementLength s κ)),
        evalCircuit (C (F.elementLength s κ)) word = selectorWriteEncodedElement F κ s word := by
  obtain ⟨C, K, E, hPrint, hSize, hEval⟩ := exists_widthCircuit (id' (encIn := encUnary))
    (unary_add' id' (const 1)) computable_serializeSelectorElement serializeSelectorElement_length
  refine ⟨C, K, E, hPrint, fun n => ?_, fun F κ s word => ?_⟩
  · have h := hSize n
    simp only [encUnary_apply, List.length_replicate] at h
    rw [show n + 2 * (n + 1) + n + 1 = 4 * n + 3 by omega] at h
    exact h
  · apply List.ofFn_injective
    rw [hEval, selectorWriteEncodedElement, selectorWriteField]
    exact (BitString.ofFn_ofList (serializeSelectorElement_length _ _ List.length_ofFn)).symm

end Obfuscation.FE1

end
