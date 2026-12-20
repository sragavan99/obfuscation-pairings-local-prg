module

public import Obfuscation.Lib.FE1.PaddedEncryptTape
public import Obfuscation.Lib.FE1.PublicWorkLevelGroup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
Outside Lean: Mathlib's `ZMod.val_intCast`, `ZMod.val_eq_zero` and
integer cast laws, and cslib-frontier's signed binary arithmetic,
`BitString.lowBits_eq_ofFn`, and `evalCircuitOutputs_code`.
Checks encoded group and scalar evaluation on arbitrary descriptions,
including descriptions whose encoded order is zero.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- Compute the exact output of `ZMod.val` on an integer representative. -/
def paddedScalarValue (p : ℕ) (a : ℤ) : ℕ :=
  if p = 0 then a.natAbs else (a % (p : ℤ)).toNat

theorem paddedScalarValue_eq (p : ℕ) (a : ℤ) : paddedScalarValue p a = (a : ZMod p).val := by
  by_cases hp : p = 0
  · subst p
    rfl
  · let : NeZero p := ⟨hp⟩
    rw [paddedScalarValue, ite_eq_right hp, ← ZMod.val_intCast, Int.toNat_natCast]

theorem computable_paddedScalarValue {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ} {a : α → ℤ} (hp : ComputableInPolyTime p enc encNat)
    (ha : ComputableInPolyTime a enc encIntBin) :
    ComputableInPolyTime (fun x => paddedScalarValue (p x) (a x)) enc encNat :=
  ite_decide (decide_eq' hp (const 0)) (intBin_natAbs.comp ha) (intBin_emodNat' ha hp)

theorem computable_pairingNatWord {α : Type} {enc : α ↪ List Bool}
    {width value : α → ℕ} (hw : ComputableInPolyTime width enc encUnary)
    (hv : ComputableInPolyTime value enc encNat) :
    ComputableInPolyTime (fun x => List.ofFn (pairingNatWord (width x) (value x))) enc encBits :=
  (bitsLow hw hv).of_enc_eq (fun _ => congrArg encBits (BitString.lowBits_eq_ofFn _ _).symm)

theorem computable_paddedTapeDraw {α : Type} {enc : α ↪ List Bool}
    {width offset : α → ℕ} {word : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary) (ho : ComputableInPolyTime offset enc encNat)
    (hword : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => ((BitString.equivFin _ (tapeWord (width x) (offset x) (word x))).val : ℤ))
      enc encIntBin := by
  have tape := PublicWorkNetwork.terminalReadWord_binary_polyTime hw ho hword
  refine (intBin_natCast.comp (bitsToNat.comp tape)).of_enc_eq (fun a => congrArg encIntBin ?_)
  simp only [Function.comp_apply, terminalReadWord, ofBits, ← BitString.lsbValue_eq_foldr_bit,
    BitString.lsbValue_ofFn]

namespace EncodedGroup

variable {α : Type} {enc : α ↪ List Bool} {F : def_pairing} {P : Theorem.PairingImplementation F}
  {κ : α → ℕ} {G : ∀ x, EncodedGroup F (κ x)}

/-- Read the true scalar value at an encoded description, for any integer representative. -/
theorem computable_paddedScalar {a : α → ℤ} (valid : P.Valid)
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hDesc : ComputableInPolyTime (fun x => List.ofFn (G x).description) enc encBits)
    (ha : ComputableInPolyTime a enc encIntBin) :
    ComputableInPolyTime (fun x => (a x : (G x).Scalar).val) enc encNat :=
  (computable_paddedScalarValue (computable_order valid hκ hDesc) ha).of_enc_eq
    (fun x => congrArg encNat (paddedScalarValue_eq (G x).order (a x)).symm)

theorem computable_paddedZero (valid : P.Valid) (s : PairingSide)
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hDesc : ComputableInPolyTime (fun x => List.ofFn (G x).description) enc encBits) :
    ComputableInPolyTime (fun x => List.ofFn ((G x).zero s)) enc encBits :=
  (Complexity.computableInPolyTime_evalCircuitOutputs ((computable_pairingOperations valid s).1.comp hκ)
    hDesc).of_enc_eq (fun _ => congrArg encBits (Complexity.evalCircuitOutputs_code _ _).symm)

theorem computable_paddedAdd (valid : P.Valid) (s : PairingSide)
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hDesc : ComputableInPolyTime (fun x => List.ofFn (G x).description) enc encBits)
    {a b : ∀ x, (G x).Word s}
    (ha : ComputableInPolyTime (fun x => List.ofFn (a x)) enc encBits)
    (hb : ComputableInPolyTime (fun x => List.ofFn (b x)) enc encBits) :
    ComputableInPolyTime (fun x => List.ofFn ((G x).add s (a x) (b x))) enc encBits := by
  have code := (computable_pairingOperations valid s).2.2.1.comp hκ
  refine (Complexity.computableInPolyTime_evalCircuitOutputs code
    (ComputableInPolyTime.bitsAppend hDesc (ComputableInPolyTime.bitsAppend ha hb))).of_enc_eq ?_
  intro x
  apply congrArg encBits
  unfold EncodedGroup.add
  rw [← Complexity.evalCircuitOutputs_code]
  simp only [Function.comp_apply, Obfuscation.bitsAppend, List.ofFn_fin_append]

theorem computable_paddedSmul (valid : P.Valid) (s : PairingSide)
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hDesc : ComputableInPolyTime (fun x => List.ofFn (G x).description) enc encBits)
    {a : α → ℤ} {b : ∀ x, (G x).Word s}
    (ha : ComputableInPolyTime a enc encIntBin)
    (hb : ComputableInPolyTime (fun x => List.ofFn (b x)) enc encBits) :
    ComputableInPolyTime (fun x => List.ofFn ((G x).smul s (a x : (G x).Scalar) (b x))) enc encBits := by
  have code := (computable_pairingOperations valid s).2.2.2.2.comp hκ
  have width := (computable_pairingWidths valid).2.1.comp hκ
  have scalar := computable_pairingNatWord width (computable_paddedScalar valid hκ hDesc ha)
  refine (Complexity.computableInPolyTime_evalCircuitOutputs code
    (ComputableInPolyTime.bitsAppend hDesc (ComputableInPolyTime.bitsAppend scalar hb))).of_enc_eq ?_
  intro x
  apply congrArg encBits
  unfold EncodedGroup.smul
  rw [← Complexity.evalCircuitOutputs_code]
  simp only [Function.comp_apply, Obfuscation.bitsAppend, List.ofFn_fin_append]

theorem computable_paddedBracket (valid : P.Valid) (s : PairingSide)
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hDesc : ComputableInPolyTime (fun x => List.ofFn (G x).description) enc encBits)
    {a : α → ℤ} (ha : ComputableInPolyTime a enc encIntBin) :
    ComputableInPolyTime (fun x => List.ofFn ((G x).bracket s (a x : (G x).Scalar))) enc encBits := by
  have hGen : ComputableInPolyTime (fun x => List.ofFn ((G x).generator s)) enc encBits :=
    (Complexity.computableInPolyTime_evalCircuitOutputs ((computable_pairingOperations valid s).2.1.comp hκ)
      hDesc).of_enc_eq (fun _ => congrArg encBits (Complexity.evalCircuitOutputs_code _ _).symm)
  exact computable_paddedSmul valid s hκ hDesc ha hGen

end EncodedGroup

end Obfuscation.FE1

end
