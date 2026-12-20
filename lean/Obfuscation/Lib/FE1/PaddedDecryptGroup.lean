module

public import Obfuscation.Lib.FE1.PairingCircuitSpecialization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
Outside Lean: cslib-frontier's `computableInPolyTime_evalCircuitOutputs`,
`evalCircuitOutputs_code`, `bitsLow`, `bitsToNat`, `intBin_emodNat'`,
and Mathlib's `ZMod.val_intCast` and `ZMod.val_natCast`.
Checks the uniform evaluation of the encoded pairing operations on runtime
words, including zero-order and arbitrary-description cases.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

abbrev PaddedDecryptGroup := ℕ × List Bool
abbrev PaddedDecryptGroupEncoding := encProd encUnary encBits

abbrev PaddedDecryptUnary := PaddedDecryptGroup × List Bool
abbrev PaddedDecryptUnaryEncoding := encProd PaddedDecryptGroupEncoding encBits

abbrev PaddedDecryptBinary := PaddedDecryptGroup × List Bool × List Bool
abbrev PaddedDecryptBinaryEncoding := encProd PaddedDecryptGroupEncoding (encProd encBits encBits)

abbrev PaddedDecryptScalar := PaddedDecryptGroup × ℤ × List Bool
abbrev PaddedDecryptScalarEncoding := encProd PaddedDecryptGroupEncoding (encProd encIntBin encBits)

namespace EncodedGroup

variable {F : def_pairing} {κ : ℕ}

def paddedDecryptGroup (G : EncodedGroup F κ) : PaddedDecryptGroup :=
  (κ, List.ofFn G.description)

end EncodedGroup

variable {F : def_pairing} {P : Theorem.PairingImplementation F}

def paddedDecryptApply (code : ℕ → Complexity.CircuitCode)
    (group : PaddedDecryptGroup) (args : List Bool) : List Bool :=
  Complexity.evalCircuitOutputs (code group.1) (group.2 ++ args)

private theorem paddedDecryptApply_polyTime {α : Type} {input : α ↪ List Bool}
    {code : ℕ → Complexity.CircuitCode} {group : α → PaddedDecryptGroup} {args : α → List Bool}
    (hCode : ComputableInPolyTime code encUnary Boolean.encCode)
    (hGroup : ComputableInPolyTime group input PaddedDecryptGroupEncoding)
    (hArgs : ComputableInPolyTime args input encBits) :
    ComputableInPolyTime (fun a => paddedDecryptApply code (group a) (args a)) input encBits :=
  Complexity.computableInPolyTime_evalCircuitOutputs (hCode.comp hGroup.fst') (ComputableInPolyTime.bitsAppend hGroup.snd' hArgs)

/-- Apply the order circuit to an arbitrary description word. -/
def paddedDecryptOrder (F : def_pairing) (group : PaddedDecryptGroup) : ℕ :=
  ofBits (Complexity.evalCircuitOutputs (F.orderCircuit group.1).code group.2)

theorem paddedDecryptOrder_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptOrder F) PaddedDecryptGroupEncoding encNat := by
  let h := id' (encIn := PaddedDecryptGroupEncoding)
  exact bitsToNat.comp (Complexity.computableInPolyTime_evalCircuitOutputs
    ((computable_pairingOrderAndPair valid).1.comp h.fst') h.snd')

theorem paddedDecryptOrder_eq {κ : ℕ} (G : EncodedGroup F κ) :
    paddedDecryptOrder F G.paddedDecryptGroup = G.order := by
  unfold paddedDecryptOrder EncodedGroup.paddedDecryptGroup EncodedGroup.order
  dsimp only
  rw [Complexity.evalCircuitOutputs_code, ofBits, ← BitString.lsbValue_eq_foldr_bit,
    BitString.lsbValue_ofFn]

/-- Keep the native `ZMod 0` convention even when parsing an arbitrary key word. -/
def paddedDecryptResidue (z : ℤ) (order : ℕ) : ℕ :=
  if order = 0 then z.natAbs else (z % (order : ℤ)).toNat

theorem paddedDecryptResidue_polyTime {α : Type} {input : α ↪ List Bool} {z : α → ℤ} {order : α → ℕ}
    (hz : ComputableInPolyTime z input encIntBin) (hp : ComputableInPolyTime order input encNat) :
    ComputableInPolyTime (fun a => paddedDecryptResidue (z a) (order a)) input encNat := by
  exact ((decide_eq' hp (const 0)).ite' (intBin_natAbs.comp hz) (intBin_emodNat' hz hp)).of_enc_eq
    (fun a => by simp only [paddedDecryptResidue, decide_eq_true_eq, Function.comp_apply])

theorem paddedDecryptResidue_eq (z : ℤ) (p : ℕ) : paddedDecryptResidue z p = (z : ZMod p).val := by
  cases p with
  | zero => rfl
  | succ p =>
    have inst : NeZero (p + 1) := ⟨Nat.succ_ne_zero p⟩
    rw [paddedDecryptResidue, ite_eq_right (Nat.succ_ne_zero p)]
    exact (congrArg Int.toNat (ZMod.val_intCast (n := p + 1) z)).symm

def paddedDecryptZero (F : def_pairing) (s : PairingSide) (group : PaddedDecryptGroup) : List Bool :=
  Complexity.evalCircuitOutputs (F.operations group.1 s).zero.code group.2

def paddedDecryptGenerator (F : def_pairing) (s : PairingSide) (group : PaddedDecryptGroup) : List Bool :=
  Complexity.evalCircuitOutputs (F.operations group.1 s).generator.code group.2

def paddedDecryptAdd (F : def_pairing) (s : PairingSide) (p : PaddedDecryptBinary) : List Bool :=
  paddedDecryptApply (fun κ => (F.operations κ s).add.code) p.1 (p.2.1 ++ p.2.2)

def paddedDecryptNeg (F : def_pairing) (s : PairingSide) (p : PaddedDecryptUnary) : List Bool :=
  paddedDecryptApply (fun κ => (F.operations κ s).neg.code) p.1 p.2

def paddedDecryptPair (F : def_pairing) (p : PaddedDecryptBinary) : List Bool :=
  paddedDecryptApply (fun κ => (F.pairCircuit κ).code) p.1 (p.2.1 ++ p.2.2)

def paddedDecryptSmul (F : def_pairing) (s : PairingSide) (p : PaddedDecryptScalar) : List Bool :=
  let coefficient := paddedDecryptResidue p.2.1 (paddedDecryptOrder F p.1)
  paddedDecryptApply (fun κ => (F.operations κ s).smul.code) p.1
    (BitString.lowBits (F.scalarLength p.1.1) coefficient ++ p.2.2)

theorem paddedDecryptZero_polyTime (valid : P.Valid) (s : PairingSide) :
    ComputableInPolyTime (paddedDecryptZero F s) PaddedDecryptGroupEncoding encBits := by
  let h := id' (encIn := PaddedDecryptGroupEncoding)
  exact Complexity.computableInPolyTime_evalCircuitOutputs ((computable_pairingOperations valid s).1.comp h.fst') h.snd'

theorem paddedDecryptGenerator_polyTime (valid : P.Valid) (s : PairingSide) :
    ComputableInPolyTime (paddedDecryptGenerator F s) PaddedDecryptGroupEncoding encBits := by
  let h := id' (encIn := PaddedDecryptGroupEncoding)
  exact Complexity.computableInPolyTime_evalCircuitOutputs ((computable_pairingOperations valid s).2.1.comp h.fst') h.snd'

theorem paddedDecryptAdd_polyTime (valid : P.Valid) (s : PairingSide) :
    ComputableInPolyTime (paddedDecryptAdd F s) PaddedDecryptBinaryEncoding encBits := by
  let h := id' (encIn := PaddedDecryptBinaryEncoding)
  exact paddedDecryptApply_polyTime (computable_pairingOperations valid s).2.2.1 h.fst'
    (ComputableInPolyTime.bitsAppend h.snd'.fst' h.snd'.snd')

theorem paddedDecryptNeg_polyTime (valid : P.Valid) (s : PairingSide) :
    ComputableInPolyTime (paddedDecryptNeg F s) PaddedDecryptUnaryEncoding encBits := by
  let h := id' (encIn := PaddedDecryptUnaryEncoding)
  exact paddedDecryptApply_polyTime (computable_pairingOperations valid s).2.2.2.1 h.fst' h.snd'

theorem paddedDecryptPair_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptPair F) PaddedDecryptBinaryEncoding encBits := by
  let h := id' (encIn := PaddedDecryptBinaryEncoding)
  exact paddedDecryptApply_polyTime (computable_pairingOrderAndPair valid).2 h.fst'
    (ComputableInPolyTime.bitsAppend h.snd'.fst' h.snd'.snd')

theorem paddedDecryptSmul_polyTime (valid : P.Valid) (s : PairingSide) :
    ComputableInPolyTime (paddedDecryptSmul F s) PaddedDecryptScalarEncoding encBits := by
  let h := id' (encIn := PaddedDecryptScalarEncoding)
  have hResidue := paddedDecryptResidue_polyTime h.snd'.fst' ((paddedDecryptOrder_polyTime valid).comp h.fst')
  have hWord := bitsLow ((computable_pairingWidths valid).2.1.comp h.fst'.fst') hResidue
  exact paddedDecryptApply_polyTime (computable_pairingOperations valid s).2.2.2.2 h.fst'
    (ComputableInPolyTime.bitsAppend hWord h.snd'.snd')

variable {κ : ℕ} (G : EncodedGroup F κ)

@[simp] theorem paddedDecryptZero_eq (s : PairingSide) :
    paddedDecryptZero F s G.paddedDecryptGroup = List.ofFn (G.zero s) := by
  exact Complexity.evalCircuitOutputs_code _ _

@[simp] theorem paddedDecryptGenerator_eq (s : PairingSide) :
    paddedDecryptGenerator F s G.paddedDecryptGroup = List.ofFn (G.generator s) := by
  exact Complexity.evalCircuitOutputs_code _ _

@[simp] theorem paddedDecryptAdd_eq (s : PairingSide) (a b : G.Word s) :
    paddedDecryptAdd F s (G.paddedDecryptGroup, List.ofFn a, List.ofFn b) = List.ofFn (G.add s a b) := by
  simp only [paddedDecryptAdd, paddedDecryptApply, EncodedGroup.paddedDecryptGroup, EncodedGroup.add,
    bitsAppend]
  rw [← List.ofFn_fin_append, ← List.ofFn_fin_append, Complexity.evalCircuitOutputs_code]

@[simp] theorem paddedDecryptNeg_eq (s : PairingSide) (a : G.Word s) :
    paddedDecryptNeg F s (G.paddedDecryptGroup, List.ofFn a) = List.ofFn (G.neg s a) := by
  simp only [paddedDecryptNeg, paddedDecryptApply, EncodedGroup.paddedDecryptGroup, EncodedGroup.neg,
    bitsAppend]
  rw [← List.ofFn_fin_append, Complexity.evalCircuitOutputs_code]

@[simp] theorem paddedDecryptPair_eq (a : G.Word .one) (b : G.Word .two) :
    paddedDecryptPair F (G.paddedDecryptGroup, List.ofFn a, List.ofFn b) = List.ofFn (G.pair a b) := by
  simp only [paddedDecryptPair, paddedDecryptApply, EncodedGroup.paddedDecryptGroup, EncodedGroup.pair,
    bitsAppend]
  rw [← List.ofFn_fin_append, ← List.ofFn_fin_append, Complexity.evalCircuitOutputs_code]

@[simp] theorem paddedDecryptSmul_eq (s : PairingSide) (z : ℤ) (a : G.Word s) :
    paddedDecryptSmul F s (G.paddedDecryptGroup, z, List.ofFn a) = List.ofFn (G.smul s (z : G.Scalar) a) := by
  unfold paddedDecryptSmul
  rw [paddedDecryptOrder_eq, paddedDecryptResidue_eq]
  simp only [paddedDecryptApply, EncodedGroup.paddedDecryptGroup, EncodedGroup.smul, BitString.lowBits_eq_ofFn,
    bitsAppend]
  rw [← List.ofFn_fin_append, ← List.ofFn_fin_append, Complexity.evalCircuitOutputs_code]
  rfl

end Obfuscation.FE1

end
