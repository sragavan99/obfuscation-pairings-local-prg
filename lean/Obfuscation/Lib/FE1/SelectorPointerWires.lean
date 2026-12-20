module

public import Obfuscation.Lib.FE1.SelectorPrimitives
public import Obfuscation.Defs.FE1.SelectorForest

/-!
Checks the native grid and matching weight registers named by encryption
pointers and their public numeric wire indices.
Outside Lean: Mathlib's `finProdFinEquiv`, and Lean's `Fin.val_natAdd`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib PublicWorkNetwork Network

variable {F : def_pairing} {κ ell n input : ℕ} (S : SelectionInstructions)

abbrev InvocationIndex (F : def_pairing) (κ : ℕ) (S : SelectionInstructions) :=
  Fin (selectorInvocationCount (F.elementLength .one κ) (F.elementLength .two κ) S.matchingCap)

def invocationOf (i : InvocationIndex F κ S) : SelectorInvocation F κ S.matchingCap :=
  (selectorInvocationEquiv F κ S.matchingCap).symm i

@[simp] theorem invocationOf_firstGuess_val (i : InvocationIndex F κ S) :
    (invocationOf S i).1.1.val = (i.val / (SelectorPayloadLength F κ * 4)) / S.digitBase := rfl

@[simp] theorem invocationOf_secondGuess_val (i : InvocationIndex F κ S) :
    (invocationOf S i).1.2.val = (i.val / (SelectorPayloadLength F κ * 4)) % S.digitBase := rfl

@[simp] theorem invocationOf_payload_val (i : InvocationIndex F κ S) :
    (invocationOf S i).2.1.val = (i.val % (SelectorPayloadLength F κ * 4)) / 4 := rfl

@[simp] theorem invocationOf_output_val (i : InvocationIndex F κ S) :
    (invocationOf S i).2.2.1.val = ((i.val % (SelectorPayloadLength F κ * 4)) % 4) / 2 := rfl

@[simp] theorem invocationOf_inner_val (i : InvocationIndex F κ S) :
    (invocationOf S i).2.2.2.val = ((i.val % (SelectorPayloadLength F κ * 4)) % 4) % 2 := rfl

def gridWeightWire {w : ℕ} (i : InvocationIndex F κ S) (g : Fin S.grids) (b : Fin w) :
    Fin (WeightsWidth S F κ n w) :=
  let u := invocationOf S i
  repairedMatrixWire S ((u.2.1, g), u.1.1) u.2.2.1 u.2.2.2 b

def matchingWeightWire {w : ℕ} (i : InvocationIndex F κ S) (m : Fin S.matchings) (b : Fin w) :
    Fin (WeightsWidth S F κ n w) :=
  let u := invocationOf S i
  repairedColumnWire S ((u.2.1, m), u.1.2) u.2.2.2 b

theorem gridWeightWire_val {w : ℕ} (i : InvocationIndex F κ S) (g : Fin S.grids) (b : Fin w) :
    (gridWeightWire (n := n) S i g b).val =
      MaskWidth S n w +
        (((i.val % (SelectorPayloadLength F κ * 4)) / 4 * S.grids + g.val) * S.digitBase +
          (i.val / (SelectorPayloadLength F κ * 4)) / S.digitBase) * matrixWidth w +
        ((((i.val % (SelectorPayloadLength F κ * 4)) % 4) / 2) * 2 +
          ((i.val % (SelectorPayloadLength F κ * 4)) % 4) % 2) * w + b.val := by
  simp only [gridWeightWire, repairedMatrixWire, val_batchInputWire, val_batchOutputWire,
    matrixOrdinal, finProdFinEquiv_val, matrixWire_val, invocationOf_payload_val, invocationOf_firstGuess_val,
    invocationOf_output_val, invocationOf_inner_val, Nat.add_assoc]

theorem matchingWeightWire_val {w : ℕ} (i : InvocationIndex F κ S) (m : Fin S.matchings) (b : Fin w) :
    (matchingWeightWire (n := n) S i m b).val =
      MatricesWidth S F κ n w +
        (((i.val % (SelectorPayloadLength F κ * 4)) / 4 * S.matchings + m.val) * S.digitBase +
          (i.val / (SelectorPayloadLength F κ * 4)) % S.digitBase) * columnWidth w +
        (((i.val % (SelectorPayloadLength F κ * 4)) % 4) % 2) * w + b.val := by
  simp only [matchingWeightWire, repairedColumnWire, val_batchOutputWire, columnOrdinal,
    finProdFinEquiv_val, columnWire_val, invocationOf_payload_val, invocationOf_secondGuess_val,
    invocationOf_inner_val, Nat.add_assoc]

theorem weightsNetwork_registers_gridWeight (A : WeightCircuits (F.scalarLength κ) ell)
    (N : Network input n) (tape : ℕ → Fin n) (x : def_bits input) (bits : List Bool)
    (hTape : ∀ j, N.registers x (tape j) = bits[j]?.getD false)
    (old next : EncodedGroup F κ) (good : A.Valid old next)
    (i : InvocationIndex F κ S) (g : Fin S.grids) (b : Fin (F.scalarLength κ)) :
    (weightsNetwork S A N tape).registers x (gridWeightWire S i g b) =
      ((S.selectorDrawWords F κ ell bits).encodedGridWeight next (invocationOf S i) g).val.testBit b.val :=
  weightsNetwork_registers_matrix S A N tape x bits hTape old next good _ _ _ b

theorem weightsNetwork_registers_matchingWeight (A : WeightCircuits (F.scalarLength κ) ell)
    (N : Network input n) (tape : ℕ → Fin n) (x : def_bits input) (bits : List Bool)
    (hTape : ∀ j, N.registers x (tape j) = bits[j]?.getD false)
    (old next : EncodedGroup F κ) (good : A.Valid old next)
    (i : InvocationIndex F κ S) (m : Fin S.matchings) (b : Fin (F.scalarLength κ)) :
    (weightsNetwork S A N tape).registers x (matchingWeightWire S i m b) =
      ((S.selectorDrawWords F κ ell bits).encodedMatchingWeight next (invocationOf S i) m).val.testBit b.val :=
  weightsNetwork_registers_column S A N tape x bits hTape old next good _ _ b

end Obfuscation.FE1.SelectorNetwork

end
