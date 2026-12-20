module

public import Obfuscation.Lib.FE1.SelectorPrimitives

/-!
Checks additive selector gate and register bounds in the public work mass.
Outside Lean: cslib's `length_encProd`, cslib-frontier's
`length_encNat_le_of_lt_two_pow`, and Mathlib's natural multiplication
and exponent monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits PublicWorkNetwork Network Turing.MultiTapeTM

variable {F : def_pairing} {κ : ℕ}

def primitiveBudget (K E U : ℕ) : ℕ := K * (20 * (U + 1)) ^ E + U + 3

theorem le_primitiveBudget (K E U : ℕ) : U ≤ primitiveBudget K E U := by
  unfold primitiveBudget
  omega

theorem two_le_primitiveBudget (K E U : ℕ) : 2 ≤ primitiveBudget K E U := by
  unfold primitiveBudget
  omega

private theorem bound_by_primitiveBudget {K E U n size : ℕ}
    (hn : n ≤ 20 * (U + 1)) (hs : size ≤ K * n ^ E) :
    size ≤ primitiveBudget K E U :=
  hs.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)).trans (by
    unfold primitiveBudget
    omega))

namespace Primitives.SizeBounds

variable {P : Primitives} {K E U : ℕ} (h : P.SizeBounds K E)
include h

theorem draw_size_le (G : EncodedGroup F κ) (ell : ℕ) (he : ell ≤ U) (hw : F.scalarLength κ ≤ U) :
    circuitSize (P.draw G ell) ≤ primitiveBudget K E U := by
  apply bound_by_primitiveBudget _ (h.scalar .reduce (_, _, _, _) _ G.order_fits)
  simp only [ScalarArithmetic.inputWidth, ScalarArithmetic.outputWidth]
  omega

theorem scalarOp_size_le (G : EncodedGroup F κ) (op : ScalarArithmetic.Operation) (hw : F.scalarLength κ ≤ U) :
    circuitSize (P.scalarOp op G) ≤ primitiveBudget K E U := by
  apply bound_by_primitiveBudget _ (h.scalar op (_, _, _, _) _ G.order_fits)
  simp only [ScalarArithmetic.inputWidth, ScalarArithmetic.outputWidth]
  omega

theorem digit_size_le (G : EncodedGroup F κ) (S : SelectionInstructions) (high : Bool)
    (d : SelectorDigit S.matchingCap) (hw : F.scalarLength κ ≤ U) (hd : S.digitWidth ≤ U) :
    circuitSize (P.digit high (F.scalarLength κ, S.digitWidth, G.order, d.val)) ≤ primitiveBudget K E U := by
  apply bound_by_primitiveBudget _ (h.digit high _)
  have hp := length_encNat_le_of_lt_two_pow G.order_fits
  have ht := length_encNat_le_of_lt_two_pow d.isLt
  change (encNat d.val).length ≤ S.digitWidth at ht
  simp only [SelectorDigitCircuit.digitWidth, SelectorDigitCircuit.scalarWidth,
    SelectorDigitCircuit.parameterEncoding, Encoding.length_encProd, encUnary_apply, List.length_replicate]
  omega

theorem matrix_size_le (G : EncodedGroup F κ) (hw : F.scalarLength κ ≤ U) :
    circuitSize (P.matrix (F.scalarLength κ, G.order)) ≤ primitiveBudget K E U := by
  apply bound_by_primitiveBudget _ (h.matrix _)
  have hp := length_encNat_le_of_lt_two_pow G.order_fits
  simp only [SelectorRepairCircuit.parameterEncoding, SelectorRepairCircuit.matrixWidth,
    Encoding.length_encProd, encUnary_apply, List.length_replicate]
  omega

theorem column_size_le (G : EncodedGroup F κ) (hw : F.scalarLength κ ≤ U) :
    circuitSize (P.column (F.scalarLength κ, G.order)) ≤ primitiveBudget K E U := by
  apply bound_by_primitiveBudget _ (h.column _)
  have hp := length_encNat_le_of_lt_two_pow G.order_fits
  simp only [SelectorRepairCircuit.parameterEncoding, SelectorRepairCircuit.columnWidth,
    Encoding.length_encProd, encUnary_apply, List.length_replicate]
  omega

theorem write_size_le (w : ℕ) (hw : w ≤ U) :
    circuitSize (P.write w) ≤ primitiveBudget K E U :=
  bound_by_primitiveBudget (by omega) (h.write w)

theorem bit_size_le (G : EncodedGroup F κ) (hw : F.scalarLength κ ≤ U) :
    circuitSize (P.bit (F.scalarLength κ, G.order)) ≤ primitiveBudget K E U := by
  apply bound_by_primitiveBudget _ (h.bit _)
  have hp := length_encNat_le_of_lt_two_pow G.order_fits
  simp only [SelectorRepairCircuit.parameterEncoding, Encoding.length_encProd,
    encUnary_apply, List.length_replicate]
  omega

end Primitives.SizeBounds

variable (S : SelectionInstructions)

private theorem maskCount_le_shareCount : maskCount S ≤ 3 * shareCount S := by
  have h : 1 ≤ S.digitBase := Nat.two_pow_pos _
  have ht := Nat.mul_le_mul_left S.triples h
  simp only [mul_one] at ht
  unfold maskCount shareCount
  omega

private theorem matrixCount_le_shareCount (active : 0 < S.triples) :
    matrixCount F κ S ≤ SelectorPayloadLength F κ * shareCount S := by
  have h : 1 ≤ S.matchings := Nat.pos_of_mul_pos_left active
  have h' : S.grids ≤ S.triples := by
    simpa only [SelectionInstructions.triples, mul_one] using Nat.mul_le_mul_left S.grids h
  simpa only [matrixCount, shareCount, Nat.mul_assoc] using
    Nat.mul_le_mul_left (SelectorPayloadLength F κ) (Nat.mul_le_mul_right S.digitBase h')

private theorem columnCount_le_shareCount (active : 0 < S.triples) :
    columnCount F κ S ≤ SelectorPayloadLength F κ * shareCount S := by
  have h : 1 ≤ S.grids := Nat.pos_of_mul_pos_right active
  have h' : S.matchings ≤ S.triples := by
    simpa only [SelectionInstructions.triples, one_mul] using Nat.mul_le_mul_right S.matchings h
  simpa only [columnCount, shareCount, Nat.mul_assoc] using
    Nat.mul_le_mul_left (SelectorPayloadLength F κ) (Nat.mul_le_mul_right S.digitBase h')

theorem weightsNetwork_primitiveCost_le {P : Primitives} {K E U n input ell : ℕ} (h : P.SizeBounds K E)
    (old next : EncodedGroup F κ) (N : Network input n) (tape : ℕ → Fin n)
    (hW : F.scalarLength κ ≤ U) (hEll : ell ≤ U) (active : 0 < S.triples) :
    (weightsNetwork (F := F) (κ := κ) S (P.weights old next ell) N tape).gateCost ≤
      N.gateCost + shareCount S * (3 + 8 * SelectorPayloadLength F κ) * primitiveBudget K E U := by
  let B := primitiveBudget K E U
  have hold := (circuitGateCost_le_circuitSize (P.draw old ell)).trans (h.draw_size_le old ell hEll hW)
  have hnext := (circuitGateCost_le_circuitSize (P.draw next ell)).trans (h.draw_size_le next ell hEll hW)
  have hm := (circuitGateCost_le_circuitSize (P.matrix (F.scalarLength κ, next.order))).trans (h.matrix_size_le next hW)
  have hc := (circuitGateCost_le_circuitSize (P.column (F.scalarLength κ, next.order))).trans (h.column_size_le next hW)
  rw [weightsNetwork_gateCost]
  calc
    _ ≤ N.gateCost + (3 * shareCount S) * B +
      (SelectorPayloadLength F κ * shareCount S) * (4 * B + B) +
      (SelectorPayloadLength F κ * shareCount S) * (2 * B + B) := by
      apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul (maskCount_le_shareCount S) hold) _) ?_) ?_
      · exact Nat.mul_le_mul (matrixCount_le_shareCount S active) (Nat.add_le_add (Nat.mul_le_mul_left _ hnext) hm)
      · exact Nat.mul_le_mul (columnCount_le_shareCount S active) (Nat.add_le_add (Nat.mul_le_mul_left _ hnext) hc)
    _ = _ := by ring

theorem selectorNetwork_primitiveCost_le {P : Primitives} {K E U n input ell : ℕ} (h : P.SizeBounds K E)
    (old next : EncodedGroup F κ) (N : Network input n) (W : ShareInputs F κ S n)
    (hW : F.scalarLength κ ≤ U) (hEll : ell ≤ U) (hDigit : S.digitWidth ≤ U)
    (hE : ∀ s, F.elementLength s κ ≤ U) (hG : F.gateBound κ ≤ U) (active : 0 < S.triples) :
    (selectorNetwork S (P.weights old next ell) (P.shares old S) (P.entries next S)
      old next W N).gateCost ≤ N.gateCost +
      shareCount S * (64 + 136 * SelectorPayloadLength F κ) * primitiveBudget K E U := by
  let B := primitiveBudget K E U
  let A := P.weights old next ell
  let C := P.shares old S
  let D := P.entries next S
  have hOld high d : circuitGateCost (C.digit high d) ≤ B :=
    (circuitGateCost_le_circuitSize _).trans (h.digit_size_le old S high d hW hDigit)
  have hNext d : circuitGateCost (D.digit d) ≤ B :=
    (circuitGateCost_le_circuitSize _).trans (h.digit_size_le next S false d hW hDigit)
  have hMul : circuitGateCost C.mul ≤ B := (circuitGateCost_le_circuitSize _).trans (h.scalarOp_size_le old .mul hW)
  have hAdd : circuitGateCost C.add ≤ B := (circuitGateCost_le_circuitSize _).trans (h.scalarOp_size_le old .add hW)
  have hSub : circuitGateCost C.sub ≤ B := (circuitGateCost_le_circuitSize _).trans (h.scalarOp_size_le old .sub hW)
  have hWrite s : circuitGateCost (C.write s) ≤ B := (circuitGateCost_le_circuitSize _).trans (h.write_size_le _ (hE s))
  have hMulNext : circuitGateCost D.mul ≤ B := (circuitGateCost_le_circuitSize _).trans (h.scalarOp_size_le next .mul hW)
  have hBit : circuitGateCost D.bit ≤ B := (circuitGateCost_le_circuitSize _).trans (h.bit_size_le next hW)
  have hShare : writtenSharesCost S C B ≤ 61 * B := by
    unfold writtenSharesCost
    have hg := hG.trans (le_primitiveBudget K E U)
    have ht := two_le_primitiveBudget K E U
    have h₁ := hWrite .one
    have h₂ := hWrite .two
    omega
  have hEntry : entryCost S D B ≤ 4 * B := by
    unfold entryCost
    have ht := two_le_primitiveBudget K E U
    omega
  have hw := weightsNetwork_primitiveCost_le S h old next N W.tape hW hEll active
  have hs := sharesNetwork_gateCost_le S A C old W N B hOld
  have hEntryNetwork := selectorNetwork_gateCost_le S A C D old next W N B hNext
  have hSlots := slotCount_le (F := F) (κ := κ) S active
  calc
    _ ≤ (weightsNetwork S A N W.tape).gateCost + shareCount S * writtenSharesCost S C B +
        (leftSlotCount S F κ + rightSlotCount S F κ) * entryCost S D B :=
      hEntryNetwork.trans (Nat.add_le_add_right hs _)
    _ ≤ (N.gateCost + shareCount S * (3 + 8 * SelectorPayloadLength F κ) * B) +
        shareCount S * (61 * B) + (32 * SelectorPayloadLength F κ * shareCount S) * (4 * B) :=
      Nat.add_le_add (Nat.add_le_add hw (Nat.mul_le_mul_left _ hShare)) (Nat.mul_le_mul hSlots hEntry)
    _ = _ := by ring

theorem weightsWidth_le {n w : ℕ} (active : 0 < S.triples) :
    WeightsWidth S F κ n w ≤ n + shareCount S * (3 + 6 * SelectorPayloadLength F κ) * w := by
  simp only [batchWidth_eq]
  calc
    _ ≤ n + (3 * shareCount S) * w + (SelectorPayloadLength F κ * shareCount S) * matrixWidth w +
        (SelectorPayloadLength F κ * shareCount S) * columnWidth w :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (maskCount_le_shareCount S)) _)
        (Nat.mul_le_mul_right _ (matrixCount_le_shareCount S active)))
        (Nat.mul_le_mul_right _ (columnCount_le_shareCount S active))
    _ = _ := by ring

theorem entryRegisters_le {n : ℕ} (active : 0 < S.triples) :
    EntryRegisters S F κ n ≤ n + shareCount S *
      ((3 + 38 * SelectorPayloadLength F κ) * F.scalarLength κ + 2 * SelectorPayWidth F κ) := by
  let w := F.scalarLength κ
  let p := SelectorPayWidth F κ
  have hw := weightsWidth_le (F := F) (κ := κ) (n := n) (w := w) S active
  have hs := Nat.mul_le_mul_right w (slotCount_le (F := F) (κ := κ) S active)
  have hmerge : EntryRegisters S F κ n =
      WeightsWidth S F κ n w + shareCount S * columnWidth p +
        (leftSlotCount S F κ + rightSlotCount S F κ) * w := by
    simp only [batchWidth_eq, w, p, Nat.add_mul, Nat.add_assoc]
  rw [hmerge]
  exact (Nat.add_le_add (Nat.add_le_add_right hw _) hs).trans_eq (by ring)

end Obfuscation.FE1.SelectorNetwork

end
