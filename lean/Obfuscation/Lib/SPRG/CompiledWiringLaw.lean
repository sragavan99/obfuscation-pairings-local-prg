module

public import Obfuscation.Defs.SPRG.CompiledWiring
import CslibFrontier.Foundations.Data.BitString.List

/-!
This file checks the field and row decoding in `lem:tape-wiring` and
`lem:local-randomness`.

Outside Lean: `CslibFrontier.Foundations.Data.BitString.Basic` (`BitString.equivFin`),
`CslibFrontier.Foundations.Data.BitString.Block` (`BitString.block_blocksEquiv_symm`),
`CslibFrontier.Foundations.Data.BitString.List` (`BitString.ofFn_ofList_eq_take`),
`Mathlib.Data.Nat.Log` (`Nat.le_pow_clog`), and `Mathlib.Data.Fin.Tuple.Basic`
(`Fin.append_left`, `Fin.append_right`).
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib

private theorem bitsLeft_append {n m : ℕ} (x : def_bits n) (y : def_bits m) :
    bitsLeft (bitsAppend x y) = x :=
  funext (Fin.append_left x y)

private theorem bitsRight_append {n m : ℕ} (x : def_bits n) (y : def_bits m) :
    bitsRight (bitsAppend x y) = y :=
  funext (Fin.append_right x y)

private theorem binaryField_val {width value : ℕ} (h : value < 2 ^ width) :
    (BitString.equivFin width (binaryField width value)).val = value := by
  simp [binaryField, Nat.mod_eq_of_lt h]

/-- Decoding the frame returns the public string when the capacity suffices. -/
theorem unframe_frame {capacity : ℕ} (p : List Bool) (hp : p.length ≤ capacity) :
    unframe (frame capacity p) = p := by
  have hwidth : p.length < 2 ^ Nat.clog 2 (capacity + 1) :=
    (Nat.lt_succ_of_le hp).trans_le (Nat.le_pow_clog (by decide) _)
  unfold unframe frame
  simp only [bitsLeft_append, bitsRight_append, binaryField_val hwidth]
  change (List.ofFn (BitString.ofList capacity p)).take p.length = p
  rw [BitString.ofFn_ofList_eq_take, List.take_take, Nat.min_eq_left hp, List.take_left]

/-- The public string recovered from the compiled field gives the designated sampler input. -/
theorem AtLength.seedFromField_frame {m out e : ℕ} (B : AtLength m out)
    (hq : B.seedSampler.coins ≤ tapeLength m e) (I : def_bits B.indexWidth)
    (hp : (B.publicString I).length ≤ tapeLength m e) (u : def_bits (tapeLength m e)) :
    B.seedFromField hq (frame (tapeLength m e) (B.publicString I)) u =
      B.seedFromTape hq I u := by
  change B.seedSampler.run
    (frame B.publicCapacity (unframe (frame (tapeLength m e) (B.publicString I)))) _ = _
  rw [unframe_frame _ hp]
  rfl

/-- Decoding a row word recovers its addresses and its table. -/
theorem readRow_word {m : ℕ} (hm : 0 < m) (W : Row m) :
    readRow hm W.word = W := by
  cases W with
  | mk d addresses table =>
    have hAddress (p : Fin d) :
        readAddress hm (binaryField (addressWidth m) (addresses p).val) = addresses p := by
      apply Fin.ext
      change (BitString.equivFin _ _).val % m = (addresses p).val
      have hwidth : (addresses p).val < 2 ^ addressWidth m :=
        (addresses p).isLt.trans_le ((Nat.le_succ m).trans (Nat.le_pow_clog (by decide) _))
      rw [binaryField_val hwidth, Nat.mod_eq_of_lt (addresses p).isLt]
    simp only [Row.word, readRow, bitsLeft_append, bitsRight, bitsAppend, Fin.append_right,
      BitString.block_blocksEquiv_symm, Equiv.symm_apply_apply, hAddress]

/-- A supported index has the prescribed row arity, so reading its stored row recovers Wire. -/
theorem AtLength.readSlotRow_slotWiring {m out r d : ℕ} (B : AtLength m out) (hm : 0 < m)
    (ha : B.FixedArity d) (I : def_bits B.indexWidth) (hI : I ∈ B.indexLaw.support)
    (hr : r ≤ out) (j : Fin r) :
    readSlotRow (d := d) hm (B.slotWiring d I hr) j = B.wire I (Fin.castLE hr j) := by
  have harity := ha I hI (Fin.castLE hr j)
  unfold readSlotRow AtLength.slotWiring
  rw [BitString.block_blocksEquiv_symm]
  subst d
  simpa only [dite_true] using readRow_word hm (B.wire I (Fin.castLE hr j))

end Obfuscation.SPRG

end
