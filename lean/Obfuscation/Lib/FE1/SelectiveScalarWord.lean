module

public import Obfuscation.Lib.TrackC.QuadProcessor
public import Obfuscation.Defs.FE1.ModPDraw
import CslibFrontier.Foundations.Data.BitString.BitVec

/-!
Checks the bounded mod-p draw computation with the challenge description live.
Outside Lean: cslib's Boolean `Synthesis.trans` and `Synthesis.union`,
cslib-frontier's `BitString.getLsbD_equivBitVec` and
`BitString.toNat_equivBitVec_eq_equivFin`, and Mathlib's `ZMod.val_natCast`.
-/

@[expose] public noncomputable section

namespace Obfuscation.QuadProcessor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {α : Type} {n : ℕ} {F : def_pairing} {κ : ℕ} {src : α → def_bits n}

/-- Binary long division gives the canonical field encoding of a public-width word. -/
theorem scalarWord (K : QuadProcessor F κ src) {width cost : ℕ} {raw : α → def_bits width}
    (hraw : QuadComputes src raw cost) :
    K.ScalarComputes (fun x => FE1.modPDraw (p := F.order κ (K.desc x)) (raw x))
      (cost + F.gateBound κ + (F.scalarLength κ + width * (22 * (F.scalarLength κ + 1) + 3))) := by
  obtain ⟨p, hp, heP⟩ := K.orderComputes
  obtain ⟨a, ha, heA⟩ := hraw
  let s := (inputs n ∪ {fun _ => false}) ∪ (quadWordBits a ∪ quadWordBits p)
  have wires {w : ℕ} (f : def_bits n → def_bits w) (hf : quadWordBits f ⊆ s) :
      wordWires (fun x => BitString.equivBitVec (f x)) ⊆ s := by
    rintro _ ⟨i, rfl⟩
    apply hf
    exact ⟨i, funext fun x => (BitString.getLsbD_equivBitVec (f x) i).symm⟩
  let out := fun x => quadRemainder (BitString.equivBitVec (p x)) (BitString.equivBitVec (a x))
  have hOut := quadRemainder_synthesis (s := s) (fun x => BitString.equivBitVec (p x))
    (fun x => BitString.equivBitVec (a x)) (wires p (fun _ h => Or.inr (Or.inr h)))
    (wires a (fun _ h => Or.inr (Or.inl h))) (Or.inl (Or.inr rfl))
  refine QuadComputes.of_bits (F := fun x i => (out x).getLsbD i) ?_ ((ha.union hp).trans hOut)
  intro x
  have hOrder := (F.format κ).orderFits (K.desc x)
  have hPos : 0 < F.order κ (K.desc x) := NeZero.pos _
  have hVal : (out (src x)).toNat = (FE1.modPDraw (p := F.order κ (K.desc x)) (raw x)).val := by
    dsimp only [out]
    rw [heP, heA, quadEquivBitVec_natWord, quadRemainder_toNat]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOrder, BitString.toNat_equivBitVec_eq_equivFin]
      exact (ZMod.val_natCast _ _).symm
    · rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOrder]
  funext i
  change (out (src x)).toNat.testBit i = _
  rw [hVal]
  rfl

end Obfuscation.QuadProcessor

end
