module

public import Obfuscation.Lib.FE1.SelectorHonestCircuit
public import Obfuscation.Lib.FE1.SelectorSuffixSampling
import Obfuscation.Lib.FE1.OrderQuadCodec
import Obfuscation.Lib.FE1.OrderFormCircuit

/-!
Checks the two inactive selector cases during a row comparison. A later
node keeps its repaired matrices and columns, and an earlier node uses
its fixed payload at a fresh hidden placement.
Outside Lean: Mathlib's `Fin.sum_univ_two`, `Matrix.mulVec`,
`Nat.pow_add`, and the scalar cast laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {F : def_pairing} {κ r n ell : ℕ} {G M A X : Type} {src : X → def_bits n}

namespace SelectorHonestCircuit

private theorem natConstant (K : QuadProcessor F κ src) {w a : ℕ} (fit : a < 2 ^ w) :
    K.ScalarComputes (fun x => (a : K.Scalar x)) (SelectorRowCircuit.drawCharge F κ w) := by
  have h := K.scalarWord (QuadComputes.const (pairingNatWord w a))
  exact h.eq_output fun x => by simp only [modPDraw, natWord_value fit]

/-- The later honest node uses a two-term product and three public-width residue conversions. -/
def honestPowerCost (F : def_pairing) (κ r ell : ℕ) : ℕ :=
  2 * matrixCost F κ ell + 2 * columnCost F κ ell +
    3 * SelectorRowCircuit.drawCharge F κ (2 * digitExponent r) + 10 * quadProcessorUnit F κ

theorem honestPower_computes (K : QuadProcessor F κ src) (data : SelectorData F κ r G M A)
    (words : SelectorDrawWords F κ r ell G M)
    (slot : SelectorOutputSlot F κ r G M) :
    K.GroupComputes .two (fun x => selectorPowersOnTape (K.desc x) data (words.toCoins data.old (K.desc x))
      slot.1 slot.2.1 slot.2.2.1 slot.2.2.2) (honestPowerCost F κ r ell) := by
  obtain ⟨pair, guess, bit, entry⟩ := slot
  let tape x := words.toCoins data.old (K.desc x)
  let fixed := words.toCoins data.old data.old
  let d := digitExponent r
  let hi := digitBase r * (fixed.unshift pair guess).1.val
  let lo := (fixed.unshift pair guess).2.val
  have hlo : lo < digitBase r := (fixed.unshift pair guess).2.isLt
  have hhi : hi < digitBase r ^ 2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (fixed.unshift pair guess).1.isLt (Nat.two_pow_pos d)
  have hb : digitBase r ^ 2 = 2 ^ (2 * d) := by
    change (2 ^ d) ^ 2 = _
    rw [← pow_mul, Nat.mul_comm]
  have hSum : (data.sum pair).val < 2 ^ (2 * d) := (data.sum pair).isLt.trans_eq hb
  have hHigh : hi < 2 ^ (2 * d) := hhi.trans_eq hb
  have hLow : lo < 2 ^ (2 * d) := by
    rw [← hb, pow_two]
    exact hlo.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d))
  have hDelta := K.scalarSub (K.scalarSub (natConstant K hSum) (natConstant K hHigh)) (natConstant K hLow)
  have hTerm (i : Fin 2) := K.scalarMul (matrix K (words.matrix bit pair.1 guess.1) entry i)
    (column K (words.column bit pair.2 guess.2) i)
  have hProduct := K.scalarAdd (hTerm 0) (hTerm 1)
  let flag := if entry = 0 then selectorPayload fixed (data.base pair) data.row pair guess bit else false
  have hFlag : K.ScalarComputes (fun x => selectorBitValue (R := K.Scalar x) flag) (quadProcessorUnit F κ) := by
    cases flag
    · exact K.scalarZero.budget (Nat.zero_le _)
    · exact K.scalarOne
  have result := K.bracket .two (K.scalarAdd (K.scalarMul hProduct hDelta) hFlag)
  refine (result.eq_output ?_).budget ?_
  · intro x
    have hFlagEq : (selectorBitValue flag : K.Scalar x) =
        if entry = 0 then selectorBitValue (selectorPayload (tape x) (data.base pair) data.row pair guess bit) else 0 := by
      by_cases h : entry = 0
      · simp only [flag, h, ite_true]
        rfl
      · simp only [flag, h, ite_false, selectorBitValue, Bool.false_eq_true]
    have hDeltaEq : ((data.sum pair).val : K.Scalar x) - (hi : K.Scalar x) - (lo : K.Scalar x) =
        selectorDifference (tape x) pair (data.sum pair).val guess := by
      simp only [hi, lo, selectorDifference, Nat.cast_mul]
      rfl
    have hVec : (selectorMaskedOutput (tape x) pair (data.sum pair).val guess bit entry) =
        ((tape x).matrix bit pair.1 guess.1 entry 0 * (tape x).column bit pair.2 guess.2 0 +
          (tape x).matrix bit pair.1 guess.1 entry 1 * (tape x).column bit pair.2 guess.2 1) *
            selectorDifference (tape x) pair (data.sum pair).val guess := by
      simp only [selectorMaskedOutput, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [selectorPowersOnTape, selectorOutput]
    rw [hDeltaEq, hFlagEq, hVec]
    rfl
  · dsimp only [honestPowerCost, d]
    omega

end SelectorHonestCircuit

/-- In a node already placed, only the independent fresh values use the receiving modulus. -/
def selectorPlacedPowerOnTape (next : F.Desc κ) (payloads : SelectorPayloads F κ G M)
    (shifts : G × M → SelectorGuess r) (fresh : SelectorOutputSlot F κ r G M → def_bits ell)
    (slot : SelectorOutputSlot F κ r G M) : F.Carrier .two κ next :=
  let (pair, guess, bit, entry) := slot
  bracketElement F .two κ next
    (if guess = shifts pair then if entry = 0 then selectorBitValue (payloads pair bit) else 0
     else modPDraw (fresh slot))

def selectorPlacedPowerCost (F : def_pairing) (κ ell : ℕ) : ℕ :=
  SelectorRowCircuit.drawCharge F κ ell + 3 * quadProcessorUnit F κ

theorem selectorPlacedPower_computes (K : QuadProcessor F κ src) (payloads : SelectorPayloads F κ G M)
    (shifts : G × M → SelectorGuess r) (fresh : SelectorOutputSlot F κ r G M → def_bits ell)
    (slot : SelectorOutputSlot F κ r G M) :
    K.GroupComputes .two (fun x => selectorPlacedPowerOnTape (K.desc x) payloads shifts fresh slot)
      (selectorPlacedPowerCost F κ ell) := by
  obtain ⟨pair, guess, bit, entry⟩ := slot
  by_cases hg : guess = shifts pair
  · by_cases hb : entry = 0 ∧ payloads pair bit = true
    · refine ((K.groupGenerator .two).eq_output ?_).budget ?_
      · intro x
        simp [selectorPlacedPowerOnTape, hg, hb.1, hb.2, selectorBitValue, bracketElement]
      · unfold selectorPlacedPowerCost
        omega
    · refine ((K.groupZero .two).eq_output ?_).budget ?_
      · intro x
        by_cases he : entry = 0
        · have hn : payloads pair bit = false := Bool.eq_false_iff.mpr fun h => hb ⟨he, h⟩
          simp [selectorPlacedPowerOnTape, hg, he, hn, selectorBitValue, bracketElement]
        · simp [selectorPlacedPowerOnTape, hg, he, bracketElement]
      · unfold selectorPlacedPowerCost
        omega
  · refine ((K.bracket .two (K.scalarWord (QuadComputes.const (fresh (pair, guess, bit, entry))))).eq_output
      (fun x => by simp only [selectorPlacedPowerOnTape, hg, ite_false])).budget ?_
    unfold selectorPlacedPowerCost SelectorRowCircuit.drawCharge
    omega

end Obfuscation.FE1

end
