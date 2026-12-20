module

public import Obfuscation.Lib.TrackC.QuadExactSampling
public import Obfuscation.Lib.CircuitSize
import CslibFrontier.Computability.Circuit.Boolean.Modular.Multiply
import CslibFrontier.Computability.Circuit.Boolean.WordConstant
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic.Linarith

public noncomputable section

namespace Obfuscation

open Cslib Cslib.Circuits

private def extendOrderWord (b : ℕ) : def_circuit b (b + 2 * b) :=
  (Circuit.wiring Boolean.signature id).append
    (Boolean.wordConstCircuit b (fun _ : Fin (2 * b) => false))

private theorem eval_extendOrderWord {b p : ℕ} (hp : p < 2 ^ b) :
    evalCircuit (extendOrderWord b) (pairingNatWord b p) =
      pairingNatWord (b + 2 * b) p := by
  simp only [extendOrderWord, Circuit.eval_append, Circuit.eval_wiring, Function.comp_id,
    Boolean.eval_wordConstCircuit]
  funext i
  cases i using Fin.addCases with
  | left j => simp [pairingNatWord]
  | right j =>
    simp only [Fin.append_right, pairingNatWord, Fin.val_natAdd]
    symm
    exact Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem equivFin_pairingNatWord {n a : ℕ} (ha : a < 2 ^ n) :
    (BitString.equivFin n (pairingNatWord n a) : ℕ) = a := by
  have h : (BitString.equivFin n).symm ⟨a, ha⟩ = pairingNatWord n a := by
    funext i
    exact BitString.equivFin_symm_apply _ _
  rw [← h, Equiv.apply_symm_apply]

/-- Read the high b bits of the product of a fixed 2*b-bit coin and the public order.
This implements the scalar sampler for a fixed draw from quadScalarCoinLaw. -/
def scalarCoinCircuit (b : ℕ) (k : Fin (2 ^ (2 * b))) : def_circuit b b :=
  let W := b + 2 * b
  let inputs := (Boolean.wordConstCircuit b (pairingNatWord W k.val)).append (extendOrderWord b)
  ((Boolean.Modular.multiply W).comp inputs).comapOutputs
    (fun i => Fin.cast (Nat.add_comm (2 * b) b) (Fin.natAdd (2 * b) i))

theorem eval_scalarCoinCircuit_word {b p : ℕ} (k : Fin (2 ^ (2 * b))) (hp : p < 2 ^ b) :
    evalCircuit (scalarCoinCircuit b k) (pairingNatWord b p) =
      pairingNatWord b (k.val * p / 2 ^ (2 * b)) := by
  have hkW : k.val < 2 ^ (b + 2 * b) := k.isLt.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hpW : p < 2 ^ (b + 2 * b) := hp.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : k.val * p < 2 ^ (b + 2 * b) := by
    rw [Nat.add_comm b, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt k.isLt hp
  simp only [scalarCoinCircuit, Circuit.eval_comapOutputs, Circuit.eval_comp,
    Circuit.eval_append, Boolean.eval_wordConstCircuit, eval_extendOrderWord hp]
  funext i
  let wi := Fin.cast (Nat.add_comm (2 * b) b) (Fin.natAdd (2 * b) i)
  let word := evalCircuit (Boolean.Modular.multiply (b + 2 * b))
    (bitsAppend (pairingNatWord (b + 2 * b) k.val) (pairingNatWord (b + 2 * b) p))
  have hval : (BitString.equivFin (b + 2 * b) word : ℕ) = k.val * p := by
    unfold word
    rw [Boolean.Modular.val_eval_multiply, equivFin_pairingNatWord hkW,
      equivFin_pairingNatWord hpW, Nat.mod_eq_of_lt hprod]
  change word wi = (k.val * p / 2 ^ (2 * b)).testBit i.val
  rw [← BitString.testBit_equivFin word wi, hval, Nat.testBit_div_two_pow]
  simp [wi]

theorem eval_scalarCoinCircuit {b p : ℕ} (k : Fin (2 ^ (2 * b))) (hp : 0 < p)
    (hpB : p < 2 ^ b) :
    evalCircuit (scalarCoinCircuit b k) (pairingNatWord b p) =
      pairingNatWord b (quadScalarFromCoin p k).val := by
  rw [eval_scalarCoinCircuit_word k hpB, quadScalarFromCoin_val hp]

theorem circuitSize_scalarCoinCircuit_le (b : ℕ) (k : Fin (2 ^ (2 * b))) :
    circuitSize (scalarCoinCircuit b k) ≤ 2048 * (b + 1) ^ 2 := by
  have hs : (scalarCoinCircuit b k).size ≤ 63 * (b + 2 * b + 1) ^ 2 + 4 := by
    simpa [scalarCoinCircuit, extendOrderWord, Nat.add_comm] using
      Nat.add_le_add_right (Boolean.Modular.size_multiply_le (b + 2 * b)) 4
  refine (circuitSize_le_of_gateCount _ hs).trans ?_
  nlinarith

end Obfuscation

end
