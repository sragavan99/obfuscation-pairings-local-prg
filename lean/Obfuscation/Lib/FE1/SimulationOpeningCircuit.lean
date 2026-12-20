module

public import Obfuscation.Lib.FE1.SimulationTape
public import Obfuscation.Lib.CircuitSize
import Obfuscation.Lib.FE1.PairingCircuitSpecialization
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.CompilerProof.SizeCircuits
import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead
import CslibFrontier.Foundations.Data.BitString.Prefix

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Boolean.CarryLookahead`
(`Boolean.val_eval_carryLookaheadAdd`, `Boolean.size_carryLookaheadAdd_le`),
`CslibFrontier.Foundations.Data.BitString.Prefix` (`BitString.val_equivFin_zeroExtend_of_ge`,
`BitString.val_equivFin_testBit`) and cslib `Circuit.eval_comp` and `Circuit.eval_wiring`.
Checks the fair replacement integer circuit for the one-share simulation.
-/

public noncomputable section

namespace Obfuscation.Sharing

open Cslib Cslib.Circuits OpenPower Routing

private def outsideMaskSum {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) (i : OpeningIndex q ellP) : ℕ :=
  maskValue (ellP := ellP) (W := W) (maskWords (omittedArray u outside) i)

private theorem outsideMaskSum_lt {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) (i : OpeningIndex q ellP) :
    outsideMaskSum u outside i < 2 ^ openedWidth ellP W (h + 1) := by
  simpa only [simOpeningFromTape, BitString.val_equivFin_false, Nat.add_zero, outsideMaskSum] using
    simOpeningFromTape_lt u outside (fun _ _ => false) i

/-- The other arrays are fixed public advice for this comparison. Their mask sum
is a constant word, and the only variable input to this adder is the independent fair word. -/
def simOpeningCircuit {n q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) (i : OpeningIndex q ellP)
    (read : Fin (maskWidth ellP W) → Fin n) : def_circuit n (openedWidth ellP W (h + 1)) :=
  let width := openedWidth ellP W (h + 1)
  let adder := FE1.fixCircuitPrefix (pairingNatWord width (outsideMaskSum u outside i))
    (Boolean.carryLookaheadAdd width)
  adder.comp ((Compiler.resizeCircuit (maskWidth ellP W) width).mapInputs read)

theorem simOpeningCircuit_eval {n q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) (i : OpeningIndex q ellP)
    (read : OpeningIndex q ellP → Fin (maskWidth ellP W) → Fin n) (word : def_bits n) :
    evalCircuit (simOpeningCircuit u outside i (read i)) word =
      pairingNatWord (openedWidth ellP W (h + 1)) (simOpeningFromTape u outside (fun j k => word (read j k)) i) := by
  let width := openedWidth ellP W (h + 1)
  let fair := fun j k => word (read j k)
  let a := pairingNatWord width (outsideMaskSum u outside i)
  let b := (BitString.zeroExtend (fair i) : def_bits width)
  have hBase : unsigned a = outsideMaskSum u outside i := BitString.val_equivFin_testBit (outsideMaskSum_lt u outside i)
  have hFair : unsigned b = unsigned (fair i) :=
    BitString.val_equivFin_zeroExtend_of_ge (Nat.le_add_right ..) (fair i)
  have hVal : unsigned (evalCircuit (Boolean.carryLookaheadAdd width) (bitsAppend a b)) =
      (unsigned a + unsigned b) % 2 ^ width := Boolean.val_eval_carryLookaheadAdd a b
  rw [hBase, hFair] at hVal
  have hs : outsideMaskSum u outside i + unsigned (fair i) = simOpeningFromTape u outside fair i := rfl
  rw [hs, Nat.mod_eq_of_lt (simOpeningFromTape_lt u outside fair i)] at hVal
  apply (BitString.equivFin width).injective
  apply Fin.ext
  rw [simOpeningCircuit, Compiler.eval_comp, Compiler.eval_mapInputs, Compiler.eval_resizeCircuit,
    FE1.eval_fixCircuitPrefix]
  exact hVal.trans (BitString.val_equivFin_testBit (simOpeningFromTape_lt u outside fair i)).symm

theorem simOpeningCircuit_cost {n q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) (i : OpeningIndex q ellP)
    (read : Fin (maskWidth ellP W) → Fin n) :
    circuitGateCost (simOpeningCircuit u outside i read) ≤ 3 + 63 * (openedWidth ellP W (h + 1) + 1) ^ 2 := by
  let width := openedWidth ellP W (h + 1)
  have hAdd : circuitGateCost (Boolean.carryLookaheadAdd width) ≤ 63 * (width + 1) ^ 2 := by
    have hs := circuitSize_le_of_gateCount _ (Boolean.size_carryLookaheadAdd_le width)
    rw [circuitSize_eq_ports_add_gateCost] at hs
    omega
  have hExtend := Compiler.gateCost_resizeCircuit_le (maskWidth ellP W) width
  simp only [simOpeningCircuit, circuitGateCost_comp, circuitGateCost_mapInputs, FE1.circuitGateCost_fixCircuitPrefix]
  change circuitGateCost (Compiler.resizeCircuit (maskWidth ellP W) width) +
      (circuitGateCost (Boolean.carryLookaheadAdd width) + 2) ≤ 3 + 63 * (width + 1) ^ 2
  omega

end Obfuscation.Sharing

end
