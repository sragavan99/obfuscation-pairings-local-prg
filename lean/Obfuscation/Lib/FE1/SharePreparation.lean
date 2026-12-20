module

public import Obfuscation.Defs.FE1.ShareSwitch
public import Obfuscation.Lib.CircuitSize
import Obfuscation.Lib.FE1.PairingCircuitSpecialization
public import Obfuscation.Lib.SPRG.TapePrefixCircuits
import Obfuscation.Lib.SPRG.TapeWiringLaw

/-!
Outside Lean: cslib `Circuit.wiring`, `Circuit.eval_wiring`, `Circuit.eval_comp`
and `Circuit.eval_comapOutputs`, cslib-frontier `Circuit.pi`, `Circuit.eval_pi`
and `BitString.blocksEquiv_symm_apply`, and Mathlib `Finset.sum_le_sum`
and the finite product index equivalence `finProdFinEquiv`.
Checks the fixed-tape PRG reduction's column preparation and its circuit size.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits

/-- The sampler's support is enough for preparing fresh columns in the PRG game. -/
def SharePreparationFitsOnSupport {native outputWidth types grid tape : ℕ}
    (block : SPRG.AtLength native outputWidth) (fits : grid ≤ outputWidth)
    (tapeFits : block.seedSampler.coins ≤ tape) (seedSize : ℕ) : Prop :=
  ∀ (current : Fin (types * grid)) (earlier : SlotColumns types grid)
    (later : Fin types → Fin grid → def_bits tape),
    ∃ C : def_circuit (block.indexWidth + outputWidth) (types * (grid * grid)),
      circuitSize C ≤ sharePreparationSize seedSize 1 block.indexWidth types grid outputWidth ∧
      ∀ index ∈ block.indexLaw.support, ∀ challenge,
        evalCircuit C (bitsAppend index challenge) =
          encodeSlotColumns (prepareShareColumns block fits tapeFits current earlier later index challenge)

private def shareColumnBit {w out types grid tape : ℕ} (fits : grid ≤ out)
    (run : def_bits tape → def_circuit w grid)
    (current : Fin (types * grid)) (earlier : SlotColumns types grid)
    (later : Fin types → Fin grid → def_bits tape)
    (typ : Fin types) (column row : Fin grid) : def_circuit (w + out) 1 :=
  let rank := finProdFinEquiv (typ, column)
  if rank < current then constBitCircuit _ (earlier typ column row)
  else if rank = current then Circuit.wiring Boolean.signature (fun _ => Fin.natAdd w (row.castLE fits))
  else ((run (later typ column)).mapInputs (Fin.castAdd out)).comapOutputs (fun _ => row)

private theorem eval_shareColumnBit {native out types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out)
    (tapeFits : B.seedSampler.coins ≤ tape) (run : def_bits tape → def_circuit B.indexWidth grid)
    (current : Fin (types * grid)) (earlier : SlotColumns types grid)
    (later : Fin types → Fin grid → def_bits tape) (typ : Fin types) (column row : Fin grid)
    (index : def_bits B.indexWidth) (challenge : def_bits out)
    (runEq : ∀ fixed, evalCircuit (run fixed) index = slotPrefix fits (B.tapeEval tapeFits index fixed)) :
    evalCircuit (shareColumnBit fits run current earlier later typ column row)
      (bitsAppend index challenge) 0 =
      prepareShareColumns B fits tapeFits current earlier later index challenge typ column row := by
  unfold shareColumnBit prepareShareColumns
  dsimp only
  split
  · simp
  · split
    · exact Fin.append_right index challenge (row.castLE fits)
    · simp only [Circuit.eval_comapOutputs, Circuit.eval_mapInputs]
      have hleft : bitsAppend index challenge ∘ Fin.castAdd out = index :=
        funext (Fin.append_left index challenge)
      rw [hleft]
      exact congrFun (runEq _) row

/-- Assemble a whole prescribed share from fixed early slots, a single challenge slot,
and later columns evaluated using their independent tapes. -/
theorem sharePreparationFitsOnSupport_of_columns {native out types grid tape : ℕ}
    (B : SPRG.AtLength native out) (fits : grid ≤ out)
    (tapeFits : B.seedSampler.coins ≤ tape) (cost : ℕ)
    (run : def_bits tape → def_circuit B.indexWidth grid)
    (runSize : ∀ fixed, circuitGateCost (run fixed) ≤ cost)
    (runEq : ∀ index ∈ B.indexLaw.support, ∀ fixed,
      evalCircuit (run fixed) index = slotPrefix fits (B.tapeEval tapeFits index fixed)) :
    SharePreparationFitsOnSupport (types := types) B fits tapeFits
      ((types * (grid * grid)) * (cost + 2)) := by
  intro current earlier later
  let bits (i : Fin (types * (grid * grid))) :=
    let (typ, cell) := finProdFinEquiv.symm i
    let (column, row) := finProdFinEquiv.symm cell
    shareColumnBit fits run current earlier later typ column row
  refine ⟨Circuit.pi bits, ?_, ?_⟩
  · have hbits (i : Fin (types * (grid * grid))) : circuitGateCost (bits i) ≤ cost + 1 := by
      unfold bits shareColumnBit
      dsimp only
      split
      · simp
      · split
        · simp
        · simp only [circuitGateCost_comapOutputs, circuitGateCost_mapInputs]
          exact (runSize _).trans (Nat.le_succ _)
    have hsum : (∑ i, circuitGateCost (bits i)) ≤ (types * (grid * grid)) * (cost + 1) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hbits i)
    rw [circuitSize_eq_ports_add_gateCost, circuitGateCost_pi]
    simp only [sharePreparationSize, one_mul, Nat.mul_assoc types grid grid]
    rw [Nat.mul_add] at hsum ⊢
    simp only [Nat.mul_one] at hsum
    omega
  · intro index hindex challenge
    funext i
    simp only [evalCircuit, Circuit.eval_pi, encodeSlotColumns, BitString.blocksEquiv_symm_apply]
    change evalCircuit (bits i) (bitsAppend index challenge) 0 = _
    unfold bits
    dsimp only
    exact eval_shareColumnBit B fits tapeFits run current earlier later _ _ _ index challenge (runEq index hindex)

namespace SPRGPreparation

/-- Uniform transcript compilation supplies a nonuniform fixed-tape panel with a bound independent
of the values of both tapes and indices. -/
theorem exists_columnCircuit (B : SPRG.Family) (valid : B.Valid) (exponent : ℕ) :
    ∃ coefficient degree : ℕ,
      ∀ m grid, 0 < m → ∀ (fits : grid ≤ SPRG.outputLength m B.stretch)
        (tapeFits : (B.atLength m).TapeFits exponent),
      ∃ run : def_bits (SPRG.tapeLength m exponent) → def_circuit (B.atLength m).indexWidth grid,
        (∀ fixed, circuitGateCost (run fixed) ≤ coefficient * (m + grid + 1) ^ degree) ∧
        (∀ index ∈ (B.atLength m).indexLaw.support, ∀ fixed,
          evalCircuit (run fixed) index = slotPrefix fits ((B.atLength m).tapeEval tapeFits.2.1 index fixed)) := by
  obtain ⟨compiler⟩ := SPRG.exists_tapePrefixCircuits B valid exponent
  obtain ⟨a, d, ha⟩ := compiler.compile_sizeBound valid.2.2.2.1
  obtain ⟨b, e, hb⟩ := compiler.run_sizeBound
  refine ⟨a + b + 2, max d e, fun m grid hm fits tapeFits => ?_⟩
  refine ⟨fun fixed => (fixCircuitSuffix fixed (compiler.run m grid)).comp (compiler.compile m grid), ?_, ?_⟩
  · intro fixed
    have hBase : 1 ≤ m + grid + 1 := by omega
    have hCompile : circuitGateCost (compiler.compile m grid) ≤ a * (m + grid + 1) ^ max d e :=
      ((circuitGateCost_le_circuitSize _).trans (ha m grid)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBase (le_max_left _ _)))
    have hRun : circuitGateCost (compiler.run m grid) ≤ b * (m + grid + 1) ^ max d e :=
      ((circuitGateCost_le_circuitSize _).trans (hb m grid)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBase (le_max_right _ _)))
    have hOne : 1 ≤ (m + grid + 1) ^ max d e := Nat.pow_pos hBase
    rw [circuitGateCost_comp, circuitGateCost_fixCircuitSuffix, Nat.add_mul, Nat.add_mul]
    omega
  · intro index hindex fixed
    have hEval := compiler.runCorrect m grid hm fits tapeFits index hindex fixed
    rw [← compiler.compileCorrect m grid hm fits index hindex, ← eval_fixCircuitSuffix] at hEval
    simp only [Circuit.eval_comp]
    exact hEval

end SPRGPreparation

end Obfuscation.FE1

end
