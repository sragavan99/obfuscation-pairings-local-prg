module

public import Obfuscation.Lib.FE1.PublicWorkSeeds
public import Obfuscation.Lib.FE1.PublicWorkStep
public import Obfuscation.Lib.FE1.PublicWorkUnits
import CslibFrontier.Foundations.Data.BitString.BitVec

/-!
Checks one register job for each matrix B entry, the row-major readout of
`EncryptionState.powerB`, and the gate charge for the batch.
Outside Lean: cslib-frontier's `BitString.toNat_equivBitVec_eq_equivFin`,
Mathlib's `ZMod.val_natCast`, `finProdFinEquiv_apply_val`, and finite sums,
and cslib's `Circuit.eval_comp`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits ExpGarbling

abbrev ScalarFamily := ∀ a : ScalarArithmetic.Parameters,
  def_circuit (ScalarArithmetic.inputWidth a) (ScalarArithmetic.outputWidth a)

abbrev powerBParameters {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ) (draw : ℕ) :
    ScalarArithmetic.Parameters := (draw, 0, F.scalarLength κ, G.order)

/-- Reduce the raw entry and apply the second-side generator circuit. -/
def powerBCircuit (R : ScalarFamily) {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ)
    (draw : ℕ) : def_circuit draw (F.elementLength .two κ) :=
  (G.bracketCircuit .two).comp (R (powerBParameters G draw))

theorem eval_powerBCircuit (R : ScalarFamily) {F : def_pairing} {κ draw : ℕ}
    (G : EncodedGroup F κ)
    (hR : ∀ x : def_bits draw, evalCircuit (R (powerBParameters G draw)) x =
      pairingNatWord (F.scalarLength κ) ((BitString.equivFin draw x).val % G.order))
    (x : def_bits draw) :
    evalCircuit (powerBCircuit R G draw) x = G.bracket .two (wordValue x) := by
  calc
    _ = evalCircuit (G.bracketCircuit .two) (evalCircuit (R (powerBParameters G draw)) x) :=
      Circuit.eval_comp ..
    _ = evalCircuit (G.bracketCircuit .two) (pairingNatWord _ ((wordValue x : G.Scalar).val)) := by
      have number : wordValue x = (BitString.equivFin draw x).val :=
        BitString.toNat_equivBitVec_eq_equivFin x
      have value := hR x
      rw [← number] at value
      exact congrArg (evalCircuit (G.bracketCircuit .two))
        (value.trans (congrArg _ (ZMod.val_natCast G.order (wordValue x)).symm))
    _ = _ := G.eval_bracketCircuit .two (wordValue x)

/-- Specialize the certified reduction family to one occupied input port. -/
theorem eval_powerBReduction (R : ScalarFamily)
    (hR : ∀ (a : ScalarArithmetic.Parameters) (x : def_bits a.1) (y : def_bits a.2.1),
      evalCircuit (R a) (bitsAppend x y) = pairingNatWord (ScalarArithmetic.outputWidth a)
        (ScalarArithmetic.Operation.residue .reduce (ScalarArithmetic.modulus a)
          (BitString.equivFin a.1 x).val (BitString.equivFin a.2.1 y).val))
    {F : def_pairing} {κ draw : ℕ} (G : EncodedGroup F κ) (x : def_bits draw) :
    evalCircuit (R (powerBParameters G draw)) x =
      pairingNatWord (F.scalarLength κ) ((BitString.equivFin draw x).val % G.order) := by
  have zeros : bitsAppend x (Fin.elim0 : def_bits 0) = x := by
    funext i
    cases i using Fin.addCases with
    | left j => exact Fin.append_left x Fin.elim0 j
    | right j => exact Fin.elim0 j
  simpa only [zeros, ScalarArithmetic.Operation.residue, powerBParameters,
    ScalarArithmetic.outputWidth, ScalarArithmetic.modulus] using hR (powerBParameters G draw) x Fin.elim0

/-- A matrix entry reads its own contiguous word in the encryption tape. -/
def powerBJob (R : ScalarFamily) {F : def_pairing} {κ draw message tapeWidth : ℕ}
    (G : EncodedGroup F κ) (fit : NB draw ≤ tapeWidth) (entry : Fin (2 * wB draw)) :
    Step (message + tapeWidth) (F.elementLength .two κ) where
  inputs := draw
  wires bit := tapeInput message ((finProdFinEquiv (entry, bit)).castLE fit)
  circuit := powerBCircuit R G draw

theorem powerBJob_wire_val (R : ScalarFamily) {F : def_pairing} {κ draw message tapeWidth : ℕ}
    (G : EncodedGroup F κ) (fit : NB draw ≤ tapeWidth)
    (entry : Fin (2 * wB draw)) (bit : Fin draw) :
    ((powerBJob (message := message) R G fit entry).wires bit).val =
      message + entry.val * draw + bit.val := by
  simp only [powerBJob, tapeInput, Fin.val_natAdd, Fin.val_castLE, finProdFinEquiv_apply_val]
  ac_rfl

/-- The physical input word of each job is its entry of the native B matrix. -/
theorem eval_powerBJob (R : ScalarFamily) {F : def_pairing} {κ draw message tapeWidth : ℕ}
    (G : EncodedGroup F κ) (fit : NB draw ≤ tapeWidth)
    (hR : ∀ x : def_bits draw, evalCircuit (R (powerBParameters G draw)) x =
      pairingNatWord (F.scalarLength κ) ((BitString.equivFin draw x).val % G.order))
    (x : def_bits message) (r : def_bits tapeWidth) (entry : Fin (2 * wB draw)) :
    (powerBJob R G fit entry).evaluate (bitsAppend x r) =
      G.bracket .two (matrixB (tapeWord (NB draw) 0 (List.ofFn r))
        (finProdFinEquiv.symm entry).1 (finProdFinEquiv.symm entry).2) := by
  rw [Step.evaluate, powerBJob, eval_powerBCircuit R G hR]
  unfold matrixB
  apply congrArg (fun bits => G.bracket .two (wordValue bits))
  funext bit
  simp only [Function.comp_apply, tapeInput, bitsAppend, Fin.append_right, rawBBitIndex,
    Prod.mk.eta, Equiv.apply_symm_apply]
  rw [tapeWord_ofFn_apply r (by simpa only [Nat.zero_add] using fit)]
  simp only [Nat.zero_add]
  rfl

/-- Read the preceding registers and append the public B encoding. -/
def powerBBatch {input n : ℕ} (N : Network input n)
    (R : ScalarFamily) {F : def_pairing} {κ draw message tapeWidth : ℕ}
    (G : EncodedGroup F κ) (fit : NB draw ≤ tapeWidth) (base : Fin (message + tapeWidth) → Fin n) :
    Network input (Network.batchWidth n (F.elementLength .two κ) (2 * wB draw)) :=
  N.batch _ fun i =>
    { inputs := draw
      wires := base ∘ (powerBJob R G fit i).wires
      circuit := powerBCircuit R G draw }

/-- The output addresses have the same row-major order as `EncryptionState.powerB`. -/
def powerBOutput (F : def_pairing) (κ draw n : ℕ) (wire : Fin (groupMatrixLength F κ .two 2 (wB draw))) :
    Fin (Network.batchWidth n (F.elementLength .two κ) (2 * wB draw)) :=
  let pos := finProdFinEquiv.symm wire
  Network.batchOutputWire pos.1 pos.2

theorem registers_powerBOutput {C : Configuration} {I : Instance} (R : ScalarFamily)
    (pk : PublicKey C I) (hLevel : 0 < C.levels)
    (hCoins : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    {tapeWidth n : ℕ} (fit : C.padBits I ≤ tapeWidth)
    (x : def_bits I.messageWidth) (r : def_bits tapeWidth)
    (N : Network (I.messageWidth + tapeWidth) n) (base : Fin (I.messageWidth + tapeWidth) → Fin n)
    (kept : N.registers (bitsAppend x r) ∘ base = bitsAppend x r)
    (hR : ∀ z : def_bits (C.scalarTapeWidth I),
      evalCircuit (R (powerBParameters (pk.quad ⟨0, hLevel⟩).group (C.scalarTapeWidth I))) z =
        pairingNatWord (C.pairing.scalarLength (C.groupIndex I))
          ((BitString.equivFin _ z).val % (pk.quad ⟨0, hLevel⟩).group.order))
    {E : EncryptionState C I} (hE : encryptionState pk x (List.ofFn r) = some E)
    (wire : Fin (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I)))) :
    (powerBBatch N R (pk.quad ⟨0, hLevel⟩).group fit base).registers (bitsAppend x r)
      (powerBOutput C.pairing (C.groupIndex I) (C.scalarTapeWidth I) n wire) = E.powerB wire := by
  unfold encryptionState at hE
  simp only [dite_eq_left hCoins] at hE
  cases hE
  rw [powerBOutput, powerBBatch, Network.registers_batchOutput]
  let job := powerBJob (message := I.messageWidth) R (pk.quad ⟨0, hLevel⟩).group fit
    (finProdFinEquiv.symm wire).1
  change evalCircuit job.circuit (N.registers (bitsAppend x r) ∘ (base ∘ job.wires))
    (finProdFinEquiv.symm wire).2 = _
  have rewired : N.registers (bitsAppend x r) ∘ (base ∘ job.wires) = bitsAppend x r ∘ job.wires :=
    congrArg (· ∘ job.wires) kept
  rw [rewired]
  change job.evaluate (bitsAppend x r) (finProdFinEquiv.symm wire).2 = _
  dsimp only [job]
  rw [eval_powerBJob _ _ _ hR]
  simp only [EncryptionState.powerB, dite_eq_left hLevel]

/-- Polynomial gate bound for all entries, including the generator circuits. -/
theorem gateCost_powerBBatch {C : Configuration} {I : Instance} (R : ScalarFamily)
    (valid : C.Valid) (G : EncodedGroup C.pairing (C.groupIndex I))
    {K degree : ℕ} (hSize : ∀ (a : ScalarArithmetic.Parameters) (w : ℕ),
      ScalarArithmetic.modulus a < 2 ^ w → circuitSize (R a) ≤
        K * (2 * (ScalarArithmetic.inputWidth a + ScalarArithmetic.outputWidth a) + w + 4) ^ degree)
    {input n tapeWidth : ℕ} (N : Network input n) (fit : C.padBits I ≤ tapeWidth)
    (base : Fin (I.messageWidth + tapeWidth) → Fin n) :
    let U := publicWorkUnit C I
    (powerBBatch N R G fit base).gateCost ≤ N.gateCost +
      2 * U * (K * (9 * U) ^ degree + U + 4) := by
  let U := publicWorkUnit C I
  have uPos : 1 ≤ U := publicWorkUnit_pos C I
  have draw : C.scalarTapeWidth I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have count : wB (C.scalarTapeWidth I) ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have resources : C.implementation.resources.eval (C.groupIndex I + 1) ≤ U :=
    le_publicWorkUnit (by simp [publicWorkUnits])
  have pairing := valid.2.1.2.2.2.2.2.2.1 (C.groupIndex I)
  have scalar := pairing.2.2.2.1.trans resources
  have gate := pairing.2.1.trans resources
  have hReduce := hSize (powerBParameters G (C.scalarTapeWidth I)) _ G.order_fits
  change circuitSize (R (powerBParameters G (C.scalarTapeWidth I))) ≤
    K * (2 * (C.scalarTapeWidth I + C.pairing.scalarLength (C.groupIndex I)) +
      C.pairing.scalarLength (C.groupIndex I) + 4) ^ degree at hReduce
  have hReduce' := (circuitGateCost_le_circuitSize _).trans (hReduce.trans
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) degree) :
      _ ≤ K * (9 * U) ^ degree))
  have hBracket := (circuitGateCost_le_circuitSize _).trans ((G.circuitSize_bracketCircuit_le .two).trans
    (Nat.add_le_add_right gate 4))
  have hComp : circuitGateCost (powerBCircuit R G (C.scalarTapeWidth I)) =
      circuitGateCost (R (powerBParameters G (C.scalarTapeWidth I))) +
        circuitGateCost (G.bracketCircuit .two) := circuitGateCost_comp ..
  rw [powerBBatch, Network.gateCost_batch]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hComp]
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 count)
    (by omega : _ ≤ K * (9 * U) ^ degree + U + 4)) _

end Obfuscation.FE1.PublicWorkNetwork

end
