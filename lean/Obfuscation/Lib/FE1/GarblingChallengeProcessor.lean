module

public import Obfuscation.Lib.FE1.GarblingReductionCircuit
import Obfuscation.Lib.TrackC.QuadViewCircuits

/-!
Checks the serialized width challenge and the circuit for its bounded-coin
garbling continuation, before further shared processing of the disclosure.
Outside Lean: cslib's bit-string append rules (`Fin.append_left`,
`Fin.append_right`) and Mathlib's `finProdFinEquiv` and matrix transpose.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Routing ExpGarbling Sharing

variable {F : def_pairing} {κ q n o ellP : ℕ}

private abbrev GarblingChallenge (F : def_pairing) (κ ellP : ℕ) :=
  MDDHChallenge F κ 2 (wB ellP) 1

private abbrev GarblingChallengeWidth (F : def_pairing) (κ ellP : ℕ) :=
  mddhLength F κ .two 2 (wB ellP) 1

private abbrev encodeGarblingChallenge (X : GarblingChallenge F κ ellP) :
    def_bits (GarblingChallengeWidth F κ ellP) := encodeMDDHChallenge F κ .two 2 (wB ellP) 1 X

private def garblingProcessor (F : def_pairing) (κ ellP : ℕ) :
    QuadProcessor F κ (encodeGarblingChallenge (F := F) (κ := κ) (ellP := ellP)) where
  desc X := X.desc
  readDesc := (QuadComputes.project (Fin.castAdd _) :
    QuadComputes encodeGarblingChallenge (fun X i => encodeGarblingChallenge X (Fin.castAdd _ i)) 0).eq_output
      (fun X => funext fun i => Fin.append_left (F.encodeDesc κ X.desc) _ i)

private abbrev challengeMatrix (X : GarblingChallenge F κ ellP) : MatrixPower F κ X.desc ellP :=
  def_bracket F .two κ X.desc X.matrix.transpose

private abbrev challengeRow (X : GarblingChallenge F κ ellP) : Fin (wB ellP) → F.Carrier .two κ X.desc :=
  fun j => bracketElement F .two κ X.desc (X.response j 0)

private theorem readChallengeMatrix (i : Fin 2) (j : Fin (wB ellP)) :
    (garblingProcessor F κ ellP).GroupComputes .two (fun X => challengeMatrix X i j) 0 := by
  let wires (bit : Fin (F.elementLength .two κ)) : Fin (GarblingChallengeWidth F κ ellP) :=
    Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (finProdFinEquiv (j, i), bit)))
  apply (QuadComputes.project wires).eq_output
  intro X
  funext bit
  simp only [wires, encodeGarblingChallenge, encodeMDDHChallenge, bitsAppend,
    Fin.append_right, Fin.append_left, encodeGroupMatrix, Equiv.symm_apply_apply,
    challengeMatrix, def_bracket, Matrix.transpose_apply, garblingProcessor]
  rfl

private theorem readChallengeRow (j : Fin (wB ellP)) :
    (garblingProcessor F κ ellP).GroupComputes .two (fun X => challengeRow X j) 0 := by
  let wires (bit : Fin (F.elementLength .two κ)) : Fin (GarblingChallengeWidth F κ ellP) :=
    Fin.natAdd _ (Fin.natAdd _ (finProdFinEquiv (finProdFinEquiv (j, (0 : Fin 1)), bit)))
  apply (QuadComputes.project wires).eq_output
  intro X
  funext bit
  simp only [wires, encodeGarblingChallenge, encodeMDDHChallenge, bitsAppend,
    Fin.append_right, encodeGroupMatrix, Equiv.symm_apply_apply, challengeRow, def_bracket, garblingProcessor]
  rfl

/-- Bounded sampler after fixing the label words and the raw draw words. -/
def garblingDisclosureWithTape (layout : Layout q n o) (x : def_bits n)
    (step : Fin (orderedPositions q).length) (coins : WireCoins q ellP)
    (fresh : OpeningIndex q ellP → def_bits ellP) (X : MDDHChallenge F κ 2 (wB ellP) 1) :
    GarblingView F κ q ellP :=
  let matrix := def_bracket F .two κ X.desc X.matrix.transpose
  let row := fun j => bracketElement F .two κ X.desc (X.response j 0)
  ⟨X.desc, ⟨hybridScalar layout x coins matrix ((orderedPositions q).take step.val)
    (some ((orderedPositions q).get step, row)) (fun j => modPDraw (fresh j)), matrix⟩⟩

/-- Circuit size cap for the encoded disclosure circuit. -/
def garblingDisclosureCircuitSize (F : def_pairing) (κ q ellP : ℕ) : ℕ :=
  mddhLength F κ .two 2 (wB ellP) 1 + 2 * garblingViewLength F κ q ellP +
    3 * ((siteCount q * AM q ellP) * garblingScalarCost F κ ellP + 1)

set_option maxHeartbeats 800000 in
/-- One circuit per fixed tape, with a size bound uniform over all tapes and challenge descriptions. -/
theorem garblingDisclosureCircuit_exists (layout : Layout q n o) (x : def_bits n)
    (step : Fin (orderedPositions q).length) (coins : WireCoins q ellP)
    (fresh : OpeningIndex q ellP → def_bits ellP) :
    ∃ A : def_circuit (mddhLength F κ .two 2 (wB ellP) 1) (garblingViewLength F κ q ellP),
      circuitSize A ≤ garblingDisclosureCircuitSize F κ q ellP ∧
      ∀ X, evalCircuit A (encodeMDDHChallenge F κ .two 2 (wB ellP) 1 X) =
        encodeGarblingView (garblingDisclosureWithTape layout x step coins fresh X) := by
  let K := garblingProcessor F κ ellP
  have hMatrix := K.groupMatrix (fun i j => readChallengeMatrix (F := F) (κ := κ) (ellP := ellP) i j)
  let f (X : GarblingChallenge F κ ellP) (i : Fin (siteCount q * AM q ellP)) : K.Group .two X :=
    let pos := finProdFinEquiv.symm i
    let site : Site q := pos.1
    (garblingDisclosureWithTape layout x step coins fresh X).2.scalarPower ((site.row, site.column), pos.2)
  have hf (i : Fin (siteCount q * AM q ellP)) :
      K.GroupComputes .two (fun X => f X i) (garblingScalarCost F κ ellP) :=
    garblingScalar_computes K challengeMatrix challengeRow ((orderedPositions q).get step)
      readChallengeMatrix readChallengeRow layout x coins ((orderedPositions q).take step.val) fresh _
  have h := K.readDesc.append (hMatrix.append (K.groupVector hf))
  have hView : QuadComputes (encodeGarblingChallenge (F := F) (κ := κ) (ellP := ellP))
      (fun X => encodeGarblingView (garblingDisclosureWithTape layout x step coins fresh X))
      ((siteCount q * AM q ellP) * garblingScalarCost F κ ellP) := by
    simpa only [Nat.mul_zero, Nat.zero_add, K, f, garblingProcessor, encodeGarblingView,
      garblingDisclosureWithTape, challengeMatrix] using h
  obtain ⟨A, hA, hEval⟩ := hView.exists_circuit
  refine ⟨A, ?_, hEval⟩
  exact (circuitSize_le_of_gateCount A hA).trans_eq (by rfl)

end Obfuscation.FE1

end
