module

public import Obfuscation.Lib.FE1.RootPowerCircuit
public import Obfuscation.Lib.FE1.SimulationAlgorithm
public import Obfuscation.Defs.FE1.ExpGarblingHybrid
import Obfuscation.Lib.FE1.PairingCircuitSpecialization
import Obfuscation.Lib.FE1.PatternEvaluationLaw
import Obfuscation.Lib.TrackC.QuadViewCircuits
import CslibFrontier.Foundations.Data.BitString.Block

/-!
Outside Lean: cslib circuit evaluation for wiring, append and composition,
cslib-frontier's `BitString.blocksEquiv_symm_apply` and `BitString.bitEquiv`,
and Mathlib's finite product indexing, `Fin.addCases` and `Fin.append`.
Checks wiring and the bit-to-group conversion between the exponent-garbling
disclosure, the one-share simulator and the continuation's root power input.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits ExpGarbling Routing Sharing

variable {F : def_pairing} {κ q ellP W h S₀ XLen : ℕ}

abbrev rootPowerInputWidth (F : def_pairing) (κ q ellP W h S₀ : ℕ) :=
  F.descriptionLength κ + rootColumnPowerWidth F κ q ellP W h S₀

def encodeRootPowerInput {d : F.Desc κ} (view : RootColumnPowers F κ q ellP W h S₀ d) :
    def_bits (rootPowerInputWidth F κ q ellP W h S₀) :=
  bitsAppend (F.encodeDesc κ d) (encodeRootColumnPowers view)

private def garblingToSimWires (F : def_pairing) (κ q ellP : ℕ) :
    Fin (simGroupInputWidth F κ q ellP) → Fin (garblingViewLength F κ q ellP) :=
  Fin.addCases (Fin.castAdd _) fun tail =>
    Fin.natAdd _ (Fin.addCases (fun i =>
      let pair := finProdFinEquiv.symm i
      let coord := (openingIndex q ellP).symm pair.1
      Fin.natAdd _ (finProdFinEquiv (finProdFinEquiv (gridSite coord.1.1 coord.1.2, coord.2), pair.2)))
      (fun i => Fin.castAdd _ (Fin.cast (Nat.mul_assoc 2 (wB ellP) (F.elementLength .two κ)).symm i)) tail)

private theorem garblingToSimWires_eval (view : GarblingView F κ q ellP) :
    encodeGarblingView view ∘ garblingToSimWires F κ q ellP =
      bitsAppend (F.encodeDesc κ view.1) (encodeSimDisclosure F κ view.1 view.2) := by
  funext i
  refine Fin.addCases (m := F.descriptionLength κ) (n := simDisclosureWidth F κ q ellP) ?_ ?_ i
  · intro d
    simp only [Function.comp_apply, garblingToSimWires, Fin.addCases_left, encodeGarblingView,
      Fin.append_left]
  · intro rest
    simp only [Function.comp_apply, garblingToSimWires, Fin.addCases_right, encodeGarblingView,
      Fin.append_right]
    refine Fin.addCases (m := simMaskPowerWidth F κ q ellP)
      (n := 2 * (wB ellP * F.elementLength .two κ)) ?_ ?_ rest
    · intro bit
      simp only [Fin.addCases_left, encodeSimDisclosure, Fin.append_left, Fin.append_right,
        quadEncodeVector, Equiv.symm_apply_apply, BitString.blocksEquiv_symm_apply,
        pattern_grid_row, pattern_grid_column]
    · intro bit
      simp only [Fin.addCases_right, encodeSimDisclosure, Fin.append_right, Fin.append_left]
      -- The two associations of the matrix word use the same row-major order.
      let a := F.elementLength .two κ
      have hword (row : Fin 2) (col : Fin (wB ellP)) (j : Fin a) :
          Fin.cast (Nat.mul_assoc 2 (wB ellP) a).symm (finProdFinEquiv (row, finProdFinEquiv (col, j))) =
            (finProdFinEquiv (finProdFinEquiv (row, col), j) : Fin ((2 * wB ellP) * a)) := by
        apply Fin.ext
        change (j.val + a * col.val) + (wB ellP * a) * row.val =
          j.val + a * (col.val + wB ellP * row.val)
        ring
      obtain ⟨⟨row, tail⟩, rfl⟩ := finProdFinEquiv.surjective bit
      obtain ⟨⟨col, j⟩, rfl⟩ := finProdFinEquiv.surjective tail
      rw [hword]
      simp only [encodeGroupMatrix, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]

private abbrev EncodedSimView (F : def_pairing) (κ q ellP W h S₀ : ℕ) :=
  Σ d : F.Desc κ, SimulationView F κ d q ellP W h S₀

private abbrev simWithDescWidth (F : def_pairing) (κ q ellP W h S₀ : ℕ) :=
  F.descriptionLength κ + simViewWidth F κ q ellP W h S₀

private def encodeSimWithDesc (view : EncodedSimView F κ q ellP W h S₀) :
    def_bits (simWithDescWidth F κ q ellP W h S₀) :=
  bitsAppend (F.encodeDesc κ view.1) (encodeSimView F κ view.1 view.2)

private def simRootProcessor (F : def_pairing) (κ q ellP W h S₀ : ℕ) :
    QuadProcessor F κ (encodeSimWithDesc (F := F) (κ := κ) (q := q) (ellP := ellP) (W := W) (h := h) (S₀ := S₀)) where
  desc view := view.1
  readDesc := (QuadComputes.project (Fin.castAdd _)).eq_output
    (fun view => funext fun i => Fin.append_left (F.encodeDesc κ view.1) _ i)

private theorem sim_readMatrix (i : Fin 2) (j : Fin (wB ellP)) :
    (simRootProcessor F κ q ellP W h S₀).GroupComputes .two (fun x => x.2.disclosure.matrixPower i j) 0 := by
  let wires (b : Fin (F.elementLength .two κ)) : Fin (simWithDescWidth F κ q ellP W h S₀) :=
    Fin.natAdd _ (Fin.castAdd _ (Fin.natAdd _ (finProdFinEquiv (i, finProdFinEquiv (j, b)))))
  refine (QuadComputes.project wires).eq_output (fun view => ?_)
  funext bit
  simp only [wires, encodeSimWithDesc, encodeSimView, Fin.append_left, Fin.append_right,
    encodeSimDisclosure, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  rfl

private theorem sim_readMask (i : OpeningIndex q ellP) :
    (simRootProcessor F κ q ellP W h S₀).GroupComputes .two (fun x => x.2.maskPowers i) 0 := by
  let wires (b : Fin (F.elementLength .two κ)) : Fin (simWithDescWidth F κ q ellP W h S₀) :=
    Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (finProdFinEquiv (openingIndex q ellP i, b))))
  refine (QuadComputes.project wires).eq_output (fun view => ?_)
  funext bit
  simp only [wires, encodeSimWithDesc, encodeSimView, Fin.append_right,
    BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  rfl

private theorem sim_readEmission (i : SimEmissionIndex q ellP W h S₀) :
    QuadComputes (encodeSimWithDesc (F := F) (κ := κ))
      (fun x (_ : Fin 1) => BitString.bitEquiv (x.2.emitted i.1 i.2.1 i.2.2.1 i.2.2.2)) 0 := by
  let wires (_ : Fin 1) : Fin (simWithDescWidth F κ q ellP W h S₀) :=
    Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ (Fintype.equivFin (SimEmissionIndex q ellP W h S₀) i)))
  refine (QuadComputes.project wires).eq_output (fun view => ?_)
  funext bit
  simp only [wires, encodeSimWithDesc, encodeSimView, Fin.append_right, Fin.append_left,
    Equiv.symm_apply_apply]

abbrev simRootConversionGates (F : def_pairing) (κ q ellP W h S₀ : ℕ) : ℕ :=
  rootColumnCount q ellP W h S₀ * (4 * quadProcessorUnit F κ + 4 * F.elementLength .two κ)

set_option maxRecDepth 2048 in
private theorem simToRoot_exists (F : def_pairing) (κ q ellP W h S₀ : ℕ) :
    ∃ P : def_circuit (simWithDescWidth F κ q ellP W h S₀) (rootPowerInputWidth F κ q ellP W h S₀),
      circuitSize P ≤ simWithDescWidth F κ q ellP W h S₀ + 2 * rootPowerInputWidth F κ q ellP W h S₀ +
        3 * (simRootConversionGates F κ q ellP W h S₀ + 1) ∧
      ∀ x : EncodedSimView F κ q ellP W h S₀, evalCircuit P (encodeSimWithDesc x) =
        encodeRootPowerInput (RootColumnPowers.ofEmitted x.2.disclosure.matrixPower x.2.emitted x.2.maskPowers) := by
  let K := simRootProcessor F κ q ellP W h S₀
  let toRoot (x : EncodedSimView F κ q ellP W h S₀) : RootColumnPowers F κ q ellP W h S₀ (K.desc x) :=
    RootColumnPowers.ofEmitted x.2.disclosure.matrixPower x.2.emitted x.2.maskPowers
  have hc (j : RootColumnIndex q ellP W h S₀) :
      K.GroupComputes .two (fun x => (toRoot x).columnPower j)
        (4 * quadProcessorUnit F κ + 4 * F.elementLength .two κ) := by
    rcases j with ⟨cell, ⟨f, p, v⟩ | scalar⟩
    · have hb := sim_readEmission (F := F) (κ := κ) (cell, f, p, v)
      have hp := rootEmissionPower_computes K hb
      simpa only [Nat.zero_add, toRoot, RootColumnPowers.ofEmitted] using hp
    · exact (sim_readMask (F := F) (κ := κ) (W := W) (h := h) (S₀ := S₀) (cell, scalar)).budget (Nat.zero_le _)
  have hMatrix := K.groupMatrix (fun i j => sim_readMatrix i j)
  have hColumn := K.groupVector fun j => hc ((rootColumnOrdinal _ _ _ _ _).symm j)
  have h := K.readDesc.append (hMatrix.append hColumn)
  obtain ⟨P, hP, he⟩ := h.exists_circuit
  exact ⟨P, by
    simp only [Nat.mul_zero, Nat.zero_add] at hP
    exact circuitSize_le_of_gateCount P hP, he⟩

/-- One size cap shared by all fair tapes of the garbling-to-root processor. -/
def garblingSimRootSize (F : def_pairing) (κ q ellP W h S₀ XLen : ℕ) : ℕ :=
  let d := F.descriptionLength κ
  let s := simViewWidth F κ q ellP W h S₀
  let r := rootPowerInputWidth F κ q ellP W h S₀
  simEncodedSizeBudget F κ q ellP W h S₀ XLen + 2 +
    (garblingViewLength F κ q ellP + 2 * r) +
    (d + s + 2 * r + 3 * (simRootConversionGates F κ q ellP W h S₀ + 1))

set_option maxRecDepth 2048 in
/-- Fixing fair coins leaves one deterministic reduction circuit on the exact
garbling disclosure and public group description. -/
theorem garblingSimRootCircuit_exists (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (fair : def_bits (simTapeWidth q ellP W h S₀ XLen)) :
    ∃ A : def_circuit (garblingViewLength F κ q ellP) (rootPowerInputWidth F κ q ellP W h S₀),
      circuitSize A ≤ garblingSimRootSize F κ q ellP W h S₀ XLen ∧
      ∀ view : GarblingView F κ q ellP,
        evalCircuit A (encodeGarblingView view) =
          let sim := simFromTape F κ view.1 data u outside view.2 (fair ∘ simTapeOrdinal q ellP W h S₀ XLen)
          encodeRootPowerInput (RootColumnPowers.ofEmitted sim.disclosure.matrixPower sim.emitted sim.maskPowers) := by
  let d := F.descriptionLength κ
  let desc : def_circuit (garblingViewLength F κ q ellP) d := Circuit.wiring Boolean.signature (Fin.castAdd _)
  let input : def_circuit (garblingViewLength F κ q ellP) (simGroupInputWidth F κ q ellP) :=
    Circuit.wiring Boolean.signature (garblingToSimWires F κ q ellP)
  let S := fixCircuitSuffix fair (simEncodedAlgorithm F κ data u outside).circuit
  obtain ⟨R, hR, hRE⟩ := simToRoot_exists F κ q ellP W h S₀
  refine ⟨R.comp (desc.append (S.comp input)), ?_, ?_⟩
  · have hS : circuitGateCost S ≤ simEncodedSizeBudget F κ q ellP W h S₀ XLen + 2 :=
      (circuitGateCost_le_circuitSize S).trans
        ((circuitSize_fixCircuitSuffix_le fair _).trans
          (Nat.add_le_add_right (simEncodedAlgorithm_size F κ data u outside) _))
    have hRG := (circuitGateCost_le_circuitSize R).trans hR
    simp only [circuitSize_eq_ports_add_gateCost, circuitGateCost_comp, circuitGateCost_append,
      desc, input, circuitGateCost_wiring, zero_add]
    unfold garblingSimRootSize
    change garblingViewLength F κ q ellP + 2 * rootPowerInputWidth F κ q ellP W h S₀ +
        (circuitGateCost S + circuitGateCost R) ≤ _
    dsimp only [simWithDescWidth] at hRG
    dsimp only
    omega
  · intro view
    have hd : evalCircuit desc (encodeGarblingView view) = F.encodeDesc κ view.1 :=
      funext fun i => Fin.append_left (F.encodeDesc κ view.1) _ i
    have hi : evalCircuit input (encodeGarblingView view) =
        bitsAppend (F.encodeDesc κ view.1) (encodeSimDisclosure F κ view.1 view.2) :=
      garblingToSimWires_eval view
    let sim := simFromTape F κ view.1 data u outside view.2 (fair ∘ simTapeOrdinal q ellP W h S₀ XLen)
    have hSim : evalCircuit S (evalCircuit input (encodeGarblingView view)) =
        encodeSimView F κ view.1 sim := by
      rw [hi]
      exact (eval_fixCircuitSuffix fair (simEncodedAlgorithm F κ data u outside).circuit
        (bitsAppend (F.encodeDesc κ view.1) (encodeSimDisclosure F κ view.1 view.2))).trans
          (simEncodedAlgorithm_run F κ data u outside view.1 view.2 fair)
    simp only [Circuit.eval_comp, Circuit.eval_append]
    change evalCircuit R (bitsAppend (evalCircuit desc (encodeGarblingView view))
      (evalCircuit S (evalCircuit input (encodeGarblingView view)))) = _
    rw [hd, hSim]
    exact hRE ⟨view.1, sim⟩

end Obfuscation.FE1

end
