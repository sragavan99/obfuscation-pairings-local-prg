module

public import Obfuscation.Lib.FE1.SimulationEmissionCircuit
public import Obfuscation.Lib.FE1.SimulationOpeningCircuit
public import Obfuscation.Lib.FE1.SimulationGroupCircuit
import Obfuscation.Lib.Trees.ForestCircuits
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import CslibFrontier.Foundations.Data.BitString.Block

/-!
Outside Lean: cslib `Circuit.eval_comp`, `Circuit.eval_append` and `Circuit.eval_wiring`,
cslib-frontier `Circuit.pi`, `Circuit.eval_pi`, `BitString.block` and `BitString.blocksEquiv`,
and Mathlib `Fintype.equivFin`, `Finset.sum_le_sum` and finite product indexing.
Checks the full challenge-dependent one-share simulator, its preserved disclosure and size.
-/

public noncomputable section

namespace Obfuscation.Sharing

open Cslib Cslib.Circuits OpenPower ExpGarbling Routing LocalVariables

abbrev SimEmissionIndex (q ellP W h S₀ : ℕ) :=
  SharingViewIndex (M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h (JLoc q ellP W)

abbrev simOpeningCount (q ellP : ℕ) := (M q * M q) * AM q ellP

abbrev simEmissionWidth (q ellP W h S₀ : ℕ) := Fintype.card (SimEmissionIndex q ellP W h S₀)

abbrev simMaskPowerWidth (F : def_pairing) (κ q ellP : ℕ) := simOpeningCount q ellP * F.elementLength .two κ

private abbrev simOpeningWidth (q ellP W h : ℕ) := simOpeningCount q ellP * openedWidth ellP W (h + 1)

abbrev simDisclosureWidth (F : def_pairing) (κ q ellP : ℕ) :=
  simMaskPowerWidth F κ q ellP + 2 * (wB ellP * F.elementLength .two κ)

abbrev simViewWidth (F : def_pairing) (κ q ellP W h S₀ : ℕ) :=
  simDisclosureWidth F κ q ellP + (simEmissionWidth q ellP W h S₀ + simMaskPowerWidth F κ q ellP)

@[expose] def encodeSimDisclosure {q ellP : ℕ} (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (powers : Disclosure F κ d q ellP) : def_bits (simDisclosureWidth F κ q ellP) :=
  bitsAppend (BitString.blocksEquiv.symm fun i => F.encode .two κ d (powers.scalarPower ((openingIndex q ellP).symm i)))
    (BitString.blocksEquiv.symm fun r => BitString.blocksEquiv.symm fun c => F.encode .two κ d (powers.matrixPower r c))

@[expose] def encodeSimView {q ellP W h S₀ : ℕ} (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (view : SimulationView F κ d q ellP W h S₀) : def_bits (simViewWidth F κ q ellP W h S₀) :=
  let emissions := fun i =>
    let coord := (Fintype.equivFin (SimEmissionIndex q ellP W h S₀)).symm i
    BitString.bitEquiv (view.emitted coord.1 coord.2.1 coord.2.2.1 coord.2.2.2)
  bitsAppend (encodeSimDisclosure F κ d view.disclosure) (bitsAppend emissions
    (BitString.blocksEquiv.symm fun i => F.encode .two κ d (view.maskPowers ((openingIndex q ellP).symm i))))

private def simOpeningStage {n q ellP W h S₀ XLen : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (tape : SimTapeCoordinate q ellP W h S₀ XLen → Fin n) : def_circuit n (n + simOpeningWidth q ellP W h) :=
  (Circuit.id Boolean.signature n).append (Trees.bundleCircuits fun i =>
    let index := (openingIndex q ellP).symm i
    simOpeningCircuit u outside index (fun r => tape (.inl (index, r))))

private def simOpenedWire (n q ellP W h : ℕ) (i : OpeningIndex q ellP)
    (digit : Fin (openedWidth ellP W (h + 1))) : Fin (n + simOpeningWidth q ellP W h) :=
  Fin.natAdd n (finProdFinEquiv (openingIndex q ellP i, digit))

private def simTranscriptWire (n q ellP W h : ℕ) (cell : SharingCell (M q))
    (f : Fin (encodedBitCount q ellP W (h + 1))) : Fin (n + simOpeningWidth q ellP W h) :=
  let (scalar, digit) := finProdFinEquiv.symm f
  simOpenedWire n q ellP W h (cell, scalar) digit

private theorem eval_simOpeningStage {n q ellP W h S₀ XLen : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (tape : SimTapeCoordinate q ellP W h S₀ XLen → Fin n) (word : def_bits n) :
    evalCircuit (simOpeningStage u outside tape) word = bitsAppend word
      (BitString.blocksEquiv.symm fun i => pairingNatWord (openedWidth ellP W (h + 1))
        (simOpeningFromTape u outside (fun j r => word (tape (.inl (j, r)))) ((openingIndex q ellP).symm i))) := by
  simp only [simOpeningStage, Compiler.eval_append, Compiler.eval_id, Trees.eval_bundleCircuits]
  have h (i : Fin (simOpeningCount q ellP)) := simOpeningCircuit_eval u outside ((openingIndex q ellP).symm i)
    (fun j r => tape (.inl (j, r))) word
  simp only [h]

private theorem simOpeningStage_cost {n q ellP W h S₀ XLen : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (tape : SimTapeCoordinate q ellP W h S₀ XLen → Fin n) :
    circuitGateCost (simOpeningStage u outside tape) ≤ simOpeningCount q ellP *
      (3 + 63 * (openedWidth ellP W (h + 1) + 1) ^ 2) := by
  have hId : circuitGateCost (Circuit.id Boolean.signature n) = 0 := rfl
  simp only [simOpeningStage, circuitGateCost_append, hId, Nat.zero_add, Trees.gateCost_bundleCircuits]
  calc
    _ ≤ ∑ _ : Fin (simOpeningCount q ellP), (3 + 63 * (openedWidth ellP W (h + 1) + 1) ^ 2) :=
      Finset.sum_le_sum fun i _ => simOpeningCircuit_cost u outside ((openingIndex q ellP).symm i)
        (fun r => tape (.inl ((openingIndex q ellP).symm i, r)))
    _ = _ := by simp

private theorem simOpenedWire_read {n q ellP W h : ℕ} (word : def_bits n)
    (opened : OpeningIndex q ellP → ℕ) (i : OpeningIndex q ellP) :
    bitsAppend word (BitString.blocksEquiv.symm fun k => pairingNatWord (openedWidth ellP W (h + 1))
      (opened ((openingIndex q ellP).symm k))) ∘ simOpenedWire n q ellP W h i =
        pairingNatWord (openedWidth ellP W (h + 1)) (opened i) := by
  funext j
  simp [simOpenedWire, Function.comp_apply, Fin.append_right, BitString.blocksEquiv_symm_apply]

private theorem simTranscriptWire_read {n q ellP W h : ℕ} (word : def_bits n)
    (opened : OpeningIndex q ellP → ℕ) (cell : SharingCell (M q))
    (f : Fin (encodedBitCount q ellP W (h + 1))) :
    bitValue (bitsAppend word (BitString.blocksEquiv.symm fun k => pairingNatWord (openedWidth ellP W (h + 1))
      (opened ((openingIndex q ellP).symm k))) (simTranscriptWire n q ellP W h cell f)) =
      openingTranscript (W := W) (h := h) opened cell f := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective f
  simp only [simTranscriptWire, openingTranscript, Equiv.symm_apply_apply]
  exact congrArg bitValue (congrFun (simOpenedWire_read word opened (cell, i)) j)

/-- Assemble the exact simulation as a circuit whose description, disclosure and tape
are distinct selected fields of its inputs. The outside arrays and public formulas are advice. -/
def simViewCircuit {n q ellP W h S₀ XLen : ℕ} (F : def_pairing) (κ : ℕ)
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (tape : SimTapeCoordinate q ellP W h S₀ XLen → Fin n)
    (desc : Fin (F.descriptionLength κ) → Fin n)
    (power : OpeningIndex q ellP → Fin (F.elementLength .two κ) → Fin n)
    (disclosure : Fin (simDisclosureWidth F κ q ellP) → Fin n) :
    def_circuit n (simViewWidth F κ q ellP W h S₀) :=
  let stage := simOpeningStage u outside tape
  let lift : Fin n → Fin (n + simOpeningWidth q ellP W h) := Fin.castAdd _
  let emissions := Circuit.pi fun i =>
    let coord := (Fintype.equivFin (SimEmissionIndex q ellP W h S₀)).symm i
    simEmissionCircuit data u outside (lift ∘ tape ∘ .inr) (simTranscriptWire n q ellP W h)
      coord.1 coord.2.1 coord.2.2.1 coord.2.2.2
  let masks := Trees.bundleCircuits fun i =>
    let index := (openingIndex q ellP).symm i
    oneShareMaskPowerCircuit F κ (lift ∘ desc) (simOpenedWire n q ellP W h index) (lift ∘ power index)
  let copy := Circuit.wiring Boolean.signature (lift ∘ disclosure)
  (copy.append (emissions.append masks)).comp stage

theorem eval_simViewCircuit {n q ellP W h S₀ XLen : ℕ} (F : def_pairing) (κ : ℕ)
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (tape : SimTapeCoordinate q ellP W h S₀ XLen → Fin n)
    (desc : Fin (F.descriptionLength κ) → Fin n)
    (power : OpeningIndex q ellP → Fin (F.elementLength .two κ) → Fin n)
    (disclosure : Fin (simDisclosureWidth F κ q ellP) → Fin n)
    (word : def_bits n) (d : F.Desc κ) (powers : Disclosure F κ d q ellP)
    (hd : word ∘ desc = F.encodeDesc κ d)
    (hp : ∀ i, word ∘ power i = F.encode .two κ d (powers.scalarPower i))
    (hw : word ∘ disclosure = encodeSimDisclosure F κ d powers) :
    evalCircuit (simViewCircuit F κ data u outside tape desc power disclosure) word =
      encodeSimView F κ d (simFromTape F κ d data u outside powers (word ∘ tape)) := by
  let opened := simOpeningFromTape u outside (fun i j => word (tape (.inl (i, j))))
  let state := evalCircuit (simOpeningStage u outside tape) word
  let lift : Fin n → Fin (n + simOpeningWidth q ellP W h) := Fin.castAdd _
  have hState : state = bitsAppend word (BitString.blocksEquiv.symm fun i =>
      pairingNatWord (openedWidth ellP W (h + 1)) (opened ((openingIndex q ellP).symm i))) :=
    eval_simOpeningStage u outside tape word
  have hLift : state ∘ lift = word := by
    rw [hState]
    exact funext (Fin.append_left word _)
  have hRead (i : OpeningIndex q ellP) : state ∘ simOpenedWire n q ellP W h i =
      pairingNatWord (openedWidth ellP W (h + 1)) (opened i) :=
    hState ▸ simOpenedWire_read word opened i
  have hTranscript (c : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1))) :
      bitValue (state (simTranscriptWire n q ellP W h c f)) = openingTranscript (W := W) (h := h) opened c f :=
    hState ▸ simTranscriptWire_read word opened c f
  have hMask (i : Fin (simOpeningCount q ellP)) :
      let index := (openingIndex q ellP).symm i
      evalCircuit (oneShareMaskPowerCircuit F κ (lift ∘ desc) (simOpenedWire n q ellP W h index) (lift ∘ power index)) state =
        F.encode .two κ d (maskPower F .two κ d (opened index) - powers.scalarPower index) := by
    intro index
    exact eval_oneShareMaskPowerCircuit F κ _ _ _ d state _ _
      (by rw [← Function.comp_assoc, hLift, hd]) (simOpeningFromTape_lt ..) (hRead index)
      (by rw [← Function.comp_assoc, hLift, hp])
  have hEmission (i : Fin (simEmissionWidth q ellP W h S₀)) :
      let coord := (Fintype.equivFin (SimEmissionIndex q ellP W h S₀)).symm i
      evalCircuit (simEmissionCircuit data u outside (lift ∘ tape ∘ .inr) (simTranscriptWire n q ellP W h)
        coord.1 coord.2.1 coord.2.2.1 coord.2.2.2) state 0 =
        BitString.bitEquiv (simEmissionFromTape data u outside opened (word ∘ tape ∘ .inr)
          coord.1 coord.2.1 coord.2.2.1 coord.2.2.2) := by
    intro coord
    rw [SimulationBits.value_toBit, simEmissionCircuit_value _ _ _ _ _ _ _ _ _ _ _ hTranscript]
    rw [← Function.comp_assoc state lift _, hLift]
  let emitC (i : Fin (simEmissionWidth q ellP W h S₀)) :=
    let coord := (Fintype.equivFin (SimEmissionIndex q ellP W h S₀)).symm i
    simEmissionCircuit data u outside (lift ∘ tape ∘ .inr) (simTranscriptWire n q ellP W h)
      coord.1 coord.2.1 coord.2.2.1 coord.2.2.2
  let readout (i : Fin (simEmissionWidth q ellP W h S₀)) :=
    let coord := (Fintype.equivFin (SimEmissionIndex q ellP W h S₀)).symm i
    BitString.bitEquiv (simEmissionFromTape data u outside opened (word ∘ tape ∘ .inr)
      coord.1 coord.2.1 coord.2.2.1 coord.2.2.2)
  have hEmissions : evalCircuit (Circuit.pi emitC) state = readout := by
    funext i
    simp only [evalCircuit, Circuit.eval_pi]
    exact hEmission i
  simp only [simViewCircuit, Compiler.eval_comp, Compiler.eval_append, Circuit.eval_wiring,
    Trees.eval_bundleCircuits]
  change bitsAppend (state ∘ lift ∘ disclosure) (bitsAppend (evalCircuit (Circuit.pi emitC) state) _)
    = bitsAppend (encodeSimDisclosure F κ d powers) (bitsAppend readout _)
  rw [← Function.comp_assoc state lift disclosure, hLift, hw, hEmissions]
  congr 3
  exact funext hMask

abbrev simEmissionGateBound (q ellP W h S₀ : ℕ) :=
  64 + (formulaPaddingIndex S₀ + 1) * 19 +
  Fintype.card (ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) * 30 +
  Fintype.card (TreeEdge (connectorLeafCount (formulaPaddingIndex S₀) h (JLoc q ellP W))) * 32

/-- The size bound includes all input and output ports. The last term counts two group operations
per opening bit and two per aggregate, with the description as an input. -/
theorem simViewCircuit_size {n q ellP W h S₀ XLen : ℕ} (F : def_pairing) (κ : ℕ)
    (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (tape : SimTapeCoordinate q ellP W h S₀ XLen → Fin n)
    (desc : Fin (F.descriptionLength κ) → Fin n)
    (power : OpeningIndex q ellP → Fin (F.elementLength .two κ) → Fin n)
    (disclosure : Fin (simDisclosureWidth F κ q ellP) → Fin n) :
    circuitSize (simViewCircuit F κ data u outside tape desc power disclosure) ≤
      n + 2 * simViewWidth F κ q ellP W h S₀ + simEmissionWidth q ellP W h S₀ * simEmissionGateBound q ellP W h S₀ +
      simOpeningCount q ellP * (3 + 63 * (openedWidth ellP W (h + 1) + 1) ^ 2 + 3 * F.gateBound κ +
        openedWidth ellP W (h + 1) * (9 * F.elementLength .two κ + 3)) +
      (2 * (openedWidth ellP W (h + 1) + 1) * simOpeningCount q ellP) * F.gateBound κ := by
  let lift : Fin n → Fin (n + simOpeningWidth q ellP W h) := Fin.castAdd _
  let w := openedWidth ellP W (h + 1)
  let groupBudget := 3 * F.gateBound κ + w * (9 * F.elementLength .two κ + 3) + (2 * (w + 1)) * F.gateBound κ
  let emission (i : Fin (simEmissionWidth q ellP W h S₀)) :=
    let coord := (Fintype.equivFin (SimEmissionIndex q ellP W h S₀)).symm i
    simEmissionCircuit data u outside (lift ∘ tape ∘ .inr) (simTranscriptWire n q ellP W h)
      coord.1 coord.2.1 coord.2.2.1 coord.2.2.2
  let mask (i : Fin (simOpeningCount q ellP)) :=
    let index := (openingIndex q ellP).symm i
    oneShareMaskPowerCircuit F κ (lift ∘ desc) (simOpenedWire n q ellP W h index) (lift ∘ power index)
  have he : (∑ i, circuitGateCost (emission i)) ≤ simEmissionWidth q ellP W h S₀ * simEmissionGateBound q ellP W h S₀ := by
    calc
      _ ≤ ∑ _ : Fin (simEmissionWidth q ellP W h S₀), simEmissionGateBound q ellP W h S₀ :=
        Finset.sum_le_sum fun _ _ => simEmissionCircuit_cost ..
      _ = _ := by simp
  have hg : (∑ i, circuitGateCost (mask i)) ≤ simOpeningCount q ellP * groupBudget := by
    calc
      _ ≤ ∑ _ : Fin (simOpeningCount q ellP), groupBudget :=
        Finset.sum_le_sum fun _ _ => oneShareMaskPowerCircuit_cost ..
      _ = _ := by simp
  have ho := simOpeningStage_cost u outside tape
  simp only [simViewCircuit, circuitSize_eq_ports_add_gateCost, circuitGateCost_comp, circuitGateCost_append,
    circuitGateCost_wiring, circuitGateCost_pi, Trees.gateCost_bundleCircuits, Nat.zero_add]
  change n + 2 * simViewWidth F κ q ellP W h S₀ + (circuitGateCost (simOpeningStage u outside tape) +
    ((∑ i, circuitGateCost (emission i)) + ∑ i, circuitGateCost (mask i))) ≤ _
  exact (Nat.add_le_add_left (Nat.add_le_add ho (Nat.add_le_add he hg)) _).trans_eq (by
    dsimp only [groupBudget, w]
    ring)

end Obfuscation.Sharing

end
