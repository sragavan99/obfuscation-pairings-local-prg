module

public import Obfuscation.Lib.FE1.TerminalPaddedLaw
public import Obfuscation.Lib.FE1.TerminalWiringCircuit
public import Obfuscation.Lib.FE1.SimulationSizeBound
import Obfuscation.Lib.CircuitSize
import CslibFrontier.Foundations.Data.BitString.Block

/-!
Outside Lean: cslib's `Circuit.eval_comp`, cslib-frontier's
`BitString.blocksEquiv_symm_apply`, and Mathlib's `Polynomial.eval_add`,
`Polynomial.eval_mul` and finite product indexing.
Checks a fixed-reserve terminal root-power circuit on every live slot array
once the independent groups, root matrix and input sharing coins are fixed.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits ExpGarbling Sharing

variable {C : Configuration} {I : Instance} {o : ℕ}

abbrev Configuration.terminalRootPowerWidth (C : Configuration) (I : Instance) : ℕ :=
  rootColumnPowerWidth C.pairing (C.groupIndex I) (C.gridLog I) (C.scalarTapeWidth I)
    (C.groupW I) (C.sharingIndex I) (C.formulaBound I)

/-- The ordered root column in the matrix-and-columns word. -/
def rootColumnPowerWire (F : def_pairing) (κ q ellP W h S₀ : ℕ)
    (column : Fin (rootColumnCount q ellP W h S₀)) (bit : Fin (F.elementLength .two κ)) :
    Fin (rootColumnPowerWidth F κ q ellP W h S₀) :=
  Fin.natAdd ((2 * wB ellP) * F.elementLength .two κ) (finProdFinEquiv (column, bit))

/-- Read a root column without decoding any group element. -/
theorem encodeRootColumnPowers_readColumn {F : def_pairing} {κ q ellP W h S₀ : ℕ} {d : F.Desc κ}
    (powers : RootColumnPowers F κ q ellP W h S₀ d) (column : Fin (rootColumnCount q ellP W h S₀)) :
    encodeRootColumnPowers powers ∘ rootColumnPowerWire F κ q ellP W h S₀ column =
      F.encode .two κ d (powers.columnPower ((rootColumnOrdinal q ellP W h S₀).symm column)) := by
  funext bit
  simp only [Function.comp_apply, encodeRootColumnPowers, rootColumnPowerWire, bitsAppend, Fin.append_right,
    quadEncodeVector, Equiv.symm_apply_apply]

private abbrev WiredInput (C : Configuration) (I : Instance) :=
  C.CompiledWirings I × MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I)

private def rootInput (d : C.pairing.Desc (C.groupIndex I)) (x : WiredInput C I) :
    def_bits (C.pairing.descriptionLength (C.groupIndex I) + C.terminalWiringInputWidth I) :=
  bitsAppend (C.pairing.encodeDesc (C.groupIndex I) d) (encodeWiredTerminalInput x.1 x.2)

private def rootProcessor (d : C.pairing.Desc (C.groupIndex I)) :
    QuadProcessor C.pairing (C.groupIndex I) (rootInput (I := I) d) where
  desc _ := d
  readDesc := (QuadComputes.project (Fin.castAdd _)).eq_output
    (fun _ => funext fun i => Fin.append_left _ _ i)

private theorem rootReads (d : C.pairing.Desc (C.groupIndex I))
    (r : TemplateOutputRead (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
      (C.formulaBound I)) :
    QuadComputes (rootInput (I := I) d) (fun x (_ : Fin 1) => readTemplateOutput x.2 r) 0 := by
  let k : Fin (slotInputWidth C I) :=
    finProdFinEquiv (r.1, finProdFinEquiv (r.2.1, finProdFinEquiv (r.2.2.2, r.2.2.1)))
  let wire := Fin.natAdd (C.pairing.descriptionLength (C.groupIndex I))
    (Fin.natAdd (C.shares I * C.wiringWidth I) k)
  refine (QuadComputes.project fun _ => wire).eq_output ?_
  intro x
  funext i
  let desc := C.pairing.encodeDesc (C.groupIndex I) d
  let wiring := BitString.blocksEquiv.symm x.1
  let slots := BitString.blocksEquiv.symm fun share => encodeSlotColumns (x.2 share)
  change Fin.append desc (Fin.append wiring slots) wire = _
  calc
    _ = Fin.append wiring slots (Fin.natAdd (C.shares I * C.wiringWidth I) k) := Fin.append_right _ _ _
    _ = slots k := Fin.append_right _ _ _
    _ = _ := by
      simp only [slots, k, encodeSlotColumns, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply,
        readTemplateOutput]

private def rootGateCost (C : Configuration) (I : Instance) : ℕ :=
  honestRootPowersCost C.pairing (C.groupIndex I) (C.gridLog I) (C.scalarTapeWidth I)
    (C.groupW I) (C.sharingIndex I) (C.formulaBound I)

private def rootCircuitCost (C : Configuration) (I : Instance) : ℕ :=
  4 * C.terminalWiringInputWidth I + 6 * C.pairing.descriptionLength (C.groupIndex I) +
    2 * C.terminalRootPowerWidth I + 3 * rootGateCost C I + 6

set_option maxHeartbeats 750000 in
private theorem exists_terminalRootPowersCircuit (S : SetupPlan C I o) (x : def_bits I.messageWidth)
    (groups : C.LevelDescriptions I) (rawB : def_bits (C.padBits I))
    (input : SharingInputShares (C.extendedWidth I) (C.sharingIndex I)) :
    ∃ circ : def_circuit (C.terminalWiringInputWidth I) (C.terminalRootPowerWidth I),
      circuitSize circ ≤ rootCircuitCost C I ∧ ∀ wirings slots,
        evalCircuit circ (encodeWiredTerminalInput wirings slots) = encodeRootColumnPowers
          ((S.terminalPlanFor wirings groups).terminalPowersOnCoins x slots rawB input) := by
  let d := groups S.rootLevel
  let K := rootProcessor (I := I) d
  let share := sharingInputSplit (globalMessage x rawB) input
  have hQuad := honestRootPowers_computes K S.sharing rawB share Prod.snd (rootReads d)
  obtain ⟨quad, hQuadSize, hQuadEval⟩ := hQuad.exists_circuit
  let W := C.terminalWiringInputWidth I
  let desc := C.pairing.encodeDesc (C.groupIndex I) d
  have hPrefix : QuadComputes (id : def_bits W → def_bits W) (bitsAppend desc)
      (C.pairing.descriptionLength (C.groupIndex I)) := by
    have h := (QuadComputes.const (src := (id : def_bits W → def_bits W)) desc).append
      (QuadComputes.project fun i : Fin W => i)
    simpa only [Nat.add_zero] using h.eq_output (f' := bitsAppend desc) (fun _ => rfl)
  obtain ⟨addDesc, hPrefixSize, hPrefixEval⟩ := hPrefix.exists_circuit
  refine ⟨quad.comp addDesc, ?_, ?_⟩
  · have hQ := circuitSize_le_of_gateCount quad hQuadSize
    have hP := circuitSize_le_of_gateCount addDesc hPrefixSize
    change circuitSize quad ≤ C.pairing.descriptionLength (C.groupIndex I) + C.terminalWiringInputWidth I +
      2 * C.terminalRootPowerWidth I + 3 * (rootGateCost C I + 1) at hQ
    change circuitSize addDesc ≤ C.terminalWiringInputWidth I +
      2 * (C.pairing.descriptionLength (C.groupIndex I) + C.terminalWiringInputWidth I) +
      3 * (C.pairing.descriptionLength (C.groupIndex I) + 1) at hP
    refine (circuitSize_comp_le quad addDesc).trans (le_trans (Nat.add_le_add hQ hP) ?_)
    unfold rootCircuitCost
    omega
  · intro wirings slots
    simp only [evalCircuit, Circuit.eval_comp]
    have hs : evalCircuit addDesc (encodeWiredTerminalInput wirings slots) = rootInput d (wirings, slots) :=
      hPrefixEval (encodeWiredTerminalInput wirings slots)
    have hResult := hQuadEval (wirings, slots)
    exact (congrArg (evalCircuit quad) hs).trans hResult

set_option maxHeartbeats 750000 in
/-- A fixed polynomial bounds the terminal root-power preprocessor at every supported shape. -/
theorem exists_terminalRootPowersReserve (C : Configuration) (valid : C.Valid) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o)
      (x : def_bits I.messageWidth) (groups : C.LevelDescriptions I) (rawB : def_bits (C.padBits I))
      (input : SharingInputShares (C.extendedWidth I) (C.sharingIndex I)),
      ∃ circ : def_circuit (C.terminalWiringInputWidth I) (C.terminalRootPowerWidth I),
        circuitSize circ ≤ reserve.eval (I.innerY C.generator C.compression C.constants) ∧ ∀ wirings slots,
          evalCircuit circ (encodeWiredTerminalInput wirings slots) = encodeRootColumnPowers
            ((S.terminalPlanFor wirings groups).terminalPowersOnCoins x slots rawB input) := by
  obtain ⟨wiring, hWiring⟩ := exists_terminalWiringCompiler C valid
  obtain ⟨root, hRoot⟩ := exists_rootReductionReserve C valid
  refine ⟨4 * wiring + 9 * root + 6, fun I shape o S x groups rawB input => ?_⟩
  obtain ⟨circ, hs, he⟩ := exists_terminalRootPowersCircuit S x groups rawB input
  refine ⟨circ, hs.trans ?_, he⟩
  obtain ⟨wire, hWire, _⟩ := hWiring I shape
  obtain ⟨_, gates, hGarbling⟩ := hRoot I shape
  have ports : C.terminalWiringInputWidth I ≤ wiring.eval (I.innerY C.generator C.compression C.constants) :=
    (Nat.le_add_left _ _).trans ((ports_le_circuitSize wire).trans hWire)
  have outPorts : C.pairing.descriptionLength (C.groupIndex I) + C.terminalRootPowerWidth I ≤
      root.eval (I.innerY C.generator C.compression C.constants) := by
    refine le_trans ?_ hGarbling
    dsimp only [garblingPrefixCost, garblingSimRootSize, rootPowerInputWidth, Configuration.terminalRootPowerWidth]
    omega
  change rootGateCost C I ≤ root.eval (I.innerY C.generator C.compression C.constants) at gates
  unfold rootCircuitCost
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  omega

end Obfuscation.FE1

end
