module

public import Obfuscation.Defs.FE1.PublicPlan
public import Obfuscation.Lib.FE1.Dimensions
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's natural-number arithmetic and Tactic.Ring.

The compiler-facing formulas in `FixedParameters` agree with the FE parameters,
garbling widths and sharing counts.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem
open ExpGarbling OpenPower Sharing

private theorem treeEdgeCount_eq (m : ℕ) : treeEdgeCount m = 2 * m - 1 := by
  unfold treeEdgeCount
  omega

private theorem sharing_counts (q ellP W h S₀ : ℕ) (positive : 0 < S₀) :
    let shares := h + 1
    let graphOrder := 2 * S₀
    let matrixEntries := (graphOrder - 1) * graphOrder
    let positionsPerEntry := matrixEntries * (1 + LocalVariables.JLoc q ellP W)
    let triplesPerShare := shares ^ 3 - h ^ 3
    formulaSlotCount (formulaPaddingIndex S₀) h (LocalVariables.JLoc q ellP W) =
      graphOrder ^ 2 + matrixEntries * (2 * positionsPerEntry * triplesPerShare - 1) ∧
    emittedTemplates q ellP W h S₀ =
      encodedBitCount q ellP W shares * matrixEntries * positionsPerEntry *
        (shares ^ 3 + shares * triplesPerShare) := by
  let n := formulaPaddingIndex S₀
  let l := 2 * S₀
  let j := LocalVariables.JLoc q ellP W
  let entries := (l - 1) * l
  let positions := entries * (1 + j)
  let shares := h + 1
  let triples := shares ^ 3 - h ^ 3
  have last : n + 2 = l := by unfold n l formulaPaddingIndex; omega
  have prev : n + 1 = l - 1 := by omega
  have maskBlock : sharingMaskBlock n = l ^ 2 := by
    simp only [sharingMaskBlock, last, pow_two]
  have scalar : scalarCount n = entries := by
    simp only [scalarCount, last, prev, entries]
  have inner : innerCount n j = positions := by
    simp only [innerCount, scalar, positions, Nat.add_comm j 1]
  have leaves : connectorLeafCount n h j = positions * triples := by
    rw [connectorLeafCount, inner]
    rfl
  change formulaSlotCount n h j = l ^ 2 + entries * (2 * positions * triples - 1) ∧
    emittedTemplates q ellP W h S₀ =
      encodedBitCount q ellP W shares * entries * positions * (shares ^ 3 + shares * triples)
  constructor
  · simp only [formulaSlotCount, maskBlock, scalar, treeEdgeCount_eq, leaves, Nat.mul_assoc]
  · change encodedBitCount q ellP W shares *
      (scalarCount n * (innerCount n j * shares ^ 3 + shares * connectorLeafCount n h j)) = _
    rw [scalar, inner, leaves]
    ring

/-- The per-tier arithmetic in FixedParameters, at exactly the FE1 compiler tuple. -/
theorem compiler_fixed_parameter_counts (main : MainConstruction) (shape : PublicShape)
    (B : SPRG.Family) (c : ℚ) {F : def_pairing} (P : PairingImplementation F) (jP i : ℕ) :
    let C : Configuration := ⟨B, F, P, c, jP, Constants.ofMain main⟩
    let I := Instance.ofCompiler (main.dimensions shape) i
    let Y := main.innerY shape B c i
    let M := main.matrixWidth shape B c i
    let W := main.groupW shape B c i
    let shares := Y ^ 5
    let addressBits := 2 * Nat.log2 M
    let tracks := 1 + 4 * addressBits
    let fieldBits := P.upperOrderCoefficient * main.groupParameter shape P B c jP i + 2 * W ^ 4
    let labelBits := 2 * fieldBits + 1
    let scalarPositions := tracks * (65 * labelBits + 1)
    let smudgingBits := maskWidth fieldBits W
    let openedBits := openedWidth fieldBits W shares
    let formulas := scalarPositions * openedBits
    let wireTypes := tracks * (4 * fieldBits + 1)
    let rawTypes := scalarPositions * smudgingBits
    let localChoices := (1 + addressBits) * wireTypes + rawTypes
    let graphOrder := 2 * formulaSizeBound fieldBits W shares
    let matrixEntries := (graphOrder - 1) * graphOrder
    let positionsPerEntry := matrixEntries * (1 + localChoices)
    let triplesPerShare := shares ^ 3 - (shares - 1) ^ 3
    let connectorEdges := 2 * positionsPerEntry * triplesPerShare - 1
    let templates := formulas * matrixEntries * positionsPerEntry *
      (shares ^ 3 + shares * triplesPerShare)
    C.levels = depthCount B ∧
    C.shares I = shares ∧
    Routing.bM (C.gridLog I) = addressBits ∧
    Routing.D (C.gridLog I) = tracks ∧
    C.scalarTapeWidth I = fieldBits ∧
    ellM (C.scalarTapeWidth I) = labelBits ∧
    AM (C.gridLog I) (C.scalarTapeWidth I) = scalarPositions ∧
    wB (C.scalarTapeWidth I) = 6 * 32 * labelBits ∧
    wireCoinCount (C.gridLog I) (C.scalarTapeWidth I) = wireTypes ∧
    maskTypeCount (C.gridLog I) (C.scalarTapeWidth I) W = rawTypes ∧
    encodedBitCount (C.gridLog I) (C.scalarTapeWidth I) W (C.shares I) = formulas ∧
    LocalVariables.JLoc (C.gridLog I) (C.scalarTapeWidth I) W = localChoices ∧
    formulaPaddingIndex (C.formulaBound I) + 2 = graphOrder ∧
    emittedTemplates (C.gridLog I) (C.scalarTapeWidth I) W (C.sharingIndex I) (C.formulaBound I) =
      templates ∧
    C.matrixTypes I = wireTypes + rawTypes + formulas * (graphOrder ^ 2 + matrixEntries * connectorEdges) ∧
    C.rootColumns I = (templates + scalarPositions) * M ^ 2 := by
  intro C I Y M W shares addressBits tracks fieldBits labelBits scalarPositions smudgingBits
    openedBits formulas wireTypes rawTypes localChoices graphOrder matrixEntries positionsPerEntry
    triplesPerShare connectorEdges templates
  let q := C.gridLog I
  let h := C.sharingIndex I
  let S₀ := C.formulaBound I
  have matrixEq : Routing.M q = M := I.routingWidth_eq B c C.constants
  have logEq : Nat.log2 M = q := I.log2_matrixWidth B c C.constants
  have sharesEq : h + 1 = shares := I.sharingIndex_succ B c C.constants
  have addressEq : addressBits = Routing.bM q := congrArg (fun b : ℕ => 2 * b) logEq
  have trackEq : tracks = Routing.D q := congrArg (fun b : ℕ => 1 + 4 * b) addressEq
  have scalarEq : scalarPositions = AM q fieldBits :=
    congrArg (fun d : ℕ => d * (65 * labelBits + 1)) trackEq
  have wireEq : wireTypes = wireCoinCount q fieldBits :=
    congrArg (fun d : ℕ => d * (4 * fieldBits + 1)) trackEq
  have rawEq : rawTypes = maskTypeCount q fieldBits W :=
    congrArg (fun n : ℕ => n * smudgingBits) scalarEq
  have formulaEq : formulas = encodedBitCount q fieldBits W (h + 1) := by
    change scalarPositions * openedWidth fieldBits W shares = _
    rw [scalarEq, ← sharesEq]
  have localEq : localChoices = LocalVariables.JLoc q fieldBits W := by
    change (1 + addressBits) * wireTypes + rawTypes = _
    rw [addressEq, wireEq, rawEq]
  have positionsEq : positionsPerEntry = matrixEntries * (1 + LocalVariables.JLoc q fieldBits W) :=
    congrArg (fun j : ℕ => matrixEntries * (1 + j)) localEq
  have triplesEq : triplesPerShare = (h + 1) ^ 3 - h ^ 3 := by
    change shares ^ 3 - (shares - 1) ^ 3 = _
    rw [← sharesEq, Nat.add_sub_cancel]
  have graphEq : formulaPaddingIndex S₀ + 2 = graphOrder := by
    change formulaPaddingIndex S₀ + 2 = 2 * S₀
    have positive : 0 < S₀ := Nat.two_pow_pos _
    unfold formulaPaddingIndex
    omega
  obtain ⟨slots, emissions⟩ := sharing_counts q fieldBits W h S₀ (Nat.two_pow_pos _)
  have emittedEq : emittedTemplates q fieldBits W h S₀ = templates := by
    change _ = formulas * matrixEntries * positionsPerEntry * (shares ^ 3 + shares * triplesPerShare)
    rw [formulaEq, positionsEq, triplesEq, ← sharesEq]
    exact emissions
  have typesEq : C.matrixTypes I =
      wireTypes + rawTypes + formulas * (graphOrder ^ 2 + matrixEntries * connectorEdges) := by
    change outputTypeCount q fieldBits W h S₀ =
      wireTypes + rawTypes + formulas *
        (graphOrder ^ 2 + matrixEntries * (2 * positionsPerEntry * triplesPerShare - 1))
    rw [outputTypeCount, wireEq, rawEq, formulaEq, positionsEq, triplesEq, slots]
    rfl
  have rootEq : C.rootColumns I = (templates + scalarPositions) * M ^ 2 := by
    change (Routing.M q * Routing.M q) * (emittedTemplates q fieldBits W h S₀ + AM q fieldBits) = _
    rw [matrixEq, emittedEq, scalarEq, pow_two]
    exact Nat.mul_comm _ _
  exact ⟨rfl, sharesEq, addressEq.symm, trackEq.symm, rfl, rfl, scalarEq.symm, rfl, wireEq.symm,
    rawEq.symm, formulaEq.symm, localEq.symm, graphEq, emittedEq, typesEq, rootEq⟩

/-- The record fields fixed by `FixedParameters`, expressed in the scheme's definitions. -/
theorem fixed_parameters_record_fields (main : MainConstruction) (shape : PublicShape)
    (B : SPRG.Family) (c : ℚ) {F : def_pairing} (P : PairingImplementation F) (jP i : ℕ)
    (fixed : main.FixedParameters B P c jP)
    (securityPos : 0 < shape.security) (outputPos : 0 < shape.outputs) (inputGe : 2 ≤ shape.inputs)
    (tier : i ∈ Finset.Icc 2 shape.inputs) {X : FECounts} (choice : X ∈ main.publicChoices shape i) :
    let C : Configuration := ⟨B, F, P, c, jP, Constants.ofMain main⟩
    let I := Instance.ofCompiler (main.dimensions shape) i
    X.levels.length = C.levels ∧
    X.levels.head?.map LevelCounts.keyColumns = some (C.rootColumns I) ∧
    X.padWidth = wB (C.scalarTapeWidth I) ∧
    X.aggregateColumns = AM (C.gridLog I) (C.scalarTapeWidth I) ∧
    X.outputTypes = C.matrixTypes I := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, atShape⟩ := fixed
  obtain ⟨_, _, byRecord, _⟩ := (atShape shape securityPos outputPos inputGe).2.1 i tier
  obtain ⟨levels, columns, pad, aggregate, types⟩ := byRecord X choice
  obtain ⟨depth, _, _, _, _, _, positions, padWidth, _, _, _, _, _, _, outputTypes, rootColumns⟩ :=
    compiler_fixed_parameter_counts main shape B c P jP i
  exact ⟨levels.trans depth.symm, columns.trans (congrArg some rootColumns.symm),
    pad.trans padWidth.symm, aggregate.trans positions.symm, types.trans outputTypes.symm⟩

end Obfuscation.FE1

end
