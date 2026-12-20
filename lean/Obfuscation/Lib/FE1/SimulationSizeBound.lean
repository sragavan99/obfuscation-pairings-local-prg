module

public import Obfuscation.Lib.FE1.SimulationRootCircuit
public import Obfuscation.Lib.FE1.GarblingChallengeProcessor
public import Obfuscation.Lib.FE1.FairWidthCircuit
public import Obfuscation.Defs.FE1.Configuration
import Obfuscation.Lib.FE1.PublicWorkWidthRates
import Obfuscation.Proofs.lem_short_side
import Obfuscation.Lib.FE1.PublicWorkDimensionBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
Outside Lean: cslib-frontier `PolyBounded.of_forall_le`, `PolyBounded.add`,
`PolyBounded.mul`, `PolyBounded.pow` and `PolyBounded.exists_polynomial`,
and Mathlib finite cardinality identities (`Fintype.card_congr`, `Fintype.card_sum`,
`Fintype.card_prod`, `Fintype.card_le_of_injective`).
Checks one size polynomial for the honest and simulated root processing and
for the garbling challenge prefix, fixed by the configuration before the
instance and all advice.
-/

public noncomputable section

namespace Obfuscation.FE1

open Sharing Routing ExpGarbling OpenPower LocalVariables Turing.MultiTapeTM

private theorem simUpper_card_le (n : ℕ) : Fintype.card (SimUpperPosition n) ≤ (n + 1) * (n + 1) := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective (Subtype.val : SimUpperPosition n → Fin (n + 1) × Fin (n + 1)) Subtype.val_injective

private theorem simTapeWidth_le (q ellP W h S₀ XLen : ℕ) :
    let n := formulaPaddingIndex S₀
    let a := encodedBitCount q ellP W (h + 1)
    let j := JLoc q ellP W
    simTapeWidth q ellP W h S₀ XLen ≤
      simOpeningCount q ellP * maskWidth ellP W + (h * XLen +
        (M q * M q * (a * ((n + 1) * (n + 1) + n)) +
          a * ((n + 1) * (n + 2) * (Fintype.card (TreeEdge (connectorLeafCount n h j)) * (M q * M q))))) := by
  dsimp only
  change Fintype.card ((OpeningIndex q ellP × Fin (maskWidth ellP W)) ⊕
    ((Fin h × Fin XLen) ⊕ (SimFormulaCoordinate (M q) (encodedBitCount q ellP W (h + 1))
      (formulaPaddingIndex S₀) ⊕ SimEdgeCoordinate (M q) (encodedBitCount q ellP W (h + 1))
        (formulaPaddingIndex S₀) h (JLoc q ellP W)))) ≤ _
  have hIndex : Fintype.card (OpeningIndex q ellP) = simOpeningCount q ellP := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (openingIndex q ellP)
  simp only [SimFormulaCoordinate, SimEdgeCoordinate, SharingCell, SharingPosition,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hIndex]
  gcongr
  exact simUpper_card_le _

private theorem simEmissionWidth_eq (q ellP W h S₀ : ℕ) :
    simEmissionWidth q ellP W h S₀ = (M q * M q) * emittedTemplates q ellP W h S₀ := by
  simpa only [Fintype.card_fin] using Fintype.card_congr
    ((Equiv.prodCongr finProdFinEquiv (emissionOrdinal q ellP W h S₀)).trans finProdFinEquiv)

/-- The full garbling prefix includes the width change, the disclosure
simulation, the one-share simulation and the conversion to root powers. -/
@[expose] def garblingPrefixCost (F : def_pairing) (κ q ellP W h S₀ XLen : ℕ) : ℕ :=
  garblingDisclosureCircuitSize F κ q ellP + garblingSimRootSize F κ q ellP W h S₀ XLen +
    (fairWidthCircuitSize F κ (wB ellP) ellP (some .two) + c_bilateral_projection F κ 3)

set_option maxRecDepth 2048 in
/-- A single polynomial bounds both root processors and the garbling prefix. -/
theorem exists_rootReductionReserve (C : Configuration) (valid : C.Valid) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I →
      let F := C.pairing
      let κ := C.groupIndex I
      let q := C.gridLog I
      let ellP := C.scalarTapeWidth I
      let W := C.groupW I
      let h := C.sharingIndex I
      let S₀ := C.formulaBound I
      let XLen := C.extendedWidth I
      let cap := reserve.eval (I.innerY C.generator C.compression C.constants)
      simEncodedSizeBudget F κ q ellP W h S₀ XLen ≤ cap ∧
      honestRootPowersCost F κ q ellP W h S₀ ≤ cap ∧
      garblingPrefixCost F κ q ellP W h S₀ XLen ≤ cap := by
  let Shape := { I : Instance // C.ValidInstance I }
  let Y (s : Shape) := s.1.innerY C.generator C.compression C.constants
  by_cases hShape : Nonempty Shape
  · obtain ⟨witness⟩ := hShape
    have hc := witness.2.2.2.2.2.2.1
    have hfloor := witness.2.2.2.2.2.2.2.1
    have hH := witness.2.2.2.2.2.2.2.2
    let H := C.constants.functionRootDegree
    obtain ⟨E, _, short⟩ := lem_short_side C.generator C.compression C.constants.capacityFloor
      C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hc hfloor valid.2.2.1
    obtain ⟨A, _, short⟩ := short H hH
    obtain ⟨d, units⟩ := publicWork_unit_bound C.generator C.compression C.constants.capacityFloor
      C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hc hfloor valid.2.2.1
    obtain ⟨U, _, units⟩ := units H hH
    have shortAt (s : Shape) := short s.val s.2.1 s.2.2.1 s.2.2.2.1
    let q (s : Shape) := C.gridLog s.val
    let ellP (s : Shape) := C.scalarTapeWidth s.val
    let W (s : Shape) := C.groupW s.val
    let h (s : Shape) := C.sharingIndex s.val
    let S₀ (s : Shape) := C.formulaBound s.val
    let XLen (s : Shape) := C.extendedWidth s.val
    let κ (s : Shape) := C.groupIndex s.val
    let F := C.pairing
    let n (s : Shape) := formulaPaddingIndex (S₀ s)
    let a (s : Shape) := encodedBitCount (q s) (ellP s) (W s) (h s + 1)
    let j (s : Shape) := JLoc (q s) (ellP s) (W s)
    let L (s : Shape) := openedWidth (ellP s) (W s) (h s + 1)
    let T (s : Shape) := Fintype.card (TreeEdge (connectorLeafCount (n s) (h s) (j s)))
    let V (s : Shape) := Fintype.card (ScalarVertex (n s) (h s) (j s))
    let ECount (s : Shape) := emittedTemplates (q s) (ellP s) (W s) (h s) (S₀ s)
    let K (m : ℕ) : PolyBounded Y (fun _ => m) := PolyBounded.const m
    have supply {D : ℕ} {f : Shape → ℕ} (coeff : ℕ) (bound : ∀ s, f s ≤ coeff * Y s ^ D) : PolyBounded Y f :=
      ((K coeff).mul ((PolyBounded.self (size := Y)).pow D)).mono bound
    have hUnit : PolyBounded Y (fun s => publicWorkUnit C s.val) := supply U (fun s => units s.val s.property)
    have hMatrix : PolyBounded Y (fun s => M (q s)) := supply 1 (fun s => by
      simpa only [one_mul] using publicWork_matrixSide_le C s.val s.property)
    have hShares : PolyBounded Y (fun s => h s + 1) :=
      hUnit.mono (fun s => le_publicWorkUnit (C := C) (I := s.val) (by simp [h, publicWorkUnits]))
    have hIndex : PolyBounded Y h := hShares.mono (fun _ => Nat.le_succ _)
    have hExtended : PolyBounded Y XLen :=
      hUnit.mono (fun s => le_publicWorkUnit (C := C) (I := s.val) (by simp [XLen, publicWorkUnits]))
    have hPad : PolyBounded Y (fun s => wB (ellP s)) :=
      hUnit.mono (fun s => le_publicWorkUnit (C := C) (I := s.val) (by simp [ellP, publicWorkUnits]))
    have hDescription : PolyBounded Y (fun s => F.descriptionLength (κ s)) :=
      hUnit.mono (fun s => (publicWork_groupResource_le (I := s.val) valid).1)
    have hElement (side) : PolyBounded Y (fun s => F.elementLength side (κ s)) :=
      hUnit.mono (fun s => (publicWork_groupResource_le (I := s.val) valid).2 side)
    have hResidue : PolyBounded Y (fun s => F.scalarLength (κ s)) := hUnit.mono (fun s =>
      ((valid.2.1.2.2.2.2.2.2.1 (κ s)).2.2.2.1).trans
        (le_publicWorkUnit (C := C) (I := s.val) (by simp [κ, publicWorkUnits])))
    have hTapeWidth : PolyBounded Y ellP :=
      hUnit.mono (fun s => le_publicWorkUnit (C := C) (I := s.val) (by simp [ellP, publicWorkUnits]))
    have hGate : PolyBounded Y (fun s => F.gateBound (κ s)) := hUnit.mono (fun s =>
      ((valid.2.1.2.2.2.2.2.2.1 (κ s)).2.1).trans
        (le_publicWorkUnit (C := C) (I := s.val) (by simp [κ, publicWorkUnits])))
    have hScalar : PolyBounded Y (fun s => AM (q s) (ellP s)) := supply A (fun s =>
      (shortAt s).2.2.2.1 _ List.mem_cons_self)
    have hMask : PolyBounded Y (fun s => maskWidth (ellP s) (W s)) := supply A (fun s =>
      (shortAt s).2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    have hOpen : PolyBounded Y L := supply A (fun s =>
      by
        dsimp only [L, h]
        rw [Instance.sharingIndex_succ]
        exact (shortAt s).2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    have hFormula : PolyBounded Y a := supply A (fun s =>
      by
        dsimp only [a, h]
        rw [Instance.sharingIndex_succ]
        exact (shortAt s).2.2.2.2.1 _ List.mem_cons_self)
    have hLocal : PolyBounded Y j := supply A (fun s =>
      (shortAt s).2.2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hn : PolyBounded Y n := (supply A (fun s =>
        (shortAt s).2.2.2.2.2.2.1 _ List.mem_cons_self)).mono (fun s =>
          (Nat.sub_le (2 * S₀ s) 2).trans (shortAt s).2.2.2.2.2.1)
    have hEmitCount : PolyBounded Y ECount := supply A (fun s =>
      (shortAt s).2.2.2.2.2.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hPosition := (hn.add (K 1)).mul (hn.add (K 2))
    have hInner : PolyBounded Y (fun s => innerCount (n s) (j s)) := hPosition.mul (hLocal.add (K 1))
    have hMentions : PolyBounded Y (fun s => mentioningCount (h s)) :=
      (hShares.pow 3).mono (fun s => Nat.sub_le ..)
    have hLeaf : PolyBounded Y (fun s => connectorLeafCount (n s) (h s) (j s)) := hInner.mul hMentions
    have hTree : PolyBounded Y T := (hLeaf.add hLeaf).mono (fun s => by
      have hf := Fintype.card_congr (treeEdgeIndex (connectorLeafCount (n s) (h s) (j s)))
      rw [Fintype.card_fin] at hf
      change Fintype.card (TreeEdge (connectorLeafCount (n s) (h s) (j s))) ≤ _
      rw [hf, treeEdgeCount]
      exact Nat.add_le_add_left (Nat.sub_le ..) _)
    have hVertex : PolyBounded Y V := ((hInner.mul (hShares.pow 3)).add (hShares.mul hLeaf)).mono (fun s => by
      have hf := Fintype.card_congr (scalarVertexOrdinal (n s) (h s) (j s))
      rw [Fintype.card_fin, scalarVertexCount] at hf
      exact hf.le)
    have hCount : PolyBounded Y (fun s => simOpeningCount (q s) (ellP s)) := (hMatrix.mul hMatrix).mul hScalar
    have hEmit : PolyBounded Y (fun s => simEmissionWidth (q s) (ellP s) (W s) (h s) (S₀ s)) :=
      ((hMatrix.mul hMatrix).mul hEmitCount).mono (fun s => (simEmissionWidth_eq ..).le)
    have hWords : PolyBounded Y (fun s => simMaskPowerWidth F (κ s) (q s) (ellP s)) := hCount.mul (hElement .two)
    have hDisclosure : PolyBounded Y (fun s => simDisclosureWidth F (κ s) (q s) (ellP s)) :=
      hWords.add ((K 2).mul (hPad.mul (hElement .two)))
    have hInput : PolyBounded Y (fun s => simGroupInputWidth F (κ s) (q s) (ellP s)) := hDescription.add hDisclosure
    have hView : PolyBounded Y (fun s => simViewWidth F (κ s) (q s) (ellP s) (W s) (h s) (S₀ s)) :=
      hDisclosure.add (hEmit.add hWords)
    have hEmitGate : PolyBounded Y (fun s => simEmissionGateBound (q s) (ellP s) (W s) (h s) (S₀ s)) :=
      (((K 64).add ((hn.add (K 1)).mul (K 19))).add (hVertex.mul (K 30))).add (hTree.mul (K 32))
    have hTape : PolyBounded Y (fun s => simTapeWidth (q s) (ellP s) (W s) (h s) (S₀ s) (XLen s)) := by
      have hUpper := ((hn.add (K 1)).mul (hn.add (K 1))).add hn
      have hForm := (hMatrix.mul hMatrix).mul (hFormula.mul hUpper)
      have hEdge := hFormula.mul (hPosition.mul (hTree.mul (hMatrix.mul hMatrix)))
      exact ((hCount.mul hMask).add ((hIndex.mul hExtended).add (hForm.add hEdge))).mono (fun s => simTapeWidth_le ..)
    have hArithmetic := (((K 3).add ((K 63).mul ((hOpen.add (K 1)).pow 2))).add ((K 3).mul hGate)).add
      (hOpen.mul (((K 9).mul (hElement .two)).add (K 3)))
    have hOperations := (((K 2).mul (hOpen.add (K 1))).mul hCount).mul hGate
    have hBudget : PolyBounded Y (fun s =>
        simEncodedSizeBudget F (κ s) (q s) (ellP s) (W s) (h s) (S₀ s) (XLen s)) :=
      ((((hInput.add hTape).add ((K 2).mul hView)).add (hEmit.mul hEmitGate)).add
        (hCount.mul hArithmetic)).add hOperations
    have hU : PolyBounded Y (fun s => quadProcessorUnit F (κ s)) :=
      hGate.add ((K 1024).mul ((hResidue.add (K 1)).pow 4))
    have hRoot : PolyBounded Y (fun s => rootColumnCount (q s) (ellP s) (W s) (h s) (S₀ s)) :=
      (hMatrix.mul hMatrix).mul (hEmitCount.add hScalar)
    have hDraw {w : Shape → ℕ} (hw : PolyBounded Y w) :
        PolyBounded Y (fun s => rootWordDrawCost F (κ s) (w s)) :=
      hGate.add (hResidue.add (hw.mul (((K 22).mul (hResidue.add (K 1))).add (K 3))))
    have hHonest : PolyBounded Y (fun s => honestRootPowersCost F (κ s) (q s) (ellP s) (W s) (h s) (S₀ s)) :=
      (((K 2).mul hPad).mul ((hTapeWidth.add (hDraw hTapeWidth)).add ((K 2).mul hU))).add
        (hRoot.mul ((((K 316).add ((K 4).mul hU)).add ((K 4).mul (hElement .two))).add
          ((hShares.mul ((hDraw hMask).add hU)).add ((K 2).mul hU))))
    have hMatrixPowers : PolyBounded Y (fun s => groupMatrixLength F (κ s) .two 2 (wB (ellP s))) :=
      ((K 2).mul hPad).mul (hElement .two)
    have hRootWidth : PolyBounded Y (fun s => rootPowerInputWidth F (κ s) (q s) (ellP s) (W s) (h s) (S₀ s)) :=
      hDescription.add (hMatrixPowers.add (hRoot.mul (hElement .two)))
    have hCellScalars : PolyBounded Y (fun s => siteCount (q s) * AM (q s) (ellP s)) :=
      hCount.mono (fun s => by rw [siteCount_eq])
    have hGarbleWidth : PolyBounded Y (fun s => garblingViewLength F (κ s) (q s) (ellP s)) :=
      hDescription.add (hMatrixPowers.add (hCellScalars.mul (hElement .two)))
    have hTwoRootWidth := (K 2).mul hRootWidth
    have hRootConversion : PolyBounded Y (fun s => simRootConversionGates F (κ s) (q s) (ellP s) (W s) (h s) (S₀ s)) :=
      hRoot.mul (((K 4).mul hU).add ((K 4).mul (hElement .two)))
    have hGarbleSim : PolyBounded Y (fun s => garblingSimRootSize F (κ s) (q s) (ellP s) (W s) (h s) (S₀ s) (XLen s)) :=
      ((hBudget.add (K 2)).add (hGarbleWidth.add hTwoRootWidth)).add
        (((hDescription.add hView).add hTwoRootWidth).add ((K 3).mul (hRootConversion.add (K 1))))
    have hChallenge : PolyBounded Y (fun s => mddhLength F (κ s) .two 2 (wB (ellP s)) 1) :=
      (hDescription.add (hMatrixPowers.add ((hPad.mul (K 1)).mul (hElement .two)))).mono (fun s => by
        unfold mddhLength
        change _ ≤ F.descriptionLength (κ s) +
          (groupMatrixLength F (κ s) .two 2 (wB (ellP s)) + groupMatrixLength F (κ s) .two (wB (ellP s)) 1)
        unfold groupMatrixLength
        rw [Nat.mul_comm (wB (ellP s)) 2]
        exact le_rfl)
    have hGarbleDraw : PolyBounded Y (fun s => garblingDrawCost F (κ s) (ellP s)) :=
      hTapeWidth.add (hDraw hTapeWidth) |>.mono (fun s => by simp only [garblingDrawCost, Nat.add_assoc, le_refl])
    have hGarbleScalar : PolyBounded Y (fun s => garblingScalarCost F (κ s) (ellP s)) :=
      ((K 6).mul (((K 2).mul hGarbleDraw).add ((K 6).mul hU))).add ((K 5).mul hU)
    have hDisclosureCircuit : PolyBounded Y (fun s => garblingDisclosureCircuitSize F (κ s) (q s) (ellP s)) :=
      (hChallenge.add ((K 2).mul hGarbleWidth)).add ((K 3).mul ((hCellScalars.mul hGarbleScalar).add (K 1)))
    have hBaseWidth : PolyBounded Y (fun s => widthChallengeLength F (κ s) 3 (some .two)) :=
      hDescription.add (((K 6).mul (hElement .two)).add ((K 3).mul (hElement .two)))
    have hWidthDraw : PolyBounded Y (fun s => quadOrderTapeGateCost F (κ s) (ellP s)) :=
      hGarbleDraw.mono (fun s => by rfl)
    have hWidthEntry : PolyBounded Y (fun s => fairWidthEntryGates F (κ s) (ellP s)) :=
      ((K 3).mul (hWidthDraw.add ((K 2).mul hU))).add hU
    have hWidthLift : PolyBounded Y (fun s => fairWidthCircuitSize F (κ s) (wB (ellP s)) (ellP s) (some .two)) :=
      (hBaseWidth.add ((K 2).mul hChallenge)).add
        ((K 3).mul ((((K 6).mul hPad).mul hWidthEntry).add (K 2)))
    have hProjection : PolyBounded Y (fun s => c_bilateral_projection F (κ s) 3) :=
      hDescription.add ((((K 6).mul (hElement .one)).add ((K 3).mul (hElement .one))).add
        (((K 6).mul (hElement .two)).add ((K 3).mul (hElement .two))))
    have hPrefix : PolyBounded Y (fun s => garblingPrefixCost F (κ s) (q s) (ellP s) (W s) (h s) (S₀ s) (XLen s)) :=
      (hDisclosureCircuit.add hGarbleSim).add (hWidthLift.add hProjection)
    obtain ⟨reserve, bound⟩ := ((hBudget.add hHonest).add hPrefix).exists_polynomial
    refine ⟨reserve, fun I shape => ?_⟩
    dsimp only
    have hBound := bound ⟨I, shape⟩
    exact ⟨(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hBound),
      (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hBound), (Nat.le_add_left _ _).trans hBound⟩
  · exact ⟨0, fun I shape => False.elim (hShape ⟨⟨I, shape⟩⟩)⟩

/-- The one-share circuit bound uses one polynomial in Y for every description,
circuit, index tuple, chosen share and array. -/
theorem exists_simulationSizeReserve (C : Configuration) (valid : C.Valid) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I →
      simEncodedSizeBudget C.pairing (C.groupIndex I) (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I) (C.extendedWidth I) ≤
          reserve.eval (I.innerY C.generator C.compression C.constants) := by
  obtain ⟨R, hR⟩ := exists_rootReductionReserve C valid
  exact ⟨R, fun I hs => (hR I hs).1⟩

end Obfuscation.FE1

end
