module

public import Obfuscation.Lib.TrackC.OneShareTape
public import Obfuscation.Lib.TrackC.OneShareTreeLaw
public import Obfuscation.Proofs.lem_triangular_mask
public import Obfuscation.Lib.TrackC.SharingSlotsLaw
import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
Outside Lean: `Mathlib.Data.Fin.Tuple.Basic` (`Fin.insertNth_apply_same`,
`Fin.insertNth_apply_succAbove`), `Mathlib.Data.Fin.SuccPred`
(`Fin.exists_succAbove_eq`, `Fin.castLE_injective`),
`Mathlib.Logic.Equiv.Fin.Basic` (`finProdFinEquiv`), `Mathlib.Algebra.BigOperators.Fin`
(`Fin.sum_univ_succAbove`), `CslibFrontier.Foundations.Data.BitString.ZModTwo`
(`BitString.bitEquiv`), `CslibFrontier.Probability.Product` (`pi_map`,
`pi_uniformOfFintype`), `Cslib.Probability.PMF` (`uniformOfFintype_map_equiv`), and
`Mathlib.Probability.ProbabilityMassFunction.Monad` (`PMF.bind_comm`),
and `Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.bind_map`).
The outside-input projection, uniform tape restriction and triangular-mask law
apply to the emission blocks.
-/

public section

namespace Obfuscation.Sharing

open Cslib.Probability.PMF (pi pi_map pi_uniformOfFintype uniformOfFintype uniformOfFintype_map_equiv)
open ExpGarbling LocalVariables OpenPower Routing
open scoped BigOperators

section

variable {q ellP W h S₀ XLen : ℕ}

private theorem middleAtom_congr {u : Fin (h + 1)} (t : Fin (JLoc q ellP W + 1)) (site : Site q)
    {first second : SharingInputShares XLen (h + 1)}
    {A A' : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q)}
    (atom : FormulaAtom (variableCount q ellP W (h + 1) XLen))
    (inputs : first u = second u)
    (slots : ∀ entry, localShareBit (slotPrefixFits q ellP W h S₀) A site u entry =
      localShareBit (slotPrefixFits q ellP W h S₀) A' site u entry) :
    sharingMiddleAtom first A site u t atom = sharingMiddleAtom second A' site u t atom := by
  cases atom with
  | constant b => rfl
  | «variable» i =>
    cases entry : variableEquiv q ellP W (h + 1) XLen i with
    | inl global => simp [sharingMiddleAtom, entry, inputs]
    | inr localEntry => simp [sharingMiddleAtom, entry, slots]

private theorem sharingEmitAt_congr_other {n h j : ℕ} {u : Fin (h + 1)}
    {left left' : Fin (h + 1) → FormulaSquare n}
    {mid mid' : Fin (h + 1) → Fin (j + 1) → FormulaSystem n}
    {right right' : Fin (h + 1) → Matrix (Fin (n + 2)) (Fin (n + 2)) (ZMod 2)}
    {pads pads' : Fin (h + 1) → TreeEdge (connectorLeafCount n h j) → ZMod 2}
    {p : SharingPosition n} {v : ScalarVertex n h j}
    (off : inTree u v = false)
    (leftEq : ∀ r, r ≠ u → left r = left' r)
    (midEq : ∀ r, r ≠ u → mid r = mid' r)
    (rightEq : ∀ r, r ≠ u → right r = right' r)
    (padsEq : ∀ r, r ≠ u → pads r = pads' r) :
    sharingEmitAt (sharingInitial left mid right p) pads v =
      sharingEmitAt (sharingInitial left' mid' right' p) pads' v := by
  have initial : sharingInitial left mid right p v = sharingInitial left' mid' right' p v := by
    cases v with
    | inl term =>
      obtain ⟨inner, r₁, r₂, r₃⟩ := term
      have h₁ : r₁ ≠ u := by rintro rfl; simp [inTree, mentions] at off
      have h₂ : r₂ ≠ u := by rintro rfl; simp [inTree, mentions] at off
      have h₃ : r₃ ≠ u := by rintro rfl; simp [inTree, mentions] at off
      simp only [sharingInitial, leftEq r₁ h₁, midEq r₂ h₂, rightEq r₃ h₃]
    | inr connector => rfl
  simp only [sharingEmitAt, initial]
  rw [Fin.sum_univ_succAbove _ u, Fin.sum_univ_succAbove _ u,
    connectorIncidence_off u (pads u) v off, connectorIncidence_off u (pads' u) v off]
  simp only [padsEq _ (Fin.succAbove_ne _ _)]

/-- A vertex off the selected tree reads only the retained shares. -/
theorem sharingEmit_offTree (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (X : def_bits XLen) (coins : SharingInputShares XLen h)
    (own : ShareArray (M q) (outputTypeCount q ellP W h S₀)) (cell : SharingCell (M q))
    (f : Fin (encodedBitCount q ellP W (h + 1))) (p : SharingPosition (formulaPaddingIndex S₀))
    (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) (off : inTree u v = false) :
    def_sharing data X coins (u.insertNth own outside) cell f p v =
      sharingOffTree data u (fun k => sharingInputSplit X coins (u.succAbove k)) outside cell f p v := by
  let output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q) := u.insertNth own outside
  let omitted := omittedArray u outside
  let shares := sharingInputSplit X coins
  let retained : SharingInputShares XLen (h + 1) :=
    u.insertNth (fun _ => 0) (fun k => shares (u.succAbove k))
  have outsideBits (r : Fin (h + 1)) (hr : r ≠ u) : output r = omitted r := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr
    simp [output, omitted, omittedArray]
  have outsideInputs (r : Fin (h + 1)) (hr : r ≠ u) : shares r = retained r := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr
    simp [retained]
  have outsideMask (r : Fin (h + 1)) (hr : r ≠ u) (p' : SharingPosition (formulaPaddingIndex S₀)) :
      maskAt output cell f r p' = maskAt omitted cell f r p' := by
    unfold maskAt slotBit
    rw [outsideBits r hr]
  unfold def_sharing sharingOffTree sharingEmit
  apply sharingEmitAt_congr_other (u := u) off
  · intro r ne
    change sharingLeft (maskAt output cell f) r = sharingLeft (maskAt omitted cell f) r
    funext i k
    unfold sharingLeft
    rw [outsideMask r ne]
  · intro r ne
    funext t i k
    apply middleAtom_congr
    · exact outsideInputs r ne
    · intro entry
      change localShareBit _ output _ r entry = localShareBit _ omitted _ r entry
      unfold localShareBit
      split
      · rfl
      · rw [outsideBits r ne]
  · intro r ne
    change sharingRight (maskAt output cell f) r = sharingRight (maskAt omitted cell f) r
    funext i k
    simp only [sharingRight, sharingShift, outsideMask r ne]
  · intro r ne
    funext e
    change edgeAt output cell f r p e = edgeAt omitted cell f r p e
    unfold edgeAt slotBit
    rw [outsideBits r ne]

private def zeroEdges : SelectedEdgeGrid q ellP W h S₀ := fun _ _ _ _ _ => false

variable (u : Fin (h + 1)) (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
  (wire : SelectedWireGrid q ellP) (words : MaskWordGrid q ellP W)
  (masks : SelectedFormulaGrid q ellP W h S₀)

private abbrev withEdges (edges : SelectedEdgeGrid q ellP W h S₀) :
    OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q) :=
  u.insertNth (selectedTape wire words masks edges) outside

private theorem maskAt_selectedTape (edges : SelectedEdgeGrid q ellP W h S₀)
    (cell : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀)) :
    maskAt (withEdges u outside wire words masks edges) cell f u p =
      bitValue (masks cell f (Fin.castLE (sharingPositionCount_le_maskBlock _) (finProdFinEquiv p))) := by
  simp [withEdges, maskAt, slotBit, selectedTape_formulaMask]

private theorem edgeAt_selectedTape (edges : SelectedEdgeGrid q ellP W h S₀)
    (cell : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀))
    (e : TreeEdge (connectorLeafCount (formulaPaddingIndex S₀) h (JLoc q ellP W))) :
    edgeAt (withEdges u outside wire words masks edges) cell f u p e =
      bitValue (edges f p e cell.2 cell.1) := by
  simp [withEdges, edgeAt, slotBit, selectedTape_edge]

private theorem localShareBit_selectedTape_congr (masks' : SelectedFormulaGrid q ellP W h S₀)
    (edges edges' : SelectedEdgeGrid q ellP W h S₀) (site : Site q) (r : Fin (h + 1))
    (entry : LocalVariable q ellP W (h + 1)) :
    localShareBit (slotPrefixFits q ellP W h S₀) (withEdges u outside wire words masks edges) site r entry =
    localShareBit (slotPrefixFits q ellP W h S₀) (withEdges u outside wire words masks' edges') site r entry := by
  unfold localShareBit
  obtain same | different := eq_or_ne r u
  · subst r
    cases entry with
    | inl pick =>
      obtain ⟨offset, typ⟩ := pick
      simp [shareRead, withEdges, selectedTape_wire]
    | inr pick =>
      obtain ⟨owner, typ⟩ := pick
      obtain ⟨⟨scalar, bit⟩, rfl⟩ := finProdFinEquiv.surjective typ
      by_cases ownerEq : u = owner
      · simp only [shareRead, ownerEq, ite_true, applyOffset, withEdges, Fin.insertNth_apply_same]
        exact (selectedTape_wordBit wire words masks edges ((site.row, site.column), scalar) bit).trans
          (selectedTape_wordBit wire words masks' edges' ((site.row, site.column), scalar) bit).symm
      · simp [shareRead, ownerEq]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq different
    split <;> simp [withEdges]

private theorem fieldAssignment_selectedTape_congr (masks' : SelectedFormulaGrid q ellP W h S₀)
    (edges edges' : SelectedEdgeGrid q ellP W h S₀) (site : Site q) (X : def_bits XLen) :
    fieldAssignment (slotPrefixFits q ellP W h S₀) (withEdges u outside wire words masks edges) site X =
    fieldAssignment (slotPrefixFits q ellP W h S₀) (withEdges u outside wire words masks' edges') site X := by
  funext i
  unfold fieldAssignment assignment
  split
  · rfl
  · rename_i entry h
    congr 2
    cases entry with
    | inl pick =>
      simp only [localValue, localShareBit_selectedTape_congr u outside wire words masks masks' edges edges']
    | inr pick => exact localShareBit_selectedTape_congr u outside wire words masks masks' edges edges' _ _ _

private theorem sharingEmit_selectedTape (data : SharingPublic q ellP W h S₀ XLen) (X : def_bits XLen)
    (coins : SharingInputShares XLen h) (edges : SelectedEdgeGrid q ellP W h S₀)
    (cell : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (p : SharingPosition (formulaPaddingIndex S₀)) (v : ScalarVertex (formulaPaddingIndex S₀) h (JLoc q ellP W)) :
    def_sharing data X coins (withEdges u outside wire words masks edges) cell f p v =
      def_sharing data X coins (withEdges u outside wire words masks zeroEdges) cell f p v +
        connectorIncidence u (fun e => bitValue (edges f p e cell.2 cell.1)) v := by
  let current := withEdges u outside wire words masks edges
  let base := withEdges u outside wire words masks zeroEdges
  have outsideSlots (r : Fin (h + 1)) (ne : r ≠ u) : current r = base r := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq ne
    simp [current, base, withEdges]
  have maskEq : maskAt current cell f = maskAt base cell f := by
    funext r pos
    obtain rfl | ne := eq_or_ne r u
    · rw [maskAt_selectedTape, maskAt_selectedTape]
    · unfold maskAt slotBit
      rw [outsideSlots r ne]
  have middleEq : ∀ (r : Fin (h + 1)) (t : Fin ((JLoc q ellP W) + 1))
      (atom : FormulaAtom (variableCount q ellP W (h + 1) XLen)),
      sharingMiddleAtom (sharingInputSplit X coins) current (gridSite cell.1 cell.2) r t atom =
      sharingMiddleAtom (sharingInputSplit X coins) base (gridSite cell.1 cell.2) r t atom :=
    fun r t atom => middleAtom_congr t _ atom rfl
      (localShareBit_selectedTape_congr u outside wire words masks masks edges zeroEdges _ r)
  have otherPad (r : Fin (h + 1)) (ne : r ≠ u) : edgeAt current cell f r p = edgeAt base cell f r p := by
    funext e
    unfold edgeAt slotBit
    rw [outsideSlots r ne]
  have ownPad : edgeAt current cell f u p = fun e => bitValue (edges f p e cell.2 cell.1) := by
    funext e
    exact edgeAt_selectedTape u outside wire words masks edges cell f p e
  have zeroPad : edgeAt base cell f u p = fun _ => 0 := by
    funext e
    exact edgeAt_selectedTape u outside wire words masks zeroEdges cell f p e
  unfold def_sharing sharingEmit sharingEmitAt
  change sharingInitial (sharingLeft (maskAt current cell f)) _ (sharingRight (maskAt current cell f)) p v +
    (∑ r, connectorIncidence r (edgeAt current cell f r p) v) = _
  rw [maskEq]
  simp only [current, base] at middleEq
  simp only [middleEq]
  rw [Fin.sum_univ_succAbove _ u, Fin.sum_univ_succAbove _ u, ownPad, zeroPad]
  have noIncidence : connectorIncidence u (fun _ => 0) v = 0 := by simp [connectorIncidence, incidence]
  simp only [otherPad _ (Fin.succAbove_ne _ _), noIncidence, zero_add]
  ac_rfl

end

private def formulaMaskOrdinal {n : ℕ} (i : SharingMaskIndex n) : Fin (sharingMaskBlock n) :=
  (finProdFinEquiv (sharingMaskPosition i)).castLE (sharingPositionCount_le_maskBlock n)

private theorem formulaMaskOrdinal_injective (n : ℕ) : Function.Injective (formulaMaskOrdinal (n := n)) := by
  intro i k equal
  exact sharingMaskPosition_injective n
    (finProdFinEquiv.injective (Fin.castLE_injective (sharingPositionCount_le_maskBlock n) equal))

private def maskedSystemFromTape {n : ℕ} (H : FormulaSystem n) (outside : SharingMaskIndex n → ZMod 2)
    (mask : Fin (sharingMaskBlock n) → Bool) : FormulaSystem n :=
  let read := fun i => bitValue (mask (formulaMaskOrdinal i)) + outside i
  triangularMask H (triangularMaskU (fun i => read (.inl i))) (triangularMaskShift (fun i => read (.inr i)))

private theorem maskedSystemFromTape_law {n : ℕ} (H : FormulaSystem n)
    (upper : FormulaUpperUnitriangular (formulaSystemLeft H)) (outside : SharingMaskIndex n → ZMod 2) :
    (uniformOfFintype (Fin (sharingMaskBlock n) → Bool)).map (maskedSystemFromTape H outside) =
      triangularMaskSimLaw n (formulaSolve H 0) := by
  let translate : (SharingMaskIndex n → Bool) ≃ (FormulaUpperTape n × FormulaShiftTape n) :=
    (Equiv.piCongrRight fun i => Cslib.BitString.bitEquiv.symm.toEquiv.trans
      (Equiv.addRight (outside i))).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have draw :
      (uniformOfFintype (Fin (sharingMaskBlock n) → Bool)).map
        (fun mask => translate (fun i => mask (formulaMaskOrdinal i))) =
      uniformOfFintype (FormulaUpperTape n × FormulaShiftTape n) := by
    rw [← uniformOfFintype_map_equiv translate, ← sharingUniform_restrict
      formulaMaskOrdinal (formulaMaskOrdinal_injective n), PMF.map_comp]
    rfl
  rw [← (triangularMask_laws upper).2]
  unfold triangularMaskLaw triangularMaskTapeLaw
  rw [← draw, PMF.map_comp]
  congr 1
  funext mask
  simp only [maskedSystemFromTape, bitValue_eq_bitEquiv]
  rfl

section

variable {q ellP W h S₀ XLen : ℕ}
  (data : SharingPublic q ellP W h S₀ XLen) (X : def_bits XLen) (u : Fin (h + 1))
  (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
  (wire : SelectedWireGrid q ellP) (words : MaskWordGrid q ellP W)

/-- The complete array with the given wire and word blocks and zero numerical-mask and edge blocks. -/
abbrev wireWordMatrix : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q) :=
  u.insertNth (selectedTape wire words (fun _ _ _ => false) (fun _ _ _ _ _ => false)) outside

private def fixedSystem (cell : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1))) :
    FormulaSystem (formulaPaddingIndex S₀) :=
  def_formula_system (data.formula cell f) (formulaPaddingIndex S₀) (data.fits cell f)
    (fieldAssignment (slotPrefixFits q ellP W h S₀) (wireWordMatrix u outside wire words) (gridSite cell.1 cell.2) X)

private def outsideFormulaMask (cell : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1)))
    (i : SharingMaskIndex (formulaPaddingIndex S₀)) : ZMod 2 :=
  ∑ r : Fin h, maskAt (omittedArray u outside) cell f (u.succAbove r) (sharingMaskPosition i)

private theorem sharingMaskedSystem_eq_fixedSystem (masks : SelectedFormulaGrid q ellP W h S₀)
    (cell : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1))) :
    sharingMaskedSystem data X (withEdges u outside wire words masks zeroEdges) cell f =
      maskedSystemFromTape (fixedSystem data X u outside wire words cell f)
        (outsideFormulaMask u outside cell f) (masks cell f) := by
  let current := withEdges u outside wire words masks zeroEdges
  have maskSum (i : SharingMaskIndex (formulaPaddingIndex S₀)) :
      (∑ r, maskAt current cell f r (sharingMaskPosition i)) =
        bitValue (masks cell f (formulaMaskOrdinal i)) + outsideFormulaMask u outside cell f i := by
    rw [Fin.sum_univ_succAbove _ u, maskAt_selectedTape u outside wire words masks zeroEdges,
      outsideFormulaMask]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp [maskAt, slotBit, current, withEdges, omittedArray]
  unfold sharingMaskedSystem
  simp only [fieldAssignment_selectedTape_congr u outside wire words masks (fun _ _ _ => false) zeroEdges zeroEdges]
  change triangularMask (fixedSystem data X u outside wire words cell f)
    (triangularMaskU fun i => ∑ r, maskAt current cell f r (sharingMaskPosition (.inl i)))
    (triangularMaskShift fun i => ∑ r, maskAt current cell f r (sharingMaskPosition (.inr i))) = _
  simp only [maskSum, maskedSystemFromTape]

private theorem fixedSystem_law (cell : SharingCell (M q)) (f : Fin (encodedBitCount q ellP W (h + 1))) :
    (uniformOfFintype (Fin (sharingMaskBlock (formulaPaddingIndex S₀)) → Bool)).map
      (maskedSystemFromTape (fixedSystem data X u outside wire words cell f) (outsideFormulaMask u outside cell f)) =
    triangularMaskSimLaw (formulaPaddingIndex S₀)
      (sharingTranscript data X (wireWordMatrix u outside wire words) cell f) := by
  have upper : FormulaUpperUnitriangular (formulaSystemLeft (fixedSystem data X u outside wire words cell f)) :=
    formulaSystem_upperUnitriangular ..
  rw [maskedSystemFromTape_law _ upper]
  exact congrArg (triangularMaskSimLaw (formulaPaddingIndex S₀)) (formulaSolve_formulaSystem_first ..)

private theorem sharingMaskedSystems_law :
    (uniformOfFintype (SelectedFormulaGrid q ellP W h S₀)).map
      (fun masks cell f => sharingMaskedSystem data X (withEdges u outside wire words masks zeroEdges) cell f) =
    pi fun cell => pi fun f =>
      triangularMaskSimLaw (formulaPaddingIndex S₀)
        (sharingTranscript data X (wireWordMatrix u outside wire words) cell f) := by
  simp_rw [sharingMaskedSystem_eq_fixedSystem]
  let raw := uniformOfFintype (Fin (sharingMaskBlock (formulaPaddingIndex S₀)) → Bool)
  let read cell f :=
    maskedSystemFromTape (fixedSystem data X u outside wire words cell f) (outsideFormulaMask u outside cell f)
  calc
    _ = (pi fun _ : SharingCell (M q) => pi fun _ : Fin (encodedBitCount q ellP W (h + 1)) => raw).map
        (fun masks cell f => read cell f (masks cell f)) := by simp only [pi_uniformOfFintype, raw, read]
    _ = _ := by
      rw [← pi_map
        (fun _ : SharingCell (M q) => pi fun _ : Fin (encodedBitCount q ellP W (h + 1)) => raw)
        (fun cell masks f => read cell f (masks f))]
      congr 1
      funext cell
      rw [← pi_map (fun _ : Fin (encodedBitCount q ellP W (h + 1)) => raw) (fun f => read cell f)]
      congr 1
      funext f
      exact fixedSystem_law data X u outside wire words cell f

/-- With wire bits and mask words fixed, the honest numerical emissions depend on
those tapes only through the opened integer words. -/
theorem selectedEmissions_law (opened : OpeningIndex q ellP → ℕ)
    (transcript : sharingTranscript data X (wireWordMatrix u outside wire words) =
      openingTranscript (W := W) (h := h) opened) :
    (uniformOfFintype (SelectedFormulaGrid q ellP W h S₀)).bind (fun masks =>
      (uniformOfFintype (SelectedEdgeGrid q ellP W h S₀)).bind fun edges =>
      (uniformOfFintype (SharingInputShares XLen h)).map fun coins =>
        def_sharing data X coins (u.insertNth (selectedTape wire words masks edges) outside)) =
    simulationFromOpening data u outside opened := by
  let inputLaw := uniformOfFintype (SharingInputShares XLen h)
  let maskLaw := uniformOfFintype (SelectedFormulaGrid q ellP W h S₀)
  let edgeLaw := uniformOfFintype (SelectedEdgeGrid q ellP W h S₀)
  let retained (coins : SharingInputShares XLen h) (k : Fin h) := sharingInputSplit X coins (u.succAbove k)
  let real (masks : SelectedFormulaGrid q ellP W h S₀) (edges : SelectedEdgeGrid q ellP W h S₀)
      (coins : SharingInputShares XLen h) :=
    def_sharing data X coins (withEdges u outside wire words masks edges)
  let systems (masks : SelectedFormulaGrid q ellP W h S₀) :=
    sharingMaskedSystem data X (withEdges u outside wire words masks zeroEdges)
  let fill (Z : SharingCell (M q) → Fin (encodedBitCount q ellP W (h + 1)) → FormulaSystem (formulaPaddingIndex S₀))
      (inputs : SharingInputShares XLen h) (edges : SelectedEdgeGrid q ellP W h S₀) :
      SharingView (M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h (JLoc q ellP W) :=
    let off := sharingOffTree data u inputs outside
    fun cell f p v => sharingFillTree u (Z cell f p.1 p.2) (off cell f p)
      (fun e => bitValue (edges f p e cell.2 cell.1)) v
  have edgeStep (coins : SharingInputShares XLen h) (masks : SelectedFormulaGrid q ellP W h S₀) :
      edgeLaw.map (fun edges => real masks edges coins) =
        edgeLaw.map (fill (systems masks) (retained coins)) := by
    let base := real masks zeroEdges coins
    let off := sharingOffTree data u (retained coins) outside
    have support (cell f p v) (missing : inTree u v = false) : base cell f p v = off cell f p v :=
      sharingEmit_offTree data u outside X coins (selectedTape wire words masks zeroEdges) cell f p v missing
    have total (cell f p) : ∑ v, base cell f p v = systems masks cell f p.1 p.2 :=
      congrArg (fun Z : FormulaSystem (formulaPaddingIndex S₀) => Z p.1 p.2)
        (sharingRecombine_eq_maskedSystem data X coins (withEdges u outside wire words masks zeroEdges) cell f)
    calc
      _ = edgeLaw.map (fun edges cell f p v =>
          base cell f p v + connectorIncidence u (fun e => bitValue (edges f p e cell.2 cell.1)) v) := by
        congr 1
        funext edges cell f p v
        exact sharingEmit_selectedTape u outside wire words masks data X coins edges cell f p v
      _ = _ := treeGrid_law u (systems masks) off base support total
  calc
    _ = maskLaw.bind (fun masks => inputLaw.bind (fun coins => edgeLaw.map (fun edges => real masks edges coins))) := by
      congr 1
      funext masks
      simp only [← PMF.bind_pure_comp]
      exact PMF.bind_comm _ _ _
    _ = inputLaw.bind (fun coins => maskLaw.bind (fun masks => edgeLaw.map (fun edges => real masks edges coins))) :=
      PMF.bind_comm _ _ _
    _ = inputLaw.bind (fun coins => (maskLaw.map systems).bind (fun Z => edgeLaw.map (fill Z (retained coins)))) := by
      simp only [PMF.bind_map, edgeStep]
      rfl
    _ = _ := by
      have law : maskLaw.map systems =
          pi fun cell => pi fun f =>
            triangularMaskSimLaw (formulaPaddingIndex S₀) (openingTranscript (W := W) (h := h) opened cell f) := by
        unfold systems maskLaw
        rw [sharingMaskedSystems_law data X u outside wire words, transcript]
      have shareLaw : inputLaw.map retained = uniformOfFintype (SharingInputShares XLen h) :=
        outsideInputsLaw_uniform u X
      simp only [law, simulationFromOpening]
      rw [← shareLaw, PMF.bind_map]
      rfl

end

end Obfuscation.Sharing

end
