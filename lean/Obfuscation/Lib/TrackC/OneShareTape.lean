module

public import Obfuscation.Lib.TrackC.OneShareCoins
public import Obfuscation.Lib.TrackC.OneShareOpening
public import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Uniform`
(`uniformOfFintype_bind_bind_equiv`), `CslibFrontier.Probability.IID`
(`PMF.piFin_const`, `PMF.piFin_map`, `PMF.iid_uniformOfFintype`), `Mathlib.Logic.Equiv.Fin.Basic`
(`finSumFinEquiv`, `finProdFinEquiv`), `Mathlib.Logic.Equiv.Prod`
(`Equiv.curry`, `Equiv.sumArrowEquivProdArrow`), `Cslib.Probability.PMF`
(`uniformOfFintype_map_equiv`), and `CslibFrontier.Foundations.Data.BitString.Basic`
(`Cslib.BitString.equivFin`).

The disjoint type blocks of the selected share are reindexed as independent
wire bits, mask words, formula-mask bits and connector-tree edge bits.
-/

public section

namespace Obfuscation.Sharing

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_bind_bind_equiv uniformOfFintype_map_equiv)
open ExpGarbling LocalVariables OpenPower Routing
open scoped BigOperators

abbrev FormulaMaskGrid (M a n : ℕ) :=
  SharingCell M → Fin a → Fin (sharingMaskBlock n) → Bool

abbrev MaskWordGrid (q ellP W : ℕ) := OpeningIndex q ellP → Fin (2 ^ maskWidth ellP W)

abbrev SelectedWireGrid (q ellP : ℕ) := ShareArray (M q) (wireCoinCount q ellP)

abbrev SelectedFormulaGrid (q ellP W h S₀ : ℕ) :=
  FormulaMaskGrid (M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀)

abbrev SelectedEdgeGrid (q ellP W h S₀ : ℕ) :=
  TreeCoinGrid (M q) (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h (JLoc q ellP W)

private def maskWordEquiv (q ellP W : ℕ) :
    ShareArray (M q) (maskTypeCount q ellP W) ≃ MaskWordGrid q ellP W where
  toFun tape i := Cslib.BitString.equivFin _ fun bit => tape (maskType i.2 bit) i.1.2 i.1.1
  invFun words typ col row :=
    let (scalar, bit) := finProdFinEquiv.symm typ
    (Cslib.BitString.equivFin _).symm (words ((row, col), scalar)) bit
  left_inv tape := by
    funext typ col row
    obtain ⟨⟨scalar, bit⟩, rfl⟩ := finProdFinEquiv.surjective typ
    simp [maskType]
  right_inv words := by
    funext i
    obtain ⟨⟨row, col⟩, scalar⟩ := i
    simp [maskType]

private def formulaMaskEquiv (M a n : ℕ) :
    (Fin a → Fin (sharingMaskBlock n) → Fin M → Fin M → Bool) ≃ FormulaMaskGrid M a n where
  toFun tape cell f slot := tape f slot cell.2 cell.1
  invFun tape f slot col row := tape (row, col) f slot
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev SelectedCoinIndex (q ellP W h S₀ : ℕ) :=
  (Fin (wireCoinCount q ellP) ⊕ Fin (maskTypeCount q ellP W)) ⊕
    (Fin (encodedBitCount q ellP W (h + 1)) × FormulaSlot (formulaPaddingIndex S₀) h (JLoc q ellP W))

private def selectedCoinIndex (q ellP W h S₀ : ℕ) :
    SelectedCoinIndex q ellP W h S₀ ≃ Fin (outputTypeCount q ellP W h S₀) :=
  (Equiv.sumCongr finSumFinEquiv
    ((Equiv.prodCongr (Equiv.refl _) (formulaSlotIndex _ _ _)).trans finProdFinEquiv)).trans finSumFinEquiv

private def selectedTapeEquiv (q ellP W h S₀ : ℕ) :
    ShareArray (M q) (outputTypeCount q ellP W h S₀) ≃
      (SelectedWireGrid q ellP × MaskWordGrid q ellP W) ×
      (SelectedFormulaGrid q ellP W h S₀ × SelectedEdgeGrid q ellP W h S₀) :=
  (Equiv.arrowCongr (selectedCoinIndex q ellP W h S₀).symm (Equiv.refl _)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
    Equiv.prodCongr
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (maskWordEquiv q ellP W)))
      ((Equiv.curry _ _ _).trans <|
        (Equiv.piCongrRight fun _ => (Equiv.sumArrowEquivProdArrow _ _ _).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))).trans <|
        (Equiv.arrowProdEquivProdArrow _ _ _).trans
          (Equiv.prodCongr (formulaMaskEquiv _ _ _) (Equiv.refl _)))

def selectedTape {q ellP W h S₀ : ℕ}
    (wire : SelectedWireGrid q ellP) (words : MaskWordGrid q ellP W)
    (formulaMasks : SelectedFormulaGrid q ellP W h S₀) (edges : SelectedEdgeGrid q ellP W h S₀) :
    ShareArray (M q) (outputTypeCount q ellP W h S₀) :=
  (selectedTapeEquiv q ellP W h S₀).symm ((wire, words), (formulaMasks, edges))

section

variable {q ellP W h S₀ : ℕ} (wire : SelectedWireGrid q ellP) (words : MaskWordGrid q ellP W)
  (formulaMasks : SelectedFormulaGrid q ellP W h S₀) (edges : SelectedEdgeGrid q ellP W h S₀)

theorem selectedTape_wire (typ : Fin (wireCoinCount q ellP)) (col row : Fin (M q)) :
    selectedTape wire words formulaMasks edges
      (typ.castLE ((Nat.le_add_right _ _).trans (slotPrefixFits q ellP W h S₀))) col row = wire typ col row := by
  exact congrArg (fun p => p.1.1 typ col row)
    ((selectedTapeEquiv q ellP W h S₀).apply_symm_apply ((wire, words), (formulaMasks, edges)))

theorem selectedTape_wordBit (i : OpeningIndex q ellP) (bit : Fin (maskWidth ellP W)) :
    selectedTape wire words formulaMasks edges (maskSlot (slotPrefixFits q ellP W h S₀) (maskType i.2 bit))
      i.1.2 i.1.1 = (Cslib.BitString.equivFin _).symm (words i) bit := by
  have equal := congrArg (fun p => (Cslib.BitString.equivFin _).symm (p.1.2 i) bit)
    ((selectedTapeEquiv q ellP W h S₀).apply_symm_apply ((wire, words), (formulaMasks, edges)))
  change (Cslib.BitString.equivFin _).symm
    (Cslib.BitString.equivFin _ fun k => selectedTape wire words formulaMasks edges
      (maskSlot (slotPrefixFits q ellP W h S₀) (maskType i.2 k)) i.1.2 i.1.1) bit = _ at equal
  simpa only [Equiv.symm_apply_apply] using equal

theorem selectedTape_formulaMask (cell : SharingCell (M q))
    (f : Fin (encodedBitCount q ellP W (h + 1))) (typ : Fin (sharingMaskBlock (formulaPaddingIndex S₀))) :
    selectedTape wire words formulaMasks edges (formulaSlot f (.inl typ)) cell.2 cell.1 =
      formulaMasks cell f typ :=
  congrArg (fun p => p.2.1 cell f typ)
    ((selectedTapeEquiv q ellP W h S₀).apply_symm_apply ((wire, words), (formulaMasks, edges)))

theorem selectedTape_edge (cell : SharingCell (M q))
    (f : Fin (encodedBitCount q ellP W (h + 1))) (p : SharingPosition (formulaPaddingIndex S₀))
    (e : TreeEdge (connectorLeafCount (formulaPaddingIndex S₀) h (JLoc q ellP W))) :
    selectedTape wire words formulaMasks edges (formulaSlot f (.inr (p, e))) cell.2 cell.1 =
      edges f p e cell.2 cell.1 :=
  congrArg (fun tapes => tapes.2.2 f p e cell.2 cell.1)
    ((selectedTapeEquiv q ellP W h S₀).apply_symm_apply ((wire, words), (formulaMasks, edges)))

end

theorem selectedTape_bind {α : Type} {q ellP W h S₀ : ℕ}
    (kernel : ShareArray (M q) (outputTypeCount q ellP W h S₀) → PMF α) :
    (uniformOfFintype _).bind kernel =
      (uniformOfFintype (SelectedWireGrid q ellP)).bind fun wire =>
      (uniformOfFintype (MaskWordGrid q ellP W)).bind fun words =>
      (uniformOfFintype (SelectedFormulaGrid q ellP W h S₀)).bind fun formulaMasks =>
      (uniformOfFintype (SelectedEdgeGrid q ellP W h S₀)).bind fun edges =>
        kernel (selectedTape wire words formulaMasks edges) := by
  classical
  rw [← uniformOfFintype_bind_bind_equiv (selectedTapeEquiv q ellP W h S₀).symm]
  rw [← uniformOfFintype_bind_bind_equiv (Equiv.refl
    ((SelectedWireGrid q ellP) × (MaskWordGrid q ellP W)))]
  congr 1 with wire : 1
  congr 1 with words : 1
  exact (uniformOfFintype_bind_bind_equiv (Equiv.refl
    (SelectedFormulaGrid q ellP W h S₀ × SelectedEdgeGrid q ellP W h S₀)) _).symm

section

variable {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
  (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
  (wire : SelectedWireGrid q ellP) (words : MaskWordGrid q ellP W)
  (formulaMasks : SelectedFormulaGrid q ellP W h S₀) (edges : SelectedEdgeGrid q ellP W h S₀)

/-- With the other shares fixed, the garbled exponents depend only on the wire-coin block. -/
theorem scalarExponents_selectedTape {n o : ℕ} (layout : Layout q n o) (x : def_bits n)
    (rawB : def_bits (NB ellP)) (words' : MaskWordGrid q ellP W)
    (masks' : SelectedFormulaGrid q ellP W h S₀) (edges' : SelectedEdgeGrid q ellP W h S₀) :
    scalarExponents layout x rawB (u.insertNth (selectedTape wire words formulaMasks edges) outside) =
    scalarExponents layout x rawB (u.insertNth (selectedTape wire words' masks' edges') outside) := by
  let first : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q) :=
    u.insertNth (selectedTape wire words formulaMasks edges) outside
  let second : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (M q) :=
    u.insertNth (selectedTape wire words' masks' edges') outside
  let reserve : wireCoinCount q ellP ≤ outputTypeCount q ellP W h S₀ :=
    (Nat.le_add_right _ _).trans (slotPrefixFits q ellP W h S₀)
  have own : ∀ (r : Fin (h + 1)) (v : Position q) (k : Fin (wireCoinWidth ellP)),
      shareWireCoin first reserve r v k = shareWireCoin second reserve r v k := by
    intro r v k
    obtain rfl | different := eq_or_ne r u
    · simp [shareWireCoin, first, second, selectedTape_wire]
    · obtain ⟨index, rfl⟩ := Fin.exists_succAbove_eq different
      simp [shareWireCoin, first, second]
  unfold scalarExponents transcriptExponent
  change (fun i : OpeningIndex q ellP => scalarExponent layout (wireCoins first reserve) x rawB
    (gridSite i.1.1 i.1.2) i.2) = _
  have equal : wireCoins first reserve = wireCoins second reserve := by
    funext v k
    simp only [wireCoins, own]
  rw [equal]

/-- The selected word is precisely the additional integer in the aggregate mask. -/
theorem maskValue_selectedTape (i : OpeningIndex q ellP) :
    maskValue (ellP := ellP) (W := W)
      (maskWords (u.insertNth (selectedTape wire words formulaMasks edges) outside) i) =
    maskValue (ellP := ellP) (W := W) (maskWords (omittedArray u outside) i) + (words i).val := by
  unfold maskValue
  rw [Fin.sum_univ_succAbove _ u, Fin.sum_univ_succAbove _ u]
  have selected :
      maskWords (u.insertNth (selectedTape wire words formulaMasks edges) outside) i u =
        (Cslib.BitString.equivFin _).symm (words i) := by
    funext bit
    simp [maskWords, readMaskWord, gridSite_column, gridSite_row, selectedTape_wordBit]
  have empty : maskWords (omittedArray u outside) i u = fun _ => false := by
    funext bit
    simp [maskWords, readMaskWord, omittedArray]
  have retained (v : Fin h) :
      maskWords (u.insertNth (selectedTape wire words formulaMasks edges) outside) i (u.succAbove v) =
        maskWords (omittedArray u outside) i (u.succAbove v) := by
    funext bit
    simp [maskWords, readMaskWord, omittedArray]
  rw [selected, empty]
  simp only [retained]
  have zero : unsigned (fun _ : Fin (maskWidth ellP W) => false) = 0 := by simp [unsigned]
  simp only [zero, zero_add, unsigned, Equiv.apply_symm_apply]
  exact Nat.add_comm _ _

end

/-- Reindex the independent mask words by their main-scalar addresses. -/
theorem trueOpeningLaw_eq_wordGrid {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀))
    (exponents : OpeningIndex q ellP → ℕ) :
    trueOpeningLaw u outside exponents =
      (uniformOfFintype (MaskWordGrid q ellP W)).map fun words i =>
        maskValue (ellP := ellP) (W := W) (maskWords (omittedArray u outside) i) +
          exponents i + (words i).val := by
  let index := openingIndex q ellP
  let reindex := Equiv.arrowCongr index.symm (Equiv.refl (Fin (2 ^ maskWidth ellP W)))
  have uniform := uniformOfFintype_map_equiv reindex
  simp only [trueOpeningLaw]
  rw [Cslib.Probability.PMF.piFin_map, Cslib.Probability.PMF.piFin_const,
    Cslib.Probability.PMF.iid_uniformOfFintype, ← uniform, PMF.map_comp, PMF.map_comp]
  congr 1
  funext words i
  simp [reindex, index]

end Obfuscation.Sharing

end
