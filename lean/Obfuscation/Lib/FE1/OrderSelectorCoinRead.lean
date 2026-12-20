module

public import Obfuscation.Lib.FE1.OrderSelectorResidues
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `BitString.blocksEquiv`, `BitString.equivFin`
and `PMF.uniformOfFintype_map_equiv`, Mathlib's `Equiv.curry`, `Equiv.arrowCongr`,
`Fin.appendEquiv`, `finProdFinEquiv` and `finTwoArrowEquiv`.
Checks the native selector shift and weight reads and their conditional law
when the mask coordinates are fixed in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1.SelectionInstructions

open Cslib.Probability

variable {F : def_pairing} {κ width : ℕ} (node : SelectionInstructions)

private theorem shiftWidth_eq : node.shiftWidth = (node.triples * 2) * node.digitWidth := by
  unfold SelectionInstructions.shiftWidth
  ring

private def shiftBlocks : def_bits node.shiftWidth ≃ (Fin (node.triples * 2) → def_bits node.digitWidth) :=
  (Equiv.cast (congrArg def_bits (shiftWidth_eq node))).trans Cslib.BitString.blocksEquiv

private def shiftIndex : node.Omission × Fin 2 ≃ Fin (node.triples * 2) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 2))).trans finProdFinEquiv

private theorem shiftIndex_val (pair : node.Omission) (side : Fin 2) :
    (shiftIndex node (pair, side)).val = (pair.1.val * node.matchings + pair.2.val) * 2 + side.val := by
  change (finProdFinEquiv (finProdFinEquiv pair, side)).val = _
  simp only [finProdFinEquiv_apply_val]
  ring

private def shiftEquiv : def_bits node.shiftWidth ≃ (node.Omission → SelectorGuess node.matchingCap) :=
  let digit := Cslib.BitString.equivFin node.digitWidth
  (shiftBlocks node).trans ((Equiv.arrowCongr (shiftIndex node).symm (Equiv.refl _)).trans
    ((Equiv.curry node.Omission (Fin 2) (def_bits node.digitWidth)).trans
      (Equiv.piCongrRight fun _ => (finTwoArrowEquiv _).trans (Equiv.prodCongr digit digit))))

private theorem ofFn_cast {a b : ℕ} (h : a = b) (bits : def_bits a) :
    List.ofFn (Equiv.cast (congrArg def_bits h) bits) = List.ofFn bits := by
  cases h
  rfl

private theorem shiftRead {old next : F.Desc κ} (draws : SelectorTapeDraws F κ old next node)
    (pair : node.Omission) (side : Fin 2) :
    tapeWord node.digitWidth (({node with tapeStart := 0} : SelectionInstructions).shiftStart pair side)
      (packSelectorTape width draws) = shiftBlocks node draws.1 (shiftIndex node (pair, side)) := by
  let j := shiftIndex node (pair, side)
  have addr : (({node with tapeStart := 0} : SelectionInstructions).shiftStart pair side) = j.val * node.digitWidth := by
    change 0 + ((pair.1.val * node.matchings + pair.2.val) * 2 + side.val) * node.digitWidth = _
    rw [Nat.zero_add, shiftIndex_val]
  have leading : packFairBlock (shiftBlocks node draws.1) = List.ofFn draws.1 := by
    change List.ofFn (Cslib.BitString.blocksEquiv.symm
      (Cslib.BitString.blocksEquiv (Equiv.cast (congrArg def_bits (shiftWidth_eq node)) draws.1))) = _
    rw [Equiv.symm_apply_apply]
    exact ofFn_cast (shiftWidth_eq node) draws.1
  have hfits : j.val * node.digitWidth + node.digitWidth ≤ (List.ofFn draws.1).length := by
    rw [← leading, packFairBlock_length, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right node.digitWidth j.isLt
  rw [addr]
  unfold packSelectorTape
  rw [List.append_assoc, tapeWord_before_suffix _ _ hfits, ← leading, tapeWord_packFairBlock]

private abbrev MatrixWidth (F : def_pairing) (κ : ℕ) := SelectorPayloadLength F κ * node.digitBase * (4 * node.grids)
private abbrev ColumnWidth (F : def_pairing) (κ : ℕ) := SelectorPayloadLength F κ * node.digitBase * (2 * node.matchings)

private theorem weights_width (F : def_pairing) (κ : ℕ) : node.weightCount F κ = node.MatrixWidth F κ + node.ColumnWidth F κ := by
  unfold SelectionInstructions.weightCount selectorWeightDrawCount Bilinear.selectorFieldDrawCount MatrixWidth ColumnWidth
  ring

private abbrev MatrixIndex (F : def_pairing) (κ : ℕ) :=
  (((SelectorPayloadBit F κ × Fin node.grids) × SelectorDigit node.matchingCap) × Fin 2) × Fin 2

private abbrev ColumnIndex (F : def_pairing) (κ : ℕ) :=
  ((SelectorPayloadBit F κ × Fin node.matchings) × SelectorDigit node.matchingCap) × Fin 2

private def matrixIndex (F : def_pairing) (κ : ℕ) : node.MatrixIndex F κ ≃ Fin (node.MatrixWidth F κ) :=
  let e₁ : SelectorPayloadBit F κ × Fin node.grids ≃ Fin (SelectorPayloadLength F κ * node.grids) := finProdFinEquiv
  let e₂ := (Equiv.prodCongr e₁ (Equiv.refl (Fin node.digitBase))).trans finProdFinEquiv
  let e₃ := (Equiv.prodCongr e₂ (Equiv.refl (Fin 2))).trans finProdFinEquiv
  ((Equiv.prodCongr e₃ (Equiv.refl (Fin 2))).trans finProdFinEquiv).trans (finCongr (by unfold MatrixWidth; ring))

private def columnIndex (F : def_pairing) (κ : ℕ) : node.ColumnIndex F κ ≃ Fin (node.ColumnWidth F κ) :=
  let e₁ : SelectorPayloadBit F κ × Fin node.matchings ≃ Fin (SelectorPayloadLength F κ * node.matchings) := finProdFinEquiv
  let e₂ := (Equiv.prodCongr e₁ (Equiv.refl (Fin node.digitBase))).trans finProdFinEquiv
  ((Equiv.prodCongr e₂ (Equiv.refl (Fin 2))).trans finProdFinEquiv).trans (finCongr (by unfold ColumnWidth; ring))

private theorem matrixIndex_val (b : SelectorPayloadBit F κ) (g : Fin node.grids)
    (d : SelectorDigit node.matchingCap) (i j : Fin 2) :
    (matrixIndex node F κ ((((b, g), d), i), j)).val =
      (((b.val * node.grids + g.val) * node.digitBase + d.val) * 2 + i.val) * 2 + j.val := by
  simp only [matrixIndex, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  ring

private theorem columnIndex_val (b : SelectorPayloadBit F κ) (m : Fin node.matchings)
    (d : SelectorDigit node.matchingCap) (i : Fin 2) :
    (columnIndex node F κ (((b, m), d), i)).val =
      ((b.val * node.matchings + m.val) * node.digitBase + d.val) * 2 + i.val := by
  simp only [columnIndex, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
  ring

private abbrev RawMatrices (F : def_pairing) (κ : ℕ) (R : Type) :=
  SelectorPayloadBit F κ → Fin node.grids → SelectorDigit node.matchingCap → Matrix (Fin 2) (Fin 2) R

private abbrev RawColumns (F : def_pairing) (κ : ℕ) (R : Type) :=
  SelectorPayloadBit F κ → Fin node.matchings → SelectorDigit node.matchingCap → Fin 2 → R

private def curryMatrix (F : def_pairing) (κ : ℕ) (R : Type) : (node.MatrixIndex F κ → R) ≃ node.RawMatrices F κ R :=
  (Equiv.curry _ _ R).trans ((Equiv.curry _ _ _).trans ((Equiv.curry _ _ _).trans (Equiv.curry _ _ _)))

private def curryColumn (F : def_pairing) (κ : ℕ) (R : Type) : (node.ColumnIndex F κ → R) ≃ node.RawColumns F κ R :=
  (Equiv.curry _ _ R).trans ((Equiv.curry _ _ _).trans (Equiv.curry _ _ _))

private def weightEquiv (F : def_pairing) (κ : ℕ) (R : Type) :
    (Fin (node.weightCount F κ) → R) ≃ node.RawMatrices F κ R × node.RawColumns F κ R :=
  let matrix := (Equiv.arrowCongr (matrixIndex node F κ).symm (Equiv.refl R)).trans (curryMatrix node F κ R)
  let column := (Equiv.arrowCongr (columnIndex node F κ).symm (Equiv.refl R)).trans (curryColumn node F κ R)
  (Equiv.arrowCongr (finCongr (weights_width node F κ)) (Equiv.refl R)).trans
    ((Fin.appendEquiv (node.MatrixWidth F κ) (node.ColumnWidth F κ)).symm.trans (matrix.prodCongr column))

private theorem weightRead {old next : F.Desc κ} (draws : SelectorTapeDraws F κ old next node)
    (fit : F.order κ next ≤ 2 ^ width) (j : Fin (node.weightCount F κ)) :
    (modPDraw (tapeWord width (node.shiftWidth + 3 * width * node.triples + j.val * width)
      (packSelectorTape width draws)) : F.Scalar κ next) = draws.2.2 j := by
  change (modPDraw (tapeWord width (node.shiftWidth + 3 * width * node.triples + j.val * width)
    (packFairSelector (encodeSelectorDraws (width := width) draws))) : F.Scalar κ next) = _
  rw [node.readWeightWord]
  exact modPDraw_pairingNatWord fit _

/-- Decode the fair shifts and the two field arrays at the native selector indices. -/
def selectorCoinsOfPacked {old next : F.Desc κ} (draws : SelectorTapeDraws F κ old next node) :
    SelectorCoins F κ old next node.matchingCap (Fin node.grids) (Fin node.matchings) :=
  let weights := weightEquiv node F κ (F.Scalar κ next) draws.2.2
  ⟨shiftEquiv node draws.1, weights.1, weights.2, node.maskDraws draws.2.1⟩

set_option maxHeartbeats 800000 in
theorem selectorCoinsOfPacked_eq {old next : F.Desc κ} (draws : SelectorTapeDraws F κ old next node)
    (oldFit : F.order κ old ≤ 2 ^ width) (nextFit : F.order κ next ≤ 2 ^ width) :
    ((({node with tapeStart := 0} : SelectionInstructions).selectorDrawWords F κ width
      (packSelectorTape width draws)).toCoins old next) = node.selectorCoinsOfPacked draws := by
  unfold selectorCoinsOfPacked
  apply (SelectorCoins.mk.injEq ..).mpr
  refine ⟨?_, ?_, ?_, node.selectorMasksOfPacked width draws oldFit⟩
  · funext pair
    apply Prod.ext
    · exact congrArg (Cslib.BitString.equivFin _) (node.shiftRead (width := width) draws pair 0)
    · exact congrArg (Cslib.BitString.equivFin _) (node.shiftRead (width := width) draws pair 1)
  · funext b g d i j
    let index := (finCongr (weights_width node F κ)).symm
      (Fin.castAdd (node.ColumnWidth F κ) (matrixIndex node F κ ((((b, g), d), i), j)))
    change (modPDraw (tapeWord width (({node with tapeStart := 0} : SelectionInstructions).matrixStart width b g d i j)
      (packSelectorTape width draws)) : F.Scalar κ next) = draws.2.2 index
    have addr : (({node with tapeStart := 0} : SelectionInstructions).matrixStart width b g d i j) =
        node.shiftWidth + 3 * width * node.triples + index.val * width := by
      change 0 + node.shiftWidth + 3 * width * node.triples + _ = _
      simp only [index, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd, matrixIndex_val, Nat.zero_add]
    rw [addr]
    exact node.weightRead draws nextFit index
  · funext b m d i
    let index := (finCongr (weights_width node F κ)).symm
      (Fin.natAdd (node.MatrixWidth F κ) (columnIndex node F κ (((b, m), d), i)))
    change (modPDraw (tapeWord width (({node with tapeStart := 0} : SelectionInstructions).columnStartAt width b m d i)
      (packSelectorTape width draws)) : F.Scalar κ next) = draws.2.2 index
    have addr : (({node with tapeStart := 0} : SelectionInstructions).columnStartAt width b m d i) =
        node.shiftWidth + 3 * width * node.triples + index.val * width := by
      change 0 + node.shiftWidth + 3 * width * node.triples + width * SelectorPayloadLength F κ * node.digitBase * (4 * node.grids) + _ = _
      simp only [index, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd, columnIndex_val, Nat.zero_add, MatrixWidth]
      ring
    rw [addr]
    exact node.weightRead draws nextFit index

private theorem uniform_instances {α : Type} (J K : Fintype α) (j k : Nonempty α) :
    @PMF.uniformOfFintype α J j = @PMF.uniformOfFintype α K k := by
  rw [Subsingleton.elim J K]

private theorem uniformMap_pair {α β γ : Type} (J : Fintype (α × β)) (K : Fintype α) (L : Fintype β)
    (a : Nonempty α) (b : Nonempty β) (ab : Nonempty (α × β)) (f : α → β → γ) :
    (@PMF.uniformOfFintype (α × β) J ab).map (fun pair => f pair.1 pair.2) =
      (@PMF.uniformOfFintype α K a).bind fun first =>
        (@PMF.uniformOfFintype β L b).map (f first) := by
  exact (congrArg (PMF.map (fun pair => f pair.1 pair.2))
    (uniform_instances J (@instFintypeProd α β K L) ab ab)).trans
      (@PMF.uniformOfFintype_bind_map α β γ K a L b f).symm

set_option maxHeartbeats 800000 in
/-- Given the old masks, independent native tape draws give the conditional selector law. -/
theorem selectorCoinsOfPacked_law {A : Type} (next : F.Desc κ)
    (data : SelectorData F κ node.matchingCap (Fin node.grids) (Fin node.matchings) A)
    (masks : Fin (3 * node.triples) → F.Scalar κ data.old) (sameMasks : node.maskDraws masks = data.masks) :
    (uniformBits node.shiftWidth).bind (fun shifts =>
      (PMF.uniformOfFintype (Fin (node.weightCount F κ) → F.Scalar κ next)).map fun weights =>
        node.selectorCoinsOfPacked (⟨shifts, masks, weights⟩ : SelectorTapeDraws F κ data.old next node)) =
      selectorConditionalCoins next data := by
  classical
  unfold selectorCoinsOfPacked selectorConditionalCoins
  simp only [sameMasks]
  have shiftLaw : (uniformBits node.shiftWidth).map (shiftEquiv node) =
      selectorShiftLaw node.matchingCap (Fin node.grids) (Fin node.matchings) := by
    unfold uniformBits selectorShiftLaw
    rw [PMF.uniformOfFintype_map_equiv]
    exact uniform_instances _ _ _ _
  rw [← shiftLaw, PMF.bind_map]
  apply congrArg (uniformBits node.shiftWidth).bind
  funext shifts
  simp only [Function.comp_def]
  change (PMF.uniformOfFintype (Fin (node.weightCount F κ) → F.Scalar κ next)).map
    ((fun w : node.RawMatrices F κ (F.Scalar κ next) × node.RawColumns F κ (F.Scalar κ next) =>
      (⟨shiftEquiv node shifts, w.1, w.2, data.masks⟩ : SelectorCoins F κ data.old next node.matchingCap (Fin node.grids) (Fin node.matchings))) ∘
      weightEquiv node F κ (F.Scalar κ next)) = _
  let : Fintype (node.RawMatrices F κ (F.Scalar κ next) × node.RawColumns F κ (F.Scalar κ next)) :=
    Fintype.ofEquiv _ (weightEquiv node F κ (F.Scalar κ next))
  rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  exact uniformMap_pair _ _ _ _ _ _ (fun (m : node.RawMatrices F κ (F.Scalar κ next))
    (c : node.RawColumns F κ (F.Scalar κ next)) =>
      (⟨shiftEquiv node shifts, m, c, data.masks⟩ : SelectorCoins F κ data.old next node.matchingCap (Fin node.grids) (Fin node.matchings)))

end Obfuscation.FE1.SelectionInstructions

end
