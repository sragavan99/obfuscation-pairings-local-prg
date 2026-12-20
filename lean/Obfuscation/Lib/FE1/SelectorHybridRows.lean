module

public import Obfuscation.Lib.FE1.SelectorHybridPlacement
import Obfuscation.Lib.TrackC.QuadHybridLaws
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Uniform`
(`uniformOfFintype_map_equiv`, `uniformOfFintype_bind_bind_fst_equiv`),
Mathlib's `Function.update`, PMF bind and map laws, and matrix-vector multiplication.
Checks that both consecutive selector row laws are images of the fixed challenge pair
under one common kernel.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Probability
open scoped Matrix

variable {F : def_pairing} {κ r n : ℕ} {G C A : Type} [Fintype G] [Fintype C]

private abbrev Row (F : def_pairing) (κ r : ℕ) (G : Type) [Fintype G] :=
  Fin (selectorComparisonCount (SelectorPayloadLength F κ) (Fintype.card G) (digitBase r))

private abbrev Col (r : ℕ) (C : Type) [Fintype C] :=
  Fin (Fintype.card C * digitBase r)

private abbrev MatrixRows (F : def_pairing) (κ r : ℕ) (G : Type) [Fintype G] (R : Type) :=
  Row F κ r G → Fin 2 → R

private abbrev ColumnStacks (F : def_pairing) (κ r : ℕ) (C : Type) [Fintype C] (R : Type) :=
  SelectorPayloadBit F κ → Matrix (Fin 2) (Col r C) R

private abbrev ResponseRows (F : def_pairing) (κ r : ℕ) (G C : Type) [Fintype G] [Fintype C] (R : Type) :=
  Row F κ r G → Col r C → R

private abbrev Weights (F : def_pairing) (κ r : ℕ) (G C : Type) [Fintype G] [Fintype C] (R : Type) :=
  MatrixRows F κ r G R × ColumnStacks F κ r C R × ResponseRows F κ r G C R

private def colIndexEquiv : (C × SelectorDigit r) ≃ Col r C :=
  (Equiv.prodCongr (Fintype.equivFin C) (Equiv.refl _)).trans finProdFinEquiv

private def matrixWeightsEquiv {R : Type} : MatrixRows F κ r G R ≃
    (SelectorPayloadBit F κ → G → SelectorDigit r → Matrix (Fin 2) (Fin 2) R) where
  toFun f bit grid digit entry a := f (selectorRowIndexEquiv (bit, grid, digit, entry)) a
  invFun f i a :=
    let j := selectorRowIndexEquiv.symm i
    f j.1 j.2.1 j.2.2.1 j.2.2.2 a
  left_inv f := by
    funext i a
    dsimp only
    rw [show selectorRowIndexEquiv
      ((selectorRowIndexEquiv.symm i).1, (selectorRowIndexEquiv.symm i).2.1,
        (selectorRowIndexEquiv.symm i).2.2.1, (selectorRowIndexEquiv.symm i).2.2.2) = i from
      Equiv.apply_symm_apply selectorRowIndexEquiv i]
  right_inv f := by
    funext bit grid digit entry a
    simp only [Equiv.symm_apply_apply]

private def columnWeightsEquiv {R : Type} : ColumnStacks F κ r C R ≃
    (SelectorPayloadBit F κ → C → SelectorDigit r → Fin 2 → R) where
  toFun f bit matching digit a := f bit a (colIndexEquiv (matching, digit))
  invFun f bit a i := f bit (colIndexEquiv.symm i).1 (colIndexEquiv.symm i).2 a
  left_inv f := by
    funext bit a i
    exact congrArg (f bit a) (Equiv.apply_symm_apply colIndexEquiv i)
  right_inv f := by
    funext bit matching digit a
    simp only [Equiv.symm_apply_apply]

private def responseWeightsEquiv {R : Type} : ResponseRows F κ r G C R ≃
    (SelectorProductIndex F κ r G C → R) where
  toFun f i := f (selectorRowIndexEquiv i.1) (colIndexEquiv i.2)
  invFun f i j := f (selectorRowIndexEquiv.symm i, colIndexEquiv.symm j)
  left_inv f := by
    funext i j
    simp only [Equiv.apply_symm_apply]
  right_inv f := by
    funext i
    simp only [Equiv.symm_apply_apply]

private def rowPayload (i : Row F κ r G) : SelectorPayloadBit F κ :=
  (selectorRowIndexEquiv.symm i).1

private def mixedRows {R : Type} [Semiring R] (count : ℕ)
    (weights : Weights F κ r G C R) : ResponseRows F κ r G C R :=
  fun row =>
    if row.val < count then weights.2.2 row
    else weights.1 row ᵥ* weights.2.1 (rowPayload row)

private def readRows (d : F.Desc κ) (data : SelectorData F κ r G C A)
    (shifts : G × C → SelectorGuess r) (products : ResponseRows F κ r G C (F.Scalar κ d)) :
    SelectorPowers F κ d r G C :=
  let tape : SelectorCoins F κ data.old d r G C := ⟨shifts, fun _ _ _ => 0, fun _ _ _ => 0, data.masks⟩
  fun pair guess bit entry =>
    let row := selectorRowIndexEquiv (bit, pair.1, guess.1, entry)
    let col := colIndexEquiv (pair.2, guess.2)
    let delta := selectorDifference tape pair (data.sum pair).val guess
    let payload := selectorPayload tape (data.base pair) data.row pair guess bit
    bracketElement F .two κ d (products row col * delta +
      if entry = 0 then selectorBitValue payload else 0)

private theorem selectorRowsView_normalized (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A) (count : ℕ) :
    selectorRowsView aux run count = (F.setup κ).bind fun d =>
      (aux d).bind fun data => (selectorShiftLaw r G C).bind fun shifts =>
        (PMF.uniformOfFintype (Weights F κ r G C (F.Scalar κ d))).bind fun weights =>
          run d data (readRows d data shifts (mixedRows count weights)) := by
  classical
  simp only [selectorRowsView, selectorRowsPowers, selectorConditionalCoins,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply congrArg (F.setup κ).bind
  funext d
  apply congrArg (aux d).bind
  funext data
  dsimp only
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, ← PMF.uniformOfFintype_prod]
  apply congrArg (selectorShiftLaw r G C).bind
  funext shifts
  let R := F.Scalar κ d
  rw [← PMF.uniformOfFintype_map_equiv (matrixWeightsEquiv (R := R)), PMF.bind_map]
  apply congrArg (PMF.uniformOfFintype (MatrixRows F κ r G R)).bind
  funext matrices
  simp only [Function.comp_def]
  rw [← PMF.uniformOfFintype_map_equiv (columnWeightsEquiv (R := R)), PMF.bind_map]
  apply congrArg (PMF.uniformOfFintype (ColumnStacks F κ r C R)).bind
  funext columns
  simp only [Function.comp_def]
  rw [← PMF.uniformOfFintype_map_equiv (responseWeightsEquiv (R := R)), PMF.bind_map]
  apply congrArg (PMF.uniformOfFintype (ResponseRows F κ r G C R)).bind
  funext responses
  simp only [Function.comp_def]
  apply congrArg (run d data)
  funext pair guess bit entry
  let row := selectorRowIndexEquiv (F := F) (κ := κ) (r := r) (bit, pair.1, guess.1, entry)
  let col := colIndexEquiv (pair.2, guess.2)
  have row_label : rowPayload row = bit :=
    congrArg Prod.fst (Equiv.symm_apply_apply selectorRowIndexEquiv (bit, pair.1, guess.1, entry))
  have hmat :
      ((matrixWeightsEquiv matrices bit pair.1 guess.1).mulVec
        (columnWeightsEquiv columns bit pair.2 guess.2) entry) = (matrices row ᵥ* columns bit) col := rfl
  have hprod :
      (if selectorRowOrdinal bit (Fintype.equivFin G pair.1) guess.1 entry < count then
          responseWeightsEquiv responses ((bit, pair.1, guess.1, entry), (pair.2, guess.2))
        else (matrixWeightsEquiv matrices bit pair.1 guess.1).mulVec
          (columnWeightsEquiv columns bit pair.2 guess.2) entry) =
        mixedRows count (matrices, columns, responses) row col := by
    unfold mixedRows
    simp only [row_label, selectorRowIndexEquiv_val, row]
    split <;> rename_i h
    · rfl
    · exact hmat
  exact congrArg (fun product => bracketElement F .two κ d
    (product * selectorDifference
      (⟨shifts, matrixWeightsEquiv matrices, columnWeightsEquiv columns, data.masks⟩ :
        SelectorCoins F κ data.old d r G C) pair (data.sum pair).val guess +
      if entry = 0 then selectorBitValue (selectorPayload
        (⟨shifts, matrixWeightsEquiv matrices, columnWeightsEquiv columns, data.masks⟩ :
          SelectorCoins F κ data.old d r G C) (data.base pair) data.row pair guess bit)
      else 0)) hprod

private def injectRow {R : Type} [Semiring R] (row : Row F κ r G)
    (challCols : Matrix (Fin 2) (Col r C) R) (response : Col r C → R)
    (w : Weights F κ r G C R) : ResponseRows F κ r G C R := by
  classical
  exact Function.update (mixedRows row.val (w.1, Function.update w.2.1 (rowPayload row) challCols, w.2.2))
    row response

private theorem injectRow_real {R : Type} [Semiring R] (row : Row F κ r G)
    (challCols : Matrix (Fin 2) (Col r C) R) (coeff : Fin 2 → R) (w : Weights F κ r G C R) :
    injectRow row challCols (coeff ᵥ* challCols) w =
      mixedRows row.val (Function.update w.1 row coeff, Function.update w.2.1 (rowPayload row) challCols,
        w.2.2) := by
  classical
  funext j
  by_cases h : j = row
  · subst j
    simp [injectRow, mixedRows]
  · simp [injectRow, mixedRows, h]

private theorem injectRow_random {R : Type} [Semiring R] (row : Row F κ r G)
    (challCols : Matrix (Fin 2) (Col r C) R) (response : Col r C → R) (w : Weights F κ r G C R) :
    injectRow row challCols response w =
      mixedRows (row.val + 1) (w.1, Function.update w.2.1 (rowPayload row) challCols,
        Function.update w.2.2 row response) := by
  classical
  funext j
  by_cases h : j = row
  · subst j
    simp [injectRow, mixedRows]
  · have hlt : (j.val < row.val + 1) = (j.val < row.val) := by
      have hv : j.val ≠ row.val := fun h' => h (Fin.ext h')
      exact propext (by omega)
    simp [injectRow, mixedRows, h, hlt]

private def realSwap {R : Type} (row : Row F κ r G) :
    Equiv.Perm (Weights F κ r G C R × (Matrix (Fin 2) (Col r C) R × (Fin 2 → R))) := by
  classical
  let update := fun
      (p : Weights F κ r G C R × (Matrix (Fin 2) (Col r C) R × (Fin 2 → R))) =>
    ((Function.update p.1.1 row p.2.2, Function.update p.1.2.1 (rowPayload row) p.2.1, p.1.2.2),
      (p.1.2.1 (rowPayload row), p.1.1 row))
  exact (show Function.Involutive update from fun p => by
    rcases p with ⟨⟨a, b, c⟩, d, e⟩
    simp only [update, Function.update_self, Function.update_idem, Function.update_eq_self]).toPerm

private def randomSwap {R : Type} (row : Row F κ r G) :
    Equiv.Perm (Weights F κ r G C R × (Matrix (Fin 2) (Col r C) R × (Col r C → R))) := by
  classical
  let update := fun
      (p : Weights F κ r G C R × (Matrix (Fin 2) (Col r C) R × (Col r C → R))) =>
    ((p.1.1, Function.update p.1.2.1 (rowPayload row) p.2.1, Function.update p.1.2.2 row p.2.2),
      (p.1.2.1 (rowPayload row), p.1.2.2 row))
  exact (show Function.Involutive update from fun p => by
    rcases p with ⟨⟨a, b, c⟩, d, e⟩
    simp only [update, Function.update_self, Function.update_idem, Function.update_eq_self]).toPerm

private def rowKernel (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A) (row : Row F κ r G)
    (d : F.Desc κ) (cols : Matrix (Fin 2) (Col r C) (F.Scalar κ d)) (response : Col r C → F.Scalar κ d) :
    BitLaw n := by
  classical
  exact (aux d).bind fun data => (selectorShiftLaw r G C).bind fun shifts =>
    (PMF.uniformOfFintype (Weights F κ r G C (F.Scalar κ d))).bind fun weights =>
      run d data (readRows d data shifts (injectRow row cols response weights))

private theorem rowKernel_law (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A) (row : Row F κ r G) (real : Bool) :
    (mddhSample F κ 2 (Fintype.card C * digitBase r) 1
      (uniformMDDHBase F κ 2 (Fintype.card C * digitBase r)) real).bind
        (fun challenge => rowKernel aux run row challenge.desc challenge.matrix.transpose
          (fun col => challenge.response col 0)) =
    selectorRowsView aux run (row.val + if real then 0 else 1) := by
  classical
  rw [quadBind_mddhRows, selectorRowsView_normalized]
  apply congrArg (F.setup κ).bind
  funext d
  let R := F.Scalar κ d
  let μ := quadRowSample R (Fintype.card C * digitBase r) real
  let ω := PMF.uniformOfFintype (Weights F κ r G C R)
  unfold rowKernel
  rw [PMF.bind_comm μ (aux d)]
  apply congrArg (aux d).bind
  funext data
  rw [PMF.bind_comm μ (selectorShiftLaw r G C)]
  apply congrArg (selectorShiftLaw r G C).bind
  funext shifts
  rw [PMF.bind_comm μ ω]
  cases real
  · simp only [μ, quadRowSample, Bool.false_eq_true, ite_false, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
    simpa only [← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      injectRow_random, randomSwap, Function.Involutive.toPerm, Equiv.coe_fn_mk, ω] using
        (PMF.uniformOfFintype_bind_bind_fst_equiv (randomSwap (R := R) row)
          (fun w => run d data (readRows d data shifts (mixedRows (row.val + 1) w))))
  · simp only [μ, quadRowSample, ite_true, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    simpa only [← PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      injectRow_real, realSwap, Function.Involutive.toPerm, Equiv.coe_fn_mk, ω, Nat.add_zero] using
        (PMF.uniformOfFintype_bind_bind_fst_equiv (realSwap (R := R) row)
          (fun w => run d data (readRows d data shifts (mixedRows row.val w))))

/-- Consecutive row hybrids bind both challenge laws to the same continuation. -/
theorem selectorRowsView_comparison (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A)
    (row : Fin (selectorComparisonCount (SelectorPayloadLength F κ) (Fintype.card G) (digitBase r))) :
    WidthComparison F κ (Fintype.card C * digitBase r) (some .two)
      (selectorRowsView aux run row.val) (selectorRowsView aux run (row.val + 1)) := by
  classical
  let w := Fintype.card C * digitBase r
  let encode := encodeMDDHChallenge F κ .two 2 w 1
  let read := fun X : MDDHChallenge F κ 2 w 1 =>
    rowKernel aux run row X.desc X.matrix.transpose (fun col => X.response col 0)
  have he : ∃ K : def_bits (mddhLength F κ .two 2 w 1) → BitLaw n, K ∘ encode = read := by
    let K : def_bits (mddhLength F κ .two 2 w 1) → BitLaw n := fun bits =>
      if h : ∃ X, encode X = bits then read (Classical.choose h) else PMF.pure (fun _ => false)
    refine ⟨K, funext fun X => ?_⟩
    have h : ∃ Y, encode Y = encode X := ⟨X, rfl⟩
    change (if h : ∃ Y, encode Y = encode X then read (Classical.choose h)
      else PMF.pure (fun _ => false)) = read X
    rw [dite_eq_left h, (encodeMDDHChallenge_injective F κ .two 2 w 1) (Classical.choose_spec h)]
  obtain ⟨K, hK⟩ := he
  refine ⟨K, ?_, ?_⟩
  · change _ = (mddhLaw F κ .two 2 w 1 true).bind K
    rw [mddhLaw, PMF.bind_map, hK]
    exact (rowKernel_law aux run row true).symm
  · change _ = (mddhLaw F κ .two 2 w 1 false).bind K
    rw [mddhLaw, PMF.bind_map, hK]
    exact (rowKernel_law aux run row false).symm

end Obfuscation.FE1

end
