module

public import Obfuscation.Lib.FE1.SelectiveSelectorRowCircuit
import Obfuscation.Lib.TrackC.QuadHybridLaws
import CslibFrontier.Probability.PMF.Uniform

/-!
Checks that the executable selector-row kernel realizes the two exact row laws.
Outside Lean: Mathlib's `Function.update`, `Equiv.prodCongr`, matrix multiplication and
PMF map and bind laws, and cslib-frontier's `uniformOfFintype_map_equiv` and
`uniformOfFintype_bind_bind_fst_equiv`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Probability
open scoped Matrix

variable {F : def_pairing} {κ r n : ℕ} {G C A : Type} [Fintype G] [Fintype C]

abbrev SelectorRowColumns (r : ℕ) (C : Type) (R : Type) :=
  (C × SelectorDigit r) → Fin 2 → R

instance selectorRowWeightsFintype {R : Type} [Fintype R] [DecidableEq G] [DecidableEq C] :
    Fintype (SelectorRowWeights F κ r G C R) :=
  @instFintypeProd _ _
    (inferInstanceAs (Fintype (SelectorRowIndex F κ r G → Fin 2 → R)))
    (@instFintypeProd _ _
      (inferInstanceAs (Fintype (SelectorPayloadBit F κ → SelectorRowColumns r C R)))
      (inferInstanceAs (Fintype (SelectorProductIndex F κ r G C → R))))

private def columnsEquiv {R : Type} :
    Matrix (Fin 2) (Fin (SelectorRowWidth r C)) R ≃ SelectorRowColumns r C R where
  toFun m j a := m a (selectorRowColumnIndex j)
  invFun m a j := m (selectorRowColumnIndex.symm j) a
  left_inv m := by
    funext a j
    dsimp only
    rw [Equiv.apply_symm_apply]
  right_inv m := by
    funext j a
    dsimp only
    rw [Equiv.symm_apply_apply]

private def responsesEquiv {R : Type} :
    (Fin (SelectorRowWidth r C) → R) ≃ ((C × SelectorDigit r) → R) where
  toFun m j := m (selectorRowColumnIndex j)
  invFun m j := m (selectorRowColumnIndex.symm j)
  left_inv m := by
    funext j
    dsimp only
    rw [Equiv.apply_symm_apply]
  right_inv m := by
    funext j
    dsimp only
    rw [Equiv.symm_apply_apply]

private def matricesEquiv {R : Type} :
    (SelectorPayloadBit F κ → G → SelectorDigit r → Matrix (Fin 2) (Fin 2) R) ≃
      (SelectorRowIndex F κ r G → Fin 2 → R) where
  toFun m i a := m i.1 i.2.1 i.2.2.1 i.2.2.2 a
  invFun m bit grid high entry a := m (bit, grid, high, entry) a
  left_inv _ := rfl
  right_inv _ := rfl

private def stacksEquiv {R : Type} :
    (SelectorPayloadBit F κ → C → SelectorDigit r → Fin 2 → R) ≃
      (SelectorPayloadBit F κ → SelectorRowColumns r C R) where
  toFun m bit j a := m bit j.1 j.2 a
  invFun m bit matching low a := m bit (matching, low) a
  left_inv _ := rfl
  right_inv _ := rfl

private def mixedPowers (d : F.Desc κ) (data : SelectorData F κ r G C A)
    (shifts : G × C → SelectorGuess r) (count : ℕ)
    (weights : SelectorRowWeights F κ r G C (F.Scalar κ d)) : SelectorPowers F κ d r G C :=
  let tape := selectorShiftTape data shifts d
  fun pair guess bit entry =>
    let row : SelectorRowIndex F κ r G := (bit, pair.1, guess.1, entry)
    let col := (pair.2, guess.2)
    let product := if (selectorRowIndexEquiv row).val < count then weights.2.2 (row, col)
      else ∑ a : Fin 2, weights.1 row a * weights.2.1 bit col a
    let delta := selectorDifference tape pair (data.sum pair).val guess
    let payload := selectorPayload tape (data.base pair) data.row pair guess bit
    bracketElement F .two κ d (product * delta + if entry = 0 then selectorBitValue payload else 0)

private theorem normalPowers (d : F.Desc κ) (data : SelectorData F κ r G C A) (count : ℕ) :
    letI : DecidableEq G := Classical.decEq G
    letI : DecidableEq C := Classical.decEq C
    selectorRowsPowers d data count = (selectorShiftLaw r G C).bind fun shifts =>
      (PMF.uniformOfFintype (SelectorRowWeights F κ r G C (F.Scalar κ d))).map
        (mixedPowers d data shifts count) := by
  classical
  simp only [selectorRowsPowers, selectorConditionalCoins, PMF.bind_bind, PMF.bind_map]
  apply congrArg (selectorShiftLaw r G C).bind
  funext shifts
  let R := F.Scalar κ d
  rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [← PMF.uniformOfFintype_map_equiv (matricesEquiv (F := F) (κ := κ) (r := r) (G := G) (R := R)),
    PMF.bind_map]
  apply congrArg (PMF.uniformOfFintype (SelectorPayloadBit F κ → G → SelectorDigit r →
    Matrix (Fin 2) (Fin 2) R)).bind
  funext matrices
  dsimp only [Function.comp_apply]
  rw [← PMF.uniformOfFintype_map_equiv (stacksEquiv (F := F) (κ := κ) (r := r) (C := C) (R := R)),
    PMF.bind_map]
  apply congrArg (PMF.uniformOfFintype (SelectorPayloadBit F κ → C → SelectorDigit r → Fin 2 → R)).bind
  funext cols
  dsimp only [Function.comp_apply]
  apply congrArg (PMF.uniformOfFintype (SelectorProductIndex F κ r G C → R)).map
  funext pair guess bit entry
  simp only [mixedPowers, selectorRowIndexEquiv_val]
  rfl

private def replaceReal {R : Type} (row : SelectorRowIndex F κ r G)
    (w : SelectorRowWeights F κ r G C R) (other : SelectorRowColumns r C R × (Fin 2 → R)) :
    SelectorRowWeights F κ r G C R := by
  classical
  exact (Function.update w.1 row other.2, Function.update w.2.1 row.1 other.1, w.2.2)

private def replaceRandom {R : Type} (row : SelectorRowIndex F κ r G)
    (w : SelectorRowWeights F κ r G C R)
    (other : SelectorRowColumns r C R × ((C × SelectorDigit r) → R)) : SelectorRowWeights F κ r G C R := by
  classical
  exact (w.1, Function.update w.2.1 row.1 other.1, fun i => if i.1 = row then other.2 i.2 else w.2.2 i)

private def realSwap {R : Type} (row : SelectorRowIndex F κ r G) :
    Equiv.Perm (SelectorRowWeights F κ r G C R × (SelectorRowColumns r C R × (Fin 2 → R))) :=
  (show Function.Involutive (fun p =>
    (replaceReal row p.1 p.2, p.1.2.1 row.1, p.1.1 row)) from fun p => by
      classical
      rcases p with ⟨⟨a, b, z⟩, d, e⟩
      simp only [replaceReal, Function.update_self, Function.update_idem, Function.update_eq_self]).toPerm

private def randomSwap {R : Type} (row : SelectorRowIndex F κ r G) :
    Equiv.Perm (SelectorRowWeights F κ r G C R × (SelectorRowColumns r C R × ((C × SelectorDigit r) → R))) :=
  (show Function.Involutive (fun p =>
    (replaceRandom row p.1 p.2, p.1.2.1 row.1, fun j => p.1.2.2 (row, j))) from fun p => by
      classical
      rcases p with ⟨⟨a, b, z⟩, d, e⟩
      have hz : (fun i : SelectorProductIndex F κ r G C =>
          if i.1 = row then z (row, i.2) else if i.1 = row then e i.2 else z i) = z := by
        funext i
        split
        · rename_i h
          rw [← h]
        · rfl
      simp only [replaceRandom, Function.update_self, Function.update_idem, Function.update_eq_self,
        ite_true, hz]).toPerm

private def challenge (d : F.Desc κ) (cols : SelectorRowColumns r C (F.Scalar κ d))
    (response : (C × SelectorDigit r) → F.Scalar κ d) : SelectorRowChallenge F κ r C :=
  ⟨d, (columnsEquiv.symm cols).transpose, fun j _ => responsesEquiv.symm response j⟩

private theorem injectReal (d : F.Desc κ) (data : SelectorData F κ r G C A)
    (shifts : G × C → SelectorGuess r) (active : SelectorActiveRow F κ r G)
    (w : SelectorRowWeights F κ r G C (F.Scalar κ d))
    (cols : SelectorRowColumns r C (F.Scalar κ d)) (coeff : Fin 2 → F.Scalar κ d) :
    selectorInjectedPowers active (challenge d cols fun j => ∑ a, coeff a * cols j a) w data shifts =
      mixedPowers d data shifts active.val (replaceReal (selectorRowIndexEquiv.symm active) w (cols, coeff)) := by
  classical
  funext pair guess bit entry
  let row : SelectorRowIndex F κ r G := (bit, pair.1, guess.1, entry)
  let col := (pair.2, guess.2)
  let act := selectorRowIndexEquiv.symm active
  have hact : selectorRowIndexEquiv act = active := Equiv.apply_symm_apply _ _
  have reads (j : C × SelectorDigit r) (a : Fin 2) :
      (challenge d cols fun j => ∑ a, coeff a * cols j a).matrix (selectorRowColumnIndex j) a = cols j a := by
    change cols (selectorRowColumnIndex.symm (selectorRowColumnIndex j)) a = _
    rw [Equiv.symm_apply_apply]
  have responds (j : C × SelectorDigit r) :
      (challenge d cols fun j => ∑ a, coeff a * cols j a).response (selectorRowColumnIndex j) 0 =
        ∑ a, coeff a * cols j a := by
    change ∑ a, coeff a * cols (selectorRowColumnIndex.symm (selectorRowColumnIndex j)) a = _
    rw [Equiv.symm_apply_apply]
  have products : selectorInjectedProduct active (challenge d cols fun j => ∑ a, coeff a * cols j a) w row col =
      (if (selectorRowIndexEquiv row).val < active.val then w.2.2 (row, col)
       else ∑ a : Fin 2, (Function.update w.1 act coeff) row a *
         (Function.update w.2.1 act.1 cols) row.1 col a) := by
    by_cases hr : row = act
    · simp only [hr, selectorInjectedProduct, hact, responds, Nat.lt_irrefl, ite_false, Function.update_self]
      exact ite_eq_left trivial
    have hid : selectorRowIndexEquiv row ≠ active := by
      intro h
      apply hr
      exact selectorRowIndexEquiv.injective (h.trans hact.symm)
    by_cases hbit : row.1 = act.1
    · simp only [selectorInjectedProduct, hid, ite_false, Function.update_of_ne hr, hbit,
        Function.update_self, reads]
      simp [act]
      rfl
    · have hb : row.1 ≠ (selectorRowIndexEquiv.symm active).1 := hbit
      simp only [selectorInjectedProduct, hid, ite_false, Function.update_of_ne hr, hb,
        Function.update_of_ne hbit]
      rfl
  exact congrArg (fun z => bracketElement F .two κ d (z * selectorDifference (selectorShiftTape data shifts d)
    pair (data.sum pair).val guess + if entry = 0 then selectorBitValue (selectorPayload
      (selectorShiftTape data shifts d) (data.base pair) data.row pair guess bit) else 0)) products

private theorem injectRandom (d : F.Desc κ) (data : SelectorData F κ r G C A)
    (shifts : G × C → SelectorGuess r) (active : SelectorActiveRow F κ r G)
    (w : SelectorRowWeights F κ r G C (F.Scalar κ d))
    (cols : SelectorRowColumns r C (F.Scalar κ d)) (response : (C × SelectorDigit r) → F.Scalar κ d) :
    selectorInjectedPowers active (challenge d cols response) w data shifts =
      mixedPowers d data shifts (active.val + 1) (replaceRandom (selectorRowIndexEquiv.symm active) w (cols, response)) := by
  classical
  funext pair guess bit entry
  let row : SelectorRowIndex F κ r G := (bit, pair.1, guess.1, entry)
  let col := (pair.2, guess.2)
  let act := selectorRowIndexEquiv.symm active
  have hact : selectorRowIndexEquiv act = active := Equiv.apply_symm_apply _ _
  have reads (j : C × SelectorDigit r) (a : Fin 2) :
      (challenge d cols response).matrix (selectorRowColumnIndex j) a = cols j a := by
    change cols (selectorRowColumnIndex.symm (selectorRowColumnIndex j)) a = _
    rw [Equiv.symm_apply_apply]
  have responds (j : C × SelectorDigit r) :
      (challenge d cols response).response (selectorRowColumnIndex j) 0 = response j := by
    change response (selectorRowColumnIndex.symm (selectorRowColumnIndex j)) = _
    rw [Equiv.symm_apply_apply]
  have products : selectorInjectedProduct active (challenge d cols response) w row col =
      (if (selectorRowIndexEquiv row).val < active.val + 1 then (if row = act then response col else w.2.2 (row, col))
       else ∑ a : Fin 2, w.1 row a * (Function.update w.2.1 act.1 cols) row.1 col a) := by
    by_cases hr : row = act
    · simp only [hr, selectorInjectedProduct, hact, responds, Nat.lt_succ_self]
      exact ite_eq_left trivial
    have hid : selectorRowIndexEquiv row ≠ active := by
      intro h
      apply hr
      exact selectorRowIndexEquiv.injective (h.trans hact.symm)
    have hval : (selectorRowIndexEquiv row).val ≠ active.val := fun h => hid (Fin.ext h)
    have hlt : ((selectorRowIndexEquiv row).val < active.val + 1) =
        ((selectorRowIndexEquiv row).val < active.val) := propext (by omega)
    by_cases hbit : row.1 = act.1
    · simp only [selectorInjectedProduct, hid, ite_false, hlt, hr, hbit, Function.update_self, reads]
      simp [act]
      rfl
    · have hb : row.1 ≠ (selectorRowIndexEquiv.symm active).1 := hbit
      simp only [selectorInjectedProduct, hid, ite_false, hlt, hr, hb, Function.update_of_ne hbit]
      rfl
  exact congrArg (fun z => bracketElement F .two κ d (z * selectorDifference (selectorShiftTape data shifts d)
    pair (data.sum pair).val guess + if entry = 0 then selectorBitValue (selectorPayload
      (selectorShiftTape data shifts d) (data.base pair) data.row pair guess bit) else 0)) products

/-- All auxiliary field coordinates in a selector row comparison. -/
def selectorExactRowWeightsLaw (d : F.Desc κ) :
    PMF (SelectorRowWeights F κ r G C (F.Scalar κ d)) := by
  classical
  exact PMF.uniformOfFintype _

private theorem selectorConditionalInjection (d : F.Desc κ) (data : SelectorData F κ r G C A)
    (shifts : G × C → SelectorGuess r) (active : SelectorActiveRow F κ r G)
    (run : SelectorPowers F κ d r G C → BitLaw n) (real : Bool) :
    (quadRowSample (F.Scalar κ d) (SelectorRowWidth r C) real).bind (fun xy =>
      (selectorExactRowWeightsLaw d).bind fun w =>
        run (selectorInjectedPowers active (challenge d (columnsEquiv xy.1) (responsesEquiv xy.2)) w data shifts)) =
    (selectorExactRowWeightsLaw d).bind (fun w => run (mixedPowers d data shifts
      (active.val + if real then 0 else 1) w)) := by
  classical
  let R := F.Scalar κ d
  let row := selectorRowIndexEquiv.symm active
  unfold selectorExactRowWeightsLaw
  rw [PMF.bind_comm]
  cases real
  · have h := PMF.uniformOfFintype_bind_bind_fst_equiv (randomSwap (C := C) (R := R) row)
      (fun w => run (mixedPowers d data shifts (active.val + 1) w))
    simp only [Bool.false_eq_true, ite_false]
    rw [← h]
    apply congrArg (PMF.uniformOfFintype (SelectorRowWeights F κ r G C R)).bind
    funext w
    simp only [quadRowSample, Bool.false_eq_true, ite_false, PMF.bind_map, Function.comp_def,
      ← PMF.uniformOfFintype_prod, PMF.bind_bind, randomSwap,
      Function.Involutive.toPerm, Equiv.coe_fn_mk]
    rw [← PMF.uniformOfFintype_map_equiv (columnsEquiv (r := r) (C := C) (R := R)), PMF.bind_map]
    apply congrArg (PMF.uniformOfFintype (Matrix (Fin 2) (Fin (SelectorRowWidth r C)) R)).bind
    funext cols
    dsimp only [Function.comp_apply]
    rw [← PMF.uniformOfFintype_map_equiv (responsesEquiv (r := r) (C := C) (R := R)), PMF.bind_map]
    apply congrArg (PMF.uniformOfFintype (Fin (SelectorRowWidth r C) → R)).bind
    funext response
    exact congrArg run (injectRandom d data shifts active w (columnsEquiv cols) (responsesEquiv response))
  · have h := PMF.uniformOfFintype_bind_bind_fst_equiv (realSwap (C := C) (R := R) row)
      (fun w => run (mixedPowers d data shifts active.val w))
    simp only [ite_true, Nat.add_zero]
    rw [← h]
    apply congrArg (PMF.uniformOfFintype (SelectorRowWeights F κ r G C R)).bind
    funext w
    simp only [quadRowSample, ite_true, PMF.bind_map, Function.comp_def, ← PMF.uniformOfFintype_prod,
      PMF.bind_bind, realSwap, Function.Involutive.toPerm, Equiv.coe_fn_mk]
    rw [← PMF.uniformOfFintype_map_equiv (columnsEquiv (r := r) (C := C) (R := R)), PMF.bind_map]
    apply congrArg (PMF.uniformOfFintype (Matrix (Fin 2) (Fin (SelectorRowWidth r C)) R)).bind
    funext cols
    dsimp only [Function.comp_apply]
    apply congrArg (PMF.uniformOfFintype (Fin 2 → R)).bind
    funext coeff
    have hResp : responsesEquiv (coeff ᵥ* cols) = fun j => ∑ a, coeff a * (columnsEquiv cols) j a := rfl
    rw [hResp]
    exact congrArg run (injectReal d data shifts active w (columnsEquiv cols) coeff)

abbrev selectorChallengeSample (F : def_pairing) (κ r : ℕ) (C : Type) [Fintype C] (real : Bool) :=
  mddhSample F κ 2 (SelectorRowWidth r C) 1 (uniformMDDHBase F κ 2 (SelectorRowWidth r C)) real

/-- The exact-field common continuation, expressed using the circuit's injected powers. -/
def selectorInjectedLaw (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A) (active : SelectorActiveRow F κ r G) (real : Bool) : BitLaw n :=
  (selectorChallengeSample F κ r C real).bind fun X => (aux X.desc).bind fun data =>
    (selectorShiftLaw r G C).bind fun shifts => (selectorExactRowWeightsLaw X.desc).bind fun w =>
      run X.desc data (selectorInjectedPowers active X w data shifts)

private theorem challengeReconstruct (X : SelectorRowChallenge F κ r C) :
    challenge X.desc (columnsEquiv X.matrix.transpose) (responsesEquiv fun j => X.response j 0) = X := by
  obtain ⟨d, matrix, response⟩ := X
  have hMatrix : (columnsEquiv.symm (columnsEquiv matrix.transpose)).transpose = matrix := by
    rw [Equiv.symm_apply_apply, Matrix.transpose_transpose]
  have hResp : (fun j (_ : Fin 1) => responsesEquiv.symm (responsesEquiv (fun i => response i 0)) j) =
      response := by
    rw [Equiv.symm_apply_apply]
    funext j a
    rw [Subsingleton.elim a 0]
  unfold challenge
  dsimp only
  rw [hMatrix, hResp]

/-- The compiled row formulas are the previous and next exact selector laws on the two challenges. -/
theorem selectorInjectedLaw_eq_rows (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A) (active : SelectorActiveRow F κ r G) (real : Bool) :
    selectorInjectedLaw aux run active real = selectorRowsView aux run (active.val + if real then 0 else 1) := by
  classical
  let K (d : F.Desc κ) (m : Matrix (Fin 2) (Fin (SelectorRowWidth r C)) (F.Scalar κ d))
      (response : Fin (SelectorRowWidth r C) → F.Scalar κ d) : BitLaw n :=
    (aux d).bind fun data => (selectorShiftLaw r G C).bind fun shifts =>
      (selectorExactRowWeightsLaw d).bind fun w =>
        run d data (selectorInjectedPowers active (challenge d (columnsEquiv m) (responsesEquiv response)) w data shifts)
  calc
    selectorInjectedLaw aux run active real =
        (selectorChallengeSample F κ r C real).bind (fun X => K X.desc X.matrix.transpose (fun j => X.response j 0)) := by
      unfold selectorInjectedLaw
      apply congrArg (selectorChallengeSample F κ r C real).bind
      funext X
      let eval (Z : SelectorRowChallenge F κ r C) : BitLaw n := (aux Z.desc).bind fun data =>
        (selectorShiftLaw r G C).bind fun shifts => (selectorExactRowWeightsLaw Z.desc).bind fun w =>
          run Z.desc data (selectorInjectedPowers active Z w data shifts)
      have h := congrArg eval (challengeReconstruct X)
      exact h.symm
    _ = _ := by
      rw [quadBind_mddhRows]
      unfold selectorRowsView selectorGivenGroup
      apply congrArg (F.setup κ).bind
      funext d
      let rowLaw := quadRowSample (F.Scalar κ d) (SelectorRowWidth r C) real
      change rowLaw.bind (fun xy => K d xy.1 xy.2) = _
      simp only [K, normalPowers, PMF.bind_bind, PMF.bind_map]
      rw [PMF.bind_comm rowLaw (aux d)]
      apply congrArg (aux d).bind
      funext data
      rw [PMF.bind_comm rowLaw (selectorShiftLaw r G C)]
      apply congrArg (selectorShiftLaw r G C).bind
      funext shifts
      exact selectorConditionalInjection d data shifts active (run d data) real

end Obfuscation.FE1

end
