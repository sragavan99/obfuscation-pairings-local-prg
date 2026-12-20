module

public import Obfuscation.Lib.FE1.TerminalProductRecipeLaw
public import Obfuscation.Lib.FE1.TerminalLevelKeys

/-!
Outside Lean: Mathlib's `List.ofFn_congr`, `List.ofFn_getElem_eq_map`, and
Lean's list/array access laws. Checks both live recursive basis lists and
preservation of the frozen second-list omissions.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork

variable {k M m roots n : ℕ}

namespace DescentPlan

variable (D : DescentPlan k M m roots n)

private theorem getD_omissionKey (key : List ℕ) : (key.getD 1 0 = 2) ↔ omissionKey key = true := by
  cases key with
  | nil => simp [omissionKey, List.getD_eq_getElem?_getD]
  | cons _ rs =>
    cases rs with
    | nil => simp [omissionKey, List.getD_eq_getElem?_getD]
    | cons _ _ => simp [omissionKey, List.getD_eq_getElem?_getD]

theorem terminalExtractProducts_eq (hd : D.direct = false) (t : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) :
    let level := terminalLevelInput D.schedule D.addresses D.forestShapes t
    terminalExtractProducts k terminalReadLiteral ((terminalLiteralTable literals, terminalAddressTable D.addresses,
      (D.terminalProductNodes literals t).map TerminalSymbolicNode.rawProductMember, candidates.map BitPointer.raw),
      terminalLevelFirstKeys level, terminalLevelSecondKeys k level) =
        ((D.firstProducts literals candidates t).toList.map BitProduct.raw,
          (D.secondProducts literals candidates t).toList.map (Option.map BitProduct.raw)) := by
  let L := D.levelLayout t
  let a := D.levelAddresses t
  let nb := fun read => D.numericalForest (D.probeWeights read) (probeArrays literals read)
  let first := fun read => D.numericalFirst (nb read) t
  let second := fun read => D.numericalSecond (probeArrays literals read) (nb read) t false
  let falseProduct : BitProduct := ⟨false, []⟩
  have hNot : ¬D.direct = true := by simp [hd]
  have hFirstCount : D.rawFirstCount t = (L.firstRecipes m).length := by
    simp [rawFirstCount, hd, RealisationLayout.firstCount, L]
  have hSecondCount : D.rawSecondCount t = (L.secondRecipes D.schedule a).length := by
    simp [rawSecondCount, hd, RealisationLayout.secondCount, L, a]
  have hFirstList : (D.firstProducts literals candidates t).toList.map BitProduct.raw =
      List.ofFn (fun i : Fin (D.rawFirstCount t) => (((listProducts candidates first)[i.val]?).getD falseProduct).raw) := by
    unfold firstProducts
    change (listProducts candidates first).toList.map BitProduct.raw = _
    unfold listProducts
    rw [List.toList_toArray, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp [i.isLt, falseProduct]
  have hSecondList : (D.secondProducts literals candidates t).toList.map (Option.map BitProduct.raw) =
      List.ofFn (fun i : Fin (D.rawSecondCount t) => if omissionKey (D.secondKey t i) then none else
        some (((listProducts candidates second)[i.val]?).getD falseProduct).raw) := by
    unfold secondProducts
    rw [List.toList_toArray, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply]
    split
    · rfl
    · have hi : i.val < (listProducts candidates second).size := by rw [size_listProducts]; exact i.isLt
      rw [Array.getElem?_eq_getElem hi]
      rfl
  dsimp only [terminalExtractProducts]
  rw [terminalLevelFirstKeys_eq, terminalLevelSecondKeys_eq, hFirstList, hSecondList]
  change ((List.map Prod.fst (L.firstRecipes m)).map _, (List.map Prod.fst (L.secondRecipes D.schedule a)).map _) = _
  congr 1
  · rw [List.map_map, ← List.ofFn_getElem_eq_map, List.ofFn_congr hFirstCount]
    apply congrArg List.ofFn
    funext i
    let recipe := (L.firstRecipes m).get i
    obtain ⟨term, hTerm, hValue⟩ := D.terminalFirstRecipe_value literals hd t recipe (List.get_mem ..)
    let j := Fin.cast hFirstCount.symm i
    have hProbe (read : BitPointer → Bool) : first read j = term.value read := by
      unfold first numericalFirst
      rw [dite_eq_right hNot]
      exact hValue read
    have hPrinted := terminalTypedProduct_eq_listProducts candidates first j term hProbe
    change terminalCanonicalProduct (candidates.map BitPointer.raw)
      (terminalFirstTerm terminalReadLiteral (TerminalFrozenProductInput D literals t recipe.1)) =
        (((listProducts candidates first)[j.val]?).getD falseProduct).raw
    rw [hTerm, terminalCanonicalProduct_eq, hPrinted]
  · rw [List.map_map, ← List.ofFn_getElem_eq_map, List.ofFn_congr hSecondCount]
    apply congrArg List.ofFn
    funext i
    let recipe := (L.secondRecipes D.schedule a).get i
    let j := Fin.cast hSecondCount.symm i
    have hKey : D.secondKey t j = recipe.1 := by
      unfold secondKey
      rw [dite_eq_right hNot]
      rfl
    change (if recipe.1.getD 1 0 = 2 then none else some (terminalCanonicalProduct (candidates.map BitPointer.raw)
      (terminalSecondEasyTerm k terminalReadLiteral (TerminalFrozenProductInput D literals t recipe.1)))) =
        if omissionKey (D.secondKey t j) then none else some (((listProducts candidates second)[j.val]?).getD falseProduct).raw
    rw [hKey]
    cases hOmit : omissionKey recipe.1 with
    | true => rw [ite_eq_left ((getD_omissionKey _).mpr hOmit)]; rfl
    | false =>
      have hEasy : ¬recipe.1.getD 1 0 = 2 := fun he => Bool.false_ne_true (hOmit.symm.trans ((getD_omissionKey _).mp he))
      obtain ⟨term, hTerm, hValue⟩ := D.terminalSecondRecipe_value literals hd t recipe (List.get_mem ..) hOmit
      have hProbe (read : BitPointer → Bool) : second read j = term.value read := by
        unfold second numericalSecond
        rw [dite_eq_right hNot]
        simp only [Bool.false_or, hKey, hOmit, Bool.not_false, ite_true]
        exact hValue read
      have hPrinted := terminalTypedProduct_eq_listProducts candidates second j term hProbe
      rw [ite_eq_right hEasy, hTerm, terminalCanonicalProduct_eq, hPrinted]
      rfl

end DescentPlan

end Obfuscation.FE1

end
