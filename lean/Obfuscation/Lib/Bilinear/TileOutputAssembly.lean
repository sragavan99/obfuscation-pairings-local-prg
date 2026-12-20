module

public import Obfuscation.Lib.Bilinear.TileProgramFirst
public import Obfuscation.Lib.Bilinear.TileProgramSecond
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
Outside Lean: cslib-frontier's polynomial-time list and option operations (`mapWithInput`,
`flatMapWithInput`, `zipIdx`, `optionIsSome`, `optionGetDWithInput`) and Lean's list and
finite ordinal laws (`List.map_filterMap`, `List.filterMap_map`, `List.getElem_map`).

Checks that the public tile printer removes the constant recipes, places both lists in
realization order, and emits the coefficient matrix readout in cell order.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev TileReadoutCoefficient := TileInput → ℕ → ℕ → List ℕ → List ℕ → ℤ
abbrev TileCoefficientEncoding := encProd TileNaturalInputEncoding
  (encProd encUnary (encProd encUnary (encProd (encList encUnary) (encList encUnary))))

private abbrev TileRetainedEncoding := encProd (encList encUnary) (encList (encList TileRawEntryEncoding))
private abbrev TileTermEncoding := encProd encNat (encProd encNat encIntBin)

def tileRetainedDescriptions (recipes : List TileSecondDescription) : List (List ℕ × TileSum) :=
  (recipes.filter fun r => r.2.isSome).map fun r => (r.1, r.2.getD [])

private theorem tileRetainedDescriptions_polyTime :
    ComputableInPolyTime tileRetainedDescriptions (encList TileSecondDescriptionEncoding) (encList TileRetainedEncoding) := by
  let h := ComputableInPolyTime.id' (encIn := TileSecondDescriptionEncoding)
  have hHas := ComputableInPolyTime.optionIsSome h.snd'
  have hKeep := ComputableInPolyTime.filter hHas
  have hCodes := h.fst'.prod (ComputableInPolyTime.optionGetDWithInput h.snd' (ComputableInPolyTime.const []))
  exact (ComputableInPolyTime.map hCodes).comp hKeep

def tileProgramTerms (first : List TileRawFirstEntry) (right : List (List ℕ × TileSum))
    (coeff : List ℕ → List ℕ → ℤ) : TileMatrixCode :=
  first.flatMap fun x => right.zipIdx.map fun (y, index) => (x.2, index, coeff x.1 y.1)

def tileProgramOutput (k : ℕ) (coeff : TileReadoutCoefficient) (p : TileInput) : TileOutput :=
  let first := tileNaturalFirst k p
  let right := tileRetainedDescriptions (tileNaturalSecond k p)
  (right.map Prod.snd, (List.range (p.1 ^ 2)).map fun u =>
    tileProgramTerms first right (coeff p (u / p.1) (u % p.1)))

private abbrev TileTermContextEncoding := encProd TileNaturalInputEncoding (encProd encUnary encUnary)
private abbrev TileTermFirstEncoding := encProd TileTermContextEncoding TileRawFirstEntryEncoding
private abbrev TileIndexedRetainedEncoding := encProd TileRetainedEncoding encUnary

private theorem tileProgramTerms_polyTime (k : ℕ) {coeff : TileReadoutCoefficient}
    (hCoeff : ComputableInPolyTime (fun p : TileInput × ℕ × ℕ × List ℕ × List ℕ =>
      coeff p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) TileCoefficientEncoding encIntBin) :
    ComputableInPolyTime (fun p : TileInput × ℕ × ℕ => tileProgramTerms (tileNaturalFirst k p.1)
      (tileRetainedDescriptions (tileNaturalSecond k p.1)) (coeff p.1 p.2.1 p.2.2))
      TileTermContextEncoding (encList TileTermEncoding) := by
  let h := ComputableInPolyTime.id' (encIn := TileTermContextEncoding)
  let hPair := ComputableInPolyTime.fst TileTermFirstEncoding TileIndexedRetainedEncoding
  let hY := ComputableInPolyTime.snd TileTermFirstEncoding TileIndexedRetainedEncoding
  let hLeft := hPair.snd'
  let hBase := hPair.fst'
  have hValue := hCoeff.comp (hBase.fst'.prod (hBase.snd'.fst'.prod
    (hBase.snd'.snd'.prod (hLeft.fst'.prod hY.fst'.fst'))))
  have hTerm := (ComputableInPolyTime.unary_to_binary.comp hLeft.snd').prod
    ((ComputableInPolyTime.unary_to_binary.comp hY.snd').prod hValue)
  let hFirst := ComputableInPolyTime.fst TileTermContextEncoding TileRawFirstEntryEncoding
  have hRight := tileRetainedDescriptions_polyTime.comp ((tileNaturalSecond_polyTime k).comp hFirst.fst')
  have hIndexed := (ComputableInPolyTime.zipIdx TileRetainedEncoding).comp hRight
  have hRow := ComputableInPolyTime.mapWithInput
    (f := fun (p : (TileInput × ℕ × ℕ) × TileRawFirstEntry) (y : (List ℕ × TileSum) × ℕ) =>
      (p.2.2, y.2, coeff p.1.1 p.1.2.1 p.1.2.2 p.2.1 y.1.1)) hIndexed hTerm
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (p : TileInput × ℕ × ℕ) x => (tileRetainedDescriptions (tileNaturalSecond k p.1)).zipIdx.map
      (fun (y, index) => (x.2, index, coeff p.1 p.2.1 p.2.2 x.1 y.1)))
    ((tileNaturalFirst_polyTime k).comp h.fst') hRow

theorem tileProgramOutput_polyTime (k : ℕ) {coeff : TileReadoutCoefficient}
    (hCoeff : ComputableInPolyTime (fun p : TileInput × ℕ × ℕ × List ℕ × List ℕ =>
      coeff p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) TileCoefficientEncoding encIntBin) :
    ComputableInPolyTime (tileProgramOutput k coeff) TileNaturalInputEncoding tileOutputEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := TileNaturalInputEncoding)
  let hInput := ComputableInPolyTime.fst TileNaturalInputEncoding encUnary
  let hCell := ComputableInPolyTime.snd TileNaturalInputEncoding encUnary
  have hCount := (ComputableInPolyTime.unary_pow 2).comp hP.fst'
  have hRow := ComputableInPolyTime.unary_div' hCell hInput.fst'
  have hCol := ComputableInPolyTime.unary_mod' hCell hInput.fst'
  have hMat := (tileProgramTerms_polyTime k hCoeff).comp (hInput.prod (hRow.prod hCol))
  have hMatrices := ComputableInPolyTime.mapWithInput
    (f := fun p u => tileProgramTerms (tileNaturalFirst k p) (tileRetainedDescriptions (tileNaturalSecond k p))
      (coeff p (u / p.1) (u % p.1))) (ComputableInPolyTime.range.comp hCount) hMat
  let hR := ComputableInPolyTime.snd (encList encUnary) (encList (encList TileRawEntryEncoding))
  have hRight := tileRetainedDescriptions_polyTime.comp (tileNaturalSecond_polyTime k)
  have hSums := (ComputableInPolyTime.map (tileSum_to_binary.comp hR)).comp hRight
  exact hSums.prod hMatrices

private theorem tileRetainedDescriptions_filterMap (l : List TileSecondDescription) :
    tileRetainedDescriptions l = l.filterMap (fun x => x.2.map (Prod.mk x.1)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : x.2 with
    | none => simpa [tileRetainedDescriptions, hx] using ih
    | some y => simpa [tileRetainedDescriptions, hx] using congrArg (List.cons (x.1, y)) ih

private theorem list_eq_indexed {A : Type} (xs : List A) {n : ℕ} (h : xs.length = n) :
    xs = (List.finRange n).map (fun j => xs.get (Fin.cast h.symm j)) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_finRange, List.get_eq_getElem, Fin.val_cast]

private theorem tileFirstDescriptions_eq {k M m : ℕ} {L : RealisationLayout k M} (T : TileLayoutLabels L m)
    (first : List TileRawFirstEntry) (hKey : first.map Prod.fst = (L.firstRecipes m).map Prod.fst)
    (hOrd : first.map Prod.snd = T.firstOrdinals) :
    first = (List.finRange (L.firstCount m)).map fun x =>
      (((L.firstRecipes m).get x).1, T.firstOrdinals.get (Fin.cast T.firstOrdinals_length.symm x)) := by
  have hLen : first.length = L.firstCount m := by
    simp only [RealisationLayout.firstCount, ← List.length_map Prod.fst, hKey]
  nth_rewrite 1 [list_eq_indexed first hLen]
  apply List.map_congr_left
  intro x _
  have hx : x.val < first.length := (Fin.cast hLen.symm x).isLt
  have ho : x.val < T.firstOrdinals.length := (Fin.cast T.firstOrdinals_length.symm x).isLt
  apply Prod.ext
  · change _ = ((L.firstRecipes m).get ⟨x.val, x.isLt⟩).1
    have h := congrArg (fun l : List (List ℕ) => l[x.val]?) hKey
    simp only [List.getElem?_map, List.getElem?_eq_getElem hx,
      List.getElem?_eq_getElem x.isLt, Option.map_some, Option.some.injEq] at h
    exact h
  · have h := congrArg (fun l : List ℕ => l[x.val]?) hOrd
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hx,
      List.getElem?_eq_getElem ho, Fin.val_cast,
      Option.map_some, Option.some.injEq, List.get_eq_getElem] using h

private theorem tileRetainedDescriptions_eq {k M m : ℕ} {L : RealisationLayout k M} (T : TileLayoutLabels L m)
    (s : Schedule k) (a : Fin L.count → Addresses k M m) :
    tileRetainedDescriptions (T.secondDescriptions s a) = (T.retainedSeconds s a).map fun y =>
      (((L.secondRecipes s a).get y.1).1, y.2) := by
  let desc := T.secondDescriptions s a
  let X : Arrays k M m := fun _ _ _ => 0
  have hKey : desc.map Prod.fst = (L.secondRecipes s a).map Prod.fst := by
    have h := congrArg (List.map Prod.fst) (T.secondDescriptions_eval s a X)
    simpa only [List.map_map, Function.comp_def] using h
  rw [tileRetainedDescriptions_filterMap]
  nth_rewrite 1 [list_eq_indexed (T.secondDescriptions s a) (T.secondDescriptions_length s a)]
  rw [TileLayoutLabels.retainedSeconds, List.filterMap_map, List.map_filterMap]
  simp only [Function.comp_def, Option.map_map]
  apply List.filterMap_congr rfl
  intro y _
  have h := congrArg (fun l : List (List ℕ) => l[y.val]?) hKey
  have hy : y.val < desc.length := (Fin.cast (T.secondDescriptions_length s a).symm y).isLt
  have he : (desc.get (Fin.cast (T.secondDescriptions_length s a).symm y)).1 = ((L.secondRecipes s a).get y).1 := by
    change _ = ((L.secondRecipes s a).get ⟨y.val, y.isLt⟩).1
    simp only [desc, List.getElem?_map, List.getElem?_eq_getElem hy,
      List.getElem?_eq_getElem y.isLt, Option.map_some, Option.some.injEq] at h
    exact h
  exact congrArg (fun key => (((T.secondDescriptions s a).get
    (Fin.cast (T.secondDescriptions_length s a).symm y)).2).map (Prod.mk key)) he

private theorem tileProgramTerms_eq {k M m : ℕ} {L : RealisationLayout k M}
    (T : TileLayoutLabels L m) (s : Schedule k) (a : Fin L.count → Addresses k M m)
    (first : List TileRawFirstEntry) (hKey : first.map Prod.fst = (L.firstRecipes m).map Prod.fst)
    (hOrd : first.map Prod.snd = T.firstOrdinals)
    (coeff : List ℕ → List ℕ → ℤ) (target : Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s a)) ℤ)
    (hCoeff : ∀ x y, coeff ((L.firstRecipes m).get x).1 ((L.secondRecipes s a).get y).1 = target x y) :
    tileProgramTerms first (tileRetainedDescriptions (T.secondDescriptions s a)) coeff = T.tileTerms s a target := by
  let retained := T.retainedSeconds s a
  let key (y : Fin (L.secondCount s a) × TileSum) := (((L.secondRecipes s a).get y.1).1, y.2)
  have hRetained : tileRetainedDescriptions (T.secondDescriptions s a) =
      (List.finRange retained.length).map (fun y => key (retained.get y)) :=
    (tileRetainedDescriptions_eq T s a).trans (by
      apply List.ext_getElem
      · simp only [List.length_map, List.length_finRange, retained]
      · intro i hi hj
        simp only [List.getElem_map, List.getElem_finRange, List.get_eq_getElem]
        rfl)
  rw [tileProgramTerms, tileFirstDescriptions_eq T first hKey hOrd, hRetained, zipIdx_map_finRange]
  erw [List.flatMap_map, TileLayoutLabels.tileTerms]
  apply List.flatMap_congr
  intro x _
  erw [List.map_map]
  apply List.map_congr_left
  intro y _
  exact congrArg (fun n => (T.firstOrdinals.get (Fin.cast T.firstOrdinals_length.symm x), y.val, n))
    (hCoeff x (retained.get y).1)

theorem tileProgramOutput_eq {k M m : ℕ} {α : ℝ} (H : Setup k M m α) (a : Addresses k M m)
    (coeff : TileReadoutCoefficient)
    (target : let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
      let L := tileLayout s H.rounds_pos H.rows_pos a
      Fin M → Fin M → Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s (fun _ => a))) ℤ)
    (hCoeff : let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
      let L := tileLayout s H.rounds_pos H.rows_pos a
      ∀ (i j : Fin M) (x : Fin (L.firstCount m)) (y : Fin (L.secondCount s (fun _ => a))),
        coeff (tileInput a) i.val j.val ((L.firstRecipes m).get x).1
          ((L.secondRecipes s (fun _ => a)).get y).1 = target i j x y) :
    tileProgramOutput k coeff (tileInput a) =
      (tileLabels (tileSchedule H.rounds_pos (tileEndpoint_pos H)) H.rounds_pos H.rows_pos a).tileOutput
        (tileSchedule H.rounds_pos (tileEndpoint_pos H)) (fun _ => a) target := by
  let s := tileSchedule H.rounds_pos (tileEndpoint_pos H)
  let T := tileLabels s H.rounds_pos H.rows_pos a
  obtain ⟨hKey, hOrd⟩ := tileNaturalFirst_eq H a
  unfold tileProgramOutput TileLayoutLabels.tileOutput
  dsimp only
  rw [tileNaturalSecond_eq H a]
  apply Prod.ext
  · rw [tileRetainedDescriptions_eq, List.map_map]
    rfl
  · change ((List.range (M ^ 2)).map _) = _
    rw [range_eq_finRange, List.map_map, List.ofFn_eq_map]
    apply List.map_congr_left
    intro u _
    let ij : Fin M × Fin M := finProdFinEquiv.symm (Fin.cast (pow_two M) u)
    exact tileProgramTerms_eq T s (fun _ => a) _ hKey hOrd _ (target ij.1 ij.2) (hCoeff ij.1 ij.2)

end Obfuscation.Bilinear

end
