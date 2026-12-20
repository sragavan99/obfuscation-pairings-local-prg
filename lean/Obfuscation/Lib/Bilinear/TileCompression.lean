module

public import Obfuscation.Lib.Bilinear.TileRecipes
public import Obfuscation.Lib.FE1.QuadraticValueLaw
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's finite sum identities (`Finset.sum_ite_eq'`, `Finset.sum_filter`,
`Finset.sum_subtype`, `Fintype.sum_equiv`), and Lean's list mapping and filtering laws.

Checks the sparse tile matrix encoding, including duplicate first coordinates and the omitted
second-side constants.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

private def sparseMatrix {n₁ n₂ : ℕ} (terms : TileMatrixCode) : Matrix (Fin n₁) (Fin n₂) ℤ :=
  fun i j => ((terms.filter fun t => t.1 == i.val && t.2.1 == j.val).map fun t => t.2.2).sum

private def sparseTermValue (left right : List ℤ) (term : ℕ × ℕ × ℤ) : ℤ :=
  left[term.1]?.getD 0 * right[term.2.1]?.getD 0 * term.2.2

private theorem tileSparse_eval (left right : List ℤ) (terms : TileMatrixCode) :
    bilinearValue left.get (sparseMatrix terms) right.get = (terms.map (sparseTermValue left right)).sum := by
  rw [← FE1.quadValue_eq_bilinear left.get right.get (fun ij => sparseMatrix terms ij.1 ij.2)]
  induction terms with
  | nil => exact FE1.quadValue_zero_form left.get right.get
  | cons term terms ih =>
    have hAdd : (fun p : Fin left.length × Fin right.length => sparseMatrix (term :: terms) p.1 p.2) =
        (fun p => if term.1 = p.1.val ∧ term.2.1 = p.2.val then term.2.2 else 0) +
          (fun p => sparseMatrix terms p.1 p.2) := by
      funext p
      simp only [sparseMatrix, List.filter_cons, beq_iff_eq, Bool.and_eq_true, Pi.add_apply]
      split <;> simp
    rw [hAdd, FE1.quadValue_add_form, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [FE1.quadValue_sum_prod]
    by_cases hl : term.1 < left.length
    · by_cases hr : term.2.1 < right.length
      · let i : Fin left.length := ⟨term.1, hl⟩
        let j : Fin right.length := ⟨term.2.1, hr⟩
        have hi (p : Fin left.length) : term.1 = p.val ↔ p = i := ⟨fun h => Fin.ext h.symm, fun h => h.symm ▸ rfl⟩
        have hj (q : Fin right.length) : term.2.1 = q.val ↔ q = j := ⟨fun h => Fin.ext h.symm, fun h => h.symm ▸ rfl⟩
        simp only [hi, hj, ite_and, mul_ite, mul_zero]
        have hSum (p : Fin left.length) :
            (∑ q : Fin right.length, if p = i then if q = j then left.get p * right.get q * term.2.2 else 0 else 0) =
              if p = i then left.get p * right.get j * term.2.2 else 0 := by
          split <;> simp [Finset.sum_ite_eq']
        simp only [hSum, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sparseTermValue,
          List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr, Option.getD_some]
        rfl
      · have hj (q : Fin right.length) : term.2.1 ≠ q.val := fun h => hr (h.symm ▸ q.isLt)
        simp only [hj, and_false, ite_false, mul_zero, Finset.sum_const_zero, sparseTermValue,
          List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hr), Option.getD_none, zero_mul]
    · have hi (p : Fin left.length) : term.1 ≠ p.val := fun h => hl (h.symm ▸ p.isLt)
      simp only [hi, false_and, ite_false, mul_zero, Finset.sum_const_zero, sparseTermValue,
        List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hl), Option.getD_none, zero_mul]

private theorem sum_flatMap {A B : Type} (xs : List A) (f : A → List B) (g : B → ℤ) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

variable {k M m : ℕ} {L : RealisationLayout k M} (T : TileLayoutLabels L m) (s : Schedule k)
    (a : Fin L.count → Addresses k M m)

theorem TileLayoutLabels.secondDescriptions_length : (T.secondDescriptions s a).length = L.secondCount s a := by
  let X : Arrays k M m := fun _ _ _ => 0
  have h := congrArg List.length (T.secondDescriptions_eval s a X)
  simpa only [List.length_map, RealisationLayout.secondCount] using h

def TileLayoutLabels.retainedSeconds : List (Fin (L.secondCount s a) × TileSum) :=
  (List.finRange (L.secondCount s a)).filterMap fun i =>
    ((T.secondDescriptions s a).get (Fin.cast (T.secondDescriptions_length s a).symm i)).2.map fun expr => (i, expr)

def TileLayoutLabels.tileTerms (coeff : Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s a)) ℤ) : TileMatrixCode :=
  (List.finRange (L.firstCount m)).flatMap fun i =>
    (List.finRange (T.retainedSeconds s a).length).map fun j =>
      ((T.firstOrdinals.get (Fin.cast T.firstOrdinals_length.symm i)), j.val,
        coeff i ((T.retainedSeconds s a).get j).1)

/-- Emit the retained expressions and the sparse matrices in cell order. -/
def TileLayoutLabels.tileOutput (coeff : Fin M → Fin M →
    Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s a)) ℤ) : TileOutput :=
  ((T.retainedSeconds s a).map Prod.snd,
    List.ofFn fun u : Fin (M ^ 2) =>
      let (i, j) := finProdFinEquiv.symm (Fin.cast (pow_two M) u)
      T.tileTerms s a (coeff i j))

namespace TileLayoutLabels

private theorem retained_mem (i : Fin (L.secondCount s a)) (expr : TileSum) :
    (i, expr) ∈ T.retainedSeconds s a ↔
      ((T.secondDescriptions s a).get (Fin.cast (T.secondDescriptions_length s a).symm i)).2 = some expr := by
  simp only [retainedSeconds, List.mem_filterMap, List.mem_finRange, true_and]
  let desc := T.secondDescriptions s a
  constructor
  · rintro ⟨j, h⟩
    cases hExpr : (desc.get (Fin.cast (T.secondDescriptions_length s a).symm j)).2 with
    | none =>
      change ((desc.get (Fin.cast _ j)).2.map (Prod.mk j)) = some (i, expr) at h
      rw [hExpr] at h
      nomatch h
    | some y =>
      have hPair : (j, y) = (i, expr) := Option.some.inj (by simpa only [desc, hExpr, Option.map_some] using h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      exact hExpr
  · intro h
    exact ⟨i, by simp only [h, Option.map_some]⟩

private theorem retained_injective : Function.Injective
    (fun j : Fin (T.retainedSeconds s a).length => ((T.retainedSeconds s a).get j).1) := by
  let desc := T.secondDescriptions s a
  let expr (i : Fin (L.secondCount s a)) := (desc.get (Fin.cast (T.secondDescriptions_length s a).symm i)).2
  have hMap : (T.retainedSeconds s a).map Prod.fst =
      (List.finRange (L.secondCount s a)).filter fun i => (expr i).isSome := by
    rw [retainedSeconds, List.map_filterMap, ← List.filterMap_eq_filter]
    apply List.filterMap_congr rfl
    intro i _
    change Option.map Prod.fst (Option.map (Prod.mk i) (expr i)) = _
    cases h : expr i <;> simp [Option.guard, h]
  have hNodup : ((T.retainedSeconds s a).map Prod.fst).Nodup := hMap.symm ▸ (List.nodup_finRange _).filter _
  intro j j' he
  let f := fun i : Fin (T.retainedSeconds s a).length =>
    Fin.cast (List.length_map Prod.fst).symm i
  have h' : ((T.retainedSeconds s a).map Prod.fst).get (f j) =
      ((T.retainedSeconds s a).map Prod.fst).get (f j') := by
    simpa only [List.get_eq_getElem, List.getElem_map, f, Fin.val_cast] using he
  exact Fin.ext (congrArg (fun n : Fin ((T.retainedSeconds s a).map Prod.fst).length => n.val)
    (hNodup.injective_get h'))

private theorem firstOrdinal_value (X : Arrays k M m) (i : Fin (L.firstCount m)) :
    (tileFirstList X)[T.firstOrdinals.get (Fin.cast T.firstOrdinals_length.symm i)]?.getD 0 =
      L.firstValue (T.states X) i := by
  have h := congrArg (fun l : List ℤ => l[i.val]?) (T.firstOrdinals_eval X)
  change _ = ((L.firstRecipes m)[i.val]'i.isLt).2 (T.states X)
  have hi : i.val < T.firstOrdinals.length := (Fin.cast T.firstOrdinals_length.symm i).isLt
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem i.isLt,
    Option.map_some, Option.some.injEq, List.get_eq_getElem, Fin.val_cast] using h

private theorem secondDescription_value (X : Arrays k M m) (i : Fin (L.secondCount s a)) :
    ((T.secondDescriptions s a).get (Fin.cast (T.secondDescriptions_length s a).symm i)).2.elim 1 (tileSumValue X) =
      L.secondValue s a (T.states X) i := by
  have h := congrArg (fun l : List (List ℕ × ℤ) => (l[i.val]?.map Prod.snd)) (T.secondDescriptions_eval s a X)
  change _ = ((L.secondRecipes s a)[i.val]'i.isLt).2 (T.states X)
  have hi : i.val < (T.secondDescriptions s a).length := (Fin.cast (T.secondDescriptions_length s a).symm i).isLt
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem i.isLt, Option.map_some,
    Option.some.injEq, List.get_eq_getElem, Fin.val_cast] using h

private theorem tileTerms_eval (X : Arrays k M m) (coeff : Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s a)) ℤ)
    (hZero : ∀ i j, ((T.secondDescriptions s a).get (Fin.cast (T.secondDescriptions_length s a).symm j)).2 = none →
      coeff i j = 0) :
    let right := ((T.retainedSeconds s a).map Prod.snd).map (tileSumValue X)
    bilinearValue (tileFirstList X).get (sparseMatrix (T.tileTerms s a coeff)) right.get =
      bilinearValue (L.firstValue (T.states X)) coeff (L.secondValue s a (T.states X)) := by
  classical
  let right := ((T.retainedSeconds s a).map Prod.snd).map (tileSumValue X)
  let desc (j : Fin (L.secondCount s a)) :=
    ((T.secondDescriptions s a).get (Fin.cast (T.secondDescriptions_length s a).symm j)).2
  let raw (j : Fin (T.retainedSeconds s a).length) := ((T.retainedSeconds s a).get j).1
  let keep := {j : Fin (L.secondCount s a) // (desc j).isSome}
  have hMem (j : Fin (T.retainedSeconds s a).length) : desc (raw j) = some ((T.retainedSeconds s a).get j).2 :=
    (T.retained_mem s a _ _).mp (List.get_mem ..)
  let lift (j : Fin (T.retainedSeconds s a).length) : keep := ⟨raw j, (hMem j).symm ▸ rfl⟩
  have hBij : Function.Bijective lift := by
    refine ⟨fun j j' h => T.retained_injective s a (congrArg Subtype.val h), ?_⟩
    intro q
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp q.property
    obtain ⟨j, hj⟩ := List.get_of_mem ((T.retained_mem s a q.val u).mpr hu)
    exact ⟨j, Subtype.ext (congrArg Prod.fst hj)⟩
  let e := Equiv.ofBijective lift hBij
  have hRight (j : Fin (T.retainedSeconds s a).length) :
      right[j.val]?.getD 0 = L.secondValue s a (T.states X) (raw j) := by
    have h := T.secondDescription_value s a X (raw j)
    change (desc (raw j)).elim 1 (tileSumValue X) = _ at h
    rw [hMem] at h
    simpa only [right, List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some,
      Option.getD_some, Option.elim_some, List.get_eq_getElem] using h
  have hInner (i : Fin (L.firstCount m)) :
      (∑ j : Fin (T.retainedSeconds s a).length, L.firstValue (T.states X) i *
          L.secondValue s a (T.states X) (raw j) * coeff i (raw j)) =
      ∑ j : Fin (L.secondCount s a), L.firstValue (T.states X) i * L.secondValue s a (T.states X) j * coeff i j := by
    let f (j : Fin (L.secondCount s a)) := L.firstValue (T.states X) i * L.secondValue s a (T.states X) j * coeff i j
    change (∑ j, f (e j).val) = ∑ j, f j
    rw [Equiv.sum_comp e (fun j : keep => f j.val)]
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => (desc j).isSome) (by simp) f, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    cases h : desc j with
    | none => simp [f, hZero i j h]
    | some _ => simp
  change bilinearValue (tileFirstList X).get (sparseMatrix (T.tileTerms s a coeff)) right.get = _
  rw [tileSparse_eval]
  unfold tileTerms
  rw [sum_flatMap]
  simp only [← List.ofFn_eq_map, List.sum_ofFn]
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn, sparseTermValue, T.firstOrdinal_value X, hRight]
  change (∑ i : Fin (L.firstCount m), ∑ j : Fin (T.retainedSeconds s a).length,
    L.firstValue (T.states X) i * L.secondValue s a (T.states X) (raw j) * coeff i (raw j)) = _
  simp only [hInner]
  rw [← FE1.quadValue_eq_bilinear (L.firstValue (T.states X)) (L.secondValue s a (T.states X))
    (fun ij => coeff ij.1 ij.2), FE1.quadValue_sum_prod]

theorem tileOutput_valid (hM : 0 < M) (hA : s.Admissible)
    (coeff : Fin M → Fin M → Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s a)) ℤ) :
    (T.tileOutput s a coeff).Valid k M m := by
  refine ⟨?_, List.length_ofFn, ?_⟩
  · intro u hu
    obtain ⟨⟨j, expr⟩, h, rfl⟩ := List.mem_map.mp hu
    have hExpr := (T.retained_mem s a j expr).mp h
    let i := Fin.cast (T.secondDescriptions_length s a).symm j
    have hTerm : (((T.secondDescriptions s a).get i).1, some expr) ∈ T.secondDescriptions s a := by
      have hPair : (((T.secondDescriptions s a).get i).1, some expr) = (T.secondDescriptions s a).get i := by
        exact Prod.ext rfl hExpr.symm
      rw [hPair]
      exact List.get_mem ..
    exact T.secondDescriptions_valid s a hM hA hTerm
  · intro terms hTerms t ht
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hTerms
    have hList (i j : Fin M) : ∀ t ∈ T.tileTerms s a (coeff i j),
        t.1 < 1 + k * m * M ∧ t.2.1 < (T.tileOutput s a coeff).1.length := by
      intro term hTerm
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hTerm
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨T.firstOrdinals_bounded (List.get_mem ..), by simpa only [tileOutput, List.length_map] using q.isLt⟩
    exact hList _ _ t ht

theorem tileOutput_eval (X : Arrays k M m)
    (coeff : Fin M → Fin M → Matrix (Fin (L.firstCount m)) (Fin (L.secondCount s a)) ℤ)
    (hZero : ∀ i j p q x, ((L.secondRecipes s a).get q).1 = L.constantKey x → coeff i j p q = 0)
    (i j : Fin M) :
    let out := T.tileOutput s a coeff
    bilinearValue (tileFirstList X).get (tileMatrix out i j) (tileSecondList X out).get =
      bilinearValue (L.firstValue (T.states X)) (coeff i j) (L.secondValue s a (T.states X)) := by
  let out := T.tileOutput s a coeff
  let code := Fin.cast (pow_two M).symm (finProdFinEquiv (i, j))
  have hCode : code.val = i.val * M + j.val := by
    change j.val + M * i.val = _
    ac_rfl
  have hTerms : out.2[i.val * M + j.val]? = some (T.tileTerms s a (coeff i j)) := by
    rw [← hCode]
    change (List.ofFn (fun u : Fin (M ^ 2) =>
      let (x, y) := finProdFinEquiv.symm (Fin.cast (pow_two M) u)
      T.tileTerms s a (coeff x y)))[code.val]? = _
    simp only [List.getElem?_ofFn, code.isLt, dite_eq_left]
    change some (T.tileTerms s a (coeff (finProdFinEquiv.symm (Fin.cast (pow_two M) code)).1
      (finProdFinEquiv.symm (Fin.cast (pow_two M) code)).2)) = _
    simp only [code, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
  have hMat : tileMatrix (n₁ := (tileFirstList X).length)
      (n₂ := (tileSecondList X out).length) out i j = sparseMatrix (T.tileTerms s a (coeff i j)) := by
    funext p q
    unfold tileMatrix sparseMatrix
    simp only [hTerms, Option.getD_some]
  change bilinearValue (tileFirstList X).get (tileMatrix out i j) (tileSecondList X out).get = _
  rw [hMat]
  apply T.tileTerms_eval s a X (coeff i j)
  intro p q hNone
  let u := Fin.cast (T.secondDescriptions_length s a).symm q
  have hPair : (((T.secondDescriptions s a).get u).1, none) ∈ T.secondDescriptions s a := by
    have hEq : (((T.secondDescriptions s a).get u).1, none) = (T.secondDescriptions s a).get u :=
      Prod.ext rfl hNone.symm
    rw [hEq]
    exact List.get_mem ..
  obtain ⟨x, hx⟩ := T.secondDescriptions_none s a hPair
  have hKeys : (T.secondDescriptions s a).map Prod.fst = (L.secondRecipes s a).map Prod.fst := by
    have h := congrArg (List.map Prod.fst) (T.secondDescriptions_eval s a X)
    simpa only [List.map_map, Function.comp_def] using h
  have hKey : ((T.secondDescriptions s a).get u).1 = ((L.secondRecipes s a).get q).1 := by
    have h := congrArg (fun l : List (List ℕ) => l[q.val]?) hKeys
    have hu : q.val < (T.secondDescriptions s a).length := u.isLt
    change _ = ((L.secondRecipes s a)[q.val]'q.isLt).1
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem q.isLt,
      Option.map_some, Option.some.injEq, List.get_eq_getElem, u, Fin.val_cast] using h
  exact hZero i j p q x (hKey.symm.trans hx)

end TileLayoutLabels

end Obfuscation.Bilinear

end
