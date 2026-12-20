module

public import Obfuscation.Defs.Bilinear.ConstructionDecoding
import Obfuscation.Lib.Bilinear.PrivateSumBounds
import Obfuscation.Lib.Bilinear.Floors
import Obfuscation.Proofs.lem_matching_identity
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
Outside Lean: `CslibFrontier.Foundations.Data.List.RowMajor`
(`List.getElem?_flatMap_mul_add`), Lean's list indexing lemmas, and
Mathlib's `Finset.sum_ite_eq'` and integer-to-`ZMod` cast.

Checks the direct and matching decoding clauses of cor:descents.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)

theorem ConstructionInputs.directDecodes_all (X : c.RootArrays) : c.directDecodes X := by
  intro root i j
  let blockRow := fun (r : Fin c.rootCount) (row : Fin M) =>
    List.ofFn fun col : Fin M => arrayProduct (c.rootAddresses r) (X r) row col
  let block := fun r => (List.finRange M).flatMap (blockRow r)
  let products := (List.finRange c.rootCount).flatMap block
  let l := c.directLists X (firstRound c.setup.rounds_pos)
  let inside := i.val * M + j.val
  let code := root.val * M ^ 2 + inside
  have rowLen (r row) : (blockRow r row).length = M := List.length_ofFn
  have blockLen (r) : (block r).length = M ^ 2 := by simp [block, List.length_flatMap, rowLen, pow_two]
  have hInside : inside < M ^ 2 := by
    dsimp only [inside]
    rw [pow_two]
    calc
      _ < i.val * M + M := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
  have hProdLen : products.length = c.rootCount * M ^ 2 := by
    simp [products, List.length_flatMap, blockLen]
  have hCode : code < products.length := by
    rw [hProdLen]
    dsimp only [code]
    calc
      _ < root.val * M ^ 2 + M ^ 2 := Nat.add_lt_add_left hInside _
      _ = (root.val + 1) * M ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ root.isLt
  have readProd : products[code]? = some (arrayProduct (c.rootAddresses root) (X root) i j) := by
    have outer := List.getElem?_flatMap_mul_add (List.finRange c.rootCount) block (M ^ 2)
      (fun r _ => blockLen r) (i := root.val) (j := inside) (by simp) hInside
    have inner := List.getElem?_flatMap_mul_add (List.finRange M) (blockRow root) M
      (fun row _ => rowLen root row) (i := i.val) (j := j.val) (by simp) j.isLt
    have rEq : (List.finRange c.rootCount)[root.val] = root := by simp
    have iEq : (List.finRange M)[i.val] = i := by simp
    rw [rEq] at outer
    rw [iEq] at inner
    change products[code]? = some _
    rw [outer, show (block root)[inside]? = (blockRow root i)[j.val]? from inner]
    simp [blockRow, j.isLt]
  have hRight : l.2 = padListToThree products := rfl
  have hSize : code < l.2.length := by
    rw [hRight, padListToThree, List.length_append]
    omega
  let first : Fin l.1.length := ⟨0, by change 0 < 3; decide⟩
  let target : Fin l.2.length := ⟨code, hSize⟩
  have hFirst : l.1.get first = 1 := rfl
  have hTarget : l.2.get target = arrayProduct (c.rootAddresses root) (X root) i j := by
    have appendBound : code < (products ++ List.replicate (3 - products.length) (0 : ℤ)).length :=
      hCode.trans_le (List.length_append .. ▸ Nat.le_add_right _ _)
    change (products ++ List.replicate (3 - products.length) 0)[code]'appendBound = _
    rw [List.getElem_append_left hCode]
    exact Option.some.inj ((List.getElem?_eq_getElem hCode).symm.trans readProd)
  have coefficient (a : Fin l.1.length) (b : Fin l.2.length) :
      c.directMatrix root i j a b = if a = first ∧ b = target then 1 else 0 := by
    have left : a.val = 0 ↔ a = first := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have right : b.val = code ↔ b = target := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    unfold ConstructionInputs.directMatrix
    simp only [show root.val * M ^ 2 + i.val * M + j.val = code by dsimp [code, inside]; omega, left, right]
  change _ = bilinearValue l.1.get (c.directMatrix root i j) l.2.get
  simp only [bilinearValue, Matrix.mulVec, dotProduct, coefficient, ite_and, ite_mul, one_mul, zero_mul]
  have rowSum (a : Fin l.1.length) :
      (∑ b : Fin l.2.length, if a = first then if b = target then l.2.get b else 0 else 0) =
      if a = first then l.2.get target else 0 := by
    split <;> simp [Finset.sum_ite_eq']
  simp only [rowSum, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hFirst, one_mul, hTarget]

theorem ConstructionInputs.matchingDecodes_of_bit {F : List c.Node} (hA : c.schedule.Admissible)
    (bit : ∀ p ∈ F, p.state.Bit) : c.matchingDecodes F := by
  intro node hn ν round
  rcases node with ⟨r, address, S⟩
  change r = ν.round at round
  subst r
  dsimp only
  intro grid C
  let a := c.rootAddresses address.root
  let s := c.schedule
  have b := privateSum_matching_bounds (s.r_pos M ν) S (bit ⟨ν.round, address, S⟩ hn) a grid C
  have matching := partition_isMatching C.property
  have exactValue := (Obfuscation.lem_matching_identity c.setup s ν a S grid C.val matching).1
  refine ⟨b.1, b.2, s.r_le c.setup.rows_pos hA ν, fun p hp => ?_⟩
  have h := exactValue p hp
  exact ⟨h, fun q _ => congrArg (fun x : ℤ => (x : ZMod q)) h⟩

end Obfuscation.Bilinear

end
