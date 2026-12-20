module

public import Obfuscation.Lib.FE1.InstructionLevel

/-!
Checks the compiled first-list and easy second-list products, their sizes,
and agreement with the numerical probes in def:instruction-list.
Outside Lean: Lean's List.ofFn and Array.toList indexing equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

theorem firstProducts_size (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : ℕ) :
    (D.firstProducts literals candidates t).size = D.rawFirstCount t :=
  size_listProducts ..

theorem secondProducts_size (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : ℕ) :
    (D.secondProducts literals candidates t).size = D.rawSecondCount t := by
  simp only [secondProducts, List.size_toArray, List.length_ofFn]

theorem firstProducts_spec (literals : RootLiterals k M m roots) (seeds : List BitPointer)
    (hLiterals : ∀ i q a j, literals i q a j ∈ seeds) (hSeeds : (seeds ++ D.weightPointers).Nodup)
    (t : ℕ) (j : Fin (D.rawFirstCount t)) :
    let product := (D.firstProducts literals (seeds ++ D.weightPointers) t)[j.val]?.getD ⟨false, []⟩
    product.pointers.length ≤ 4 * (k + 1) ^ 2 ∧
    ∀ read, D.numericalFirst (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t j =
      if product.value read then 1 else 0 :=
  listProducts_spec hSeeds _ j (D.numericalFirst_product literals seeds hLiterals t j)

private def easySecondEntries (literals : RootLiterals k M m roots) (t : ℕ) :
    PointerRead → Fin (D.rawSecondCount t) → ℤ :=
  fun read => let arrays := probeArrays literals read
    D.numericalSecond arrays (D.numericalForest (D.probeWeights read) arrays) t false

private theorem secondProducts_get (literals : RootLiterals k M m roots) (candidates : List BitPointer)
    (t : ℕ) (j : Fin (D.rawSecondCount t)) :
    (D.secondProducts literals candidates t)[j.val]? =
      some (if omissionKey (D.secondKey t j) then none
        else (listProducts candidates (D.easySecondEntries literals t))[j.val]?) := by
  simp only [secondProducts, List.getElem?_toArray, List.getElem?_ofFn, j.isLt, dite_eq_left]
  rfl

theorem secondProducts_spec (literals : RootLiterals k M m roots) (seeds : List BitPointer)
    (hLiterals : ∀ i q a j, literals i q a j ∈ seeds) (hSeeds : (seeds ++ D.weightPointers).Nodup)
    (t : ℕ) (j : Fin (D.rawSecondCount t)) (hEasy : omissionKey (D.secondKey t j) = false) :
    let product := ((D.secondProducts literals (seeds ++ D.weightPointers) t)[j.val]?.join).getD
      ⟨false, []⟩
    product.pointers.length ≤ 4 * (k + 1) ^ 2 ∧
    ∀ read, D.numericalSecond (probeArrays literals read)
      (D.numericalForest (D.probeWeights read) (probeArrays literals read)) t false j =
        if product.value read then 1 else 0 := by
  simp only [D.secondProducts_get, hEasy, Bool.false_eq_true, ite_false, Option.join_some]
  exact listProducts_spec hSeeds (D.easySecondEntries literals t) j
    (D.numericalSecond_product literals seeds hLiterals t j hEasy)

theorem firstProducts_mem_length (literals : RootLiterals k M m roots) (seeds : List BitPointer)
    (hLiterals : ∀ i q a j, literals i q a j ∈ seeds) (hSeeds : (seeds ++ D.weightPointers).Nodup)
    (t : ℕ) (product : BitProduct)
    (hp : product ∈ (D.firstProducts literals (seeds ++ D.weightPointers) t).toList) :
    product.pointers.length ≤ 4 * (k + 1) ^ 2 := by
  let A := D.firstProducts literals (seeds ++ D.weightPointers) t
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
  have hLt : i.val < D.rawFirstCount t := by
    have h : i.val < A.size := by simpa only [Array.length_toList] using i.isLt
    exact h.trans_eq (D.firstProducts_size literals _ t)
  let j : Fin (D.rawFirstCount t) := ⟨i.val, hLt⟩
  have hGet : A[j.val]? = some product := by
    rw [← Array.getElem?_toList]
    exact (List.getElem?_eq_getElem i.isLt).trans (congrArg some hi)
  have h := (D.firstProducts_spec literals seeds hLiterals hSeeds t j).1
  change (A[j.val]?.getD ⟨false, []⟩).pointers.length ≤ _ at h
  simpa only [hGet, Option.getD_some] using h

theorem secondProducts_mem_length (literals : RootLiterals k M m roots) (seeds : List BitPointer)
    (hLiterals : ∀ i q a j, literals i q a j ∈ seeds) (hSeeds : (seeds ++ D.weightPointers).Nodup)
    (t : ℕ) (product : BitProduct)
    (hp : some product ∈ (D.secondProducts literals (seeds ++ D.weightPointers) t).toList) :
    product.pointers.length ≤ 4 * (k + 1) ^ 2 := by
  let A := D.secondProducts literals (seeds ++ D.weightPointers) t
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
  have hLt : i.val < D.rawSecondCount t := by
    have h : i.val < A.size := by simpa only [Array.length_toList] using i.isLt
    exact h.trans_eq (D.secondProducts_size literals _ t)
  let j : Fin (D.rawSecondCount t) := ⟨i.val, hLt⟩
  have hGet : A[j.val]? = some (some product) := by
    rw [← Array.getElem?_toList]
    exact (List.getElem?_eq_getElem i.isLt).trans (congrArg some hi)
  have hEasy : omissionKey (D.secondKey t j) = false := by
    have h := (D.secondProducts_get literals (seeds ++ D.weightPointers) t j).symm.trans hGet
    cases he : omissionKey (D.secondKey t j)
    · rfl
    · simp only [he, ite_true, Option.some.injEq] at h
      cases h
  have h := (D.secondProducts_spec literals seeds hLiterals hSeeds t j hEasy).1
  change ((A[j.val]?.join).getD ⟨false, []⟩).pointers.length ≤ _ at h
  simpa only [hGet, Option.join_some, Option.getD_some] using h

end DescentPlan

end Obfuscation.FE1

end
