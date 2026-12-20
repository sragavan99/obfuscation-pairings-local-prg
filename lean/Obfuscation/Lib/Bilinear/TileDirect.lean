module

public import Obfuscation.Lib.Bilinear.TileEndpoint
public import Obfuscation.Defs.Bilinear.BilinearForm
import Mathlib.Tactic.Ring

/-!
Outside Lean: Lean's list indexing and range lemmas (`List.getElem_append_left`,
`List.getElem_append_right`, `List.getElem_range`) and Mathlib's finite sum and product
identities (`Finset.sum_ite_eq'`, `List.prod_ofFn`).

Checks the direct public readout, its validity, and its evaluation for every array.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped BigOperators

private theorem flatMap_length_uniform {A B : Type} {n : ℕ} (xs : List A) (f : A → List B)
    (hf : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  simp [List.length_flatMap, hf, List.map_const', List.sum_replicate]

private theorem get_flatMap_uniform {A B : Type} {n : ℕ} (xs : List A) (f : A → List B)
    (hf : ∀ x, (f x).length = n) (i j : ℕ) (hi : i < xs.length) (hj : j < n) :
    (xs.flatMap f)[i * n + j]'(by
      rw [flatMap_length_uniform xs f hf]
      calc
        _ < i * n + n := Nat.add_lt_add_left hj _
        _ = (i + 1) * n := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hi) = (f xs[i])[j]'(by rw [hf]; exact hj) := by
  induction xs generalizing i with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [hf]; exact hj)
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hf, Nat.succ_mul]; omega)]
      simp only [hf, Nat.succ_mul, Nat.add_right_comm _ n j, Nat.add_sub_cancel]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem tileInput_lookup {k M m : ℕ} (a : Addresses k M m) (q : Fin k) (i : Fin M) :
    (tileInput a).2.2[q.val * M + i.val]? = some (a q i).val := by
  let xs := List.finRange k
  let f := fun t : Fin k => List.ofFn (fun row : Fin M => (a t row).val)
  have hLen (t) : (f t).length = M := List.length_ofFn
  have hq : q.val < xs.length := by simp [xs]
  have hget := get_flatMap_uniform xs f hLen q.val i.val hq i.isLt
  have hIndex : xs[q.val] = q := Fin.ext (by simp [xs])
  have hVal : (f xs[q.val])[i.val]'(by rw [hLen]; exact i.isLt) = (a q i).val := by
    simp only [hIndex, f, List.getElem_ofFn]
  have hFlat := hget.trans hVal
  exact (List.getElem?_eq_getElem _).trans (congrArg some hFlat)

def tileDirectSum (k : ℕ) (input : TileInput) (cell : ℕ) : TileSum :=
  [(List.range k).map fun q => (q, input.2.2[q * input.1 + cell / input.1]?.getD 0, cell % input.1)]

/-- One ordinary product and one coefficient-one entry for each cell. -/
def tileDirectOutput (k : ℕ) (input : TileInput) : TileOutput :=
  let cells := List.range (input.1 ^ 2)
  (cells.map (tileDirectSum k input), cells.map fun cell => [(0, cell, 1)])

theorem tileDirectOutput_length (k : ℕ) (input : TileInput) :
    (tileDirectOutput k input).1.length = input.1 ^ 2 := by simp [tileDirectOutput]

theorem tileDirectOutput_valid {k M m : ℕ} (hM : 0 < M) (a : Addresses k M m) :
    (tileDirectOutput k (tileInput a)).Valid k M m := by
  refine ⟨?_, by simp [tileDirectOutput, tileInput], ?_⟩
  · intro sum hSum
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hSum
    have hu' : u < M ^ 2 := List.mem_range.mp hu
    refine ⟨hM, ?_⟩
    intro prod hProd
    simp only [tileDirectSum, List.mem_singleton] at hProd
    subst prod
    refine ⟨by simp, ?_⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    let q' : Fin k := ⟨q, List.mem_range.mp hq⟩
    let i : Fin M := ⟨u / M, (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [pow_two] using hu')⟩
    change q < k ∧ ((tileInput a).2.2[q * M + i.val]?.getD 0) < m ∧ u % M < M
    rw [show (tileInput a).2.2[q * M + i.val]? = some (a q' i).val from tileInput_lookup a q' i]
    exact ⟨q'.isLt, (a q' i).isLt, Nat.mod_lt _ hM⟩
  · intro terms hTerms t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hTerms
    simp only [List.mem_singleton] at ht
    subst t
    rw [tileDirectOutput_length]
    refine ⟨?_, List.mem_range.mp hu⟩
    change 0 < 1 + k * m * M
    omega

private theorem tileDirectOutput_read {k M m : ℕ} (a : Addresses k M m) (X : Arrays k M m)
    (i j : Fin M) :
    let code := i.val * M + j.val
    let l₂ := tileSecondList X (tileDirectOutput k (tileInput a))
    l₂[code]? = some (arrayProduct a X i j) := by
  let n := i.val * M + j.val
  have hn : n < M ^ 2 := by
    rw [pow_two]
    calc
      _ < i.val * M + M := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
  have hDiv : n / M = i.val := by
    unfold n
    rw [Nat.mul_comm i.val, Nat.mul_add_div (Fin.pos j), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hMod : n % M = j.val := by
    unfold n
    rw [Nat.mul_add_mod_of_lt j.isLt]
  have hGet : (List.range (M ^ 2))[n]? = some n :=
    (List.getElem?_eq_getElem (by simpa using hn)).trans (congrArg some (List.getElem_range _))
  simp only [tileSecondList, tileDirectOutput, tileInput]
  change ((List.range (M ^ 2)).map (tileDirectSum k (tileInput a)) |>.map
    (fun s => (s.map fun p => (p.map (TileEntry.value X)).prod).sum))[n]? = _
  simp only [List.getElem?_map, hGet, Option.map_some, Option.some.injEq, tileDirectSum, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hRange : List.range k = List.ofFn (fun q : Fin k => q.val) := by simp [List.ofFn_eq_map]
  rw [hRange, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro q _
  change TileEntry.value X (q.val, (tileInput a).2.2[q.val * M + n / M]?.getD 0, n % M) = _
  rw [hDiv, hMod, tileInput_lookup, Option.getD_some]
  exact dite_eq_left (show TileEntry.Valid k M m (q.val, (a q i).val, j.val) from ⟨q.isLt, (a q i).isLt, j.isLt⟩)

theorem tileDirectOutput_decodes {k M m : ℕ} (a : Addresses k M m) (X : Arrays k M m)
    (i j : Fin M) :
    let out := tileDirectOutput k (tileInput a)
    arrayProduct a X i j = bilinearValue (tileFirstList X).get (tileMatrix out i j) (tileSecondList X out).get := by
  let out := tileDirectOutput k (tileInput a)
  let l := tileFirstList X
  let r := tileSecondList X out
  let code := i.val * M + j.val
  have hLen : r.length = M ^ 2 := by simp only [r, tileSecondList, List.length_map, out, tileDirectOutput_length, tileInput]
  have hCode : code < M ^ 2 := by
    calc
      _ < i.val * M + M := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * M := by ring
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ i.isLt
  let idx : Fin r.length := ⟨code, hLen.symm ▸ hCode⟩
  let first : Fin l.length := ⟨0, Nat.zero_lt_succ _⟩
  have hCodeGet : out.2[code]? = some [(0, code, 1)] := by
    have hGet : (List.range (M ^ 2))[code]? = some code :=
      (List.getElem?_eq_getElem (by simpa using hCode)).trans (congrArg some (List.getElem_range _))
    simp only [out, tileDirectOutput, tileInput, List.getElem?_map, hGet, Option.map_some]
  have hEntry (p : Fin l.length) (q : Fin r.length) :
      tileMatrix out i j p q = if p = first ∧ q = idx then 1 else 0 := by
    have hp : p.val = 0 ↔ p = first := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have hq : q.val = code ↔ q = idx := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    unfold tileMatrix
    simp only [show i.val * M + j.val = code from rfl, hCodeGet, Option.getD_some, List.filter_cons,
      beq_iff_eq, Bool.and_eq_true, eq_comm (a := 0), eq_comm (a := code), hp, hq,
      List.filter_nil]
    split <;> rfl
  have hFirst : l.get first = 1 := rfl
  have hRead : r.get idx = arrayProduct a X i j := by
    have h := tileDirectOutput_read a X i j
    change r[code]? = some _ at h
    rw [List.getElem?_eq_getElem idx.isLt, Option.some.injEq] at h
    exact h
  change _ = bilinearValue l.get (tileMatrix out i j) r.get
  unfold bilinearValue Matrix.mulVec dotProduct
  simp only [hEntry, ite_and, ite_mul, one_mul, zero_mul]
  have hSum (p : Fin l.length) :
      (∑ q : Fin r.length, if p = first then if q = idx then r.get q else 0 else 0) =
        if p = first then r.get idx else 0 := by
    split <;> simp [Finset.sum_ite_eq']
  simp only [hSum, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hFirst, one_mul, hRead]

def tileArrayOrdinal {k M m : ℕ} (q : Fin k) (a : Fin m) (j : Fin M) : ℕ :=
  1 + q.val * (m * M) + a.val * M + j.val

theorem tileFirstList_get_array {k M m : ℕ} (X : Arrays k M m) (q : Fin k) (a : Fin m) (j : Fin M) :
    (tileFirstList X)[tileArrayOrdinal q a j]? = some (X q a j) := by
  let row (q' : Fin k) (a' : Fin m) := List.ofFn (X q' a')
  let inner (q' : Fin k) := (List.finRange m).flatMap (row q')
  have hRow (q' : Fin k) (a' : Fin m) : (row q' a').length = M := List.length_ofFn
  have hInner (q' : Fin k) : (inner q').length = m * M := by
    simpa [inner] using flatMap_length_uniform (List.finRange m) (row q') (hRow q')
  have hIndex : a.val * M + j.val < m * M := by
    calc
      _ < a.val * M + M := Nat.add_lt_add_left j.isLt _
      _ = (a.val + 1) * M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ a.isLt
  have hOuter := get_flatMap_uniform (List.finRange k) inner hInner q.val (a.val * M + j.val)
    (by simp) hIndex
  have hInnerGet := get_flatMap_uniform (List.finRange m) (row q) (hRow q) a.val j.val (by simp) j.isLt
  have hGet : ((List.finRange k).flatMap inner)[q.val * (m * M) + (a.val * M + j.val)]? = some (X q a j) := by
    have hq : (List.finRange k)[q.val] = q := Fin.ext (by simp)
    have ha : (List.finRange m)[a.val] = a := Fin.ext (by simp)
    simp only [hq] at hOuter
    simp only [ha, row, List.getElem_ofFn] at hInnerGet
    exact (List.getElem?_eq_getElem _).trans (congrArg some (hOuter.trans hInnerGet))
  change (1 :: (List.finRange k).flatMap inner)[tileArrayOrdinal q a j]? = _
  rw [show tileArrayOrdinal q a j = (q.val * (m * M) + (a.val * M + j.val)) + 1 by unfold tileArrayOrdinal; omega,
    List.getElem?_cons_succ]
  exact hGet

end Obfuscation.Bilinear

end
