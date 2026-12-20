module

public import Obfuscation.Lib.FE1.PublicWorkSizes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
Checks the length of the actual serialized public-work instructions
using the factor limit and a common bound on their natural-number fields.
Outside Lean: cslib-frontier's length_encNat_le_log2,
cslib's length_delimit, Lean's List.length_flatMap and List.length_ofFn,
and Mathlib's Finset.sum_le_sum.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Turing.MultiTapeTM WordParser

/-- The numeric fields, including the constructor tag, of a serialized pointer. -/
def BitPointer.numericFields : BitPointer → List ℕ
  | .seed u a j i _ => [0, u, a, j, i]
  | .gridWeight n v g b => [1, n, v, g, b]
  | .matchingWeight n v m b => [2, n, v, m, b]

/-- The shape and offset fields preceding the selector's omission list. -/
def SelectionInstructions.headerFields (S : SelectionInstructions) : List ℕ :=
  [S.node, S.matchingCap, S.grids, S.matchings, S.tapeStart,
    S.firstStart, S.secondStart, S.columnStart]

/-- A common maximum length for any natural at most the supplied bound. -/
def natFieldWidth (bound : ℕ) : ℕ :=
  2 * (bound.log2 + 1) + 1

theorem natWord_length_le_fieldWidth {n bound : ℕ} (h : n ≤ bound) :
    (natWord n).length ≤ natFieldWidth bound := by
  rw [natWord, length_delimit, natFieldWidth]
  have hlen := length_encNat_le_log2 h
  omega

private theorem listWord_length_le {A : Type} (encode : A → List Bool)
    (xs : List A) {bound width : ℕ} (hx : xs.length ≤ bound)
    (h : ∀ x ∈ xs, (encode x).length ≤ width) :
    (listWord encode xs).length ≤ natFieldWidth bound + xs.length * width := by
  have sumLength (ys : List A) (hy : ∀ y ∈ ys, (encode y).length ≤ width) :
      (ys.flatMap encode).length ≤ ys.length * width := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
      rw [Nat.add_comm (ys.length * width)]
      exact Nat.add_le_add (hy y List.mem_cons_self) (ih fun z hz => hy z (List.mem_cons_of_mem _ hz))
  unfold listWord
  rw [List.length_append]
  exact Nat.add_le_add (natWord_length_le_fieldWidth hx) (sumLength xs h)

private theorem BitPointer.word_length_le (p : BitPointer) {bound : ℕ} (hb : 5 ≤ bound)
    (h : ∀ n ∈ p.numericFields, n ≤ bound) :
    p.word.length ≤ 7 * natFieldWidth bound := by
  have hLen : p.numericFields.length = 5 := by cases p <;> rfl
  have hList := listWord_length_le natWord p.numericFields (hLen ▸ hb)
    (fun n hn => natWord_length_le_fieldWidth (h n hn))
  rw [hLen] at hList
  have hPos : 0 < natFieldWidth bound := by unfold natFieldWidth; omega
  cases p <;> simp only [BitPointer.word, BitPointer.numericFields, List.length_append,
    List.length_cons, List.length_nil] at hList ⊢ <;> omega

private theorem BitProduct.word_length_le (p : BitProduct) {bound limit : ℕ} (hb : 5 ≤ bound)
    (hLimit : limit ≤ bound) (hLen : p.pointers.length ≤ limit)
    (h : ∀ pointer ∈ p.pointers, ∀ n ∈ pointer.numericFields, n ≤ bound) :
    p.word.length ≤ (2 + 7 * limit) * natFieldWidth bound := by
  have hList := listWord_length_le BitPointer.word p.pointers (hLen.trans hLimit)
    (fun q hq => q.word_length_le hb (h q hq))
  have hPos : 0 < natFieldWidth bound := by unfold natFieldWidth; omega
  rw [BitProduct.word, List.length_cons]
  calc
    _ ≤ (natFieldWidth bound + p.pointers.length * (7 * natFieldWidth bound)) + 1 :=
      Nat.add_le_add_right hList _
    _ ≤ (natFieldWidth bound + limit * (7 * natFieldWidth bound)) + natFieldWidth bound :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLen) _) hPos
    _ = _ := by ring

private theorem SelectionInstructions.word_length_le (S : SelectionInstructions)
    {bound : ℕ} (hb : 8 ≤ bound) (hMass : S.publicWorkMass ≤ bound)
    (active : 0 < S.triples) (hCount : S.omissions.size = S.triples)
    (hFields : ∀ n ∈ S.headerFields, n ≤ bound)
    (hOmissions : ∀ n ∈ S.omissions.toList, n ≤ bound) :
    S.word.length ≤ 11 * natFieldWidth bound * S.publicWorkMass := by
  have hCount' : S.omissions.toList.length ≤ S.publicWorkMass := by
    rw [Array.length_toList, hCount]
    exact S.triples_le_mass
  have hHeader := listWord_length_le natWord S.headerFields (by exact hb)
    (fun n hn => natWord_length_le_fieldWidth (hFields n hn))
  have hList := listWord_length_le natWord S.omissions.toList (hCount'.trans hMass)
    (fun n hn => natWord_length_le_fieldWidth (hOmissions n hn))
  have hm : 1 ≤ S.publicWorkMass := S.publicWorkMass_pos active
  change (listWord natWord S.headerFields ++ listWord natWord S.omissions.toList).length ≤ _
  rw [List.length_append]
  calc
    _ ≤ (natFieldWidth bound + 8 * natFieldWidth bound) +
        (natFieldWidth bound + S.omissions.toList.length * natFieldWidth bound) :=
      Nat.add_le_add hHeader hList
    _ = (10 + S.omissions.toList.length) * natFieldWidth bound := by ring
    _ ≤ (11 * S.publicWorkMass) * natFieldWidth bound := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem sumFlatMap_length_le {A : Type} (xs : List A) (encode : A → List Bool)
    (charge : A → ℕ) (factor : ℕ) (h : ∀ x ∈ xs, (encode x).length ≤ factor * charge x) :
    (xs.flatMap encode).length ≤ factor * (xs.map charge).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem LevelInstructions.word_length_le (L : LevelInstructions)
    {bound limit : ℕ} (hb : 8 ≤ bound) (hLimit : limit ≤ bound)
    (hLevel : 1 + L.first.size + L.second.size +
      (L.selectors.map SelectionInstructions.publicWorkMass).sum ≤ bound)
    (hRow : L.rowStart ≤ bound)
    (hF : ∀ p ∈ L.first.toList, p.pointers.length ≤ limit ∧
      ∀ q ∈ p.pointers, ∀ n ∈ q.numericFields, n ≤ bound)
    (hS : ∀ p, some p ∈ L.second.toList → p.pointers.length ≤ limit ∧
      ∀ q ∈ p.pointers, ∀ n ∈ q.numericFields, n ≤ bound)
    (hSel : ∀ S ∈ L.selectors, 0 < S.triples ∧ S.omissions.size = S.triples ∧
      (∀ n ∈ S.headerFields, n ≤ bound) ∧ (∀ n ∈ S.omissions.toList, n ≤ bound)) :
    L.word.length ≤ (12 + 7 * limit) * natFieldWidth bound *
      (1 + L.first.size + L.second.size + (L.selectors.map SelectionInstructions.publicWorkMass).sum) := by
  let B := natFieldWidth bound
  let factor := (12 + 7 * limit) * B
  have hB : 0 < B := by dsimp [B, natFieldWidth]; omega
  have hFrame : 4 * B ≤ factor := Nat.mul_le_mul_right _ (by omega)
  have hFirst := listWord_length_le BitProduct.word L.first.toList (by simpa using (show L.first.size ≤ bound by omega))
    (width := factor) (fun p hp =>
      (p.word_length_le (by omega) hLimit (hF p hp).1 (hF p hp).2).trans
        (Nat.mul_le_mul_right _ (by omega)))
  have secondBound (p : Option BitProduct) (hp : p ∈ L.second.toList) :
      (secondInstructionWord p).length ≤ factor := by
    cases p with
    | none =>
      change 1 ≤ factor
      omega
    | some p =>
      change p.word.length + 1 ≤ factor
      have h := p.word_length_le (by omega) hLimit (hS p hp).1 (hS p hp).2
      refine (Nat.add_le_add h hB).trans ?_
      change (2 + 7 * limit) * B + B ≤ (12 + 7 * limit) * B
      calc
        _ = (3 + 7 * limit) * B := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hSecond := listWord_length_le secondInstructionWord L.second.toList
    (by simpa using (show L.second.size ≤ bound by omega)) secondBound
  have selectorsSum (S : SelectionInstructions) (hs : S ∈ L.selectors) :
      S.publicWorkMass ≤ (L.selectors.map SelectionInstructions.publicWorkMass).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hs)
  have hSelLength : L.selectors.length ≤ bound := by
    have hPos (S : SelectionInstructions) (hs : S ∈ L.selectors) :
        1 ≤ S.publicWorkMass := S.publicWorkMass_pos (hSel S hs).1
    have length_le_sum (xs : List SelectionInstructions) (h : ∀ S ∈ xs, 1 ≤ S.publicWorkMass) :
        xs.length ≤ (xs.map SelectionInstructions.publicWorkMass).sum := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        rw [Nat.add_comm xs.length]
        exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hSum := length_le_sum L.selectors hPos
    omega
  have hSelectors : (listWord SelectionInstructions.word L.selectors).length ≤
      B + factor * (L.selectors.map SelectionInstructions.publicWorkMass).sum := by
    rw [listWord, List.length_append]
    apply Nat.add_le_add (natWord_length_le_fieldWidth hSelLength)
    apply sumFlatMap_length_le
    intro S hs
    obtain ⟨active, hOmit, hFields, hOmFields⟩ := hSel S hs
    have hm := selectorsSum S hs
    exact (S.word_length_le hb (show S.publicWorkMass ≤ bound by omega)
      active hOmit hFields hOmFields).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have hN := natWord_length_le_fieldWidth hRow
  simp only [LevelInstructions.word, List.length_append]
  simp only [Array.length_toList] at hFirst hSecond
  change _ ≤ factor * _
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, mul_one]
  simp only [Nat.mul_comm factor (L.first.size), Nat.mul_comm factor (L.second.size)]
  omega

theorem InstructionList.word_length_le_publicWorkMass {k : ℕ} (ins : InstructionList k)
    {bound limit : ℕ} (hb : 8 ≤ bound) (hk : k ≤ bound) (hLimit : limit ≤ bound)
    (hMass : ins.publicWorkMass ≤ bound) (hPrefix : ins.prefixWidth ≤ bound)
    (hRow : ∀ t, (ins.levels t).rowStart ≤ bound)
    (hFirst : ∀ t, ∀ p ∈ (ins.levels t).first.toList, p.pointers.length ≤ limit ∧
      ∀ q ∈ p.pointers, ∀ n ∈ q.numericFields, n ≤ bound)
    (hSecond : ∀ t, ∀ p, some p ∈ (ins.levels t).second.toList → p.pointers.length ≤ limit ∧
      ∀ q ∈ p.pointers, ∀ n ∈ q.numericFields, n ≤ bound)
    (hSelectors : ∀ t, ∀ S ∈ (ins.levels t).selectors, 0 < S.triples ∧ S.omissions.size = S.triples ∧
      (∀ n ∈ S.headerFields, n ≤ bound) ∧ (∀ n ∈ S.omissions.toList, n ≤ bound)) :
    ins.word.length ≤ (12 + 7 * limit) * natFieldWidth bound * ins.publicWorkMass := by
  let charge (L : LevelInstructions) := 1 + L.first.size + L.second.size +
    (L.selectors.map SelectionInstructions.publicWorkMass).sum
  let factor := (12 + 7 * limit) * natFieldWidth bound
  have hLevels := sumFlatMap_length_le (List.ofFn ins.levels) LevelInstructions.word charge factor
    (by
      intro L hL
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hL
      exact (ins.levels t).word_length_le hb hLimit ((ins.levelSize_le_publicWorkMass t).trans hMass)
        (hRow t) (hFirst t) (hSecond t) (hSelectors t))
  have hSum : ((List.ofFn ins.levels).map charge).sum = ∑ t : Fin k, charge (ins.levels t) := by
    simp only [List.map_ofFn, Fin.sum_ofFn, Function.comp_apply]
  rw [hSum] at hLevels
  have hCount : (List.ofFn ins.levels).length ≤ bound := List.length_ofFn.trans_le hk
  have hTop : 2 * natFieldWidth bound ≤ factor := Nat.mul_le_mul_right _ (by omega)
  unfold InstructionList.word listWord
  simp only [List.length_append]
  calc
    _ ≤ natFieldWidth bound + (natFieldWidth bound + factor * ∑ t : Fin k, charge (ins.levels t)) :=
      Nat.add_le_add (natWord_length_le_fieldWidth hPrefix)
        (Nat.add_le_add (natWord_length_le_fieldWidth hCount) hLevels)
    _ ≤ factor * ins.publicWorkMass := by
      rw [InstructionList.publicWorkMass, Nat.mul_add, mul_one]
      change _ ≤ factor + factor * ∑ t : Fin k, charge (ins.levels t)
      omega

end Obfuscation.FE1

end
