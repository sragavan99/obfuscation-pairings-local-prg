module

public import Obfuscation.Defs.FE1.SchemeWords
import Obfuscation.Lib.FE1.NativeLengthWords
import Obfuscation.Lib.FE1.OrderFairTape
import Mathlib.Data.List.OfFn

/-!
Outside Lean: cslib-frontier's `Cslib.BitString.ofFn_blocksEquiv_symm` and `Cslib.BitString.ofList_ofFn`,
Mathlib's `List.ofFn_getElem_eq_map` and `List.idxOf_get`, and Lean's list slice laws.
Checks that the native ciphertext parser reads back the matrix and all transmitted quadratic fields.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.BitString

private theorem readFixed_appended {width : ℕ} (a b : List Bool) (fits : a.length = width) :
    WordParser.readFixed width (a ++ b) = some (ofList width a, b) := by
  subst width
  simp [WordParser.readFixed]

private theorem packFairBlock_eq_flatMap {count width : ℕ} (words : Fin count → def_bits width) :
    packFairBlock words = (List.finRange count).flatMap (List.ofFn ∘ words) := by
  rw [packFairBlock, ofFn_blocksEquiv_symm, List.flatMap_def, ← List.ofFn_eq_map]
  rfl

private theorem packFairBlock_get_eq_flatMap {α : Type} (indices : List α)
    {width : ℕ} (words : α → def_bits width) :
    packFairBlock (fun i => words (indices.get i)) = indices.flatMap (List.ofFn ∘ words) := by
  rw [packFairBlock, ofFn_blocksEquiv_symm, List.flatMap_def]
  exact congrArg List.flatten (List.ofFn_getElem_eq_map indices (List.ofFn ∘ words))

private theorem tapeWord_inside {width start count : ℕ} (word : List Bool)
    (offset : ℕ) (fits : offset + width ≤ count) :
    tapeWord width offset (List.ofFn (tapeWord count start word)) =
      tapeWord width (start + offset) word := by
  funext i
  have hi : offset + i.val < count := by omega
  simp only [tapeWord, ofList, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some, Nat.add_assoc]

private theorem tapeWord_pack_with_prefix {count width : ℕ} (words : Fin count → def_bits width)
    (i : Fin count) (before after : List Bool) :
    tapeWord width (before.length + i.val * width) (before ++ packFairBlock words ++ after) = words i := by
  have inside : i.val * width + width ≤ (packFairBlock words).length := by
    rw [packFairBlock_length, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  unfold tapeWord
  rw [← List.drop_drop, List.append_assoc, List.drop_append_length,
    ← ofList_take width ((packFairBlock words ++ after).drop (i.val * width)),
    List.take_drop, List.take_append_of_le_length inside, ← List.take_drop, ofList_take]
  exact tapeWord_packFairBlock words i

private theorem tapeWord_nested_pack {n m width : ℕ} (words : Fin n → Fin m → def_bits width)
    (i : Fin n) (j : Fin m) (before after : List Bool) :
    tapeWord width (before.length + (i.val * m + j.val) * width)
      (before ++ packFairBlock (fun row => blocksEquiv.symm (words row)) ++ after) = words i j := by
  have inside : j.val * width + width ≤ m * width := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ j.isLt
  rw [Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc, ← tapeWord_inside _ _ inside,
    tapeWord_pack_with_prefix]
  exact tapeWord_packFairBlock (words i) j

namespace PartialQuadWords

variable {F : def_pairing} {κ u v : ℕ}

private theorem mem_easyOrder (omissions : Finset (Fin v)) (j : EasyPosition omissions) :
    j ∈ easyOrder omissions := by
  apply List.mem_filterMap.mpr
  exact ⟨j.val, List.mem_finRange _, dite_eq_left j.property⟩

theorem read_word {omissions : Finset (Fin v)} (ct : PartialQuadWords F κ u v omissions)
    (tail : List Bool) : read F κ u omissions (ct.word ++ tail) = some (ct, tail) := by
  let easy := easyOrder omissions
  let one := F.elementLength .one κ
  let two := F.elementLength .two κ
  let rank (j : EasyPosition omissions) : Fin easy.length :=
    ⟨easy.idxOf j, List.idxOf_lt_length_of_mem (mem_easyOrder omissions j)⟩
  have atRank (j : EasyPosition omissions) : easy.get (rank j) = j := List.idxOf_get (rank j).isLt
  let first := packFairBlock ct.c₀
  let second := packFairBlock ct.y₁
  let leftWords (i : Fin 2) (j : Fin easy.length) := ct.y₀Left i (easy.get j)
  let left := packFairBlock fun i => blocksEquiv.symm (leftWords i)
  let right := packFairBlock fun i => blocksEquiv.symm (ct.y₀Right i)
  let lastWords (j : Fin easy.length) := ct.y₂ (easy.get j)
  let last := packFairBlock lastWords
  have hWidth := ct.word_length_eq_width
  have hLeftWord : left =
      (List.finRange 2).flatMap (fun i => easy.flatMap fun j => List.ofFn (ct.y₀Left i j)) := by
    dsimp only [left]
    rw [packFairBlock_eq_flatMap]
    congr 1
    funext i
    exact packFairBlock_get_eq_flatMap easy (ct.y₀Left i)
  have hRightWord : right =
      (List.finRange u).flatMap (fun i => (List.finRange 2).flatMap fun j => List.ofFn (ct.y₀Right i j)) := by
    dsimp only [right]
    rw [packFairBlock_eq_flatMap]
    congr 1
    funext i
    exact packFairBlock_eq_flatMap (ct.y₀Right i)
  have hLastWord : last = easy.flatMap (List.ofFn ∘ ct.y₂) := packFairBlock_get_eq_flatMap easy ct.y₂
  have hWord : ct.word = first ++ second ++ left ++ right ++ last := by
    simp only [word, first, second, packFairBlock_eq_flatMap, hLeftWord, hRightWord, hLastWord, easy]
  unfold read
  rw [readFixed_appended ct.word tail hWidth]
  simp only [bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq, and_true,
    ofFn_ofList hWidth]
  change _ = ct
  have h0 (j : Fin 3) : tapeWord one (j.val * one) ct.word = ct.c₀ j := by
    simpa only [hWord, List.append_assoc, List.nil_append, List.length_nil, Nat.zero_add] using
      (tapeWord_pack_with_prefix ct.c₀ j [] (second ++ left ++ right ++ last))
  have h1 (j : Fin u) : tapeWord one ((3 + j.val) * one) ct.word = ct.y₁ j := by
    simpa only [hWord, List.append_assoc, first, packFairBlock_length, Nat.add_mul] using
      (tapeWord_pack_with_prefix ct.y₁ j first (left ++ right ++ last))
  have hLeft (i : Fin 2) (j : EasyPosition omissions) :
      tapeWord one ((3 + u + i.val * easy.length + (easy.idxOf j)) * one) ct.word = ct.y₀Left i j := by
    simpa only [hWord, List.append_assoc, List.length_append, first, second, packFairBlock_length,
      ← Nat.add_mul, Nat.add_assoc, rank, leftWords, atRank] using
      (tapeWord_nested_pack leftWords i (rank j) (first ++ second) (right ++ last))
  have hRight (j : Fin u) (i : Fin 2) :
      tapeWord one ((3 + u + 2 * easy.length + 2 * j.val + i.val) * one) ct.word = ct.y₀Right j i := by
    simpa only [hWord, List.append_assoc, List.length_append, first, second, left, packFairBlock_length,
      ← Nat.mul_assoc, ← Nat.add_mul, Nat.add_assoc, Nat.mul_comm 2 j.val] using
      (tapeWord_nested_pack ct.y₀Right j i (first ++ second ++ left) last)
  have hLast (j : EasyPosition omissions) :
      tapeWord two ((3 + u + 2 * easy.length + 2 * u) * one + easy.idxOf j * two) ct.word = ct.y₂ j := by
    simpa only [hWord, List.append_assoc, List.length_append, List.append_nil, first, second, left, right,
      packFairBlock_length, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm u 2, Nat.add_assoc, lastWords, rank, atRank] using
      (tapeWord_pack_with_prefix lastWords (rank j) (first ++ second ++ left ++ right) [])
  change PartialQuadWords.mk _ _ _ _ _ = ct
  rw [funext h0, funext h1, funext (fun i => funext (hLeft i)), funext (fun j => funext (hRight j)), funext hLast]

end PartialQuadWords

private theorem readFields_appended {n : ℕ} {A : Fin n → Type}
    (parser : (i : Fin n) → WordParser (A i)) (word : (i : Fin n) → A i → List Bool)
    (data : (i : Fin n) → A i) (tail : List Bool)
    (correct : ∀ i b, parser i (word i (data i) ++ b) = some (data i, b)) :
    WordParser.readFields n parser ((List.finRange n).flatMap (fun i => word i (data i)) ++ tail) =
      some (data, tail) := by
  induction n with
  | zero =>
    simp only [WordParser.readFields, List.finRange_zero, List.flatMap_nil, List.nil_append,
      Option.some.injEq, Prod.mk.injEq, and_true]
    funext i
    exact i.elim0
  | succ n ih =>
    have h : Fin.cases (data 0) (fun i => data i.succ) = data := by
      funext i
      induction i using Fin.cases <;> rfl
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc,
      WordParser.readFields, correct, bind, Option.bind_some, ih _ _ _ (fun i => correct i.succ),
      h, Option.pure_def]

theorem Ciphertext.read_word {C : Configuration} {I : Instance} {ins : InstructionList C.levels}
    (ct : Ciphertext C I ins) (tail : List Bool) :
    Ciphertext.read C I ins (ct.word ++ tail) = some (ct, tail) := by
  let levels := (List.finRange C.levels).flatMap fun t => (ct.2 t).word
  have hFirst : WordParser.readFixed
      (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (ExpGarbling.wB (C.scalarTapeWidth I)))
      (List.ofFn ct.1 ++ (levels ++ tail)) = some (ct.1, levels ++ tail) := by
    rw [readFixed_appended _ _ List.length_ofFn, ofList_ofFn]
  have hSerialized : ct.word ++ tail = List.ofFn ct.1 ++ (levels ++ tail) :=
    List.append_assoc _ _ _
  have hRest : WordParser.readFields C.levels
      (fun t => PartialQuadWords.read C.pairing (C.groupIndex I)
        (ins.firstWidth (C := C) (I := I) t) (ins.omitted (F := C.pairing) (κ := C.groupIndex I) t))
      (levels ++ tail) = some (ct.2, tail) :=
    readFields_appended _ (fun _ (part : LevelCiphertext C I ins _) => PartialQuadWords.word part)
      ct.2 tail (fun t b => PartialQuadWords.read_word (ct.2 t) b)
  rw [hSerialized, Ciphertext.read, hFirst]
  simp only [bind, Option.bind_some]
  rw [hRest]
  cases ct
  rfl

end Obfuscation.FE1

end
