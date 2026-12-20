module

public import Obfuscation.Defs.Bilinear.Partition
public import Mathlib.Data.List.Nodup

/-!
Outside Lean: Mathlib.Data.Finset.Card (`Finset.card_le_card`,
`List.toFinset_card_le`).

Checks the partition's public class masks and orientation words, and the
least-available rule in the greedy colour table.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

private theorem mask_bits (a b c d : Bool) :
    ((a ^^ b) = (c ^^ d) ∧ (a && b) = (c && d)) ↔
      ((a != b) = (c != d) ∧ (a = b → a = c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem partitionClass_iff_bits {B s : ℕ} (hB : B = 2 ^ s) (c d : GridCell B) :
    partitionClass c = partitionClass d ↔
      (∀ i : Fin s, (c.1.val.testBit i.val != c.2.val.testBit i.val) =
        (d.1.val.testBit i.val != d.2.val.testBit i.val)) ∧
      (∀ i : Fin s, c.1.val.testBit i.val = c.2.val.testBit i.val →
        c.1.val.testBit i.val = d.1.val.testBit i.val) := by
  constructor
  · intro he
    have hr (i : Fin s) := congrArg (fun x => (x : ℕ × ℕ).1.testBit i.val) he
    have hl (i : Fin s) := congrArg (fun x => (x : ℕ × ℕ).2.testBit i.val) he
    simp only [partitionClass, Nat.testBit_xor, Nat.testBit_and] at hr hl
    exact ⟨fun i => (mask_bits _ _ _ _).mp ⟨hr i, hl i⟩ |>.1,
      fun i => (mask_bits _ _ _ _).mp ⟨hr i, hl i⟩ |>.2⟩
  · rintro ⟨hu, hv⟩
    have hb (i : ℕ) :
        (c.1.val.testBit i ^^ c.2.val.testBit i) = (d.1.val.testBit i ^^ d.2.val.testBit i) ∧
        (c.1.val.testBit i && c.2.val.testBit i) = (d.1.val.testBit i && d.2.val.testBit i) := by
      by_cases hi : i < s
      · exact (mask_bits _ _ _ _).mpr ⟨hu ⟨i, hi⟩, hv ⟨i, hi⟩⟩
      · have hle : B ≤ 2 ^ i := hB ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
        simp only [Nat.testBit_lt_two_pow (c.1.isLt.trans_le hle),
          Nat.testBit_lt_two_pow (c.2.isLt.trans_le hle), Nat.testBit_lt_two_pow (d.1.isLt.trans_le hle),
          Nat.testBit_lt_two_pow (d.2.isLt.trans_le hle)]
        exact ⟨trivial, trivial⟩
    apply Prod.ext
    · exact Nat.eq_of_testBit_eq fun i => by simpa [partitionClass, Nat.testBit_xor] using (hb i).1
    · exact Nat.eq_of_testBit_eq fun i => by simpa [partitionClass, Nat.testBit_and] using (hb i).2

private theorem packedWord_facts {α : Type*} (f : α → Bool) (l : List α) :
    let word := l.foldr (fun i word => (f i).toNat + 2 * word) 0
    word < 2 ^ l.length ∧ ∀ j : Fin l.length, word.testBit j.val = f (l.get j) := by
  induction l with
  | nil => exact ⟨Nat.zero_lt_one, fun j => j.elim0⟩
  | cons a l ih =>
    let w := l.foldr (fun i word => (f i).toNat + 2 * word) 0
    have hf : (f a).toNat < 2 := by cases f a <;> decide
    refine ⟨?_, ?_⟩
    · change (f a).toNat + 2 * w < 2 ^ (l.length + 1)
      rw [pow_succ]
      have h := ih.1
      change w < 2 ^ l.length at h
      omega
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · change ((f a).toNat + 2 * w).testBit 0 = f a
        rw [Nat.testBit_zero, Nat.add_mul_mod_self_left]
        cases f a <;> decide
      · change ((f a).toNat + 2 * w).testBit (i.val + 1) = f (l.get i)
        rw [Nat.testBit_succ, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
          Nat.div_eq_of_lt hf, Nat.zero_add]
        exact ih.2 i

theorem orientationWord_facts {B : ℕ} (s : ℕ) (c : GridCell B) :
    let support := (List.range s).filter fun i => (partitionClass c).1.testBit i
    orientationWord s c < 2 ^ support.length ∧
      ∀ j : Fin support.length, (orientationWord s c).testBit j.val = c.1.val.testBit (support.get j) :=
  packedWord_facts _ _

private def bannedColours (q : ℕ) (earlier : List ℕ) (word : ℕ) : List ℕ :=
  earlier.zipIdx.filterMap fun (colour, other) =>
    if 4 * wordDistance q word other < q then some colour else none

private def nextColour (q : ℕ) (earlier : List ℕ) (word : ℕ) : ℕ :=
  ((List.range (earlier.length + 1)).find? fun candidate =>
    !((bannedColours q earlier word).contains candidate)).getD earlier.length

private def colourPrefix (q n : ℕ) : List ℕ :=
  (List.range n).foldl (fun earlier word => earlier ++ [nextColour q earlier word]) []

private theorem colourPrefix_succ (q n : ℕ) :
    colourPrefix q (n + 1) = colourPrefix q n ++ [nextColour q (colourPrefix q n) n] := by
  simp [colourPrefix, List.range_succ, List.foldl_append]

private theorem colourPrefix_length (q n : ℕ) : (colourPrefix q n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [colourPrefix_succ, ih]

private theorem colour_not_found_impossible (q : ℕ) (earlier : List ℕ) (word : ℕ) :
    (List.range (earlier.length + 1)).find? (fun i => !((bannedColours q earlier word).contains i)) ≠
      none := by
  intro h
  have hh : (Finset.range (earlier.length + 1)) ⊆ (bannedColours q earlier word).toFinset := by
    intro i hi
    have hf := (List.find?_eq_none.mp h) i (List.mem_range.mpr (Finset.mem_range.mp hi))
    exact List.mem_toFinset.mpr (by simpa using hf)
  have hcard := (Finset.card_le_card hh).trans (List.toFinset_card_le _)
  rw [Finset.card_range] at hcard
  have hlen : (bannedColours q earlier word).length ≤ earlier.length := by
    unfold bannedColours
    simpa using (List.length_filterMap_le _ earlier.zipIdx)
  omega

private theorem nextColour_spec (q : ℕ) (earlier : List ℕ) (word : ℕ) :
    nextColour q earlier word ∉ bannedColours q earlier word ∧
      ∀ smaller < nextColour q earlier word, smaller ∈ bannedColours q earlier word := by
  unfold nextColour
  cases h : (List.range (earlier.length + 1)).find? (fun i => !((bannedColours q earlier word).contains i)) with
  | none => exact (colour_not_found_impossible q earlier word h).elim
  | some c =>
    have h' : (List.range' 0 (earlier.length + 1)).find?
      (fun i => !((bannedColours q earlier word).contains i)) = some c := by simpa using h
    obtain ⟨hc, _, hsmaller⟩ := List.find?_range'_eq_some.mp h'
    exact ⟨by simpa using hc, fun k hk => by simpa using hsmaller k (Nat.zero_le _) hk⟩

private theorem mem_bannedColours {q word colour : ℕ} {earlier : List ℕ} :
    colour ∈ bannedColours q earlier word ↔
      ∃ i < earlier.length, 4 * wordDistance q word i < q ∧ earlier.getD i 0 = colour := by
  unfold bannedColours
  constructor
  · intro hc
    obtain ⟨⟨colour', i⟩, hmem, hcond⟩ := List.mem_filterMap.mp hc
    obtain ⟨hi, he⟩ := List.mem_zipIdx' hmem
    change (if 4 * wordDistance q word i < q then some colour' else none) = some colour at hcond
    split at hcond
    · exact ⟨i, hi, by assumption, by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, ← he]
        exact Option.some.inj hcond⟩
    · contradiction
  · rintro ⟨i, hi, hdist, hget⟩
    apply List.mem_filterMap.mpr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
    have hidx : (earlier[i], i) ∈ earlier.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    exact ⟨(earlier[i], i), hidx, by simp [hdist, hget]⟩

private theorem colourPrefix_append_getD {q n j : ℕ} (hj : j < n) :
    (colourPrefix q (n + 1)).getD j 0 = (colourPrefix q n).getD j 0 := by
  have hj' : j < (colourPrefix q n).length := by rwa [colourPrefix_length]
  rw [colourPrefix_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hj']

private theorem colourPrefix_spec (q n : ℕ) :
    ∀ word < n,
      let colour := (colourPrefix q n).getD word 0
      (∀ earlier < word, 4 * wordDistance q word earlier < q →
        (colourPrefix q n).getD earlier 0 ≠ colour) ∧
      ∀ smaller < colour, ∃ earlier < word, 4 * wordDistance q word earlier < q ∧
        (colourPrefix q n).getD earlier 0 = smaller := by
  induction n with
  | zero => intro word hw; omega
  | succ n ih =>
    intro word hw
    dsimp only
    by_cases he : word = n
    · subst word
      have hc : (colourPrefix q (n + 1)).getD n 0 = nextColour q (colourPrefix q n) n := by
        rw [colourPrefix_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right
          (by rw [colourPrefix_length]), colourPrefix_length, Nat.sub_self]
        rfl
      rw [hc]
      obtain ⟨hlegal, hleast⟩ := nextColour_spec q (colourPrefix q n) n
      constructor
      · intro j hj hdist he
        rw [colourPrefix_append_getD hj] at he
        have hj' : j < (colourPrefix q n).length := by rwa [colourPrefix_length]
        exact hlegal (mem_bannedColours.mpr ⟨j, hj', hdist, he⟩)
      · intro c hlt
        obtain ⟨j, hj, hdist, hcol⟩ := mem_bannedColours.mp (hleast c hlt)
        rw [colourPrefix_length] at hj
        exact ⟨j, hj, hdist, (colourPrefix_append_getD hj).trans hcol⟩
    · have hlt : word < n := by omega
      obtain ⟨hlegal, hleast⟩ := ih word hlt
      rw [colourPrefix_append_getD hlt]
      constructor
      · intro j hj hdist
        rw [colourPrefix_append_getD (hj.trans hlt)]
        exact hlegal j hj hdist
      · intro c hc
        obtain ⟨j, hj, hdist, hcol⟩ := hleast c hc
        exact ⟨j, hj, hdist, (colourPrefix_append_getD (hj.trans hlt)).trans hcol⟩

theorem greedyColours_facts (q : ℕ) :
    (greedyColours q).length = 2 ^ q ∧
    ∀ word : Fin (2 ^ q), let colour := (greedyColours q).getD word.val 0
      (∀ earlier < word.val, 4 * wordDistance q word.val earlier < q →
        (greedyColours q).getD earlier 0 ≠ colour) ∧
      ∀ smaller < colour, ∃ earlier < word.val, 4 * wordDistance q word.val earlier < q ∧
        (greedyColours q).getD earlier 0 = smaller :=
  ⟨colourPrefix_length q _, fun word => colourPrefix_spec q _ word.val word.isLt⟩

end Obfuscation.Bilinear

end
