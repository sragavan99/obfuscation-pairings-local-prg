module

public import Obfuscation.Lib.Bilinear.PartitionStructure
public import Obfuscation.Lib.Bilinear.PartitionWords

/-!
Outside Lean: Mathlib.InformationTheory.Hamming (`hammingDist_eq_zero`,
`hammingDist_le_card_fintype`), and Mathlib.Algebra.BigOperators.Fin
(`List.sum_ofFn`).

Checks the crossed distances of two cells in one matching. In a class the
row bits are common off the orientation support. On that support, the
crossed distance is the complement of the distance between orientations.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

theorem wordDistance_eq_sum (s x y : ℕ) :
    wordDistance s x y = ∑ i : Fin s, ((x.testBit i.val) != (y.testBit i.val)).toNat := by
  rw [wordDistance, hammingDist, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases x.testBit i.val <;> cases y.testBit i.val <;> rfl

private theorem sum_range_eq_sum_fin {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (s : ℕ) :
    ((List.range s).map f).sum = ∑ i : Fin s, f i.val := by
  have he : List.range s = List.ofFn (fun i : Fin s => i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_range, List.getElem_ofFn]
  rw [he, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem wordDistance_list_sum (s x y : ℕ) :
    wordDistance s x y = ((List.range s).map fun i =>
      (x.testBit i != y.testBit i).toNat).sum := by
  rw [wordDistance_eq_sum, sum_range_eq_sum_fin]

private theorem filter_length_sum {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun i => (p i).toNat).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    cases p x <;> simp [ih, Nat.add_comm]

theorem orientationSupport_length {B : ℕ} (s : ℕ) (c : GridCell B) :
    ((List.range s).filter fun i => (partitionClass c).1.testBit i).length = gridDistance s c := by
  rw [filter_length_sum, gridDistance, wordDistance_list_sum]
  congr 2
  funext i
  simp only [partitionClass, Nat.testBit_xor]

theorem wordDistance_le (s x y : ℕ) : wordDistance s x y ≤ s := by
  simpa only [wordDistance, Fintype.card_fin] using
    (hammingDist_le_card_fintype (x := fun i : Fin s => x.testBit i.val)
      (y := fun i : Fin s => y.testBit i.val))

theorem class_gridDistance_eq {B s : ℕ} (c d : GridCell B) (hclass : partitionClass c = partitionClass d) :
    gridDistance s c = gridDistance s d := by
  rw [← orientationSupport_length, ← orientationSupport_length, hclass]

private theorem group_bits {a b c d : Bool}
    (hmask : (a != b) = (c != d)) (hoff : a = b → a = c) :
    (c != b).toNat + (a != c).toNat = (a != b).toNat ∧
      (a != d).toNat = (c != b).toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem crossDistance_complement {B s : ℕ} (hB : B = 2 ^ s) (c d : GridCell B)
    (hclass : partitionClass c = partitionClass d) :
    gridDistance s (d.1, c.2) + wordDistance s c.1.val d.1.val = gridDistance s c ∧
      gridDistance s (c.1, d.2) = gridDistance s (d.1, c.2) := by
  have hb := (partitionClass_iff_bits hB c d).mp hclass
  have hf (i : Fin s) := group_bits (hb.1 i) (hb.2 i)
  simp only [gridDistance, wordDistance_eq_sum]
  exact ⟨by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hf i).1,
    Finset.sum_congr rfl fun i _ => (hf i).2⟩

private theorem map_sum_filter_zero {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ)
    (h : ∀ a ∈ l, p a = false → f a = 0) :
    ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hh := ih (fun a ha hp => h a (List.mem_cons_of_mem _ ha) hp)
    rw [List.filter_cons]
    cases hp : p a
    · simp [hh, h a List.mem_cons_self hp]
    · simp [hh]

theorem orientationWord_lt {B : ℕ} (s : ℕ) (c : GridCell B) :
    orientationWord s c < 2 ^ gridDistance s c := by
  rw [← orientationSupport_length s c]
  exact (orientationWord_facts s c).1

theorem orientationDistance_eq {B s : ℕ} (hB : B = 2 ^ s) (c d : GridCell B)
    (hclass : partitionClass c = partitionClass d) :
    wordDistance (gridDistance s c) (orientationWord s c) (orientationWord s d) =
      wordDistance s c.1.val d.1.val := by
  let support := (List.range s).filter fun i => (partitionClass c).1.testBit i
  have he : support = (List.range s).filter fun i => (partitionClass d).1.testBit i := by
    rw [← hclass]
  have hc (j : Fin support.length) := (orientationWord_facts s c).2 j
  have hd (j : Fin support.length) :
      (orientationWord s d).testBit j.val = d.1.val.testBit (support.get j) := by
    revert j
    rw [he]
    exact (orientationWord_facts s d).2
  let f := fun i => (c.1.val.testBit i != d.1.val.testBit i).toNat
  have hsum : (∑ j : Fin support.length, f (support.get j)) = (support.map f).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ support.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  have hzero (i : ℕ) (hi : i ∈ List.range s) (hp : (partitionClass c).1.testBit i = false) :
      f i = 0 := by
    have hsame : c.1.val.testBit i = c.2.val.testBit i := by
      rw [partitionClass, Nat.testBit_xor] at hp
      simpa using hp
    have hoff := (partitionClass_iff_bits hB c d).mp hclass |>.2 ⟨i, List.mem_range.mp hi⟩ hsame
    simp [f, hoff]
  rw [← orientationSupport_length s c, wordDistance_eq_sum, wordDistance_list_sum]
  change (∑ i : Fin support.length, _) = _
  simp_rw [hc, hd]
  rw [show (∑ j : Fin support.length,
    (c.1.val.testBit (support.get j) != d.1.val.testBit (support.get j)).toNat) =
    (support.map f).sum from hsum]
  exact map_sum_filter_zero _ _ _ hzero

private theorem row_eq_of_zero_distance {s : ℕ} (x y : Fin (2 ^ s))
    (h : wordDistance s x.val y.val = 0) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < s
  · exact congrFun (hammingDist_eq_zero.mp h) ⟨i, hi⟩
  · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hle), Nat.testBit_lt_two_pow (y.isLt.trans_le hle)]

private theorem colours_getD {s q : ℕ} (hq : q ≤ s) :
    ((List.range (s + 1)).map greedyColours).getD q [] = greedyColours q := by
  have hi : q < ((List.range (s + 1)).map greedyColours).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem_map, List.getElem_range]

private theorem greedyColours_separated {q x y : ℕ} (hx : x < 2 ^ q) (hy : y < 2 ^ q)
    (hne : x ≠ y) (he : (greedyColours q).getD x 0 = (greedyColours q).getD y 0) :
    q ≤ 4 * wordDistance q x y := by
  by_contra! h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hf := (greedyColours_facts q).2 ⟨y, hy⟩
    have hc : wordDistance q y x = wordDistance q x y := hammingDist_comm _ _
    exact hf.1 x hlt (hc.symm ▸ h) he
  · have hf := (greedyColours_facts q).2 ⟨x, hx⟩
    exact hf.1 y hgt h he.symm

theorem partition_cross_distances {B s r : ℕ} (hB : B = 2 ^ s)
    {C : Finset (GridCell B)} (hC : C ∈ (partition B r).matchings)
    {c d : GridCell B} (hc : c ∈ C) (hd : d ∈ C) (hne : c ≠ d) :
    gridDistance s (d.1, c.2) = gridDistance s (c.1, d.2) ∧
    4 * gridDistance s (d.1, c.2) ≤ 3 * gridDistance s c ∧
    16 * gridDistance s c ≤ 9 * s ∧
    (d.1, c.2) ∈ (partition B r).exceptional ∧ (c.1, d.2) ∈ (partition B r).exceptional := by
  have hlog : Nat.log 2 B = s := hB ▸ Nat.log_pow (by decide) s
  have hkey := partition_keys_eq hC hc hd
  rw [hlog] at hkey
  have hclass := congrArg Prod.fst hkey
  change partitionClass c = partitionClass d at hclass
  have hdist := class_gridDistance_eq (s := s) c d hclass
  have hcol := congrArg Prod.snd hkey
  change (((List.range (s + 1)).map greedyColours).getD (gridDistance s c) []).getD
      (orientationWord s c) 0 =
    (((List.range (s + 1)).map greedyColours).getD (gridDistance s d) []).getD
      (orientationWord s d) 0 at hcol
  have hq : gridDistance s c ≤ s := wordDistance_le _ _ _
  rw [← hdist, colours_getD hq] at hcol
  have ho : orientationWord s c ≠ orientationWord s d := by
    intro he
    have hz : wordDistance s c.1.val d.1.val = 0 := by
      rw [← orientationDistance_eq hB c d hclass, he, wordDistance, hammingDist_self]
    have hh : c.1 = d.1 := by
      subst B
      exact row_eq_of_zero_distance _ _ hz
    exact hne (partition_class_match hclass (Or.inl hh))
  have hsep := greedyColours_separated (orientationWord_lt s c)
    (hdist ▸ orientationWord_lt s d) ho hcol
  have hsep' : gridDistance s c ≤ 4 * wordDistance s c.1.val d.1.val :=
    (orientationDistance_eq hB c d hclass) ▸ hsep
  obtain ⟨hcross, hswap⟩ := crossDistance_complement hB c d hclass
  have hex := partition_nonexceptional_of_mem hC hc
  rw [partition_exceptional_iff, hlog, outsideBand, decide_eq_true_eq] at hex
  have hupper : 16 * gridDistance s c ≤ 9 * s := by omega
  have hs : 0 < s := by
    by_contra! hs
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    subst B
    have : Subsingleton (Fin (2 ^ 0)) := by simpa only [pow_zero] using
      (inferInstance : Subsingleton (Fin 1))
    exact hne (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  refine ⟨hswap.symm, by omega, hupper, ?_, ?_⟩
  · rw [partition_exceptional_iff, hlog, outsideBand, decide_eq_true_eq]
    exact Or.inl (by omega)
  · rw [partition_exceptional_iff, hlog, outsideBand, decide_eq_true_eq, hswap]
    exact Or.inl (by omega)

end Obfuscation.Bilinear

end
