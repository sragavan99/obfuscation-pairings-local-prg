module

public import Obfuscation.Defs.Compiler
public import Obfuscation.Lib.CompilerExpansionCircuits

@[expose] public noncomputable section

namespace Obfuscation.Compiler

open Cslib

private theorem field_append_left {a b out : ℕ} (x : def_bits a) (y : def_bits b)
    (off : ℕ) (fit : off + out ≤ a) :
    field (w := out) (bitsAppend x y) off = field x off := by
  funext j
  have h : off + j.val < a := by have := j.isLt; omega
  simp only [field, h, h.trans_le (Nat.le_add_right a b), dite_true]
  exact Fin.append_left x y ⟨off + j.val, h⟩

private theorem field_append_right {a b out : ℕ} (x : def_bits a) (y : def_bits b)
    (off : ℕ) :
    field (w := out) (bitsAppend x y) (a + off) = field y off := by
  funext j
  by_cases h : off + j.val < b
  · have ht : a + off + j.val < a + b := by omega
    simpa only [field, h, ht, dite_true, bitsAppend,
      show (⟨a + off + j.val, ht⟩ : Fin (a + b)) = Fin.natAdd a ⟨off + j.val, h⟩
        from Fin.ext (by simp; omega)] using Fin.append_right x y ⟨off + j.val, h⟩
  · have ht : ¬a + off + j.val < a + b := by omega
    simp only [field, h, ht, dite_false]

private theorem field_zero {a : ℕ} (x : def_bits a) : field (w := a) x 0 = x := by
  funext j
  simp [field, j.isLt]

private theorem field_suffix {a b : ℕ} (x : def_bits a) (y : def_bits b) :
    field (w := b) (bitsAppend x y) a = y := by
  simpa only [Nat.add_zero, field_zero] using field_append_right (out := b) x y 0

private theorem field_cast {a b w : ℕ} (h : a = b) (x : def_bits a) (off : ℕ) :
    field (w := w) (x ∘ Fin.cast h.symm) off = field x off := by
  subst b
  rfl

private def slotPair {a : ℕ} (x y : def_bits a) : def_bits (2 * a) :=
  bitsAppend x y ∘ Fin.cast (Nat.two_mul a)

private theorem field_slotPair_left {k w out : ℕ} (x y : def_bits (k + w))
    {off : ℕ} (fit : off + out ≤ k + w) :
    field (w := out) (slotPair x y) off = field x off := by
  unfold slotPair
  rw [field_cast (Nat.two_mul _).symm]
  exact field_append_left _ _ _ fit

private theorem field_slotPair_right {k w out : ℕ} (x y : def_bits (k + w)) (off : ℕ) :
    field (w := out) (slotPair x y) (k + w + off) = field y off := by
  unfold slotPair
  rw [field_cast (Nat.two_mul _).symm]
  exact field_append_right _ _ _

private theorem field_block {i w : ℕ} (x : def_bits ((i + 1) * w)) (j : Fin (i + 1)) :
    field (w := w) x (j.val * w) = BitString.block x j := by
  funext l
  have h : j.val * w + l.val < (i + 1) * w := by
    have hu := Nat.mul_le_mul_right w j.isLt
    have := l.isLt
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hu
    exact (Nat.add_lt_add_left l.isLt _).trans_le hu
  simp only [field, h, dite_true, BitString.block]
  congr 1
  exact Fin.ext (by simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm])

private def packLevel {k w i joint : ℕ} (s0 s1 : def_bits (k + w))
    (select : def_bits 1) (root : def_bits k) (tree : def_bits ((i + 1) * w))
    (j : def_bits joint) : def_bits (LevelCoins.width k w i joint) :=
  bitsAppend (bitsAppend (bitsAppend (bitsAppend (slotPair s0 s1) select) root) tree) j

private theorem parse_packLevel {k w i joint : ℕ} (s0 s1 : def_bits (k + w))
    (pick : def_bits 1) (root : def_bits k) (tree : def_bits ((i + 1) * w))
    (j : def_bits joint) :
    LevelCoins.parse (packLevel s0 s1 pick root tree j) =
      { slotSecret := fun b => bitsLeft (if b then s1 else s0)
        slotWiring := fun b => bitsRight (if b then s1 else s0)
        selectedSlot := pick 0
        root := root
        treeWirings := fun j => BitString.block tree j
        jointTape := j } := by
  classical
  dsimp only [LevelCoins.parse, packLevel, LevelCoins.width]
  congr 1
  · funext b
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [field_append_left _ _ _ (by omega), field_append_left _ _ _ (by omega),
        field_append_left _ _ _ (by omega), field_append_left _ _ _ (by omega),
        field_slotPair_left _ _ (by omega)]
      funext a
      simp [field, bitsLeft, a.isLt.trans_le (Nat.le_add_right k w)]
      rfl
    · simp only [ite_true]
      rw [field_append_left _ _ _ (by omega), field_append_left _ _ _ (by omega),
        field_append_left _ _ _ (by omega), field_append_left _ _ _ (by omega),
        show field (slotPair s0 s1) (k + w) = field (w := k) s1 0 by
          simpa only [Nat.add_zero] using field_slotPair_right (out := k) s0 s1 0]
      funext a
      simp [field, bitsLeft, a.isLt.trans_le (Nat.le_add_right k w)]
      rfl
  · funext b
    cases b
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      rw [field_append_left _ _ _ (by omega), field_append_left _ _ _ (by omega),
        field_append_left _ _ _ (by omega), field_append_left _ _ _ (by omega),
        field_slotPair_left _ _ (by omega)]
      funext a
      have h : k + a.val < k + w := by have := a.isLt; omega
      simp [field, bitsRight, h]
      rfl
    · simp only [ite_true]
      rw [field_append_left _ _ _ (by omega), field_append_left _ _ _ (by omega),
        field_append_left _ _ _ (by omega), field_append_left _ _ _ (by omega),
        field_slotPair_right]
      funext a
      have h : k + a.val < k + w := by have := a.isLt; omega
      simp [field, bitsRight, h]
      rfl
  · rw [field_append_left _ _ _ (by omega), field_append_left _ _ _ (by omega),
      field_append_left _ _ _ (by omega), field_suffix]
  · rw [field_append_left _ _ _ (by omega), field_append_left _ _ _ (by omega),
      field_suffix]
  · funext depth
    rw [field_append_left _ _ _ (by
      have h : depth.val * w + w ≤ (i + 1) * w := calc
        _ = (depth.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ _ := Nat.mul_le_mul_right w depth.isLt
      omega), field_append_right, field_block]
  · rw [field_suffix]

private theorem uniform_slotPair (a : ℕ) :
    ((uniformBits a).bind fun x => (uniformBits a).map (slotPair x)) = uniformBits (2 * a) := by
  let cast : def_bits (a + a) ≃ def_bits (2 * a) :=
    Equiv.arrowCongr (finCongr (Nat.two_mul a).symm) (Equiv.refl Bool)
  have eq := congrArg (PMF.map cast) (uniformBits_append_expansion a a)
  have hcast (x y : def_bits a) : cast (bitsAppend x y) = slotPair x y := rfl
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, hcast, uniformBits,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv] using eq

private def parseLevelWord {k w i joint : ℕ}
    (word : def_bits (2 * (k + w) + 1 + k + (i + 1) * w + joint)) :
    LevelCoins k w i joint := LevelCoins.parse word

/-- The frozen coin parsing makes the two slots, selector, root, wirings and joint tape
independent. This form leaves the two slot tapes and the tree wiring tape as contiguous words. -/
theorem uniform_parseLevel {k w i joint : ℕ} :
    (uniformBits (LevelCoins.width k w i joint)).map LevelCoins.parse =
      (uniformBits (k + w)).bind fun s0 =>
      (uniformBits (k + w)).bind fun s1 =>
      (uniformBits 1).bind fun pick =>
      (uniformBits k).bind fun root =>
      (uniformBits ((i + 1) * w)).bind fun tree =>
      (uniformBits joint).map fun j =>
        { slotSecret := fun b => bitsLeft (if b then s1 else s0)
          slotWiring := fun b => bitsRight (if b then s1 else s0)
          selectedSlot := pick 0
          root := root
          treeWirings := fun j => BitString.block tree j
          jointTape := j } := by
  change (uniformBits (2 * (k + w) + 1 + k + (i + 1) * w + joint)).map
    (parseLevelWord (k := k) (w := w) (i := i)) = _
  conv_lhs =>
    rw [← uniformBits_append_expansion (2 * (k + w) + 1 + k + (i + 1) * w) joint]
    rw [← uniformBits_append_expansion (2 * (k + w) + 1 + k) ((i + 1) * w)]
    rw [← uniformBits_append_expansion (2 * (k + w) + 1) k]
    rw [← uniformBits_append_expansion (2 * (k + w)) 1]
    rw [← uniform_slotPair]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1
  funext s0
  congr 1
  funext s1
  congr 1
  funext pick
  congr 1
  funext root
  congr 1
  funext tree
  congr 1
  funext j
  exact parse_packLevel s0 s1 pick root tree j

end Obfuscation.Compiler

end
