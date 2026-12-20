module

public import Obfuscation.Lib.Univ.RegisterList
import Cslib.Computability.Encoding.Delimit
import Mathlib.Data.List.GetD

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits Cslib.Encoding

namespace RegisterWindow

variable {width m n : ℕ}

/-- Read a fixed array with zero beyond its last cell. -/
def cell (mem : Fin m → Register width) (j : ℕ) : Register width :=
  if h : j < m then mem ⟨j, h⟩ else 0

theorem cell_getD (mem : Fin m → Register width) (j : ℕ) :
    cell mem j = (List.ofFn mem).getD j 0 := by
  by_cases h : j < m
  · rw [cell, dite_eq_left h, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  · rw [cell, dite_eq_right h, List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]

/-- Bit at a constant address, returning false beyond the array. -/
def bit (mem : Fin m → Register width) (j : ℕ) : Bool := cell mem j != 0

/-- A window of one word, with little-endian bit positions. -/
def read (mem : Fin m → Register width) (atWord : Register width) : Register width :=
  (List.finRange width).foldr (fun j out =>
    let addr := BitVec.ofNat width (atWord.toNat + j.val)
    let v := RegisterSynthesis.read mem addr 0
    (if v = 0 then 0 else BitVec.twoPow width j.val) ||| out) 0

theorem read_getLsbD (mem : Fin m → Register width) (atWord : Register width)
    {j : ℕ} (hj : j < width) (hFit : atWord.toNat + j < 2 ^ width) :
    (read mem atWord).getLsbD j = bit mem (atWord.toNat + j) := by
  let f (i : Fin width) :=
    if RegisterSynthesis.read mem (BitVec.ofNat width (atWord.toNat + i.val)) 0 = 0 then
      0 else BitVec.twoPow width i.val
  have h (is : List (Fin width)) : (is.foldr (fun i out => f i ||| out) 0).getLsbD j =
      (is.any fun i => i.val == j && bit mem (atWord.toNat + j)) := by
    induction is with
    | nil => simp
    | cons i rest ih =>
      simp only [List.foldr_cons, BitVec.getLsbD_or, List.any_cons, ih]
      congr 1
      by_cases hij : i.val = j
      · have hAddr : (BitVec.ofNat width (atWord.toNat + i.val)).toNat = atWord.toNat + j := by
          rw [BitVec.toNat_ofNat, hij, Nat.mod_eq_of_lt hFit]
        have hRead : RegisterSynthesis.read mem (BitVec.ofNat width (atWord.toNat + i.val)) 0 =
            cell mem (atWord.toNat + j) := by rw [RegisterSynthesis.read_eq, hAddr, cell]
        simp only [f, hRead]
        simp only [hij, beq_self_eq_true, Bool.true_and, bit]
        by_cases hz : cell mem (atWord.toNat + j) = 0
        · simp [hz]
        · simp only [ite_eq_right hz, BitVec.getLsbD_twoPow, hj, decide_true, Bool.true_and,
            bne_iff_ne.mpr hz]
      · simp only [f, beq_eq_false_iff_ne.mpr hij, Bool.false_and]
        split <;> simp [BitVec.getLsbD_twoPow, hij]
  change ((List.finRange width).foldr (fun i out => f i ||| out) 0).getLsbD j = _
  rw [h]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨_, _, hb⟩ => hb, fun hb => ⟨⟨j, hj⟩, rfl, hb⟩⟩

def bits (v : Register width) : List Bool := List.ofFn fun j : Fin width => v.getLsbD j.val

theorem bits_getD (v : Register width) (i : ℕ) (hi : i < width) :
    (bits v).getD i false = v.getLsbD i := by
  rw [bits, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi), List.getElem_ofFn]

private theorem prefix_delimiter {word payload : List Bool}
    (hLen : (delimit payload).length ≤ word.length)
    (hBits : ∀ i < (delimit payload).length, word.getD i false = (delimit payload).getD i false) :
    delimit payload ++ word.drop (delimit payload).length = word := by
  conv_rhs => rw [← List.take_append_drop (delimit payload).length word]
  congr 1
  apply List.ext_getElem
  · rw [List.length_take, Nat.min_eq_left hLen]
  · intro i hi hi'
    rw [List.getElem_take, ← List.getD_eq_getElem _ _ (hi.trans_le hLen),
      hBits i hi, List.getD_eq_getElem _ _ hi]

/-- The window only has to contain the first delimited item. Bits beyond that item can
be arbitrary, since the decoder stops at its delimiter. -/
theorem read_undelimit (mem : Fin m → Register width) (start : Register width)
    (payload : List Bool) (hFit : start.toNat + (delimit payload).length ≤ 2 ^ width)
    (hWidth : (delimit payload).length ≤ width)
    (hBits : ∀ i < (delimit payload).length,
      bit mem (start.toNat + i) = (delimit payload).getD i false) :
    undelimit (bits (read mem start)) = payload := by
  have hLen : (delimit payload).length ≤ (bits (read mem start)).length := by
    simpa only [bits, List.length_ofFn] using hWidth
  have hPrefix := prefix_delimiter hLen (fun i hi => by
    rw [bits_getD _ _ (hi.trans_le hWidth), read_getLsbD mem start (hi.trans_le hWidth) (by omega),
      hBits i hi])
  rw [← hPrefix, undelimit_delimit_append]

theorem read_synthesis {s : Set (RegisterFn n width)} (hWidth : 0 < width)
    (mem : Fin m → RegisterFn n width) (hMem : ∀ j, mem j ∈ s)
    (start : RegisterFn n width) (hStart : start ∈ s)
    (hZero : (fun _ => (0 : Register width)) ∈ s) :
    RegisterSynthesis s {fun x => read (fun j => mem j x) (start x)} (width * (4 * m + 3)) := by
  let mask (j : Fin width) (x : Fin n → Register width) :=
    let r := RegisterSynthesis.read (fun i => mem i x) (BitVec.ofNat width ((start x).toNat + j.val)) 0
    if r = 0 then 0 else BitVec.twoPow width j.val
  have hMask (j : Fin width) : RegisterSynthesis s {mask j} (4 * m + 2) := by
    let a (x : Fin n → Register width) := BitVec.ofNat width ((start x).toNat + j.val)
    let r (x : Fin n → Register width) := RegisterSynthesis.read (fun i => mem i x) (a x) 0
    have hA : RegisterSynthesis s {a} 1 := RegisterSynthesis.map hStart
      (fun p => BitVec.ofNat width (p.toNat + j.val))
    have hR : RegisterSynthesis (s ∪ {a}) {r} (4 * m) :=
      RegisterSynthesis.read_bound mem a (fun _ => 0) (fun j => Or.inl (hMem j))
        (Or.inr rfl) (Or.inl hZero) hWidth
    have hBit : RegisterSynthesis (s ∪ ({a} ∪ {r})) {mask j} 1 :=
      RegisterSynthesis.map (f := r) (Or.inr (Or.inr rfl))
        (fun b => if b = 0 then 0 else BitVec.twoPow width j.val)
    exact ((hA.comp hR).trans hBit).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hFold := Synthesis.foldr (I := fullInterpretation (k := 2)) (· ||| ·) 1
    (fun a b => RegisterSynthesis.map₂ (f := a) (g := b) (by simp) (by simp) (· ||| ·))
    (List.finRange width) (f := mask) (cost := fun _ => 4 * m + 2) (Synthesis.of_mem hZero)
    (fun j _ => hMask j)
  simpa only [read, mask, List.map_const', List.sum_replicate, smul_eq_mul, Nat.add_zero,
    List.length_finRange, Nat.add_assoc, Nat.reduceAdd] using hFold

end RegisterWindow

end Obfuscation.Universal

end
