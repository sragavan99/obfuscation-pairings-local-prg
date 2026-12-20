module

public import Obfuscation.Lib.Bilinear.PartitionCrossGeometry
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: cslib-frontier polynomial-time list and arithmetic composition
(`range`, `countPWithInput`, `zipIdx`, `findWithInput`, `anyWithInput`,
`filterWithInput`, `mapToBitsWithInput`, `bitsToNat`, `foldlWith_spec`,
`length_encList_unary_le`, `binary_testBit`, `binary_xor'`, `unary_lt'`),
and Mathlib.Algebra.BigOperators.Fin (`List.sum_ofFn`).

Checks the word distance, orientation and bounded greedy colouring programs for (P4)
of lem:matching-partition.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding
open scoped BigOperators

abbrev PartitionCellEncoding := encProd encNat encNat

abbrev PartitionWordEncoding := encProd encUnary PartitionCellEncoding

private theorem countP_sum {A : Type} (p : A → Bool) (l : List A) :
    l.countP p = (l.map fun a => (p a).toNat).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp [ih, Nat.add_comm]

private theorem wordDistance_count (s x y : ℕ) :
    wordDistance s x y = (List.range s).countP fun i => x.testBit i != y.testBit i := by
  rw [wordDistance_eq_sum, countP_sum]
  have hRange : List.range s = List.ofFn (fun i : Fin s => i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_range, List.getElem_ofFn]
  rw [hRange, List.map_ofFn, List.sum_ofFn]
  rfl

theorem wordDistance_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => wordDistance p.1 p.2.1 p.2.2)
      PartitionWordEncoding encUnary := by
  have hList := ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary PartitionCellEncoding)
  let hInput := ComputableInPolyTime.fst PartitionWordEncoding encUnary
  let hIndex := ComputableInPolyTime.snd PartitionWordEncoding encUnary
  have hX := ComputableInPolyTime.binary_testBit hInput.snd'.fst' hIndex
  have hY := ComputableInPolyTime.binary_testBit hInput.snd'.snd' hIndex
  have hXor : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ =>
      p.1.2.1.testBit p.2 != p.1.2.2.testBit p.2)
      (encProd PartitionWordEncoding encUnary) encBool :=
    (ComputableInPolyTime.bool_xor.comp (hX.prod hY)).of_enc_eq fun p => by
      change encBool (p.1.2.1.testBit p.2 != p.1.2.2.testBit p.2) =
        encBool (p.1.2.1.testBit p.2 ^^ p.1.2.2.testBit p.2)
      cases p.1.2.1.testBit p.2 <;> cases p.1.2.2.testBit p.2 <;> rfl
  exact (ComputableInPolyTime.countPWithInput hList hXor).of_enc_eq fun p =>
    congrArg encUnary (wordDistance_count p.1 p.2.1 p.2.2)

/-- The packed orientation computed with natural index pairs. -/
def rawOrientation (s : ℕ) (c : ℕ × ℕ) : ℕ :=
  ofBits (((List.range s).filter fun i => (c.1 ^^^ c.2).testBit i).map c.1.testBit)

theorem rawOrientation_eq {B : ℕ} (s : ℕ) (c : GridCell B) :
    rawOrientation s (c.1.val, c.2.val) = orientationWord s c := by
  simp only [rawOrientation, orientationWord, partitionClass, ofBits, List.foldr_map]
  apply congrArg (fun f => List.foldr f 0 _)
  funext i a
  rw [Nat.bit_val, Nat.add_comm]

theorem rawOrientation_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => rawOrientation p.1 p.2)
      PartitionWordEncoding encNat := by
  have hList := ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary PartitionCellEncoding)
  let hInput := ComputableInPolyTime.fst PartitionWordEncoding encUnary
  let hIndex := ComputableInPolyTime.snd PartitionWordEncoding encUnary
  have hMask := ComputableInPolyTime.binary_xor' hInput.snd'.fst' hInput.snd'.snd'
  have hSupport := ComputableInPolyTime.filterWithInput
    (test := fun p i => (p.2.1 ^^^ p.2.2).testBit i) hList
    (ComputableInPolyTime.binary_testBit hMask hIndex)
  have hBits := ComputableInPolyTime.mapToBitsWithInput
    (f := fun p i => p.2.1.testBit i) hSupport
    (ComputableInPolyTime.binary_testBit hInput.snd'.fst' hIndex)
  exact ComputableInPolyTime.bitsToNat.comp hBits

def colourAllowed (q : ℕ) (earlier : List ℕ) (word candidate : ℕ) : Bool :=
  !(earlier.zipIdx.any fun p => decide (4 * wordDistance q word p.2 < q) && p.1 == candidate)

private theorem colourAllowed_eq (q : ℕ) (earlier : List ℕ) (word candidate : ℕ) :
    colourAllowed q earlier word candidate =
      !((earlier.zipIdx.filterMap fun (colour, other) =>
        if 4 * wordDistance q word other < q then some colour else none).contains candidate) := by
  unfold colourAllowed
  congr 1
  simp only [List.contains_eq_mem, List.mem_filterMap]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨colour, other⟩, hmem, hDist, hColor⟩
    exact ⟨(colour, other), hmem, by simpa [hDist] using hColor⟩
  · rintro ⟨⟨colour, other⟩, hmem, happ⟩
    by_cases hDist : 4 * wordDistance q word other < q
    · exact ⟨(colour, other), hmem, hDist, by simpa [hDist] using happ⟩
    · simp [hDist] at happ

private abbrev ColourStepEncoding :=
  encProd (encProd encUnary (encList encUnary)) encNat

private theorem colourAllowed_polyTime :
    ComputableInPolyTime (fun p : ((ℕ × List ℕ) × ℕ) × ℕ =>
      colourAllowed p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd ColourStepEncoding encUnary) encBool := by
  let hState := ComputableInPolyTime.fst ColourStepEncoding encUnary
  have hList := (ComputableInPolyTime.zipIdx encUnary).comp hState.fst'.snd'
  let hInput := ComputableInPolyTime.fst (encProd ColourStepEncoding encUnary)
    (encProd encUnary encUnary)
  let hEntry := ComputableInPolyTime.snd (encProd ColourStepEncoding encUnary)
    (encProd encUnary encUnary)
  have hQ := hInput.fst'.fst'.fst'
  have hWord := hInput.fst'.snd'
  have hOther := ComputableInPolyTime.unary_to_binary.comp hEntry.snd'
  have hDistance := wordDistance_polyTime.comp (hQ.prod (hWord.prod hOther))
  have hClose := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hDistance) hQ
  have hSame := ComputableInPolyTime.decide_eq' hEntry.fst' hInput.snd'
  have hTest : ComputableInPolyTime (fun p : (((ℕ × List ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
      decide (4 * wordDistance p.1.1.1.1 p.1.1.2 p.2.2 < p.1.1.1.1) && p.2.1 == p.1.2)
      (encProd (encProd ColourStepEncoding encUnary) (encProd encUnary encUnary)) encBool :=
    (ComputableInPolyTime.bool_and.comp (hClose.prod hSame)).of_enc_eq fun _ => by
      simp only [Function.comp_apply, Bool.beq_eq_decide_eq]
  exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput hList hTest)

def nextColourRaw (q : ℕ) (earlier : List ℕ) (word : ℕ) : ℕ :=
  ((List.range (earlier.length + 1)).find? (colourAllowed q earlier word)).getD earlier.length

private theorem nextColourRaw_le (q : ℕ) (earlier : List ℕ) (word : ℕ) :
    nextColourRaw q earlier word ≤ earlier.length := by
  unfold nextColourRaw
  cases h : (List.range (earlier.length + 1)).find? (colourAllowed q earlier word) with
  | none => simp
  | some c =>
    have hlt := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simpa only [Option.getD_some, Nat.lt_succ_iff] using hlt

private theorem nextColourRaw_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => nextColourRaw p.1.1 p.1.2 p.2)
      ColourStepEncoding encUnary := by
  let hIn := ComputableInPolyTime.fst (encProd encUnary (encList encUnary)) encNat
  have hLength := (ComputableInPolyTime.length_list encUnary).comp hIn.snd'
  have hRange := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_add' hLength (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.findWithInput hRange colourAllowed_polyTime) hLength

/-- Greedy colours for the first `n` orientation words. -/
def boundedGreedyColours (q n : ℕ) : List ℕ :=
  (List.range n).foldl (fun earlier word => earlier ++ [nextColourRaw q earlier word]) []

theorem boundedGreedyColours_eq (q : ℕ) :
    boundedGreedyColours q (2 ^ q) = greedyColours q := by
  unfold boundedGreedyColours greedyColours nextColourRaw
  simp only [colourAllowed_eq]

theorem boundedGreedyColours_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => boundedGreedyColours p.1 p.2)
      (encProd encUnary encUnary) (encList encUnary) := by
  let hQ := ComputableInPolyTime.fst encUnary encUnary
  let hN := ComputableInPolyTime.snd encUnary encUnary
  have hList := ComputableInPolyTime.range_binary.comp hN
  have hStep : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ =>
      p.1.2 ++ [nextColourRaw p.1.1 p.1.2 p.2]) ColourStepEncoding (encList encUnary) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.fst _ _).snd'
      (ComputableInPolyTime.cons' nextColourRaw_polyTime (ComputableInPolyTime.const []))
  have hSize : PolyBounded (fun p : ℕ × ℕ => ((encProd encUnary encUnary) p).length)
      (fun p => p.2 * (2 * p.2 + 1)) := by
    have hNSize := hN.polyBounded_length
    simp only [encUnary_apply, List.length_replicate] at hNSize
    exact hNSize.mul (((PolyBounded.const 2).mul hNSize).add (.const 1))
  exact (ComputableInPolyTime.foldlWith_spec
    (step := fun q earlier word => earlier ++ [nextColourRaw q earlier word]) hQ hList (ComputableInPolyTime.const []) hStep
    (fun p done earlier => earlier.length = done.length ∧ ∀ c ∈ earlier, c ≤ p.2)
    (fun _ => by simp)
    (fun p done earlier word hPrefix ⟨hLength, hEarlier⟩ => by
      have hDone := hPrefix.length_le
      simp only [List.length_append, List.length_singleton, Function.comp_apply, List.length_range] at hDone
      refine ⟨by simp [hLength], ?_⟩
      intro c hMem
      simp only [List.mem_append, List.mem_singleton] at hMem
      rcases hMem with hMem | rfl
      · exact hEarlier c hMem
      · exact (nextColourRaw_le _ _ _).trans (by omega))
    hSize (fun p done earlier hPrefix ⟨hLength, hEarlier⟩ => by
      have hDone := hPrefix.length_le
      simp only [Function.comp_apply, List.length_range] at hDone
      exact length_encList_unary_le (by omega) hEarlier)).1

end Obfuscation.Bilinear

end
