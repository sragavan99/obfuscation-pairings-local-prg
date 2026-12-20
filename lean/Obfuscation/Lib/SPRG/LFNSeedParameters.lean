module

public import Obfuscation.Defs.Theorem.LFNReduction
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Data.Nat.Factorial.Basic

/-!
Outside Lean: `CslibFrontier.Foundations.Data.BitString.Basic` (`BitString.equivFin`),
`CslibFrontier.Foundations.Data.BitString.Parity` (`parity`), Lean's `Nat.le_log2` and
`Nat.log2_lt`, and `Mathlib.Analysis.SpecialFunctions.Pow.Real` (`Real.rpow_mul`,
`Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`). The length bounds also use
Mathlib's `Nat.floor_mono`.

The seed parameters specify the active lengths, threshold arithmetic and
zero-based seed and tape layouts. Each bucket consists of a square array of cells. Its threshold and coordinate words read the least significant bit first.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.LFNSeed

open Cslib Obfuscation.Theorem
open scoped BigOperators

def scaleLog (A m : ℕ) : ℕ := m.log2 / (A + 1)

def coordinateLength (A m : ℕ) : ℕ := 2 * scaleLog A m

def side (A m : ℕ) : ℕ := 2 ^ coordinateLength A m

def bucketSize (A m : ℕ) : ℕ := side A m * side A m

def bucketCount (A m : ℕ) : ℕ := lfnScaleBase A m ^ (A - 2)

def thresholdLength (A m : ℕ) : ℕ := 4 * A * scaleLog A m

def bucketTapeLength (A m : ℕ) : ℕ :=
  thresholdLength A m + 2 * A * coordinateLength A m

def tapeLengthUsed (A m : ℕ) : ℕ :=
  lfnDimension A m + bucketCount A m * bucketTapeLength A m

def seedLengthUsed (A m : ℕ) : ℕ :=
  lfnDimension A m + bucketCount A m * (2 * A * side A m)

def bucketTapeStart (A m bucket : ℕ) : ℕ :=
  lfnDimension A m + bucket * bucketTapeLength A m

def coordinateTapeStart (A m bucket hit : ℕ) (column : Bool) : ℕ :=
  bucketTapeStart A m bucket + thresholdLength A m +
    (2 * hit + column.toNat) * coordinateLength A m

def vectorAddress (A m bucket hit : ℕ) (column : Bool) (coordinate : ℕ) : ℕ :=
  lfnDimension A m + (bucket * (2 * A) + 2 * hit + column.toNat) * side A m + coordinate

def bucketOf (A m i : ℕ) : ℕ := i / bucketSize A m

def cellCoordinate (A m i : ℕ) (column : Bool) : ℕ :=
  if column then i % side A m else (i / side A m) % side A m

def seedAddress (A m i hit : ℕ) (column : Bool) : ℕ :=
  vectorAddress A m (bucketOf A m i) hit column (cellCoordinate A m i column)

def readBit {m : ℕ} (tape : def_bits m) (i : ℕ) : Bool :=
  if h : i < m then tape ⟨i, h⟩ else false

def readWord {m : ℕ} (tape : def_bits m) (start width : ℕ) : ℕ :=
  (BitString.equivFin width (fun i => readBit tape (start + i.val))).val

def thresholdWeight (A m v : ℕ) : ℕ :=
  (A.factorial / v.factorial) * lfnScaleBase A m ^ (8 * (A - v))

def thresholdSum (A m j : ℕ) : ℕ :=
  ∑ v ∈ Finset.range (j + 1), thresholdWeight A m v

def threshold (A m j : ℕ) : ℕ :=
  (2 ^ thresholdLength A m * thresholdSum A m j) / thresholdSum A m A

theorem thresholdSum_pos (A m : ℕ) : 0 < thresholdSum A m A := by
  have hLast : thresholdWeight A m A = 1 := by
    simp [thresholdWeight, Nat.div_self (Nat.factorial_pos A)]
  unfold thresholdSum
  rw [Finset.sum_range_succ, hLast]
  omega

theorem threshold_lt {A m hit : ℕ} (hh : hit < A) :
    threshold A m hit < 2 ^ thresholdLength A m := by
  have hPrefix : thresholdSum A m hit ≤ ∑ v ∈ Finset.range A, thresholdWeight A m v :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hh)
  have hLast : thresholdWeight A m A = 1 := by
    simp [thresholdWeight, Nat.div_self (Nat.factorial_pos A)]
  have hStrict : thresholdSum A m hit < thresholdSum A m A := by
    conv_rhs => rw [thresholdSum, Finset.sum_range_succ, hLast]
    omega
  exact (Nat.div_lt_iff_lt_mul (thresholdSum_pos A m)).2
    (Nat.mul_lt_mul_of_pos_left hStrict (Nat.two_pow_pos _))

def secret (A : ℕ) {m : ℕ} (seed : def_bits m) : def_bits (lfnDimension A m) :=
  fun i => readBit seed i.val

def noise (A : ℕ) {m : ℕ} (seed : def_bits m) : def_bits (lfnBucketWidth A m) :=
  fun i => parity A fun h =>
    readBit seed (seedAddress A m i.val h.val false) &&
      readBit seed (seedAddress A m i.val h.val true)

def tapeHit {m : ℕ} (A : ℕ) (tape : def_bits m) (i h : ℕ) : Bool :=
  let b := bucketOf A m i
  decide (threshold A m h ≤ readWord tape (bucketTapeStart A m b) (thresholdLength A m)) &&
    (decide (readWord tape (coordinateTapeStart A m b h false) (coordinateLength A m) =
      cellCoordinate A m i false) &&
    decide (readWord tape (coordinateTapeStart A m b h true) (coordinateLength A m) =
      cellCoordinate A m i true))

def tapeNoise (A : ℕ) {m : ℕ} (tape : def_bits m) : def_bits (lfnBucketWidth A m) :=
  fun i => parity A fun h => tapeHit A tape i.val h.val

theorem exponent_ge {A : ℕ} (delta : Set.Ioo (0 : ℝ) 1)
    (hA : Nat.ceil (13 / (delta : ℝ)) ≤ A) : 14 ≤ A := by
  have h13 : (13 : ℝ) < 13 / (delta : ℝ) := (lt_div_iff₀ delta.property.1).2
    (by nlinarith [delta.property.2])
  have hceil : (13 / (delta : ℝ)) ≤ A := (Nat.le_ceil _).trans (by exact_mod_cast hA)
  have h : 13 < A := by exact_mod_cast h13.trans_le hceil
  omega

theorem active_pos {A m : ℕ} (ha : lfnActivityOnset A ≤ m) : 0 < m :=
  (Nat.two_pow_pos _).trans_le ha

theorem activeLog {A m : ℕ} (ha : lfnActivityOnset A ≤ m) : 2 * A + 3 ≤ scaleLog A m := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < A + 1)).2
  exact (Nat.le_log2 (active_pos ha).ne').2 ha

theorem scaleLower (A : ℕ) {m : ℕ} (hm : 0 < m) :
    lfnScaleBase A m ^ (A + 1) ≤ m := by
  unfold lfnScaleBase
  rw [← pow_mul]
  exact (Nat.le_log2 hm.ne').1 (Nat.div_mul_le_self _ _)

theorem scaleUpper (A : ℕ) {m : ℕ} (hm : 0 < m) :
    m < 2 ^ ((scaleLog A m + 1) * (A + 1)) := by
  apply (Nat.log2_lt hm.ne').1
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < A + 1)).1 (by simp [scaleLog])

theorem side_pos (A m : ℕ) : 0 < side A m := Nat.two_pow_pos _

theorem side_eq (A m : ℕ) : side A m = lfnScaleBase A m ^ 2 := by
  simp only [side, coordinateLength, scaleLog, lfnScaleBase, ← pow_mul, Nat.mul_comm 2]

theorem side_mul_bucketCount {A : ℕ} (hA : 2 ≤ A) (m : ℕ) :
    side A m * bucketCount A m = lfnDimension A m := by
  rw [side_eq, bucketCount, lfnDimension, ← pow_add, Nat.add_sub_of_le hA]

theorem bucketCount_mul_bucketSize {A : ℕ} (hA : 2 ≤ A) (m : ℕ) :
    bucketCount A m * bucketSize A m = lfnBucketWidth A m := by
  rw [bucketSize, ← Nat.mul_assoc, Nat.mul_comm (bucketCount A m), side_mul_bucketCount hA,
    side_eq, lfnDimension, lfnBucketWidth, ← pow_add]

theorem dimension_le {A m : ℕ} (hm : 0 < m) : lfnDimension A m ≤ m :=
  (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_succ A)).trans (scaleLower A hm)

private theorem square_le_two_pow {r : ℕ} (hr : 16 ≤ r) : 64 * r * r ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ]
    have h : 64 * (r + 1) * (r + 1) ≤ 64 * r * r * 2 := by
      nlinarith [Nat.mul_le_mul_right r (show 4 ≤ r by omega)]
    exact h.trans (Nat.mul_le_mul_right 2 ih)

theorem activeScaleBound {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    64 * A * scaleLog A m ≤ lfnScaleBase A m := by
  have hr := activeLog ha
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 (show A ≤ scaleLog A m by omega))).trans
    (square_le_two_pow (by omega))

theorem scale_le_side (A m : ℕ) : lfnScaleBase A m ≤ side A m :=
  Nat.pow_le_pow_right (by decide) (by simp [coordinateLength, scaleLog]; omega)

theorem tapeLengthUsed_le {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    tapeLengthUsed A m ≤ m := by
  have hScale := scaleLower A (active_pos ha)
  have h2 : 2 ≤ lfnScaleBase A m := by
    change 2 ^ 1 ≤ 2 ^ scaleLog A m
    exact Nat.pow_le_pow_right (by decide) (by have := activeLog ha; omega)
  have hWidth : bucketTapeLength A m ≤ side A m := by
    have h := (activeScaleBound hA ha).trans (scale_le_side A m)
    simp only [bucketTapeLength, thresholdLength, coordinateLength]
    nlinarith
  have hMul := Nat.mul_le_mul_left (bucketCount A m) hWidth
  rw [Nat.mul_comm (bucketCount A m) (side A m), side_mul_bucketCount (by omega : 2 ≤ A)] at hMul
  calc
    tapeLengthUsed A m ≤ lfnDimension A m + lfnDimension A m := Nat.add_le_add_left hMul _
    _ = 2 * lfnDimension A m := by omega
    _ ≤ lfnScaleBase A m * lfnDimension A m := Nat.mul_le_mul_right _ h2
    _ = lfnScaleBase A m ^ (A + 1) := by rw [lfnDimension, pow_succ, Nat.mul_comm]
    _ ≤ m := hScale

theorem seedLengthUsed_le {A m : ℕ} (ha : lfnActivityOnset A ≤ m) (hA : 2 ≤ A) :
    seedLengthUsed A m ≤ m := by
  have hPow : 2 * A + 3 < 2 ^ (2 * A + 3) := Nat.lt_two_pow_self
  have hz : 1 + 2 * A ≤ lfnScaleBase A m :=
    (show 1 + 2 * A ≤ 2 * A + 3 by omega).trans
      (hPow.le.trans (Nat.pow_le_pow_right (by decide) (activeLog ha)))
  have hEq : seedLengthUsed A m = (1 + 2 * A) * lfnDimension A m := by
    unfold seedLengthUsed
    calc
      _ = lfnDimension A m + (2 * A) * (side A m * bucketCount A m) := by ring
      _ = _ := by rw [side_mul_bucketCount hA, Nat.add_mul, Nat.one_mul]
  rw [hEq]
  calc
    _ ≤ lfnScaleBase A m * lfnDimension A m := Nat.mul_le_mul_right _ hz
    _ = lfnScaleBase A m ^ (A + 1) := by rw [lfnDimension, pow_succ, Nat.mul_comm]
    _ ≤ m := scaleLower A (active_pos ha)

theorem blockIndex_lt {blocks width b j : ℕ} (hb : b < blocks) (hj : j < width) :
    b * width + j < blocks * width := calc
  b * width + j < b * width + width := Nat.add_lt_add_left hj _
  _ = (b + 1) * width := by ring
  _ ≤ blocks * width := Nat.mul_le_mul_right _ hb

theorem vectorAddress_lt {A m b h coordinate : ℕ} (column : Bool)
    (hb : b < bucketCount A m) (hh : h < A) (hc : coordinate < side A m) :
    vectorAddress A m b h column coordinate < seedLengthUsed A m := by
  have hslot : 2 * h + column.toNat < 2 * A := by cases column <;> simp <;> omega
  have h := blockIndex_lt (blockIndex_lt hb hslot) hc
  unfold vectorAddress seedLengthUsed
  rw [← Nat.mul_assoc (bucketCount A m)]
  simpa only [Nat.add_assoc] using Nat.add_lt_add_left h (lfnDimension A m)

theorem seedAddress_lt {A m i h : ℕ} (ha : lfnActivityOnset A ≤ m) (hA : 2 ≤ A)
    (hi : i < lfnBucketWidth A m) (hh : h < A) (column : Bool) :
    seedAddress A m i h column < m := by
  rw [← bucketCount_mul_bucketSize hA] at hi
  apply (vectorAddress_lt column (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hi)) hh ?_).trans_le
    (seedLengthUsed_le ha hA)
  cases column <;> exact Nat.mod_lt _ (side_pos A m)

theorem readBit_eq {m : ℕ} (tape : def_bits m) (i : ℕ) (hi : i < m) :
    readBit tape i = tape ⟨i, hi⟩ := dite_eq_left hi

theorem thresholdTapeAddress_lt {A m b bit : ℕ} (ha : lfnActivityOnset A ≤ m) (hA : 14 ≤ A)
    (hb : b < bucketCount A m) (hi : bit < thresholdLength A m) :
    bucketTapeStart A m b + bit < m := by
  have h : bit < bucketTapeLength A m := hi.trans_le (Nat.le_add_right _ _)
  exact (by simpa [bucketTapeStart, tapeLengthUsed, Nat.add_assoc] using
    Nat.add_lt_add_left (blockIndex_lt hb h) (lfnDimension A m) :
    bucketTapeStart A m b + bit < tapeLengthUsed A m).trans_le (tapeLengthUsed_le hA ha)

theorem coordinateTapeAddress_lt {A m b h bit : ℕ} (ha : lfnActivityOnset A ≤ m) (hA : 14 ≤ A)
    (hb : b < bucketCount A m) (hh : h < A) (hi : bit < coordinateLength A m) (column : Bool) :
    coordinateTapeStart A m b h column + bit < m := by
  have hSlot : 2 * h + column.toNat < 2 * A := by cases column <;> simp <;> omega
  have hWithin : thresholdLength A m + ((2 * h + column.toNat) * coordinateLength A m + bit) <
      bucketTapeLength A m := by
    unfold bucketTapeLength
    exact Nat.add_lt_add_left (blockIndex_lt hSlot hi) _
  exact (by simpa [coordinateTapeStart, bucketTapeStart, tapeLengthUsed, Nat.add_assoc] using
    Nat.add_lt_add_left (blockIndex_lt hb hWithin) (lfnDimension A m) :
    coordinateTapeStart A m b h column + bit < tapeLengthUsed A m).trans_le (tapeLengthUsed_le hA ha)

theorem bucketWidth_le_lfnStretch {A m : ℕ} {rho : ℝ} (hA : Nat.ceil (2 / rho) ≤ A)
    (hrho : 0 < rho) : lfnBucketWidth A m ≤ lfnStretch (lfnDimension A m) rho := by
  have hAreal : 2 / rho ≤ (A : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hA)
  have hR := (div_le_iff₀ hrho).1 hAreal
  unfold lfnBucketWidth lfnStretch lfnDimension
  apply Nat.le_floor
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.two_pow_pos (scaleLog A m)))
  push_cast
  linarith

theorem outputLength_le_bucketWidth {A m : ℕ} (ha : lfnActivityOnset A ≤ m) :
    outputLength m (lfnGeneratorStretch A : ℝ) ≤ lfnBucketWidth A m := by
  let r := scaleLog A m
  have hr : 2 * A + 3 ≤ r := activeLog ha
  have hrR : (2 : ℝ) * A + 3 ≤ r := by exact_mod_cast hr
  have hm : (m : ℝ) ≤ (2 : ℝ) ^ ((r + 1) * (A + 1)) :=
    by exact_mod_cast (scaleUpper A (active_pos ha)).le
  have hτ : (1 : ℝ) + (lfnGeneratorStretch A : ℝ) = 1 + 1 / (2 * ((A : ℝ) + 1)) := by
    simp [lfnGeneratorStretch]
  have hRatio : (((A : ℝ) + 1) * (1 + (lfnGeneratorStretch A : ℝ))) = A + 3 / 2 := by
    rw [hτ]
    field_simp
    ring
  have hPower : (m : ℝ) ^ (1 + (lfnGeneratorStretch A : ℝ)) ≤ (lfnBucketWidth A m : ℝ) := calc
    _ ≤ ((2 : ℝ) ^ ((r + 1) * (A + 1))) ^ (1 + (lfnGeneratorStretch A : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hm (by rw [hτ]; positivity)
    _ = (2 : ℝ) ^ (((r : ℝ) + 1) * (A + 3 / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      push_cast
      rw [mul_assoc, hRatio]
    _ ≤ (2 : ℝ) ^ ((r : ℝ) * (A + 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    _ = (lfnBucketWidth A m : ℝ) := by
      unfold lfnBucketWidth lfnScaleBase
      change _ = ((((2 : ℕ) ^ r) ^ (A + 2) : ℕ) : ℝ)
      rw [← pow_mul, Nat.cast_pow, ← Real.rpow_natCast]
      push_cast
      norm_num
  simpa only [outputLength, Nat.floor_natCast] using Nat.floor_mono hPower

end Obfuscation.SPRG.LFNSeed

end
