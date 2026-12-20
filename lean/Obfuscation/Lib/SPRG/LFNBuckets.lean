module

public import Obfuscation.Lib.SPRG.LFNSeedParameters
public import Obfuscation.Lib.SPRG.LFNCountLaw
public import Obfuscation.Lib.SPRG.LFNTapeLaw
public import Obfuscation.Lib.SPRG.LFNSignedNoise

/-!
Outside Lean: `Cslib.Probability.PMF` (`uniformOfFintype_prod`),
`CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_pi_map_comp_embedding`),
`CslibFrontier.Probability.Product` (`pi`, `pi_map`),
`CslibFrontier.Foundations.Data.BitString.Parity` (`parityOn_eq_sum`),
`CslibFrontier.Foundations.Data.BitString.Block` (`BitString.blocksEquiv`),
and Mathlib's `Finset.sum_map`, `Finset.sum_filter`, `finProdFinEquiv`,
`PMF.map_bind`, `PMF.bind_map`, `PMF.map_comp`.

Each uniformly read threshold word chooses a finite
count of enabled hits. The noise in a bucket is the XOR of that many
independent uniform grid-cell indicators. The secret prefix is independent
of the product of the bucket laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Obfuscation.Theorem LFNSeed
open Cslib.Probability.PMF (pi uniformOfFintype uniformOfFintype_prod uniformOfFintype_pi_map_comp_embedding)

theorem lfnThreshold_mono (A m : ℕ) : Monotone (LFNSeed.threshold A m) := by
  intro i j h
  unfold LFNSeed.threshold
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.add_le_add_right h 1))

theorem lfnThreshold_last (A m : ℕ) : LFNSeed.threshold A m A = 2 ^ thresholdLength A m := by
  unfold LFNSeed.threshold
  exact Nat.mul_div_cancel _ (thresholdSum_pos A m)

/-- The exact distribution of the rounded Poisson hit count. -/
def lfnBucketCountLaw (A m : ℕ) : PMF (Fin (A + 1)) :=
  thresholdCountLaw (LFNSeed.threshold A m) (lfnThreshold_last A m).ge

theorem lfnBucketCountLaw_cdf (A m : ℕ) (j : Fin (A + 1)) :
    (∑ hit : Fin (A + 1), if hit.val ≤ j.val then (lfnBucketCountLaw A m hit).toReal else 0) =
      (LFNSeed.threshold A m j.val : ℝ) / ((2 ^ thresholdLength A m : ℕ) : ℝ) := by
  unfold lfnBucketCountLaw
  refine thresholdCountLaw_cdf _ _ (lfnThreshold_mono A m) j.val ?_
  exact (lfnThreshold_mono A m (Nat.le_of_lt_succ j.isLt)).trans (lfnThreshold_last A m).le

/-- XOR the unit vectors of the enabled grid cells. -/
def lfnBucketParity (A m : ℕ) (tape : BucketTape (thresholdLength A m) A (coordinateLength A m)) :
    def_bits (bucketSize A m) :=
  let count := enabledHitCount (LFNSeed.threshold A m) (lfnThreshold_last A m).ge tape.1
  ∑ h : Fin count.val, SignedNoise.unitVector (tape.2 (Fin.castLE (Nat.le_of_lt_succ count.isLt) h))

theorem lfnBucketSize_pos (A m : ℕ) : 0 < bucketSize A m :=
  Nat.mul_pos (side_pos A m) (side_pos A m)

/-- A single bucket law as a hit-count mixture of independent uniform walks. -/
def lfnBucketNoiseLaw (A m : ℕ) : BitLaw (bucketSize A m) :=
  SignedNoise.bucketNoiseLaw (lfnBucketSize_pos A m) (lfnBucketCountLaw A m)

theorem lfnBucketParity_law (A m : ℕ) :
    (uniformOfFintype (BucketTape (thresholdLength A m) A (coordinateLength A m))).map
      (lfnBucketParity A m) = lfnBucketNoiseLaw A m := by
  rw [← uniformOfFintype_prod, PMF.map_bind]
  unfold lfnBucketNoiseLaw SignedNoise.bucketNoiseLaw lfnBucketCountLaw thresholdCountLaw
  rw [PMF.bind_map]
  apply congrArg ((uniformOfFintype (Fin (2 ^ thresholdLength A m))).bind)
  funext U
  let count := enabledHitCount (LFNSeed.threshold A m) (lfnThreshold_last A m).ge U
  let embed : Fin count.val ↪ Fin A := ⟨Fin.castLE (Nat.le_of_lt_succ count.isLt), Fin.castLE_injective _⟩
  let : Nonempty (Fin (bucketSize A m)) := ⟨⟨0, lfnBucketSize_pos A m⟩⟩
  have hPrefix :
      (uniformOfFintype (Fin A → Fin (bucketSize A m))).map (fun coords h => coords (embed h)) =
        uniformOfFintype (Fin count.val → Fin (bucketSize A m)) :=
    uniformOfFintype_pi_map_comp_embedding embed
  change _ = (uniformOfFintype (Fin count.val → Fin (bucketSize A m))).map
    (fun cells => ∑ h, SignedNoise.unitVector (cells h))
  rw [← hPrefix, PMF.map_comp, PMF.map_comp]
  rfl

theorem lfnBucketParity_apply (A m : ℕ)
    (tape : BucketTape (thresholdLength A m) A (coordinateLength A m)) (cell : Fin (bucketSize A m)) :
    lfnBucketParity A m tape cell = parity A (fun h =>
      decide (LFNSeed.threshold A m h.val ≤ tape.1.val) && decide ((tape.2 h).val = cell.val)) := by
  let count := enabledHitCount (LFNSeed.threshold A m) (lfnThreshold_last A m).ge tape.1
  let embed : Fin count.val ↪ Fin A := ⟨Fin.castLE (Nat.le_of_lt_succ count.isLt), Fin.castLE_injective _⟩
  let bit : Fin A → Bool := fun h => SignedNoise.unitVector (tape.2 h) cell
  have hFilter : Finset.univ.map embed = Finset.univ.filter (fun h : Fin A => h.val < count.val) := by
    ext h
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hh
      exact ⟨⟨h.val, hh⟩, Fin.ext rfl⟩
  unfold parity
  rw [parityOn_eq_sum]
  calc
    _ = ∑ h : Fin count.val, bit (embed h) := by
      unfold lfnBucketParity
      rw [Finset.sum_apply]
      rfl
    _ = ∑ h ∈ Finset.univ.map embed, bit h := (Finset.sum_map _ _ _).symm
    _ = ∑ h : Fin A, if h.val < count.val then bit h else 0 := by
      rw [hFilter, Finset.sum_filter]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      have hEnabled : h.val < count.val ↔ LFNSeed.threshold A m h.val ≤ tape.1.val :=
        lt_enabledHitCount_iff _ _ (lfnThreshold_mono A m) _ _
      simp only [hEnabled]
      by_cases hOn : LFNSeed.threshold A m h.val ≤ tape.1.val
      · let target : Fin (bucketSize A m) := tape.2 h
        change (if _ then SignedNoise.unitVector target cell else 0) =
          (decide _ && decide (target.val = cell.val))
        by_cases hCell : target = cell
        · simp [hOn, SignedNoise.unitVector, hCell]
        · have hValue : target.val ≠ cell.val := fun h => hCell (Fin.ext h)
          simp [hOn, SignedNoise.unitVector, Ne.symm hCell, hValue]
          rfl
      · simp [hOn]
        rfl

/-- Concatenate independent bucket words in row-major order. -/
def lfnBucketFlatten (A m : ℕ) (hA : 2 ≤ A) :
    (Fin (bucketCount A m) → def_bits (bucketSize A m)) ≃ def_bits (lfnBucketWidth A m) :=
  BitString.blocksEquiv.symm.trans ((finCongr (bucketCount_mul_bucketSize hA m)).arrowCongr (Equiv.refl Bool))

/-- The bucket noise law on one full prefix of LFN labels. -/
def lfnBucketProductLaw (A m : ℕ) (hA : 2 ≤ A) : BitLaw (lfnBucketWidth A m) :=
  (pi fun _ : Fin (bucketCount A m) => lfnBucketNoiseLaw A m).map (lfnBucketFlatten A m hA)

end Obfuscation.SPRG

end
