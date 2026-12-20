module

public import Obfuscation.Lib.SPRG.LFNBuckets
public import Obfuscation.Lib.SPRG.LFNSeedEvaluation

/-!
Outside Lean: `CslibFrontier.Foundations.Data.BitString.Block`
(`BitString.blocksEquiv`), `CslibFrontier.Foundations.Data.BitString.Binary`
(`BitString.equivFin`), and Mathlib's `finProdFinEquiv`, the natural division
and remainder formulas, `PMF.map_comp` and `PMF.map_bind`.

The secret and the noise read by the source wiring
are the independent components obtained by splitting the fair tape.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Obfuscation.Theorem LFNSeed
open Cslib.Probability.PMF (pi)

private theorem activeTapeFit {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    lfnDimension A m + bucketCount A m * (thresholdLength A m +
      A * (coordinateLength A m + coordinateLength A m)) ≤ m := by
  rw [show thresholdLength A m + A * (coordinateLength A m + coordinateLength A m) =
    bucketTapeLength A m by unfold bucketTapeLength; ring]
  exact tapeLengthUsed_le hA ha

private def activeTapeParts {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) (tape : def_bits m) :
    def_bits (lfnDimension A m) ×
      (Fin (bucketCount A m) → BucketTape (thresholdLength A m) A (coordinateLength A m)) :=
  lfnTapeParts (activeTapeFit hA ha) tape

private theorem activeTapeParts_secret {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) : (activeTapeParts hA ha tape).1 = secret A tape := by
  funext j
  unfold activeTapeParts secret
  rw [lfnTapeParts_secret, readBit_eq tape _ (j.isLt.trans_le (dimension_le (active_pos ha)))]
  rfl

private theorem activeTapeParts_threshold_val {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) (b : Fin (bucketCount A m)) :
    ((activeTapeParts hA ha tape).2 b).1.val =
      readWord tape (bucketTapeStart A m b.val) (thresholdLength A m) := by
  unfold activeTapeParts
  rw [lfnTapeParts_threshold, readWord]
  apply congrArg (fun x : Fin (2 ^ thresholdLength A m) => x.val)
  apply congrArg (BitString.equivFin (thresholdLength A m))
  funext j
  rw [readBit_eq tape _ (thresholdTapeAddress_lt ha hA b.isLt j.isLt)]
  apply congrArg tape
  apply Fin.ext
  change lfnDimension A m + (j.val + (thresholdLength A m +
    A * (coordinateLength A m + coordinateLength A m)) * b.val) =
      bucketTapeStart A m b.val + j.val
  unfold bucketTapeStart bucketTapeLength
  ring

private theorem activeCoordinateBit {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) (b : Fin (bucketCount A m)) (h : Fin A) (column : Bool)
    (j : Fin (coordinateLength A m)) (p : Fin (coordinateLength A m + coordinateLength A m))
    (hp : p.val = column.toNat * coordinateLength A m + j.val) :
    tape (lfnBucketTapeIndex (activeTapeFit hA ha) b
        (Fin.natAdd (thresholdLength A m) (finProdFinEquiv (h, p)))) =
      readBit tape (coordinateTapeStart A m b.val h.val column + j.val) := by
  rw [readBit_eq tape _ (coordinateTapeAddress_lt ha hA b.isLt h.isLt j.isLt column)]
  apply congrArg tape
  apply Fin.ext
  change lfnDimension A m + (thresholdLength A m + (p.val +
    (coordinateLength A m + coordinateLength A m) * h.val) +
    (thresholdLength A m + A * (coordinateLength A m + coordinateLength A m)) * b.val) =
      coordinateTapeStart A m b.val h.val column + j.val
  rw [hp]
  unfold coordinateTapeStart bucketTapeStart bucketTapeLength
  ring

private theorem activeTapeParts_coordinates_val {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) (b : Fin (bucketCount A m)) (h : Fin A) :
    let coords := finProdFinEquiv.symm (((activeTapeParts hA ha tape).2 b).2 h)
    coords.1.val = readWord tape (coordinateTapeStart A m b.val h.val false) (coordinateLength A m) ∧
      coords.2.val = readWord tape (coordinateTapeStart A m b.val h.val true) (coordinateLength A m) := by
  unfold activeTapeParts
  dsimp only
  rw [lfnTapeParts_coordinates]
  constructor <;>
    unfold readWord <;>
    apply congrArg (fun x : Fin (2 ^ coordinateLength A m) => x.val) <;>
    apply congrArg (BitString.equivFin (coordinateLength A m)) <;>
    funext j
  · exact activeCoordinateBit hA ha tape b h false j (Fin.castAdd _ j) (by simp)
  · exact activeCoordinateBit hA ha tape b h true j (Fin.natAdd _ j) (by simp [Nat.add_comm])

private theorem activeTapeParts_noise {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) :
    lfnBucketFlatten A m (by omega) (fun b => lfnBucketParity A m ((activeTapeParts hA ha tape).2 b)) =
      tapeNoise A tape := by
  have hA2 : 2 ≤ A := by omega
  apply (lfnBucketFlatten A m hA2).symm.injective
  rw [Equiv.symm_apply_apply]
  funext b cell
  let j := Fin.cast (bucketCount_mul_bucketSize hA2 m) (finProdFinEquiv (b, cell))
  change lfnBucketParity A m ((activeTapeParts hA ha tape).2 b) cell = tapeNoise A tape j
  let B := bucketSize A m
  let D := side A m
  have hj : j.val = cell.val + B * b.val := rfl
  have hb : bucketOf A m j.val = b.val := by
    change j.val / B = b.val
    rw [hj, Nat.add_mul_div_left _ _ (lfnBucketSize_pos A m), Nat.div_eq_of_lt cell.isLt, zero_add]
  let cellPair := (finProdFinEquiv (m := D) (n := D)).symm cell
  have hx : cellCoordinate A m j.val false = cellPair.1.val := by
    have hBound : cell.val / D < D := Nat.div_lt_of_lt_mul cell.isLt
    change (j.val / D) % D = cell.val / D
    rw [hj]
    change ((cell.val + (D * D) * b.val) / D) % D = cell.val / D
    rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (side_pos A m), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hBound]
  have hy : cellCoordinate A m j.val true = cellPair.2.val := by
    change j.val % D = cell.val % D
    rw [hj]
    change (cell.val + (D * D) * b.val) % D = cell.val % D
    rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rw [lfnBucketParity_apply, tapeNoise]
  apply congrArg (parity A)
  funext h
  simp only [tapeHit, hb, hx, hy, ← activeTapeParts_threshold_val hA ha tape b]
  let target := ((activeTapeParts hA ha tape).2 b).2 h
  have hUV := activeTapeParts_coordinates_val hA ha tape b h
  have hCell : target.val = cell.val ↔
      readWord tape (coordinateTapeStart A m b.val h.val false) (coordinateLength A m) = cellPair.1.val ∧
      readWord tape (coordinateTapeStart A m b.val h.val true) (coordinateLength A m) = cellPair.2.val := by
    rw [← hUV.1, ← hUV.2]
    constructor
    · intro he
      have ht : target = (show Fin (2 ^ coordinateLength A m * 2 ^ coordinateLength A m) from cell) :=
        Fin.ext he
      change ((finProdFinEquiv.symm target).1.val = cellPair.1.val ∧
        (finProdFinEquiv.symm target).2.val = cellPair.2.val)
      rw [ht]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hFirst, hSecond⟩
      exact congrArg Fin.val
        (finProdFinEquiv.symm.injective (Prod.ext (Fin.ext hFirst) (Fin.ext hSecond)))
  change (_ && decide (target.val = cell.val)) = _
  simp only [hCell, Bool.decide_and]

/-- The semantic secret and bucket noise read from a single fair m-bit tape. -/
theorem lfnSecretNoise_law {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    (uniformBits m).map (fun tape => (secret A tape, tapeNoise A tape)) =
      (uniformBits (lfnDimension A m)).bind (fun s =>
        (lfnBucketProductLaw A m (by omega)).map (fun e => (s, e))) := by
  let flatten := lfnBucketFlatten A m (show 2 ≤ A by omega)
  let split := fun tape : def_bits m =>
    ((activeTapeParts hA ha tape).1, fun b => lfnBucketParity A m ((activeTapeParts hA ha tape).2 b))
  let combine := fun p : def_bits (lfnDimension A m) × (Fin (bucketCount A m) → def_bits (bucketSize A m)) =>
    (p.1, flatten p.2)
  have hSplit : (uniformBits m).map split =
      (uniformBits (lfnDimension A m)).bind (fun s =>
        (pi fun _ : Fin (bucketCount A m) => lfnBucketNoiseLaw A m).map (fun e => (s, e))) := by
    simpa only [split, activeTapeParts, lfnBucketParity_law] using
      lfnTapeParts_map (activeTapeFit hA ha) (lfnBucketParity A m)
  have hCombine : (fun tape : def_bits m => (secret A tape, tapeNoise A tape)) = combine ∘ split := by
    funext tape
    exact Prod.ext (activeTapeParts_secret hA ha tape).symm (activeTapeParts_noise hA ha tape).symm
  rw [hCombine, ← PMF.map_comp, hSplit, PMF.map_bind]
  apply congrArg ((uniformBits (lfnDimension A m)).bind)
  funext s
  rw [lfnBucketProductLaw, PMF.map_comp, PMF.map_comp]
  rfl

/-- The seed sampler and a wired row evaluator give the source output with independent bucket noise. -/
theorem lfnSeed_outputLaw {A m out : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (p : def_bits (framedWidth 0)) (fit : out ≤ lfnBucketWidth A m)
    (evaluate : def_bits m → def_bits out) (f : def_bits (lfnDimension A m) → def_bits out)
    (hEval : ∀ seed, evaluate seed =
      lfnXor (f (secret A seed)) (fun j => noise A seed (Fin.castLE fit j))) :
    (((sampler A hA m).law p).map evaluate) =
      (uniformBits (lfnDimension A m)).bind (fun s =>
        (lfnBucketProductLaw A m (by omega)).map (fun e =>
          lfnXor (f s) (fun j => e (Fin.castLE fit j)))) := by
  let output := fun pair : def_bits (lfnDimension A m) × def_bits (lfnBucketWidth A m) =>
    lfnXor (f pair.1) (fun j => pair.2 (Fin.castLE fit j))
  let sample : def_bits m → def_bits m := fun tape => (sampler A hA m).run p tape
  have hOutput : evaluate ∘ sample =
      output ∘ fun tape => (secret A tape, tapeNoise A tape) := by
    funext tape
    change evaluate ((sampler A hA m).run p tape) = output (secret A tape, tapeNoise A tape)
    simp only [hEval, sampler_secret hA ha p tape, sampler_noise hA ha p tape, output]
  change ((uniformBits m).map sample).map evaluate = _
  rw [PMF.map_comp, hOutput, ← PMF.map_comp, lfnSecretNoise_law hA ha, PMF.map_bind]
  apply congrArg ((uniformBits (lfnDimension A m)).bind)
  funext s
  rw [PMF.map_comp]
  rfl

end Obfuscation.SPRG

end
