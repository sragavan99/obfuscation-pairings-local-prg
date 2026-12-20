module

public import Obfuscation.Lib.SPRG.LFNSeedCircuit
import Mathlib.Data.List.OfFn

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Encoding.Evaluation`
(`getD_evalCode`, `getD_evalCode_of_lt`, `Circuit.eval_eq_getD`),
`CslibFrontier.Foundations.Data.BitString.Basic` (`BitString.val_equivFin_succ`),
`CslibFrontier.Foundations.Data.BitString.Prefix` (`BitString.val_equivFin_testBit`),
and `Mathlib.Data.List.OfFn` (`List.ofFn_fin_append`).

The circuit implements the threshold comparisons and one-hot vectors
at every active length. Reading the prescribed output coordinates gives
the first N tape bits and the parity of the enabled hits at each cell.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.LFNSeed

open Cslib Cslib.Circuits Obfuscation.Theorem

private def prefixValue (f : ℕ → Bool) (width : ℕ) : ℕ :=
  (BitString.equivFin width fun i => f i.val).val

private theorem prefixValue_lt (f : ℕ → Bool) (n : ℕ) : prefixValue f n < 2 ^ n :=
  (BitString.equivFin n fun i => f i.val).isLt

private theorem prefixValue_succ (f : ℕ → Bool) (n : ℕ) :
    prefixValue f (n + 1) = prefixValue f n + (f n).toNat * 2 ^ n := by
  unfold prefixValue
  rw [BitString.val_equivFin_succ]
  rfl

private theorem prefixValue_zero (f : ℕ → Bool) : prefixValue f 0 = 0 := by
  have h := prefixValue_lt f 0
  omega

private theorem prefixGE (input target : ℕ → Bool) (n : ℕ) :
    decide (prefixValue target (n + 1) ≤ prefixValue input (n + 1)) =
      if target n then input n && decide (prefixValue target n ≤ prefixValue input n)
      else input n || decide (prefixValue target n ≤ prefixValue input n) := by
  have hi := prefixValue_lt input n
  have ht := prefixValue_lt target n
  rw [prefixValue_succ, prefixValue_succ]
  cases input n <;> cases target n <;> simp <;> omega

private theorem prefixEQ (input target : ℕ → Bool) (n : ℕ) :
    decide (prefixValue input (n + 1) = prefixValue target (n + 1)) =
      (decide (prefixValue input n = prefixValue target n) &&
        (if target n then input n else !input n)) := by
  have hi := prefixValue_lt input n
  have ht := prefixValue_lt target n
  rw [prefixValue_succ, prefixValue_succ]
  cases input n <;> cases target n <;> simp <;> omega

private theorem prefixValue_testBit {n t : ℕ} (ht : t < 2 ^ n) :
    prefixValue (Nat.testBit t) n = t :=
  BitString.val_equivFin_testBit ht

private theorem blockQuotient {width b j : ℕ} (hj : j < width) :
    (b * width + j) / width = b := by
  rw [Nat.mul_comm b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]

private def wireValue {m : ℕ} (A : ℕ) (tape : def_bits m) (i : ℕ) : Bool :=
  (evalCode Boolean.interpretation false (List.ofFn tape) (activeCode A m).1).getD i false

private theorem wireValue_input {A m i : ℕ} (tape : def_bits m) (hi : i < m) :
    wireValue A tape i = readBit tape i := by
  rw [wireValue, getD_evalCode_of_lt _ _ _ _ (by simpa using hi), readBit_eq tape i hi]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem wireValue_gate {A m j : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) {gate : GateCode} (hg : (activeCode A m).1[j]? = some gate) :
    wireValue A tape (m + j) =
      Boolean.interpretation gate.1
        (fun a => gate.2[a.val]?.elim false (fun i => wireValue A tape i)) := by
  have hvalid : Program.IsCodeFrom Boolean.signature (List.ofFn tape).length 0 (activeCode A m).1 :=
    by simpa using activeCode_valid hA ha
  simpa only [wireValue, List.length_ofFn] using
    getD_evalCode Boolean.interpretation false (List.ofFn tape) hvalid hg

private theorem trueWire {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) : wireValue A tape (m + 1) = true := by
  exact wireValue_gate hA ha tape (gate := (.const true, [])) (by rfl)

private theorem falseWire {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) : wireValue A tape m = false := by
  exact wireValue_gate hA ha tape (j := 0) (gate := (.const false, [])) (by rfl)

private theorem getComparisonGate {A m b h j : ℕ}
    (hb : b < bucketCount A m) (hh : h < A) (hj : j < thresholdLength A m) :
    (activeCode A m).1[2 + ((b * A + h) * thresholdLength A m + j)]? =
      some (comparisonGateAt A m b h j) := by
  let i := (b * A + h) * thresholdLength A m + j
  have hIndex : i < comparisonGateCount A m := blockIndex_lt (blockIndex_lt hb hh) hj
  have hList : i < (comparisonGates A m).length := by simpa [comparisonGates] using hIndex
  change ([((.const false : Boolean.Op), []), (.const true, [])] ++
    (comparisonGates A m ++ decoderGates A m))[2 + i]? = _
  rw [show 2 + i = (i + 1) + 1 by omega]
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left hList]
  simp only [comparisonGates, List.getElem?_map, List.getElem?_range hIndex, Option.map_some]
  rw [comparisonGate]
  simp only [i, blockQuotient hj, blockQuotient hh, Nat.mul_add_mod_of_lt hh,
    Nat.mul_add_mod_of_lt hj]

private theorem comparator_eval {A m b h : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) (hb : b < bucketCount A m) (hh : h < A)
    (j : ℕ) (hj : j ≤ thresholdLength A m) :
    wireValue A tape (comparisonWire A m b h j) =
      decide (prefixValue (Nat.testBit (threshold A m h)) j ≤
        readWord tape (bucketTapeStart A m b) j) := by
  induction j with
  | zero =>
    simp only [comparisonWire, ite_true, prefixValue_zero]
    exact trueWire hA ha tape
  | succ j ih =>
    have hi : j < thresholdLength A m := hj
    have hCode := getComparisonGate hb hh hi
    have hValue := wireValue_gate hA ha tape hCode
    have hPrev := ih hi.le
    have hInput := wireValue_input (A := A) tape (thresholdTapeAddress_lt ha hA hb hi)
    have hWire : comparisonWire A m b h (j + 1) =
        m + (2 + ((b * A + h) * thresholdLength A m + j)) := by
      simp [comparisonWire, Nat.add_assoc]
    rw [hWire, hValue]
    change _ = decide (prefixValue (Nat.testBit (threshold A m h)) (j + 1) ≤
      prefixValue (fun i => readBit tape (bucketTapeStart A m b + i)) (j + 1))
    rw [prefixGE]
    cases hBit : (threshold A m h).testBit j
    · have hGate : comparisonGateAt A m b h j =
          (.or, [bucketTapeStart A m b + j, comparisonWire A m b h j]) := by
        simp [comparisonGateAt, hBit]
      rw [hGate]
      change (wireValue A tape (bucketTapeStart A m b + j) ||
        wireValue A tape (comparisonWire A m b h j)) = _
      rw [hInput, hPrev]
      rfl
    · have hGate : comparisonGateAt A m b h j =
          (.and, [bucketTapeStart A m b + j, comparisonWire A m b h j]) := by
        simp [comparisonGateAt, hBit]
      rw [hGate]
      change (wireValue A tape (bucketTapeStart A m b + j) &&
        wireValue A tape (comparisonWire A m b h j)) = _
      rw [hInput, hPrev]
      rfl

private theorem comparator_full_eval {A m b h : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) (hb : b < bucketCount A m) (hh : h < A) :
    wireValue A tape (comparisonWire A m b h (thresholdLength A m)) =
      decide (threshold A m h ≤ readWord tape (bucketTapeStart A m b) (thresholdLength A m)) := by
  rw [comparator_eval hA ha tape hb hh _ le_rfl, prefixValue_testBit (threshold_lt hh)]

private theorem getDecoderGate {A m slot j phase : ℕ} (hs : slot < decoderCount A m)
    (hj : j < coordinateLength A m) (hp : phase < 2) :
    (activeCode A m).1[2 + comparisonGateCount A m + (slot * decoderWidth A m + (2 * j + phase))]? =
      some (decoderGateAt A m slot j phase) := by
  let i := slot * decoderWidth A m + (2 * j + phase)
  have hPos : 2 * j + phase < decoderWidth A m := by unfold decoderWidth; omega
  have hIndex : i < decoderGateCount A m := blockIndex_lt hs hPos
  change ((constantGates ++ comparisonGates A m) ++ decoderGates A m)[
    2 + comparisonGateCount A m + i]? = _
  have hLen : (constantGates ++ comparisonGates A m).length = 2 + comparisonGateCount A m := by
    simp [constantGates, comparisonGates]
    omega
  rw [List.getElem?_append_right (by rw [hLen]; omega), hLen, Nat.add_sub_cancel_left]
  simp only [decoderGates, List.getElem?_map, List.getElem?_range hIndex, Option.map_some]
  have hQ : i / decoderWidth A m = slot := blockQuotient hPos
  have hR : i % decoderWidth A m = 2 * j + phase := Nat.mul_add_mod_of_lt hPos
  unfold decoderGate
  rw [hQ, hR, Nat.mul_comm 2 j, blockQuotient hp, Nat.mul_add_mod_of_lt hp]

private theorem decoder_eval {A m slot : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) (hs : slot < decoderCount A m) (j : ℕ) (hj : j ≤ coordinateLength A m) :
    let b := decoderBucket A m slot
    let h := decoderHit A m slot
    let start := coordinateTapeStart A m b h (decoderColumn A m slot)
    wireValue A tape (decoderWire A m slot j) =
      (decide (threshold A m h ≤ readWord tape (bucketTapeStart A m b) (thresholdLength A m)) &&
        decide (readWord tape start j = prefixValue (Nat.testBit (decoderCoordinate A m slot)) j)) := by
  let b := decoderBucket A m slot
  let h := decoderHit A m slot
  let start := coordinateTapeStart A m b h (decoderColumn A m slot)
  let target := Nat.testBit (decoderCoordinate A m slot)
  let enabled := decide (threshold A m h ≤ readWord tape (bucketTapeStart A m b) (thresholdLength A m))
  change wireValue A tape (decoderWire A m slot j) =
    (enabled && decide (readWord tape start j = prefixValue target j))
  have hb : b < bucketCount A m := decoderBucket_lt hs
  have hh : h < A := decoderHit_lt (by omega : 0 < A) slot
  induction j with
  | zero =>
    have hZero : readWord tape start 0 = 0 :=
      prefixValue_zero (fun i => readBit tape (start + i))
    simp only [decoderWire, ite_true, hZero, prefixValue_zero, decide_true, Bool.and_true]
    exact comparator_full_eval hA ha tape hb hh
  | succ j ih =>
    have hi : j < coordinateLength A m := hj
    have hCoinBound : start + j < m :=
      coordinateTapeAddress_lt ha hA hb hh hi (decoderColumn A m slot)
    have hInput := wireValue_input (A := A) tape hCoinBound
    have hEven := wireValue_gate hA ha tape (getDecoderGate hs hi (show 0 < 2 by decide))
    have hOdd := wireValue_gate hA ha tape (getDecoderGate hs hi (show 1 < 2 by decide))
    have hPrev := ih hi.le
    have hEvenWire : decoderBase A m slot + 2 * j =
        m + (2 + comparisonGateCount A m + (slot * decoderWidth A m + (2 * j + 0))) := by
      unfold decoderBase
      omega
    have hOddWire : decoderWire A m slot (j + 1) =
        m + (2 + comparisonGateCount A m + (slot * decoderWidth A m + (2 * j + 1))) := by
      simp [decoderWire, decoderBase]
      omega
    have hNegative : wireValue A tape (decoderBase A m slot + 2 * j) = !readBit tape (start + j) := by
      rw [hEvenWire, hEven]
      change (!wireValue A tape (start + j)) = _
      rw [hInput]
    rw [hOddWire, hOdd]
    change _ = (enabled && decide (prefixValue (fun i => readBit tape (start + i)) (j + 1) =
      prefixValue target (j + 1)))
    rw [prefixEQ]
    cases hBit : target j
    · have hg : decoderGateAt A m slot j 1 =
          (.and, [decoderWire A m slot j, decoderBase A m slot + 2 * j]) := by
        simp [decoderGateAt, show (decoderCoordinate A m slot).testBit j = false from hBit]
      rw [hg]
      change (wireValue A tape (decoderWire A m slot j) &&
        wireValue A tape (decoderBase A m slot + 2 * j)) = _
      rw [hNegative, hPrev]
      exact Bool.and_assoc _ _ _
    · have hg : decoderGateAt A m slot j 1 =
          (.and, [decoderWire A m slot j, start + j]) := by
        simp [decoderGateAt, start, b, h, show (decoderCoordinate A m slot).testBit j = true from hBit]
      rw [hg]
      change (wireValue A tape (decoderWire A m slot j) && wireValue A tape (start + j)) = _
      rw [hInput, hPrev]
      exact Bool.and_assoc _ _ _

private theorem decoder_full_eval {A m slot : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (tape : def_bits m) (hs : slot < decoderCount A m) :
    let b := decoderBucket A m slot
    let h := decoderHit A m slot
    wireValue A tape (decoderWire A m slot (coordinateLength A m)) =
      (decide (threshold A m h ≤ readWord tape (bucketTapeStart A m b) (thresholdLength A m)) &&
        decide (readWord tape (coordinateTapeStart A m b h (decoderColumn A m slot))
          (coordinateLength A m) = decoderCoordinate A m slot)) := by
  have hc : decoderCoordinate A m slot < 2 ^ coordinateLength A m := Nat.mod_lt _ (side_pos A m)
  simpa only [prefixValue_testBit hc] using
    decoder_eval hA ha tape hs (coordinateLength A m) le_rfl

private theorem sampler_run_wire {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (p : def_bits (framedWidth 0)) (tape : def_bits m) (i : Fin m) :
    (sampler A hA m).run p tape i = wireValue A tape (outputWire A m i.val) := by
  change evalCircuit (n := framedWidth 0 + m) (sampler A hA m).circuit (bitsAppend p tape) i = _
  rw [sampler_circuit_active hA ha]
  change (activeCircuit hA ha).eval Boolean.interpretation (bitsAppend p tape) i = _
  rw [Circuit.eval_eq_getD _ _ false]
  have hp : List.ofFn p = [] := List.eq_nil_of_length_eq_zero (by simp [emptyPublicWidth])
  have hi : List.ofFn (bitsAppend p tape) = List.ofFn tape := by
    rw [List.ofFn_fin_append, hp, List.nil_append]
  have hw : ((activeCircuit hA ha).outputs i).toNat = outputWire A m i.val := by
    have hCode := congrArg (fun c : Complexity.CircuitCode => c.2.getD i.val 0)
      (activeCircuit_code hA ha)
    simpa [Circuit.code, activeCode, List.getD_eq_getElem?_getD, i.isLt] using hCode
  rw [hi, hw, activeCircuit_code]
  rfl

theorem sampler_secret {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (p : def_bits (framedWidth 0)) (tape : def_bits m) :
    secret A ((sampler A hA m).run p tape) = secret A tape := by
  funext i
  have hi := i.isLt.trans_le (dimension_le (A := A) (active_pos ha))
  simp only [secret, readBit_eq _ _ hi]
  rw [sampler_run_wire hA ha, outputWire, ite_eq_left i.isLt]
  exact (wireValue_input tape hi).trans (readBit_eq tape _ hi)

theorem sampler_vector {A m b h coordinate : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (hb : b < bucketCount A m) (hh : h < A) (hc : coordinate < side A m)
    (column : Bool) (p : def_bits (framedWidth 0)) (tape : def_bits m) :
    readBit ((sampler A hA m).run p tape) (vectorAddress A m b h column coordinate) =
      (decide (threshold A m h ≤ readWord tape (bucketTapeStart A m b) (thresholdLength A m)) &&
        decide (readWord tape (coordinateTapeStart A m b h column) (coordinateLength A m) =
          coordinate)) := by
  let slot := ((b * A + h) * 2 + column.toNat) * side A m + coordinate
  have hcol : column.toNat < 2 := by cases column <;> decide
  have hslot : slot < decoderCount A m :=
    blockIndex_lt (blockIndex_lt (blockIndex_lt hb hh) hcol) hc
  have hAddress : vectorAddress A m b h column coordinate = lfnDimension A m + slot := by
    unfold vectorAddress slot
    ring
  have hi := (vectorAddress_lt column hb hh hc).trans_le (seedLengthUsed_le ha (by omega))
  rw [readBit_eq _ _ hi, sampler_run_wire hA ha]
  change wireValue A tape (outputWire A m (vectorAddress A m b h column coordinate)) = _
  rw [hAddress, outputWire, ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left hslot]
  have hCoordinate : decoderCoordinate A m slot = coordinate := Nat.mul_add_mod_of_lt hc
  have hVector : slot / side A m = (b * A + h) * 2 + column.toNat := blockQuotient hc
  have hBucket : decoderBucket A m slot = b := by
    rw [decoderBucket, hVector, blockQuotient hcol, blockQuotient hh]
  have hHit : decoderHit A m slot = h := by
    rw [decoderHit, hVector, blockQuotient hcol, Nat.mul_add_mod_of_lt hh]
  have hColumn : decoderColumn A m slot = column := by
    rw [decoderColumn, hVector, Nat.mul_add_mod_of_lt hcol]
    cases column <;> rfl
  simpa only [hBucket, hHit, hCoordinate, hColumn] using decoder_full_eval hA ha tape hslot

theorem sampler_noise {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (p : def_bits (framedWidth 0)) (tape : def_bits m) :
    noise A ((sampler A hA m).run p tape) = tapeNoise A tape := by
  funext i
  have hBucket : bucketOf A m i.val < bucketCount A m := by
    have hi : i.val < bucketSize A m * bucketCount A m := by
      rw [Nat.mul_comm, bucketCount_mul_bucketSize (by omega : 2 ≤ A)]
      exact i.isLt
    exact Nat.div_lt_of_lt_mul hi
  unfold noise tapeNoise
  congr 1
  funext h
  have hrow : cellCoordinate A m i.val false < side A m := Nat.mod_lt _ (side_pos A m)
  have hcol : cellCoordinate A m i.val true < side A m := Nat.mod_lt _ (side_pos A m)
  rw [seedAddress, seedAddress, sampler_vector hA ha hBucket h.isLt hrow,
    sampler_vector hA ha hBucket h.isLt hcol]
  dsimp only [tapeHit]
  generalize decide (threshold A m h.val ≤ readWord tape
    (bucketTapeStart A m (bucketOf A m i.val)) (thresholdLength A m)) = enabled
  cases enabled <;> rfl

theorem sampler_padding {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m)
    (p : def_bits (framedWidth 0)) (tape : def_bits m) (i : Fin m) (hi : seedLengthUsed A m ≤ i.val) :
    (sampler A hA m).run p tape i = false := by
  have hn : lfnDimension A m ≤ i.val := (Nat.le_add_right _ _).trans hi
  have hCount : seedLengthUsed A m = lfnDimension A m + decoderCount A m := by
    unfold seedLengthUsed decoderCount
    ring
  rw [hCount] at hi
  rw [sampler_run_wire hA ha, outputWire, ite_eq_right (Nat.not_lt_of_ge hn), ite_eq_right (by omega)]
  exact falseWire hA ha tape

end Obfuscation.SPRG.LFNSeed

end
