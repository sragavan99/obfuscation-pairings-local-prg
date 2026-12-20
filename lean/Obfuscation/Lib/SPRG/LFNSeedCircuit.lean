module

public import Obfuscation.Lib.SPRG.LFNSeedParameters
public import Obfuscation.Lib.SPRG.IdentitySeed
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Foundations.Data.BitString.Prefix
import Mathlib.Data.List.GetD

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Encoding.Basic`
(`Circuit.isSome_ofCode_iff`, `Circuit.code_of_ofCode_eq_some`, `Program.isCodeFrom_of_getElem`),
`CslibFrontier.Computability.Circuit.Encoding.Evaluation`
(`getD_evalCode`, `getD_evalCode_of_lt`, `Circuit.eval_eq_getD`), and
`CslibFrontier.Foundations.Data.BitString.Basic` and `.Prefix` for binary coordinates.

The seed circuit uses two constant gates, one chain per threshold
comparison and one equality chain per one-hot entry. OR is in the project's
De Morgan basis. The equality chains each provide their own literal
negations, and the active-length inequalities account for those gates in the size bound.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.LFNSeed

open Cslib Cslib.Circuits Obfuscation.Theorem

abbrev GateCode := Boolean.Op × List ℕ

def comparisonGateCount (A m : ℕ) : ℕ :=
  (bucketCount A m * A) * thresholdLength A m

def decoderCount (A m : ℕ) : ℕ :=
  ((bucketCount A m * A) * 2) * side A m

def decoderWidth (A m : ℕ) : ℕ := 2 * coordinateLength A m

def decoderGateCount (A m : ℕ) : ℕ := decoderCount A m * decoderWidth A m

def comparisonWire (A m bucket hit processed : ℕ) : ℕ :=
  if processed = 0 then m + 1
  else m + 2 + (bucket * A + hit) * thresholdLength A m + (processed - 1)

def comparisonGateAt (A m bucket hit bit : ℕ) : GateCode :=
  let op := if (threshold A m hit).testBit bit then Boolean.Op.and else Boolean.Op.or
  (op, [bucketTapeStart A m bucket + bit, comparisonWire A m bucket hit bit])

def comparisonGate (A m j : ℕ) : GateCode :=
  let q := j / thresholdLength A m
  comparisonGateAt A m (q / A) (q % A) (j % thresholdLength A m)

def decoderBucket (A m slot : ℕ) : ℕ := slot / side A m / 2 / A

def decoderHit (A m slot : ℕ) : ℕ := (slot / side A m / 2) % A

def decoderColumn (A m slot : ℕ) : Bool := decide (slot / side A m % 2 = 1)

def decoderCoordinate (A m slot : ℕ) : ℕ := slot % side A m

def decoderBase (A m slot : ℕ) : ℕ :=
  m + 2 + comparisonGateCount A m + slot * decoderWidth A m

def decoderWire (A m slot processed : ℕ) : ℕ :=
  if processed = 0 then
    comparisonWire A m (decoderBucket A m slot) (decoderHit A m slot) (thresholdLength A m)
  else decoderBase A m slot + (2 * processed - 1)

def decoderGateAt (A m slot bit phase : ℕ) : GateCode :=
  let coin := coordinateTapeStart A m (decoderBucket A m slot) (decoderHit A m slot)
    (decoderColumn A m slot) + bit
  if phase = 0 then (.not, [coin])
  else
    let literal := if (decoderCoordinate A m slot).testBit bit then coin
      else decoderBase A m slot + 2 * bit
    (.and, [decoderWire A m slot bit, literal])

def decoderGate (A m j : ℕ) : GateCode :=
  decoderGateAt A m (j / decoderWidth A m) ((j % decoderWidth A m) / 2)
    ((j % decoderWidth A m) % 2)

def outputWire (A m i : ℕ) : ℕ :=
  if i < lfnDimension A m then i
  else if i - lfnDimension A m < decoderCount A m then
    decoderWire A m (i - lfnDimension A m) (coordinateLength A m)
  else m

def constantGates : List GateCode := [(.const false, []), (.const true, [])]

def comparisonGates (A m : ℕ) : List GateCode :=
  (List.range (comparisonGateCount A m)).map (comparisonGate A m)

def decoderGates (A m : ℕ) : List GateCode :=
  (List.range (decoderGateCount A m)).map (decoderGate A m)

def activeCode (A m : ℕ) : Complexity.CircuitCode :=
  (constantGates ++ comparisonGates A m ++ decoderGates A m,
    (List.range m).map (outputWire A m))

theorem coordinateLength_pos {A m : ℕ} (ha : lfnActivityOnset A ≤ m) :
    0 < coordinateLength A m := by
  have h := activeLog ha
  unfold coordinateLength
  omega

private theorem thresholdLength_pos {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    0 < thresholdLength A m := by
  have h := activeLog ha
  unfold thresholdLength
  exact Nat.mul_pos (by omega) (by omega)

private theorem comparatorWire_lt {A m b h p : ℕ} (hb : b < bucketCount A m) (hh : h < A)
    (hp : p ≤ thresholdLength A m) :
    comparisonWire A m b h p < m + 2 + comparisonGateCount A m := by
  unfold comparisonWire
  split
  · omega
  · have h := blockIndex_lt (blockIndex_lt hb hh)
      (show p - 1 < thresholdLength A m by omega)
    unfold comparisonGateCount
    omega

theorem decoderBucket_lt {A m slot : ℕ} (hs : slot < decoderCount A m) :
    decoderBucket A m slot < bucketCount A m := by
  unfold decoderBucket
  apply Nat.div_lt_of_lt_mul
  apply Nat.div_lt_of_lt_mul
  apply Nat.div_lt_of_lt_mul
  simpa [decoderCount, Nat.mul_comm, Nat.mul_left_comm] using hs

theorem decoderHit_lt {A m : ℕ} (hA : 0 < A) (slot : ℕ) :
    decoderHit A m slot < A := Nat.mod_lt _ hA

private theorem comparisonGates_valid {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    Program.IsCodeFrom Boolean.signature m 2 (comparisonGates A m) := by
  apply Program.isCodeFrom_of_getElem
  intro j hj
  let u := thresholdLength A m
  have hu : 0 < u := thresholdLength_pos hA ha
  have hj' : j < (bucketCount A m * A) * u := by simpa [comparisonGates, comparisonGateCount] using hj
  have hq : j / u < bucketCount A m * A :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hj')
  have hb : j / u / A < bucketCount A m :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hq)
  have hh := Nat.mod_lt (j / u) (show 0 < A by omega)
  have hi := Nat.mod_lt j hu
  have hdata := thresholdTapeAddress_lt ha hA hb hi
  have hIndex := Nat.div_add_mod' (j / u) A
  have hGate := Nat.div_add_mod' j u
  have hPrev : comparisonWire A m (j / u / A) (j / u % A) (j % u) < m + 2 + j := by
    unfold comparisonWire
    split
    · omega
    · change m + 2 + (j / u / A * A + j / u % A) * u + (j % u - 1) < _
      rw [hIndex]
      omega
  simp only [comparisonGates, List.getElem_map, List.getElem_range]
  let gate := comparisonGateAt A m (j / u / A) (j / u % A) (j % u)
  change gate.2.length = Boolean.signature.Arity gate.1 ∧ ∀ i ∈ gate.2, i < m + 2 + j
  cases hBit : (threshold A m (j / u % A)).testBit (j % u) <;>
    simp [gate, comparisonGateAt, hBit] <;> omega

private theorem decoderGates_valid {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    Program.IsCodeFrom Boolean.signature m (2 + comparisonGateCount A m) (decoderGates A m) := by
  apply Program.isCodeFrom_of_getElem
  intro j hj
  let w := decoderWidth A m
  let slot := j / w
  let pos := j % w
  let bit := pos / 2
  have hw : 0 < w := Nat.mul_pos (by decide) (coordinateLength_pos ha)
  have hj' : j < decoderCount A m * w := by simpa [decoderGates, decoderGateCount] using hj
  have hslot : slot < decoderCount A m := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hj')
  have hpos : pos < w := Nat.mod_lt _ hw
  have hbit : bit < coordinateLength A m := Nat.div_lt_of_lt_mul hpos
  have hb := decoderBucket_lt hslot
  have hh := decoderHit_lt (m := m) (by omega : 0 < A) slot
  have hCoin := coordinateTapeAddress_lt ha hA hb hh hbit (decoderColumn A m slot)
  have hEnable := comparatorWire_lt hb hh (Nat.le_refl (thresholdLength A m))
  have hLayout : slot * w + pos = j := Nat.div_add_mod' j w
  have hBitLayout : bit * 2 + pos % 2 = pos := Nat.div_add_mod' pos 2
  have hPrevious : decoderWire A m slot bit < m + (2 + comparisonGateCount A m) + j := by
    unfold decoderWire decoderBase
    split
    · omega
    · change m + 2 + comparisonGateCount A m + slot * w + (2 * bit - 1) < _
      omega
  have hLiteral : pos % 2 ≠ 0 →
      decoderBase A m slot + 2 * bit < m + (2 + comparisonGateCount A m) + j := by
    change pos % 2 ≠ 0 →
      m + 2 + comparisonGateCount A m + slot * w + 2 * bit < _
    omega
  simp only [decoderGates, List.getElem_map, List.getElem_range]
  let coin := coordinateTapeStart A m (decoderBucket A m slot) (decoderHit A m slot)
    (decoderColumn A m slot) + bit
  let limit := m + (2 + comparisonGateCount A m) + j
  change (decoderGateAt A m slot bit (pos % 2)).2.length =
    Boolean.signature.Arity (decoderGateAt A m slot bit (pos % 2)).1 ∧
      ∀ a ∈ (decoderGateAt A m slot bit (pos % 2)).2, a < limit
  have hCoinBound : coin < limit := hCoin.trans_le (by dsimp [limit]; omega)
  by_cases hp : pos % 2 = 0
  · have hg : decoderGateAt A m slot bit (pos % 2) = (.not, [coin]) := by
      simp [decoderGateAt, hp, coin]
    rw [hg]
    exact ⟨rfl, fun a ha => (List.mem_singleton.mp ha).symm ▸ hCoinBound⟩
  · let literal := if (decoderCoordinate A m slot).testBit bit then coin
      else decoderBase A m slot + 2 * bit
    have hBound : literal < limit := by
      unfold literal
      split
      · exact hCoinBound
      · exact hLiteral hp
    have hg : decoderGateAt A m slot bit (pos % 2) =
        (.and, [decoderWire A m slot bit, literal]) := by
      simp [decoderGateAt, hp, literal, coin]
    rw [hg]
    refine ⟨rfl, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with he | he
    · exact he.symm ▸ hPrevious
    · exact (List.mem_singleton.mp he).symm ▸ hBound

theorem activeCode_valid {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    Program.IsCodeFrom Boolean.signature m 0 (activeCode A m).1 := by
  have hc : Program.IsCodeFrom Boolean.signature m 0 constantGates := by
    simp [constantGates, Program.IsCodeFrom, Boolean.signature]
  change Program.IsCodeFrom Boolean.signature m 0
    ((constantGates ++ comparisonGates A m) ++ decoderGates A m)
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append]
  exact ⟨⟨hc, comparisonGates_valid hA ha⟩, by
    have hCount : 0 + (constantGates ++ comparisonGates A m).length = 2 + comparisonGateCount A m := by
      simp [constantGates, comparisonGates]
      omega
    rw [hCount]
    exact decoderGates_valid hA ha⟩

theorem activeCode_gateCount (A m : ℕ) :
    (activeCode A m).1.length = 2 + comparisonGateCount A m + decoderGateCount A m := by
  simp [activeCode, constantGates, comparisonGates, decoderGates]
  omega

theorem codeIsCircuit {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    (Circuit.ofCode (σ := Boolean.signature) m m (activeCode A m)).isSome := by
  apply Circuit.isSome_ofCode_iff.mpr
  refine ⟨activeCode_valid hA ha, by simp [activeCode], ?_⟩
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  have hi' := List.mem_range.mp hi
  rw [activeCode_gateCount]
  unfold outputWire
  split
  · omega
  split
  · let slot := i - lfnDimension A m
    have hslot : slot < decoderCount A m := by assumption
    have hp := coordinateLength_pos ha
    have h := blockIndex_lt hslot (show 2 * coordinateLength A m - 1 < decoderWidth A m by
      unfold decoderWidth; omega)
    unfold decoderWire decoderBase decoderGateCount
    simp only [hp.ne', ite_false]
    change m + 2 + comparisonGateCount A m + slot * decoderWidth A m +
      (2 * coordinateLength A m - 1) < _
    omega
  · omega

theorem emptyPublicWidth : framedWidth 0 = 0 := by decide

theorem codeIsSamplerCircuit {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    (Circuit.ofCode (σ := Boolean.signature) (framedWidth 0 + m) m (activeCode A m)).isSome := by
  rw [emptyPublicWidth, Nat.zero_add]
  exact codeIsCircuit hA ha

def activeCircuit {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    def_circuit (framedWidth 0 + m) m :=
  (Circuit.ofCode (framedWidth 0 + m) m (activeCode A m)).get
    (codeIsSamplerCircuit hA ha)

theorem activeCircuit_code {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    (activeCircuit hA ha).code = activeCode A m :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (codeIsSamplerCircuit hA ha)).symm

def sampler (A : ℕ) (hA : 14 ≤ A) (m : ℕ) : def_algo (framedWidth 0) m :=
  ⟨m, if ha : lfnActivityOnset A ≤ m then activeCircuit hA ha else (copySeed m).circuit⟩

theorem sampler_circuit_active {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    (sampler A hA m).circuit = activeCircuit hA ha := dite_eq_left ha

theorem sampler_circuit_inactive {A m : ℕ} (hA : 14 ≤ A) (ha : m < lfnActivityOnset A) :
    (sampler A hA m).circuit = (copySeed m).circuit := dite_eq_right (Nat.not_le_of_lt ha)

private theorem activeGateBudget {A m : ℕ} (hA : 14 ≤ A) (ha : lfnActivityOnset A ≤ m) :
    3 * (comparisonGateCount A m + decoderGateCount A m) + 4 ≤ m := by
  let r := scaleLog A m
  let z := lfnScaleBase A m
  let n := lfnDimension A m
  let K := bucketCount A m
  let sideLength := side A m
  have hr := activeLog ha
  have hScale := activeScaleBound hA ha
  have hSlice : 12 * A ≤ sideLength := by
    apply Nat.le_trans _ (hScale.trans (scale_le_side A m))
    have hOne : 1 ≤ r := by dsimp [r]; omega
    have h := Nat.mul_le_mul_left (64 * A) hOne
    change _ ≤ 64 * A * r
    omega
  have hN : sideLength * K = n := side_mul_bucketCount (by omega : 2 ≤ A) m
  have hGate :
      3 * (comparisonGateCount A m + decoderGateCount A m) ≤ 25 * A * r * n := calc
    _ = (12 * A) * (A * r * K) + 24 * A * r * (sideLength * K) := by
      unfold comparisonGateCount decoderGateCount decoderCount decoderWidth thresholdLength coordinateLength
      dsimp [r, K, sideLength]
      ring
    _ ≤ sideLength * (A * r * K) + 24 * A * r * (sideLength * K) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hSlice) _
    _ = 25 * A * r * n := by rw [← hN]; ring
  have hCoefficient : 50 * A * r ≤ z := by
    apply Nat.le_trans _ hScale
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 50 ≤ 64))
  have hDouble : 2 * (3 * (comparisonGateCount A m + decoderGateCount A m)) ≤ m := calc
    _ ≤ 2 * (25 * A * r * n) := Nat.mul_le_mul_left 2 hGate
    _ = (50 * A * r) * n := by ring
    _ ≤ z * n := Nat.mul_le_mul_right _ hCoefficient
    _ = z ^ (A + 1) := by
      change z * z ^ A = z ^ (A + 1)
      rw [pow_succ, Nat.mul_comm]
    _ ≤ m := scaleLower A (active_pos ha)
  have hm : 8 ≤ m :=
    (show 2 ^ 3 ≤ 2 ^ ((2 * A + 3) * (A + 1)) by
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)).trans ha
  omega

theorem sampler_size (A : ℕ) (hA : 14 ≤ A) (m : ℕ) :
    circuitSize (sampler A hA m).circuit ≤ 4 * m + 2 := by
  by_cases ha : lfnActivityOnset A ≤ m
  · rw [sampler_circuit_active hA ha]
    have hg : (activeCircuit hA ha).size = 2 + comparisonGateCount A m + decoderGateCount A m := by
      rw [← Circuit.length_code_fst, activeCircuit_code, activeCode_gateCount]
    have h := circuitSize_le_of_gateCount (activeCircuit hA ha) hg.le
    have hWidth := emptyPublicWidth
    have hb := activeGateBudget hA ha
    exact h.trans (by omega)
  · rw [sampler_circuit_inactive hA (Nat.lt_of_not_ge ha)]
    change circuitSize (copySeed m).circuit ≤ 4 * m + 2
    rw [copySeed_size]
    omega

end Obfuscation.SPRG.LFNSeed

end
