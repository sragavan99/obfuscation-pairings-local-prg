module

public import Obfuscation.Lib.LFNRank
public import Obfuscation.Lib.CompilerProof.UniformCircuitCode
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Encoding.Basic` (`Circuit.isSome_ofCode_iff`,
`Circuit.code_of_ofCode_eq_some`, `Program.isCodeFrom_of_getElem`),
`CslibFrontier.Computability.Circuit.Encoding.Evaluation` (`getD_evalCode`, `getD_evalCode_of_lt`,
`Circuit.eval_eq_getD`), `CslibFrontier.Computability.Circuit.Encoding.Combinators`
(`Circuit.computableInPolyTime_code_replicate`), and the cslib-frontier polynomial-time natural
arithmetic and list combinators. Mathlib supplies `Finset.orderEmbOfFin_apply` and the cardinality
facts for the prefix calculation. `prefixWeight_succ` restates the private prefix recurrence
in the project's `Obfuscation.Lib.LFNRank`.
The prefix-count construction is serialized directly. Each step shares the old prefix
thresholds between the new thresholds and the rank flags. Address extraction is a disjunction
of the flags at positions with the chosen binary address bit.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib Cslib.Circuits Turing.MultiTapeTM

private abbrev GateCode := Boolean.Op × List ℕ

private def rankWire (n k i r : ℕ) : ℕ := n + 2 + 4 * (i * k + r)

/-- Zero threshold is true. Positive thresholds at the empty prefix are false. -/
private def thresholdWire (n k i p : ℕ) : ℕ :=
  if p = 0 then n + 1 else if i = 0 then n else rankWire n k (i - 1) (p - 1) + 1

private def rankGate (n k j : ℕ) : GateCode :=
  let i := (j / 4) / k
  let r := (j / 4) % k
  let w := n + 2 + 4 * (j / 4)
  let step := j % 4
  if step = 0 then (.and, [i, thresholdWire n k i r])
  else if step = 1 then (.or, [w, thresholdWire n k i (r + 1)])
  else if step = 2 then (.not, [thresholdWire n k i (r + 1)])
  else (.and, [w, w + 2])

private def addressBank (n k : ℕ) : ℕ := n + 2 + 4 * (n * k)

private def addressWire (n k c i : ℕ) : ℕ :=
  if i = 0 then n else addressBank n k + c * n + (i - 1)

private def addressTermWire (n k c i : ℕ) : ℕ :=
  let width := lfnAddressWidth n
  if i.testBit (width - 1 - c % width) then rankWire n k i (c / width) + 3 else n

private def addressGate (n k j : ℕ) : GateCode :=
  (.or, [addressWire n k (j / n) (j % n), addressTermWire n k (j / n) (j % n)])

private def constantGates : List GateCode := [(.const false, []), (.const true, [])]

private def rankGates (n k : ℕ) : List GateCode :=
  (List.range (4 * (n * k))).map (rankGate n k)

private def addressGates (n k : ℕ) : List GateCode :=
  (List.range (n * (k * lfnAddressWidth n))).map (addressGate n k)

private def parityTableWord (k : ℕ) : List Bool := List.ofFn (lfnParityTable k)

private def parityOutputWires (n k : ℕ) : List ℕ :=
  (List.range (k * lfnAddressWidth n)).map (fun c => addressWire n k c n) ++
    (parityTableWord k).map (fun b => if b then n + 1 else n)

private def sparseParityCode (n k : ℕ) : Complexity.CircuitCode :=
  ((constantGates ++ rankGates n k) ++ addressGates n k, parityOutputWires n k)

private theorem cellIndexLt {n k i r : ℕ} (hi : i < n) (hr : r < k) : i * k + r < n * k := by
  calc
    i * k + r < i * k + k := Nat.add_lt_add_left hr _
    _ = (i + 1) * k := by ring
    _ ≤ n * k := Nat.mul_le_mul_right _ (by omega)

private theorem thresholdWire_lt {n k i p : ℕ} (hp : p ≤ k) :
    thresholdWire n k i p < rankWire n k i 0 := by
  unfold thresholdWire
  split_ifs with hpZero hiZero
  · unfold rankWire; omega
  · unfold rankWire; omega
  · have h := cellIndexLt (n := i) (i := i - 1) (r := p - 1) (k := k) (by omega) (by omega)
    unfold rankWire
    omega

private theorem rankGates_valid (n k : ℕ) : Program.IsCodeFrom Boolean.signature n 2 (rankGates n k) := by
  apply Program.isCodeFrom_of_getElem
  intro j hj
  have hj' : j < 4 * (n * k) := by simpa [rankGates] using hj
  have hk : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hj'
  have hCell : j / 4 < n * k := by omega
  have hi : (j / 4) / k < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n k ▸ hCell)
  have hRank := Nat.mod_lt (j / 4) hk
  have hIndex := Nat.div_add_mod' (j / 4) k
  have hRem := Nat.div_add_mod j 4
  have hThreshold := thresholdWire_lt (n := n) (i := (j / 4) / k) hRank.le
  have hThresholdNext : thresholdWire n k ((j / 4) / k) ((j / 4) % k + 1) <
      rankWire n k ((j / 4) / k) 0 := thresholdWire_lt hRank
  have hiWire : (j / 4) / k < n + 2 + j := by omega
  have hThresholdWire : thresholdWire n k ((j / 4) / k) ((j / 4) % k) < n + 2 + j := by
    unfold rankWire at hThreshold
    omega
  have hThresholdNextWire : thresholdWire n k ((j / 4) / k) ((j / 4) % k + 1) < n + 2 + j := by
    unfold rankWire at hThresholdNext
    omega
  simp only [rankGates, List.getElem_map, List.getElem_range]
  dsimp only [rankGate]
  split_ifs <;> simp_all [Boolean.signature] <;> omega

private theorem addressGates_valid (n k : ℕ) :
    Program.IsCodeFrom Boolean.signature n (2 + 4 * (n * k)) (addressGates n k) := by
  apply Program.isCodeFrom_of_getElem
  intro j hj
  have hj' : j < n * (k * lfnAddressWidth n) := by simpa [addressGates] using hj
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hj'
  have hc : j / n < k * lfnAddressWidth n := Nat.div_lt_of_lt_mul hj'
  have hr : j / n / lfnAddressWidth n < k := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hc)
  have hi := Nat.mod_lt j hn
  have hIndex := Nat.div_add_mod' j n
  have hPrevious : addressWire n k (j / n) (j % n) < n + (2 + 4 * (n * k)) + j := by
    unfold addressWire addressBank
    split <;> omega
  have hTerm : addressTermWire n k (j / n) (j % n) < n + (2 + 4 * (n * k)) + j := by
    have h := cellIndexLt hi hr
    dsimp only [addressTermWire, rankWire]
    split <;> omega
  simp [addressGates, addressGate, Boolean.signature, hPrevious, hTerm]

private theorem sparseParityCode_gates_valid (n k : ℕ) :
    Program.IsCodeFrom Boolean.signature n 0 (sparseParityCode n k).1 := by
  have hConst : Program.IsCodeFrom Boolean.signature n 0 constantGates := by
    simp [constantGates, Program.IsCodeFrom, Boolean.signature]
  change Program.IsCodeFrom Boolean.signature n 0 ((constantGates ++ rankGates n k) ++ addressGates n k)
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append]
  refine ⟨⟨hConst, rankGates_valid n k⟩, ?_⟩
  simpa only [List.length_append, show constantGates.length = 2 from rfl, rankGates,
    List.length_map, List.length_range, Nat.zero_add] using addressGates_valid n k

private theorem sparseParityCode_gateCount (n k : ℕ) :
    (sparseParityCode n k).1.length = 2 + 4 * (n * k) + n * (k * lfnAddressWidth n) := by
  simp only [sparseParityCode, List.length_append, show constantGates.length = 2 from rfl,
    rankGates, addressGates, List.length_map, List.length_range]

private theorem sparseParityCode_valid (n k : ℕ) :
    (Circuit.ofCode (σ := Boolean.signature) n (k * lfnAddressWidth n + 2 ^ k) (sparseParityCode n k)).isSome := by
  apply Circuit.isSome_ofCode_iff.mpr
  refine ⟨sparseParityCode_gates_valid n k, ?_, ?_⟩
  · simp [sparseParityCode, parityOutputWires, parityTableWord]
  · intro w hw
    rw [sparseParityCode_gateCount]
    simp only [sparseParityCode, parityOutputWires, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨c, hc, rfl⟩ | ⟨b, _, rfl⟩
    · have hc' := List.mem_range.mp hc
      by_cases hn : n = 0
      · simp [addressWire, hn]
      have hWire := cellIndexLt (n := k * lfnAddressWidth n) (k := n) (i := c) (r := n - 1)
        hc' (by omega)
      rw [Nat.mul_comm (k * lfnAddressWidth n) n] at hWire
      simp only [addressWire, hn, ite_false, addressBank]
      omega
    · have h : (if b then n + 1 else n) ≤ n + 1 := by cases b <;> simp
      exact h.trans_lt (by omega)

private def sparseParityRowCircuit (n k : ℕ) : def_circuit n (k * lfnAddressWidth n + 2 ^ k) :=
  (Circuit.ofCode n (k * lfnAddressWidth n + 2 ^ k) (sparseParityCode n k)).get (sparseParityCode_valid n k)

private theorem sparseParityRowCircuit_code (n k : ℕ) :
    (sparseParityRowCircuit n k).code = sparseParityCode n k :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (sparseParityCode_valid n k)).symm

private theorem sparseParityRowCircuit_size (n k : ℕ) :
    (sparseParityRowCircuit n k).size = 2 + 4 * (n * k) + n * (k * lfnAddressWidth n) := by
  rw [← Circuit.length_code_fst, sparseParityRowCircuit_code, sparseParityCode_gateCount]

private theorem computable_addressWidth : ComputableInPolyTime lfnAddressWidth encUnary encUnary :=
  ComputableInPolyTime.unary_clog_const 2

private theorem computable_rankGate (k : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => rankGate q.1 k q.2)
      (encProd encUnary encUnary) (Circuit.encGate Boolean.encOp) := by
  polytime [rankGate, thresholdWire, rankWire]

private theorem computable_addressGate (k : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => addressGate q.1 k q.2)
      (encProd encUnary encUnary) (Circuit.encGate Boolean.encOp) := by
  polytime [addressGate, addressWire, addressTermWire, addressBank, rankWire, lfnAddressWidth]

private theorem computable_sparseParityCode (k : ℕ) :
    ComputableInPolyTime (fun n => sparseParityCode n k) encUnary Boolean.encCode := by
  open ComputableInPolyTime in
  have hRankCount : ComputableInPolyTime (fun n => 4 * (n * k)) encUnary encUnary := by polytime
  have hAddressCount : ComputableInPolyTime (fun n => k * lfnAddressWidth n) encUnary encUnary :=
    unary_mul' (const k) computable_addressWidth
  have hAddressGateCount := unary_mul' id' hAddressCount
  have hRank := mapWithInput (f := fun n j => rankGate n k j) (range.comp hRankCount) (computable_rankGate k)
  have hAddr := mapWithInput (f := fun n j => addressGate n k j) (range.comp hAddressGateCount)
    (computable_addressGate k)
  have hGates := listAppend' (listAppend' (const constantGates) hRank) hAddr
  have hAddressOutputs : ComputableInPolyTime
      (fun n => (List.range (k * lfnAddressWidth n)).map (fun c => addressWire n k c n))
      encUnary (encList encNat) := by
    apply mapWithInput (range.comp hAddressCount)
    polytime [addressWire, addressBank]
  have hTableOutputs : ComputableInPolyTime
      (fun n => (parityTableWord k).map (fun b => if b then n + 1 else n))
      encUnary (encList encNat) := by
    apply mapWithInput (const (parityTableWord k))
    polytime
  exact hGates.prod (listAppend' hAddressOutputs hTableOutputs)

private theorem computable_sparseParityRowCircuit (k : ℕ) :
    ComputableInPolyTime (fun n => (sparseParityRowCircuit n k).code) encUnary Boolean.encCode :=
  (computable_sparseParityCode k).of_enc_eq fun n => congrArg _ (sparseParityRowCircuit_code n k)

private def wireValue {n : ℕ} (row : def_bits n) (k w : ℕ) : Bool :=
  (evalCode Boolean.interpretation false (List.ofFn row) (sparseParityCode n k).1).getD w false

private theorem wireValue_gate {n k j : ℕ} (row : def_bits n) {g : GateCode}
    (hg : (sparseParityCode n k).1[j]? = some g) :
    wireValue row k (n + j) = Boolean.interpretation g.1
      (fun a => g.2[a.val]?.elim false (wireValue row k)) := by
  have hValid : Program.IsCodeFrom Boolean.signature (List.ofFn row).length 0 (sparseParityCode n k).1 := by
    simpa only [List.length_ofFn] using sparseParityCode_gates_valid n k
  unfold wireValue
  simpa only [List.length_ofFn] using getD_evalCode Boolean.interpretation false (List.ofFn row) hValid hg

private theorem wireValue_input {n k : ℕ} (row : def_bits n) (i : Fin n) :
    wireValue row k i.val = row i := by
  rw [wireValue, getD_evalCode_of_lt _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem wireValue_false {n k : ℕ} (row : def_bits n) : wireValue row k n = false := by
  have hGate : (sparseParityCode n k).1[0]? = some (.const false, []) := by
    simp [sparseParityCode, constantGates]
  exact wireValue_gate row hGate

private theorem wireValue_true {n k : ℕ} (row : def_bits n) : wireValue row k (n + 1) = true := by
  have hGate : (sparseParityCode n k).1[1]? = some (.const true, []) := by
    simp [sparseParityCode, constantGates]
  exact wireValue_gate row hGate

private theorem rankGate_lookup {n k j : ℕ} (hj : j < 4 * (n * k)) :
    (sparseParityCode n k).1[2 + j]? = some (rankGate n k j) := by
  change (((constantGates ++ rankGates n k) ++ addressGates n k)[2 + j]?) = _
  rw [List.getElem?_append_left (by
    simp only [List.length_append, show constantGates.length = 2 from rfl, rankGates,
      List.length_map, List.length_range]
    omega)]
  rw [List.getElem?_append_right (by simp [constantGates])]
  simp [constantGates, rankGates, hj]

private theorem rankGate_slot {n k i r s : ℕ} (hr : r < k) (hs : s < 4) :
    rankGate n k (4 * (i * k + r) + s) =
      if s = 0 then (.and, [i, thresholdWire n k i r])
      else if s = 1 then (.or, [rankWire n k i r, thresholdWire n k i (r + 1)])
      else if s = 2 then (.not, [thresholdWire n k i (r + 1)])
      else (.and, [rankWire n k i r, rankWire n k i r + 2]) := by
  have hDiv₄ : (4 * (i * k + r) + s) / 4 = i * k + r := by omega
  have hDiv : (i * k + r) / k = i := by
    rw [Nat.mul_comm i k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  simp only [rankGate, hDiv₄, hDiv, Nat.mul_add_mod_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hs, rankWire]

private theorem wireValue_rank {n k i r : ℕ} (row : def_bits n) (hi : i < n) (hr : r < k) :
    let w := rankWire n k i r
    wireValue row k w = (row ⟨i, hi⟩ && wireValue row k (thresholdWire n k i r)) ∧
    wireValue row k (w + 1) =
      (wireValue row k w || wireValue row k (thresholdWire n k i (r + 1))) ∧
    wireValue row k (w + 3) =
      (wireValue row k w && !wireValue row k (thresholdWire n k i (r + 1))) := by
  let w := rankWire n k i r
  have hIndex := cellIndexLt hi hr
  have atSlot (s : ℕ) (hs : s < 4) := wireValue_gate row
    (rankGate_lookup (n := n) (k := k) (j := 4 * (i * k + r) + s) (by omega))
  have hTake := atSlot 0 (by decide)
  have hNext := atSlot 1 (by decide)
  have hNeg := atSlot 2 (by decide)
  have hMark := atSlot 3 (by decide)
  rw [rankGate_slot (s := 0) hr (by decide)] at hTake
  rw [rankGate_slot (s := 1) hr (by decide)] at hNext
  rw [rankGate_slot (s := 2) hr (by decide)] at hNeg
  rw [rankGate_slot (s := 3) hr (by decide)] at hMark
  change wireValue row k w = _ ∧ wireValue row k (w + 1) = _ ∧ wireValue row k (w + 3) = _
  refine ⟨?_, ?_, ?_⟩
  · simpa [w, rankWire, Nat.add_assoc, Boolean.interpretation, wireValue_input row ⟨i, hi⟩] using hTake
  · simpa [w, rankWire, Nat.add_assoc, Boolean.interpretation] using hNext
  · have hNot : wireValue row k (w + 2) = !wireValue row k (thresholdWire n k i (r + 1)) := by
      simpa [w, rankWire, Nat.add_assoc, Boolean.interpretation] using hNeg
    have hAnd : wireValue row k (w + 3) = (wireValue row k w && wireValue row k (w + 2)) := by
      simpa [w, rankWire, Nat.add_assoc, Boolean.interpretation] using hMark
    rw [hAnd, hNot]

private theorem prefixWeight_succ {n : ℕ} (row : def_bits n) (i : Fin n) :
    lfnPrefixWeight row (i.val + 1) = lfnPrefixWeight row i.val + (row i).toNat := by
  let support := sparseRowSupport row
  have hSplit : (support.filter fun j => j.val < i.val + 1) =
      (support.filter fun j => j.val < i.val) ∪ (support.filter fun j => j = i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, ← and_or_left, Fin.ext_iff]
    exact and_congr_right fun _ => by omega
  have hDisjoint : Disjoint (support.filter fun j => j.val < i.val) (support.filter fun j => j = i) :=
    Finset.disjoint_left.mpr fun j hj hj' => by
      obtain rfl := (Finset.mem_filter.mp hj').2
      exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hj).2
  have hSingle : (support.filter fun j => j = i) = if i ∈ support then {i} else ∅ := by
    ext j
    by_cases h : j = i
    · subst j
      by_cases hi : i ∈ support <;> simp [hi]
    · by_cases hi : i ∈ support <;> simp [h, hi]
  change (support.filter fun j => j.val < i.val + 1).card = _
  rw [hSplit, Finset.card_union_of_disjoint hDisjoint, hSingle]
  cases hi : row i <;> simp [lfnPrefixWeight, support, sparseRowSupport, hi]

private theorem wireValue_threshold {n k : ℕ} (row : def_bits n) (i p : ℕ)
    (hi : i ≤ n) (hp : p ≤ k) :
    wireValue row k (thresholdWire n k i p) = decide (p ≤ lfnPrefixWeight row i) := by
  induction i generalizing p with
  | zero =>
      by_cases h : p = 0
      · simp [thresholdWire, h, wireValue_true]
      · simp [thresholdWire, h, wireValue_false, lfnPrefixWeight]
  | succ i ih =>
      cases p with
      | zero => simp [thresholdWire, wireValue_true]
      | succ r =>
          have hi' : i < n := by omega
          have hr : r < k := by omega
          have hRank := wireValue_rank row hi' hr
          have hPrev := ih r hi'.le hr.le
          have hPrevNext := ih (r + 1) hi'.le hp
          let j : Fin n := ⟨i, hi'⟩
          have hWeight := prefixWeight_succ row j
          change lfnPrefixWeight row (i + 1) = lfnPrefixWeight row i + (row j).toNat at hWeight
          simp only [thresholdWire, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
          rw [hRank.2.1, hRank.1, hPrev, hPrevNext]
          change (row j && decide (r ≤ lfnPrefixWeight row i) ||
            decide (r + 1 ≤ lfnPrefixWeight row i)) = decide (r + 1 ≤ lfnPrefixWeight row (i + 1))
          rw [hWeight]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          cases hBit : row j with
          | false => simp
          | true => simp; omega

private theorem wireValue_mark {n k : ℕ} (row : def_bits n) (i : Fin n) (r : Fin k) :
    wireValue row k (rankWire n k i.val r.val + 3) = lfnRankMark row i r := by
  have hRank := wireValue_rank row i.isLt r.isLt
  rw [hRank.2.2, hRank.1, wireValue_threshold row i.val r.val i.isLt.le r.isLt.le,
    wireValue_threshold row i.val (r.val + 1) i.isLt.le r.isLt]
  have hRankEq : ((r : ℕ) ≤ lfnPrefixWeight row i ∧ lfnPrefixWeight row i ≤ (r : ℕ)) ↔
      lfnPrefixWeight row i = r.val := by omega
  apply Bool.eq_iff_iff.mpr
  simp [lfnRankMark, Bool.and_eq_true, and_assoc, hRankEq]

private theorem addressGate_lookup {n k c i : ℕ} (hc : c < k * lfnAddressWidth n) (hi : i < n) :
    (sparseParityCode n k).1[2 + 4 * (n * k) + (c * n + i)]? =
      some (.or, [addressWire n k c i, addressTermWire n k c i]) := by
  have hBound := cellIndexLt hc hi
  rw [Nat.mul_comm (k * lfnAddressWidth n) n] at hBound
  have hDiv : (c * n + i) / n = c := by
    rw [Nat.mul_comm c n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
  have hLen : (constantGates ++ rankGates n k).length = 2 + 4 * (n * k) := by
    simp only [List.length_append, show constantGates.length = 2 from rfl, rankGates,
      List.length_map, List.length_range]
  change (((constantGates ++ rankGates n k) ++ addressGates n k)[2 + 4 * (n * k) + (c * n + i)]?) = _
  rw [List.getElem?_append_right (by rw [hLen]; omega), hLen, Nat.add_sub_cancel_left]
  simp [addressGates, addressGate, hBound, hDiv, Nat.mul_add_mod_of_lt hi]

private theorem address_testBit {n : ℕ} (i : Fin n) (b : Fin (lfnAddressWidth n)) :
    lfnEncodeAddress i b = i.val.testBit (lfnAddressWidth n - 1 - b.val) := by
  simp only [lfnEncodeAddress, BitString.equivFin_symm_apply, Fin.rev]
  congr 1
  omega

private theorem wireValue_addressTerm {n k : ℕ} (row : def_bits n) (r : Fin k)
    (b : Fin (lfnAddressWidth n)) (i : Fin n) :
    wireValue row k (addressTermWire n k (r.val * lfnAddressWidth n + b.val) i.val) =
      (lfnEncodeAddress i b && lfnRankMark row i r) := by
  have hDiv : (r.val * lfnAddressWidth n + b.val) / lfnAddressWidth n = r.val := by
    rw [Nat.mul_comm r.val, Nat.mul_add_div (Nat.zero_lt_of_lt b.isLt), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  simp only [addressTermWire, Nat.mul_add_mod_of_lt b.isLt, hDiv, ← address_testBit i b]
  cases lfnEncodeAddress i b <;> simp [wireValue_false, wireValue_mark]

private theorem wireValue_address {n k : ℕ} (row : def_bits n) (r : Fin k) (b : Fin (lfnAddressWidth n))
    (i : ℕ) (hi : i ≤ n) :
    wireValue row k (addressWire n k (r.val * lfnAddressWidth n + b.val) i) =
      decide (∃ j : Fin n, j.val < i ∧ lfnEncodeAddress j b = true ∧ lfnRankMark row j r = true) := by
  let c := r.val * lfnAddressWidth n + b.val
  have hc : c < k * lfnAddressWidth n := cellIndexLt r.isLt b.isLt
  induction i with
  | zero => simp [addressWire, wireValue_false]
  | succ i ih =>
      have hi' : i < n := by omega
      let j : Fin n := ⟨i, hi'⟩
      have hGate := wireValue_gate row (addressGate_lookup hc hi')
      have hStep : wireValue row k (addressWire n k c (i + 1)) =
          (wireValue row k (addressWire n k c i) || wireValue row k (addressTermWire n k c i)) := by
        simpa [addressWire, addressBank, Boolean.interpretation, Nat.add_assoc] using hGate
      change wireValue row k (addressWire n k c (i + 1)) = _
      rw [hStep, ih hi'.le]
      change (decide (∃ z : Fin n, z.val < i ∧ lfnEncodeAddress z b = true ∧ lfnRankMark row z r = true) ||
        wireValue row k (addressTermWire n k (r.val * lfnAddressWidth n + b.val) j.val)) = _
      rw [wireValue_addressTerm row r b j]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨z, hz, hb, hr⟩ | ⟨hb, hr⟩)
        · exact ⟨z, by omega, hb, hr⟩
        · exact ⟨j, by simp [j], hb, hr⟩
      · rintro ⟨z, hz, hb, hr⟩
        by_cases h : z.val < i
        · exact Or.inl ⟨z, h, hb, hr⟩
        · have hEq : z = j := Fin.ext (by change z.val = i; omega)
          exact Or.inr ⟨hEq ▸ hb, hEq ▸ hr⟩

private theorem sparseParityRowCircuit_wire {n k : ℕ} (row : def_bits n)
    (j : Fin (k * lfnAddressWidth n + 2 ^ k)) :
    evalCircuit (sparseParityRowCircuit n k) row j = wireValue row k ((parityOutputWires n k).getD j.val 0) := by
  let C := sparseParityRowCircuit n k
  have hOutput : (C.code.2).getD j.val 0 = (C.outputs j).toNat := by
    change (List.ofFn fun i => (C.outputs i).toNat).getD j.val 0 = _
    have hIndex : j.val < (List.ofFn fun i => (C.outputs i).toNat).length := by
      simpa only [List.length_ofFn] using j.isLt
    rw [List.getD_eq_getElem _ _ hIndex]
    simp
  change C.eval Boolean.interpretation row j = _
  rw [Circuit.eval_eq_getD C Boolean.interpretation false, ← hOutput, sparseParityRowCircuit_code]
  rfl

private theorem wireValue_sortedAddress {n k : ℕ} (row : SparseRow n k) (r : Fin k)
    (b : Fin (lfnAddressWidth n)) :
    wireValue row.val k (addressWire n k (r.val * lfnAddressWidth n + b.val) n) =
      lfnEncodeAddress ((sparseRowSupport row.val).orderEmbOfFin row.property r) b := by
  let j := (sparseRowSupport row.val).orderEmbOfFin row.property r
  have hSorted : (sparseRowSupport row.val).sort[r.val]? = some j := by
    rw [List.getElem?_eq_some_iff]
    exact ⟨by simpa only [Finset.length_sort, row.property] using r.isLt,
      (Finset.orderEmbOfFin_apply _ row.property r).symm⟩
  have hPick (i : Fin n) : lfnRankMark row.val i r = true ↔ i = j := by
    rw [lfnRankMark_iff_getElem?, hSorted, Option.some_inj]
    exact eq_comm
  rw [wireValue_address row.val r b n le_rfl]
  apply Bool.eq_iff_iff.mpr
  simp [hPick, j]

private theorem sparseParityRowCircuit_eval {n k : ℕ} (row : SparseRow n k) :
    evalCircuit (sparseParityRowCircuit n k) row.val =
      bitsAppend (BitString.blocksEquiv.symm fun r =>
        lfnEncodeAddress ((sparseRowSupport row.val).orderEmbOfFin row.property r)) (lfnParityTable k) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
      obtain ⟨⟨r, b⟩, rfl⟩ := finProdFinEquiv.surjective j
      let c := r.val * lfnAddressWidth n + b.val
      have hc : c < k * lfnAddressWidth n := cellIndexLt r.isLt b.isLt
      have hOutput : (parityOutputWires n k).getD c 0 = addressWire n k c n := by
        rw [parityOutputWires, List.getD_append _ _ _ _ (by simpa using hc)]
        simp [List.getD_eq_getElem?_getD, hc]
      have hIndex : (Fin.castAdd (2 ^ k) (finProdFinEquiv (r, b))).val = c := by
        change b.val + lfnAddressWidth n * r.val = r.val * lfnAddressWidth n + b.val
        ac_rfl
      rw [sparseParityRowCircuit_wire]
      rw [hIndex, hOutput, wireValue_sortedAddress]
      simp [bitsAppend, BitString.blocksEquiv_symm_apply]
  | right j =>
      have hOutput : (parityOutputWires n k).getD (k * lfnAddressWidth n + j.val) 0 =
          if lfnParityTable k j then n + 1 else n := by
        rw [parityOutputWires, List.getD_append_right _ _ _ _ (by simp)]
        simp [parityTableWord, List.getD_eq_getElem?_getD, j.isLt]
      rw [sparseParityRowCircuit_wire]
      change wireValue row.val k ((parityOutputWires n k).getD (k * lfnAddressWidth n + j.val) 0) = _
      rw [hOutput]
      cases h : lfnParityTable k j <;> simp [bitsAppend, h, wireValue_false, wireValue_true]

/-- Encode each row by its sorted support followed by the fixed parity table. -/
private def sparseParityDescriptionCircuit (n m k : ℕ) : def_circuit (m * n) (localDescLength n m k) :=
  (sparseParityRowCircuit n k).replicate m

private theorem sparseParityDescriptionCircuit_eval {n m k : ℕ} (A : SparseMat n m k) :
    evalCircuit (sparseParityDescriptionCircuit n m k) (sparseMatEncode A) = sparseDescription A := by
  apply BitString.blocksEquiv.injective
  funext j i
  change evalCircuit ((sparseParityRowCircuit n k).replicate m) (sparseMatEncode A)
    (finProdFinEquiv (j, i)) = BitString.block (sparseDescription A) j i
  have hRep : evalCircuit ((sparseParityRowCircuit n k).replicate m) (sparseMatEncode A)
      (finProdFinEquiv (j, i)) = evalCircuit (sparseParityRowCircuit n k) (BitString.block (sparseMatEncode A) j) i :=
    Circuit.eval_replicate_apply (sparseParityRowCircuit n k) m Boolean.interpretation (sparseMatEncode A) j i
  have hRow : BitString.block (sparseMatEncode A) j = (A j).val :=
    congrFun (BitString.block_blocksEquiv_symm fun j => (A j).val) j
  let blocks : Fin m → def_bits (k * lfnAddressWidth n + 2 ^ k) := fun j =>
    bitsAppend (BitString.blocksEquiv.symm fun r =>
      lfnEncodeAddress ((sparseRowSupport (A j).val).orderEmbOfFin (A j).property r)) (lfnParityTable k)
  have hBlock : blocks j i = BitString.block (sparseDescription A) j i :=
    (congrFun (congrFun (BitString.block_blocksEquiv_symm blocks) j) i).symm
  refine hRep.trans ?_
  rw [hRow, sparseParityRowCircuit_eval]
  exact hBlock

private theorem sparseParityDescriptionCircuit_size {n m k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ov_sp (sparseParityDescriptionCircuit n m k) ≤ sparsePostBound n m k := by
  let L := lfnAddressWidth n
  let desc := sparseParityDescriptionCircuit n m k
  have hG : (sparsePostCircuit desc).size = m * (2 + 4 * (n * k) + n * (k * L)) := by
    calc
      _ = desc.size := by simp only [sparsePostCircuit, Circuit.size_parallel, Circuit.size_wiring, Nat.add_zero]
      _ = _ := by
        change ((sparseParityRowCircuit n k).replicate m).size = _
        rw [Circuit.replicate, Circuit.size_parallelFamily]
        simp [sparseParityRowCircuit_size, L]
  refine (circuitSize_le_of_gateCount _ hG.le).trans ?_
  change m * n + m + 2 * (m * (k * L + 2 ^ k) + m) +
      3 * (m * (2 + 4 * (n * k) + n * (k * L))) ≤ 64 * m * (n * k * (L + 1) + 2 ^ k)
  have hN : n ≤ n * k := Nat.le_mul_of_pos_right _ hk
  have hL : k * L ≤ n * k * L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hn)
  have hTable : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  calc
    _ = m * (n + 9 + 12 * (n * k) + 3 * (n * k * L) + 2 * (k * L) + 2 * 2 ^ k) := by ring
    _ ≤ m * (64 * (n * k * (L + 1) + 2 ^ k)) := by
      apply Nat.mul_le_mul_left
      rw [show n * k * (L + 1) = n * k * L + n * k by ring]
      simp only [Nat.mul_add]
      omega
    _ = _ := by ring

private theorem computable_sparseParityDescriptionCircuit (k : ℕ) {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun n => (sparseParityDescriptionCircuit n (m n) k).code) encUnary Boolean.encCode :=
  Circuit.computableInPolyTime_code_replicate ComputableInPolyTime.unary_to_binary hm
    (computable_sparseParityRowCircuit k)

/-- The sparse description processor has one polynomial-time constructor
and the same circuit size bound as the finite reencoding. -/
theorem uniformSparseParityDescription (k : ℕ) {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ∃ D : ∀ n, def_circuit (m n * n) (localDescLength n (m n) k),
      ComputableInPolyTime (fun n => (D n).code) encUnary Boolean.encCode ∧
      (∀ n (A : SparseMat n (m n) k), evalCircuit (D n) (sparseMatEncode A) = sparseDescription A) ∧
      ∀ n, 0 < n → 0 < k → ov_sp (D n) ≤ sparsePostBound n (m n) k :=
  ⟨fun n => sparseParityDescriptionCircuit n (m n) k, computable_sparseParityDescriptionCircuit k hm,
    fun _ A => sparseParityDescriptionCircuit_eval A, fun _ hn hk => sparseParityDescriptionCircuit_size hn hk⟩

end Obfuscation.Theorem

end
