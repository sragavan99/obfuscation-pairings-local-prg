module

public import Obfuscation.Lib.FE1.TerminalLiveForest
public import Obfuscation.Lib.FE1.PublicWorkWidthRates
import Obfuscation.Lib.Bilinear.PartitionProgram
import Obfuscation.Lib.FE1.SelectorOrderLaw
import Obfuscation.Lib.FE1.SelectorDigitsLaw
import Obfuscation.Lib.Bilinear.Floors
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

/-!
Outside Lean: cslib-frontier's `length_encList_le_mul`,
`ComputableInPolyTime.polyBounded_length`, and `Nat.clog_le_of_le_pow`;
Mathlib's natural ceilings, divisibility and finite list indexing.
Checks polynomial length bounds for the live address, partition round and
basis recipe tables shared by the terminal coefficient and layout machines.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

variable {C : Configuration} {I : Instance}

def terminalAdviceListCost {R : Type*} [Semiring R] (count item : R) : R := count * (2 * item + 1)

def terminalAdvicePairCost {R : Type*} [Semiring R] (left right : R) : R := 2 * left + 1 + right

theorem terminalAdviceList_length_le {A : Type} (enc : A ↪ List Bool) {xs : List A} {n b : ℕ}
    (hlen : xs.length ≤ n) (hItem : ∀ x ∈ xs, (enc x).length ≤ b) :
    (encList enc xs).length ≤ terminalAdviceListCost n b :=
  length_encList_le_mul enc hlen hItem

theorem terminalAdvicePair_length_le {A B : Type} (encA : A ↪ List Bool) (encB : B ↪ List Bool)
    {a : A} {b : B} {m n : ℕ} (left : (encA a).length ≤ m) (right : (encB b).length ≤ n) :
    (encProd encA encB (a, b)).length ≤ terminalAdvicePairCost m n := by
  rw [length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 left) 1) right

theorem terminalAdviceUnary_length_le {a b : ℕ} (h : a ≤ b) : (encUnary a).length ≤ b := by
  simpa only [encUnary_apply, List.length_replicate] using h

def terminalWireTableCost {R : Type*} [Semiring R] (b : R) : R :=
  terminalAdviceListCost b (terminalAdviceListCost b (terminalAdviceListCost b
    (terminalAdviceListCost (b + 1) b)))

/-- Bound every port by the common wired input width and each table dimension by public bounds. -/
theorem terminalRootWireTable_length_le {b : ℕ} (hUnit : publicWorkUnit C I ≤ b)
    (hM : C.matrixSide I ≤ b) (hW : C.terminalWiringInputWidth I ≤ b) :
    (TerminalAddressWiresEncoding (terminalRootWireTable C I)).length ≤ terminalWireTableCost b := by
  have hn := (publicWork_nativeLength_le_matrixSide C I).trans hM
  have hBits : SPRG.addressWidth (C.nativeLength I) ≤ b + 1 := by
    unfold SPRG.addressWidth
    exact (Nat.clog_le_of_le_pow Nat.lt_two_pow_self).trans (Nat.le_succ_of_le hn)
  have hLevels : C.levels ≤ b := (le_publicWorkUnit (by simp [publicWorkUnits])).trans hUnit
  have hRoots : rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
      (C.formulaBound I) C.generator.arity ≤ b := (le_publicWorkUnit (by simp [publicWorkUnits])).trans hUnit
  unfold terminalWireTableCost terminalRootWireTable TerminalAddressWiresEncoding TerminalAddressTableEncoding
  apply terminalAdviceList_length_le _ (by simpa only [List.length_ofFn] using hRoots)
  intro root hRoot
  obtain ⟨root, rfl⟩ := List.mem_ofFn.mp hRoot
  apply terminalAdviceList_length_le _ (by simpa only [List.length_ofFn] using hLevels)
  intro round hRound
  obtain ⟨round, rfl⟩ := List.mem_ofFn.mp hRound
  apply terminalAdviceList_length_le _ (by simpa only [List.length_ofFn] using hM)
  intro row hRow
  obtain ⟨row, rfl⟩ := List.mem_ofFn.mp hRow
  apply terminalAdviceList_length_le _ (by simpa only [List.length_ofFn] using hBits)
  intro port hPort
  obtain ⟨bit, rfl⟩ := List.mem_ofFn.mp hPort
  exact terminalAdviceUnary_length_le ((terminalRootAddressWire C I root round row bit).isLt.le.trans hW)

private theorem terminalBucketWidth_le {k M : ℕ} (s : Schedule k) (hM : 0 < M) (hA : s.Admissible)
    (v : Fin k) : s.B M v ≤ M := by
  obtain ⟨j, hj⟩ := v
  induction j with
  | zero => exact s.B_first_le M hM hA hj
  | succ j ih =>
    let step : Step k := ⟨j, by omega⟩
    have hs := Nat.le_of_dvd (s.B_pos M step.round) (s.B_dvd_of_admissible M hM hA step)
    exact hs.trans (ih (by omega))

def terminalRecipeTableCost {R : Type*} [Semiring R] (b : R) : R :=
  terminalAdviceListCost b (terminalAdvicePairCost b b)

theorem terminalRecipeRoundTable_length_le {k M b : ℕ} (s : Schedule k) (hM : 0 < M)
    (hA : s.Admissible) (hSteps : k ≤ b) (hRows : M ≤ b) :
    (encList (encProd encUnary encUnary) (terminalRecipeRoundTable (M := M) s)).length ≤ terminalRecipeTableCost b := by
  unfold terminalRecipeTableCost terminalRecipeRoundTable
  apply terminalAdviceList_length_le _ (by simpa only [List.length_ofFn] using hSteps)
  intro p hp
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
  apply terminalAdvicePair_length_le encUnary encUnary
  · exact terminalAdviceUnary_length_le ((terminalBucketWidth_le s hM hA v).trans hRows)
  · apply terminalAdviceUnary_length_le
    split
    · exact (s.r_le hM hA _).trans hRows
    · exact Nat.zero_le _

def terminalRoundPartitionCost {R : Type*} [Semiring R] (c d : ℕ) (b : R) : R :=
  (c : R) * (3 * b + 2) ^ d

def terminalRoundOptionCost {R : Type*} [Semiring R] (c d : ℕ) (b : R) : R :=
  let part := terminalRoundPartitionCost c d b
  let invocations := 4 * (13 * b) * (4 * b)
  1 + terminalAdvicePairCost (terminalAdvicePairCost b (terminalAdvicePairCost b part))
    (terminalAdvicePairCost b (terminalAdvicePairCost part (terminalAdvicePairCost invocations b)))

def terminalRoundTableCost {R : Type*} [Semiring R] (c d : ℕ) (b : R) : R :=
  terminalAdviceListCost b (terminalRoundOptionCost c d b)

theorem terminalRoundTable_length_le {c d : ℕ}
    (hPart : ∀ (p : ℕ × ℕ), (partitionOutputEncoding (partitionProgram p)).length ≤
      c * ((encProd encUnary encUnary p).length + 1) ^ d)
    {k M m ell₁ ell₂ n b : ℕ} (s : Schedule k) (hM : 0 < M) (hA : s.Admissible)
    (hSteps : k ≤ b) (hRows : M ≤ b) (hNative : m ≤ b) (hBits : n ≤ b)
    (hPayload : payloadLength ell₁ ell₂ ≤ 13 * b) :
    (TerminalRoundTableEncoding (terminalRoundTable (M := M) (m := m) s ell₁ ell₂ n)).length ≤
      terminalRoundTableCost c d b := by
  unfold terminalRoundTableCost TerminalRoundTableEncoding terminalRoundTable
  apply terminalAdviceList_length_le _ (by simpa only [List.length_ofFn] using hSteps)
  intro value hValue
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hValue
  split
  · rename_i hv
    let step : Step k := ⟨v.val, hv⟩
    let B := s.B M step.round
    let r := s.r M step
    have hB : B ≤ b := (terminalBucketWidth_le s hM hA step.round).trans hRows
    have hNext : s.B M step.next ≤ b := (terminalBucketWidth_le s hM hA step.next).trans hRows
    have hr : r ≤ b := (s.r_le hM hA step).trans hRows
    have hrPos : 0 < r := s.r_pos M step
    have hCode := terminalAdvicePair_length_le encUnary encUnary
      (terminalAdviceUnary_length_le hB) (terminalAdviceUnary_length_le hr)
    have hPartition : (partitionOutputEncoding (partitionDescription (roundPartition (M := M) s step))).length ≤
        terminalRoundPartitionCost c d b := by
      change (partitionOutputEncoding (partitionDescription (partition B r))).length ≤ _
      rw [← partitionProgram_eq]
      refine (hPart (B, r)).trans ?_
      unfold terminalRoundPartitionCost
      simp only [Nat.cast_id]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        unfold terminalAdvicePairCost at hCode
        omega) d)
    have hMatching : matchingCount s step M ≤ terminalRoundPartitionCost c d b := by
      have hOrder := selectorNodeMatchingOrder_length M s step
      simp only [selectorNodeMatchingOrder, List.length_map, List.length_attach] at hOrder
      have hList := length_le_length_encList (encList (encProd encNat encNat))
        (partitionDescription (roundPartition (M := M) s step)).2
      have hListLength : (partitionDescription (roundPartition (M := M) s step)).2.length =
          matchingCount s step M := by
        simpa only [partitionDescription, List.length_map] using hOrder
      rw [← hListLength]
      refine hList.trans (le_trans ?_ hPartition)
      rw [partitionOutputEncoding, length_encProd]
      exact Nat.le_add_left _ _
    have hInv : weightedInvocations ell₁ ell₂ r ≤ 4 * (13 * b) * (4 * b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hPayload) ((digitBase_bounds hrPos).2.2.trans (Nat.mul_le_mul_left _ hr))
    simp only [encSilentOption_some, List.length_cons, terminalRoundOptionCost]
    rw [Nat.add_comm 1]
    apply Nat.add_le_add_right
    unfold TerminalChildParametersEncoding terminalChildParameters
    apply terminalAdvicePair_length_le
    · exact terminalAdvicePair_length_le _ _ (terminalAdviceUnary_length_le hB)
        (terminalAdvicePair_length_le _ _ (terminalAdviceUnary_length_le hNext) hPartition)
    · exact terminalAdvicePair_length_le _ _ (terminalAdviceUnary_length_le hNative)
        (terminalAdvicePair_length_le _ _ (terminalAdviceUnary_length_le hMatching)
          (terminalAdvicePair_length_le _ _ (terminalAdviceUnary_length_le hInv) (terminalAdviceUnary_length_le hBits)))
  · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]

end Obfuscation.FE1

end
