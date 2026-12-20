module

public import Obfuscation.Lib.FE1.SelectorPointerCircuit
import Obfuscation.Lib.FE1.OrderQuadCodec

/-!
Checks the correspondence of live weighted pointer circuits with the native encodings.
Outside Lean: Mathlib's `ZMod.val_natCast_of_lt` and `ZMod.val_lt` and Lean's option and decidable branch laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling

variable {α : Type} {n : ℕ} {src : α → def_bits n}
variable {C : Configuration} {I : Instance} {o : ℕ}

namespace OrderHonestState

private theorem scalarEquiv_preservesValue {F : def_pairing} {κ : ℕ} {d : F.Desc κ}
    (a : (EncodedGroup.ofDescription F κ d).Scalar) : (EncodedGroup.scalarEquiv F κ d a).val = a.val := by
  rw [← EncodedGroup.scalarEquiv_valCast]
  apply ZMod.val_natCast_of_lt
  change a.val < F.order κ d
  have hOrder := EncodedGroup.ofDescription_order F κ d
  rw [← hOrder]
  let : NeZero (EncodedGroup.ofDescription F κ d).order := ⟨by
    rw [hOrder]
    exact Nat.ne_of_gt ((by decide : 0 < 2).trans_le ((F.orderFloor_ge_two κ).trans (F.orderFloor_le κ d)))⟩
  exact a.val_lt

private theorem nativeWeightOnTape {S : SetupPlan C I o} (H : OrderHonestState S)
    (nodeId invocation item bit : ℕ) (grid : Bool) (old : Fin C.levels) (node : SelectionInstructions)
    (pick : H.encryption.selectorAt nodeId = some (old, node)) (live : old.val + 1 < C.levels) :
    let next := (⟨old.val + 1, live⟩ : Fin C.levels)
    let words := node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape
    H.encryption.weight nodeId invocation item bit grid =
      SelectorPointerCircuit.weightOnTape node words (S.groups next) invocation item bit grid := by
  let F := C.pairing
  let κ := C.groupIndex I
  let next : Fin C.levels := ⟨old.val + 1, live⟩
  let words := node.selectorDrawWords F κ (C.scalarTapeWidth I) H.encryption.tape
  unfold EncryptionState.weight SelectorPointerCircuit.weightOnTape
  simp only [pick, bind, Option.bind_some, pure, dite_eq_left live]
  have hg := H.encodedGroup_eq next
  by_cases hi : invocation < selectorInvocationCount (F.elementLength .one κ) (F.elementLength .two κ) node.matchingCap
  · let slot := (selectorInvocationEquiv F κ node.matchingCap).symm ⟨invocation, hi⟩
    dsimp only [F, κ] at hi
    simp only [dite_eq_left hi]
    cases grid
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hItem : item < node.matchings
      · simp only [dite_eq_left hItem, Option.getD_some]
        let read (group : EncodedGroup F κ) := (words.encodedMatchingWeight group slot ⟨item, hItem⟩).val.testBit bit
        change read (H.encryption.pk.quad next).group = _
        rw [hg]
        have h := words.encodedColumn_toCoins (old := S.groups next) (next := S.groups next)
          slot.2.1 ⟨item, hItem⟩ slot.1.2 slot.2.2.2
        change (words.encodedColumn (EncodedGroup.ofDescription F κ (S.groups next)) slot.2.1 ⟨item, hItem⟩
          slot.1.2 slot.2.2.2).val.testBit bit = _
        rw [← h, scalarEquiv_preservesValue]
      · simp only [dite_eq_right hItem, Option.getD_none]
    · simp only [ite_true]
      by_cases hItem : item < node.grids
      · simp only [dite_eq_left hItem, Option.getD_some]
        let read (group : EncodedGroup F κ) := (words.encodedGridWeight group slot ⟨item, hItem⟩).val.testBit bit
        change read (H.encryption.pk.quad next).group = _
        rw [hg]
        have h := words.encodedMatrix_toCoins (old := S.groups next) (next := S.groups next)
          slot.2.1 ⟨item, hItem⟩ slot.1.1 slot.2.2.1 slot.2.2.2
        change (words.encodedMatrix (EncodedGroup.ofDescription F κ (S.groups next)) slot.2.1 ⟨item, hItem⟩
          slot.1.1 slot.2.2.1 slot.2.2.2).val.testBit bit = _
        rw [← h, scalarEquiv_preservesValue]
      · simp only [dite_eq_right hItem, Option.getD_none]
  · dsimp only [F, κ] at hi
    simp only [dite_eq_right hi, Option.getD_none]

variable (plans : α → SetupPlan C I o) (states : (x : α) → OrderHonestState (plans x))
variable (groups : Fin C.levels → QuadProcessor C.pairing (C.groupIndex I) src)
variable (lookup : ℕ → Option (Fin C.levels × SelectionInstructions))
variable (tape : List Bool)

include plans states groups lookup tape in
/-- Every native weight has a bounded calculation once the public lookup and fair words are fixed. -/
theorem nativeWeight_computes
    (hGroups : ∀ x t, (groups t).desc x = (plans x).groups t)
    (hLookup : ∀ x node, (states x).encryption.selectorAt node = lookup node)
    (hTape : ∀ x, (states x).encryption.tape = tape)
    (nodeId invocation item bit : ℕ) (grid : Bool) :
    QuadComputes src (fun x (_ : Fin 1) => (states x).encryption.weight nodeId invocation item bit grid)
      (SelectorPointerCircuit.weightCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I)) := by
  cases pick : lookup nodeId with
  | none =>
    exact (QuadComputes.zero.budget (Nat.zero_le _)).eq_output fun x => by
      simp only [EncryptionState.weight, hLookup, pick, bind, Option.bind_none, Option.getD_none]
  | some entry =>
    obtain ⟨old, node⟩ := entry
    by_cases hNext : old.val + 1 < C.levels
    · let next : Fin C.levels := ⟨old.val + 1, hNext⟩
      let words := node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) tape
      exact (SelectorPointerCircuit.weightOnTape_computes (groups next) node words invocation item bit grid).eq_output
        fun x => by
          have h := (states x).nativeWeightOnTape nodeId invocation item bit grid old node
            ((hLookup x nodeId).trans pick) hNext
          change (states x).encryption.weight nodeId invocation item bit grid = _ at h
          change (fun _ : Fin 1 => SelectorPointerCircuit.weightOnTape node words ((groups next).desc x) invocation item bit grid) = _
          rw [hGroups x next]
          exact funext fun _ => (h.trans (by rw [hTape x])).symm
    · exact (QuadComputes.zero.budget (Nat.zero_le _)).eq_output fun x => by
        simp only [EncryptionState.weight, hLookup, pick, bind, Option.bind_some, dite_eq_right hNext, Option.getD_none]

include plans states groups lookup tape in
/-- Each native pointer is either a fixed seed bit or a live-field weighted pointer. -/
theorem nativePointer_computes
    (hGroups : ∀ x t, (groups t).desc x = (plans x).groups t)
    (hLookup : ∀ x node, (states x).encryption.selectorAt node = lookup node)
    (hTape : ∀ x, (states x).encryption.tape = tape)
    (seeds : SeedColumns (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I))
    (hSeeds : ∀ x, (states x).encryption.seeds = seeds) (p : BitPointer) :
    QuadComputes src (fun x (_ : Fin 1) => (states x).encryption.readPointer p)
      (1 + SelectorPointerCircuit.weightCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I)) := by
  cases p with
  | seed share typ col addr positive =>
    let b : Bool :=
      if hs : share < C.shares I then
        if ht : typ < C.matrixTypes I then
          if hc : col < C.matrixSide I then
            if hb : addr < C.nativeLength I then seeds ⟨share, hs⟩ ⟨typ, ht⟩ ⟨col, hc⟩ ⟨addr, hb⟩ == positive
            else false
          else false
        else false
      else false
    exact ((QuadComputes.const (fun _ : Fin 1 => b)).budget (Nat.le_add_right _ _)).eq_output fun x => by
      simp only [EncryptionState.readPointer, hSeeds, b]
  | gridWeight node invocation item bit =>
    exact (nativeWeight_computes plans states groups lookup tape hGroups hLookup hTape node invocation item bit true).budget
      (Nat.le_add_left _ _)
  | matchingWeight node invocation item bit =>
    exact (nativeWeight_computes plans states groups lookup tape hGroups hLookup hTape node invocation item bit false).budget
      (Nat.le_add_left _ _)

end OrderHonestState

end Obfuscation.FE1

end
