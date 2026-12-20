module

public import Obfuscation.Lib.FE1.PublicWorkRegisters
public import Obfuscation.Lib.FE1.SelectorPointerWires
import Obfuscation.Lib.FE1.PublicWorkInstructionParser
import Mathlib.Data.Nat.Bitwise

/-!
Outside Lean: Lean's list lookup, finite casts and append laws, and
Mathlib's `Nat.testBit_eq_false_of_lt` and `ZMod.val_lt`.
Checks the early weight passes, preserving each register location across
later selector blocks and reading the same weights as native encryption.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib SelectorNetwork

variable {C : Configuration} {I : Instance}

/-- One public selector and the two groups used in its weight computation. -/
structure WeightLocation (C : Configuration) where
  level : Fin C.levels
  nextFits : level.val + 1 < C.levels
  selector : SelectionInstructions

abbrev WeightLocation.next (L : WeightLocation C) : Fin C.levels :=
  ⟨L.level.val + 1, L.nextFits⟩

def weightLocations (pk : PublicKey C I) : List (WeightLocation C) :=
  (List.finRange C.levels).flatMap fun t =>
    if h : t.val + 1 < C.levels then
      ((pk.instructions.levels t).selectors).map (WeightLocation.mk t h)
    else []

private theorem weightLocation_mem (pk : PublicKey C I) (t : Fin C.levels) (S : SelectionInstructions)
    (ht : t.val + 1 < C.levels) (hS : S ∈ (pk.instructions.levels t).selectors) :
    (⟨t, ht, S⟩ : WeightLocation C) ∈ weightLocations pk := by
  apply List.mem_flatMap.mpr
  refine ⟨t, by simp, ?_⟩
  simp only [dite_eq_left ht]
  exact List.mem_map_of_mem hS

namespace WeightLocation

abbrev scalarWidth (C : Configuration) (I : Instance) := C.pairing.scalarLength (C.groupIndex I)

abbrev advance (I : Instance) (L : WeightLocation C) (n : ℕ) : ℕ :=
  WeightsWidth L.selector C.pairing (C.groupIndex I) n (scalarWidth C I)

theorem le_advance (I : Instance) (L : WeightLocation C) (n : ℕ) : n ≤ L.advance I n :=
  (Network.le_batchWidth ..).trans ((Network.le_batchWidth ..).trans (Network.le_batchWidth ..))

def jobs (L : WeightLocation C) (P : Primitives) (pk : PublicKey C I)
    {input n : ℕ} (N : Network input n) (tape : ℕ → Fin n) :
    Network input (L.advance I n) :=
  weightsNetwork L.selector (P.weights (pk.quad L.level).group (pk.quad L.next).group
      (C.scalarTapeWidth I)) N tape

theorem preserves (L : WeightLocation C) (P : Primitives) (pk : PublicKey C I)
    {input n : ℕ} (N : Network input n) (tape : ℕ → Fin n) : N.Preserves (L.jobs P pk N tape) := by
  refine ⟨L.le_advance I n, fun x i => ?_⟩
  change (L.jobs P pk N tape).registers x (weightsInputWire L.selector i) = _
  exact weightsNetwork_registers_input L.selector _ N tape x i

def gridWire (L : WeightLocation C) (I : Instance) {n : ℕ}
    (invocation : InvocationIndex C.pairing (C.groupIndex I) L.selector)
    (g : Fin L.selector.grids) (b : Fin (scalarWidth C I)) :
    Fin (L.advance I n) :=
  gridWeightWire L.selector invocation g b

def matchingWire (L : WeightLocation C) (I : Instance) {n : ℕ}
    (invocation : InvocationIndex C.pairing (C.groupIndex I) L.selector)
    (m : Fin L.selector.matchings) (b : Fin (scalarWidth C I)) :
    Fin (L.advance I n) :=
  matchingWeightWire L.selector invocation m b

end WeightLocation

def weightsEnd (I : Instance) : List (WeightLocation C) → ℕ → ℕ
  | [], n => n
  | L :: tail, n => weightsEnd I tail (L.advance I n)

theorem le_weightsEnd (xs : List (WeightLocation C)) (n : ℕ) : n ≤ weightsEnd I xs n := by
  induction xs generalizing n with
  | nil => exact le_rfl
  | cons L tail ih => exact (L.le_advance I n).trans (ih _)

def weightStart (I : Instance) : (xs : List (WeightLocation C)) → ℕ → Fin xs.length → ℕ
  | [], _, i => Fin.elim0 i
  | L :: tail, n, i => Fin.cases n (weightStart I tail (L.advance I n)) i

theorem weightStart_end_le (xs : List (WeightLocation C)) (n : ℕ) (i : Fin xs.length) :
    (xs.get i).advance I (weightStart I xs n i) ≤ weightsEnd I xs n := by
  induction xs generalizing n with
  | nil => exact Fin.elim0 i
  | cons L tail ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_weightsEnd tail (L.advance I n)
    · exact ih (L.advance I n) j

def weightNetwork (P : Primitives) (pk : PublicKey C I) {input : ℕ} :
    (xs : List (WeightLocation C)) → {n : ℕ} → Network input n → (ℕ → Fin n) →
        Network input (weightsEnd I xs n)
  | [], _, N, _ => N
  | L :: tail, _, N, tape =>
    weightNetwork P pk tail (L.jobs P pk N tape) (fun j => (tape j).castLE (L.le_advance I _))

theorem weightNetwork_preserves (P : Primitives) (pk : PublicKey C I) {input n : ℕ}
    (xs : List (WeightLocation C)) (N : Network input n) (tape : ℕ → Fin n) :
    N.Preserves (weightNetwork P pk xs N tape) := by
  induction xs generalizing n with
  | nil => exact Network.Preserves.refl N
  | cons L tail ih =>
    exact (L.preserves P pk N tape).trans (ih (L.jobs P pk N tape) _)

def gridWireAt {xs : List (WeightLocation C)} {n : ℕ} (ix : Fin xs.length)
    (invocation : InvocationIndex C.pairing (C.groupIndex I) (xs.get ix).selector)
    (g : Fin (xs.get ix).selector.grids) (b : Fin (WeightLocation.scalarWidth C I)) :
    Fin (weightsEnd I xs n) :=
  ((xs.get ix).gridWire I (n := weightStart I xs n ix) invocation g b).castLE (weightStart_end_le xs n ix)

def matchingWireAt {xs : List (WeightLocation C)} {n : ℕ} (ix : Fin xs.length)
    (invocation : InvocationIndex C.pairing (C.groupIndex I) (xs.get ix).selector)
    (m : Fin (xs.get ix).selector.matchings) (b : Fin (WeightLocation.scalarWidth C I)) :
    Fin (weightsEnd I xs n) :=
  ((xs.get ix).matchingWire I (n := weightStart I xs n ix) invocation m b).castLE (weightStart_end_le xs n ix)

theorem registers_gridWireAt (P : Primitives) (valid : P.Evaluation)
    (pk : PublicKey C I) (positive : ∀ t, 0 < (pk.quad t).group.order)
    {input n : ℕ} (xs : List (WeightLocation C)) (N : Network input n) (tape : ℕ → Fin n)
    (x : def_bits input) (word : List Bool) (hTape : ∀ j, N.registers x (tape j) = word[j]?.getD false)
    (ix : Fin xs.length)
    (invocation : InvocationIndex C.pairing (C.groupIndex I) (xs.get ix).selector)
    (g : Fin (xs.get ix).selector.grids) (b : Fin (WeightLocation.scalarWidth C I)) :
    (weightNetwork P pk xs N tape).registers x (gridWireAt ix invocation g b) =
      let L := xs.get ix
      ((L.selector.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) word).encodedGridWeight
        (pk.quad L.next).group (invocationOf L.selector invocation) g).val.testBit b.val := by
  induction xs generalizing n with
  | nil => exact Fin.elim0 ix
  | cons L tail ih =>
    revert invocation g
    refine Fin.cases ?_ (fun i => ?_) ix
    · intro j g
      let next := L.jobs P pk N tape
      let refs (j : ℕ) := (tape j).castLE (L.le_advance I n)
      change (weightNetwork P pk tail next refs).registers x
        ((L.gridWire I j g b).castLE (le_weightsEnd tail _)) = _
      rw [(weightNetwork_preserves P pk tail next refs).registers]
      exact weightsNetwork_registers_gridWeight L.selector _ N tape x word hTape _ _
        (valid.weights _ _ (positive L.next) _) j g b
    · intro j g
      let h := L.preserves P pk N tape
      exact ih (L.jobs P pk N tape) (fun j => (tape j).castLE h.bound)
        (fun j => (h.registers x (tape j)).trans (hTape j)) i j g

theorem registers_matchingWireAt (P : Primitives) (valid : P.Evaluation)
    (pk : PublicKey C I) (positive : ∀ t, 0 < (pk.quad t).group.order)
    {input n : ℕ} (xs : List (WeightLocation C)) (N : Network input n) (tape : ℕ → Fin n)
    (x : def_bits input) (word : List Bool) (hTape : ∀ j, N.registers x (tape j) = word[j]?.getD false)
    (ix : Fin xs.length)
    (invocation : InvocationIndex C.pairing (C.groupIndex I) (xs.get ix).selector)
    (m : Fin (xs.get ix).selector.matchings) (b : Fin (WeightLocation.scalarWidth C I)) :
    (weightNetwork P pk xs N tape).registers x (matchingWireAt ix invocation m b) =
      let L := xs.get ix
      ((L.selector.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) word).encodedMatchingWeight
        (pk.quad L.next).group (invocationOf L.selector invocation) m).val.testBit b.val := by
  induction xs generalizing n with
  | nil => exact Fin.elim0 ix
  | cons L tail ih =>
    revert invocation m
    refine Fin.cases ?_ (fun i => ?_) ix
    · intro j m
      let next := L.jobs P pk N tape
      let refs (j : ℕ) := (tape j).castLE (L.le_advance I n)
      change (weightNetwork P pk tail next refs).registers x
        ((L.matchingWire I j m b).castLE (le_weightsEnd tail _)) = _
      rw [(weightNetwork_preserves P pk tail next refs).registers]
      exact weightsNetwork_registers_matchingWeight L.selector _ N tape x word hTape _ _
        (valid.weights _ _ (positive L.next) _) j m b
    · intro j m
      let h := L.preserves P pk N tape
      exact ih (L.jobs P pk N tape) (fun j => (tape j).castLE h.bound)
        (fun j => (h.registers x (tape j)).trans (hTape j)) i j m

end Obfuscation.FE1.PublicWorkNetwork

end
