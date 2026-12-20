module

public import Obfuscation.Lib.FE1.PublicWorkWeightNetwork
public import Obfuscation.Lib.FE1.PublicWorkLevelProducts
public import Obfuscation.Lib.FE1.PublicWorkInstructionParser
import Mathlib.Data.Nat.Bitwise

/-!
Outside Lean: Lean's list search laws (`List.find?_some`,
`List.exists_of_findSome?_eq_some`), finite cast laws, and Mathlib's
`Nat.testBit_eq_false_of_lt` and `ZMod.val_lt`.
Checks that a signed seed or addressed weight uses the corresponding
precomputed register, including native false values at out-of-range addresses.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib SelectorNetwork

variable {C : Configuration} {I : Instance}

def selectorAtPublic (pk : PublicKey C I) (node : ℕ) : Option (Fin C.levels × SelectionInstructions) :=
  (List.finRange C.levels).findSome? fun t =>
    ((pk.instructions.levels t).selectors.find? fun S => S.node == node).map (t, ·)

theorem selectorAtPublic_eq (E : EncryptionState C I) (node : ℕ) :
    selectorAtPublic E.pk node = E.selectorAt node := rfl

theorem selectorAtPublic_mem (pk : PublicKey C I) {node : ℕ} {t : Fin C.levels} {S : SelectionInstructions}
    (found : selectorAtPublic pk node = some (t, S)) : S ∈ (pk.instructions.levels t).selectors := by
  obtain ⟨level, _, eq⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨entry, hpick, heq⟩ := Option.map_eq_some_iff.mp eq
  cases heq
  exact List.mem_of_find?_eq_some hpick

theorem selectorRaw_injective : Function.Injective (SelectionInstructions.raw) := by
  intro s t h
  cases s
  cases t
  simp only [SelectionInstructions.raw, Prod.mk.injEq, List.cons.injEq, and_true] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, eq⟩ := h
  cases Array.toList_inj.mp eq
  rfl

/-- Lookup includes the full public selector record and the level returned by the native scan. -/
def locateWeight (xs : List (WeightLocation C)) (t : Fin C.levels) (S : SelectionInstructions) :
    Option (Fin xs.length) :=
  (List.finRange xs.length).find? fun i => ((xs.get i).level.val, (xs.get i).selector.raw) == (t.val, S.raw)

theorem locateWeight_found {xs : List (WeightLocation C)} {t : Fin C.levels} {S : SelectionInstructions}
    {i : Fin xs.length} (h : locateWeight xs t S = some i) :
    (xs.get i).level = t ∧ (xs.get i).selector = S := by
  unfold locateWeight at h
  have eq := beq_iff_eq.mp (List.find?_some (p := fun i =>
    ((xs.get i).level.val, (xs.get i).selector.raw) == (t.val, S.raw)) h)
  exact ⟨Fin.ext (congrArg Prod.fst eq), selectorRaw_injective (congrArg Prod.snd eq)⟩

theorem locateWeight_some (pk : PublicKey C I) {node : ℕ} {t : Fin C.levels} {S : SelectionInstructions}
    (found : selectorAtPublic pk node = some (t, S)) (ht : t.val + 1 < C.levels) :
    ∃ i, locateWeight (weightLocations pk) t S = some i := by
  let L : WeightLocation C := ⟨t, ht, S⟩
  have mem : L ∈ weightLocations pk := by
    unfold weightLocations
    apply List.mem_flatMap.mpr
    refine ⟨t, by simp, ?_⟩
    rw [dite_eq_left ht]
    exact List.mem_map_of_mem (selectorAtPublic_mem pk found)
  obtain ⟨i, eq⟩ := List.mem_iff_get.mp mem
  have some' : (locateWeight (weightLocations pk) t S).isSome := by
    unfold locateWeight
    rw [List.find?_isSome]
    refine ⟨i, by simp, ?_⟩
    simp only [eq, L, beq_self_eq_true]
  exact Option.isSome_iff_exists.mp some'

def weightWireChosen {xs : List (WeightLocation C)} {n : ℕ} (ix : Fin xs.length)
    (off : Fin (weightsEnd I xs n)) (invocation item bit : ℕ) (grid : Bool) :
    Fin (weightsEnd I xs n) :=
  let S := (xs.get ix).selector
  if hi : invocation < selectorInvocationCount
      (C.pairing.elementLength .one (C.groupIndex I))
      (C.pairing.elementLength .two (C.groupIndex I)) S.matchingCap then
    if hb : bit < WeightLocation.scalarWidth C I then
      if grid then
        if hg : item < S.grids then gridWireAt ix ⟨invocation, hi⟩ ⟨item, hg⟩ ⟨bit, hb⟩ else off
      else if hm : item < S.matchings then
        matchingWireAt ix ⟨invocation, hi⟩ ⟨item, hm⟩ ⟨bit, hb⟩ else off
    else off
  else off

def weightPointerWire (pk : PublicKey C I) {n : ℕ}
    (off : Fin (weightsEnd I (weightLocations pk) n))
    (node invocation item bit : ℕ) (grid : Bool) : Fin (weightsEnd I (weightLocations pk) n) :=
  (do
    let (t, S) ← selectorAtPublic pk node
    guard (t.val + 1 < C.levels)
    let ix ← locateWeight (weightLocations pk) t S
    pure (weightWireChosen ix off invocation item bit grid) : Option _).getD off

private theorem scalarTestBit_outOfRange {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ)
    (positive : 0 < G.order) (a : G.Scalar) {b : ℕ} (hb : F.scalarLength κ ≤ b) :
    a.val.testBit b = false := by
  let _ : NeZero G.order := ⟨Nat.ne_of_gt positive⟩
  exact Nat.testBit_eq_false_of_lt (a.val_lt.trans_le
    (G.order_fits.le.trans (Nat.pow_le_pow_right (by decide) hb)))

private theorem weightChosen_read (P : Primitives) (hP : P.Evaluation) (E : EncryptionState C I)
    (positive : ∀ t, 0 < (E.pk.quad t).group.order) {input n : ℕ}
    (xs : List (WeightLocation C)) (N : Network input n) (tape : ℕ → Fin n)
    (x : def_bits input) (hTape : ∀ j, N.registers x (tape j) = E.tape[j]?.getD false)
    (off : Fin (weightsEnd I xs n)) (hOff : (weightNetwork P E.pk xs N tape).registers x off = false)
    (i : Fin xs.length) (invocation item bit : ℕ) (grid : Bool) :
    (weightNetwork P E.pk xs N tape).registers x (weightWireChosen i off invocation item bit grid) =
      let L := xs.get i
      let S := L.selector
      let G := (E.pk.quad L.next).group
      let words := S.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) E.tape
      if hv : invocation < selectorInvocationCount
          (C.pairing.elementLength .one (C.groupIndex I))
          (C.pairing.elementLength .two (C.groupIndex I)) S.matchingCap then
        let inv := invocationOf S ⟨invocation, hv⟩
        if grid then
          if hg : item < S.grids then (words.encodedGridWeight G inv ⟨item, hg⟩).val.testBit bit else false
        else if hm : item < S.matchings then
          (words.encodedMatchingWeight G inv ⟨item, hm⟩).val.testBit bit else false
      else false := by
  unfold weightWireChosen
  dsimp only
  split
  · split
    · cases grid
      · simp only [Bool.false_eq_true, ite_false]
        split
        · exact registers_matchingWireAt P hP E.pk positive xs N tape x E.tape hTape i _ _ _
        · exact hOff
      · simp only [ite_true]
        split
        · exact registers_gridWireAt P hP E.pk positive xs N tape x E.tape hTape i _ _ _
        · exact hOff
    · rename_i hb
      rw [hOff]
      cases grid
      · simp only [Bool.false_eq_true, ite_false]
        split
        · exact (scalarTestBit_outOfRange _ (positive (xs.get i).next) _ (Nat.le_of_not_gt hb)).symm
        · rfl
      · simp only [ite_true]
        split
        · exact (scalarTestBit_outOfRange _ (positive (xs.get i).next) _ (Nat.le_of_not_gt hb)).symm
        · rfl
  · exact hOff

private theorem weight_from_selector (E : EncryptionState C I) (node invocation item bit : ℕ) (grid : Bool)
    (t : Fin C.levels) (S : SelectionInstructions) (next : Fin C.levels)
    (hNext : next.val = t.val + 1)
    (pick : selectorAtPublic E.pk node = some (t, S)) :
    E.weight node invocation item bit grid =
      let G := (E.pk.quad next).group
      let words := S.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) E.tape
      if hv : invocation < selectorInvocationCount
          (C.pairing.elementLength .one (C.groupIndex I))
          (C.pairing.elementLength .two (C.groupIndex I)) S.matchingCap then
        let inv := invocationOf S ⟨invocation, hv⟩
        if grid then
          if hg : item < S.grids then (words.encodedGridWeight G inv ⟨item, hg⟩).val.testBit bit else false
        else if hm : item < S.matchings then
          (words.encodedMatchingWeight G inv ⟨item, hm⟩).val.testBit bit else false
      else false := by
  have ht : t.val + 1 < C.levels := hNext ▸ next.isLt
  have eq : (⟨t.val + 1, ht⟩ : Fin C.levels) = next := Fin.ext hNext.symm
  simp only [EncryptionState.weight, ← selectorAtPublic_eq, pick, bind, Option.bind_some,
    dite_eq_left ht, invocationOf]
  rw [← eq]
  split
  · cases grid
    · simp only [Bool.false_eq_true, ite_false]
      split <;> rfl
    · simp only [ite_true]
      split <;> rfl
  · rfl

set_option maxHeartbeats 800000 in
theorem weightPointerWire_read (P : Primitives) (hP : P.Evaluation) (E : EncryptionState C I)
    (positive : ∀ t, 0 < (E.pk.quad t).group.order) {input n : ℕ}
    (N : Network input n) (tape : ℕ → Fin n)
    (x : def_bits input) (hTape : ∀ j, N.registers x (tape j) = E.tape[j]?.getD false)
    (off : Fin (weightsEnd I (weightLocations E.pk) n))
    (hOff : (weightNetwork P E.pk (weightLocations E.pk) N tape).registers x off = false)
    (node invocation item bit : ℕ) (grid : Bool) :
    (weightNetwork P E.pk (weightLocations E.pk) N tape).registers x
      (weightPointerWire E.pk off node invocation item bit grid) = E.weight node invocation item bit grid := by
  cases pick : selectorAtPublic E.pk node with
  | none =>
    simp only [weightPointerWire, EncryptionState.weight, ← selectorAtPublic_eq, pick, bind, Option.bind_none,
      Option.getD_none, hOff]
  | some entry =>
    obtain ⟨t, S⟩ := entry
    by_cases ht : t.val + 1 < C.levels
    · obtain ⟨i, hi⟩ := locateWeight_some E.pk pick ht
      have ⟨levelEq, selectorEq⟩ := locateWeight_found hi
      let L := (weightLocations E.pk).get i
      have nextVal : L.next.val = t.val + 1 :=
        congrArg (fun l : Fin C.levels => l.val + 1) levelEq
      simp only [weightPointerWire, pick, bind, Option.bind_some, guard, ht, ite_true, hi,
        Option.pure_def, Option.getD_some]
      refine (weightChosen_read P hP E positive _ N tape x hTape off hOff i _ _ _ _).trans ?_
      rw [weight_from_selector E node invocation item bit grid t S L.next nextVal pick]
      dsimp only
      rw [selectorEq]
    · simp only [weightPointerWire, EncryptionState.weight, ← selectorAtPublic_eq, pick, bind, Option.bind_some,
        guard, ht, ite_false]
      exact hOff

def seedPointerWire {n : ℕ} (off : Fin n) (seed : SeedLocation C I → Fin (C.nativeLength I) → Fin n)
    (u a j b : ℕ) (sign : Bool) : PointerWire n :=
  if hs : u < C.shares I then
    if ha : a < C.matrixTypes I then
      if hj : j < C.matrixSide I then
        if hb : b < C.nativeLength I then (seed ((⟨u, hs⟩, ⟨a, ha⟩), ⟨j, hj⟩) ⟨b, hb⟩, sign)
        else (off, true)
      else (off, true)
    else (off, true)
  else (off, true)

theorem seedPointerWire_read {n : ℕ} (r : def_bits n) (E : EncryptionState C I) (off : Fin n)
    (seed : SeedLocation C I → Fin (C.nativeLength I) → Fin n) (hOff : r off = false)
    (hSeed : ∀ p b, r (seed p b) = E.seeds p.1.1 p.1.2 p.2 b)
    (u a j b : ℕ) (sign : Bool) :
    (r (seedPointerWire off seed u a j b sign).1 == (seedPointerWire off seed u a j b sign).2) =
      E.readPointer (.seed u a j b sign) := by
  simp only [EncryptionState.readPointer, seedPointerWire]
  split <;> try simp [hOff]
  split <;> try simp [hOff]
  split <;> try simp [hOff]
  split <;> simp [hOff, hSeed]

end Obfuscation.FE1.PublicWorkNetwork

end
