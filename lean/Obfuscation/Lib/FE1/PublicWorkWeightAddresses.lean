module

public import Obfuscation.Lib.FE1.PublicWorkWeightPrinter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
Checks the raw lookup, prefix width, and bit addresses of the public weight batches.
Outside Lean: cslib-frontier's binary arithmetic, bounded list lookup and polynomial-time
list composition, and Lean's `List.find?_flatMap`, `List.find?_map` and list prefix laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib SelectorNetwork Network Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance}

def rawSelectorLocations (C : Configuration) (k : WeightKeyInput) : List RawWeightLocation :=
  (List.finRange C.levels).flatMap fun t => ((rawLevelAt k.2.2.1 t.val).2.2.2).map (t.val, ·)

theorem computable_rawSelectorLocations (C : Configuration) :
    ComputableInPolyTime (rawSelectorLocations C) weightKeyEncoding (encList rawWeightLocationEncoding) := by
  apply flatMapConst
  intro t _
  have raw := (computable_rawLevelAt t.val).comp (snd shapeEncoding rawPublicKeyEncoding).snd'.fst'
  have mk : ComputableInPolyTime (fun s : RawSelector => (t.val, s))
      rawSelectorEncoding rawWeightLocationEncoding := (const t.val).prod id'
  exact ((map mk).comp raw.snd'.snd'.snd').of_enc_eq fun _ => rfl

def rawSelectorAt (C : Configuration) (k : WeightKeyInput) (node : ℕ) : Option RawWeightLocation :=
  (rawSelectorLocations C k).find? fun L => L.2.1.getD 0 0 == node

theorem rawSelectorAt_eq (pk : PublicKey C I) (node : ℕ) :
    rawSelectorAt C (weightKeyInput pk) node =
      (selectorAtPublic pk node).map (fun p => (p.1.val, p.2.raw)) := by
  unfold rawSelectorAt rawSelectorLocations selectorAtPublic
  rw [List.find?_flatMap]
  have point (t : Fin C.levels) :
      (((rawLevelAt (weightKeyInput pk).2.2.1 t.val).2.2.2).map (t.val, ·)).find?
        (fun L => L.2.1.getD 0 0 == node) =
      (((pk.instructions.levels t).selectors.find? fun S => S.node == node).map (t, ·)).map
        (fun p : Fin C.levels × SelectionInstructions => (p.1.val, p.2.raw)) := by
    simp only [weightKeyInput, rawLevelAt_eq, LevelInstructions.raw, List.find?_map, List.map_map,
      Function.comp_def, Option.map_map, SelectionInstructions.raw, List.getD_cons_zero]
  simp only [point]
  generalize List.finRange C.levels = ls
  induction ls with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.findSome?_cons]
    cases (pk.instructions.levels t).selectors.find? (fun S => S.node == node) with
    | none => exact ih
    | some S => rfl

theorem computable_rawSelectorAt (C : Configuration) :
    ComputableInPolyTime (fun p : WeightKeyInput × ℕ => rawSelectorAt C p.1 p.2)
      (encProd weightKeyEncoding encNat) (encSilentOption rawWeightLocationEncoding) := by
  have header := computable_selectorFromRaw_header (snd encNat rawWeightLocationEncoding).snd' 0
  exact findWith (beq header (fst encNat rawWeightLocationEncoding)) (snd weightKeyEncoding encNat)
    ((computable_rawSelectorLocations C).comp (fst weightKeyEncoding encNat))

def rawLocateWeight (xs : List RawWeightLocation) (loc : RawWeightLocation) : Option ℕ :=
  (List.range xs.length).find? fun i => (xs.getD i (0, ([], []))) == loc

private theorem range_eq_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · simp

theorem rawLocateWeight_eq (pk : PublicKey C I) (t : Fin C.levels) (S : SelectionInstructions) :
    rawLocateWeight (rawWeightLocations C (weightKeyInput pk)) (t.val, S.raw) =
      (locateWeight (weightLocations pk) t S).map Fin.val := by
  rw [rawWeightLocations_eq]
  unfold rawLocateWeight locateWeight
  rw [List.length_map, range_eq_finRange, List.find?_map]
  congr 2
  funext i
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, i.isLt, WeightLocation.raw]

theorem computable_rawLocateWeight :
    ComputableInPolyTime (fun p : List RawWeightLocation × RawWeightLocation => rawLocateWeight p.1 p.2)
      (encProd (encList rawWeightLocationEncoding) rawWeightLocationEncoding) (encSilentOption encUnary) := by
  let enc := encProd (encList rawWeightLocationEncoding) rawWeightLocationEncoding
  let p := fst enc encUnary
  have atIndex := listGetDWithInput p.fst' (snd enc encUnary) (0, ([], []))
  exact findWithInput (range.comp ((length_list rawWeightLocationEncoding).comp
    (fst (encList rawWeightLocationEncoding) rawWeightLocationEncoding))) (beq atIndex p.snd')

def weightAdded (F : def_pairing) (κ : ℕ) (S : SelectionInstructions) : ℕ :=
  maskCount S * F.scalarLength κ + matrixCount F κ S * matrixWidth (F.scalarLength κ) +
    columnCount F κ S * columnWidth (F.scalarLength κ)

theorem WeightLocation.advance_eq (I : Instance) (L : WeightLocation C) (n : ℕ) :
    L.advance I n = n + weightAdded C.pairing (C.groupIndex I) L.selector := by
  simp only [WeightLocation.advance, WeightsWidth, MatricesWidth, MaskWidth, batchWidth_eq, weightAdded]
  ac_rfl

def rawWeightAdded (C : Configuration) (k : WeightKeyInput) (L : RawWeightLocation) : ℕ :=
  let I := instanceOfShape k.1
  weightAdded C.pairing (C.groupIndex I) (selectorFromRaw (C.matrixSide I) L.2)

private theorem rawWeightAdded_eq {P : PublicPlan C I} (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) (L : WeightLocation C)
    (mem : L ∈ weightLocations pk) :
    rawWeightAdded C (weightKeyInput pk) L.raw = weightAdded C.pairing (C.groupIndex I) L.selector := by
  have h := selectorFromRaw_eq_of_mem correct pk hIns L.level L.selector (L.selector_mem pk mem)
  change weightAdded C.pairing (C.groupIndex I) (selectorFromRaw (C.matrixSide I) L.selector.raw) = _
  rw [h]

theorem computable_weightPayloadWidth (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun p : Shape => SelectorPayloadLength C.pairing (C.groupIndex (instanceOfShape p)))
      shapeEncoding encUnary := by
  let index := computable_groupIndex C
  let one := ((computable_pairingWidths valid.2.1).2.2 .one).comp index
  let two := ((computable_pairingWidths valid.2.1).2.2 .two).comp index
  exact unary_add' (const 1) (unary_mul' (const 2)
    (unary_add' (unary_add' two (unary_mul' (const 2) one)) (const 3)))

theorem computable_rawWeightAdded (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun q : WeightKeyInput × RawWeightLocation => rawWeightAdded C q.1 q.2)
      (encProd weightKeyEncoding rawWeightLocationEncoding) encUnary := by
  let shape := (fst weightKeyEncoding rawWeightLocationEncoding).fst'
  let L := snd weightKeyEncoding rawWeightLocationEncoding
  let index := (computable_groupIndex C).comp shape
  let w := (computable_pairingWidths valid.2.1).2.1.comp index
  let ell := (computable_weightPayloadWidth C valid).comp shape
  let fields := computable_selectorFromRaw_fields ((computable_matrixSide C).comp shape) L.snd'
  let mask := unary_mul' fields.triples (const 3)
  let mat := unary_mul' (unary_mul' ell fields.grids) fields.digitBase
  let col := unary_mul' (unary_mul' ell fields.matchings) fields.digitBase
  let colWidth := unary_add' w w
  let matWidth := unary_add' colWidth colWidth
  exact unary_add' (unary_add' (unary_mul' mask w) (unary_mul' mat matWidth)) (unary_mul' col colWidth)

def rawWeightStart (C : Configuration) (k : WeightKeyInput) (base i : ℕ) : ℕ :=
  base + (((rawWeightLocations C k).take i).map (rawWeightAdded C k)).sum

private theorem weightStart_eq_sum (xs : List (WeightLocation C)) (base : ℕ) (i : Fin xs.length) :
    weightStart I xs base i = base + (((xs.take i.val).map fun L =>
      weightAdded C.pairing (C.groupIndex I) L.selector)).sum := by
  induction xs generalizing base with
  | nil => exact Fin.elim0 i
  | cons L xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [weightStart]
    · rw [show weightStart I (L :: xs) base j.succ = weightStart I xs (L.advance I base) j from rfl,
        ih, L.advance_eq]
      simp only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem rawWeightStart_eq {P : PublicPlan C I} (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) (base : ℕ)
    (i : Fin (weightLocations pk).length) :
    rawWeightStart C (weightKeyInput pk) base i.val = weightStart I (weightLocations pk) base i := by
  rw [rawWeightStart, rawWeightLocations_eq, ← List.map_take, List.map_map, weightStart_eq_sum]
  congr 2
  apply List.map_congr_left
  intro L hL
  exact rawWeightAdded_eq correct pk hIns L (List.mem_of_mem_take hL)

theorem rawWeightEnd_eq {P : PublicPlan C I} (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) (base : ℕ) :
    rawWeightStart C (weightKeyInput pk) base (rawWeightLocations C (weightKeyInput pk)).length =
      weightsEnd I (weightLocations pk) base := by
  have aux (xs : List (WeightLocation C)) (n : ℕ) : weightsEnd I xs n =
      n + (xs.map (fun L => weightAdded C.pairing (C.groupIndex I) L.selector)).sum := by
    induction xs generalizing n with
    | nil => simp [weightsEnd]
    | cons L xs ih =>
      rw [show weightsEnd I (L :: xs) n = weightsEnd I xs (L.advance I n) from rfl, ih, L.advance_eq]
      simp only [List.map_cons, List.sum_cons, Nat.add_assoc]
  rw [rawWeightStart, List.take_length, rawWeightLocations_eq, List.map_map, aux]
  congr 2
  exact List.map_congr_left (fun L mem => rawWeightAdded_eq correct pk hIns L mem)

theorem computable_rawWeightStart (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun q : (WeightKeyInput × ℕ) × ℕ => rawWeightStart C q.1.1 q.1.2 q.2)
      (encProd (encProd weightKeyEncoding encNat) encUnary) encNat := by
  let arg := fst (encProd weightKeyEncoding encNat) encUnary
  let i := snd (encProd weightKeyEncoding encNat) encUnary
  let loc := (computable_rawWeightLocations C).comp arg.fst'
  let pref := listTakeWithInput loc i
  exact binary_add' arg.snd' (unary_to_binary.comp
    (unary_sum.comp (mapWith (computable_rawWeightAdded C valid) arg.fst' pref)))

end Obfuscation.FE1.PublicWorkNetwork

end
