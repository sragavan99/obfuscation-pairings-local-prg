module

public import Obfuscation.Lib.FE1.PublicWorkPointerRead
public import Obfuscation.Lib.FE1.PublicWorkSelectorInput
public import Obfuscation.Lib.FE1.PublicWorkKeyParser
public import Obfuscation.Lib.FE1.PublicWorkLevelGroup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import Obfuscation.Lib.Bilinear.Floors

/-!
Checks that the initial weight batches print uniformly from the serialized public key
and that their numeric register ranges agree with the typed encryption network.
Outside Lean: cslib-frontier's polynomial-time list composition, range,
lookup, and arithmetic rules, and Lean's list indexing and finite casts.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib SelectorNetwork Network Turing.MultiTapeTM ComputableInPolyTime

abbrev WeightKeyInput := Shape × RawPublicKey
abbrev weightKeyEncoding : WeightKeyInput ↪ List Bool := encProd shapeEncoding rawPublicKeyEncoding
abbrev RawWeightLocation := ℕ × RawSelector
abbrev rawWeightLocationEncoding : RawWeightLocation ↪ List Bool := encProd encNat rawSelectorEncoding
abbrev WeightPrinterInput := WeightKeyInput × ℕ × ℕ
abbrev weightPrinterEncoding : WeightPrinterInput ↪ List Bool :=
  encProd weightKeyEncoding (encProd encUnary encNat)

variable {C : Configuration} {I : Instance}

def weightKeyInput (pk : PublicKey C I) : WeightKeyInput :=
  ((I.security, I.messageWidth, I.functionCap), List.ofFn (List.ofFn ∘ pk.wirings), pk.instructions.raw,
    List.ofFn fun t => List.ofFn (pk.levels t))

def rawWeightLocations (C : Configuration) (k : WeightKeyInput) : List RawWeightLocation :=
  (List.finRange C.levels).flatMap fun t =>
    if t.val + 1 < C.levels then ((rawLevelAt k.2.2.1 t.val).2.2.2).map (t.val, ·) else []

theorem computable_rawWeightLocations (C : Configuration) :
    ComputableInPolyTime (rawWeightLocations C) weightKeyEncoding (encList rawWeightLocationEncoding) := by
  apply flatMapConst
  intro t _
  by_cases h : t.val + 1 < C.levels
  · have raw := (computable_rawLevelAt t.val).comp
      (snd shapeEncoding rawPublicKeyEncoding).snd'.fst'
    have mk : ComputableInPolyTime (fun s : RawSelector => (t.val, s))
        rawSelectorEncoding rawWeightLocationEncoding := (const t.val).prod id'
    exact ((map mk).comp raw.snd'.snd'.snd').of_enc_eq fun k => by rw [ite_eq_left h]; rfl
  · simpa only [h, ite_false] using (const ([] : List RawWeightLocation)
      (encIn := weightKeyEncoding) (encOut := encList rawWeightLocationEncoding))

def WeightLocation.raw (L : WeightLocation C) : RawWeightLocation := (L.level.val, L.selector.raw)

theorem rawWeightLocations_eq (pk : PublicKey C I) :
    rawWeightLocations C (weightKeyInput pk) = (weightLocations pk).map WeightLocation.raw := by
  rw [rawWeightLocations, weightLocations, List.map_flatMap]
  apply congrArg ((List.finRange C.levels).flatMap)
  funext t
  by_cases h : t.val + 1 < C.levels
  · simp only [h, ite_true, dite_true, weightKeyInput, rawLevelAt_eq, LevelInstructions.raw,
      List.map_map, Function.comp_def, WeightLocation.raw]
  · simp only [h, ite_false, dite_false, List.map_nil]

theorem selectorFromRaw_eq_of_mem {P : PublicPlan C I} (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions)
    (t : Fin C.levels) (S : SelectionInstructions) (mem : S ∈ (pk.instructions.levels t).selectors) :
    selectorFromRaw (C.matrixSide I) S.raw = S := by
  rw [hIns] at mem
  have size := ((correct.2.1 t).2.2.2.2.2.2.1 S mem).1
  have active := correct.selectors_triples_pos t S mem
  obtain ⟨node, _, _, cap, _, _, _⟩ := (correct.2.1 t).2.2.2.2.2.2.2.2.2.2 S mem
  exact selectorFromRaw_eq _ S (cap.le.trans
    (P.descent.schedule.r_le P.descent.rowsPos P.descent.admissible node.2)) size active

theorem WeightLocation.selector_mem (pk : PublicKey C I) {L : WeightLocation C}
    (h : L ∈ weightLocations pk) : L.selector ∈ (pk.instructions.levels L.level).selectors := by
  obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp h
  split at ht
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hs
  · simp at ht

def weightTapeAddress (p : WeightPrinterInput) (j : ℕ) : ℕ :=
  if j < p.2.1 then p.1.1.2.1 + j else p.2.2

theorem computable_weightTapeAddress :
    ComputableInPolyTime (fun q : WeightPrinterInput × ℕ => weightTapeAddress q.1 q.2)
      (encProd weightPrinterEncoding encNat) encNat := by
  let p := fst weightPrinterEncoding encNat
  let j := snd weightPrinterEncoding encNat
  exact ((binary_lt' j (unary_to_binary.comp p.snd'.fst')).ite
    (binary_add' (unary_to_binary.comp p.fst'.fst'.snd'.fst') j) p.snd'.snd').of_enc_eq
    fun q => by by_cases h : q.2 < q.1.2.1 <;> simp [weightTapeAddress, h]

theorem weightTapeAddress_lt (p : WeightPrinterInput) (j : ℕ) :
    weightTapeAddress p j < p.1.1.2.1 + p.2.1 + p.2.2 + 1 := by
  unfold weightTapeAddress
  split <;> omega

def weightRawJob (C : Configuration) (P : Primitives) (p : WeightPrinterInput)
    (L : RawWeightLocation) : List RawStep :=
  let I := instanceOfShape p.1.1
  let S := selectorFromRaw (C.matrixSide I) L.2
  let old := groupFromLevelWord C (p.1.1, p.1.2.2.2.getD L.1 [])
  let next := groupFromLevelWord C (p.1.1, p.1.2.2.2.getD (L.1 + 1) [])
  rawWeightJobs S (P.weights old next (C.scalarTapeWidth I))
    (fun j => ⟨weightTapeAddress p j, weightTapeAddress_lt p j⟩)

theorem computable_weightRawJob (C : Configuration) (valid : C.Valid) (P : Primitives) (hP : P.Printers) :
    ComputableInPolyTime (fun q : WeightPrinterInput × RawWeightLocation => weightRawJob C P q.1 q.2)
      (encProd weightPrinterEncoding rawWeightLocationEncoding) (encList rawStepEncoding) := by
  let enc := encProd weightPrinterEncoding rawWeightLocationEncoding
  let arg := fst weightPrinterEncoding rawWeightLocationEncoding
  let loc := snd weightPrinterEncoding rawWeightLocationEncoding
  let shape := arg.fst'.fst'
  let keys := arg.fst'.snd'.snd'.snd'
  have old := listGetD_binary (encA := encBits) [] keys loc.fst'
  have next := listGetD_binary (encA := encBits) [] keys (binary_add' loc.fst' (const 1))
  let desc := computable_groupFromLevelWord_description C valid
  exact computable_rawWeightJobs hP valid.2.1 ((computable_groupIndex C).comp shape)
    ((computable_drawBits C).comp shape)
    (computable_selectorFromRaw_fields ((computable_matrixSide C).comp shape) loc.snd')
    (desc.comp (shape.prod old)) (desc.comp (shape.prod next))
    (computable_weightTapeAddress.comp ((arg.comp (fst enc encNat)).prod (snd enc encNat)))

def weightRawSteps (C : Configuration) (P : Primitives) (p : WeightPrinterInput) : List RawStep :=
  (rawWeightLocations C p.1).flatMap (weightRawJob C P p)

theorem computable_weightRawSteps (C : Configuration) (valid : C.Valid) (P : Primitives) (hP : P.Printers) :
    ComputableInPolyTime (weightRawSteps C P) weightPrinterEncoding (encList rawStepEncoding) :=
  flatMapWithInput ((computable_rawWeightLocations C).comp (fst weightKeyEncoding _))
    (computable_weightRawJob C valid P hP)

private theorem rawWeightJobs_eq_of_address {F : def_pairing} {κ ell n m : ℕ}
    (S : SelectionInstructions) (A : WeightCircuits (F.scalarLength κ) ell)
    (l : ℕ → Fin n) (r : ℕ → Fin m) (h : ∀ j, (l j).val = (r j).val) :
    rawWeightJobs S A l = rawWeightJobs S A r := by
  simp only [rawWeightJobs, weightsNetwork_rawSteps, Network.rawSteps, List.nil_append,
    maskStep, matrixStep, columnStep, Step.raw, Function.comp_apply, val_batchInputWire, h]

private theorem weightRawJob_eq {P : PublicPlan C I} (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) (A : Primitives)
    (width off : ℕ) (L : WeightLocation C) (mem : L ∈ weightLocations pk)
    {n : ℕ} (tape : ℕ → Fin n)
    (hTape : ∀ j, (tape j).val = weightTapeAddress (weightKeyInput pk, width, off) j) :
    weightRawJob C A (weightKeyInput pk, width, off) L.raw =
      rawWeightJobs L.selector (A.weights (pk.quad L.level).group (pk.quad L.next).group (C.scalarTapeWidth I)) tape := by
  have hSelector := selectorFromRaw_eq_of_mem correct pk hIns L.level L.selector (L.selector_mem pk mem)
  let p : WeightPrinterInput := (weightKeyInput pk, width, off)
  let addr (j : ℕ) := (⟨weightTapeAddress p j, weightTapeAddress_lt p j⟩ :
    Fin (p.1.1.2.1 + p.2.1 + p.2.2 + 1))
  change rawWeightJobs (selectorFromRaw (C.matrixSide (instanceOfShape p.1.1)) L.selector.raw)
    (A.weights (groupFromLevelWord C (p.1.1, p.1.2.2.2.getD L.level.val []))
      (groupFromLevelWord C (p.1.1, p.1.2.2.2.getD (L.level.val + 1) []))
      (C.scalarTapeWidth (instanceOfShape p.1.1))) addr = _
  change ∀ j, (tape j).val = weightTapeAddress p j at hTape
  have keyAt (t : Fin C.levels) : p.1.2.2.2.getD t.val [] = List.ofFn (pk.levels t) := by
    change (List.ofFn fun l => List.ofFn (pk.levels l)).getD t.val [] = _
    simp [List.getD_eq_getElem?_getD, t.isLt]
  have hs : selectorFromRaw (C.matrixSide (instanceOfShape p.1.1)) L.selector.raw = L.selector := hSelector
  rw [hs, keyAt L.level, show L.level.val + 1 = L.next.val from rfl, keyAt L.next]
  change rawWeightJobs L.selector
    (A.weights (groupFromLevelWord C ((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels L.level)))
      (groupFromLevelWord C ((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels L.next)))
      (C.scalarTapeWidth I)) addr = _
  rw [groupFromLevelWord_eq, groupFromLevelWord_eq]
  exact rawWeightJobs_eq_of_address _ _ addr tape (fun j => (hTape j).symm)

theorem weightNetwork_rawSteps {P : PublicPlan C I} (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) (A : Primitives)
    (width off : ℕ) {n input : ℕ} (N : Network input n) (tape : ℕ → Fin n)
    (hTape : ∀ j, (tape j).val = weightTapeAddress (weightKeyInput pk, width, off) j) :
    (weightNetwork A pk (weightLocations pk) N tape).rawSteps =
      N.rawSteps ++ weightRawSteps C A (weightKeyInput pk, width, off) := by
  unfold weightRawSteps
  rw [rawWeightLocations_eq]
  have aux (xs : List (WeightLocation C)) (mem : ∀ L ∈ xs, L ∈ weightLocations pk)
      {n : ℕ} (N : Network input n) (tape : ℕ → Fin n)
      (hTape : ∀ j, (tape j).val = weightTapeAddress (weightKeyInput pk, width, off) j) :
      (weightNetwork A pk xs N tape).rawSteps = N.rawSteps ++
        ((xs.map WeightLocation.raw).flatMap (weightRawJob C A (weightKeyInput pk, width, off))) := by
    induction xs generalizing n with
    | nil => change N.rawSteps = N.rawSteps ++ []; exact (List.append_nil _).symm
    | cons L tail ih =>
      let lifted (j : ℕ) := (tape j).castLE (L.le_advance I n)
      change (weightNetwork A pk tail (L.jobs A pk N tape) lifted).rawSteps = _
      rw [ih (fun L h => mem L (List.mem_cons_of_mem _ h)) _ lifted hTape]
      simp only [WeightLocation.jobs, weightsNetwork_rawSteps_append, List.map_cons, List.flatMap_cons,
        List.append_assoc, weightRawJob_eq correct pk hIns A width off L (mem L List.mem_cons_self) tape hTape]
  exact aux _ (fun _ h => h) N tape hTape

end Obfuscation.FE1.PublicWorkNetwork

end
