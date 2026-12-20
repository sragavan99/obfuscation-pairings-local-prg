module

public import Obfuscation.Lib.FE1.PublicWorkWeightAddresses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
Checks the uniform translation of public bit pointers to the seed and weight register
addresses used by the typed encryption network.
Outside Lean: cslib-frontier's polynomial-time binary comparison, division,
arithmetic, and list and option composition. Uses Lean's list indexing and finite casts.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib SelectorNetwork Network Turing.MultiTapeTM ComputableInPolyTime

variable {C : Configuration} {I : Instance}

abbrev PointerPrinterInput := WeightPrinterInput × ℕ
abbrev pointerPrinterEncoding : PointerPrinterInput ↪ List Bool := encProd weightPrinterEncoding encNat
abbrev PointerCoordinates := ℕ × ℕ × ℕ × ℕ
abbrev pointerCoordinatesEncoding : PointerCoordinates ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat encNat))

def rawSeedPointerWire (C : Configuration) (p : WeightPrinterInput) (q : PointerCoordinates)
    (sign : Bool) : RawPointerWire :=
  let I := instanceOfShape p.1.1
  if q.1 < C.shares I ∧ q.2.1 < C.matrixTypes I ∧ q.2.2.1 < C.matrixSide I ∧ q.2.2.2 < C.nativeLength I then
    (I.messageWidth + p.2.1 + ((q.1 * C.matrixTypes I + q.2.1) * C.matrixSide I + q.2.2.1) *
      C.nativeLength I + q.2.2.2, sign)
  else (p.2.2, true)

theorem computable_rawSeedPointerWire (C : Configuration) :
    ComputableInPolyTime (fun p : WeightPrinterInput × PointerCoordinates × Bool => rawSeedPointerWire C p.1 p.2.1 p.2.2)
      (encProd weightPrinterEncoding (encProd pointerCoordinatesEncoding encBool)) rawPointerWireEncoding := by
  let arg := fst weightPrinterEncoding (encProd pointerCoordinatesEncoding encBool)
  let h := snd weightPrinterEncoding (encProd pointerCoordinatesEncoding encBool)
  let shape := arg.fst'.fst'
  let q := h.fst'
  let message := unary_to_binary.comp shape.snd'.fst'
  let tape := unary_to_binary.comp arg.snd'.fst'
  let shares := unary_to_binary.comp ((computable_shares C).comp shape)
  let types := unary_to_binary.comp ((computable_matrixTypes C).comp shape)
  let side := unary_to_binary.comp ((computable_matrixSide C).comp shape)
  let length := unary_to_binary.comp ((computable_nativeLength C).comp shape)
  have check := bool_and' (binary_lt' q.fst' shares) (bool_and' (binary_lt' q.snd'.fst' types)
    (bool_and' (binary_lt' q.snd'.snd'.fst' side) (binary_lt' q.snd'.snd'.snd' length)))
  have ordinal := binary_add' (binary_mul' (binary_add' (binary_mul' q.fst' types) q.snd'.fst') side) q.snd'.snd'.fst'
  have val := binary_add' (binary_add' (binary_add' message tape) (binary_mul' ordinal length)) q.snd'.snd'.snd'
  refine (check.ite (val.prod h.snd') (arg.snd'.snd'.prod (const true))).of_enc_eq ?_
  intro a
  simp only [rawSeedPointerWire, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
  rfl

theorem rawSeedPointerWire_eq (pk : PublicKey C I) {tape n : ℕ} (off : Fin n)
    (seed : SeedLocation C I → Fin (C.nativeLength I) → Fin n)
    (hSeed : ∀ p b, (seed p b).val = (seedWire C I (tapeWidth := tape) p b).val)
    (u a j b : ℕ) (sign : Bool) :
    rawSeedPointerWire C (weightKeyInput pk, tape, off.val) (u, a, j, b) sign =
      let s := seedPointerWire off seed u a j b sign
      (s.1.val, s.2) := by
  have hI : instanceOfShape (weightKeyInput pk).1 = I := by cases I; rfl
  by_cases hs : u < C.shares I <;> by_cases ha : a < C.matrixTypes I <;>
    by_cases hj : j < C.matrixSide I <;> by_cases hb : b < C.nativeLength I <;>
    simp [rawSeedPointerWire, seedPointerWire, hI, hs, ha, hj, hb, hSeed, seedWire_val]

def gridAddress (F : def_pairing) (κ : ℕ) (S : SelectionInstructions)
    (base inv item bit : ℕ) : ℕ :=
  let w := F.scalarLength κ
  let ell := SelectorPayloadLength F κ * 4
  MaskWidth S base w +
    (((inv % ell) / 4 * S.grids + item) * S.digitBase + (inv / ell) / S.digitBase) * matrixWidth w +
    ((((inv % ell) % 4) / 2) * 2 + ((inv % ell) % 4) % 2) * w + bit

def matchingAddress (F : def_pairing) (κ : ℕ) (S : SelectionInstructions)
    (base inv item bit : ℕ) : ℕ :=
  let w := F.scalarLength κ
  let ell := SelectorPayloadLength F κ * 4
  MatricesWidth S F κ base w +
    (((inv % ell) / 4 * S.matchings + item) * S.digitBase + (inv / ell) % S.digitBase) * columnWidth w +
    (((inv % ell) % 4) % 2) * w + bit

def rawWeightAddressAt (C : Configuration) (shape : Shape) (off base : ℕ)
    (raw : RawSelector) (inv item bit : ℕ) (grid : Bool) : ℕ :=
  let I := instanceOfShape shape
  let F := C.pairing
  let κ := C.groupIndex I
  let S := selectorFromRaw (C.matrixSide I) raw
  if inv < selectorInvocationCount (F.elementLength .one κ) (F.elementLength .two κ) S.matchingCap ∧
      bit < F.scalarLength κ then
    if grid then if item < S.grids then gridAddress F κ S base inv item bit else off
    else if item < S.matchings then matchingAddress F κ S base inv item bit else off
  else off

private theorem rawWeightAddressAt_eq {P : PublicPlan C I} (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) {base : ℕ}
    (off : Fin (weightsEnd I (weightLocations pk) base)) (i : Fin (weightLocations pk).length)
    (inv item bit : ℕ) (grid : Bool) :
    rawWeightAddressAt C (weightKeyInput pk).1 off.val (weightStart I (weightLocations pk) base i)
      ((weightLocations pk).get i).selector.raw inv item bit grid =
      (weightWireChosen i off inv item bit grid).val := by
  let L := (weightLocations pk).get i
  have h := selectorFromRaw_eq_of_mem correct pk hIns L.level L.selector
    (L.selector_mem pk (List.get_mem _ _))
  have hI : instanceOfShape (weightKeyInput pk).1 = I := by cases I; rfl
  unfold rawWeightAddressAt weightWireChosen
  simp only [hI, h, L]
  split
  · rename_i both
    simp only [dite_eq_left both.1, dite_eq_left both.2]
    cases grid
    · simp only [Bool.false_eq_true, ite_false]
      split
      · simp only [matchingWireAt, WeightLocation.matchingWire, Fin.val_castLE, matchingWeightWire_val, matchingAddress]
      · rfl
    · simp only [ite_true]
      split
      · simp only [gridWireAt, WeightLocation.gridWire, Fin.val_castLE, gridWeightWire_val, gridAddress]
      · rfl
  · rename_i both
    by_cases hi : inv < selectorInvocationCount (C.pairing.elementLength .one (C.groupIndex I))
        (C.pairing.elementLength .two (C.groupIndex I)) ((weightLocations pk).get i).selector.matchingCap
    · have hb : ¬bit < WeightLocation.scalarWidth C I := fun h => both ⟨hi, h⟩
      simp only [dite_eq_left hi, dite_eq_right hb]
    · simp only [dite_eq_right hi]

abbrev WeightAddressInput := (Shape × RawSelector) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) × Bool
abbrev weightAddressEncoding : WeightAddressInput ↪ List Bool :=
  encProd (encProd shapeEncoding rawSelectorEncoding)
    (encProd (encProd encNat encNat) (encProd (encProd encNat (encProd encNat encNat)) encBool))

theorem computable_rawWeightAddressAt (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun q : WeightAddressInput => rawWeightAddressAt C q.1.1 q.2.1.1 q.2.1.2 q.1.2
      q.2.2.1.1 q.2.2.1.2.1 q.2.2.1.2.2 q.2.2.2) weightAddressEncoding encNat := by
  let q : ComputableInPolyTime (fun q : WeightAddressInput => q) weightAddressEncoding weightAddressEncoding := id'
  let shape := q.fst'.fst'
  let index := (computable_groupIndex C).comp shape
  let fields := computable_selectorFromRaw_fields ((computable_matrixSide C).comp shape) q.fst'.snd'
  let w := unary_to_binary.comp ((computable_pairingWidths valid.2.1).2.1.comp index)
  let ell := unary_to_binary.comp ((computable_weightPayloadWidth C valid).comp shape)
  let d := unary_to_binary.comp fields.digitBase
  let g := unary_to_binary.comp fields.grids
  let m := unary_to_binary.comp fields.matchings
  let off := q.snd'.fst'.fst'
  let base := q.snd'.fst'.snd'
  let inv := q.snd'.snd'.fst'.fst'
  let item := q.snd'.snd'.fst'.snd'.fst'
  let bit := q.snd'.snd'.fst'.snd'.snd'
  let grid := q.snd'.snd'.snd'
  let colW := binary_add' w w
  let matW := binary_add' colW colW
  let payload := binary_mul' ell (const 4)
  let maskEnd := binary_add' base (binary_mul' (binary_mul' (unary_to_binary.comp fields.triples) (const 3)) w)
  let matEnd := binary_add' maskEnd (binary_mul' (binary_mul' (binary_mul' ell g) d) matW)
  let residue := binary_mod' inv payload
  let quotient := binary_div' inv payload
  let payloadBit := binary_div' residue (const 4)
  let component := binary_mod' residue (const 4)
  let inner := binary_mod' component (const 2)
  let outer := binary_div' component (const 2)
  let gridOrdinal := binary_add' (binary_mul' (binary_add' (binary_mul' payloadBit g) item) d) (binary_div' quotient d)
  let matchOrdinal := binary_add' (binary_mul' (binary_add' (binary_mul' payloadBit m) item) d) (binary_mod' quotient d)
  let gridVal := binary_add' (binary_add' (binary_add' maskEnd (binary_mul' gridOrdinal matW))
    (binary_mul' (binary_add' (binary_mul' outer (const 2)) inner) w)) bit
  let matchVal := binary_add' (binary_add' (binary_add' matEnd (binary_mul' matchOrdinal colW)) (binary_mul' inner w)) bit
  let validInv := binary_lt' inv (binary_mul' (binary_mul' (const 4) ell) (binary_mul' d d))
  let h := (bool_and' validInv (binary_lt' bit w)).ite
    (grid.ite ((binary_lt' item g).ite gridVal off) ((binary_lt' item m).ite matchVal off)) off
  refine h.of_enc_eq fun a => congrArg encNat ?_
  simp only [rawWeightAddressAt, gridAddress, matchingAddress, MatricesWidth, MaskWidth, batchWidth_eq,
    Bilinear.weightedInvocations, pow_two, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]

def rawWeightAddress (C : Configuration) (p : PointerPrinterInput) (q : PointerCoordinates)
    (grid : Bool) : ℕ :=
  let off := p.1.2.2
  let key := p.1.1
  let loc := (rawSelectorAt C key q.1).getD (C.levels, ([], []))
  let xs := rawWeightLocations C key
  let ix := (rawLocateWeight xs loc).getD xs.length
  if ix < xs.length then
    rawWeightAddressAt C key.1 off (rawWeightStart C key p.2 ix) loc.2 q.2.1 q.2.2.1 q.2.2.2 grid
  else off

theorem computable_rawWeightAddress (C : Configuration) (valid : C.Valid) (grid : Bool) :
    ComputableInPolyTime (fun q : PointerPrinterInput × PointerCoordinates => rawWeightAddress C q.1 q.2 grid)
      (encProd pointerPrinterEncoding pointerCoordinatesEncoding) encNat := by
  let arg := fst pointerPrinterEncoding pointerCoordinatesEncoding
  let qs := snd pointerPrinterEncoding pointerCoordinatesEncoding
  let key := arg.fst'.fst'
  let off := arg.fst'.snd'.snd'
  let found := (computable_rawSelectorAt C).comp (key.prod qs.fst')
  let loc := (optionGetD rawWeightLocationEncoding).comp (found.prod (const (C.levels, ([], []))))
  let xs := (computable_rawWeightLocations C).comp key
  let len := (length_list rawWeightLocationEncoding).comp xs
  let foundIx := computable_rawLocateWeight.comp (xs.prod loc)
  let ix := (optionGetD encUnary).comp (foundIx.prod len)
  let start := (computable_rawWeightStart C valid).comp ((key.prod arg.snd').prod ix)
  let addr := (computable_rawWeightAddressAt C valid).comp
    ((key.fst'.prod loc.snd').prod ((off.prod start).prod (qs.snd'.prod (const grid))))
  exact ((unary_lt.comp (ix.prod len)).ite addr off).of_enc_eq fun q => by
    simp only [rawWeightAddress, Function.comp_apply, decide_eq_true_eq]

private theorem rawLocateWeight_terminal (pk : PublicKey C I) (t : ℕ) (S : RawSelector)
    (ht : C.levels ≤ t + 1) : rawLocateWeight (rawWeightLocations C (weightKeyInput pk)) (t, S) = none := by
  rw [rawWeightLocations_eq]
  apply List.find?_eq_none.mpr
  intro i hi yes
  have h := List.mem_range.mp hi
  rw [List.length_map] at h
  have eq : ((weightLocations pk).get ⟨i, h⟩).level.val = t := by
    have := congrArg Prod.fst (beq_iff_eq.mp yes)
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
      Option.map_some, Option.getD_some, WeightLocation.raw, List.get_eq_getElem] using this
  exact (Nat.not_lt_of_ge ht) (eq ▸ ((weightLocations pk).get ⟨i, h⟩).nextFits)

theorem rawWeightAddress_eq {P : PublicPlan C I} (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) {base : ℕ}
    (off : Fin (weightsEnd I (weightLocations pk) base)) (tape node inv item bit : ℕ) (grid : Bool) :
    rawWeightAddress C ((weightKeyInput pk, tape, off.val), base) (node, inv, item, bit) grid =
      (weightPointerWire pk off node inv item bit grid).val := by
  unfold rawWeightAddress weightPointerWire
  dsimp only
  rw [rawSelectorAt_eq]
  cases h : selectorAtPublic pk node with
  | none =>
    simp only [Option.map_none, Option.getD_none, bind, Option.bind_none]
    rw [rawLocateWeight_terminal pk _ _ (Nat.le_add_right ..), Option.getD_none, ite_eq_right (Nat.lt_irrefl _)]
  | some a =>
    rcases a with ⟨t, S⟩
    simp only [Option.map_some, Option.getD_some, bind, Option.bind_some]
    by_cases ht : t.val + 1 < C.levels
    · obtain ⟨i, hi⟩ := locateWeight_some pk h ht
      have hsel := locateWeight_found hi
      have ixFits : i.val < (rawWeightLocations C (weightKeyInput pk)).length := by
        rw [rawWeightLocations_eq, List.length_map]
        exact i.isLt
      simp only [guard, ht, ite_true, hi, Option.pure_def, Option.bind_some, Option.getD_some,
        rawLocateWeight_eq, Option.map_some, ite_eq_left ixFits, rawWeightStart_eq correct pk hIns]
      rw [← hsel.2]
      exact rawWeightAddressAt_eq correct pk hIns off i inv item bit grid
    · rw [rawLocateWeight_terminal pk _ _ (Nat.le_of_not_gt ht)]
      simp only [guard, ht, ite_false, Option.getD_none, ite_eq_right (Nat.lt_irrefl _)]
      rfl

def rawPointerWire (C : Configuration) (p : PointerPrinterInput) (R : RawPointer) : RawPointerWire :=
  let q := (R.1.getD 1 0, R.1.getD 2 0, R.1.getD 3 0, R.1.getD 4 0)
  if R.1.getD 0 0 = 0 then rawSeedPointerWire C p.1 q R.2
  else (rawWeightAddress C p q (R.1.getD 0 0 = 1), true)

theorem computable_rawPointerWire (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (fun q : PointerPrinterInput × RawPointer => rawPointerWire C q.1 q.2)
      (encProd pointerPrinterEncoding rawPointerEncoding) rawPointerWireEncoding := by
  let ctx := fst pointerPrinterEncoding rawPointerEncoding
  let r := snd pointerPrinterEncoding rawPointerEncoding
  let field (i : ℕ) := listGetD_binary (encA := encNat) 0 r.fst' (const i)
  let q := (field 1).prod ((field 2).prod ((field 3).prod (field 4)))
  let arg := ctx.prod q
  let seed := (computable_rawSeedPointerWire C).comp (ctx.fst'.prod (q.prod r.snd'))
  let grid := (computable_rawWeightAddress C valid true).comp arg
  let matching := (computable_rawWeightAddress C valid false).comp arg
  exact ((beq (field 0) (const 0)).ite seed
    (((beq (field 0) (const 1)).ite grid matching).prod (const true))).of_enc_eq fun a => by
      by_cases h : a.2.1.getD 0 0 = 0 <;> by_cases h' : a.2.1.getD 0 0 = 1 <;>
        simp only [rawPointerWire, Function.comp_apply, h, h', beq_iff_eq, decide_true, decide_false,
          ite_true, ite_false]


end Obfuscation.FE1.PublicWorkNetwork

end
