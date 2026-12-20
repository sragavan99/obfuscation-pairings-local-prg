module

public import Obfuscation.Lib.FE1.PaddedDecryptFrames
public import Obfuscation.Defs.FE1.LayoutCodec
public import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
import Obfuscation.Lib.FE1.ScalarArithmeticCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's `binary_min_unary'`, `binary_two_pow`,
`allWithInput`, `listGetDWithInput`, `optionMapWithInput` and the Boolean
composition laws. Mathlib supplies the list pairwise and indexing laws.
Checks exact polynomial-time parsing of encoded layout cells and gates,
including predecessor ordinals, canonical indices and complete truth tables.
-/

public noncomputable section

namespace Obfuscation.FE1

open Routing Turing.MultiTapeTM ComputableInPolyTime

private def rawGateIncreasing (args : List ℕ) : Bool :=
  (List.range args.length).all fun i => (List.range args.length).all fun j =>
    if i < j then decide (args.getD i 0 < args.getD j 0) else true

private theorem rawGateIncreasing_eq (args : List ℕ) :
    rawGateIncreasing args = true ↔ args.Pairwise (· < ·) := by
  simp only [rawGateIncreasing, List.all_eq_true, List.mem_range, List.pairwise_iff_get]
  constructor
  · intro h i j hij
    have adj := h i.val i.isLt j.val j.isLt
    change args[i.val] < args[j.val]
    simpa only [ite_eq_left (show i.val < j.val from hij), decide_eq_true_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.getD_some] using adj
  · intro h i hi j hj
    split
    · rename_i hlt
      have hit : args[i] < args[j] := h ⟨i, hi⟩ ⟨j, hj⟩ hlt
      simpa only [decide_eq_true_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj, Option.getD_some] using hit
    · rfl

private theorem rawGateIncreasing_polyTime :
    ComputableInPolyTime rawGateIncreasing (encList encNat) encBool := by
  let args := encList encNat
  let withI := encProd args encUnary
  let withJ := encProd withI encUnary
  let a := (fst withI encUnary).fst'
  let i := (fst withI encUnary).snd'
  let j := snd withI encUnary
  have hI := listGetDWithInput a i 0
  have hJ := listGetDWithInput a j 0
  have pair : ComputableInPolyTime (fun x : (List ℕ × ℕ) × ℕ =>
      if x.1.2 < x.2 then decide (x.1.1.getD x.1.2 0 < x.1.1.getD x.2 0) else true)
      withJ encBool := ite_decide (unary_lt' i j) (binary_lt' hI hJ) (const true)
  have row := allWithInput (test := fun (p : List ℕ × ℕ) j =>
      if p.2 < j then decide (p.1.getD p.2 0 < p.1.getD j 0) else true)
    (range.comp ((length_list encNat).comp (fst args encUnary))) pair
  exact allWithInput (test := fun (args : List ℕ) i => (List.range args.length).all fun j =>
      if i < j then decide (args.getD i 0 < args.getD j 0) else true)
    (range.comp (length_list encNat)) row

private def rawGateAccept (degree : ℕ) (args : List ℕ) (rows : List Bool) : Bool :=
  decide (args.length ≤ 6) && decide (rows.length = 2 ^ args.length) &&
    args.all (fun i => decide (i < degree)) && rawGateIncreasing args

private theorem rawGateAccept_eq (degree : ℕ) (args : List ℕ) (rows : List Bool) :
    rawGateAccept degree args rows = true ↔
      (args.length ≤ 6 ∧ rows.length = 2 ^ args.length) ∧
        args.all (fun i => decide (i < degree)) = true ∧ args.Pairwise (· < ·) := by
  simp only [rawGateAccept, Bool.and_eq_true, decide_eq_true_eq, rawGateIncreasing_eq]
  tauto

private abbrev RawGateFields := ℕ × List ℕ × List Bool
private abbrev RawGateFieldsEncoding := encProd encUnary (encProd (encList encNat) encBits)

private theorem rawGateAccept_polyTime :
    ComputableInPolyTime (fun p : RawGateFields => rawGateAccept p.1 p.2.1 p.2.2) RawGateFieldsEncoding encBool := by
  let h := id' (encIn := RawGateFieldsEncoding)
  let len := (length_list encNat).comp h.snd'.fst'
  have hLen := unary_le' len (const 6)
  have hRows := decide_eq' (unary_to_binary.comp (length_bits.comp h.snd'.snd')) (binary_two_pow.comp len)
  have lt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1)) (encProd encUnary encNat) encBool :=
    binary_lt' (snd encUnary encNat) (unary_to_binary.comp (fst encUnary encNat))
  have hBound := allWith lt h.fst' h.snd'.fst'
  have hIncr := rawGateIncreasing_polyTime.comp h.snd'.fst'
  exact bool_and.comp ((bool_and.comp ((bool_and.comp (hLen.prod hRows)).prod hBound)).prod hIncr)

private def rawGateFinish (p : RawGateFields) : Option LayoutCellData :=
  if rawGateAccept p.1 p.2.1 p.2.2 then
    some (gateCellData (p.2.1.map (min p.1)) p.2.2)
  else none

private theorem rawGateFinish_polyTime :
    ComputableInPolyTime rawGateFinish RawGateFieldsEncoding (encSilentOption encLayoutCellData) := by
  let h := id' (encIn := RawGateFieldsEncoding)
  let p := fst RawGateFieldsEncoding encNat
  have args := mapWithInput (f := fun p a => min p.1 a) h.snd'.fst'
    (binary_min_unary' p.fst' (snd RawGateFieldsEncoding encNat))
  have result := (optionSome encLayoutCellData).comp
    ((const 3).prod ((const 0).prod (args.prod h.snd'.snd')))
  exact rawGateAccept_polyTime.ite' result (const none)

private def readRawGate (degree : ℕ) (word : List Bool) : Option LayoutCellData := do
  let (args, rows) ← WordParser.readFrame word
  let args ← WordParser.readFramedList (WordParser.decodeCanonical Decoder.nat) args
  rawGateFinish (degree, args, rows)

private theorem readRawGate_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => readRawGate p.1 p.2)
      (encProd encUnary encBits) (encSilentOption encLayoutCellData) := by
  let input := encProd encUnary encBits
  let pieces := encProd encBits encBits
  let context := encProd input pieces
  let h := id' (encIn := context)
  have readArgs := (WordParser.computable_readFramedListCanonical Decoder.nat).comp h.snd'.fst'
  let a := (fst context (encList encNat)).fst'.fst'
  let rows := (fst context (encList encNat)).snd'.snd'
  let args := snd context (encList encNat)
  apply WordParser.computable_bindOption (WordParser.computable_readFrame.comp (snd encUnary encBits))
  exact WordParser.computable_bindOption readArgs (rawGateFinish_polyTime.comp (a.prod (args.prod rows)))

private theorem rawGateFinish_eq {q N : ℕ} (v : Position q) (args : List ℕ) (rows : List Bool)
    (h : args.length ≤ 6 ∧ rows.length = 2 ^ args.length)
    (valid : args.all (fun i => decide (i < (predecessors v).length)) = true ∧ args.Pairwise (· < ·)) :
    rawGateFinish ((predecessors v).length, args, rows) = some ((Cell.gate
      { arity := args.length
        arity_le := h.1
        inputs := fun i => ⟨args.get i,
          of_decide_eq_true (List.all_eq_true.mp valid.1 _ (args.get_mem i))⟩
        inOrder := fun _ _ hij => (List.pairwise_iff_get.mp valid.2) _ _ hij
        table := fun a => rows.getD (Cslib.BitString.equivFin _ a).val false } : Cell N v).asLayoutData) := by
  have accept := (rawGateAccept_eq (predecessors v).length args rows).mpr ⟨h, valid⟩
  have hArgs : args.map (min (predecessors v).length) = args := by
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left fun a ha => min_eq_right (of_decide_eq_true (List.all_eq_true.mp valid.1 a ha)).le
  have getArgs : (List.ofFn fun j : Fin args.length => args.get j) = args := List.ofFn_get _
  have getRows : (List.range (2 ^ args.length)).map (fun r =>
      rows.getD (Cslib.BitString.equivFin args.length (fun i => r.testBit i.val)).val false) = rows := by
    apply List.ext_getElem
    · simpa using h.2.symm
    · intro i hi hiRows
      rw [List.getElem_map, List.getElem_range]
      have iLt : i < 2 ^ args.length := h.2 ▸ hiRows
      have val : (Cslib.BitString.equivFin args.length (fun j => i.testBit j.val)).val = i :=
        ScalarArithmetic.val_pairingNatWord iLt
      rw [val, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiRows, Option.getD_some]
  simp only [rawGateFinish, accept, ite_true, hArgs, Cell.asLayoutData, getArgs, getRows]

private theorem readRawGate_eq {q N : ℕ} (v : Position q) (word : List Bool) :
    readRawGate (predecessors v).length word =
      (readGateWord v word).map (fun gate => (Cell.gate gate : Cell N v).asLayoutData) := by
  unfold readRawGate readGateWord
  cases head : WordParser.readFrame word with
  | none => rfl
  | some fields =>
    rcases fields with ⟨argWord, rows⟩
    simp only [bind, Option.bind_some]
    cases a : WordParser.readFramedList (WordParser.decodeCanonical Decoder.nat) argWord with
    | none => rfl
    | some args =>
      simp only [Option.bind_some]
      by_cases hs : args.length ≤ 6 ∧ rows.length = 2 ^ args.length
      · rw [dite_eq_left hs]
        by_cases hv : args.all (fun i => decide (i < (predecessors v).length)) = true ∧ args.Pairwise (· < ·)
        · rw [dite_eq_left hv]
          exact rawGateFinish_eq v args rows hs hv
        · rw [dite_eq_right hv]
          have bad : rawGateAccept (predecessors v).length args rows = false :=
            Bool.eq_false_iff.mpr (fun h => hv ((rawGateAccept_eq _ _ _).mp h).2)
          simp only [rawGateFinish, bad, Bool.false_eq_true, ite_false, Option.map_none]
      · rw [dite_eq_right hs]
        have bad : rawGateAccept (predecessors v).length args rows = false :=
          Bool.eq_false_iff.mpr (fun h => hs ((rawGateAccept_eq _ _ _).mp h).1)
        simp only [rawGateFinish, bad, Bool.false_eq_true, ite_false, Option.map_none]

private def rawInputCell (width : ℕ) (word : List Bool) : Option LayoutCellData := do
  let label ← WordParser.decodeCanonical Decoder.nat word
  if label < width then some (inputCellData label) else none

private theorem rawInputCell_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => rawInputCell p.1 p.2)
      (encProd encUnary encBits) (encSilentOption encLayoutCellData) := by
  let base := encProd encUnary encBits
  let width := (fst base encNat).fst'
  let label := snd base encNat
  let test := binary_lt' label (unary_to_binary.comp width)
  let result := (optionSome encLayoutCellData).comp
    ((const 2).prod (label.prod ((const []).prod (const []))))
  exact WordParser.computable_bindOption
    ((WordParser.computable_decodeCanonical Decoder.nat).comp (snd encUnary encBits))
    (ite_decide test result (const none))

def readRawDecryptCell (width degree : ℕ) : List Bool → Option LayoutCellData
  | [false, false] => some zeroCellData
  | [false, true, bit] => some (constCellData bit)
  | true :: false :: word => rawInputCell width word
  | true :: true :: word => readRawGate degree word
  | _ => none

theorem readRawDecryptCell_eq {q N : ℕ} (v : Position q) (word : List Bool) :
    readRawDecryptCell N (predecessors v).length word = (readCellWord (N := N) v word).map Cell.asLayoutData := by
  match word with
  | true :: false :: tail =>
    simp only [readRawDecryptCell, rawInputCell, readCellWord]
    cases head : WordParser.decodeCanonical Decoder.nat tail with
    | none => simp only [bind, Option.bind_none, Option.map_none]
    | some n =>
      simp only [bind, Option.bind_some]
      by_cases h : n < N <;> simp only [h, ite_true, dite_true, ite_false, dite_false,
        Option.map_some, Option.map_none, Option.pure_def, Cell.asLayoutData]
  | true :: true :: tail => exact (readRawGate_eq (N := N) v tail).trans (by
    change (readGateWord v tail).map (fun gate => (Cell.gate gate : Cell N v).asLayoutData) =
      ((readGateWord v tail).map Cell.gate).map Cell.asLayoutData
    simp only [Option.map_map, Function.comp_def])
  | [] | [false] | [true] | [false, false] | [false, true] | [false, true, _]
    | false :: false :: _ :: _ | false :: true :: _ :: _ :: _ => rfl

abbrev RawDecryptCellInput := (ℕ × ℕ) × List Bool
abbrev RawDecryptCellInputEncoding := encProd (encProd encUnary encUnary) encBits

private def rawCellFromParts (p : RawDecryptCellInput) : Option LayoutCellData :=
  let word := p.2
  let tail := word.drop 2
  if 2 ≤ word.length then
    if word.getD 0 false then
      if word.getD 1 false then readRawGate p.1.2 tail else rawInputCell p.1.1 tail
    else if word.getD 1 false then
      if word.length = 3 then some (constCellData (word.getD 2 false)) else none
    else if word.length = 2 then some zeroCellData else none
  else none

private theorem rawCellFromParts_eq (p : RawDecryptCellInput) :
    rawCellFromParts p = readRawDecryptCell p.1.1 p.1.2 p.2 := by
  rcases p with ⟨p, word⟩
  match word with
  | [] | [_] | [false, false] | [false, true] | [false, true, _]
    | false :: false :: _ :: _ | false :: true :: _ :: _ :: _
    | true :: false :: _ | true :: true :: _ => simp [rawCellFromParts, readRawDecryptCell]

theorem computable_readRawDecryptCell :
    ComputableInPolyTime (fun p : RawDecryptCellInput => readRawDecryptCell p.1.1 p.1.2 p.2)
      RawDecryptCellInputEncoding (encSilentOption encLayoutCellData) := by
  let h := id' (encIn := RawDecryptCellInputEncoding)
  let len := length_bits.comp h.snd'
  let tail := bitsDropWithInput h.snd' (const 2)
  let first := bitsGetDWithInput h.snd' (const 0) false
  let second := bitsGetDWithInput h.snd' (const 1) false
  let bit := bitsGetDWithInput h.snd' (const 2) false
  have literal : ComputableInPolyTime (fun b => some (constCellData b)) encBool (encSilentOption encLayoutCellData) :=
    of_finite _
  have gate := readRawGate_polyTime.comp (h.fst'.snd'.prod tail)
  have source := rawInputCell_polyTime.comp (h.fst'.fst'.prod tail)
  have machine := (unary_le' (const 2) len).ite' (first.ite' (second.ite' gate source)
    (second.ite' ((decide_eq' len (const 3)).ite' (literal.comp bit) (const none))
      ((decide_eq' len (const 2)).ite' (const (some zeroCellData)) (const none)))) (const none)
  refine machine.of_enc_eq fun p => congrArg _ ?_
  rw [← rawCellFromParts_eq]
  simp only [rawCellFromParts, Function.comp_apply, decide_eq_true_eq]

end Obfuscation.FE1

end
