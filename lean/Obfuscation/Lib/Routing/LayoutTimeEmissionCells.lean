module

public import Obfuscation.Lib.Routing.LayoutWrites
public import Obfuscation.Lib.Routing.LayoutTimeInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits

/-!
Outside Lean: cslib-frontier's multi-tape `Complexity.PolyTime.List`
(`reencodeList`, `bitsGetDWithInput`, `bitsAppend`), its `.List.Range` (`range_binary`),
`.Nat.Binary` (`binary_two_pow`, `binary_min_unary'`, `bitsToNat`),
`.BitString` (`mapToBitsWithInput`, `binary_to_unary_bounded`),
`.Plain` (`encoding_comp`), and `Internal.PolyTimeNatFrontends` (`binary_testBit`,
`unary_to_binary`). Uses `Mathlib.Data.Nat.Bits` (`Nat.testBit_bit_succ`),
`Mathlib.Data.Nat.BinaryRec` (`Nat.bit_lt_two_pow_succ_iff`, `Nat.testBit_bit_zero`),
and Lean's `List.ofFn_succ`, `List.ext_getElem` and `List.getElem_map`.

Checks the selected-cell encoding and certifies its extension to a full
predecessor truth table.
-/

public section

namespace Obfuscation.Routing

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Cell tag, original input index, selected ordinals, and little-endian truth table.
Zero and constant cells have a singleton truth table for table completion. -/
abbrev LayoutCellData := ℕ × ℕ × List ℕ × List Bool

abbrev encLayoutCellData : LayoutCellData ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd (encList encUnary) encBits))

abbrev zeroCellData : LayoutCellData := (0, 0, [], [false])

abbrev constCellData (bit : Bool) : LayoutCellData := (1, 0, [], [bit])

abbrev inputCellData (label : ℕ) : LayoutCellData := (2, label, [], [])

abbrev gateCellData (args : List ℕ) (table : List Bool) : LayoutCellData := (3, 0, args, table)

abbrev copyCellData (ordinal : ℕ) : LayoutCellData := gateCellData [ordinal] [false, true]

@[expose] def Cell.asLayoutData {q N : ℕ} {v : Position q} : Cell N v → LayoutCellData
  | .zero => zeroCellData
  | .const b => constCellData b
  | .input i => inputCellData i.val
  | .gate g =>
    gateCellData (List.ofFn fun i => (g.inputs i).val)
      ((List.range (2 ^ g.arity)).map fun r => g.table fun i => r.testBit i.val)

def encodedLayoutCell (data : LayoutCellData) : List Bool :=
  if data.1 = 0 then [false, false]
  else if data.1 = 1 then [false, true, data.2.2.2.getD 0 false]
  else if data.1 = 2 then [true, false] ++ encNat data.2.1
  else [true, true] ++ encGateData (data.2.2.1, data.2.2.2)

theorem encodedLayoutCell_polyTime : ComputableInPolyTime encodedLayoutCell encLayoutCellData encBits := by
  let e := encProd (encList encUnary) encBits
  let tag := fst encUnary (encProd encNat e)
  let payload := snd encUnary (encProd encNat e)
  let args := reencodeList payload.snd'.fst' unary_to_binary
  let table := payload.snd'.snd'
  have input : ComputableInPolyTime (fun d : LayoutCellData => encNat d.2.1) encLayoutCellData encBits :=
    encoding_comp payload.fst'
  have gate : ComputableInPolyTime
      (fun d : LayoutCellData => encGateData (d.2.2.1, d.2.2.2)) encLayoutCellData encBits :=
    encoding_comp (args.prod table)
  exact ite_decide (decide_eq' tag (const 0)) (const [false, false])
    (ite_decide (decide_eq' tag (const 1))
      (ComputableInPolyTime.bitsAppend (const [false, true]) (bitsCons (bitsGetDWithInput table (const 0) false) (const [])))
      (ite_decide (decide_eq' tag (const 2))
        (ComputableInPolyTime.bitsAppend (const [true, false]) input) (ComputableInPolyTime.bitsAppend (const [true, true]) gate)))

theorem encodedLayoutCell_eq {q N : ℕ} {v : Position q} (cell : Cell N v) :
    encodedLayoutCell cell.asLayoutData = cell.word := by
  cases cell <;> rfl

private def rowIndex (args : List ℕ) (r : ℕ) : ℕ :=
  ofBits (args.map r.testBit)

private theorem rowIndex_polyTime :
    ComputableInPolyTime (fun p : List ℕ × ℕ => rowIndex p.1 p.2)
      (encProd (encList encUnary) encNat) encNat := by
  let encIn := encProd (encList encUnary) encNat
  have test : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2.testBit p.2)
      (encProd encIn encUnary) encBool :=
    binary_testBit (fst encIn encUnary).snd' (snd encIn encUnary)
  exact bitsToNat.comp (mapToBitsWithInput (fst (encList encUnary) encNat) test)

private def extendRow (data : LayoutCellData) (r : ℕ) : Bool :=
  let table := data.2.2.2
  table.getD (min table.length (rowIndex data.2.2.1 r)) false

private theorem extendRow_polyTime :
    ComputableInPolyTime (fun p : LayoutCellData × ℕ => extendRow p.1 p.2)
      (encProd encLayoutCellData encNat) encBool := by
  let data := fst encLayoutCellData encNat
  let table := data.snd'.snd'.snd'
  let row := rowIndex_polyTime.comp (data.snd'.snd'.fst'.prod (snd encLayoutCellData encNat))
  exact bitsGetDWithInput table (binary_min_unary' (length_bits.comp table) row) false

def completeLayoutData (arity : ℕ) (data : LayoutCellData) : LayoutCellData :=
  if data.1 = 2 then data else
    let total := min arity 6
    gateCellData (List.range total) ((List.range (2 ^ total)).map (extendRow data))

theorem completeLayoutData_polyTime :
    ComputableInPolyTime (fun p : ℕ × LayoutCellData => completeLayoutData p.1 p.2)
      (encProd encUnary encLayoutCellData) encLayoutCellData := by
  let degree := fst encUnary encLayoutCellData
  let data := snd encUnary encLayoutCellData
  let total := unary_min.comp (degree.prod (const 6))
  have hCount : ComputableInPolyTime (fun p : ℕ × LayoutCellData => 2 ^ min p.1 6)
      (encProd encUnary encLayoutCellData) encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp total) (const 64)
      (fun p => Nat.pow_le_pow_right (by decide) (Nat.min_le_right p.1 6))
  have rows : ComputableInPolyTime
      (fun p : ℕ × LayoutCellData => (List.range (2 ^ min p.1 6)).map (extendRow p.2))
      (encProd encUnary encLayoutCellData) encBits := by
    let ctx := encProd encUnary encLayoutCellData
    exact mapToBitsWithInput (range_binary.comp hCount)
      (extendRow_polyTime.comp ((data.comp (fst ctx encNat)).prod (snd ctx encNat)))
  exact ite_decide (decide_eq' data.fst' (const 2)) data
    ((const 3).prod ((const 0).prod ((range.comp total).prod rows)))

private theorem ofBits_lt_power (bs : List Bool) : ofBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    change Nat.bit b (ofBits bs) < 2 ^ (bs.length + 1)
    exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem ofBits_testBit (bs : List Bool) (i : ℕ) (hi : i < bs.length) :
    (ofBits bs).testBit i = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero b (ofBits bs)
    | succ i =>
      change (Nat.bit b (ofBits bs)).testBit (i + 1) = bs[i]'(by simpa using hi)
      rw [Nat.testBit_bit_succ]
      exact ih i (by simpa using hi)

private theorem extendRow_gate {q : ℕ} {v : Position q} (g : Gate v) (r : ℕ) :
    extendRow ((Cell.gate g : Cell 0 v).asLayoutData) r =
      g.table (fun i => r.testBit (g.inputs i).val) := by
  unfold extendRow Cell.asLayoutData rowIndex
  let args := (List.ofFn fun i : Fin g.arity => (g.inputs i).val).map r.testBit
  have hArg : args.length = g.arity := by simp [args]
  have h := ofBits_lt_power args
  rw [hArg] at h
  change (((List.range (2 ^ g.arity)).map
      (fun t => g.table (fun i => t.testBit i.val))).getD
      (min _ (ofBits args)) false) = _
  simp only [List.length_map, List.length_range, Nat.min_eq_right h.le]
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]
  congr 1
  funext i
  rw [ofBits_testBit args i.val (by simpa only [hArg] using i.isLt)]
  simp [args]

theorem ofFn_val_eq_range (n : ℕ) : List.ofFn (fun i : Fin n => i.val) = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem completeLayoutData_eq {q N : ℕ} {v : Position q} (cell : Cell N v)
    (bound : (predecessors v).length ≤ 6) :
    completeLayoutData (predecessors v).length cell.asLayoutData =
      (completeCell cell).asLayoutData := by
  cases cell with
  | zero =>
    have eval : extendRow zeroCellData = fun _ => false := funext fun _ => rfl
    simp [completeLayoutData, completeCell, Cell.asLayoutData, bound, ofFn_val_eq_range, eval]
  | const bit =>
    have eval : extendRow (constCellData bit) = fun _ => bit := funext fun _ => rfl
    simp [completeLayoutData, completeCell, Cell.asLayoutData, bound, ofFn_val_eq_range, eval]
  | input label =>
    simp [completeLayoutData, completeCell, Cell.asLayoutData, bound]
  | gate g =>
    simp only [completeLayoutData, Cell.asLayoutData, show ¬ (3 : ℕ) = 2 by decide, ite_false,
      Nat.min_eq_left bound, completeCell, dite_eq_left bound, id_eq, ofFn_val_eq_range]
    congr 1
    apply List.map_congr_left
    intro r _
    exact extendRow_gate g r

end Obfuscation.Routing

end
