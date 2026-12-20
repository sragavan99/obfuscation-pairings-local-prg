module

public import Obfuscation.Defs.FE1.LayoutCodec

/-!
Provenance: new-here — framing checks for `def:instruction-list`, `def:fe-scheme`,
`lem:lengths` and `lem:routing`.

The checks cover truncated fields, noncanonical numerals and the bound on
the number of reads from a malformed counted list. The layout fixture
exercises output order and rejects malformed predecessor and table records.
-/

@[expose] public section

namespace Obfuscation.FE1

open Cslib.Encoding (delimit)
open Turing.MultiTapeTM (Decoder)
open WordParser

example : readFrame (delimit [true, false] ++ [true]) = some ([true, false], [true]) := by
  decide

example : readFrame [true, false, true] = none := by
  decide

example : readNat (natWord 64 ++ [true]) = some (64, [true]) := by
  decide

example : readNat (delimit [true, false]) = none := by
  decide

example : readList readBit (listWord (fun bit => [bit]) [true, false] ++ [true]) =
    some ([true, false], [true]) := by
  decide

-- A count that cannot fit fails even when the item parser would never fail.
example : (readList (fun word => some (true, word)) (natWord 7 ++ [false])).isNone = true := by
  decide

example : (readFixed 2 [true]).isNone = true := by
  decide

example : List.ofFn (tapeWord 3 1 [false, true]) = [true, false, false] := by
  decide

private def layoutFixture : Routing.Layout 1 1 2 where
  cell v := if v.number.val = 1 then .input 0 else .zero
  output i := if i.val = 0 then ⟨.incoming 0 1, 3⟩ else ⟨.computation, 0⟩

private def selectedLayoutWord := Routing.layoutWord layoutFixture

set_option maxRecDepth 4096 in
example : (readLayoutWord 1 1 2 selectedLayoutWord).map Routing.layoutWord =
    some selectedLayoutWord := by
  decide

set_option maxRecDepth 4096 in
example : (readLayoutWord 1 1 1 selectedLayoutWord).isNone = true := by
  decide

example : (readGateWord (q := 1) ⟨.computation, 0⟩
    (Routing.encGateData ([0, 0], [false, true, false, true]))).isNone = true := by
  have frame : readFrame (Routing.encGateData ([0, 0], [false, true, false, true])) =
      some ([false, false], [false, true, false, true]) := by decide
  have args : readFramedList (decodeCanonical Decoder.nat) [false, false] =
      some [0, 0] := by decide
  simp [readGateWord, frame, args]

example : (readGateWord (q := 1) ⟨.computation, 0⟩
    (Routing.encGateData ([0, 1], [false, true, false]))).isNone = true := by
  decide

private def gateSite : Routing.Position 1 := ⟨.computation, 0⟩

example : (readGateWord gateSite (Routing.encGateData ([0, 1], [false, true, false, false]))).map
    (fun gate => gate.table (fun i => i.val == 0)) = some true := by
  have frame : readFrame (Routing.encGateData ([0, 1], [false, true, false, false])) =
      some ([false, true, true, false], [false, true, false, false]) := by decide
  have args : readFramedList (decodeCanonical Decoder.nat) [false, true, true, false] =
      some [0, 1] := by decide
  have width : (Routing.predecessors gateSite).length = 2 := by
    simp [Routing.predecessors, Routing.predecessorTable, Routing.incidentOrder,
      gateSite, Routing.twoPorts]
    split <;> rfl
  have row : (Cslib.BitString.equivFin 2 (fun i => i.val == 0)).val = 1 := by decide
  simp [readGateWord, frame, args, width, row]

end Obfuscation.FE1

end
