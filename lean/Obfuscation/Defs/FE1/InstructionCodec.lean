module

public import Obfuscation.Defs.FE1.Instructions
public import Obfuscation.Defs.FE1.WordParser

/-!
Provenance: new-here — `def:instruction-list` and `lem:lengths`.

The framing uses canonical binary naturals and length-framed lists of
public records. The tape offsets and node-local selector coordinates are
serialized alongside the bit pointers, so the encryptor need not build a
forest or examine output-matrix rows.
-/

@[expose] public section

namespace Obfuscation.FE1

open WordParser

def BitPointer.word : BitPointer → List Bool
  | .seed share type column address positive =>
      listWord natWord [0, share, type, column, address] ++ [positive]
  | .gridWeight node invocation grid bit => listWord natWord [1, node, invocation, grid, bit]
  | .matchingWeight node invocation matching bit => listWord natWord [2, node, invocation, matching, bit]

def BitPointer.read : WordParser BitPointer := fun word => do
  let (fields, rest) ← readList readNat word
  match fields with
  | [0, share, type, column, address] =>
      let (positive, rest) ← readBit rest
      pure (.seed share type column address positive, rest)
  | [1, node, invocation, grid, bit] => pure (.gridWeight node invocation grid bit, rest)
  | [2, node, invocation, matching, bit] => pure (.matchingWeight node invocation matching bit, rest)
  | _ => none

def BitProduct.word (P : BitProduct) : List Bool :=
  P.active :: listWord BitPointer.word P.pointers

def BitProduct.read : WordParser BitProduct := fun word => do
  let (active, rest) ← readBit word
  let (pointers, rest) ← readList BitPointer.read rest
  pure (⟨active, pointers⟩, rest)

def secondInstructionWord : Option BitProduct → List Bool
  | none => [false]
  | some product => true :: product.word

def readSecondInstruction : WordParser (Option BitProduct) := fun word => do
  let (present, rest) ← readBit word
  if present then
    let (product, rest) ← BitProduct.read rest
    pure (some product, rest)
  else pure (none, rest)

def SelectionInstructions.word (S : SelectionInstructions) : List Bool :=
  listWord natWord [S.node, S.matchingCap, S.grids, S.matchings, S.tapeStart,
    S.firstStart, S.secondStart, S.columnStart] ++ listWord natWord S.omissions.toList

def SelectionInstructions.read : WordParser SelectionInstructions := fun word => do
  let (shape, rest) ← readList readNat word
  let (omissions, rest) ← readList readNat rest
  match shape with
  | [node, cap, grids, matchings, start, first, second, columns] =>
    pure (⟨node, cap, grids, matchings, omissions.toArray, start, first, second, columns⟩, rest)
  | _ => none

def LevelInstructions.word (L : LevelInstructions) : List Bool :=
  natWord L.rowStart ++ listWord BitProduct.word L.first.toList ++
    listWord secondInstructionWord L.second.toList ++ listWord SelectionInstructions.word L.selectors

def LevelInstructions.read : WordParser LevelInstructions := fun word => do
  let (row, rest) ← readNat word
  let (first, rest) ← readList BitProduct.read rest
  let (second, rest) ← readList readSecondInstruction rest
  let (selectors, rest) ← readList SelectionInstructions.read rest
  pure (⟨first.toArray, second.toArray, row, selectors⟩, rest)

def InstructionList.word {k : ℕ} (L : InstructionList k) : List Bool :=
  natWord L.prefixWidth ++ listWord LevelInstructions.word (List.ofFn L.levels)

def InstructionList.read (k : ℕ) : WordParser (InstructionList k) := fun word => do
  let (prefixWidth, rest) ← readNat word
  let (levels, rest) ← readList LevelInstructions.read rest
  if correct : levels.length = k then
    pure (⟨fun i => levels.get (Fin.cast correct.symm i), prefixWidth⟩, rest)
  else none

end Obfuscation.FE1

end
