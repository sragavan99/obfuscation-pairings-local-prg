module

public import Obfuscation.Defs.Circuits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Foundations.Data.BitString.List

/-!
Provenance: new-here — `def:instruction-list`, `def:fe-scheme` and `lem:lengths`.
The parser reuses cslib's binary and delimited encodings.

The paper's framed records use canonical little-endian naturals and retain
the fixed-width group fields and tape segments. Decode one field at a time,
with an explicit failure if the input ends before the field. The count of
records in a list is checked against the remaining bits before parsing items.
-/

@[expose] public section

namespace Obfuscation.FE1

open Cslib.Encoding
open Turing.MultiTapeTM (Decoder)

/-- Read one value and return the unread suffix. -/
abbrev WordParser (α : Type) := List Bool → Option (α × List Bool)

namespace WordParser

/-- Read exactly the prescribed number of bits. -/
def readFixed (width : ℕ) : WordParser (def_bits width) := fun word =>
  let field := word.take width
  if field.length = width then
    some (Cslib.BitString.ofList width field, word.drop width)
  else none

def readBit : WordParser Bool
  | [] => none
  | bit :: rest => some (bit, rest)

/-- A frame must have its own delimiter even if it ends at the end of the input. -/
def readFrame : WordParser (List Bool) := fun word =>
  let field := undelimit word
  if word[2 * field.length]? = some false then
    some (field, dropDelimited word)
  else none

def natWord (n : ℕ) : List Bool :=
  delimit (encNat n)

/-- Use a cslib decoder and require the original word to be its canonical encoding. -/
def decodeCanonical {α : Type} {encode : α ↪ List Bool} (decoder : Decoder encode)
    (word : List Bool) : Option α := do
  let value := decoder.decode word
  guard (encode value = word)
  pure value

def readNat : WordParser ℕ := fun word => do
  let (field, rest) ← readFrame word
  let n ← decodeCanonical Decoder.nat field
  pure (n, rest)

/-- Read an entire cslib list of framed items, requiring a delimiter on every item. -/
def readFramedList {α : Type} (decodeItem : List Bool → Option α) (word : List Bool) :
    Option (List α) :=
  let rec readItems : ℕ → List Bool → List α → Option (List α)
    | _, [], items => some items.reverse
    | 0, _ :: _, _ => none
    | fuel + 1, rest, items => do
      let (field, rest) ← readFrame rest
      let item ← decodeItem field
      readItems fuel rest (item :: items)
  readItems word.length word []

/-- The count precedes the concatenated item encodings. Each item uses at least one bit. -/
def listWord {α : Type} (encodeItem : α → List Bool) (items : List α) : List Bool :=
  natWord items.length ++ items.flatMap encodeItem

/-- Read a count and then the indicated items. A forged count cannot cause more
item reads than there are bits following the count. -/
def readList {α : Type} (readItem : WordParser α) : WordParser (List α) := fun word => do
  let rec readItems : ℕ → List Bool → List α → Option (List α × List Bool)
    | 0, rest, items => some (items.reverse, rest)
    | count + 1, word, items => do
      let (item, rest) ← readItem word
      readItems count rest (item :: items)
  let (count, rest) ← readNat word
  guard (count ≤ rest.length)
  readItems count rest []

end WordParser

/-- Read a designated tape segment, extending a short tape with zero bits. -/
def tapeWord (width offset : ℕ) (word : List Bool) : def_bits width :=
  Cslib.BitString.ofList width (word.drop offset)

end Obfuscation.FE1

end
