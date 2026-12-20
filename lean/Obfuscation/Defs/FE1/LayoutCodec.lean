module

public import Obfuscation.Defs.FE1.RoutedLayout
public import Obfuscation.Defs.FE1.WordParser

/-!
Provenance: new-here — `def:fe-scheme`, `lem:lengths` and `lem:routing`.
The routing uses a Beneš network [Ben64, Wak68], with the within-pair
edge following Valiant [Val76].

The functional key's layout payload starts with the requested arity, then
the routing word. Each position takes the same cell record,
predecessor ordinals and truth table as the routing printer wrote. The
routed output positions are recovered in order. The reader checks the
stored arity against the requested one as well as the layout's width,
indices and ordering.
-/

@[expose] public section

namespace Obfuscation.FE1

open Routing
open Turing.MultiTapeTM (Decoder)

def readGateWord {q : ℕ} (v : Position q) (word : List Bool) : Option (Gate v) := do
  let (argumentWord, rows) ← WordParser.readFrame word
  let arguments ← WordParser.readFramedList (WordParser.decodeCanonical Decoder.nat) argumentWord
  if h : arguments.length ≤ 6 ∧ rows.length = 2 ^ arguments.length then
    if valid : arguments.all (fun i => decide (i < (predecessors v).length)) = true ∧
        arguments.Pairwise (· < ·) then
      pure
        { arity := arguments.length
          arity_le := h.1
          inputs := fun i => ⟨arguments.get i,
            of_decide_eq_true (List.all_eq_true.mp valid.1 _ (arguments.get_mem i))⟩
          inOrder := fun i j hij => (List.pairwise_iff_get.mp valid.2) i j hij
          table := fun a => rows.getD (Cslib.BitString.equivFin _ a).val false }
    else none
  else none

def readCellWord {q N : ℕ} (v : Position q) : List Bool → Option (Cell N v)
  | [false, false] => some .zero
  | [false, true, bit] => some (.const bit)
  | true :: false :: word => do
      let n ← WordParser.decodeCanonical Decoder.nat word
      if h : n < N then pure (.input ⟨n, h⟩) else none
  | true :: true :: word => .gate <$> readGateWord v word
  | _ => none

/-- Undo the track/site numbering of an output position. -/
def readLayoutPosition (q n : ℕ) : Option (Position q) :=
  if h : n < D q * siteCount q then
    let index : Fin (D q * siteCount q) := ⟨n, h⟩
    some ⟨Track.ofNumber index.divNat, index.modNat⟩
  else none

/-- Read the whole `Routing.layoutWord`. Its enclosing frame in the key
is consumed by the caller. -/
def readLayoutWord (q N o : ℕ) (word : List Bool) : Option (Layout q N o) := do
  let (cellField, outputField) ← WordParser.readFrame word
  let cellWords ← WordParser.readFramedList some cellField
  let outputNumbers ← WordParser.readFramedList (WordParser.decodeCanonical Decoder.nat) outputField
  guard (cellWords.length = D q * siteCount q)
  let outputs ← outputNumbers.mapM (readLayoutPosition q)
  if h : outputs.length = o then
    let cells ← ((positions q).zip cellWords).foldlM (init := Array.replicate cellWords.length none)
      fun cells (v, word) => do
        let cell ← readCellWord (N := N) v word
        pure (storeCell cells v cell)
    pure ⟨readCell cells, fun i => outputs.get (Fin.cast h.symm i)⟩
  else none

def keyLayoutWord {q N : ℕ} (o : ℕ) (layout : Layout q N (routedArity o)) : List Bool :=
  WordParser.natWord o ++ Routing.layoutWord layout

def readKeyLayoutWord (q N o : ℕ) (word : List Bool) : Option (Layout q N (routedArity o)) := do
  let (requested, rest) ← WordParser.readNat word
  guard (requested = o)
  readLayoutWord q N (routedArity o) rest

end Obfuscation.FE1

end
