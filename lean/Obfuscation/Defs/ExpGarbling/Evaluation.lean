module

public import Obfuscation.Defs.ExpGarbling.Basic

/-!
Provenance: new-here — `lem:exp-garbling-correct`.

The evaluator receives [B]₂ and one [d′]T for each scalar position. At a source
it reads the active label by testing powers against [0]T and [1]T. At a gate it
uses the colours of the already active input labels to select one row, pairs the
relevant entries of [B]₂ with g₁, and scales by the active raw words. It divides
out the pads and reads the resulting label bits by the same two equality tests.
The evaluator visits the full layout in its public order. The designated outputs are
their colours XOR the independently read output-mask bits. The Lean pairing
interface writes the groups additively, so pad removal is subtraction. The bit
reader compares the canonical encodings and gives false on any other power.
For an honest tape every source and mask read equals one of those two powers.
The same holds at a selected gate row after pad removal.
-/

@[expose] public section

namespace Obfuscation.ExpGarbling

open Routing

/-- Exactly the powers available to the exponent garbling evaluator. -/
structure OpenedTranscript (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (q ellP : ℕ) where
  powerB : Matrix (Fin 2) (Fin (wB ellP)) (F.Carrier .two κ d)
  scalars : Site q → Scalar q ellP → F.Carrier .target κ d

/-- The transcript supplied after opening the scalar powers. -/
def openedTranscript (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {q ellP : ℕ}
    (rawB : def_bits (NB ellP)) (exponents : Site q → Scalar q ellP → ℕ) :
    OpenedTranscript F κ d q ellP :=
  ⟨sentB F κ d rawB, scalarPowers F .target κ d exponents⟩

/-- Equality tests against the two known powers suffice to read the bit. -/
def readBit (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (z : F.Carrier .target κ d) : Bool :=
  let word := F.encode .target κ d z
  if word = F.encode .target κ d (bracketElement F .target κ d 0) then false
  else decide (word = F.encode .target κ d (bracketElement F .target κ d 1))

/-- Pair the selected two entries of [B]₂ with g₁ and scale by the raw label words. -/
def padPower (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {ellP : ℕ}
    (powerB : Matrix (Fin 2) (Fin (wB ellP)) (F.Carrier .two κ d))
    (lab : Label ellP) (col : Fin (wB ellP)) : F.Carrier .target κ d :=
  ∑ i, (wordValue (labelWord lab i) : F.Scalar κ d) •
    F.pairing κ d (F.generator .one κ d) (powerB i col)

def selectedRow {n : ℕ} (arity : n ≤ 6) (colours : def_bits n) : Fin 64 :=
  (colourCode colours).castLE (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) arity)

/-- Remove the active pads from one chosen row coordinate using only known labels and powers. -/
def gateBitPower (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {q ellP : ℕ}
    (opened : OpenedTranscript F κ d q ellP) {v : Position q} (g : Gate v)
    (active : (j : Fin g.arity) → Label ellP) (k : Fin (ellM ellP)) :
    F.Carrier .target κ d :=
  let colours := fun j => labelColour (active j)
  let row := selectedRow g.arity_le colours
  let scalar := opened.scalars v.site (scalarIndex v.track (.gate row k))
  scalar - ∑ j : Fin g.arity, padPower F κ d opened.powerB (active j)
    (padColumn (g.input j).useIndex (otherColourCode colours j) k)

/-- A local evaluation step, with the already read labels as its only changing input. -/
def decodeLabelStep (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {q n o ellP : ℕ}
    (layout : Layout q n o) (opened : OpenedTranscript F κ d q ellP)
    (known : Position q → Label ellP) (v : Position q) : Label ellP :=
  match layout.cell v with
  | .gate g => fun k => readBit F κ d
      (gateBitPower F κ d opened g (fun j => known (g.input j).position) k)
  | _ => fun k => readBit F κ d (opened.scalars v.site (scalarIndex v.track (.source k)))

/-- The active labels after processing the positions in the public topological order. -/
def decodeLabels (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {q n o ellP : ℕ}
    (layout : Layout q n o) (opened : OpenedTranscript F κ d q ellP) :
    Position q → Label ellP :=
  evaluatePositions (fun _ => false) (decodeLabelStep F κ d layout opened)

/-- Each output read removes the mask at its designated wire. -/
def decodeOutputs (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {q n o ellP : ℕ}
    (layout : Layout q n o) (opened : OpenedTranscript F κ d q ellP) : def_bits o :=
  let active := decodeLabels F κ d layout opened
  fun j =>
    let v := layout.output j
    labelColour (active v) ^^ readBit F κ d (opened.scalars v.site (scalarIndex v.track .mask))

end Obfuscation.ExpGarbling

end
