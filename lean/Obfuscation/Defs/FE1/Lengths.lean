module

public import Obfuscation.Defs.FE1.Digits
public import Obfuscation.Defs.FE1.Parameters

/-!
Provenance: new-here — `lem:lengths`.

These bounds count the unpadded bit strings. Selector lengths read the node's
digit exponent and use the shared field draw count. Group descriptions and the
two group-element fields have the pairing encoding widths. Framing
for the parameters, instructions and layout is measured in the actual
scheme encoding. The field counts include three masks for each omission.
-/

@[expose] public section

namespace Obfuscation.FE1

open Obfuscation.Theorem (LevelCounts SelectionCounts)

/-- A selector's count record together with its shift width from the node. -/
structure SelectionLengthCounts extends SelectionCounts where
  digitWidth : ℕ

/-- The length inputs determined by the public construction at each level.
The selection data record the payload length, grid count, digit base,
matching count and digit width. -/
structure LengthChoice (levels : ℕ) where
  levelCounts : Fin levels → LevelCounts
  omissions : Fin levels → ℕ
  selectionCounts : Fin levels → List SelectionLengthCounts

namespace LengthChoice

variable {levels : ℕ} (choice : LengthChoice levels)

/-- An omission is a triple of a grid, a matching and the node that contains them. -/
def selectionOmissions (node : SelectionCounts) : ℕ :=
  node.products * node.columnWidth

def keyColumnsAt (M emittedTemplates scalarPositions : ℕ) (level : Fin levels) : ℕ :=
  if level.val = 0 then
    (emittedTemplates + scalarPositions) * M ^ 2
  else
    let previous : Fin levels := ⟨level.val - 1, (Nat.sub_le _ _).trans_lt level.isLt⟩
    ((choice.selectionCounts previous).map fun node =>
      selectorKeyColumnCount node.copies node.depthWidth (selectionOmissions node.toSelectionCounts)).sum

def selectionTapeBits (ellP : ℕ) (node : SelectionLengthCounts) : ℕ :=
  2 * node.digitWidth * selectionOmissions node.toSelectionCounts +
    ellP * selectorWeightDrawCount node.copies node.depthWidth node.products node.columnWidth

def publicKeyBound (parameters instructions shares tapeWiringWidth ellG ell₁ ell₂ : ℕ) : ℕ :=
  parameters + shares * tapeWiringWidth + instructions +
    ∑ level : Fin levels,
      let counts := choice.levelCounts level
      ellG + (6 + 6 * counts.firstList + 4 * counts.secondList) * ell₁ +
        (2 * counts.firstList + 2 * counts.secondList) * ell₂

def functionalKeyBound (publicKey layout ell₂ : ℕ) : ℕ :=
  publicKey + layout + 3 * ell₂ * ∑ level : Fin levels, (choice.levelCounts level).keyColumns

def ciphertextBound (wB ell₁ ell₂ : ℕ) : ℕ :=
  2 * wB * ell₂ +
    ∑ level : Fin levels,
      let counts := choice.levelCounts level
      let omitted := choice.omissions level
      (3 + 3 * counts.firstList + 2 * counts.secondList - 2 * omitted) * ell₁ +
        (counts.secondList - omitted) * ell₂

def encryptTapeBound (n nB shares types M seedTapeWidth ellP : ℕ) : ℕ :=
  nB + (shares - 1) * (n + nB) + shares * types * M * seedTapeWidth + 6 * levels * ellP +
    3 * ellP * (∑ level : Fin levels, choice.omissions level) +
    ∑ level : Fin levels, ((choice.selectionCounts level).map (selectionTapeBits ellP)).sum

end LengthChoice

end Obfuscation.FE1

end
