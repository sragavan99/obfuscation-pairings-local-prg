module

public import Obfuscation.Defs.FE1.Parameters
public import Obfuscation.Defs.FE1.RoutedLayout
public import Obfuscation.Defs.OpenPower.Formula

/-!
Provenance: new-here — `def:fe-scheme`, `lem:pattern-forms` and `lem:formula`.

The formula fit check uses the shared size bound s₀ from `lem:formula`.
The layout supplies the cell formulas and the connector-sharing definitions
give their emissions, including for the single routed output at requested
arity zero. The executable scheme uses the selected routing form, whereas the
setup paragraph of `sec:tools-matrix` lays the function out in the full form.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling OpenPower Sharing

variable {q ellP W h S₀ XLen : ℕ}

def scalarVertexCount (n h j : ℕ) : ℕ :=
  innerCount n j * (h + 1) ^ 3 + (h + 1) * connectorLeafCount n h j

def scalarVertexOrdinal (n h j : ℕ) : ScalarVertex n h j ≃ Fin (scalarVertexCount n h j) :=
  ((termIndex n h j).sumCongr finProdFinEquiv).trans finSumFinEquiv

abbrev Emission (q ellP W h S₀ : ℕ) :=
  EmissionTemplate (encodedBitCount q ellP W (h + 1)) (formulaPaddingIndex S₀) h (LocalVariables.JLoc q ellP W)

def emittedTemplates (q ellP W h S₀ : ℕ) : ℕ :=
  encodedBitCount q ellP W (h + 1) *
    (scalarCount (formulaPaddingIndex S₀) *
      scalarVertexCount (formulaPaddingIndex S₀) h (LocalVariables.JLoc q ellP W))

def emissionOrdinal (q ellP W h S₀ : ℕ) :
    Emission q ellP W h S₀ ≃ Fin (emittedTemplates q ellP W h S₀) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr finProdFinEquiv
    (scalarVertexOrdinal _ h _)).trans finProdFinEquiv)).trans finProdFinEquiv

def rawTemplates (q ellP W h : ℕ) : ℕ := (h + 1) * maskTypeCount q ellP W

def templateCount (q ellP W h S₀ : ℕ) : ℕ :=
  emittedTemplates q ellP W h S₀ + rawTemplates q ellP W h

def templateOrdinal (q ellP W h S₀ : ℕ) :
    Sharing.Template q ellP W h S₀ ≃ Fin (templateCount q ellP W h S₀) :=
  ((emissionOrdinal q ellP W h S₀).sumCongr finProdFinEquiv).trans finSumFinEquiv

def Instance.outputTypes {F : def_pairing} (I : Instance) (B : SPRG.Family) (c : ℚ)
    (C : Constants) (P : Theorem.PairingImplementation F) (jP : ℕ) : ℕ :=
  let ellP := I.drawBits B c C P jP
  let W := I.groupW B c C
  let S₀ := formulaCap ellP W (I.shareCount B c C)
  outputTypeCount (I.gridLog B c C) ellP W (I.sharingIndex B c C) S₀

def cellBitFormula {q ellP W h n o : ℕ} (layout : Routing.Layout q n o)
    (cell : SharingCell (Routing.M q)) (bit : Fin (encodedBitCount q ellP W (h + 1))) :
    def_formula (FormulaArity q ellP W (h + 1) n) :=
  let scalar := bit.divNat
  let description := scalarDescription layout (Routing.gridSite cell.1 cell.2) scalar
  cellFormula scalar description bit.modNat

/-- Build the cell formulas and fix their common public padding before reading any field coins. -/
def sharingForLayout {q ellP W h n o : ℕ} (S₀ : ℕ) (layout : Routing.Layout q n o) :
    Option (Sharing.SharingPublic q ellP W h S₀ (n + NB ellP)) := by
  classical
  let formulas := cellBitFormula (ellP := ellP) (W := W) (h := h) layout
  exact
    if fit : ∀ cell f, (formulas cell f).size ≤ S₀ ∧
        (formulas cell f).vertexCount ≤ formulaPaddingIndex S₀ + 2 then
      some ({ formula := formulas
              size_le := fun cell f => (fit cell f).1
              fits := fun cell f => (fit cell f).2 } :
        Sharing.SharingPublic q ellP W h S₀ (n + NB ellP))
    else none

end Obfuscation.FE1

end
