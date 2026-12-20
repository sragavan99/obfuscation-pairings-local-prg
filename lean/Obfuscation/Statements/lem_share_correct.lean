module

public import Obfuscation.Defs.Sharing
public import Mathlib.Data.Finset.Card

/-!
Provenance: new-here — `lem:share-correct`.

On every tape the one global split sums to `X`. The sum over all shares and
formal positions of each middle atom gives its numerical value. For each
scalar, the two incidences of every edge cancel in the XOR over all term and
connector vertices. The surviving term sum is that scalar of `U₀ H₀ V₀`, and
back substitution yields the original formula bit. Each numerical or raw template
reserves at most six matrix slots, fixed by share, type and routing offset
independently of the data and cell. Its bit depends only on the actual
reads from those slots at the cell and its optional global input share bit.
-/

@[expose] public section

namespace Obfuscation.Statements

open scoped BigOperators

open ExpGarbling LocalVariables OpenPower Routing

/-- `lem:share-correct` gives exact recovery of every masked scalar and formula bit. -/
def lem_share_correct : Prop :=
  (∀ (n h j : ℕ) (pads : Fin (h + 1) → Sharing.TreeEdge (Sharing.connectorLeafCount n h j) → ZMod 2),
      (∑ v : Sharing.ScalarVertex n h j, ∑ u, Sharing.connectorIncidence u (pads u) v) = 0) ∧
    (∀ (q ellP W h S₀ : ℕ) (template : Sharing.Template q ellP W h S₀),
      let slots := Sharing.templateSlots template
      slots.card ≤ 6 ∧
        ∀ (XLen : ℕ) (data : Sharing.SharingPublic q ellP W h S₀ XLen) (cell : SharingCell (Routing.M q)),
          let reads := Sharing.templateOutputReads data cell template
          reads ⊆ slots.image (Sharing.templateSlotAt cell) ∧
          ∀ (leftX rightX : SharingInputShares XLen (h + 1))
            (leftOutput rightOutput : OutputMatrix (h + 1) (Sharing.outputTypeCount q ellP W h S₀) (Routing.M q)),
            (∀ r ∈ reads, Sharing.readTemplateOutput leftOutput r = Sharing.readTemplateOutput rightOutput r) →
            (∀ r, Sharing.templateInputRead data cell template = some r → leftX r.1 r.2 = rightX r.1 r.2) →
            Sharing.templateValue data leftX leftOutput cell template =
              Sharing.templateValue data rightX rightOutput cell template) ∧
    (∀ (q ellP W h S₀ XLen : ℕ) (data : Sharing.SharingPublic q ellP W h S₀ XLen)
        (X : def_bits XLen) (coins : SharingInputShares XLen h)
        (output : OutputMatrix (h + 1) (Sharing.outputTypeCount q ellP W h S₀) (Routing.M q)),
      let parts := Sharing.sharingInputSplit X coins
      (∀ i, (∑ u, parts u i) = Sharing.bitValue (X i)) ∧
      (∀ cell f i k,
        let atom := Sharing.sharingDescriptor data cell f i k
        let site := gridSite cell.1 cell.2
        let vars := fieldAssignment (Sharing.slotPrefixFits q ellP W h S₀) output site X
        (∑ u, ∑ t, Sharing.sharingMiddleAtom parts output site u t atom) = atom.eval vars) ∧
      ∀ cell f,
        let view := Sharing.def_sharing data X coins output
        Sharing.sharingRecombine view cell f = Sharing.sharingMaskedSystem data X output cell f ∧
        Sharing.sharingDecode view cell f = Sharing.sharingTranscript data X output cell f)

end Obfuscation.Statements

end
