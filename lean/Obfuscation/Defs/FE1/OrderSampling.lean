module

public import Obfuscation.Defs.FE1.OrderForward
public import Obfuscation.Defs.FE1.Setup

/-!
Provenance: new-here — `lem:order`, `lem:modp-draw` and `def:fe-scheme`.

The exact-field endpoint fits the scheme's tape offsets with independently
uniform canonical residues. One selector uses source-level field draws
for its masks and receiving-level field draws for its matrices and columns.
The bounded scheme uses the same offsets with independent fair-bit words.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

abbrev orderDescriptionLaw (C : Configuration) (I : Instance) : PMF (C.LevelDescriptions I) :=
  independentLevelGroups C.pairing C.levels (C.groupIndex I)

def orderIndexLaw (C : Configuration) (I : Instance) :
    PMF (MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth) :=
  PMF.pi fun _ => (C.nativeGenerator I).indexLaw

/-- Give the existing bounded-word reader the canonical representative of each exact draw. -/
def exactScalarWords (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (ellP count : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Fin count → F.Scalar κ d)).map fun draws =>
    (List.finRange count).flatMap fun i => List.ofFn (pairingNatWord ellP (draws i).val)

def exactSelectorWords (F : def_pairing) (κ ellP : ℕ) (old next : F.Desc κ)
    (S : SelectionInstructions) : PMF (List Bool) :=
  (uniformBits (2 * S.digitWidth * S.triples)).bind fun shifts =>
    (exactScalarWords F κ old ellP (3 * S.triples)).bind fun masks =>
      (exactScalarWords F κ next ellP
        (selectorWeightDrawCount (SelectorPayloadLength F κ) S.digitBase S.grids S.matchings)).map fun weights =>
        List.ofFn shifts ++ masks ++ weights

/-- The per-choice number of bounded scalar words in one setup and encryption. -/
def PublicPlan.orderFieldDrawCount {C : Configuration} {I : Instance} (P : PublicPlan C I) : ℕ :=
  let L := SelectorPayloadLength C.pairing (C.groupIndex I)
  ∑ t : Fin C.levels, (P.quadScalarCount t + 6 +
    ((P.instructions.levels t).selectors.map fun node =>
      3 * node.triples + selectorWeightDrawCount L node.digitBase node.grids node.matchings).sum)

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

def exactSetupTail : PMF (List Bool) :=
  ((List.finRange C.levels).mapM fun t =>
    exactScalarWords C.pairing (C.groupIndex I) (S.groups t)
      (C.scalarTapeWidth I) (S.quadScalarCount t)).map List.flatten

def exactEncryptionTape : PMF (List Bool) :=
  (uniformBits S.plan.instructions.prefixWidth).bind fun leadingBits =>
    ((List.finRange C.levels).mapM fun t =>
      let instr := S.plan.instructions.levels t
      let current := S.groups t
      let next := if h : t.val + 1 < C.levels then S.groups ⟨t.val + 1, h⟩ else current
      (exactScalarWords C.pairing (C.groupIndex I) current (C.scalarTapeWidth I) 6).bind fun rows =>
        (instr.selectors.mapM (exactSelectorWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
          current next)).map fun nodes => rows ++ nodes.flatten).map fun levels =>
      List.ofFn leadingBits ++ levels.flatten

end SetupPlan

end Obfuscation.FE1

end
