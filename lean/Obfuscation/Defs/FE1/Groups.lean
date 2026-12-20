module

public import Obfuscation.Defs.FE1.Parameters
public import CslibFrontier.Probability.Product

/-!
Provenance: new-here — `lem:group-params`.

The k groups are drawn independently at the common index κ. Setup reads
the PairingImplementation on each level's tape. The joint law of
those draws is compared with the product of the generator's exact laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

def groupsOnTape {F : def_pairing} (P : Theorem.PairingImplementation F) (k κ : ℕ)
    (tapes : Fin k → def_bits (P.setupCircuit κ).coins) : Fin k → F.Desc κ :=
  fun t => P.setupDescription κ (tapes t)

/-- One independent draw from the specified group law at each level. -/
def independentLevelGroups (F : def_pairing) (k κ : ℕ) : PMF (Fin k → F.Desc κ) := by
  letI : Finite (F.Desc κ) := Finite.of_injective (F.encodeDesc κ) (F.format κ).encodeDesc_injective
  exact Cslib.Probability.PMF.pi fun _ => F.setup κ

def levelGroupLaw {F : def_pairing} (P : Theorem.PairingImplementation F)
    (I : Instance) (B : SPRG.Family) (c : ℚ) (C : Constants) (jP : ℕ) :
    PMF (Fin (levelCount B) → F.Desc (I.groupParameter B c C P jP)) :=
  let κ := I.groupParameter B c C P jP
  (Cslib.Probability.PMF.uniformOfFintype
    (Fin (levelCount B) → def_bits (P.setupCircuit κ).coins)).map
      (groupsOnTape P (levelCount B) κ)

end Obfuscation.FE1

end
