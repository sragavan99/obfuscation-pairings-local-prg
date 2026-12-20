module

public import Obfuscation.Defs.FE1.Groups

/-!
Provenance: new-here — `lem:group-params`.

The order constants and order hypothesis are those of PairingImplementation.
The k draws in levelGroupLaw have the product of the generator's exact
laws. The order bounds hold throughout the support of one draw.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1

/-- `lem:group-params` bounds each group order in the support of setup. -/
def lem_group_params : Prop :=
  ∀ {F : def_pairing} (P : Theorem.PairingImplementation F) (B : SPRG.Family)
    (c : ℚ) (C : Constants) (I : Instance) (jP : ℕ),
    P.Valid → I.Valid B c C → 6 ≤ jP →
    let W := I.groupW B c C
    let κ := I.groupParameter B c C P jP
    let M := I.matrixWidth B c C
    let Pp := I.orderBits B c C P jP
    levelGroupLaw P I B c C jP = independentLevelGroups F (levelCount B) κ ∧
    32 ≤ W ∧
      ∀ d ∈ (F.setup κ).support,
        let p := F.order κ d
        (2 : ℝ) * (W : ℝ) ^ (4 * jP) ≤ Real.logb 2 p ∧
        (2 : ℝ) * (κ : ℝ) ^ (1 / (jP : ℝ)) ≤ Real.logb 2 p ∧
        4 * M < p ∧ p < 2 ^ Pp

end Obfuscation.Statements

end
