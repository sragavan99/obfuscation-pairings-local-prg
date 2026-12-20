module

public import Obfuscation.Defs.FE1.Groups
public import Obfuscation.Defs.FE1.ModPDraw
public import Cslib.Probability.StatisticalDistance

/-!
Provenance: standard — `lem:modp-draw`. See Boneh–Shoup, Example 3.2 for the general bound.

The two bounds are over cslib's statistical distance on finite laws.
The uniform comparison is over the same ZMod p as the bounded draw.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1
open scoped Cslib.Probability.PMF

/-- `lem:modp-draw` bounds the statistical distance of one bounded field draw. -/
def lem_modp_draw : Prop :=
  ∀ {F : def_pairing} (P : Theorem.PairingImplementation F) (B : SPRG.Family)
    (c : ℚ) (C : Constants) (I : Instance) (jP : ℕ),
    P.Valid → I.Valid B c C → 6 ≤ jP →
    let W := I.groupW B c C
    let κ := I.groupParameter B c C P jP
    let ellP := I.drawBits B c C P jP
    ∀ d ∈ (F.setup κ).support,
      let p := F.order κ d
      letI : NeZero p :=
        ⟨ne_of_gt ((Nat.zero_lt_two.trans_le (F.orderFloor_ge_two κ)).trans_le
          (F.orderFloor_le κ d))⟩
      dist (modPDrawLaw ellP p) (Cslib.Probability.PMF.uniformOfFintype (ZMod p)) ≤
        (p : ℝ) / (2 : ℝ) ^ ellP ∧
      (p : ℝ) / (2 : ℝ) ^ ellP ≤ 1 / (2 : ℝ) ^ (2 * W ^ 4)

end Obfuscation.Statements

end
