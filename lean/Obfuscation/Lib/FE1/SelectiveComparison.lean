module

public import Obfuscation.Defs.FE1.OrderComparison
public import Obfuscation.Statements.lem_bilateral_width
import Obfuscation.Proofs.lem_bilateral_width
import Obfuscation.Proofs.lem_post
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.StatisticalDistance.TotalVariation

/-!
Checks coin fixing and the two statistical endpoint charges for a
circuit reduction in the selective FE hybrid.
Outside Lean: `CslibFrontier.Crypto.Game` (`advantage_bind_le_of_support`,
`advantage_triangle`, `advantage_comm`), `CslibFrontier.Crypto.Game.CloseTo`
(`advantage_map_le_of_closeTo`), `CslibFrontier.Probability.StatisticalDistance.TotalVariation`
(`closeTo_of_dist_le`), and Mathlib's `PMF.map_bind` and `PMF.map_comp`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Crypto Cslib.Probability
open scoped NNReal Cslib.Probability.PMF

/-- The auxiliary sample is independent of the challenge, with one size cap
for the circuits produced on its support. -/
theorem processMixture_indist {n o cap t : ℕ} {eps : ℝ≥0} {X Y : BitLaw n}
    (algorithms : PMF (def_circuit n o))
    (fits : ∀ A ∈ algorithms.support, circuitSize A ≤ cap)
    (secure : def_indist (t + cap) eps X Y) :
    def_indist t eps (processMixture algorithms (fun _ => X) id)
      (processMixture algorithms (fun _ => Y) id) := by
  intro D hD
  simp only [def_adv, testGame, processMixture, id, PMF.map_bind, PMF.map_comp]
  apply Game.advantage_bind_le_of_support
  intro A hA
  simpa only [def_adv, testGame, PMF.map_comp] using lem_post A (fits A hA) secure D hD

/-- A statistical replacement is charged once for each of the two laws. -/
theorem indist_of_dist_of_indist {n t : ℕ} {eps left right : ℝ≥0} {X X' Y Y' : BitLaw n}
    (hX : dist X X' ≤ left) (hY : dist Y Y' ≤ right) (h : def_indist t eps X' Y') :
    def_indist t (eps + (left + right)) X Y := by
  intro D hD
  have leftBound : def_adv D X X' ≤ left :=
    Game.advantage_map_le_of_closeTo (closeTo_of_dist_le hX) _
  have rightBound : def_adv D Y' Y ≤ right := by
    rw [def_adv, Game.advantage_comm]
    exact Game.advantage_map_le_of_closeTo (closeTo_of_dist_le hY) _
  calc
    _ ≤ _ := Game.advantage_triangle (testGame D X) (testGame D X') (testGame D Y)
    _ ≤ left + (eps + right) := add_le_add leftBound
      ((Game.advantage_triangle (testGame D X') (testGame D Y') (testGame D Y)).trans
        (add_le_add (h D hD) rightBound))
    _ = _ := by ac_rfl

/-- The width-three assumption covers a circuit comparison at either source or
in both sources, with the width-lift budget and rank loss. -/
theorem widthChallengeLaw_indist {F : def_pairing} {κ w t : ℕ} {eps : ℝ≥0}
    (source : Option SourceSide)
    (secure : Statements.asm_bilateral F κ 2 3 1
      (t + (c_bilateral_width F κ w + c_bilateral_projection F κ 3)) eps) :
    def_indist t (eps + quadWidthSlack F κ) (widthChallengeLaw F κ w source true)
      (widthChallengeLaw F κ w source false) := by
  have row := (lem_bilateral_width F κ 3 _ eps).1.mpr secure
  cases source with
  | none =>
    have row' : Statements.asm_bilateral_row F κ 3 (t + c_bilateral_width F κ w) eps :=
      fun D hD => row D (hD.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _))
    exact (lem_bilateral_width F κ w t (eps + quadWidthSlack F κ)).1.mp
      ((lem_bilateral_width F κ w t eps).2.1 row')
  | some side =>
    exact asm_bilateral_row_width_project F κ w t eps side (by simpa only [Nat.add_assoc] using row)

/-- A bounded replacement of a comparison's processor is sufficient even
when the original hybrid only gives a common Markov kernel. -/
theorem widthComparison_indist_of_bounded {F : def_pairing} {κ w n t cap reserve : ℕ}
    {eps left right : ℝ≥0} {source : Option SourceSide} {X Y : BitLaw n}
    (algorithms : PMF (def_circuit (widthChallengeLength F κ w source) n))
    (fits : ∀ A ∈ algorithms.support, circuitSize A ≤ cap)
    (hX : dist X (processMixture algorithms (fun _ => widthChallengeLaw F κ w source true) id) ≤ left)
    (hY : dist Y (processMixture algorithms (fun _ => widthChallengeLaw F κ w source false) id) ≤ right)
    (enough : cap + (c_bilateral_width F κ w + c_bilateral_projection F κ 3) ≤ reserve)
    (secure : Statements.asm_bilateral F κ 2 3 1 (t + reserve) eps) :
    def_indist t (eps + quadWidthSlack F κ + (left + right)) X Y := by
  apply indist_of_dist_of_indist hX hY
  apply processMixture_indist algorithms fits
  apply widthChallengeLaw_indist source
  intro D hD
  apply secure D
  exact hD.trans (by simpa only [Nat.add_assoc] using Nat.add_le_add_left enough t)

end Obfuscation.FE1

end
