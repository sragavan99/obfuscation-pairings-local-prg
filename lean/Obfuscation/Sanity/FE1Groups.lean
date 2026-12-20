module

public import Obfuscation.Statements.lem_group_params
public import Obfuscation.Statements.lem_modp_draw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Provenance: new-here — checks of `lem:group-params` and `lem:modp-draw`.

The group and draw conclusions pin both bounds and the product law at j_p = 6.
A separate parameter fixture computes the caps from concrete order constants.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem
open scoped Cslib.Probability.PMF

example (h : Statements.lem_group_params) {F : def_pairing} (P : PairingImplementation F)
    (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance)
    (validP : P.Valid) (validI : I.Valid B c C) :
    let W := I.groupW B c C
    let κ := I.groupParameter B c C P 6
    let M := I.matrixWidth B c C
    let Pp := I.orderBits B c C P 6
    levelGroupLaw P I B c C 6 = independentLevelGroups F (6 * B.arity) κ ∧
    32 ≤ W ∧
    ∀ d ∈ (F.setup κ).support,
      let p := F.order κ d
      (2 : ℝ) * (W : ℝ) ^ (24 : ℕ) ≤ Real.logb 2 p ∧
      (2 : ℝ) * (κ : ℝ) ^ (1 / 6 : ℝ) ≤ Real.logb 2 p ∧
      4 * M < p ∧ p < 2 ^ Pp :=
  h P B c C I 6 validP validI (by decide)

example (h : Statements.lem_modp_draw) {F : def_pairing} (P : PairingImplementation F)
    (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance)
    (validP : P.Valid) (validI : I.Valid B c C)
    (d : F.Desc (I.groupParameter B c C P 6))
    (sampled : d ∈ (F.setup (I.groupParameter B c C P 6)).support) :
    let κ := I.groupParameter B c C P 6
    let p := F.order κ d
    let ellP := I.drawBits B c C P 6
    letI : NeZero p :=
      ⟨ne_of_gt ((Nat.zero_lt_two.trans_le (F.orderFloor_ge_two κ)).trans_le
        (F.orderFloor_le κ d))⟩
    dist (modPDrawLaw ellP p) (Cslib.Probability.PMF.uniformOfFintype (ZMod p)) ≤
      (p : ℝ) / (2 : ℝ) ^ ellP ∧
    (p : ℝ) / (2 : ℝ) ^ ellP ≤ 1 / (2 : ℝ) ^ (2 * (I.groupW B c C) ^ 4) :=
  h P B c C I 6 validP validI (by decide) d sampled

/-- The constants in the ceil, group exponent and two bit widths contribute separately. -/
private theorem groupWidthsAtTwo {F : def_pairing} (P : PairingImplementation F)
    (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance) :
    let sample := { P with lowerOrderCoefficient := 1, upperOrderCoefficient := 3, orderOnset := 2 }
    let W := I.groupW B c C
    I.groupParameter B c C sample 2 = 4 * W ^ 8 ∧
      I.orderBits B c C sample 2 = 12 * W ^ 8 + 1 ∧
      I.drawBits B c C sample 2 = 12 * W ^ 8 + 2 * W ^ 4 := by
  have ceilFour : Nat.ceil ((2 : ℝ) ^ ((2 : ℝ) / (2 - 1))) = 4 := by
    rw [show (2 : ℝ) / (2 - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  simp only [Instance.groupParameter, Instance.orderBits, Instance.drawBits, Instance.groupInitial]
  push_cast
  rw [div_one, ceilFour]
  norm_num
  ring

example {F : def_pairing} (P : PairingImplementation F) (B : SPRG.Family) (stretch : B.stretch = 1) :
    let block := { B with arity := 1 }
    let sample := { P with lowerOrderCoefficient := 1, upperOrderCoefficient := 3, orderOnset := 2 }
    let C : Constants := ⟨0, 1, 0⟩
    let I : Instance := ⟨1, 1, 1⟩
    I.groupParameter block 1 C sample 2 = 4 * 354 ^ 8 ∧
      I.orderBits block 1 C sample 2 = 12 * 354 ^ 8 + 1 ∧
      I.drawBits block 1 C sample 2 = 12 * 354 ^ 8 + 2 * 354 ^ 4 := by
  let block := { B with arity := 1 }
  let C : Constants := ⟨0, 1, 0⟩
  let I : Instance := ⟨1, 1, 1⟩
  have b : stretchDenominator block = 3 := by
    change Nat.floor (1 / B.stretch) + 2 = 3
    rw [stretch]
    norm_num
  have j : powerDenominator 1 = 3 := by norm_num [Theorem.powerDenominator]
  have k : levelCount block = 6 := rfl
  have width : I.groupW block 1 C = 354 := by
    unfold Instance.groupW Instance.matrixWidth Instance.outputBase Instance.outputBaseFloor
      Instance.innerY Instance.innerYAtDepth
    rw [b, j, k]
    decide
  have sizes := groupWidthsAtTwo P block 1 C I
  dsimp only at sizes
  rw [width] at sizes
  exact sizes

end Obfuscation.FE1

end
