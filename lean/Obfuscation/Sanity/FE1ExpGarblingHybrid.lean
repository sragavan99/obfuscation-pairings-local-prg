module

public import Obfuscation.Statements.lem_exp_garbling_hybrid

/-!
Provenance: new-here — checks of `lem:exp-garbling-hybrid`.
The checks use the label-linear pads [GHV10, HvdHJ25] and point and
permute [Yao86, BMR90] at a wire's active and inactive values.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Routing
open scoped BigOperators Cslib.Probability.PMF

/-- At the current wire the inactive vector gets the challenge row. -/
example {F : def_pairing} {κ q ellP : ℕ} {d : F.Desc κ}
    (matrix : MatrixPower F κ d ellP) (coins : WireCoins q ellP)
    (values : Position q → Bool) (v : Position q) (b : Bool) (inactive : b ≠ values v)
    (row : Fin (wB ellP) → F.Carrier .two κ d) (column : Fin (wB ellP)) :
    garblingPadAt matrix coins values (some (v, row)) v b column = row column := by
  simp [garblingPadAt, inactive]

/-- The challenge row leaves the active vector at the same wire unchanged. -/
example {F : def_pairing} {κ q ellP : ℕ} {d : F.Desc κ}
    (matrix : MatrixPower F κ d ellP) (coins : WireCoins q ellP)
    (values : Position q → Bool) (v : Position q)
    (row : Fin (wB ellP) → F.Carrier .two κ d) (column : Fin (wB ellP)) :
    garblingPadAt matrix coins values (some (v, row)) v (values v) column =
      sourceTwoPad matrix (label coins v (values v)) column := by
  simp [garblingPadAt]

/-- The full chain at j_p = 6, with the width, source, charge and final disclosure specified. -/
example (h : Statements.lem_exp_garbling_hybrid)
    {F : def_pairing} (P : Theorem.PairingImplementation F) (B : SPRG.Family)
    (c : ℚ) (C : Constants) (I : Instance) (hP : P.Valid) (hI : I.Valid B c C)
    (layout : Layout (I.gridLog B c C) I.messageWidth 2) (x : def_bits I.messageWidth) :
    let q := I.gridLog B c C
    let ellP := I.drawBits B c C P 6
    let κ := I.groupParameter B c C P 6
    let W := I.groupW B c C
    let width := 6 * 32 * (2 * ellP + 1)
    let wireCount := (1 + 4 * (2 * q)) * I.matrixWidth B c C ^ 2
    let reserve : ℝ := 1 / (2 : ℝ) ^ (2 * W ^ 4)
    let order := orderedPositions q
    let honest := garblingHonestLaw F κ ellP layout x
    let processed := garblingPrefixLaw F κ ellP layout x
    let challenge := garblingChallengeLaw F κ ellP layout x
    order.length = wireCount ∧
    (∀ step : Fin order.length, challenge step false = processed (step.val + 1)) ∧
    processed order.length = garblingTerminalLaw F κ ellP layout (layout.eval x) ∧
    (∀ step : Fin order.length,
      WidthComparison F κ width (some .two)
        ((challenge step true).map encodeGarblingView)
        ((challenge step false).map encodeGarblingView)) ∧
    ∀ {m : ℕ} (readout : GarblingView F κ q ellP → BitLaw m),
      let matrixChange := dist (honest.bind readout) ((processed 0).bind readout)
      let wordChange := fun step : Fin order.length =>
        dist ((processed step.val).bind readout) ((challenge step true).bind readout)
      matrixChange ≤ (2 * width : ℕ) * reserve ∧
      (∀ step, wordChange step ≤ 2 * reserve) ∧
      matrixChange + ∑ step, wordChange step ≤ (2 * width + 2 * wireCount : ℕ) * reserve ∧
      ∀ processors : PMF (def_circuit (garblingViewLength F κ q ellP) m),
        (∀ powers, readout powers = processors.map (fun A => evalCircuit A (encodeGarblingView powers))) →
        ∀ step : Fin order.length,
          WidthComparison F κ width (some .two)
            ((challenge step true).bind readout) ((challenge step false).bind readout) :=
  h P B c C I 6 2 hP hI (by decide) layout x

end Obfuscation.FE1

end
