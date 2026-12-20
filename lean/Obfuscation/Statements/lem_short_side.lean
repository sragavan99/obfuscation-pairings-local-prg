module

public import Obfuscation.Defs.FE1.SharingParameters

/-!
Provenance: new-here — `lem:short-side`.

The bounds are simultaneous inequalities with explicit powers of Y. The
encoding exponent is fixed before H, and a positive natural coefficient for
all the bounds is chosen after H. The formula-encoding order uses the
shared size cap s₀ from `lem:formula` and the bound 2^514 Z_len^128,
with E_l = 2^9 j_p. The track count n_trk is `Routing.D`, and n_f counts
formulas per cell. The template counts come from the sharing types at that cap.
The exponents are independent of the size and depth of the seed sampler.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1 ExpGarbling LocalVariables OpenPower

/-- `lem:short-side` bounds the short-side quantities with exponents independent of H. -/
def lem_short_side : Prop :=
  ∀ (B : SPRG.Family) (c : ℚ) (capacityFloor tapeExponent : ℕ)
    {F : def_pairing} (P : Theorem.PairingImplementation F) (jP : ℕ),
    B.Valid → P.Valid → 0 < c → 32 ≤ capacityFloor → 6 ≤ jP →
    ∃ encodingExponent : ℕ, encodingExponent = 2 ^ 9 * jP ∧
      ∀ H : ℕ, minimumRootDegree B c ≤ H →
        ∃ coefficient : ℕ, 0 < coefficient ∧
          ∀ I : Instance, 0 < I.security → 0 < I.messageWidth → 0 < I.functionCap →
            let C : Constants := ⟨capacityFloor, H, tapeExponent⟩
            let Y := I.innerY B c C
            let hS := I.shareCount B c C
            let h := I.sharingIndex B c C
            let q := I.gridLog B c C
            let W := I.groupW B c C
            let kap := I.groupParameter B c C P jP
            let Pp := I.orderBits B c C P jP
            let ellP := I.drawBits B c C P jP
            let aux := formulaAuxLength ellP W hS
            let S₀ := formulaCap ellP W hS
            let graphOrder := 2 * S₀
            let scalarPositions := AM q ellP
            let formulas := encodedBitCount q ellP W hS
            let locals := JLoc q ellP W
            let P₀ := I.outputTypes B c C P jP
            let te := emittedTemplates q ellP W h S₀
            let tOmega := rawTemplates q ellP W h
            let t₀ := templateCount q ellP W h S₀
            let bounded := fun (exponent : ℕ) (values : List ℕ) =>
              ∀ value ∈ values, value ≤ coefficient * Y ^ exponent
            bounded 1 [W, Routing.D q] ∧
            bounded (4 * jP) [kap, Pp, ellP, ellM ellP, wB ellP, maskWidth ellP W,
              openedWidth ellP W hS, aux] ∧
            bounded (8 * jP) [I.messageWidth + NB ellP] ∧
            bounded (4 * jP + 1) [scalarPositions] ∧
            bounded (8 * jP + 1) [formulas, locals] ∧
            graphOrder ≤ 2 ^ 514 * aux ^ 128 ∧
            bounded encodingExponent [2 ^ 514 * aux ^ 128] ∧
            bounded (4 * encodingExponent + 16 * jP + 17) [P₀, te, tOmega, t₀]

end Obfuscation.Statements

end
