module

public import Obfuscation.Defs.FE1.Parameters

/-!
Provenance: new-here — `thm:fe-sublinear` and `def:a-star`.

E_1 is the exponent from `lem:public-work`. With E_* = 2+E_1+8j̄(b+1), fix
H = max(H_min, ⌈4E_*/γ⌉). The natural coefficient C_H is 2^(2b+6) times
the ceiling of the positive real coefficient at H. MainConstruction accepts
that coefficient through its lower bound on C_H. The envelope Ȳ₀ and the
other exponent constants are the definitions shared with `thm:fe-1key` and
MainConstruction. The theorem uses the construction's depth and saving δ, with A_* as the
exponent for the four native bounds.

The first conclusion is the displayed inequality. The second transfers the
four unpadded bounds from `lem:public-work` to B = (λ̃+N̂+2)^A_* τ_f^(1−δ). The
arithmetic implication quantifies over the length and size witnesses from
either branch of the descent.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1

/-- `thm:fe-sublinear` transfers the public work bounds to the succinctness budget. -/
def thm_fe_sublinear : Prop :=
  ∀ (B : SPRG.Family) (c : ℚ) (capacityFloor tapeExponent E₁ : ℕ),
    0 < B.arity → 0 < B.stretch → 0 < c → 32 ≤ capacityFloor →
    let EStar := Theorem.feWorkExponent B c E₁
    let H := Theorem.feRootDegree B c E₁
    ∀ coefficient : ℝ, 0 < coefficient →
      let C_H := Theorem.feEnlargedCoefficient B coefficient
      let YBar₀ := Theorem.feCapacityEnvelope B c capacityFloor
      let AStar := Theorem.feAbsorptionExponent EStar C_H YBar₀
      let C : Constants := ⟨capacityFloor, H, tapeExponent⟩
      ∀ I : Instance, 0 < I.security → 0 < I.messageWidth → 0 < I.functionCap →
        let Y := I.innerY B c C
        let M := I.matrixWidth B c C
        let J₀ := 2 / gamma B
        let budget := FEBudget I.security I.messageWidth I.functionCap AStar (saving B)
        (C_H : ℝ) * (Y : ℝ) ^ EStar * (I.functionCap : ℝ) ^ (1 - 1 / J₀) ≤ budget ∧
        ∀ publicKeyBits ciphertextBits tapeBits circuitCost : ℕ,
          let rawBound := coefficient * (Y : ℝ) ^ E₁ * (M : ℝ) ^ (2 - gamma B)
          (publicKeyBits : ℝ) ≤ rawBound → (ciphertextBits : ℝ) ≤ rawBound →
          (tapeBits : ℝ) ≤ rawBound → (circuitCost : ℝ) ≤ rawBound →
          (publicKeyBits : ℝ) ≤ budget ∧ (ciphertextBits : ℝ) ≤ budget ∧
            (tapeBits : ℝ) ≤ budget ∧ (circuitCost : ℝ) ≤ budget

end Obfuscation.Statements

end
