module

public import Obfuscation.Defs.FE1.Padded

/-!
Provenance: new-here — `thm:fe-1key`.
The statement adapts [BV15] Definition 2.1.

The fixed construction data choose E_1, then E_* and H, and then the positive
coefficient at H before the absorption in `def:a-star`, with Ȳ₀ the scale envelope. A_* is the paper's exponent
and δ = γ/4. At positive paper shapes (λ̃, N̂, τ_f), the family realizes the
native algorithms with the prescribed padding. The polynomial functional-key bound
is evaluated at λ̃+N̂+τ_f. The setup tape also has a fixed width, with a
polynomial reserve for the tail selected by its public prefix.

Clause (i) is native all-tape correctness transported through the padded
words. Clause (ii) takes the three lengths at floor B and the encryption
circuit at floor (5B), with B = (λ̃+N̂+2)^A_* τ_f^(1−δ). Clause (ii′) uses
the binary length field of ceil(log₂(p_sk+1)) bits and then p_sk bits for the
key and zeros. Clause (iii) has machines for joint setup, encryption,
decryption and public circuit printing. Each runs in time polynomial in
its encoded input length, including the unary output arity and the supplied
words. The specified inputs at an inhabited circuit class have length
polynomial in λ̃+N̂+τ_f. FEUniform supplies the compiler's polynomial-time printer for
the three circuit descriptions on unary public parameters, including zero
input width. The filler uses a NOT reading an input port and an AND
reading it twice, at costs two and three. Clause (iv) uses the actual padded
FEView and one reserve for both selective bounds, including the circuit
cost of passing from the native view to the padded view.

The compiler uses its common FE budget at exponent A_*+3 with the
same saving. Its resource clause ranges over admitted circuit classes
also at N̂ = 0. At that width the single input can be evaluated directly
from the issued function code; the ciphertext and encryption tape are
empty. FE1.paddedFEFamily uses the certified circuit realization at the
fixed polynomial bounds and the zero-input evaluator described above.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1

/-- `thm:fe-1key` gives the padded family and the concrete compiler interface. -/
def thm_fe_1key : Prop :=
  ∀ (B : SPRG.Family) (c : ℚ) (capacityFloor tapeExponent : ℕ)
    {F : def_pairing} (P : Theorem.PairingImplementation F) (jP : ℕ)
    (hB : B.Valid) (hP : P.Valid) (_ : 0 < c) (_ : 32 ≤ capacityFloor)
    (hjP : 6 ≤ jP) (he : B.costExponent ≤ tapeExponent),
    ∃ (E₁ : ℕ) (coefficient : ℝ), 0 < coefficient ∧
      let EStar := Theorem.feWorkExponent B c E₁
      let H := Theorem.feRootDegree B c E₁
      let C_H := Theorem.feEnlargedCoefficient B coefficient
      let YBar₀ := Theorem.feCapacityEnvelope B c capacityFloor
      let AStar := Theorem.feAbsorptionExponent EStar C_H YBar₀
      let C : Configuration := ⟨B, F, P, c, jP, ⟨capacityFloor, H, tapeExponent⟩⟩
      let valid : C.Valid := ⟨hB, hP, hjP, he⟩
      ∃ (data : PaddedFEData C AStar) (reductionReserve : Polynomial ℕ) (efficiencyExponent : ℕ),
        let family := paddedFEFamily C AStar data
        (∀ (I : Instance), C.ValidInstance I → ∀ o,
          let E := family I.security I.messageWidth I.functionCap o
          let scale := I.security + I.messageWidth + I.functionCap
          let budget := FEBudget I.security I.messageWidth I.functionCap AStar (saving B)
          FECorrect E ∧ PaddedFESuccinctness E AStar (saving B) ∧
            PaddedFEImplementation C I o E budget (data.keyBound.eval scale)
              (data.setupTailBound.eval scale)) ∧
        PaddedFEPolynomialTime family ∧ FEUniform family ∧
        (∀ mu N tau o, 0 < mu → 0 < tau → Nonempty (BoundedCircuit tau N o) →
          let E := family mu N tau o
          FECorrect E ∧ FESuccinct E (AStar + 3) (Theorem.succinctnessSaving B) ∧
            FEEfficient E efficiencyExponent) ∧
        PaddedSelectiveGuarantee C valid family reductionReserve SecurityCounts.sharpError ∧
        PaddedSelectiveGuarantee C valid family reductionReserve SecurityCounts.commonError

end Obfuscation.Statements

end

