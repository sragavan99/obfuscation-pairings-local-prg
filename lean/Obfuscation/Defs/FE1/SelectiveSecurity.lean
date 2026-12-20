module

public import Obfuscation.Defs.FE1.NativeView
public import Obfuscation.Statements.Assumptions.asm_bilateral

/-!
Provenance: new-here — `lem:fe-selective`.

The two loss forms share the native view, the fixed polynomial for padding
and the polynomial reduction reserve. The PRG hypothesis is the
one-weight clause at the scheme's output native length. The pairing
hypothesis is the rank-two, width-three, one-column bilateral game
at the index used by every level. The public compiler's choices determine
the counts, including one discarded share mass.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped NNReal

def NativeSelectiveGuarantee (C : Configuration) (valid : C.Valid)
    (viewWidth reductionReserve : Polynomial ℕ)
    (bound : SecurityCounts → ℕ → unitInterval → ℝ≥0 → ℝ≥0 → ℝ≥0) : Prop :=
  ∀ (I : Instance), C.ValidInstance I →
    let Y := I.innerY C.generator C.compression C.constants
    let W := C.groupW I
    let counts := C.securityCounts I (C.levels_pos valid)
    let width := viewWidth.eval Y
    let reserve := reductionReserve.eval Y
    16 * (1 + counts.twoSidedComparisons + counts.fieldOperationBound) ≤ reserve ∧
    ∀ (t : ℕ) (theta : unitInterval) (epsS epsP : ℝ≥0),
      0 < (theta : ℝ) → epsS ≤ 1 → epsP ≤ 1 →
      (C.nativeGenerator I).Secure theta (t + reserve) epsS →
      Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve) epsP →
      ∀ {o : ℕ} (f : BoundedCircuit I.functionCap I.messageWidth o) (x₀ x₁ : def_bits I.messageWidth),
        evalCircuit f.val x₀ = evalCircuit f.val x₁ →
        def_indist t (bound counts W theta epsS epsP)
          (selectiveView C I f x₀ width) (selectiveView C I f x₁ width)

end Obfuscation.FE1

end
