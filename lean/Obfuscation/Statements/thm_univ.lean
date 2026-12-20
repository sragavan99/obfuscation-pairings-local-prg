module

public import Obfuscation.Defs.UnivConstruction

@[expose] public section

namespace Obfuscation.Statements

/-- A conservative exponent for compiling padded source codes into the routing and table program. -/
def universalProgramCompilerExponent : ℕ := 256

/-- `thm:univ` states correctness of the named padded universal interface, both evaluator
circuit-size bounds, and the circuit and machine bounds for its program compiler. -/
def thm_univ : Prop :=
  (∀ S n o (positive : 0 < S), n + o ≤ S →
    let raw := def_univ_construction S n o
    let U := paddedUniversal S n o positive
    U.correct ∧
      circuitSize raw.evaluator ≤ bridgeSizeBound S ∧
      circuitSize U.evaluator ≤ 2 * bridgePaddedProgramWidth S ∧
      U.programCircuitBound universalProgramCompilerExponent) ∧
  UnivUniform paddedUniversal

end Obfuscation.Statements

end
