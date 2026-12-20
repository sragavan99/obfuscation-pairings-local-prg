module

public import Obfuscation.Lib.FE1.SelectiveOrderAccounting
public import Obfuscation.Statements.Assumptions.asm_bilateral

/-!
Specifies the size-bounded selector reductions needed at each row of the
native order hybrid.
Outside Lean: none.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped NNReal Cslib.Probability.PMF

/-- Bounds for every native selector-row comparison at one fixed pairing reserve. -/
def NativeSelectorReductions (C : Configuration) (valid : C.Valid)
    (viewWidth reserve : Polynomial ℕ) : Prop :=
  ∀ I, C.ValidInstance I →
    let Y := I.innerY C.generator C.compression C.constants
    let hk := C.levels_pos valid
    let counts := C.securityCounts I hk
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    ∀ (t₀ : ℕ) (eps : ℝ≥0),
      Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t₀ + reserve.eval Y) eps →
      ∀ {o : ℕ} (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
        (D : def_circuit (viewWidth.eval Y) 1), def_test t₀ D →
      ∀ indices ∈ (orderIndexLaw C I).support, ∀ wirings : C.CompiledWirings I,
        C.wiringsFromIndices I indices = some wirings →
      let P := publicPlan C I (C.rows I wirings) hk
      let comparisonError := eps + 2 * (counts.fieldOperationBound : ℝ≥0) * δ
      ∀ (t old : Fin C.levels), InstructionList.previousLevel t = some old →
      ∀ (i : Fin (P.instructions.incoming t).length) (j : ℕ),
        j < ((P.instructions.incoming t).get i).rowComparisonCount C.pairing (C.groupIndex I) →
          def_adv D (orderSelectorViewGiven f x hk indices t i.val (.rows j))
            (orderSelectorViewGiven f x hk indices t i.val (.rows (j + 1))) ≤ comparisonError + δ

end Obfuscation.FE1

end
