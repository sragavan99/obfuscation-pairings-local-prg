module

public import Obfuscation.Lib.FE1.SelectiveGarblingReduction
import Obfuscation.Lib.FE1.OrderTerminalSize
import Obfuscation.Proofs.def_instruction_list

/-!
Checks one configuration-fixed reserve for all exponent-garbling comparisons.
Outside Lean: Mathlib's `Polynomial.eval_add` and natural monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped NNReal Cslib.Probability.PMF

/-- Size-bounded garbling reductions for every message, function and supported index tuple. -/
def NativeGarblingReductions (C : Configuration) (valid : C.Valid)
    (viewWidth reserve : Polynomial ℕ) : Prop :=
  ∀ I, C.ValidInstance I →
    let Y := I.innerY C.generator C.compression C.constants
    let hk := C.levels_pos valid
    let counts := C.securityCounts I hk
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    ∀ (t : ℕ) (eps : ℝ≥0),
      Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve.eval Y) eps →
      ∀ {o : ℕ} (x₀ x₁ : def_bits I.messageWidth)
      (D : def_circuit (viewWidth.eval Y) 1), def_test t D →
      ∀ indices ∈ (orderIndexLaw C I).support, ∀ u : Fin (C.shares I),
        ∀ S : SetupPlan C I o, C.wiringsFromIndices I indices = some S.wirings →
          S.plan = publicPlan C I (C.rows I S.wirings) S.hk →
          S.GarblingComparisonBounds u x₀ x₁ D (eps + 2 * (counts.fieldOperationBound : ℝ≥0) * δ)

set_option maxRecDepth 4000 in
/-- First reserve the garbling prefix and then the view continuation. -/
theorem exists_nativeGarblingReductions (C : Configuration) (valid : C.Valid) (viewWidth : Polynomial ℕ) :
    ∃ reserve, NativeGarblingReductions C valid viewWidth reserve := by
  obtain ⟨prefixReserve, hPrefix⟩ := exists_rootReductionReserve C valid
  obtain ⟨terminal, hTerminal⟩ := exists_orderTerminalSizeReserve C valid viewWidth
  refine ⟨prefixReserve + terminal, ?_⟩
  intro I shape Y hk counts δ t eps secure o x₀ x₁ D hD indices hi u S hWirings hPlan
  have hChoice : S.plan.toFECounts ∈ counts.choices := by
    rw [hPlan]
    exact C.planChoice_mem I hk indices hi S.wirings hWirings
  have correct : S.plan.InstructionsCorrect :=
    hPlan.symm ▸ (def_instruction_list C I valid shape S.hk S.wirings).1
  have hEnough : garblingPrefixCost C.pairing (C.groupIndex I) (C.gridLog I) (C.scalarTapeWidth I)
      (C.groupW I) (C.sharingIndex I) (C.formulaBound I) (C.extendedWidth I) +
      S.orderTerminalCircuitSize (viewWidth.eval Y) ≤ (prefixReserve + terminal).eval Y := by
    rw [Polynomial.eval_add]
    exact Nat.add_le_add (hPrefix I shape).2.2 (hTerminal I shape S hPlan correct)
  exact S.garblingComparisonBounds_of_reserve valid shape hChoice x₀ x₁ u D hD eps hEnough secure

end Obfuscation.FE1

end
