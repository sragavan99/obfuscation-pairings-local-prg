module

public import Obfuscation.Defs.FE1.OrderLaws
import Obfuscation.Lib.FE1.OrderRootLaw
import Obfuscation.Lib.FE1.OrderRootInput
import Obfuscation.Lib.FE1.OrderRootColumns
import Obfuscation.Lib.FE1.OrderSelectorJoins
import Obfuscation.Lib.FE1.OrderNativeEndpoint

/-!
Outside Lean: none.
Checks that the final quadratic view in lem:order is the terminal kernel
applied to the genuine fixed-index slot law.
-/

public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o n : ℕ}

theorem orderQuadRoot_eq_terminal (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (valid : C.Valid) (shape : C.ValidInstance I) (hindices : indices ∈ (orderIndexLaw C I).support)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings) :
    orderQuadViewGiven (n := n) f x hasRoot indices ⟨0, hasRoot⟩ .uniformSecondRow =
      orderTerminalViewGiven f x hasRoot indices := by
  apply orderQuadRoot_eq_terminal_of_columns f x hasRoot indices valid shape hindices wirings hwirings
  intro S H hS j
  have plan := orderSetupGivenIndices_plan f hasRoot indices wirings hwirings S hS
  have ready := orderSetupGivenIndices_wirings f hasRoot indices wirings hwirings S hS
  have planEq : S.plan = publicPlan C I (C.rows I S.wirings) S.hk := by
    rw [ready]
    exact plan
  have wired : C.wiringsFromIndices I indices = some S.wirings := by
    rw [ready]
    exact hwirings
  exact H.quadOrderRoot_columns valid shape planEq
    (rowsArity_of_indices indices hindices S.wirings wired (C.matrixFits I shape) valid) j

end Obfuscation.FE1

end
