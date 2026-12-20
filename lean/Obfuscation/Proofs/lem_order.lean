module

public import Obfuscation.Statements.lem_order
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Lib.FE1.OrderWordChange
import Obfuscation.Lib.FE1.OrderHonestEndpoints
import Obfuscation.Lib.FE1.OrderQuadAuxiliary
import Obfuscation.Lib.FE1.OrderSelectorComparison
import Obfuscation.Lib.FE1.OrderSelectorContinuity
import Obfuscation.Lib.FE1.OrderSelectorJoins
import Obfuscation.Lib.FE1.OrderReshareContinuity
import Obfuscation.Lib.FE1.OrderRootEndpoint

/-!
Outside Lean: none.
Checks the native endpoint, bounded field-draw charge, deepest-first
quadratic and selector chain, reshare identities, and root terminal law
of lem:order.
-/

public noncomputable section

namespace Obfuscation

open FE1

theorem lem_order : Statements.lem_order := by
  intro C I o width f x valid shape _viewFits
  let hasRoot := C.levels_pos valid
  dsimp only
  refine ⟨selectiveView_eq_orderBounded f x valid shape, ?_⟩
  intro indices hindices
  obtain ⟨wirings, hwirings⟩ := C.wiringsFromIndices_some I shape indices
  refine ⟨wirings, hwirings, ?_⟩
  unfold PublicPlan.OrderChain
  dsimp only
  refine ⟨orderBoundedViewGiven_close_exact f x hasRoot indices wirings hwirings valid shape,
    orderExactViewGiven_eq_deepest f x hasRoot indices valid wirings hwirings,
    orderQuadViewGiven_links f x hasRoot indices wirings hwirings,
    ?_, orderQuadRoot_eq_terminal f x hasRoot indices valid shape hindices wirings hwirings⟩
  intro t old hprev
  refine ⟨orderQuadViewGiven_toSelector f x hasRoot indices valid shape wirings hwirings old t hprev,
    ?_, orderSelectorViewGiven_all_placed f x hasRoot indices t old hprev wirings hwirings,
    ?_, orderReshareViewGiven_saturated f x hasRoot indices valid wirings hwirings t old hprev⟩
  · intro i
    exact ⟨orderSelector_links f x hasRoot indices valid shape wirings hwirings old t hprev i,
      orderSelectorViewGiven_next f x hasRoot indices valid shape wirings hwirings old t hprev i.val⟩
  · intro i
    exact orderReshareViewGiven_independent f x hasRoot indices valid shape wirings hwirings old t hprev
      i.val (i.val + 1)

end Obfuscation

end

