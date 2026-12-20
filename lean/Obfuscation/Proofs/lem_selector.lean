module

public import Obfuscation.Statements.lem_selector
import Obfuscation.Lib.FE1.SelectorDigitsLaw
import Obfuscation.Lib.FE1.SelectorHybridRepair
import Obfuscation.Lib.FE1.SelectorHybridRows
import CslibFrontier.Probability.PMF.Bind

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Bind` (`PMF.bind_congr_on_support`).
Checks the repair charge, the keyed selector's consecutive row comparisons,
and the endpoint with uniform placement of the correct payload.
-/

@[expose] public section

namespace Obfuscation

open FE1 Bilinear Cslib.Probability

theorem lem_selector : Statements.lem_selector := by
  intro F κ k M r n level G C A _ _ aux run _ _ hr hrM horders _
  dsimp only
  refine ⟨fun d _ => selectorRepair_conditional aux run d, selectorRepair_average aux run,
    fun i => selectorRowsView_comparison aux run i, ?_⟩
  unfold selectorRowsView selectorSimulatedView
  apply PMF.bind_congr_on_support
  intro d hd
  have hp : digitBase r ^ 2 < F.order κ d :=
    ((digitBase_bounds hr).2.2.trans (Nat.mul_le_mul_left 4 hrM)).trans_lt (horders d hd)
  unfold selectorGivenGroup
  apply congrArg (aux d).bind
  funext data
  exact congrArg (fun powers => powers.bind (run d data)) (selectorRowsPowers_all d data hp)

end Obfuscation

end
