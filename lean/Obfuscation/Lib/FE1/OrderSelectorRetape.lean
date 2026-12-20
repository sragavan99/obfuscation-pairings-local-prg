module

public import Obfuscation.Lib.FE1.OrderHonestEndpoints
public import Obfuscation.Lib.FE1.OrderSelectorIndependence
public import Obfuscation.Lib.FE1.OrderPrefixDependence
import CslibFrontier.Probability.PMF.Bind

/-!
Outside Lean: Mathlib's PMF bind and map equations and Lean's dependent
function update equations.
Checks that the receiving level's selector blocks may be sampled separately
from the complete predecessor words and subsequent continuation.
-/

public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}
variable (S : SetupPlan C I o) (x : def_bits I.messageWidth)
variable (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)

theorem orderState_bind_selectorLevel (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (old : Fin C.levels) (run : OrderHonestState S → BitLaw n) :
    (S.orderState x true).bind (fun state => state.elim (PMF.pure fun _ => false) run) =
      (PMF.uniformOfFintype (SetupDraws S)).bind fun setup =>
      (PMF.uniformOfFintype (OrderPrefixDraws C I)).bind fun leading =>
      (PMF.uniformOfFintype S.QuadraticRowDraws).bind fun rows =>
      (PMF.uniformOfFintype S.LevelSelectorDraws).bind fun selectors =>
      (PMF.uniformOfFintype (S.SelectorLevelDraws old)).bind fun draws =>
        run (S.honestStateOnDraws x fit setup leading rows (Function.update selectors old draws)) := by
  have pref : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I := by
    rw [hPlan]
    rfl
  simp only [S.orderState_exact_draws x fit pref, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, Option.elim_some]
  apply congrArg (PMF.uniformOfFintype (SetupDraws S)).bind
  funext setup
  apply congrArg (PMF.uniformOfFintype (OrderPrefixDraws C I)).bind
  funext leading
  apply congrArg (PMF.uniformOfFintype S.QuadraticRowDraws).bind
  funext rows
  exact bind_uniform_refresh old (fun choices => run (S.honestStateOnDraws x fit setup leading rows choices))

theorem selectorLevel_retape
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) (correct : S.plan.InstructionsCorrect)
    (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws)
    (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old)
    (draws : S.SelectorLevelDraws old) :
    let H := S.honestStateOnDraws x fit setup leading rows selectors
    let K := S.honestStateOnDraws x fit setup leading rows (Function.update selectors old draws)
    H.finishOrderSelection (n := n) t = K.finishOrderSelection t ∧
      H.completeLevel old = K.completeLevel old ∧
      ∀ (node : SelectionInstructions) (masks : node.Omission → SelectorMasks C.pairing (C.groupIndex I) (S.groups old)),
        ({H.selectorData old t node with masks := masks}) = {K.selectorData old t node with masks := masks} := by
  let next := Function.update selectors old draws
  let H := S.honestStateOnDraws x fit setup leading rows selectors
  let K := S.honestStateOnDraws x fit setup leading rows next
  obtain ⟨seeds, shares, raw⟩ := S.honestStateOnDraws_samePrefix x fit setup setup leading rows rows selectors next
  have words (j : Fin C.levels) (hj : j < old) :=
    S.honestStateOnDraws_words_eq x fit hPlan setup setup leading rows rows selectors next j
      (Function.update_of_ne (ne_of_lt hj) draws selectors).symm
  have rowWords (j : Fin C.levels) :=
    S.honestStateOnDraws_rows_eq x fit hPlan setup setup leading rows rows selectors next j rfl
  have masters (j : Fin C.levels) : S.quadMaster j H.setupTail = S.quadMaster j K.setupTail := by
    change S.quadMaster j (SetupDrawTail S setup) = S.quadMaster j (SetupDrawTail S setup)
    rfl
  obtain ⟨finish, rest⟩ := H.retapeSelector_preserves_prefix (n := n) K old t hprev hPlan correct
    masters rowWords words seeds shares raw
  refine ⟨?_, rest⟩
  change H.finishOrderSelection t = K.finishOrderSelection t
  exact congrArg (fun k (law : PMF (List (C.pairing.Carrier .two (C.groupIndex I) (S.groups t)))) => law.bind fun powers =>
    (quadOrderFromPowers (S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups t) t)
      (fun j => powers[j.val]?.getD 0)).bind k) finish

theorem selectorLevel_masks
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (setup : SetupDraws S) (leading : OrderPrefixDraws C I)
    (rows : S.QuadraticRowDraws) (selectors : S.LevelSelectorDraws)
    (old t : Fin C.levels) (hfit : C.pairing.order (C.groupIndex I) (S.groups old) ≤ 2 ^ C.scalarTapeWidth I)
    (i : Fin (S.plan.instructions.levels old).selectors.length) :
    let node := (S.plan.instructions.levels old).selectors.get i
    ((S.honestStateOnDraws x fit setup leading rows selectors).selectorData old t node).masks =
      node.maskDraws (selectors old i).2.1 := by
  dsimp only
  unfold OrderHonestState.selectorData
  dsimp only
  unfold OrderHonestState.selectorTape
  rw [S.honestStateOnDraws_selectorWords x fit hPlan setup leading rows selectors old i]
  exact SelectionInstructions.selectorMasksOfPacked _ _ (selectors old i) hfit

end Obfuscation.FE1.SetupPlan

end

