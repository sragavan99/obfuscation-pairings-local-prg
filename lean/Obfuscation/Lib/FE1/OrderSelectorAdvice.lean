module

public import Obfuscation.Lib.FE1.OrderSelectorContinuation
public import Obfuscation.Lib.FE1.OrderQuadFairState
public import Obfuscation.Lib.FE1.OrderQuadNativeApprox
import Obfuscation.Lib.FE1.OrderSuffixLaw

/-!
Checks that the selector data, earlier completed words, and root matrix can be
fixed independently of the active receiving description.
Outside Lean: Mathlib's PMF bind and map laws and Lean's function update and
dependent transport.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ} (S : SetupPlan C I o)

/-- The fixed descriptions outside the active level and the raw fair coin words. -/
abbrev OrderSelectorAdvice := C.LevelDescriptions I × S.OrderQuadFairCoins

def orderSelectorAdviceLaw : PMF S.OrderSelectorAdvice :=
  orderQuadAdviceLaw C I (PMF.uniformOfFintype S.OrderQuadFairCoins)

abbrev OrderSelectorData (t : Fin C.levels)
    (i : Fin (S.plan.instructions.incoming t).length) :=
  let node := S.SelectorContinuationNode t i
  SelectorData C.pairing (C.groupIndex I) node.matchingCap (Fin node.grids) (Fin node.matchings)
    S.OrderSelectorAdvice

/-- Prepare the selector data without referring to the challenge description. -/
def orderSelectorData (x : def_bits I.messageWidth) (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (old t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length) (coin : S.OrderSelectorAdvice) :
    S.OrderSelectorData t i :=
  let H := (S.suffixWithGroups coin.1).honestStateOnFairDraws x fit coin.2
  { H.selectorData old t (S.SelectorContinuationNode t i) with earlier := coin }

def orderSelectorExactAdvice (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (old t : Fin C.levels) (i : Fin (S.plan.instructions.incoming t).length)
    (coin : S.OrderSelectorAdvice) (d : C.pairing.Desc (C.groupIndex I)) (phase : SelectorOrderPhase) : BitLaw n :=
  let A := S.suffixWithGroups coin.1
  let H := A.honestStateOnFairDraws x fit coin.2
  let data := S.orderSelectorData x fit old t i coin
  (selectorOrderPowers (S.SelectorContinuationNode t i) d data phase).bind fun powers =>
    A.selectorContinuationExact t i (H.selectorContinuationAdvice old t) H.completeLevel H.encryption.powerB
      ⟨d, powers⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- All three fixed parts of the readout agree when the receiving description varies. -/
theorem orderSelectorExactAdvice_eq (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) (correct : S.plan.InstructionsCorrect)
    (old t : Fin C.levels) (prev : InstructionList.previousLevel t = some old)
    (i : Fin (S.plan.instructions.incoming t).length) (coin : S.OrderSelectorAdvice)
    (d : C.pairing.Desc (C.groupIndex I)) (phase : SelectorOrderPhase) :
    let T := (S.suffixWithGroups coin.1).orderContinuationPlan t d
    let K := T.honestStateOnFairDraws x fit coin.2
    K.finishOrderSelection (n := n) t (K.selectorColumns old t i.val phase) =
      S.orderSelectorExactAdvice x fit old t i coin d phase := by
  let A := S.suffixWithGroups coin.1
  let groups := A.orderContinuationGroups t d
  let T := A.suffixWithGroups groups
  let H := A.honestStateOnFairDraws x fit coin.2
  let K := T.honestStateOnFairDraws x fit coin.2
  have live : T.groups t = d := by simp only [T, groups, suffixWithGroups, orderContinuationGroups, ite_true]
  have unchanged (j : Fin C.levels) (hj : j < t) : A.groups j = groups j := by
    simp only [groups, orderContinuationGroups, ne_of_lt hj, ite_false]
  have step := InstructionList.previousLevel_succ prev
  have hOld (j : Fin C.levels) (hj : j ≤ old) : A.groups j = groups j :=
    unchanged j (show j.val < t.val by change j.val ≤ old.val at hj; omega)
  have tail : H.setupTail = K.setupTail := rfl
  have tape : H.encryption.tape = K.encryption.tape := rfl
  have seeds : H.encryption.seeds = K.encryption.seeds := rfl
  have shares : H.encryption.inputShares = K.encryption.inputShares := rfl
  have hAdvice := H.selectorContinuationAdvice_congr_across_groups K old t hOld tail tape seeds hPlan
  have hData := H.selectorData_congr_across_groups K old t hOld tail tape seeds hPlan (S.SelectorContinuationNode t i)
  have hPrior (j : Fin C.levels) (hj : j < t) : H.completeLevel j = K.completeLevel j :=
    H.completeLevel_congr_across_groups K j (fun k hk => unchanged k (lt_of_le_of_lt hk hj))
      tail tape seeds shares hPlan correct
  have hB : H.encryption.powerB = K.encryption.powerB :=
    H.powerB_congr_across_groups K (unchanged ⟨0, S.hk⟩ (show 0 < t.val by omega)) rfl
  change K.finishOrderSelection t (K.selectorColumns old t i.val phase) = _
  rw [K.selectorFinish_eq_continuation i phase, orderSelectorExactAdvice]
  let node := S.SelectorContinuationNode t i
  have hPowers (d' : C.pairing.Desc (C.groupIndex I)) :
      selectorOrderPowers node d' (K.selectorData old t node) phase =
        selectorOrderPowers node d' (S.orderSelectorData x fit old t i coin) phase := by
    rw [← hData]
    cases phase <;> rfl
  have updated : T.orderContinuationGroups t d = A.orderContinuationGroups t d := by
    funext j
    by_cases hit : j = t
    · subst j
      simp only [orderContinuationGroups, ite_true]
    · simp only [orderContinuationGroups, hit, ite_false, T, suffixWithGroups, groups]
  have agree (d' : C.pairing.Desc (C.groupIndex I)) :
      d' = d →
      ∀ powers : node.PowerArray d',
      T.selectorContinuationExact (n := n) t i (K.selectorContinuationAdvice old t)
        K.completeLevel K.encryption.powerB ⟨d', powers⟩ =
      A.selectorContinuationExact t i (H.selectorContinuationAdvice old t)
        H.completeLevel H.encryption.powerB ⟨d', powers⟩ := by
    intro h
    subst d'
    intro powers
    unfold selectorContinuationExact
    dsimp only
    rw [hAdvice, hB]
    apply congrArg (selectorContinuationColumnsExact i (K.selectorContinuationAdvice old t) ⟨d, powers⟩).bind
    funext columns
    apply congrArg (quadOrderFromPowers (S.plan.orderForms (C.rows I S.wirings) S.sharing d t)
      (fun j => columns[j.val]?.getD 0)).bind
    funext word
    have prior := (T.orderContinuationPlan t d).orderContinuation_congr_before (n := n) t K.completeLevel
      H.completeLevel K.encryption.powerB word (fun j hj => (hPrior j hj).symm)
    let finish (gs : C.LevelDescriptions I) :=
      (A.suffixWithGroups gs).orderContinuation (n := n) t H.completeLevel K.encryption.powerB word
    exact prior.trans (congrArg finish updated)
  let left (d' : C.pairing.Desc (C.groupIndex I)) := (selectorOrderPowers node d' (K.selectorData old t node) phase).bind
    (fun powers => T.selectorContinuationExact (n := n) t i (K.selectorContinuationAdvice old t)
      K.completeLevel K.encryption.powerB ⟨d', powers⟩)
  change left (T.groups t) = _
  rw [live]
  unfold left
  rw [hPowers]
  apply congrArg (selectorOrderPowers node d (S.orderSelectorData x fit old t i coin) phase).bind
  exact funext (agree d rfl)

end Obfuscation.FE1.SetupPlan

end
