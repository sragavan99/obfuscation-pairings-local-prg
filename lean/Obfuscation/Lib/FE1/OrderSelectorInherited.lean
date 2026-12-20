module

public import Obfuscation.Lib.FE1.OrderSelectorWeights
public import Obfuscation.Lib.FE1.OrderSelectorSumValue
public import Obfuscation.Lib.FE1.OrderSelectorLists
import Obfuscation.Lib.FE1.SelectorWeightedLaw
import Obfuscation.Proofs.cor_layer_realise

/-!
Outside Lean: Mathlib's finite index transports and integer casts,
and Lean's `Equiv.apply_symm_apply`.

Checks the inherited weighted-child part of each positive-level column in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Bilinear

namespace DescentPlan

variable {k M m roots pBits : ℕ} {F : def_pairing} {κ : ℕ}
  {old next : F.Desc κ}

theorem numericalSelectorWeighted_eval (D : DescentPlan k M m roots pBits)
    (hRule : D.rule = selectorInvocationRule D.schedule M (F.elementLength .one κ) (F.elementLength .two κ))
    (hd : D.direct = false) {α : ℝ} (params : Setup k M m α)
    (ν : Step k) (address : ForestAddress roots pBits) (shape : Shape M)
    (A : State M m ν.round (D.schedule.B M ν.round)) (hShape : A.shape = shape)
    (active : 0 < privateSumCount D.schedule ν (D.addresses address.root) shape)
    (weights : D.Weights) (arrays : Fin roots → Arrays k M m)
    (hArrays : ∀ root, BitArrays (arrays root))
    (hMember : (⟨ν.round, address, A⟩ : ForestNode D.schedule M m roots pBits) ∈
      D.numericalForest weights arrays)
    (tape : SelectorCoins F κ old next (D.schedule.r M ν)
      (SelectorNodeGrid D.schedule ν (D.addresses address.root) shape) (SelectorNodeMatching M D.schedule ν))
    (hP : F.order κ next < 2 ^ pBits)
    (hw : ∀ (i : Fin (invocationCount D.schedule (D.addresses address.root) D.rule ν shape))
      (slot : SelectorInvocation F κ (D.schedule.r M ν)),
      i.val = (selectorInvocationEquiv F κ _ slot).val →
      weights address ν shape i = selectorWeightInvocation D.schedule ν (D.addresses address.root) shape tape hP slot)
    (slot : SelectorOutputSlot F κ (D.schedule.r M ν)
      (SelectorNodeGrid D.schedule ν (D.addresses address.root) shape) (SelectorNodeMatching M D.schedule ν))
    (inner : Fin 2) :
    let t := address.level + 1
    let forest := D.numericalForest weights arrays
    let L := D.levelLayout t
    let hdiv := D.schedule.B_dvd_of_admissible M D.rowsPos D.admissible ν
    quadValue (L.firstValue (D.statesAt t forest))
      (L.secondValue D.schedule (D.levelAddresses t) (D.statesAt t forest))
      (fun ij => selectorWeightedCoefficient F κ D.schedule ν (D.addresses address.root) shape address hdiv
        (descentLevelCoefficient D.schedule D.addresses D.forestShapes t) slot inner ij.1 ij.2) =
      ((tape.matrix slot.2.2.1 slot.1.1 slot.2.1.1 slot.2.2.2 inner).val : ℤ) *
      (tape.column slot.2.2.1 slot.1.2 slot.2.1.2 inner).val *
      selectorNodePrivateSum D.schedule ν (D.addresses address.root) shape A hShape slot.1 := by
  obtain ⟨s, hk, hM, hAd, addresses, rule, direct⟩ := D
  dsimp only at hRule
  subst rule shape
  let W := selectorInvocationRule s M (F.elementLength .one κ) (F.elementLength .two κ)
  let D : DescentPlan k M m roots pBits := ⟨s, hk, hM, hAd, addresses, W, direct⟩
  let t := address.level + 1
  let forest := D.numericalForest weights arrays
  let L := D.levelLayout t
  let maps := D.levelAddresses t
  have same : forestPublicShape forest = D.forestShapes := D.numericalForest_shape_eq hd
  have hStates := descentForest_state_invariants addresses W weights hk hM hAd arrays hArrays
  have hNodup := descentForest_address_nodup addresses W weights hk hM hAd arrays
  have hSub := descentForest_levelClosed addresses W weights hk hM hAd arrays t
  have hWell : L.WellShaped s := descentLevel_wellShaped same t fun n hn => (hStates n hn).1
  have hClosed : L.Closed s maps (descentLevelStates forest D.forestShapes same t) :=
    descentLevel_closed same t addresses hSub hNodup
  have hPublic : L.PublicClosed s maps := descentLevel_publicClosed same t addresses hClosed
  obtain ⟨P, hValid, hRealises⟩ := Obfuscation.cor_layer_realise k M m α params s L maps hWell hPublic
  have hWeight (i : Fin (invocationCount s (addresses address.root) W ν A.shape)) :
      weights address ν A.shape i =
        selectorForestWeightInvocation s ν (addresses address.root) A.shape active tape hP i := by
    unfold selectorForestWeightInvocation
    apply hw i
    rw [Equiv.apply_symm_apply]
    rfl
  rcases slot with ⟨pair, guess, bit, out⟩
  have hEval := selectorWeightedCoefficient_eval s ν addresses address A hk hM hAd active arrays weights tape
    hP hWeight D.forestShapes same hMember P hValid (hRealises _ hClosed) pair guess bit out inner
  have hAlign : D.statesAt t forest = descentLevelStates forest D.forestShapes same t := by
    unfold statesAt levelLayout
    dsimp only
    rw [dite_eq_left same]
  let child := selectorWeightedCoefficient F κ s ν (addresses address.root) A.shape address
    (s.B_dvd_of_admissible M hM hAd ν) (descentLevelCoefficient s addresses D.forestShapes t)
    (pair, guess, bit, out)
  change quadValue (L.firstValue (D.statesAt t forest))
    (L.secondValue s maps (D.statesAt t forest)) (fun ij => child inner ij.1 ij.2) = _
  rw [hAlign]
  exact hEval

end DescentPlan

end Obfuscation.FE1

end
