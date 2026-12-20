module

public import Obfuscation.Lib.Bilinear.ForestLevelDependence
public import Obfuscation.Lib.FE1.OrderSelectorSums
import Obfuscation.Lib.FE1.DescentLayoutLaw

/-!
Outside Lean: Lean's `Sigma.mk.inj_iff`, `Subtype.ext`, and
`List.getElem?_eq_getElem`.
Checks that the native level state and numerical values depend only on
weights used at strictly earlier levels in lem:order.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {k M m roots pBits : ℕ}

private theorem alignShape_state_eq {r : Fin k} {w : ℕ} {shape : Shape M}
    (S : State M m r w) (h : S.shape = shape) :
    { shape := shape, width_pos := S.width_pos,
      multiplier := by rw [← h]; exact S.multiplier,
      table := by rw [← h]; exact S.table } = S := by
  subst shape
  cases S
  rfl

private theorem layoutState_eq_val {L : RealisationLayout k M} (E : L.States m) (i : Fin L.count) :
    L.state E i = (E i).val :=
  alignShape_state_eq (E i).val (E i).property

private theorem packState_injective {round : Fin k} {width : ℕ} {A B : State M m round width}
    (h : RealisationLayout.packState A = RealisationLayout.packState B) : A = B := by
  have inner : (⟨width, A⟩ : Σ w : ℕ, State M m round w) = ⟨width, B⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact eq_of_heq (Sigma.mk.inj_iff.mp inner).2

private theorem descentLevelStates_congr {s : Schedule k} {a b : List (ForestNode s M m roots pBits)}
    {shapes : List (ForestNodeShape k M roots pBits)}
    (aShape : forestPublicShape a = shapes) (bShape : forestPublicShape b = shapes)
    (t : ℕ) (same : levelNodes a t = levelNodes b t) :
    descentLevelStates a shapes aShape t = descentLevelStates b shapes bShape t := by
  funext i
  have ai : i.val < (levelNodes a t).length := (Fin.cast (descentLevelLength aShape t).symm i).isLt
  have bi : i.val < (levelNodes b t).length := (Fin.cast (descentLevelLength bShape t).symm i).isLt
  have nodes : descentLevelNode aShape t i = descentLevelNode bShape t i := by
    have eq := congrArg (fun l : List (ForestNode s M m roots pBits) => l[i.val]?) same
    simpa only [descentLevelNode, List.getElem?_eq_getElem ai, List.getElem?_eq_getElem bi,
      Option.some.injEq, Fin.val_cast, List.get_eq_getElem] using eq
  apply Subtype.ext
  rw [← layoutState_eq_val, ← layoutState_eq_val]
  apply packState_injective
  rw [descentLevelState_pack, descentLevelState_pack, nodes]

namespace DescentPlan

variable (D : DescentPlan k M m roots pBits)

theorem statesAt_congr_le (weights weights' : D.Weights) (arrays : Fin roots → Arrays k M m)
    {t cutoff : ℕ} (hle : t ≤ cutoff)
    (same : ∀ address, address.level < cutoff → ∀ step shape i, weights address step shape i = weights' address step shape i) :
    D.statesAt t (D.numericalForest weights arrays) = D.statesAt t (D.numericalForest weights' arrays) := by
  cases hd : D.direct
  · have aShape := D.numericalForest_shape_eq (weights := weights) (arrays := arrays) hd
    have bShape := D.numericalForest_shape_eq (weights := weights') (arrays := arrays) hd
    unfold statesAt levelLayout
    dsimp only
    rw [dite_eq_left aShape, dite_eq_left bShape]
    exact descentLevelStates_congr aShape bShape t
      (descentForest_levelNodes_congr D.addresses D.rule weights weights' D.roundsPos D.rowsPos D.admissible arrays hle same)
  · funext i
    have empty : (D.levelLayout t).count = 0 := by
      simp [levelLayout, forestShapes, hd, descentLevelLayout, descentLevelShapes]
    exact Fin.elim0 (Fin.cast empty i)

theorem numericalFirst_congr_le (weights weights' : D.Weights) (arrays : Fin roots → Arrays k M m)
    {t cutoff : ℕ} (hle : t ≤ cutoff)
    (same : ∀ address, address.level < cutoff → ∀ step shape i, weights address step shape i = weights' address step shape i) :
    D.numericalFirst (D.numericalForest weights arrays) t = D.numericalFirst (D.numericalForest weights' arrays) t := by
  unfold numericalFirst
  simp only [D.statesAt_congr_le weights weights' arrays hle same]

theorem numericalSecond_congr_le (weights weights' : D.Weights) (arrays : Fin roots → Arrays k M m)
    {t cutoff : ℕ} (hle : t ≤ cutoff)
    (same : ∀ address, address.level < cutoff → ∀ step shape i, weights address step shape i = weights' address step shape i)
    (includeSums : Bool) :
    D.numericalSecond arrays (D.numericalForest weights arrays) t includeSums =
      D.numericalSecond arrays (D.numericalForest weights' arrays) t includeSums := by
  unfold numericalSecond
  simp only [D.statesAt_congr_le weights weights' arrays hle same]

end DescentPlan

end Obfuscation.FE1

end
