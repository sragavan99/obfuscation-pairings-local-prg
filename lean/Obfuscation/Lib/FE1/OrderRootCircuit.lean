module

public import Obfuscation.Lib.FE1.OrderFormCircuit

/-!
Checks the level-zero quadratic simulator from the ordered root powers and
fixed public plan, with a live group description.
Outside Lean: Mathlib's finite index transport and probability estimates used
by `Configuration.quadSimulatorBounded_dist`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

namespace PublicPlan

variable {C : Configuration} {I : Instance} (P : PublicPlan C I)

/-- Put the powers in the root quadratic instance's public column order. -/
def rootOrderPowers (hk : 0 < C.levels) {d : C.pairing.Desc (C.groupIndex I)}
    (powers : RootPowerView C I d) :
    Fin (P.columns ⟨0, hk⟩) → C.pairing.Carrier .two (C.groupIndex I) d :=
  fun j => powers.columnPower ((rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I)
    (C.groupW I) (C.sharingIndex I) (C.formulaBound I)).symm (Fin.cast (by rfl) j))

theorem simulateOrderFromRoot_eq_bind (descriptions : C.LevelDescriptions I) (rows : C.Rows I)
    (data : PublicPlan.SharingData (C := C) (I := I)) (hk : 0 < C.levels)
    (powers : RootPowerView C I (descriptions ⟨0, hk⟩)) :
    P.simulateOrderFromRoot descriptions rows data hk powers =
      (quadOrderFromPowers (P.orderForms rows data (descriptions ⟨0, hk⟩) ⟨0, hk⟩)
        (P.rootOrderPowers hk powers)).bind fun result =>
          match result with
          | none => PMF.pure none
          | some word => P.simulateOrderSuffix descriptions rows data 1
              (Function.update (fun _ _ => false) ⟨0, hk⟩ word) :=
  by
    unfold simulateOrderFromRoot rootOrderPowers
    dsimp only
    congr 1
    funext result
    cases result <;> rfl

/-- The root quadratic circuit may take every encoded power by a wire projection. -/
theorem rootSimulator_computes {α : Type} {n width w rawCost powerCost : ℕ} {src : α → def_bits n}
    (K : QuadProcessor C.pairing (C.groupIndex I) src)
    (rows : C.Rows I) (data : PublicPlan.SharingData (C := C) (I := I)) (hk : 0 < C.levels)
    {powers : (x : α) → RootPowerView C I (K.desc x)}
    {raw : α → QuadSimulatorSlot (P.firstWidth ⟨0, hk⟩) (P.secondWidth ⟨0, hk⟩) → def_bits w}
    (formsFit : ∀ q i, (P.coefficient rows data ⟨0, hk⟩ q i).natAbs < 2 ^ width)
    (readPower : ∀ j, K.GroupComputes .two (fun x => (P.rootOrderPowers hk (powers x)) j) powerCost)
    (read : ∀ i, QuadComputes src (fun x => raw x i) rawCost) :
    QuadComputes src (fun x => encodeQuadSimulatorResult
      (quadSimulatorBounded (P.orderForms rows data (K.desc x) ⟨0, hk⟩)
        (P.rootOrderPowers hk (powers x)) (raw x)))
      (quadSimulatorGates C.pairing (C.groupIndex I) (P.firstWidth ⟨0, hk⟩) (P.secondWidth ⟨0, hk⟩)
        (P.columns ⟨0, hk⟩) (quadProcessorUnit C.pairing (C.groupIndex I) +
          orderFormScalarGates C.pairing (C.groupIndex I) width + powerCost +
          (rawCost + C.pairing.gateBound (C.groupIndex I) +
            (C.pairing.scalarLength (C.groupIndex I) + w * (22 * (C.pairing.scalarLength (C.groupIndex I) + 1) + 3))))) :=
  quadSimulatorBounded_computes K (P.orderForms_computes K rows data ⟨0, hk⟩ formsFit) readPower read

end PublicPlan

end Obfuscation.FE1

end
