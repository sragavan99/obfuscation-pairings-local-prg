module

public import Obfuscation.Lib.FE1.OrderRootCircuit
public import Obfuscation.Defs.FE1.OrderTerminal

/-!
Checks the fair-word root sampler and the exact root replacement after an
arbitrary continuation, with the root field-slot charge.
Outside Lean: cslib-frontier's `PMF.dist_bind_le` and Mathlib's `PMF.bind_map`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o n : ℕ} (S : SetupPlan C I o)

abbrev rootLevel : Fin C.levels := ⟨0, S.hk⟩

abbrev rootQuadTape :=
  QuadSimulatorSlot (S.plan.firstWidth S.rootLevel) (S.plan.secondWidth S.rootLevel) →
    def_bits (C.scalarTapeWidth I)

def orderRootTapeLaw : PMF S.rootQuadTape :=
  PMF.uniformOfFintype _

def orderRootDraws : ℕ :=
  9 + 9 * (S.plan.firstWidth S.rootLevel + S.plan.secondWidth S.rootLevel)

/-- Insert the only completed level before invoking the shared suffix processor. -/
def orderStartWords (word : S.plan.CompleteLevelWord S.rootLevel) : S.plan.CompleteLevelWords :=
  Function.update (fun _ _ => false) S.rootLevel word

def orderRootExact (powers : RootPowerView C I (S.groups S.rootLevel)) :
    PMF (Option (S.plan.CompleteLevelWord S.rootLevel)) :=
  quadOrderFromPowers (S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups S.rootLevel) S.rootLevel)
    (S.plan.rootOrderPowers S.hk powers)

def orderRootOnTape (powers : RootPowerView C I (S.groups S.rootLevel)) (tape : S.rootQuadTape) :
    Option (S.plan.CompleteLevelWord S.rootLevel) :=
  quadSimulatorBounded (S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups S.rootLevel) S.rootLevel)
    (S.plan.rootOrderPowers S.hk powers) tape

theorem orderRootOnTape_bounded_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (rootGood : S.groups S.rootLevel ∈ (C.pairing.setup (C.groupIndex I)).support)
    (powers : RootPowerView C I (S.groups S.rootLevel))
    (finish : Option (S.plan.CompleteLevelWord S.rootLevel) → BitLaw n) :
    dist ((S.orderRootExact powers).bind finish)
      (S.orderRootTapeLaw.bind fun tape => finish (S.orderRootOnTape powers tape)) ≤
      (S.orderRootDraws : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  let bounded := S.orderRootTapeLaw.map (S.orderRootOnTape powers)
  have h := C.quadSimulatorBounded_dist I valid shape rootGood
    (S.plan.orderForms (C.rows I S.wirings) S.sharing (S.groups S.rootLevel) S.rootLevel)
    (S.plan.rootOrderPowers S.hk powers)
  rw [dist_comm, ← show bounded.bind finish =
    S.orderRootTapeLaw.bind (fun tape => finish (S.orderRootOnTape powers tape)) by
      rw [PMF.bind_map]; rfl]
  exact (PMF.dist_bind_le bounded (S.orderRootExact powers) finish).trans h

end SetupPlan

end Obfuscation.FE1

end
