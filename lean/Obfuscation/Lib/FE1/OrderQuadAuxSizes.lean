module

public import Obfuscation.Lib.FE1.OrderEarlierQuadCircuit
public import Obfuscation.Lib.FE1.OrderContinuationCircuit
public import Obfuscation.Lib.FE1.SelectorPointerCircuit

/-!
Outside Lean: none.
Checks the gate and port allowances used by the native quadratic auxiliary
circuit with a live description.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open ExpGarbling

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

def nativeQuadReadCost (_S : SetupPlan C I o) : ℕ :=
  1 + SelectorPointerCircuit.weightCost C.pairing (C.groupIndex I) (C.scalarTapeWidth I)

def nativeQuadPrefixGates : ℕ :=
  let F := C.pairing
  let κ := C.groupIndex I
  let ell := C.scalarTapeWidth I
  (∑ j : Fin C.levels, earlierQuadGates F κ (S.plan.firstWidth j) (S.plan.secondWidth j)
    (S.plan.columns j) (OrderHonestState.quadInputEntryGates S j S.nativeQuadReadCost)) +
      2 * wB ell * (quadOrderTapeGateCost F κ ell + 2 * quadProcessorUnit F κ)

def nativeQuadAuxGates (t : Fin C.levels) : ℕ :=
  S.orderViewInputWidth * S.nativeQuadPrefixGates +
    OrderHonestState.quadAuxGateBound S t S.nativeQuadReadCost (orderFormWidth C I)

def nativeQuadAuxSize (t : Fin C.levels) : ℕ :=
  let F := C.pairing
  let κ := C.groupIndex I
  let d := F.descriptionLength κ
  let m := C.levels * d
  d + 3 * m + 2 * quadAuxLength F κ (S.plan.firstWidth t) (S.plan.secondWidth t)
    (S.plan.columns t) S.orderViewInputWidth + 3 * (m + S.nativeQuadAuxGates t + 2)

end Obfuscation.FE1.SetupPlan

end
