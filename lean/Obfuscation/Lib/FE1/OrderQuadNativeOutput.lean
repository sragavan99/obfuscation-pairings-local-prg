module

public import Obfuscation.Lib.FE1.OrderQuadLiveSource
import Obfuscation.Lib.FE1.OrderContinuation

/-!
Checks the payload of the native quadratic auxiliary law and its active phase.
Outside Lean: Lean's `Function.update_self`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SetupPlan

open Cslib.Circuits

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

/-- Only strict predecessor levels enter the continuation payload. -/
def nativeQuadPrior {A : SetupPlan C I o} (H : OrderHonestState A) (t : Fin C.levels) :
    A.plan.CompleteLevelWords := fun j => if j < t then H.completeLevel j else fun _ => false

variable (t : Fin C.levels) (msg : def_bits I.messageWidth)
variable (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
variable (coin : S.OrderQuadFairCoins)

/-- Replace the auxiliary payload while transporting all field-valued coordinates. -/
def quadAuxWithPayload {F : def_pairing} {κ u v q a b : ℕ} {d e : F.Desc κ}
    (h : d = e) (out : QuadAuxData (F.Scalar κ d) u v q a) (payload : def_bits b) :
    QuadAuxData (F.Scalar κ e) u v q b :=
  { data := payload
    z₁ := fun i => cast (congrArg (F.Scalar κ) h) (out.z₁ i)
    z₂ := fun i => cast (congrArg (F.Scalar κ) h) (out.z₂ i)
    forms := fun r i => cast (congrArg (F.Scalar κ) h) (out.forms r i) }

private theorem quadOrderGivenGroup_transport {F : def_pairing} {κ u v q a b : ℕ} {d e : F.Desc κ}
    (h : d = e) (out : QuadAuxData (F.Scalar κ d) u v q a) (payload : def_bits b) (phase : QuadOrderPhase) :
    quadOrderGivenGroup (@quadAuxWithPayload F κ u v q a b d e h out payload) phase =
      quadOrderGivenGroup out phase := by
  cases h
  cases phase <;> rfl

/-- The native auxiliary word at the live description, with the readout payload attached. -/
def nativeQuadOutput (d : C.pairing.Desc (C.groupIndex I)) :
    QuadAuxData (C.pairing.Scalar (C.groupIndex I) d) (S.plan.firstWidth t) (S.plan.secondWidth t)
      (S.plan.columns t) S.orderViewInputWidth :=
  let H := S.nativeQuadHonest t msg fit coin d
  let h : (S.withActiveGroup t d).groups t = d := Function.update_self t d S.groups
  let A := H.quadData t
  let payload := S.orderContinuationAdvice H.encryption.powerB (nativeQuadPrior (A := S.withActiveGroup t d) H t)
  @quadAuxWithPayload C.pairing (C.groupIndex I) (S.plan.firstWidth t) (S.plan.secondWidth t)
    (S.plan.columns t) 0 S.orderViewInputWidth _ _ h A payload

/-- The payload and description transport preserve the local quadratic phase law. -/
theorem nativeQuadOutput_phase (d : C.pairing.Desc (C.groupIndex I)) (phase : QuadOrderPhase) :
    quadOrderGivenGroup (F := C.pairing) (κ := C.groupIndex I) (d := d)
      (S.nativeQuadOutput t msg fit coin d) phase =
    quadOrderGivenGroup (F := C.pairing) (κ := C.groupIndex I) (d := (S.withActiveGroup t d).groups t)
      ((S.nativeQuadHonest t msg fit coin d).quadData t) phase := by
  simp only [nativeQuadOutput, quadOrderGivenGroup_transport]

end Obfuscation.FE1.SetupPlan
