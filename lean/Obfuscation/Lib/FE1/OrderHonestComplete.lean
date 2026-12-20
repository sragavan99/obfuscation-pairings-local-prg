module

public import Obfuscation.Defs.FE1.OrderLaws
import Obfuscation.Lib.FE1.OrderQuadCodec

/-!
Outside Lean: Mathlib's `Finset.mem_filter` and Lean's list and array
lookup equations.

Checks that filling the private ciphertext fields and erasing them again
reproduces the transmitted native view in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1.OrderHonestState

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o n : ℕ}
  {S : SetupPlan C I o}

private theorem completeLevel_key (H : OrderHonestState S) (t : Fin C.levels) :
    (S.plan.splitCompleteLevel t (H.completeLevel t)).publicKey = (S.issue H.setupTail).publicKey.levels t := by
  simp only [PublicPlan.splitCompleteLevel, completeLevel, quadSplitView_encode]
  rfl

private theorem completeLevel_keys (H : OrderHonestState S) (t : Fin C.levels) :
    (S.plan.splitCompleteLevel t (H.completeLevel t)).keys = (S.issue H.setupTail).keys t := by
  simp only [PublicPlan.splitCompleteLevel, completeLevel, quadSplitView_encode]
  rfl

private theorem secondList_some_of_easy (E : EncryptionState C I) (t : Fin C.levels)
    (j : EasyPosition (E.pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t)) :
    ∃ z, E.secondList t (E.incoming t).2.toArray j.val = some z := by
  have easy : ¬ E.pk.instructions.isOmitted t j.val.val = true :=
    fun h => j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  unfold EncryptionState.secondList
  cases h : (E.pk.instructions.levels t).second[j.val.val]? with
  | none => exact ⟨_, rfl⟩
  | some opt =>
    cases opt with
    | none =>
      exact (easy (by simp [InstructionList.isOmitted, h])).elim
    | some prod => exact ⟨_, rfl⟩

set_option maxHeartbeats 600000 in
private theorem completeLevel_sent (H : OrderHonestState S) (t : Fin C.levels) :
    (PartialQuadWords.erase (quadSplitCiphertext
      (S.plan.splitCompleteLevel t (H.completeLevel t)).ciphertext)
      (S.plan.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t)).word =
      (H.encryption.levelCiphertext t).word := by
  obtain ⟨tail, ⟨pk, rawB, shares, seeds, tape⟩, heq⟩ := H
  dsimp only at heq
  subst pk
  let E : EncryptionState C I := ⟨(S.issue tail).publicKey, rawB, shares, seeds, tape⟩
  let H : OrderHonestState S := ⟨tail, E, rfl⟩
  let master := S.quadMaster t tail
  let omitted := S.plan.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t
  let onWire := fun j : EasyPosition omitted => (E.secondList t (E.incoming t).2.toArray j.val).getD 0
  have hpk : E.pk.quad t = quadPublicKeyWords master.publicKey :=
    quadSplitPublicKey_encode master.publicKey
  have same (j : EasyPosition omitted) :
      ((onWire j).val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) = (H.quadData t).z₂ j.val := by
    obtain ⟨z, hz⟩ := secondList_some_of_easy E t j
    have hcast (eqWidth : S.plan.secondWidth t = E.pk.instructions.secondWidth t) :
        Fin.cast eqWidth j.val = (j.val : Fin (E.pk.instructions.secondWidth t)) := by
      apply Fin.ext
      simp only [Fin.val_cast]
    dsimp only [onWire, quadData, H]
    rw [hcast, hz]
    rfl
  have aligned := quadEncryptWords_encode_val master.publicKey (E.pk.quad t) hpk (E.rows t)
    (E.firstList t) (H.quadData t).z₂ omitted onWire same
  refine congrArg (PartialQuadWords.word (F := C.pairing) (κ := C.groupIndex I) (u := S.plan.firstWidth t)) ?_
  change _ = quadEncryptWords (E.pk.quad t) (E.rows t) (E.firstList t) omitted onWire
  change PartialQuadWords.erase (quadSplitCiphertext (S.plan.splitCompleteLevel t (H.completeLevel t)).ciphertext)
    omitted = _
  simp only [PublicPlan.splitCompleteLevel, completeLevel, quadSplitView_encode]
  exact aligned.symm

set_option maxHeartbeats 600000 in
theorem sentView_completeLevel (H : OrderHonestState S) :
    H.sentView (n := n) = S.packOrderView H.encryption.powerB (some H.completeLevel) := by
  let key : FunctionalKey C I o :=
    ⟨⟨S.wirings, S.plan.instructions,
      fun t => (S.plan.splitCompleteLevel t (H.completeLevel t)).publicKey⟩,
      S.layout, fun t => (S.plan.splitCompleteLevel t (H.completeLevel t)).keys⟩
  have levels : (fun t => (S.plan.splitCompleteLevel t (H.completeLevel t)).publicKey) =
      (S.issue H.setupTail).publicKey.levels := funext (completeLevel_key H)
  have keys : (fun t => (S.plan.splitCompleteLevel t (H.completeLevel t)).keys) =
      (S.issue H.setupTail).keys := funext (completeLevel_keys H)
  have hkey : key = S.issue H.setupTail := by
    unfold key
    rw [levels, keys]
    rfl
  change Cslib.BitString.ofList n (viewWord (S.issue H.setupTail) H.encryption.powerB
    (fun t => (H.encryption.levelCiphertext t).word)) =
      Cslib.BitString.ofList n (viewWord key H.encryption.powerB
        (fun t => (PartialQuadWords.erase
          (quadSplitCiphertext (S.plan.splitCompleteLevel t (H.completeLevel t)).ciphertext)
          (S.plan.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t)).word))
  rw [hkey, show (fun t => (PartialQuadWords.erase
    (quadSplitCiphertext (S.plan.splitCompleteLevel t (H.completeLevel t)).ciphertext)
    (S.plan.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t)).word) = _ from
      funext (completeLevel_sent H)]

end Obfuscation.FE1.OrderHonestState

end
