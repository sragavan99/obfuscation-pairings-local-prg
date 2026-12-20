module

public import Obfuscation.Lib.FE1.OrderReshareLaw
public import Obfuscation.Lib.FE1.OrderSelectorSums
import Obfuscation.Lib.FE1.OrderQuadCodec

/-!
Outside Lean: Mathlib's `Int.toNat_of_nonneg`, Lean's `Array.contains_iff_mem`,
`Array.mem_of_getElem`, and finite-product indexing equations.
Checks that each omitted entry read from the complete predecessor ciphertext
is the same triple described by the native selector data in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1.OrderHonestState

open Cslib.Probability

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}
  (H : OrderHonestState S) (old next : Fin C.levels)
  (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
  (hInstructions : S.plan.InstructionsCorrect)
  (node : SelectionInstructions) (hn : node ∈ (S.plan.instructions.levels old).selectors)

include H next hPlan hInstructions hn in
theorem selectorPosition_lt (p : node.Omission) : node.position p.1 p.2 < S.plan.secondWidth old := by
  obtain ⟨j, hj, _⟩ := H.selectorData_sum_read old next hPlan hInstructions hn p
  rw [hj]
  exact j.isLt

abbrev selectorPosition (p : node.Omission) : Fin (S.plan.secondWidth old) :=
  ⟨node.position p.1 p.2, H.selectorPosition_lt old next hPlan hInstructions node hn p⟩

include hInstructions hn in
private theorem selectorPosition_omitted (p : node.Omission) :
    S.plan.instructions.isOmitted old (node.position p.1 p.2) = true := by
  have size := ((hInstructions.2.1 old).2.2.2.2.2.2.1 node hn).1
  have hpos : p.1.val * node.matchings + p.2.val < node.omissions.size := by
    rw [size]
    have h := (finProdFinEquiv p).isLt
    simpa only [SelectionInstructions.triples, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm] using h
  rw [(hInstructions.2.1 old).2.2.2.2.2.1]
  apply List.any_eq_true.mpr
  refine ⟨node, hn, Array.contains_iff_mem.mpr ?_⟩
  simp only [SelectionInstructions.position, Array.getElem?_eq_getElem hpos, Option.getD_some]
  exact Array.getElem_mem _

private theorem quadData_z₂_omitted (j : Fin (S.plan.secondWidth old))
    (omitted : S.plan.instructions.isOmitted old j.val = true) :
    (H.quadData old).z₂ j = (H.privateSums old j : C.pairing.Scalar (C.groupIndex I) (S.groups old)) := by
  have hp : H.encryption.pk.instructions = S.plan.instructions :=
    congrArg PublicKey.instructions H.publicKey_eq
  unfold InstructionList.isOmitted at omitted
  split at omitted <;> rename_i h
  · unfold quadData EncryptionState.secondList
    dsimp only
    simp only [Fin.val_cast, hp, h, Option.map_none]
  · cases omitted

theorem selectorData_position_read (p : node.Omission) :
    let position := H.selectorPosition old next hPlan hInstructions node hn
    let s := (H.selectorData old next node).sum p
    (H.quadData old).z₂ (position p) = (s.val : C.pairing.Scalar (C.groupIndex I) (S.groups old)) := by
  dsimp only
  obtain ⟨j, hj, hnonneg, _, hsum⟩ := H.selectorData_sum_read old next hPlan hInstructions hn p
  have atJ : H.selectorPosition old next hPlan hInstructions node hn p = j := Fin.ext hj
  have omitted := selectorPosition_omitted old hInstructions node hn p
  rw [atJ, H.quadData_z₂_omitted old j (hj ▸ omitted), hsum]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]

theorem completeLevel_encodedOmissions (p : node.Omission) :
    let pk := (S.quadMaster old H.setupTail).publicKey
    let rows := H.fieldRows old
    let sum := (H.selectorData old next node).sum
    let position := H.selectorPosition old next hPlan hInstructions node hn
    node.encodedOmissions (u := S.plan.firstWidth old) (S.groups old)
      (S.plan.splitCompleteLevel old (H.completeLevel old)).ciphertext p =
      selectorEncodeOmitted (quadOmitted pk rows (position p) (sum p).val) := by
  dsimp only
  unfold SelectionInstructions.encodedOmissions
  dsimp only
  rw [dite_eq_left (H.selectorPosition_lt old next hPlan hInstructions node hn p)]
  simp only [PublicPlan.splitCompleteLevel, completeLevel, quadSplitView_encode, quadEncodedOmittedAt_encode]
  change selectorEncodeOmitted (quadOmitted (S.quadMaster old H.setupTail).publicKey (H.fieldRows old)
      (H.selectorPosition old next hPlan hInstructions node hn p)
      ((H.quadData old).z₂ (H.selectorPosition old next hPlan hInstructions node hn p))) = _
  rw [H.selectorData_position_read old next hPlan hInstructions node hn p]

theorem selectorData_correctPayloads_mask (masks : node.Omission → SelectorMasks C.pairing (C.groupIndex I) (S.groups old))
    (p : node.Omission) :
    let pk := (S.quadMaster old H.setupTail).publicKey
    let rows := H.fieldRows old
    let data := H.selectorData old next node
    let digits := privateSumDigits node.matchingCap (data.sum p)
    let position := H.selectorPosition old next hPlan hInstructions node hn
    ({data with masks := masks}).correctPayloads p = selectorJoinPayload
      (selectorWriteShare (selectorHighShare (quadOmittedBase pk rows (position p)) rows.r₁ (masks p) digits.1))
      (selectorWriteShare (selectorLowShare rows.r₁ (masks p) digits.2)) := by
  dsimp only
  unfold SelectorData.correctPayloads
  have hBase : (H.selectorData old next node).base p =
      quadOmittedBase (S.quadMaster old H.setupTail).publicKey (H.fieldRows old)
        (H.selectorPosition old next hPlan hInstructions node hn p) :=
    dite_eq_left (H.selectorPosition_lt old next hPlan hInstructions node hn p)
  rw [hBase]
  rfl

include hPlan hInstructions hn in
/-- With original mask draws averaged, the law of this node is independent of
the number of omissions replaced by fresh sharings. -/
theorem selectorResharedPowers_const (shared : ℕ) :
    let data := H.selectorData old next node
    let omitted := node.encodedOmissions (u := S.plan.firstWidth old) (S.groups old)
      (S.plan.splitCompleteLevel old (H.completeLevel old)).ciphertext
    (PMF.uniformOfFintype (node.Omission → SelectorMasks C.pairing (C.groupIndex I) (S.groups old))).bind
      (fun masks => selectorResharedPowers node (S.groups old) (S.groups next) shared
        ({data with masks := masks}).correctPayloads omitted) =
    (PMF.uniformOfFintype (node.Omission → SelectorMasks C.pairing (C.groupIndex I) (S.groups old))).bind
      (fun masks => selectorSimulatedPowers (S.groups next) (fun p => selectorWrittenUniformPayload (omitted p) (masks p))) := by
  let data := H.selectorData old next node
  dsimp only
  rw [show node.encodedOmissions (u := S.plan.firstWidth old) (S.groups old)
      (S.plan.splitCompleteLevel old (H.completeLevel old)).ciphertext = _ from
      funext (H.completeLevel_encodedOmissions old next hPlan hInstructions node hn)]
  convert selectorResharedPowers_maskLaw node (S.groups next) (S.quadMaster old H.setupTail).publicKey
    (H.fieldRows old) (H.selectorPosition old next hPlan hInstructions node hn) data.sum shared using 2
  funext masks
  congr 1
  funext p
  exact H.selectorData_correctPayloads_mask old next hPlan hInstructions node hn masks p

end Obfuscation.FE1.OrderHonestState

end

