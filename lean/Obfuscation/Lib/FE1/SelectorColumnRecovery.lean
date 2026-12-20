module

public import Obfuscation.Lib.FE1.DecryptColumnOrder
public import Obfuscation.Lib.FE1.HonestQuadraticDecrypt
public import Obfuscation.Lib.FE1.OrderReshareCoordinates
import Obfuscation.Lib.FE1.OrderSelectorReadout
import Obfuscation.Lib.FE1.PublicWorkIssuedKey
import Obfuscation.Proofs.lem_selector_correct

/-!
Outside Lean: Mathlib's `zero_smul`, `one_smul`, and Lean's
`List.mem_iff_get`, `List.length_flatMap`, `List.getElem?_map` and option equations.
Checks that the native selector reads its two output words at each public
address and recovers the omitted triple of the actual predecessor ciphertext.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

private theorem pair_generator_bracket (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (z : F.Scalar κ d) : F.pairing κ d (F.generator .one κ d) (bracketElement F .two κ d z) =
      bracketElement F .target κ d z := by
  simpa only [show bracketElement F .one κ d 1 = F.generator .one κ d by simp [bracketElement],
    one_mul] using pair_bracketElement F κ d 1 z

private theorem selectorRecoverEncoded_description {F : def_pairing} {κ r : ℕ} (old next : F.Desc κ)
    (words : SelectorTargetWords F κ r) :
    selectorRecoverEncoded (EncodedGroup.ofDescription F κ old) (EncodedGroup.ofDescription F κ next) r words =
      selectorRecover F κ r next (F.encodeDesc κ old) words := by
  let zero := F.encode .target κ next (bracketElement F .target κ next 0)
  let one := F.encode .target κ next (bracketElement F .target κ next 1)
  have hzero : (EncodedGroup.ofDescription F κ next).zero .target = zero := by
    simp only [EncodedGroup.ofDescription_zero, zero, bracketElement, zero_smul]
  have hone : (EncodedGroup.ofDescription F κ next).generator .target = one := by
    simp only [EncodedGroup.ofDescription_generator, one, bracketElement, one_smul]
  have diff : zero ≠ one := by
    intro same
    exact zero_ne_one (bracketElement_injective F .target κ next
      ((F.format κ).encode_injective .target next same))
  have read : (EncodedGroup.ofDescription F κ next).readBit = fun word => decide (word = one) := by
    funext word
    unfold EncodedGroup.readBit
    rw [hzero, hone]
    by_cases eq : word = zero <;> simp [eq, diff]
  unfold selectorRecoverEncoded selectorRecover
  rw [hzero, hone, read]

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o} (H : OrderHonestState S)

private theorem targetColumns_selection (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hIns : S.plan.InstructionsCorrect) {old t : Fin C.levels}
    (hp : InstructionList.previousLevel t = some old)
    (hP : C.pairing.order (C.groupIndex I) (S.groups t) < 2 ^ C.orderBits I)
    (node : SelectionInstructions) (hn : node ∈ (S.plan.instructions.levels old).selectors)
    (pair : node.Omission) (guess : SelectorGuess node.matchingCap)
    (bit : SelectorPayloadBit C.pairing (C.groupIndex I)) (out : Fin 2) :
    (H.targetColumns t)[node.outputColumn pair guess bit out]? =
      some (C.pairing.encode .target (C.groupIndex I) (S.groups t)
        (bracketElement C.pairing .target (C.groupIndex I) (S.groups t)
          (selectorOutput (H.selectorTape old t node) ((H.selectorData old t node).base pair)
            (H.selectorData old t node).row pair ((H.selectorData old t node).sum pair).val guess bit out))) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let d := S.groups t
  let value := selectorOutput (H.selectorTape old t node) ((H.selectorData old t node).base pair)
    (H.selectorData old t node).row pair ((H.selectorData old t node).sum pair).val guess bit out
  let nodes := S.plan.instructions.incoming t
  let columns (n : SelectionInstructions) := n.columnPowers
    (selectorPowersOnTape d (H.selectorData old t n) (H.selectorTape old t n))
  have hin : node ∈ nodes := by
    rw [show nodes = (S.plan.instructions.levels old).selectors from PublicPlan.incoming_eq_of_prev hp]
    exact hn
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hin
  let addr := node.outputColumn pair guess bit out
  let localAddr := addr - node.columnStart
  have hAddr : node.columnStart + localAddr = addr := by
    simp only [localAddr, addr, SelectionInstructions.outputColumn]
    omega
  have hLocal : (columns node)[localAddr]? = some (bracketElement F .two κ d value) := by
    unfold columns SelectionInstructions.columnPowers
    rw [List.getElem?_map, show (node.outputOrder F κ)[localAddr]? = some (pair, guess, bit, out) from
      node.outputOrder_at pair guess bit out]
    rfl
  have hLen (n : SelectionInstructions) : (columns n).length = n.outputCount F κ :=
    (List.length_map ..).trans (n.order_lengths F κ).2.2
  have hInside : localAddr < (columns (nodes.get i)).length := by
    rw [hi]
    exact (List.getElem?_eq_some_iff.mp hLocal).choose
  have hBefore : ((nodes.take i.val).map fun n => (columns n).length).sum = node.columnStart := by
    have h := (PublicPlan.incoming_offsets hIns hp i).2.2
    change (nodes.get i).columnStart = ((nodes.take i.val).map fun n => n.outputCount F κ).sum at h
    rw [hi] at h
    simpa only [hLen] using h.symm
  have hRead := selectorBlock_get nodes columns i localAddr hInside
  rw [hBefore, hAddr, hi, hLocal] at hRead
  have htotal : (nodes.flatMap columns).length = S.plan.columns t := by
    have ht : t.val ≠ 0 := by have := previousLevel_some hp; omega
    simp only [List.length_flatMap, hLen, InstructionList.keyColumnCount, ht, ite_false]
    rfl
  let j : Fin (S.plan.columns t) := ⟨addr, htotal ▸ (List.getElem?_eq_some_iff.mp hRead).choose⟩
  have atNum := H.quadOrderSelector_columns shape hPlan hIns hp hP j
  change bracketElement F .two κ d (quadValue (H.quadData t).z₁ (H.quadData t).z₂
      ((H.quadData t).forms j)) = ((nodes.flatMap columns)[addr]?).getD 0 at atNum
  rw [hRead, Option.getD_some] at atNum
  have atTarget := congrArg (F.pairing κ d (F.generator .one κ d)) atNum
  simp only [pair_generator_bracket] at atTarget
  exact (H.targetColumns_at t j).trans (congrArg (fun z => some (F.encode .target κ d z)) atTarget)

set_option maxHeartbeats 900000 in
theorem recoverSelectorPair (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hIns : S.plan.InstructionsCorrect) {old t : Fin C.levels}
    (hp : InstructionList.previousLevel t = some old)
    (hOrderOld : 4 * C.matrixSide I < C.pairing.order (C.groupIndex I) (S.groups old))
    (hOrderNext : 4 * C.matrixSide I < C.pairing.order (C.groupIndex I) (S.groups t))
    (hP : C.pairing.order (C.groupIndex I) (S.groups t) < 2 ^ C.orderBits I)
    (node : SelectionInstructions) (hn : node ∈ (S.plan.instructions.levels old).selectors)
    (pair : node.Omission) :
    let pk := (S.issue H.setupTail).publicKey
    let nextG := (pk.quad t).group
    let oldG := (pk.quad old).group
    let j := H.selectorPosition old t hPlan hIns node hn pair
    ∃ good, selectorRecoverEncoded oldG nextG node.matchingCap
      (fun guess bit out => (H.targetColumns t)[node.outputColumn pair guess bit out]?.getD (nextG.zero .target)) =
      some (good, selectorEncodeOmitted (quadOmittedAt (H.fullCiphertext old) j)) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let pk := (S.issue H.setupTail).publicKey
  let G := (pk.quad t).group
  let data := H.selectorData old t node
  let j := H.selectorPosition old t hPlan hIns node hn pair
  let master := S.quadMaster old H.setupTail
  let tape := H.selectorTape old t node
  have hBase : data.base pair = quadOmittedBase master.publicKey (H.fieldRows old) j :=
    dite_eq_left j.isLt
  obtain ⟨src, _, _, hcap, _⟩ := (hIns.2.1 old).2.2.2.2.2.2.2.2.2.2 node hn
  have pos : 0 < node.matchingCap := by
    rw [hcap]
    exact S.plan.descent.schedule.r_pos _ src.2
  have cap : node.matchingCap ≤ C.matrixSide I := by
    rw [hcap]
    exact S.plan.descent.schedule.r_le S.plan.descent.rowsPos S.plan.descent.admissible src.2
  have hNum := H.selectorData_sum_le old t hPlan hIns hn pair
  let good := tape.unshift pair (privateSumDigits node.matchingCap (data.sum pair))
  have read := (lem_selector_correct cap pos F κ (S.groups old) (S.groups t) hOrderOld hOrderNext tape
    master.publicKey (H.fieldRows old) pair j (data.sum pair) hNum).2.2.2.2
  let words (guess : SelectorGuess node.matchingCap) (bit : SelectorPayloadBit F κ) (out : Fin 2) :=
    (H.targetColumns t)[node.outputColumn pair guess bit out]?.getD (G.zero .target)
  have hwords : words = selectorTargetWords F κ (S.groups t)
      (selectorOutput tape (quadOmittedBase master.publicKey (H.fieldRows old) j) (H.fieldRows old).r₁
        pair (data.sum pair).val) := by
    funext guess bit out
    unfold words
    rw [H.targetColumns_selection shape hPlan hIns hp hP node hn pair guess bit out, Option.getD_some]
    change F.encode .target κ (S.groups t) (bracketElement F .target κ (S.groups t)
      (selectorOutput tape (data.base pair) (H.fieldRows old).r₁ pair (data.sum pair).val guess bit out)) = _
    rw [hBase]
    rfl
  have hFull : quadOmittedAt (H.fullCiphertext old) j =
      quadOmitted master.publicKey (H.fieldRows old) j (data.sum pair).val := by
    have hz := H.selectorData_position_read old t hPlan hIns node hn pair
    change (H.quadData old).z₂ j = ((data.sum pair).val : F.Scalar κ (S.groups old)) at hz
    change quadOmitted master.publicKey (H.fieldRows old) j ((H.quadData old).z₂ j) = _
    rw [hz]
  refine ⟨good, ?_⟩
  change selectorRecoverEncoded (pk.quad old).group G node.matchingCap words = _
  rw [hwords, show G = _ from S.issue_group_eq H.setupTail t, S.issue_group_eq H.setupTail old,
    selectorRecoverEncoded_description, show quadOmittedAt (H.fullCiphertext old) (H.selectorPosition old t hPlan hIns node hn pair) = _ from hFull]
  exact read

end OrderHonestState

end Obfuscation.FE1

end
