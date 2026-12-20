module

public import Obfuscation.Lib.FE1.OrderFairStateKernel
import Obfuscation.Lib.FE1.OrderSelectorEntries

/-!
Checks the same-plan selector readout on fair tape words and on their canonical
field representatives, and bounds the endpoint cost of passing to fair words.
Outside Lean: Mathlib's `PMF.bind` and `PMF.map`, and Lean's list and function
congruence laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o n : ℕ}

private theorem SelectorDrawAgreement.masks_toCoins {F : def_pairing} {κ ell r : ℕ}
    {G M : Type} {old next : F.Desc κ} {left right : SelectorDrawWords F κ r ell G M}
    (h : SelectorDrawAgreement (EncodedGroup.ofDescription F κ old)
      (EncodedGroup.ofDescription F κ next) left right) :
    (left.toCoins old next).masks = (right.toCoins old next).masks := by
  funext pair
  rw [← left.encodedMasks_toCoins (next := next), ← right.encodedMasks_toCoins (next := next), h.masks]

private theorem SelectorDrawAgreement.powers_eq {F : def_pairing} {κ ell r : ℕ}
    {G M : Type} [Fintype G] [Fintype M] {next : F.Desc κ}
    {left right : SelectorDrawWords F κ r ell G M}
    (data : SelectorData F κ r G M Unit)
    (h : SelectorDrawAgreement (EncodedGroup.ofDescription F κ data.old)
      (EncodedGroup.ofDescription F κ next) left right) :
    selectorPowersOnTape next data (left.toCoins data.old next) =
      selectorPowersOnTape next data (right.toCoins data.old next) := by
  have matrix : (left.toCoins data.old next).matrix = (right.toCoins data.old next).matrix := by
    funext bit grid guess i j
    rw [← left.encodedMatrix_toCoins, ← right.encodedMatrix_toCoins, h.matrices]
  have column : (left.toCoins data.old next).column = (right.toCoins data.old next).column := by
    funext bit matching guess i
    rw [← left.encodedColumn_toCoins, ← right.encodedColumn_toCoins, h.columns]
  have shifts : (left.toCoins data.old next).shifts = (right.toCoins data.old next).shifts := h.shifts
  funext pair guess bit entry
  simp only [selectorPowersOnTape, selectorOutput, selectorMaskedOutput, selectorDifference, selectorPayload,
    selectorWrittenHigh, selectorWrittenLow, SelectorCoins.unshift, shifts, matrix, column, h.masks_toCoins]

namespace OrderHonestState

variable {S : SetupPlan C I o} (H K : OrderHonestState S)

private theorem privateSums_eq_of_observations (tape : List Bool)
    (retape : K.encryption = H.encryption.retape tape)
    (agrees : H.encryption.QuadRetapeAgrees tape) (t : Fin C.levels) :
    H.privateSums t = K.privateSums t := by
  obtain ⟨tail, enc, hKey⟩ := K
  change enc = H.encryption.retape tape at retape
  subst enc
  unfold privateSums
  dsimp only
  rw [← agrees.pointers]

private theorem selectorData_eq_of_observations (old next : Fin C.levels) (node : SelectionInstructions)
    (master : S.quadMaster old H.setupTail = S.quadMaster old K.setupTail)
    (rows : H.fieldRows old = K.fieldRows old)
    (sums : H.privateSums old = K.privateSums old)
    (h : SelectorDrawAgreement (EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups old))
      (EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups next))
      (node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape)
      (node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape)) :
    H.selectorData old next node = K.selectorData old next node := by
  have masks : (H.selectorTape old next node).masks = (K.selectorTape old next node).masks :=
    h.masks_toCoins
  simp only [selectorData, master, rows, sums, masks]

end OrderHonestState

namespace SetupPlan

variable (S : SetupPlan C I o)

set_option maxHeartbeats 1000000 in
private theorem selectorWords_agree_canonical (words : FairEncryptionDraws S)
    (rowOffsets : HasOrderRowOffsets S) (selectorOffsets : HasOrderSelectorOffsets S)
    (fieldFits : ∀ j, C.pairing.order (C.groupIndex I) (S.groups j) ≤ 2 ^ C.scalarTapeWidth I)
    {old t : Fin C.levels} (prev : InstructionList.previousLevel t = some old)
    (node : SelectionInstructions) (mem : node ∈ S.plan.instructions.incoming t) :
    SelectorDrawAgreement (EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups old))
      (EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups t))
      (node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (packFairEncryption S words))
      (node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
        (packEncryptionTape S (reduceEncryptionDraws S words))) := by
  have advance := InstructionList.previousLevel_succ prev
  have nextDesc : S.nextDescription old = S.groups t := by
    unfold SetupPlan.nextDescription
    rw [dite_eq_left (by rw [advance]; exact t.isLt)]
    congr 1
    exact Fin.ext advance
  simp only [InstructionList.incoming, prev, Option.elim_some] at mem
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
  let canon := encodeEncryptionDraws S (reduceEncryptionDraws S words)
  change SelectorDrawAgreement _ _ _ ((_ : SelectionInstructions).selectorDrawWords _ _ _ (packFairEncryption S canon))
  rw [fairSelectorWords_eq_local S words rowOffsets selectorOffsets old i,
    fairSelectorWords_eq_local S canon rowOffsets selectorOffsets old i, ← nextDesc]
  exact SelectionInstructions.selectorDrawWords_canonical _ ((words.2 old).2 i)
    (fieldFits old) (by rw [nextDesc]; exact fieldFits t)

set_option maxHeartbeats 2000000 in
/-- Canonicalizing each field coordinate leaves the selector endpoint unchanged. -/
theorem selectorFairCanonical_eq (x : def_bits I.messageWidth)
    (fit : (C.nativeGenerator I).seedSampler.coins ≤ C.seedTapeWidth I)
    (prefixWidth : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I)
    (rowOffsets : HasOrderRowOffsets S) (selectorOffsets : HasOrderSelectorOffsets S)
    (fieldFits : ∀ j, C.pairing.order (C.groupIndex I) (S.groups j) ≤ 2 ^ C.scalarTapeWidth I)
    (coin : S.OrderQuadFairCoins) {old t : Fin C.levels}
    (prev : InstructionList.previousLevel t = some old) (active : ℕ) (phase : SelectorOrderPhase) :
    let H := S.honestStateOnFairDraws x fit coin
    let K := S.orderFairCanonical x fit prefixWidth coin
    H.finishOrderSelection (n := n) t (H.selectorColumns old t active phase) =
      K.finishOrderSelection t (K.selectorColumns old t active phase) := by
  let H := S.honestStateOnFairDraws x fit coin
  let K := S.orderFairCanonical x fit prefixWidth coin
  let fair := S.toFairTapes prefixWidth coin
  let tape := packEncryptionTape S (reduceEncryptionDraws S fair.2)
  obtain ⟨hRetape, hAgree, hMaster⟩ :=
    S.fairState_tapePair_observations x fit prefixWidth rowOffsets selectorOffsets fieldFits coin
  change K.encryption = H.encryption.retape tape at hRetape
  change H.encryption.QuadRetapeAgrees tape at hAgree
  change ∀ j, S.quadMaster j H.setupTail = S.quadMaster j K.setupTail at hMaster
  have rows (j : Fin C.levels) := H.fieldRows_eq_of_observations K tape hRetape hAgree j
  have prior (j : Fin C.levels) : H.completeLevel j = K.completeLevel j :=
    H.completeLevel_congr K j (hMaster j) (rows j) (H.quadData_eq_of_observations K tape hRetape hAgree j)
  have finish : H.finishOrderLevel (n := n) t = K.finishOrderLevel t :=
    H.finishOrderLevel_congr K t (congrArg EncryptionData.rawB hRetape).symm (fun j _ => prior j)
  have tapes : H.encryption.tape = packFairEncryption S fair.2 :=
    S.fairState_tape x fit prefixWidth coin
  have ktape : K.encryption.tape = tape := congrArg EncryptionData.tape hRetape
  have agree (node : SelectionInstructions) (mem : node ∈ S.plan.instructions.incoming t) :
      SelectorDrawAgreement (EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups old))
        (EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups t))
        (node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape)
        (node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape) := by
    rw [tapes, ktape]
    exact S.selectorWords_agree_canonical fair.2 rowOffsets selectorOffsets fieldFits prev node mem
  have columns : H.selectorColumns old t active phase = K.selectorColumns old t active phase := by
    let nodes := S.plan.instructions.incoming t
    let word (Z : OrderHonestState S) (node : SelectionInstructions) :=
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) Z.encryption.tape
    let out (i : Fin nodes.length)
        (a : SelectorData C.pairing (C.groupIndex I) (nodes.get i).matchingCap
          (Fin (nodes.get i).grids) (Fin (nodes.get i).matchings) Unit)
        (w : SelectorDrawWords C.pairing (C.groupIndex I) (nodes.get i).matchingCap
          (C.scalarTapeWidth I) (Fin (nodes.get i).grids) (Fin (nodes.get i).matchings)) :=
      if i.val < active then selectorOrderPowers (nodes.get i) (S.groups t) a .placed
      else if i.val = active then selectorOrderPowers (nodes.get i) (S.groups t) a phase
      else PMF.pure (selectorPowersOnTape (S.groups t) a (w.toCoins a.old (S.groups t)))
    let run (Z : OrderHonestState S) (i : Fin nodes.length) :=
      (out i (Z.selectorData old t (nodes.get i)) (word Z (nodes.get i))).map (nodes.get i).columnPowers
    have step : run H = run K := by
      funext i
      let node := nodes.get i
      have words := agree node (List.get_mem nodes i)
      have data := H.selectorData_eq_of_observations K old t node (hMaster old) (rows old)
        (H.privateSums_eq_of_observations K tape hRetape hAgree old) words
      have powers := words.powers_eq (K.selectorData old t node)
      change selectorPowersOnTape (S.groups t) (K.selectorData old t node)
          ((word H node).toCoins (K.selectorData old t node).old (S.groups t)) =
        selectorPowersOnTape (S.groups t) (K.selectorData old t node)
          ((word K node).toCoins (K.selectorData old t node).old (S.groups t)) at powers
      change (out i (H.selectorData old t node) (word H node)).map node.columnPowers =
        (out i (K.selectorData old t node) (word K node)).map node.columnPowers
      rw [data]
      simp only [out, powers]
    change (((List.finRange nodes.length).mapM (run H)).map List.flatten) =
      (((List.finRange nodes.length).mapM (run K)).map List.flatten)
    rw [step]
  change H.finishOrderSelection t (H.selectorColumns old t active phase) =
    K.finishOrderSelection t (K.selectorColumns old t active phase)
  rw [columns]
  simp only [OrderHonestState.finishOrderSelection, finish]

set_option maxHeartbeats 1000000 in
/-- Every fixed-plan selector endpoint incurs its native setup and tape draw count once. -/
theorem orderSelectorState_fair_dist (x : def_bits I.messageWidth)
    (valid : C.Valid) (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (good : ∀ j, S.groups j ∈ (C.pairing.setup (C.groupIndex I)).support)
    {old t : Fin C.levels} (prev : InstructionList.previousLevel t = some old)
    (active : ℕ) (phase : SelectorOrderPhase) :
    dist ((S.orderState x true).bind fun state => state.elim (PMF.pure fun _ : Fin n => false) fun H =>
        H.finishOrderSelection t (H.selectorColumns old t active phase))
      ((PMF.uniformOfFintype S.OrderQuadFairCoins).bind fun coin =>
        let H := S.honestStateOnFairDraws x (C.seedFits I valid) coin
        H.finishOrderSelection t (H.selectorColumns old t active phase)) ≤
      (S.plan.orderFieldDrawCount : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  have width : S.plan.instructions.prefixWidth = C.encryptionPrefixWidth I := by rw [hPlan]; rfl
  obtain ⟨rows, selectors⟩ := S.publicInstructionOffsets hPlan
  refine S.orderState_fairKernel_dist x valid shape width good
    (fun H => H.finishOrderSelection t (H.selectorColumns old t active phase)) ?_
  intro coin
  exact S.selectorFairCanonical_eq x (C.seedFits I valid) width rows selectors
    (fun j => C.orderFits_scalarTapeWidth I valid (good j)) coin prev active phase

end SetupPlan
end Obfuscation.FE1

end
