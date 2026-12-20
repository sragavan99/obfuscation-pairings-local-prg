module

public import Obfuscation.Lib.FE1.HonestDecryptionTraversal
public import Obfuscation.Lib.FE1.OrderRootColumns
import Obfuscation.Lib.FE1.OrderRootInput
import Obfuscation.Lib.FE1.PublicWorkIssuedKey
import Obfuscation.Lib.TrackC.OneShareCoins
import Obfuscation.Lib.ExpGarbling.ExponentIdentities
import Obfuscation.Lib.OpenPower.FormulaEvaluation
import Obfuscation.Lib.Routing.BlockOrder
import Obfuscation.Proofs.lem_share_correct
import Obfuscation.Proofs.lem_open_power_range
import Obfuscation.Proofs.lem_exp_garbling_correct

/-!
Outside Lean: Mathlib's `ZMod.val_zero`, `sub_eq_add_neg`,
`map_natCast`, and the finite equivalence inverse laws.
Checks that the numerical root columns recover the connector emissions and
aggregate masks, and that the native opened transcript evaluates the selected layout.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling LocalVariables OpenPower Routing Sharing

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o} (H : OrderHonestState S)

private abbrev rootLevel (S : SetupPlan C I o) : Fin C.levels := ⟨0, S.hk⟩

private abbrev outputMatrix : OutputMatrix (C.sharingIndex I + 1)
    (outputTypeCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I))
    (C.matrixSide I) :=
  fun u a j i => (C.rows I S.wirings u i).eval (H.encryption.seeds u a j)

abbrev RootAddress (C : Configuration) (I : Instance) :=
  RootColumnIndex (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I)

private def rootColumnValue (addr : RootAddress C I) : ℕ :=
  match addr with
  | (cell, .inl (f, p, v)) => (sharingEmit S.sharing H.encryption.inputShares H.outputMatrix cell f p v).val
  | (cell, .inr s) => maskValue (ellP := C.scalarTapeWidth I) (W := C.groupW I)
      (Sharing.maskWords H.outputMatrix (cell, s))

private theorem rootColumn_word (valid : C.Valid) (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hArity : ∀ u i, (C.rows I S.wirings u i).arity = C.generator.arity)
    (addr : RootAddress C I) :
    let F := C.pairing
    let κ := C.groupIndex I
    let d := S.groups (rootLevel S)
    let ordinal := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I)
    (H.targetColumns (rootLevel S))[(ordinal addr).val]? =
      some (F.encode .target κ d (maskPower F .target κ d (H.rootColumnValue addr))) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let t := rootLevel S
  let d := S.groups t
  let ordinal := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
    (C.sharingIndex I) (C.formulaBound I)
  let j : Fin (S.plan.columns t) := Fin.cast (by rfl) (ordinal addr)
  have hId : ordinal.symm (Fin.cast (by rfl) j) = addr := ordinal.symm_apply_apply addr
  have hValue := H.quadOrderRoot_columns valid shape hPlan hArity j
  dsimp only at hValue
  rw [hId] at hValue
  have hPower : H.rootPowers.columnPower addr = maskPower F .two κ d (H.rootColumnValue addr) := by
    rcases addr with ⟨cell, ⟨f, p, v⟩ | s⟩ <;> rfl
  rw [hPower] at hValue
  have hScalar := bracketElement_injective F .two κ d hValue
  change (H.targetColumns t)[j.val]? = _
  rw [H.targetColumns_at t j, hScalar]
  rfl

private theorem formula_of_preparedSharing
    (hData : sharingForLayout (C.formulaBound I) S.layout = some S.sharing)
    (cell : SharingCell (C.matrixSide I))
    (f : Fin (encodedBitCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I + 1))) :
    S.sharing.formula cell f = cellBitFormula S.layout cell f := by
  unfold sharingForLayout at hData
  dsimp only at hData
  split at hData
  · exact congrArg (fun d : PublicPlan.SharingData (C := C) (I := I) => d.formula cell f)
      (Option.some.inj hData).symm
  · cases hData

private theorem readBit_encoded_zmod {F : def_pairing} {κ : ℕ} (d : F.Desc κ) (b : ZMod 2) :
    bitValue ((EncodedGroup.ofDescription F κ d).readBit
      (F.encode .target κ d (maskPower F .target κ d b.val))) = b := by
  have casesBit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases casesBit b with hb | hb
  · rw [hb, ZMod.val_zero, EncodedGroup.ofDescription_readBit]
    exact congrArg bitValue (readBit_bracket F κ d false)
  · rw [hb, show (1 : ZMod 2).val = 1 from rfl, EncodedGroup.ofDescription_readBit]
    exact congrArg bitValue (readBit_bracket F κ d true)

private theorem decodeFormulaBit (b : Bool) : decide ((if b then (1 : ZMod 2) else 0) = 1) = b := by
  cases b <;> decide

set_option maxHeartbeats 1200000 in
private theorem openedPowers_eq_transcript (valid : C.Valid) (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hArity : ∀ u i, (C.rows I S.wirings u i).arity = C.generator.arity)
    (hData : sharingForLayout (C.formulaBound I) S.layout = some S.sharing)
    (x : def_bits I.messageWidth) (coins : SharingInputShares (C.extendedWidth I) (C.sharingIndex I))
    (hInput : H.encryption.inputShares = sharingInputSplit (globalMessage x H.encryption.rawB) coins) :
    let F := C.pairing
    let κ := C.groupIndex I
    let t := rootLevel S
    let d := S.groups t
    let G := EncodedGroup.ofDescription F κ d
    let fits := slotPrefixFits (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I)
    let transcript := openedTranscript F κ d H.encryption.rawB
      (transcriptExponent S.layout H.outputMatrix ((Nat.le_add_right _ _).trans fits) x H.encryption.rawB)
    openedPowers C I G (fun j => (H.targetColumns t)[j]?.getD (G.zero .target)) =
      (fun site s => F.encode .target κ d (transcript.scalars site s)) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let t := rootLevel S
  let d := S.groups t
  let q := C.gridLog I
  let ell := C.scalarTapeWidth I
  let W := C.groupW I
  let h := C.sharingIndex I
  let cap := C.formulaBound I
  let G := EncodedGroup.ofDescription F κ d
  let fits := slotPrefixFits q ell W h cap
  let columns : ℕ → G.Word .target := fun j => (H.targetColumns t)[j]?.getD (G.zero .target)
  let emitted := rootEmittedView q ell W h cap G columns
  let X := globalMessage x H.encryption.rawB
  have hEmit : emitted = def_sharing S.sharing X coins H.outputMatrix := by
    funext cell f p v
    let addr : RootAddress C I := (cell, .inl (f, p, v))
    have atColumn := H.rootColumn_word valid shape hPlan hArity addr
    change bitValue (G.readBit (columns ((rootColumnOrdinal q ell W h cap) addr).val)) = _
    unfold columns
    rw [atColumn, Option.getD_some]
    change bitValue (G.readBit (F.encode .target κ d (maskPower F .target κ d
        (sharingEmit S.sharing H.encryption.inputShares H.outputMatrix cell f p v).val))) = _
    rw [readBit_encoded_zmod, hInput]
    rfl
  funext site s
  let cell := (site.row, site.column)
  let mask := rootAggregateWord q ell W h cap G columns cell s
  let dPrime := transcriptExponent S.layout H.outputMatrix ((Nat.le_add_right _ _).trans fits)
    x H.encryption.rawB site s
  let maskWords := readMaskWord fits H.outputMatrix site s
  let y := maskedBits (ellP := ell) (W := W) dPrime maskWords
  have hMask : mask = F.encode .target κ d (maskPower F .target κ d
      (maskValue (ellP := ell) (W := W) maskWords)) := by
    let addr : RootAddress C I := (cell, .inr s)
    have atColumn := H.rootColumn_word valid shape hPlan hArity addr
    change columns ((rootColumnOrdinal q ell W h cap) addr).val = _
    unfold columns
    rw [atColumn, Option.getD_some]
    change F.encode .target κ d (maskPower F .target κ d
      (maskValue (ellP := ell) (W := W) (readMaskWord fits H.outputMatrix (gridSite site.row site.column) s))) = _
    rw [Sharing.gridSite_row_column]
  let decoded : def_bits (openedWidth ell W (h + 1)) := fun j =>
    decide (sharingDecode emitted cell (finProdFinEquiv (s, j)) = 1)
  have hY : decoded = y := by
    funext j
    let idx : Fin (encodedBitCount q ell W (h + 1)) := finProdFinEquiv (s, j)
    change decide (sharingDecode emitted cell idx = 1) = y j
    rw [hEmit, sharingDecode_eq_transcript]
    change decide ((S.sharing.formula cell idx).eval (fieldAssignment fits H.outputMatrix
      (gridSite site.row site.column) X) = 1) = y j
    rw [formula_of_preparedSharing hData]
    have hS : idx.divNat = s := by
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (s, j))
    have hJ : idx.modNat = j := by
      exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (s, j))
    unfold cellBitFormula
    rw [hS, hJ, Sharing.gridSite_row_column]
    rw [cellFormula_eval fits H.outputMatrix site x H.encryption.rawB S.layout s j]
    exact decodeFormulaBit (y j)
  change G.add .target (G.bracket .target (unsigned decoded)) (G.neg .target mask) =
    F.encode .target κ d (maskPower F .target κ d dPrime)
  rw [hY, hMask]
  simp only [G, EncodedGroup.ofDescription_bracket, map_natCast, EncodedGroup.ofDescription_neg,
    EncodedGroup.ofDescription_add]
  apply congrArg (F.encode .target κ d)
  simpa only [openTarget, maskPower, sub_eq_add_neg] using
    (lem_open_power_range S.layout fits H.outputMatrix x H.encryption.rawB site s).2.2.2.2 F κ d

set_option maxHeartbeats 1200000 in
theorem decryptKey_eq_layout (valid : C.Valid) (shape : C.ValidInstance I) (hGrid : 0 < C.gridLog I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hIns : S.plan.InstructionsCorrect)
    (hArity : ∀ u i, (C.rows I S.wirings u i).arity = C.generator.arity)
    (hGroup : ∀ t, 4 * C.matrixSide I < C.pairing.order (C.groupIndex I) (S.groups t) ∧
      C.pairing.order (C.groupIndex I) (S.groups t) < 2 ^ C.orderBits I)
    (hData : sharingForLayout (C.formulaBound I) S.layout = some S.sharing)
    (x : def_bits I.messageWidth) (coins : SharingInputShares (C.extendedWidth I) (C.sharingIndex I))
    (hInput : H.encryption.inputShares = sharingInputSplit (globalMessage x H.encryption.rawB) coins) :
    decryptKey (S.issue H.setupTail) H.issuedCiphertext = some (truncateOutputs (o := o) (S.layout.eval x)) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let t := rootLevel S
  let d := S.groups t
  let key := S.issue H.setupTail
  let pk := key.publicKey
  let G := EncodedGroup.ofDescription F κ d
  let native := publicPlan C I (C.rows I pk.wirings) S.hk
  have hPublic : native = S.plan := hPlan.symm
  have hRoot : key.rootOutputs S.plan S.sharing H.issuedCiphertext = some (H.targetColumns t) :=
    H.rootOutputs_eq_targetColumns shape hPlan hIns hGroup
  have hG : (pk.quad t).group = G := S.issue_group_eq H.setupTail t
  have hB : readGroupMatrix H.issuedCiphertext.1 =
      fun i j => F.encode .two κ d (sentB F κ d H.encryption.rawB i j) := by
    rw [H.issuedCiphertext_powerB, H.powerB_eq_sentB]
    funext i j
    exact readGroupMatrix_encode_apply (sentB F κ d H.encryption.rawB) i j
  have hOpened := H.openedPowers_eq_transcript valid shape hPlan hArity hData x coins hInput
  let fits := slotPrefixFits (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I)
  let reserve : wireCoinCount (C.gridLog I) (C.scalarTapeWidth I) ≤ C.matrixTypes I :=
    (Nat.le_add_right _ _).trans fits
  let opened := openedTranscript F κ d H.encryption.rawB
    (transcriptExponent S.layout H.outputMatrix reserve x H.encryption.rawB)
  unfold decryptKey
  rw [dite_eq_left S.hk]
  change (do
    let shared ← sharingForLayout (C.formulaBound I) S.layout
    let columns ← key.rootOutputs native shared H.issuedCiphertext
    let group := (pk.quad t).group
    pure (truncateOutputs (o := o) (evalOpenedWords group S.layout (readGroupMatrix H.issuedCiphertext.1)
      (openedPowers C I group (fun j => columns[j]?.getD (group.zero .target))))) : Option (def_bits o)) = _
  rw [hPublic, hData]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hRoot]
  simp only [Option.bind_some, Option.pure_def]
  rw [hG, hB]
  have hopenedWords : openedPowers C I G (fun j => (H.targetColumns t)[j]?.getD (G.zero .target)) =
      (fun site s => F.encode .target κ d (opened.scalars site s)) := hOpened
  rw [hopenedWords]
  change some (truncateOutputs (o := o) (evalOpenedWords G S.layout
    (fun i j => F.encode .two κ d (opened.powerB i j)) (fun site s => F.encode .target κ d (opened.scalars site s)))) = _
  rw [evalOpenedWords_encode]
  have correct := (lem_exp_garbling_correct F κ d (C.gridLog I) I.messageWidth (routedArity o) (C.scalarTapeWidth I)
    (C.shares I) (C.matrixTypes I) hGrid (orderedCandidateGraph _) S.layout H.outputMatrix reserve x H.encryption.rawB).2.2
  rw [show decodeOutputs F κ d S.layout opened = _ from correct]

end OrderHonestState

end Obfuscation.FE1

end
