module

public import Obfuscation.Lib.FE1.PublicWorkSelectorFoldPrinter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
Checks the public parser-to-printer interface for a level's selector jobs
and output addresses. The same decoded list and prefix widths govern the
typed fold and the raw printer.
Outside Lean: Lean's `List.getD_eq_getElem`, `List.getElem_map`, and
cslib-frontier's polynomial-time list indexing, mapping and flattening.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits PublicWorkNetwork Network Turing.MultiTapeTM ComputableInPolyTime

def selectorsFromRaw (M : ℕ) (raw : List RawSelector) : List SelectionInstructions :=
  raw.map (selectorFromRaw M)

theorem selectorsFromRaw_eq (M : ℕ) (Ss : List SelectionInstructions)
    (hCap : ∀ S ∈ Ss, S.matchingCap ≤ M) (hCount : ∀ S ∈ Ss, S.omissions.size = S.triples)
    (active : ∀ S ∈ Ss, 0 < S.triples) :
    selectorsFromRaw M (Ss.map SelectionInstructions.raw) = Ss := by
  simp only [selectorsFromRaw, List.map_map]
  exact (List.map_congr_left (g := id) fun S hS =>
    selectorFromRaw_eq M S (hCap S hS) (hCount S hS) (active S hS)).trans (List.map_id Ss)

variable {α : Type} {enc : α ↪ List Bool} {F : def_pairing}
  {κ M n ell : α → ℕ} {raw : α → List RawSelector}
  {old next : (a : α) → EncodedGroup F (κ a)}
  {P : Primitives} {Pairing : Theorem.PairingImplementation F}

abbrev RawSelectorContext (M : α → ℕ) (raw : α → List RawSelector) :=
  FoldContext fun a => selectorsFromRaw (M a) (raw a)

abbrev rawSelectorContextEncoding (enc : α ↪ List Bool) (M : α → ℕ) (raw : α → List RawSelector) :=
  foldEncoding enc fun a => selectorsFromRaw (M a) (raw a)

theorem computable_selectorsFromRaw_count
    (hRaw : ComputableInPolyTime raw enc (encList rawSelectorEncoding)) :
    ComputableInPolyTime (fun a => (selectorsFromRaw (M a) (raw a)).length) enc encUnary :=
  ((length_list rawSelectorEncoding).comp hRaw).of_enc_eq fun a =>
    congrArg encUnary (List.length_map (selectorFromRaw (M a)))

theorem selectorFromRaw_at (q : RawSelectorContext M raw) :
    (selectorsFromRaw (M q.1) (raw q.1)).get q.2 =
      selectorFromRaw (M q.1) ((raw q.1).getD q.2.val ([], [])) := by
  have hi : q.2.val < (raw q.1).length := by simpa only [selectorsFromRaw, List.length_map] using q.2.isLt
  rw [List.getD_eq_getElem _ _ hi]
  change ((raw q.1).map (selectorFromRaw (M q.1)))[q.2.val] = _
  rw [List.getElem_map]

theorem computable_rawSelectorAt
    (hRaw : ComputableInPolyTime raw enc (encList rawSelectorEncoding)) :
    ComputableInPolyTime (fun q : RawSelectorContext M raw => (raw q.1).getD q.2.val ([], []))
      (rawSelectorContextEncoding enc M raw) rawSelectorEncoding := by
  let ident := id' (encIn := rawSelectorContextEncoding enc M raw)
  have arg := Circuit.computableInPolyTime_withFinUnary_fst ident
  have idx := Circuit.computableInPolyTime_withFinUnary_val ident
  exact listGetDWithInput (hRaw.comp arg) idx ([], [])

theorem computable_selectorFieldsAt (hM : ComputableInPolyTime M enc encUnary)
    (hRaw : ComputableInPolyTime raw enc (encList rawSelectorEncoding)) :
    PublicSelectorFields (rawSelectorContextEncoding enc M raw)
      (fun q : RawSelectorContext M raw => (selectorsFromRaw (M q.1) (raw q.1)).get q.2) := by
  rw [show (fun q : RawSelectorContext M raw => (selectorsFromRaw (M q.1) (raw q.1)).get q.2) =
    (fun q => selectorFromRaw (M q.1) ((raw q.1).getD q.2.val ([], []))) from funext selectorFromRaw_at]
  exact computable_selectorFromRaw_fields
    (hM.comp (Circuit.computableInPolyTime_withFinUnary_fst id')) (computable_rawSelectorAt hRaw)

theorem computable_selectorWidthsFromRaw
    (hM : ComputableInPolyTime M enc encUnary)
    (hRaw : ComputableInPolyTime raw enc (encList rawSelectorEncoding))
    (hW : ComputableInPolyTime (fun a => F.scalarLength (κ a)) enc encUnary)
    (hLen : ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary)
    (hPay : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary) :
    ComputableInPolyTime (fun a => (selectorsFromRaw (M a) (raw a)).map (selectorAddedWidth F (κ a)))
      enc (encList encNat) := by
  let fstQ := fst enc rawSelectorEncoding
  have fields := computable_selectorFromRaw_fields (hM.comp fstQ) (snd enc rawSelectorEncoding)
  have added := computable_selectorAddedWidth fields (hW.comp fstQ) (hLen.comp fstQ) (hPay.comp fstQ)
  simpa only [selectorsFromRaw, List.map_map, Function.comp_def] using
    mapWithInput hRaw (unary_to_binary.comp added)

private theorem computable_pairingSelectorWidths
    (valid : Pairing.Valid) (hκ : ComputableInPolyTime κ enc encUnary) :
    (ComputableInPolyTime (fun a => F.scalarLength (κ a)) enc encUnary) ∧
    (ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary) ∧
    (ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary) := by
  obtain ⟨_, hScalar, hElem⟩ := computable_pairingWidths valid
  have hPay : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary :=
    unary_add' (unary_add' ((hElem .two).comp hκ) (unary_mul' (const 2) ((hElem .one).comp hκ))) (const 3)
  exact ⟨hScalar.comp hκ, unary_add' (const 1) (unary_mul' (const 2) hPay), hPay⟩

/-- The parsed list of selectors determines the origin of each local printer. The address
functions may refer to any of the original registers of the level. -/
def rawLevelSelectorJobs (P : Primitives) {κ M n ell : α → ℕ} {raw : α → List RawSelector}
    (old next : (a : α) → EncodedGroup F (κ a)) (R : WireAddresses (RawSelectorContext M raw))
    (positive : ∀ a, 0 < n a) (a : α) : List RawStep :=
  let Ss := selectorsFromRaw (M a) (raw a)
  (List.ofFn fun i : Fin Ss.length => rawSelectorJobs (ell a) (Ss.get i) P (old a) (next a)
    (R.bind (F := F) (κ := fun q => κ q.1)
      (S := fun q => (selectorsFromRaw (M q.1) (raw q.1)).get q.2) (n := fun q => selectorPrefixWidth F (κ q.1) (n q.1)
      (selectorsFromRaw (M q.1) (raw q.1)) q.2.val) (fun q => (positive q.1).trans_le (le_selectorPrefixWidth ..))
      (⟨a, i⟩ : RawSelectorContext M raw))).flatten

theorem computable_rawLevelSelectorJobs (R : WireAddresses (RawSelectorContext M raw))
    (uniform : R.Uniform (rawSelectorContextEncoding enc M raw)) (positive : ∀ a, 0 < n a)
    (hP : P.Printers) (valid : Pairing.Valid) (hκ : ComputableInPolyTime κ enc encUnary)
    (hEll : ComputableInPolyTime ell enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hRaw : ComputableInPolyTime raw enc (encList rawSelectorEncoding)) (hn : ComputableInPolyTime n enc encNat)
    (hOld : ComputableInPolyTime (fun a => List.ofFn (old a).description) enc encBits)
    (hNext : ComputableInPolyTime (fun a => List.ofFn (next a).description) enc encBits) :
    ComputableInPolyTime (rawLevelSelectorJobs P (κ := κ) (M := M) (n := n) (ell := ell) (raw := raw)
      old next R positive) enc (encList rawStepEncoding) := by
  obtain ⟨hW, hLen, hPay⟩ := computable_pairingSelectorWidths valid hκ
  have widths := computable_selectorWidthsFromRaw hM hRaw hW hLen hPay
  have origin := computable_selectorPrefixWidth hn widths
  have arg := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := rawSelectorContextEncoding enc M raw))
  have print := computable_rawSelectorJobs R uniform
    (fun q => (positive q.1).trans_le (le_selectorPrefixWidth ..))
    hP valid (hκ.comp arg) (hEll.comp arg) (computable_selectorFieldsAt hM hRaw)
    origin (hOld.comp arg) (hNext.comp arg)
  exact (flatten rawStepEncoding).comp (Circuit.computableInPolyTime_ofFn_unary
    (computable_selectorsFromRaw_count (M := M) hRaw) print)

theorem computable_rawLevelSelectorWires
    (valid : Pairing.Valid) (hκ : ComputableInPolyTime κ enc encUnary)
    (hM : ComputableInPolyTime M enc encUnary) (hRaw : ComputableInPolyTime raw enc (encList rawSelectorEncoding))
    (hn : ComputableInPolyTime n enc encNat) :
    (ComputableInPolyTime (fun a => rawLeftFoldWires F (κ a) (n a) (selectorsFromRaw (M a) (raw a)))
      enc (encList (encList encNat))) ∧
    (ComputableInPolyTime (fun a => rawRightFoldWires F (κ a) (n a) (selectorsFromRaw (M a) (raw a)))
      enc (encList (encList encNat))) ∧
    (ComputableInPolyTime (fun a => selectorFoldWidth F (κ a) (n a) (selectorsFromRaw (M a) (raw a)))
      enc encNat) := by
  obtain ⟨hW, hLen, hPay⟩ := computable_pairingSelectorWidths valid hκ
  have widths := computable_selectorWidthsFromRaw hM hRaw hW hLen hPay
  obtain ⟨hl, hr⟩ := computable_rawFoldWires (computable_selectorsFromRaw_count hRaw) hn
    widths (computable_selectorFieldsAt hM hRaw) hW hLen hPay
  exact ⟨hl, hr, computable_selectorFoldWidth hn widths⟩

theorem rawLevelSelectorJobs_eq (R : WireAddresses (RawSelectorContext M raw))
    (positive : ∀ a, 0 < n a)
    (W : (a : α) → (S : SelectionInstructions) → ShareInputs F (κ a) S (n a))
    (hRef : ∀ q : RawSelectorContext M raw,
      R.bind (F := F) (κ := fun q => κ q.1)
        (S := fun q => (selectorsFromRaw (M q.1) (raw q.1)).get q.2) (n := fun q => selectorPrefixWidth F (κ q.1) (n q.1)
        (selectorsFromRaw (M q.1) (raw q.1)) q.2.val) (fun p => (positive p.1).trans_le (le_selectorPrefixWidth ..)) q =
        (W q.1 ((selectorsFromRaw (M q.1) (raw q.1)).get q.2)).widen (le_selectorPrefixWidth (F := F) (κ := κ q.1) (n q.1) _ _)) (a : α) :
    rawLevelSelectorJobs P (κ := κ) (M := M) (n := n) (ell := ell) (raw := raw) old next R positive a =
      rawSelectorFoldJobs (ell a) P (old a) (next a) (selectorsFromRaw (M a) (raw a)) (W a) := by
  unfold rawLevelSelectorJobs rawSelectorFoldJobs
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [hRef]

theorem WireAddresses.bind_eq_widen
    {β : Type} {F : def_pairing} {κ n m : β → ℕ} {S : β → SelectionInstructions}
    (R : WireAddresses β) (W : (a : β) → ShareInputs F (κ a) (S a) (n a)) (a : β)
    (positive : ∀ a, 0 < m a) (hle : n a ≤ m a)
    (ht : ∀ i, R.tape (a, i) = ((W a).tape i).val)
    (hr : ∀ i b, R.row i (a, b.val) = ((W a).row i b).val)
    (h₂ : ∀ p b, R.baseTwo (a, (finProdFinEquiv p : Fin ((S a).grids * (S a).matchings)).val, b.val) =
      ((W a).baseTwo p b).val)
    (h₁ : ∀ p i b, R.baseOne i (a, (finProdFinEquiv p : Fin ((S a).grids * (S a).matchings)).val, b.val) =
      ((W a).baseOne p i b).val) :
    R.bind positive a = (W a).widen hle := by
  have ht' : (R.bind (F := F) (κ := κ) (S := S) positive a).tape = ((W a).widen hle).tape :=
    funext fun i => Fin.ext (by
      simp only [WireAddresses.bind, WireAddresses.tapeAt, WireAddresses.bindAddress, ShareInputs.widen,
        Fin.val_castLE, ht, Nat.mod_eq_of_lt (((W a).tape i).isLt.trans_le hle)])
  have hr' : (R.bind (F := F) (κ := κ) (S := S) positive a).row = ((W a).widen hle).row :=
    by
      funext i b
      apply Fin.ext
      simp only [WireAddresses.bind, WireAddresses.bindAddress, ShareInputs.widen,
        Fin.val_castLE, hr, Nat.mod_eq_of_lt (((W a).row i b).isLt.trans_le hle)]
  have h₂' : (R.bind (F := F) (κ := κ) (S := S) positive a).baseTwo = ((W a).widen hle).baseTwo :=
    by
      funext p b
      apply Fin.ext
      simp only [WireAddresses.bind, WireAddresses.bindAddress, ShareInputs.widen,
        Fin.val_castLE, h₂, Nat.mod_eq_of_lt (((W a).baseTwo p b).isLt.trans_le hle)]
  have h₁' : (R.bind (F := F) (κ := κ) (S := S) positive a).baseOne = ((W a).widen hle).baseOne :=
    by
      funext p i b
      apply Fin.ext
      simp only [WireAddresses.bind, WireAddresses.bindAddress, ShareInputs.widen,
        Fin.val_castLE, h₁, Nat.mod_eq_of_lt (((W a).baseOne p i b).isLt.trans_le hle)]
  change ShareInputs.mk .. = ShareInputs.mk ..
  congr 1

end Obfuscation.FE1.SelectorNetwork

end
