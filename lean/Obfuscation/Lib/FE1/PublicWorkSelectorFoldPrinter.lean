module

public import Obfuscation.Lib.FE1.PublicWorkSelectorFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Checks the raw selector fold. Compute each selector's starting register
count from a prefix sum, tabulate the local printers, and concatenate them
in selector order. The emitted reference lists follow the same indexing.
Outside Lean: Lean's `List.ofFn_succ`, `List.map_take`, `List.flatten_cons`,
and cslib-frontier's indexed tabulation and polynomial-time binary summation.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Cslib Cslib.Circuits PublicWorkNetwork Network Turing.MultiTapeTM ComputableInPolyTime

/-- Register count before a selector at position `i`. -/
def selectorPrefixWidth (F : def_pairing) (κ : ℕ) :
    ℕ → List SelectionInstructions → ℕ → ℕ
  | n, [], _ => n
  | n, _ :: _, 0 => n
  | n, S :: Ss, i + 1 => selectorPrefixWidth F κ (EntryRegisters S F κ n) Ss i

theorem selectorPrefixWidth_eq {F : def_pairing} {κ : ℕ} (n : ℕ) (Ss : List SelectionInstructions) (i : ℕ) :
    selectorPrefixWidth F κ n Ss i = n + ((Ss.take i).map (selectorAddedWidth F κ)).sum := by
  induction Ss generalizing n i with
  | nil => simp [selectorPrefixWidth]
  | cons S Ss ih =>
    cases i with
    | zero => simp [selectorPrefixWidth]
    | succ i =>
      simp only [selectorPrefixWidth, ih, List.take_succ_cons, List.map_cons, List.sum_cons,
        entryRegisters_eq_add, Nat.add_assoc]

theorem le_selectorPrefixWidth {F : def_pairing} {κ : ℕ} (n : ℕ) (Ss : List SelectionInstructions) (i : ℕ) :
    n ≤ selectorPrefixWidth F κ n Ss i := by
  rw [selectorPrefixWidth_eq]
  exact Nat.le_add_right _ _

def rawSelectorFoldJobs {F : def_pairing} {κ n : ℕ} (ell : ℕ) (P : Primitives)
    (old next : EncodedGroup F κ) (Ss : List SelectionInstructions)
    (W : (S : SelectionInstructions) → ShareInputs F κ S n) : List RawStep :=
  (List.ofFn fun i : Fin Ss.length => rawSelectorJobs ell (Ss.get i) P old next
    ((W (Ss.get i)).widen (le_selectorPrefixWidth (F := F) (κ := κ) n Ss i.val))).flatten

theorem selectorFold_rawSteps_append {F : def_pairing} {κ n input : ℕ} (ell : ℕ)
    (P : Primitives) (old next : EncodedGroup F κ) (Ss : List SelectionInstructions)
    (N : Network input n) (W : (S : SelectionInstructions) → ShareInputs F κ S n) :
    (selectorFold ell P old next Ss N W).rawSteps =
      N.rawSteps ++ rawSelectorFoldJobs ell P old next Ss W := by
  induction Ss generalizing n with
  | nil =>
    simp only [selectorFold, rawSelectorFoldJobs, List.length_nil, List.ofFn_zero, List.flatten_nil, List.append_nil]
    rfl
  | cons S Ss ih =>
    let Q := selectorBlock ell S P old next N (W S)
    let R (T : SelectionInstructions) := (W T).widen (le_entryRegisters (F := F) (κ := κ) S n)
    change (selectorFold ell P old next Ss Q R).rawSteps = _
    rw [ih, show Q.rawSteps = N.rawSteps ++ rawSelectorJobs ell S P old next (W S) from
      selectorNetwork_rawSteps_append S P old next N (W S)]
    simp only [List.append_assoc]
    apply congrArg (List.append N.rawSteps)
    unfold rawSelectorFoldJobs
    simp only [List.length_cons, List.ofFn_succ, List.flatten_cons, List.get_eq_getElem,
      List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, selectorPrefixWidth]
    rfl

variable {α : Type} {enc : α ↪ List Bool} {F : def_pairing} {κ n ell : α → ℕ}
  {Ss : α → List SelectionInstructions} {old next : (a : α) → EncodedGroup F (κ a)}
  {P : Primitives} {W : (a : α) → (S : SelectionInstructions) → ShareInputs F (κ a) S (n a)}

abbrev FoldContext (Ss : α → List SelectionInstructions) := Σ a : α, Fin (Ss a).length
abbrev foldEncoding (enc : α ↪ List Bool) (Ss : α → List SelectionInstructions) :=
  Circuit.encWithFinUnary enc (fun a => (Ss a).length)

theorem computable_selectorPrefixWidth
    (hn : ComputableInPolyTime n enc encNat)
    (hWidths : ComputableInPolyTime (fun a => (Ss a).map (selectorAddedWidth F (κ a))) enc (encList encNat)) :
    ComputableInPolyTime (fun q : FoldContext Ss => selectorPrefixWidth F (κ q.1) (n q.1) (Ss q.1) q.2.val)
      (foldEncoding enc Ss) encNat := by
  have base := id' (encIn := foldEncoding enc Ss)
  have arg := Circuit.computableInPolyTime_withFinUnary_fst base
  have idx := Circuit.computableInPolyTime_withFinUnary_val base
  have hs := binary_sum.comp (listTakeWithInput (hWidths.comp arg) idx)
  exact (binary_add' (hn.comp arg) hs).of_enc_eq fun q => by
    rw [selectorPrefixWidth_eq, List.map_take]
    rfl

theorem computable_selectorFoldWidth
    (hn : ComputableInPolyTime n enc encNat)
    (hWidths : ComputableInPolyTime (fun a => (Ss a).map (selectorAddedWidth F (κ a))) enc (encList encNat)) :
    ComputableInPolyTime (fun a => selectorFoldWidth F (κ a) (n a) (Ss a)) enc encNat :=
  (binary_add' hn (binary_sum.comp hWidths)).of_enc_eq fun a =>
    congrArg encNat (selectorFoldWidth_eq (n a) (Ss a))

theorem computable_rawSelectorFoldJobs (hCount : ComputableInPolyTime (fun a => (Ss a).length) enc encUnary)
    (hPrint : ComputableInPolyTime (fun q : FoldContext Ss =>
      rawSelectorJobs (ell q.1) ((Ss q.1).get q.2) P (old q.1) (next q.1)
        ((W q.1 ((Ss q.1).get q.2)).widen
          (le_selectorPrefixWidth (F := F) (κ := κ q.1) (n q.1) (Ss q.1) q.2.val)))
      (foldEncoding enc Ss) (encList rawStepEncoding)) :
    ComputableInPolyTime (fun a => rawSelectorFoldJobs (ell a) P (old a) (next a) (Ss a) (W a))
      enc (encList rawStepEncoding) := by
  simpa only [rawSelectorFoldJobs, Function.comp_def] using
    (flatten rawStepEncoding).comp (Circuit.computableInPolyTime_ofFn_unary hCount hPrint)

/-- Numeric word addresses in the portion added by the left slots of one selector. -/
def rawLeftEntryWires (F : def_pairing) (κ n : ℕ) (S : SelectionInstructions) : List (List ℕ) :=
  List.ofFn fun i : Fin (leftSlotCount S F κ) =>
    List.ofFn fun b : Fin (F.scalarLength κ) => (leftEntryWire (n := n) S i b).val

/-- Numeric word addresses in the portion added by the right slots of one selector. -/
def rawRightEntryWires (F : def_pairing) (κ n : ℕ) (S : SelectionInstructions) : List (List ℕ) :=
  List.ofFn fun i : Fin (rightSlotCount S F κ) =>
    List.ofFn fun b : Fin (F.scalarLength κ) => (rightEntryWire (n := n) S i b).val

def rawLeftFoldWires (F : def_pairing) (κ n : ℕ) (Ss : List SelectionInstructions) : List (List ℕ) :=
  (List.ofFn fun i : Fin Ss.length =>
    rawLeftEntryWires F κ (selectorPrefixWidth F κ n Ss i.val) (Ss.get i)).flatten

def rawRightFoldWires (F : def_pairing) (κ n : ℕ) (Ss : List SelectionInstructions) : List (List ℕ) :=
  (List.ofFn fun i : Fin Ss.length =>
    rawRightEntryWires F κ (selectorPrefixWidth F κ n Ss i.val) (Ss.get i)).flatten

theorem rawLeftFoldWires_eq {κ : ℕ} (n : ℕ) (L : List SelectionInstructions) :
    rawLeftFoldWires F κ n L =
      (leftFoldWires F κ n L).map (fun w => List.ofFn fun b => (w b).val) := by
  induction L generalizing n with
  | nil => simp [rawLeftFoldWires, leftFoldWires]
  | cons S Ss ih =>
    unfold rawLeftFoldWires at *
    simp only [List.length_cons, List.ofFn_succ, List.flatten_cons, List.get_eq_getElem,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, selectorPrefixWidth, leftFoldWires]
    let m := EntryRegisters S F κ n
    change _ = (List.ofFn (fun i : Fin (leftSlotCount S F κ) => fun b =>
      (leftEntryWire (n := n) S i b).castLE (le_selectorFoldWidth (F := F) (κ := κ) m Ss)) ++
      leftFoldWires F κ m Ss).map (fun w => List.ofFn fun b => (w b).val)
    rw [List.map_append, ← ih, List.map_ofFn]
    rfl

theorem rawRightFoldWires_eq {κ : ℕ} (n : ℕ) (L : List SelectionInstructions) :
    rawRightFoldWires F κ n L =
      (rightFoldWires F κ n L).map (fun w => List.ofFn fun b => (w b).val) := by
  induction L generalizing n with
  | nil => simp [rawRightFoldWires, rightFoldWires]
  | cons S Ss ih =>
    unfold rawRightFoldWires at *
    simp only [List.length_cons, List.ofFn_succ, List.flatten_cons, List.get_eq_getElem,
      List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, selectorPrefixWidth, rightFoldWires]
    let m := EntryRegisters S F κ n
    change _ = (List.ofFn (fun i : Fin (rightSlotCount S F κ) => fun b =>
      (rightEntryWire (n := n) S i b).castLE (le_selectorFoldWidth (F := F) (κ := κ) m Ss)) ++
      rightFoldWires F κ m Ss).map (fun w => List.ofFn fun b => (w b).val)
    rw [List.map_append, ← ih, List.map_ofFn]
    rfl

private theorem computable_slotCount_widths {S : α → SelectionInstructions}
    (fields : PublicSelectorFields enc S)
    (hLen : ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary)
    (hPay : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary) :
    (ComputableInPolyTime (fun a => leftSlotCount (S a) F (κ a)) enc encUnary) ∧
    (ComputableInPolyTime (fun a => rightSlotCount (S a) F (κ a)) enc encUnary) := by
  let shares := unary_mul' fields.triples fields.digitBase
  constructor
  · exact (unary_add' (const 1) (unary_mul' shares (unary_add' (unary_mul' (const 8) hLen) hPay))).of_enc_eq
      fun a => congrArg encUnary (slotCounts (S a)).1
  · exact (unary_add' (const 1) (unary_mul' shares (unary_add' (unary_mul' (const 4) hLen) hPay))).of_enc_eq
      fun a => congrArg encUnary (slotCounts (S a)).2

private theorem computable_entryWordWidths {S : α → SelectionInstructions}
    (fields : PublicSelectorFields enc S)
    (hLen : ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary) :
    (ComputableInPolyTime (fun a => maskCount (S a)) enc encUnary) ∧
    (ComputableInPolyTime (fun a => matrixCount F (κ a) (S a)) enc encUnary) ∧
    (ComputableInPolyTime (fun a => columnCount F (κ a) (S a)) enc encUnary) ∧
    (ComputableInPolyTime (fun a => shareCount (S a)) enc encUnary) :=
  ⟨unary_mul' fields.triples (const 3), unary_mul' (unary_mul' hLen fields.grids) fields.digitBase,
    unary_mul' (unary_mul' hLen fields.matchings) fields.digitBase, unary_mul' fields.triples fields.digitBase⟩

theorem computable_selectorAddedWidth {S : α → SelectionInstructions}
    (fields : PublicSelectorFields enc S)
    (hW : ComputableInPolyTime (fun a => F.scalarLength (κ a)) enc encUnary)
    (hLen : ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary)
    (hPay : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary) :
    ComputableInPolyTime (fun a => selectorAddedWidth F (κ a) (S a)) enc encUnary := by
  obtain ⟨hm, hM, hC, hS⟩ := computable_entryWordWidths fields hLen
  obtain ⟨hLeft, hRight⟩ := computable_slotCount_widths fields hLen hPay
  let col := unary_add' hW hW
  let mat := unary_add' col col
  refine (unary_add' (unary_add' (unary_add' (unary_add' (unary_mul' hm hW) (unary_mul' hM mat))
    (unary_mul' hC col)) (unary_mul' hS (unary_add' hPay hPay))) (unary_mul' (unary_add' hLeft hRight) hW)).of_enc_eq ?_
  intro a
  apply congrArg encUnary
  simp only [selectorAddedWidth, (slotCounts (S a)).1, (slotCounts (S a)).2]

private theorem computable_entryWireList {start count width : α → ℕ}
    (hs : ComputableInPolyTime start enc encNat) (hk : ComputableInPolyTime count enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime (fun a => List.ofFn fun i : Fin (count a) =>
      List.ofFn fun b : Fin (width a) => start a + i.val * width a + b.val)
      enc (encList (encList encNat)) := by
  apply Circuit.computableInPolyTime_ofFn_unary hk
  let input := Circuit.encWithFinUnary enc count
  have arg := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := input))
  have idx := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := input))
  exact computable_contiguousWords (hw.comp arg)
    (binary_add' (hs.comp arg) (binary_mul' idx (unary_to_binary.comp (hw.comp arg))))

theorem computable_rawEntryWires {S : α → SelectionInstructions}
    (hn : ComputableInPolyTime n enc encNat) (fields : PublicSelectorFields enc S)
    (hW : ComputableInPolyTime (fun a => F.scalarLength (κ a)) enc encUnary)
    (hLen : ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary)
    (hPay : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary) :
    (ComputableInPolyTime (fun a => rawLeftEntryWires F (κ a) (n a) (S a)) enc (encList (encList encNat))) ∧
    (ComputableInPolyTime (fun a => rawRightEntryWires F (κ a) (n a) (S a)) enc (encList (encList encNat))) := by
  obtain ⟨hm, hM, hC, hS⟩ := computable_entryWordWidths fields hLen
  obtain ⟨hLeft, hRight⟩ := computable_slotCount_widths fields hLen hPay
  have widths := entryPrinterWidths hW hPay hn
    (unary_to_binary.comp hm) (unary_to_binary.comp hM) (unary_to_binary.comp hC)
  let pay := unary_to_binary.comp hPay
  let shareEnd := binary_add' widths.weights (binary_mul' (unary_to_binary.comp hS) (binary_add' pay pay))
  let leftEnd := binary_add' shareEnd (binary_mul' (unary_to_binary.comp hLeft) (unary_to_binary.comp hW))
  constructor
  · refine (computable_entryWireList shareEnd hLeft hW).of_enc_eq fun a =>
      congrArg (encList (encList encNat)) (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun b => ?_)))
    simp only [leftEntryWire_val, batchWidth_eq, Function.comp_apply]
  · refine (computable_entryWireList leftEnd hRight hW).of_enc_eq fun a =>
      congrArg (encList (encList encNat)) (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun b => ?_)))
    simp only [rightEntryWire_val, batchWidth_eq, Function.comp_apply]

theorem computable_rawFoldWires (hCount : ComputableInPolyTime (fun a => (Ss a).length) enc encUnary)
    (hn : ComputableInPolyTime n enc encNat)
    (hWidths : ComputableInPolyTime (fun a => (Ss a).map (selectorAddedWidth F (κ a))) enc (encList encNat))
    (fields : PublicSelectorFields (foldEncoding enc Ss) (fun q => (Ss q.1).get q.2))
    (hW : ComputableInPolyTime (fun a => F.scalarLength (κ a)) enc encUnary)
    (hLen : ComputableInPolyTime (fun a => SelectorPayloadLength F (κ a)) enc encUnary)
    (hPay : ComputableInPolyTime (fun a => SelectorPayWidth F (κ a)) enc encUnary) :
    (ComputableInPolyTime (fun a => rawLeftFoldWires F (κ a) (n a) (Ss a)) enc (encList (encList encNat))) ∧
    (ComputableInPolyTime (fun a => rawRightFoldWires F (κ a) (n a) (Ss a)) enc (encList (encList encNat))) := by
  let key := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := foldEncoding enc Ss))
  have origin := computable_selectorPrefixWidth hn hWidths
  obtain ⟨hLeft, hRight⟩ := computable_rawEntryWires origin fields (hW.comp key) (hLen.comp key) (hPay.comp key)
  constructor
  · exact (flatten (encList encNat)).comp (Circuit.computableInPolyTime_ofFn_unary hCount hLeft)
  · exact (flatten (encList encNat)).comp (Circuit.computableInPolyTime_ofFn_unary hCount hRight)

end Obfuscation.FE1.SelectorNetwork

end
