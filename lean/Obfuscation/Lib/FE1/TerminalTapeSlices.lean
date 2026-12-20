module

public import Obfuscation.Lib.FE1.TerminalLevelOffsets
public import Obfuscation.Lib.FE1.TerminalQuadWires
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Outside Lean: Mathlib's `Fin.appendEquiv` and `finProdFinEquiv_apply_val`,
cslib-frontier's `BitString.blocksEquiv_apply`, and Lean's list projections.
Checks that the root, selector and quadratic subblocks read at the computed
live offsets are the exact local tapes inside the padded native terminal codec.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Probability
open scoped Cslib.Probability.PMF

namespace TerminalTapeCodec

variable {A B : Type} {p : PMF A} {q : PMF B}

/-- Read a local codec from a specified bit offset of the common fair word. -/
def readSlice (a : TerminalTapeCodec p) {capacity : ℕ} (bits : def_bits capacity) (start : ℕ) : A :=
  a.read (terminalReadWordAt bits start a.width)

theorem readPrefix_eq_readSlice (a : TerminalTapeCodec p) {capacity : ℕ} (fits : a.width ≤ capacity)
    (bits : def_bits capacity) : a.readPrefix fits bits = a.readSlice bits 0 := by
  apply congrArg a.read
  funext i
  have hi := i.isLt.trans_le fits
  simp only [terminalReadWordAt, Nat.zero_add, dite_eq_left hi, Function.comp_apply]
  rfl

theorem readSlice_prod_fst (a : TerminalTapeCodec p) (b : TerminalTapeCodec q) {capacity : ℕ}
    (bits : def_bits capacity) (start : ℕ) : ((a.prod b).readSlice bits start).1 = a.readSlice bits start := by
  apply congrArg a.read
  funext i
  change terminalReadWordAt bits start (a.width + b.width) (Fin.castAdd b.width i) = _
  rfl

theorem readSlice_prod_snd (a : TerminalTapeCodec p) (b : TerminalTapeCodec q) {capacity : ℕ}
    (bits : def_bits capacity) (start : ℕ) : ((a.prod b).readSlice bits start).2 = b.readSlice bits (start + a.width) := by
  apply congrArg b.read
  funext i
  change terminalReadWordAt bits start (a.width + b.width) (Fin.natAdd a.width i) = _
  simp only [terminalReadWordAt, Fin.val_natAdd, Nat.add_assoc]

theorem readSlice_quad {u v capacity width : ℕ} (bits : def_bits capacity) (start : ℕ)
    (slot : QuadSimulatorSlot u v) :
    (uniformBlocks (width := width) (terminalQuadSlotOrdinal u v)).readSlice bits start slot =
      terminalQuadRawAt bits start width slot := by
  funext i
  simp only [readSlice, uniformBlocks, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.symm_symm,
    Function.comp_apply, BitString.blocksEquiv_apply, BitString.block_apply, Equiv.refl_apply,
    terminalQuadRawAt, terminalReadWordAt]
  have h : (finProdFinEquiv (terminalQuadSlotOrdinal u v slot, i)).val =
     (terminalQuadSlotOrdinal u v slot).val * width + i.val := by
    simp only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  rw [h, Nat.add_assoc]

end TerminalTapeCodec

/-- Project one node's tape from the dependent list of native selector tapes. -/
def selectorSuffixTapeAt (F : def_pairing) (κ ell : ℕ) : (nodes : List SelectionInstructions) →
    (i : Fin nodes.length) → SelectorSuffixTapes F κ ell nodes → SelectorSuffixTape F κ ell nodes[i.val]
  | [], i, _ => i.elim0
  | _ :: _, ⟨0, _⟩, tapes => tapes.1
  | _ :: nodes, ⟨j + 1, h⟩, tapes => selectorSuffixTapeAt F κ ell nodes ⟨j, Nat.lt_of_succ_lt_succ h⟩ tapes.2

theorem terminalSelectorsCodec_width_sum (F : def_pairing) (κ ell : ℕ) (nodes : List SelectionInstructions) :
    (terminalSelectorsCodec F κ ell nodes).width = (nodes.map (fun node => (terminalSelectorCodec F κ ell node).width)).sum := by
  induction nodes with
  | nil => rfl
  | cons node nodes ih =>
    change (terminalSelectorCodec F κ ell node).width + (terminalSelectorsCodec F κ ell nodes).width = _
    rw [ih, List.map_cons, List.sum_cons]

theorem selectorSuffixTapeAt_readSlice (F : def_pairing) (κ ell : ℕ) {capacity : ℕ} (bits : def_bits capacity) :
    ∀ (nodes : List SelectionInstructions) (i : Fin nodes.length) (start : ℕ),
    selectorSuffixTapeAt F κ ell nodes i ((terminalSelectorsCodec F κ ell nodes).readSlice bits start) =
      (terminalSelectorCodec F κ ell nodes[i.val]).readSlice bits
        (start + (((nodes.take i.val).map fun node => (terminalSelectorCodec F κ ell node).width).sum)) := by
  intro nodes
  induction nodes with
  | nil => intro i; exact i.elim0
  | cons node nodes ih =>
    rintro ⟨_ | j, h⟩ start
    · change (((terminalSelectorCodec F κ ell node).prod (terminalSelectorsCodec F κ ell nodes)).readSlice bits start).1 = _
      simpa only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero] using
        (terminalSelectorCodec F κ ell node).readSlice_prod_fst (terminalSelectorsCodec F κ ell nodes) bits start
    · let index : Fin nodes.length := ⟨j, Nat.lt_of_succ_lt_succ h⟩
      change selectorSuffixTapeAt F κ ell nodes index
        (((terminalSelectorCodec F κ ell node).prod (terminalSelectorsCodec F κ ell nodes)).readSlice bits start).2 = _
      rw [TerminalTapeCodec.readSlice_prod_snd, ih]
      simp only [index, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc, List.getElem_cons_succ]

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

/-- Project one level's pair of tapes from the native suffix tape. -/
def orderSuffixTapeAt : (levels : List (Fin C.levels)) → (i : Fin levels.length) →
    OrderSuffixTapes S.plan levels → OrderSuffixLevelTape S.plan levels[i.val]
  | [], i, _ => i.elim0
  | _ :: _, ⟨0, _⟩, tapes => tapes.1
  | _ :: ts, ⟨j + 1, h⟩, tapes => orderSuffixTapeAt ts ⟨j, Nat.lt_of_succ_lt_succ h⟩ tapes.2

theorem orderSuffixTapeAt_readSlice {capacity : ℕ} (bits : def_bits capacity) :
    ∀ (levels : List (Fin C.levels)) (i : Fin levels.length) (start : ℕ),
    S.orderSuffixTapeAt levels i ((S.terminalSuffixCodec levels).readSlice bits start) =
      (S.terminalSuffixLevelCodec levels[i.val]).readSlice bits
        (start + (((levels.take i.val).map fun t => (S.terminalSuffixLevelCodec t).width).sum)) := by
  intro levels
  induction levels with
  | nil => intro i; exact i.elim0
  | cons t levels ih =>
    rintro ⟨_ | j, h⟩ start
    · change (((S.terminalSuffixLevelCodec t).prod (S.terminalSuffixCodec levels)).readSlice bits start).1 = _
      simpa only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero] using
        (S.terminalSuffixLevelCodec t).readSlice_prod_fst (S.terminalSuffixCodec levels) bits start
    · let index : Fin levels.length := ⟨j, Nat.lt_of_succ_lt_succ h⟩
      change S.orderSuffixTapeAt levels index
        (((S.terminalSuffixLevelCodec t).prod (S.terminalSuffixCodec levels)).readSlice bits start).2 = _
      rw [TerminalTapeCodec.readSlice_prod_snd, ih]
      simp only [index, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc, List.getElem_cons_succ]

private theorem terminalRootSelectors_width :
    (terminalSelectorsCodec C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
      (S.plan.instructions.incoming S.rootLevel)).width = 0 := by
  have hIncoming : S.plan.instructions.incoming S.rootLevel = [] := by
    simp [InstructionList.incoming, InstructionList.previousLevel]
  exact (congrArg (fun nodes =>
    (terminalSelectorsCodec C.pairing (C.groupIndex I) (C.scalarTapeWidth I) nodes).width) hIncoming).trans rfl

private theorem terminalRootCodec_width_eq_suffix :
    S.terminalRootCodec.width = (S.terminalSuffixLevelCodec S.rootLevel).width := by
  change _ = (terminalSelectorsCodec C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
    (S.plan.instructions.incoming S.rootLevel)).width + S.terminalRootCodec.width
  exact (Nat.zero_add _).symm.trans (congrArg (· + S.terminalRootCodec.width) S.terminalRootSelectors_width.symm)

private theorem terminalOrderLaterLevel_val (i : Fin S.orderLaterLevels.length) :
    S.orderLaterLevels[i.val].val = i.val + 1 := by
  dsimp only [orderLaterLevels]
  rw [List.getElem_drop, List.getElem_finRange]
  exact Nat.add_comm ..

private theorem terminalLaterOffset_eq (i : Fin S.orderLaterLevels.length) :
    S.terminalRootCodec.width + (((S.orderLaterLevels.take i.val).map fun t => (S.terminalSuffixLevelCodec t).width).sum) =
      terminalFairLevelStart S.terminalNativeLayout S.orderLaterLevels[i.val].val := by
  let t := S.orderLaterLevels[i.val]
  have h0 : 0 < (List.finRange C.levels).length := by simpa using S.hk
  have hFull : List.finRange C.levels = S.rootLevel :: S.orderLaterLevels := by
    simpa only [List.drop_zero, List.getElem_finRange, Fin.cast_mk, Nat.zero_add, rootLevel, orderLaterLevels] using
      (List.drop_eq_getElem_cons h0)
  rw [S.terminalFairLevelStart_eq t.isLt.le, S.terminalOrderLaterLevel_val]
  conv_rhs => rw [hFull]
  rw [List.take_succ_cons, List.map_cons, List.sum_cons, S.terminalRootCodec_width_eq_suffix]

/-- Select the exact tape pair for one suffix level from the decoded full fair word. -/
theorem terminalSuffixLevel_readPrefix {capacity : ℕ} (fits : S.terminalTapeCodec.width ≤ capacity)
    (bits : def_bits capacity) (i : Fin S.orderLaterLevels.length) :
    let t := S.orderLaterLevels[i.val]
    S.orderSuffixTapeAt S.orderLaterLevels i ((S.terminalTapeCodec.readPrefix fits bits).2) =
      (S.terminalSuffixLevelCodec t).readSlice bits (terminalFairLevelStart S.terminalNativeLayout t.val) := by
  intro t
  rw [TerminalTapeCodec.readPrefix_eq_readSlice]
  change S.orderSuffixTapeAt S.orderLaterLevels i
    (((S.terminalRootCodec.prod (S.terminalSuffixCodec S.orderLaterLevels)).readSlice bits 0).2) = _
  rw [TerminalTapeCodec.readSlice_prod_snd, Nat.zero_add, S.orderSuffixTapeAt_readSlice, S.terminalLaterOffset_eq]

/-- The root quadratic simulator reads the first block of the full independent fair tape. -/
theorem terminalRootRaw_readPrefix {capacity : ℕ} (fits : S.terminalTapeCodec.width ≤ capacity)
    (bits : def_bits capacity) (slot : QuadSimulatorSlot (S.plan.firstWidth S.rootLevel) (S.plan.secondWidth S.rootLevel)) :
    (S.terminalTapeCodec.readPrefix fits bits).1 slot =
      terminalQuadRawAt bits (terminalFairQuadStart S.terminalNativeLayout S.rootLevel.val) (C.scalarTapeWidth I) slot := by
  have start : terminalFairQuadStart S.terminalNativeLayout S.rootLevel.val = 0 := by
    rw [S.terminalFairQuadStart_eq]
    simp only [rootLevel, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
    exact S.terminalRootSelectors_width
  rw [start, TerminalTapeCodec.readPrefix_eq_readSlice]
  change ((S.terminalRootCodec.prod (S.terminalSuffixCodec S.orderLaterLevels)).readSlice bits 0).1 slot = _
  rw [TerminalTapeCodec.readSlice_prod_fst]
  exact TerminalTapeCodec.readSlice_quad bits 0 slot

/-- Every suffix quadratic simulator reads exactly the block at the computed live offset. -/
theorem terminalSuffixRaw_readPrefix {capacity : ℕ} (fits : S.terminalTapeCodec.width ≤ capacity)
    (bits : def_bits capacity) (i : Fin S.orderLaterLevels.length)
    (slot : QuadSimulatorSlot (S.plan.firstWidth S.orderLaterLevels[i.val]) (S.plan.secondWidth S.orderLaterLevels[i.val])) :
    let t := S.orderLaterLevels[i.val]
    (S.orderSuffixTapeAt S.orderLaterLevels i ((S.terminalTapeCodec.readPrefix fits bits).2)).2 slot =
      terminalQuadRawAt bits (terminalFairQuadStart S.terminalNativeLayout t.val) (C.scalarTapeWidth I) slot := by
  intro t
  rw [S.terminalSuffixLevel_readPrefix fits bits i]
  let a := terminalSelectorsCodec C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (S.plan.instructions.incoming t)
  let b := TerminalTapeCodec.uniformBlocks (width := C.scalarTapeWidth I)
    (terminalQuadSlotOrdinal (S.plan.firstWidth t) (S.plan.secondWidth t))
  let start := terminalFairLevelStart S.terminalNativeLayout t.val
  change ((a.prod b).readSlice bits start).2 slot = _
  rw [TerminalTapeCodec.readSlice_prod_snd]
  have pos : terminalFairQuadStart S.terminalNativeLayout t.val = start + a.width := by
    unfold terminalFairQuadStart
    rw [S.terminalFairIncomingWidth_eq]
  rw [pos]
  exact TerminalTapeCodec.readSlice_quad bits (start + a.width) slot

/-- Every suffix selector reads its own block inside the matching level's tape. -/
theorem terminalSelectorTape_readPrefix {capacity : ℕ} (fits : S.terminalTapeCodec.width ≤ capacity)
    (bits : def_bits capacity) (i : Fin S.orderLaterLevels.length)
    (j : Fin (S.plan.instructions.incoming S.orderLaterLevels[i.val]).length) :
    let t := S.orderLaterLevels[i.val]
    let nodes := S.plan.instructions.incoming t
    selectorSuffixTapeAt C.pairing (C.groupIndex I) (C.scalarTapeWidth I) nodes j
      (S.orderSuffixTapeAt S.orderLaterLevels i ((S.terminalTapeCodec.readPrefix fits bits).2)).1 =
      (terminalSelectorCodec C.pairing (C.groupIndex I) (C.scalarTapeWidth I) nodes[j.val]).readSlice bits
        (terminalFairSelectorStart S.terminalNativeLayout t.val j.val) := by
  intro t nodes
  rw [S.terminalSuffixLevel_readPrefix fits bits i]
  let F := C.pairing
  let κ := C.groupIndex I
  let ell := C.scalarTapeWidth I
  let a := terminalSelectorsCodec F κ ell nodes
  let b := TerminalTapeCodec.uniformBlocks (width := ell) (terminalQuadSlotOrdinal (S.plan.firstWidth t) (S.plan.secondWidth t))
  let start := terminalFairLevelStart S.terminalNativeLayout t.val
  change selectorSuffixTapeAt F κ ell nodes j ((a.prod b).readSlice bits start).1 = _
  rw [TerminalTapeCodec.readSlice_prod_fst, selectorSuffixTapeAt_readSlice,
    S.terminalFairSelectorStart_eq, terminalSelectorsCodec_width_sum]
  dsimp only [start]
  rw [S.terminalFairLevelStart_eq t.isLt.le]

end SetupPlan

end Obfuscation.FE1

end
