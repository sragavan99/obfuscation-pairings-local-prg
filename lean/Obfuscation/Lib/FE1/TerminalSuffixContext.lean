module

public import Obfuscation.Lib.FE1.TerminalLevelOffsets
public import Obfuscation.Lib.FE1.TerminalSelectorFormSlots
import Obfuscation.Lib.FE1.InstructionReadout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time `findWithInput`,
`listGetDWithInput`, `optionMapWithInput`, `mapWithInput`, and unary arithmetic.
Checks that the live search for an incoming selector returns its exact
parent, numeric slot dimensions, and three native segment starts.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalSuffixContext := TerminalMemberInput × TerminalFormDimensions × ℕ × ℕ × ℕ
abbrev TerminalSuffixContextEncoding := encProd TerminalMemberInputEncoding
  (encProd TerminalFormDimensionsEncoding (encProd encUnary (encProd encUnary encUnary)))

abbrev TerminalSuffixContextInput := TerminalLayoutInput × TerminalLevelInput × ℕ
abbrev TerminalSuffixContextInputEncoding := encProd TerminalLayoutInputEncoding (encProd TerminalLevelInputEncoding encUnary)

abbrev TerminalSuffixContextEntry := ℕ × TerminalSuffixContext
abbrev TerminalSuffixContextEntryEncoding := encProd encUnary TerminalSuffixContextEncoding

abbrev TerminalSuffixContextBase := TerminalOffsetInput × TerminalLevelInput
abbrev TerminalSuffixContextBaseEncoding := encProd TerminalOffsetInputEncoding TerminalLevelInputEncoding

abbrev TerminalSuffixContextEntryInput := TerminalSuffixContextBase × TerminalSelectorHeader × ℕ
abbrev TerminalSuffixContextEntryInputEncoding := encProd TerminalSuffixContextBaseEncoding
  (encProd TerminalSelectorHeaderEncoding encUnary)

def terminalSuffixContextFormDimensions (params : TerminalOffsetParameters)
    (h : TerminalSelectorHeader) : TerminalFormDimensions :=
  ((h.1.2.2.1, h.1.2.2.2), (digitBase h.1.2.1, params.1, params.2.1))

private theorem terminalSuffixContextFormDimensions_polyTime :
    ComputableInPolyTime (fun p : TerminalOffsetParameters × TerminalSelectorHeader =>
      terminalSuffixContextFormDimensions p.1 p.2)
      (encProd TerminalOffsetParametersEncoding TerminalSelectorHeaderEncoding) TerminalFormDimensionsEncoding := by
  let h := id' (encIn := encProd TerminalOffsetParametersEncoding TerminalSelectorHeaderEncoding)
  let header := h.snd'.fst'
  have digit := unary_pow_clog_const (unary_add' header.snd'.fst' (const 1)) 2 4
  exact header.snd'.snd'.prod (digit.prod (h.fst'.fst'.prod h.fst'.snd'.fst'))

def terminalSuffixContextEntry (p : TerminalSuffixContextEntryInput) : TerminalSuffixContextEntry :=
  let (base, level) := p.1
  let (header, i) := p.2
  let ordinal := header.1.1
  let node := level.2.2.getD ordinal ((0, []), 0, [])
  let offsets := terminalOffsetPrefix base i
  let count := (terminalHeaderCosts base.1 header).2.2.2.1
  (count, (level, node, ordinal), terminalSuffixContextFormDimensions base.1 header,
    offsets.2.1, offsets.2.2.1, offsets.2.2.2)

private theorem terminalSuffixContextEntry_polyTime :
    ComputableInPolyTime terminalSuffixContextEntry TerminalSuffixContextEntryInputEncoding
      TerminalSuffixContextEntryEncoding := by
  let p := id' (encIn := TerminalSuffixContextEntryInputEncoding)
  let base := p.fst'.fst'
  let level := p.fst'.snd'
  let hdr := p.snd'.fst'
  let ordinal := hdr.fst'.fst'
  have hnode := listGetDWithInput level.snd'.snd' ordinal ((0, []), 0, [])
  have hoff := terminalOffsetPrefix_polyTime.comp (base.prod p.snd'.snd')
  have hfields := base.fst'.prod hdr
  have hcount := (terminalHeaderCosts_polyTime.comp hfields).snd'.snd'.snd'.fst'
  have hdims := terminalSuffixContextFormDimensions_polyTime.comp hfields
  exact hcount.prod ((level.prod (hnode.prod ordinal)).prod (hdims.prod hoff.snd'))

def terminalSuffixContextBase (old : ℕ) (p : TerminalSuffixContextInput) : TerminalSuffixContextBase :=
  let start := terminalNativeRowStart p.1 old + 6 * p.1.1.2.2
  let next := (terminalLevelHeader p.1 (old + 1)).1
  ((p.1.1, (start, next.1, next.2, 0), (terminalLevelHeader p.1 old).2), p.2.1)

private theorem terminalSuffixContextBase_polyTime (old : ℕ) :
    ComputableInPolyTime (terminalSuffixContextBase old) TerminalSuffixContextInputEncoding
      TerminalSuffixContextBaseEncoding := by
  let p := id' (encIn := TerminalSuffixContextInputEncoding)
  let layout := p.fst'
  let start := unary_add' ((terminalNativeRowStart_polyTime old).comp layout)
    (unary_mul' (const 6) layout.fst'.snd'.snd')
  let next := ((terminalLevelHeader_polyTime (old + 1)).comp layout).fst'
  let offsets := start.prod (next.fst'.prod (next.snd'.prod (const 0 (encOut := encUnary))))
  let headers := ((terminalLevelHeader_polyTime old).comp layout).snd'
  exact (layout.fst'.prod (offsets.prod headers)).prod p.snd'.fst'

def terminalSuffixContextEntries (base : TerminalSuffixContextBase) : List TerminalSuffixContextEntry :=
  base.1.2.2.zipIdx.map fun h => terminalSuffixContextEntry (base, h)

private theorem terminalSuffixContextEntries_polyTime :
    ComputableInPolyTime terminalSuffixContextEntries TerminalSuffixContextBaseEncoding
      (encList TerminalSuffixContextEntryEncoding) := by
  let p := id' (encIn := TerminalSuffixContextBaseEncoding)
  have headers := (zipIdx TerminalSelectorHeaderEncoding).comp p.fst'.snd'.snd'
  exact mapWithInput headers terminalSuffixContextEntry_polyTime

def terminalSuffixEntryCovers (column : ℕ) (entry : TerminalSuffixContextEntry) : Bool :=
  let start := entry.2.2.2.2.2
  decide (start ≤ column) && decide (column < start + entry.1)

def terminalSuffixContext (old : ℕ) (p : TerminalSuffixContextInput) : Option TerminalSuffixContext :=
  ((terminalSuffixContextEntries (terminalSuffixContextBase old p)).find?
    (terminalSuffixEntryCovers p.2.2)).map Prod.snd

theorem terminalSuffixContext_polyTime (old : ℕ) :
    ComputableInPolyTime (terminalSuffixContext old) TerminalSuffixContextInputEncoding
      (encSilentOption TerminalSuffixContextEncoding) := by
  let h := id' (encIn := TerminalSuffixContextInputEncoding)
  let p := fst TerminalSuffixContextInputEncoding TerminalSuffixContextEntryEncoding
  let entry := snd TerminalSuffixContextInputEncoding TerminalSuffixContextEntryEncoding
  let start := entry.snd'.snd'.snd'.snd'.snd'
  let col := p.snd'.snd'
  have htest : ComputableInPolyTime (fun p : TerminalSuffixContextInput × TerminalSuffixContextEntry =>
      terminalSuffixEntryCovers p.1.2.2 p.2)
      (encProd TerminalSuffixContextInputEncoding TerminalSuffixContextEntryEncoding) encBool :=
    bool_and.comp ((unary_le.comp (start.prod col)).prod (unary_lt' col (unary_add' start entry.fst')))
  have entries := terminalSuffixContextEntries_polyTime.comp (terminalSuffixContextBase_polyTime old)
  have found := findWithInput (test := fun (p : TerminalSuffixContextInput) (e : TerminalSuffixContextEntry) =>
    terminalSuffixEntryCovers p.2.2 e) entries htest
  exact optionMapWithInput found entry.snd'

def terminalSuffixNativeContext (F : def_pairing) (κ : ℕ)
    (level : TerminalLevelInput) (S : SelectionInstructions) : TerminalSuffixContext :=
  ((level, level.2.2.getD S.node ((0, []), 0, []), S.node), terminalFormDimensions F κ S,
    S.firstStart, S.secondStart, S.columnStart)

def terminalSuffixNativeCovers (F : def_pairing) (κ column : ℕ) (S : SelectionInstructions) : Bool :=
  S.columnStart ≤ column && column < S.columnStart + (S.outputOrder F κ).length

set_option maxHeartbeats 850000 in
private theorem terminalSuffixContextEntries_eq {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (F : def_pairing) (κ ell prefixWidth rootBlocks rootColumns : ℕ)
    (literals : RootLiterals k M m roots) (seeds : List BitPointer) (old : Fin k) (next : old.val + 1 < k)
    (column : ℕ) :
    let ins := D.instructionList F κ ell prefixWidth literals seeds
    let level := terminalLevelInput D.schedule D.addresses D.forestShapes old.val
    let base := terminalSuffixContextBase old.val (terminalLayoutOf F κ ell rootBlocks rootColumns ins, level, column)
    terminalSuffixContextEntries base = (ins.levels old).selectors.map fun S =>
      (S.outputCount F κ, terminalSuffixNativeContext F κ level S) := by
  intro ins level base
  let nodes := (ins.levels old).selectors
  let params := (SelectorPayloadLength F κ, SelectorPayWidth F κ, ell)
  let start := (ins.levels old).rowStart + 6 * ell
  let offsets : DescentPlan.Offsets := (start, D.rawFirstCount (old.val + 1), D.rawSecondCount (old.val + 1), 0)
  let p : TerminalOffsetInput := (params, offsets, nodes.map terminalSelectorHeader)
  have hBase : base = (p, level) := by
    unfold base terminalSuffixContextBase
    rw [terminalNativeRowStart_eq D F κ ell prefixWidth rootBlocks rootColumns literals seeds old,
      terminalLevelHeader_eq_native F κ ell rootBlocks rootColumns ins ⟨old.val + 1, next⟩,
      terminalLevelHeader_eq_native F κ ell rootBlocks rootColumns ins old]
    have hf : (ins.levels ⟨old.val + 1, next⟩).first.size = D.rawFirstCount (old.val + 1) := D.firstProducts_size ..
    have hs : (ins.levels ⟨old.val + 1, next⟩).second.size = D.rawSecondCount (old.val + 1) := D.secondProducts_size ..
    rw [hf, hs]
    rfl
  have hPrefix (i : ℕ) : terminalOffsetPrefix p i =
      (start + (((nodes.take i).map fun S => S.drawWidth F κ ell).sum),
        D.rawFirstCount (old.val + 1) + (((nodes.take i).map fun S => S.leftCount F κ).sum),
        D.rawSecondCount (old.val + 1) + (((nodes.take i).map fun S => S.rightCount F κ).sum),
        (((nodes.take i).map fun S => S.outputCount F κ).sum)) := by
    simp only [terminalOffsetPrefix, terminalHeaderSum, ← List.map_take, List.map_map, Function.comp_def,
      p, params, terminalHeaderCosts_eq_native, offsets, Nat.zero_add]
  rw [hBase]
  apply List.ext_getElem (by simp [terminalSuffixContextEntries, p, nodes])
  intro i hi _
  have hn : i < nodes.length := by simpa only [terminalSuffixContextEntries, p, List.length_map, List.length_zipIdx] using hi
  obtain ⟨_, hFirst, hSecond, hCol⟩ := D.instructionList_selector_get F κ ell prefixWidth literals seeds old ⟨i, hn⟩
  simp only [terminalSuffixContextEntries, p, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  change terminalSuffixContextEntry ((p, level), terminalSelectorHeader nodes[i], i) = _
  unfold terminalSuffixContextEntry
  dsimp only
  change ((terminalHeaderCosts params (terminalSelectorHeader nodes[i])).2.2.2.1,
    (level, level.2.2.getD nodes[i].node ((0, []), 0, []), nodes[i].node),
    terminalSuffixContextFormDimensions params (terminalSelectorHeader nodes[i]),
    (terminalOffsetPrefix p i).2) = _
  rw [show params = (SelectorPayloadLength F κ, SelectorPayWidth F κ, ell) from rfl, terminalHeaderCosts_eq_native, hPrefix]
  simp only [List.get_eq_getElem] at hFirst hSecond hCol
  rw [← hFirst, ← hSecond, ← hCol]
  rfl

theorem terminalSuffixContext_eq {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (F : def_pairing) (κ ell prefixWidth rootBlocks rootColumns : ℕ)
    (literals : RootLiterals k M m roots) (seeds : List BitPointer) (old : Fin k) (next : old.val + 1 < k)
    (column : ℕ) :
    let ins := D.instructionList F κ ell prefixWidth literals seeds
    let level := terminalLevelInput D.schedule D.addresses D.forestShapes old.val
    terminalSuffixContext old.val (terminalLayoutOf F κ ell rootBlocks rootColumns ins, level, column) =
      (((ins.levels old).selectors.find? (terminalSuffixNativeCovers F κ column)).map
        (terminalSuffixNativeContext F κ level)) := by
  intro ins level
  rw [terminalSuffixContext, terminalSuffixContextEntries_eq D F κ ell prefixWidth rootBlocks rootColumns literals seeds old
    next column, List.find?_map, Option.map_map]
  have hPred : terminalSuffixEntryCovers column ∘ (fun S => (S.outputCount F κ, terminalSuffixNativeContext F κ level S)) =
      terminalSuffixNativeCovers F κ column := by
    funext S
    change (decide (S.columnStart ≤ column) && decide (column < S.columnStart + S.outputCount F κ)) = _
    rw [← (S.order_lengths F κ).2.2]
    rfl
  rw [hPred]
  rfl

theorem terminalSuffixNativeContext_eq_node {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (F : def_pairing) (κ t : ℕ) (sel : D.SelectionNode) (offsets : DescentPlan.Offsets) :
    let level := terminalLevelInput D.schedule D.addresses D.forestShapes t
    let S := D.nodeInstructions t sel offsets
    terminalSuffixNativeContext F κ level S =
      ((level, terminalRawNode (D.nodeAt sel), sel.1.val), terminalFormDimensions F κ S,
        offsets.2.1, offsets.2.2.1, offsets.2.2.2) := by
  intro level S
  unfold terminalSuffixNativeContext
  change ((level, (D.forestShapes.map terminalRawNode).getD sel.1.val ((0, []), 0, []), sel.1.val), _, _) = _
  have h : sel.1.val < (D.forestShapes.map terminalRawNode).length := by
    simpa only [List.length_map] using sel.1.isLt
  rw [List.getD_eq_getElem _ _ h, List.getElem_map]
  rfl

end Obfuscation.FE1

end
