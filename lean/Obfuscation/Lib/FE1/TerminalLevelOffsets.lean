module

public import Obfuscation.Lib.FE1.TerminalSelectorOffsets
import Obfuscation.Lib.FE1.InstructionReadout
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-!
Outside Lean: cslib-frontier's `ComputableInPolyTime` unary arithmetic,
`listGetDWithInput`, `mapConst` and `unary_sum`, and Lean's list indexing laws.
Checks the live level shapes and the independent selector and quadratic tape
positions computed from the live header list.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

/-- The sizes of the ordinary first and second lists and all outgoing selectors. -/
abbrev TerminalLevelHeader := (ℕ × ℕ) × List TerminalSelectorHeader
abbrev TerminalLevelHeaderEncoding := encProd (encProd encUnary encUnary) (encList TerminalSelectorHeaderEncoding)

/-- Selector parameters, native tape prefix, root dimensions, and ordered level headers. -/
abbrev TerminalLayoutInput := TerminalOffsetParameters × (ℕ × ℕ × ℕ) × List TerminalLevelHeader
abbrev TerminalLayoutInputEncoding := encProd TerminalOffsetParametersEncoding
  (encProd (encProd encUnary (encProd encUnary encUnary)) (encList TerminalLevelHeaderEncoding))

abbrev terminalLevelHeader (p : TerminalLayoutInput) (t : ℕ) : TerminalLevelHeader := p.2.2.getD t ((0, 0), [])

theorem terminalLevelHeader_polyTime (t : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutInput => terminalLevelHeader p t)
      TerminalLayoutInputEncoding TerminalLevelHeaderEncoding :=
  listGetDWithInput (id' (encIn := TerminalLayoutInputEncoding)).snd'.snd' (const t) ((0, 0), [])

def terminalIncomingHeaders (p : TerminalLayoutInput) (t : ℕ) : List TerminalSelectorHeader :=
  if t = 0 then [] else (terminalLevelHeader p (t - 1)).2

theorem terminalIncomingHeaders_polyTime (t : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutInput => terminalIncomingHeaders p t)
      TerminalLayoutInputEncoding (encList TerminalSelectorHeaderEncoding) := by
  unfold terminalIncomingHeaders
  by_cases ht : t = 0
  · simp only [ht, ite_true]
    exact const []
  · simp only [ht, ite_false]
    exact (terminalLevelHeader_polyTime (t - 1)).snd'

/-- Compute the two padded row counts and the number of power columns. -/
def terminalLevelShape (p : TerminalLayoutInput) (t : ℕ) : ℕ × ℕ × ℕ :=
  let h := terminalLevelHeader p t
  let incoming := terminalIncomingHeaders p t
  let first := max 3 (h.1.1 + terminalHeaderSum (fun c => c.2.1) p.1 incoming)
  let second := max 3 (h.1.2 + terminalHeaderSum (fun c => c.2.2.1) p.1 incoming)
  if t = 0 then (p.2.1.2.1 * first, second, p.2.1.2.2)
  else (first, second, terminalHeaderSum (fun c => c.2.2.2.1) p.1 incoming)

theorem terminalLevelShape_polyTime (t : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutInput => terminalLevelShape p t)
      TerminalLayoutInputEncoding (encProd encUnary (encProd encUnary encUnary)) := by
  let h := id' (encIn := TerminalLayoutInputEncoding)
  let c := id' (encIn := TerminalHeaderCostsEncoding)
  let base := (terminalLevelHeader_polyTime t).fst'
  let incoming := terminalIncomingHeaders_polyTime t
  let left := terminalHeaderSum_polyTime c.snd'.fst' h.fst' incoming
  let right := terminalHeaderSum_polyTime c.snd'.snd'.fst' h.fst' incoming
  let cols := terminalHeaderSum_polyTime c.snd'.snd'.snd'.fst' h.fst' incoming
  let first := unary_max.comp ((const 3).prod (unary_add' base.fst' left))
  let second := unary_max.comp ((const 3).prod (unary_add' base.snd' right))
  unfold terminalLevelShape
  by_cases ht : t = 0
  · simp only [ht, ite_true]
    simpa only [ht, Function.comp_def] using (unary_mul' h.snd'.fst'.snd'.fst' first).prod
      (second.prod h.snd'.fst'.snd'.snd')
  · simp only [ht, ite_false]
    exact first.prod (second.prod cols)

def terminalNativeLevelWidth (p : TerminalOffsetParameters) (h : TerminalLevelHeader) : ℕ :=
  6 * p.2.2 + terminalHeaderSum Prod.fst p h.2

private theorem terminalNativeLevelWidth_polyTime :
    ComputableInPolyTime (fun p : TerminalOffsetParameters × TerminalLevelHeader => terminalNativeLevelWidth p.1 p.2)
      (encProd TerminalOffsetParametersEncoding TerminalLevelHeaderEncoding) encUnary := by
  let p := fst TerminalOffsetParametersEncoding TerminalLevelHeaderEncoding
  let h := snd TerminalOffsetParametersEncoding TerminalLevelHeaderEncoding
  let port := fst encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
  exact unary_add' (unary_mul' (const 6) p.snd'.snd') (terminalHeaderSum_polyTime port p h.snd')

def terminalNativeRowStart (p : TerminalLayoutInput) (t : ℕ) : ℕ :=
  p.2.1.1 + ((p.2.2.take t).map (terminalNativeLevelWidth p.1)).sum

theorem terminalNativeRowStart_polyTime (t : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutInput => terminalNativeRowStart p t)
      TerminalLayoutInputEncoding encUnary := by
  let p := id' (encIn := TerminalLayoutInputEncoding)
  let before := listTakeWithInput p.snd'.snd' (const t)
  exact unary_add' p.snd'.fst'.fst' (unary_sum.comp (mapWith terminalNativeLevelWidth_polyTime p.fst' before))

def terminalLevelRawSelectors (p : TerminalLayoutInput) (t : ℕ) : List RawSelector :=
  let start := terminalNativeRowStart p t + 6 * p.1.2.2
  let next := (terminalLevelHeader p (t + 1)).1
  (terminalOffsetSelectors (p.1, (start, next.1, next.2, 0), (terminalLevelHeader p t).2)).1

theorem terminalLevelRawSelectors_polyTime (t : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutInput => terminalLevelRawSelectors p t)
      TerminalLayoutInputEncoding (encList rawSelectorEncoding) := by
  let p := id' (encIn := TerminalLayoutInputEncoding)
  let start := unary_add' (terminalNativeRowStart_polyTime t) (unary_mul' (const 6) p.fst'.snd'.snd')
  let next := (terminalLevelHeader_polyTime (t + 1)).fst'
  let offsets := start.prod (next.fst'.prod (next.snd'.prod (const 0 (encOut := encUnary))))
  exact (terminalOffsetSelectors_polyTime.comp
    (p.fst'.prod (offsets.prod (terminalLevelHeader_polyTime t).snd'))).fst'

def terminalFairIncomingWidth (p : TerminalLayoutInput) (t : ℕ) : ℕ :=
  terminalHeaderSum (fun c => c.2.2.2.2) p.1 (terminalIncomingHeaders p t)

theorem terminalFairIncomingWidth_polyTime (t : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutInput => terminalFairIncomingWidth p t)
      TerminalLayoutInputEncoding encUnary := by
  let p := id' (encIn := TerminalLayoutInputEncoding)
  let c := id' (encIn := TerminalHeaderCostsEncoding)
  exact terminalHeaderSum_polyTime c.snd'.snd'.snd'.snd' p.fst' (terminalIncomingHeaders_polyTime t)

def terminalFairLevelWidth (p : TerminalLayoutInput) (t : ℕ) : ℕ :=
  let s := terminalLevelShape p t
  terminalFairIncomingWidth p t + (9 + 9 * (s.1 + s.2.1)) * p.1.2.2

theorem terminalFairLevelWidth_polyTime (t : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutInput => terminalFairLevelWidth p t)
      TerminalLayoutInputEncoding encUnary := by
  let p := id' (encIn := TerminalLayoutInputEncoding)
  let s := terminalLevelShape_polyTime t
  let count := unary_add' (const 9) (unary_mul' (const 9) (unary_add' s.fst' s.snd'.fst'))
  exact unary_add' (terminalFairIncomingWidth_polyTime t) (unary_mul' count p.fst'.snd'.snd')

def terminalFairLevelStart (p : TerminalLayoutInput) (t : ℕ) : ℕ :=
  ((List.range t).map (terminalFairLevelWidth p)).sum

theorem terminalFairLevelStart_polyTime (t : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutInput => terminalFairLevelStart p t)
      TerminalLayoutInputEncoding encUnary :=
  unary_sum.comp (mapConst (List.range t) (fun j _ => terminalFairLevelWidth_polyTime j))

def terminalFairQuadStart (p : TerminalLayoutInput) (t : ℕ) : ℕ :=
  terminalFairLevelStart p t + terminalFairIncomingWidth p t

theorem terminalFairQuadStart_polyTime (t : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutInput => terminalFairQuadStart p t)
      TerminalLayoutInputEncoding encUnary :=
  unary_add' (terminalFairLevelStart_polyTime t) (terminalFairIncomingWidth_polyTime t)

/-- The fair word for each selector starts after the preceding selectors in its level. -/
def terminalFairSelectorStart (p : TerminalLayoutInput) (t j : ℕ) : ℕ :=
  terminalFairLevelStart p t + terminalHeaderSum (fun c => c.2.2.2.2) p.1 ((terminalIncomingHeaders p t).take j)

theorem terminalFairSelectorStart_polyTime (t : ℕ) :
    ComputableInPolyTime (fun p : TerminalLayoutInput × ℕ => terminalFairSelectorStart p.1 t p.2)
      (encProd TerminalLayoutInputEncoding encUnary) encUnary := by
  let p := fst TerminalLayoutInputEncoding encUnary
  let c := id' (encIn := TerminalHeaderCostsEncoding)
  let before := listTakeWithInput ((terminalIncomingHeaders_polyTime t).comp p) (snd TerminalLayoutInputEncoding encUnary)
  exact unary_add' ((terminalFairLevelStart_polyTime t).comp p)
    (terminalHeaderSum_polyTime c.snd'.snd'.snd'.snd' p.fst' before)

/-- Read the layout metadata from a typed native instruction word. -/
def terminalLayoutOf {k : ℕ} (F : def_pairing) (κ ell rootBlocks rootColumns : ℕ)
    (ins : InstructionList k) : TerminalLayoutInput :=
  ((SelectorPayloadLength F κ, SelectorPayWidth F κ, ell), (ins.prefixWidth, rootBlocks, rootColumns),
    List.ofFn fun t =>
      let l := ins.levels t
      ((l.first.size, l.second.size), l.selectors.map terminalSelectorHeader))

theorem terminalLevelHeader_eq_native {k : ℕ} (F : def_pairing) (κ ell rootBlocks rootColumns : ℕ)
    (ins : InstructionList k) (t : Fin k) :
    terminalLevelHeader (terminalLayoutOf F κ ell rootBlocks rootColumns ins) t.val =
      (((ins.levels t).first.size, (ins.levels t).second.size), (ins.levels t).selectors.map terminalSelectorHeader) :=
  List.getD_ofFn _ t _

theorem terminalIncomingHeaders_eq_native {k : ℕ} (F : def_pairing) (κ ell rootBlocks rootColumns : ℕ)
    (ins : InstructionList k) (t : Fin k) :
    terminalIncomingHeaders (terminalLayoutOf F κ ell rootBlocks rootColumns ins) t.val =
      (ins.incoming t).map terminalSelectorHeader := by
  unfold terminalIncomingHeaders InstructionList.incoming InstructionList.previousLevel
  by_cases ht : t.val = 0
  · simp only [ht, ite_true, Nat.lt_irrefl, dite_false, Option.elim_none, List.map_nil]
  · rw [ite_eq_right ht, dite_eq_left (Nat.pos_of_ne_zero ht)]
    exact congrArg Prod.snd (terminalLevelHeader_eq_native F κ ell rootBlocks rootColumns ins
      ⟨t.val - 1, (Nat.sub_le _ _).trans_lt t.isLt⟩)

/-- The shape read by the live terminal circuit is the frozen quadratic shape. -/
theorem terminalLevelShape_eq_native {k : ℕ} (F : def_pairing) (κ ell rootBlocks rootColumns : ℕ)
    (ins : InstructionList k) (t : Fin k) :
    terminalLevelShape (terminalLayoutOf F κ ell rootBlocks rootColumns ins) t.val =
      (ins.firstCount F κ rootBlocks t, ins.secondCount F κ t, ins.keyColumnCount F κ rootColumns t) := by
  dsimp only [terminalLevelShape, InstructionList.firstCount, InstructionList.secondCount, InstructionList.keyColumnCount]
  rw [terminalLevelHeader_eq_native, terminalIncomingHeaders_eq_native]
  simp only [terminalHeaderSum, terminalLayoutOf, List.map_map, Function.comp_def, terminalHeaderCosts_eq_native]
  split <;> rfl

private theorem terminalSelectorsCodec_width_eq_header (F : def_pairing) (κ ell : ℕ)
    (nodes : List SelectionInstructions) :
    (terminalSelectorsCodec F κ ell nodes).width =
      terminalHeaderSum (fun c => c.2.2.2.2) (SelectorPayloadLength F κ, SelectorPayWidth F κ, ell)
        (nodes.map terminalSelectorHeader) := by
  induction nodes with
  | nil => rfl
  | cons node nodes ih =>
    change (terminalSelectorCodec F κ ell node).width + (terminalSelectorsCodec F κ ell nodes).width = _
    rw [ih]
    simp only [terminalHeaderSum, List.map_cons, List.sum_cons, terminalHeaderCosts_eq_native]

/-- The same level metadata from live forest nodes and public address words. -/
def terminalLiveLevelHeader (levels : ℕ) (direct : Bool) (directSecond : ℕ) (p : TerminalLevelInput) :
    TerminalLevelHeader :=
  ((if direct then if p.1.1 = 0 then (1, directSecond) else (0, 0)
    else ((terminalLevelFirstKeys p).length, (terminalLevelSecondKeys levels p).length)),
    terminalSelectorHeaders levels p)

theorem terminalLiveLevelHeader_polyTime (levels : ℕ) (direct : Bool) (directSecond : ℕ) :
    ComputableInPolyTime (terminalLiveLevelHeader levels direct directSecond)
      TerminalLevelInputEncoding TerminalLevelHeaderEncoding := by
  let h := id' (encIn := TerminalLevelInputEncoding)
  let n := encProd encUnary encUnary
  let a := (length_list TerminalKeyEncoding).comp terminalLevelFirstKeys_polyTime
  let b := (length_list TerminalKeyEncoding).comp (terminalLevelSecondKeys_polyTime levels)
  let test := decide_eq' h.fst'.fst' (const 0)
  let base := test.ite (const ((1, directSecond) : ℕ × ℕ) (encOut := n)) (const (0, 0))
  cases direct with
  | false => exact (a.prod b).prod (terminalSelectorHeaders_polyTime levels)
  | true =>
    apply (base.prod (terminalSelectorHeaders_polyTime levels)).of_enc_eq
    intro p
    simp only [terminalLiveLevelHeader, ite_true, decide_eq_true_eq]
    rfl

theorem terminalLiveLevelHeader_eq {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (F : def_pairing) (κ ell start t : ℕ) :
    terminalLiveLevelHeader k D.direct (roots * M ^ 2)
      (terminalLevelInput D.schedule D.addresses D.forestShapes t) =
      ((D.rawFirstCount t, D.rawSecondCount t), (D.selectorInstructions F κ ell t start).1.map terminalSelectorHeader) := by
  unfold terminalLiveLevelHeader
  rw [terminalSelectorHeaders_eq_native D F κ ell t start]
  have hT : (terminalLevelInput D.schedule D.addresses D.forestShapes t).1.1 = t := rfl
  rw [hT]
  unfold DescentPlan.rawFirstCount DescentPlan.rawSecondCount
  by_cases direct : D.direct
  · by_cases zero : t = 0 <;> simp only [direct, ite_true, zero, ite_false]
  · simp only [direct, Bool.false_eq_true, ite_false]
    change (((terminalLevelFirstKeys (terminalLevelInput D.schedule D.addresses D.forestShapes t)).length,
      (terminalLevelSecondKeys k (terminalLevelInput D.schedule D.addresses D.forestShapes t)).length), _) = _
    rw [terminalLevelFirstKeys_eq, terminalLevelSecondKeys_eq]
    simp only [List.length_map, DescentPlan.levelLayout, DescentPlan.levelAddresses,
      RealisationLayout.firstCount, RealisationLayout.secondCount]

/-- The ordered live metadata agrees with the level fields of the native instruction word. -/
theorem terminalLiveLayout_eq {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (F : def_pairing) (κ ell prefixWidth rootBlocks rootColumns : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) :
    let ins := D.instructionList F κ ell prefixWidth literals candidates
    let live := List.ofFn fun t : Fin k => terminalLiveLevelHeader k D.direct (roots * M ^ 2)
      (terminalLevelInput D.schedule D.addresses D.forestShapes t.val)
    ((SelectorPayloadLength F κ, SelectorPayWidth F κ, ell), (prefixWidth, rootBlocks, rootColumns), live) =
      terminalLayoutOf F κ ell rootBlocks rootColumns ins := by
  intro ins live
  apply congrArg (fun l => ((SelectorPayloadLength F κ, SelectorPayWidth F κ, ell),
    (prefixWidth, rootBlocks, rootColumns), l))
  apply congrArg (List.ofFn (n := k))
  funext t
  let start := (ins.levels t).rowStart + 6 * ell
  have h := terminalLiveLevelHeader_eq D F κ ell start t.val
  have hSel := D.level_selectors F κ ell prefixWidth literals candidates t
  have hFirst : (ins.levels t).first.size = D.rawFirstCount t.val := D.firstProducts_size ..
  have hSecond : (ins.levels t).second.size = D.rawSecondCount t.val := D.secondProducts_size ..
  change (ins.levels t).selectors = (D.selectorInstructions F κ ell t.val start).1 at hSel
  dsimp only
  rw [hFirst, hSecond, hSel]
  exact h

private theorem terminalLevelHeader_nativeWidth {k : ℕ} (F : def_pairing) (κ ell rootBlocks rootColumns : ℕ)
    (ins : InstructionList k) (t : Fin k) :
    terminalNativeLevelWidth (terminalLayoutOf F κ ell rootBlocks rootColumns ins).1
      (terminalLevelHeader (terminalLayoutOf F κ ell rootBlocks rootColumns ins) t.val) =
      6 * ell + ((ins.levels t).selectors.map fun S => S.drawWidth F κ ell).sum := by
  rw [terminalLevelHeader_eq_native]
  simp only [terminalNativeLevelWidth, terminalHeaderSum, terminalLayoutOf, List.map_map, Function.comp_def,
    terminalHeaderCosts_eq_native]

private theorem terminalNativeRowStart_succ (p : TerminalLayoutInput) (t : ℕ) (ht : t < p.2.2.length) :
    terminalNativeRowStart p (t + 1) = terminalNativeRowStart p t + terminalNativeLevelWidth p.1 (terminalLevelHeader p t) := by
  simp only [terminalNativeRowStart, List.take_succ_eq_append_getElem ht, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc, terminalLevelHeader,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]

/-- Live prefix sums recover the encryption row address of every native level. -/
theorem terminalNativeRowStart_eq {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (F : def_pairing) (κ ell prefixWidth rootBlocks rootColumns : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : Fin k) :
    let ins := D.instructionList F κ ell prefixWidth literals candidates
    terminalNativeRowStart (terminalLayoutOf F κ ell rootBlocks rootColumns ins) t.val = (ins.levels t).rowStart := by
  intro ins
  let p := terminalLayoutOf F κ ell rootBlocks rootColumns ins
  have all (j : ℕ) (hj : j < k) : terminalNativeRowStart p j = (ins.levels ⟨j, hj⟩).rowStart := by
    induction j with
    | zero =>
      have h := D.instructionList_rowStart F κ ell prefixWidth literals candidates ⟨0, hj⟩
      change (ins.levels ⟨0, hj⟩).rowStart = ins.prefixWidth + _ at h
      rw [h]
      simp [terminalNativeRowStart, p, terminalLayoutOf, Fin.lt_def]
    | succ j ih =>
      have hj' : j < k := Nat.lt_of_succ_lt hj
      have hlen : j < p.2.2.length := by simpa only [p, terminalLayoutOf, List.length_ofFn] using hj'
      have hw : terminalNativeLevelWidth p.1 (terminalLevelHeader p j) =
          6 * ell + ((ins.levels ⟨j, hj'⟩).selectors.map fun S => S.drawWidth F κ ell).sum :=
        terminalLevelHeader_nativeWidth F κ ell rootBlocks rootColumns ins ⟨j, hj'⟩
      rw [terminalNativeRowStart_succ p j hlen, ih hj', hw]
      have he := D.instructionList_draw_end F κ ell prefixWidth literals candidates ⟨j, hj'⟩
      change (ins.levels ⟨j, hj'⟩).rowStart + 6 * ell + ((ins.levels ⟨j, hj'⟩).selectors.map
        fun S => S.drawWidth F κ ell).sum = _ at he
      simpa only [dite_eq_left hj, Nat.add_assoc] using he
  exact all t.val t.isLt

/-- Exact selector records at every level that has a successor. -/
theorem terminalLevelRawSelectors_eq {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (F : def_pairing) (κ ell prefixWidth rootBlocks rootColumns : ℕ)
    (literals : RootLiterals k M m roots) (candidates : List BitPointer) (t : Fin k) (next : t.val + 1 < k) :
    let ins := D.instructionList F κ ell prefixWidth literals candidates
    terminalLevelRawSelectors (terminalLayoutOf F κ ell rootBlocks rootColumns ins) t.val =
      (ins.levels t).selectors.map SelectionInstructions.raw := by
  intro ins
  let p := terminalLayoutOf F κ ell rootBlocks rootColumns ins
  let r := (ins.levels t).rowStart
  have hStart : terminalNativeRowStart p t.val = r :=
    terminalNativeRowStart_eq D F κ ell prefixWidth rootBlocks rootColumns literals candidates t
  have hNext := terminalLevelHeader_eq_native F κ ell rootBlocks rootColumns ins ⟨t.val + 1, next⟩
  have hCurr := terminalLevelHeader_eq_native F κ ell rootBlocks rootColumns ins t
  have hS : (ins.levels t).selectors = (D.selectorInstructions F κ ell t.val (r + 6 * ell)).1 :=
    D.level_selectors F κ ell prefixWidth literals candidates t
  have hFirst : (ins.levels ⟨t.val + 1, next⟩).first.size = D.rawFirstCount (t.val + 1) :=
    D.firstProducts_size ..
  have hSecond : (ins.levels ⟨t.val + 1, next⟩).second.size = D.rawSecondCount (t.val + 1) :=
    D.secondProducts_size ..
  dsimp only [terminalLevelRawSelectors]
  rw [hStart, hNext, hCurr, hS]
  simp only [hFirst, hSecond]
  exact congrArg Prod.fst (terminalOffsetSelectors_eq_native D F κ ell t.val (r + 6 * ell))

variable {C : Configuration} {I : Instance} {o : ℕ}

abbrev SetupPlan.terminalNativeLayout (S : SetupPlan C I o) : TerminalLayoutInput :=
  terminalLayoutOf C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (C.rootBlocks I) (C.rootColumns I) S.plan.instructions

theorem SetupPlan.terminalFairIncomingWidth_eq (S : SetupPlan C I o) (t : Fin C.levels) :
    terminalFairIncomingWidth S.terminalNativeLayout t.val =
      (terminalSelectorsCodec C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (S.plan.instructions.incoming t)).width := by
  unfold terminalFairIncomingWidth
  rw [terminalIncomingHeaders_eq_native]
  exact (terminalSelectorsCodec_width_eq_header _ _ _ _).symm

theorem SetupPlan.terminalFairLevelWidth_eq (S : SetupPlan C I o) (t : Fin C.levels) :
    terminalFairLevelWidth S.terminalNativeLayout t.val = (S.terminalSuffixLevelCodec t).width := by
  unfold terminalFairLevelWidth
  rw [terminalLevelShape_eq_native, S.terminalFairIncomingWidth_eq]
  rfl

/-- The accumulated fair offsets are exactly the widths of the preceding native codecs. -/
theorem SetupPlan.terminalFairLevelStart_eq (S : SetupPlan C I o) {t : ℕ} (ht : t ≤ C.levels) :
    terminalFairLevelStart S.terminalNativeLayout t =
      (((List.finRange C.levels).take t).map fun j => (S.terminalSuffixLevelCodec j).width).sum := by
  apply congrArg List.sum
  apply List.ext_getElem (by simp [Nat.min_eq_left ht])
  intro j hj _
  have hjt : j < t := by simpa only [List.length_map, List.length_range] using hj
  have hj' : j < C.levels := hjt.trans_le ht
  rw [List.getElem_map, List.getElem_range, List.getElem_map,
    ← List.getElem_take' (xs := List.finRange C.levels) (j := t)
      (by simpa only [List.length_finRange] using hj') hjt, List.getElem_finRange]
  exact S.terminalFairLevelWidth_eq ⟨j, hj'⟩

theorem SetupPlan.terminalFairQuadStart_eq (S : SetupPlan C I o) (t : Fin C.levels) :
    terminalFairQuadStart S.terminalNativeLayout t.val =
      (((List.finRange C.levels).take t.val).map fun j => (S.terminalSuffixLevelCodec j).width).sum +
        (terminalSelectorsCodec C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (S.plan.instructions.incoming t)).width := by
  unfold terminalFairQuadStart
  rw [S.terminalFairLevelStart_eq t.isLt.le, S.terminalFairIncomingWidth_eq]

theorem SetupPlan.terminalFairSelectorStart_eq (S : SetupPlan C I o) (t : Fin C.levels) (j : ℕ) :
    terminalFairSelectorStart S.terminalNativeLayout t.val j =
      (((List.finRange C.levels).take t.val).map fun r => (S.terminalSuffixLevelCodec r).width).sum +
        (terminalSelectorsCodec C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
          ((S.plan.instructions.incoming t).take j)).width := by
  unfold terminalFairSelectorStart
  rw [S.terminalFairLevelStart_eq t.isLt.le, terminalIncomingHeaders_eq_native, ← List.map_take,
    terminalSelectorsCodec_width_eq_header]
  rfl

private theorem SetupPlan.terminalSuffixCodec_width (S : SetupPlan C I o) (levels : List (Fin C.levels)) :
    (S.terminalSuffixCodec levels).width = (levels.map fun j => (S.terminalSuffixLevelCodec j).width).sum := by
  induction levels with
  | nil => rfl
  | cons t rest ih =>
    change (S.terminalSuffixLevelCodec t).width + (S.terminalSuffixCodec rest).width = _
    rw [ih, List.map_cons, List.sum_cons]

/-- The computed terminal end is the full native codec width. -/
theorem SetupPlan.terminalFairEnd_eq (S : SetupPlan C I o) :
    terminalFairLevelStart S.terminalNativeLayout C.levels = S.terminalTapeCodec.width := by
  have h0 : 0 < (List.finRange C.levels).length := by simpa using S.hk
  have hFull : List.finRange C.levels = S.rootLevel :: S.orderLaterLevels := by
    simpa only [List.drop_zero, List.getElem_finRange, Fin.cast_mk, Nat.zero_add, SetupPlan.rootLevel,
      SetupPlan.orderLaterLevels] using (List.drop_eq_getElem_cons h0)
  rw [S.terminalFairLevelStart_eq le_rfl, List.take_of_length_le (by simp), hFull, List.map_cons, List.sum_cons]
  change (S.terminalSuffixLevelCodec S.rootLevel).width + _ = S.terminalRootCodec.width + _
  rw [S.terminalSuffixCodec_width]
  change 0 + (9 + 9 * (S.plan.firstWidth S.rootLevel + S.plan.secondWidth S.rootLevel)) * C.scalarTapeWidth I + _ =
    (9 + 9 * (S.plan.firstWidth S.rootLevel + S.plan.secondWidth S.rootLevel)) * C.scalarTapeWidth I + _
  rw [Nat.zero_add]

end Obfuscation.FE1

end
