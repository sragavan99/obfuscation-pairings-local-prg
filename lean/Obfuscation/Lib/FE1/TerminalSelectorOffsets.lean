module

public import Obfuscation.Lib.FE1.TerminalSelectorHeaders
public import Obfuscation.Lib.FE1.PublicWorkInstructionParser
public import Obfuscation.Lib.FE1.InstructionOffsets
public import Obfuscation.Lib.FE1.TerminalTapeCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-!
Outside Lean: cslib-frontier's `ComputableInPolyTime.listTakeWithInput`,
`mapWith`, `zipIdx`, `unary_sum`, `unary_clog_const`, and `unary_pow_clog_const`;
Lean's `List.getElem_zipIdx` and list map laws.
Checks assembly of the live selector instruction offsets, including both the
native encryption tape and the terminal's independent replacement tape.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

/-- Payload size, share payload size and width of one field draw. -/
abbrev TerminalOffsetParameters := ℕ × ℕ × ℕ
abbrev TerminalOffsetParametersEncoding := encProd encUnary (encProd encUnary encUnary)

/-- Native tape, first-list, second-list, column, and terminal tape widths. -/
abbrev TerminalHeaderCosts := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev TerminalHeaderCostsEncoding := encProd encUnary
  (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))

def terminalHeaderCosts (p : TerminalOffsetParameters) (h : TerminalSelectorHeader) : TerminalHeaderCosts :=
  let cap := h.1.2.1
  let g := h.1.2.2.1
  let m := h.1.2.2.2
  let z := g * m
  let d := digitBase cap
  let ell := p.2.2
  let l := p.1
  let shifts := 2 * digitExponent cap * z
  let masks := 3 * ell * z
  (shifts + ell * (l * d * (4 * g + 2 * m)) + masks,
    1 + z * d * (8 * l + p.2.1),
    1 + z * d * (4 * l + p.2.1),
    2 * l * z * (d * d),
    shifts + (masks + (z * (d * d * (l * 2))) * ell))

theorem terminalHeaderCosts_polyTime :
    ComputableInPolyTime (fun p : TerminalOffsetParameters × TerminalSelectorHeader => terminalHeaderCosts p.1 p.2)
      (encProd TerminalOffsetParametersEncoding TerminalSelectorHeaderEncoding) TerminalHeaderCostsEncoding := by
  let h := snd TerminalOffsetParametersEncoding TerminalSelectorHeaderEncoding
  let p := fst TerminalOffsetParametersEncoding TerminalSelectorHeaderEncoding
  let g := h.fst'.snd'.snd'.fst'
  let m := h.fst'.snd'.snd'.snd'
  let z := unary_mul' g m
  let cap := unary_add' h.fst'.snd'.fst' (const 1)
  let d := unary_pow_clog_const cap 2 4
  let exp := (unary_clog_const 4).comp cap
  let ell := p.snd'.snd'
  let l := p.fst'
  let shifts := unary_mul' (unary_mul' (const 2) exp) z
  let masks := unary_mul' (unary_mul' (const 3) ell) z
  let weighted := unary_mul' (unary_mul' l d) (unary_add' (unary_mul' (const 4) g) (unary_mul' (const 2) m))
  let rows (n : ℕ) := unary_add' (const 1) (unary_mul' (unary_mul' z d)
    (unary_add' (unary_mul' (const n) l) p.snd'.fst'))
  let square := unary_mul' d d
  let out := unary_mul' (unary_mul' (unary_mul' (const 2) l) z) square
  let fresh := unary_mul' (unary_mul' z (unary_mul' square (unary_mul' l (const 2)))) ell
  exact (unary_add' (unary_add' shifts (unary_mul' ell weighted)) masks).prod
    ((rows 8).prod ((rows 4).prod (out.prod (unary_add' shifts (unary_add' masks fresh)))))

theorem terminalHeaderCosts_eq_native (F : def_pairing) (κ ell : ℕ) (S : SelectionInstructions) :
    terminalHeaderCosts (SelectorPayloadLength F κ, SelectorPayWidth F κ, ell) (terminalSelectorHeader S) =
      (S.drawWidth F κ ell, S.leftCount F κ, S.rightCount F κ, S.outputCount F κ,
        (terminalSelectorCodec F κ ell S).width) := by
  unfold terminalHeaderCosts terminalSelectorHeader SelectionInstructions.drawWidth SelectionInstructions.leftCount
    SelectionInstructions.rightCount SelectionInstructions.outputCount SelectionInstructions.triples
    SelectionInstructions.lengthCounts SelectionInstructions.counts LengthChoice.selectionTapeBits
    LengthChoice.selectionOmissions selectorKeyColumnCount
  dsimp only
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · rw [pow_two]
  · change _ = (S.triples * 2) * S.digitWidth +
      ((S.triples * 3) * ell + (S.triples * (S.digitBase * S.digitBase * (SelectorPayloadLength F κ * 2))) * ell)
    unfold SelectionInstructions.triples
    ring

abbrev TerminalOffsetInput := TerminalOffsetParameters × DescentPlan.Offsets × List TerminalSelectorHeader
abbrev TerminalOffsetsEncoding := encProd encUnary (encProd encUnary (encProd encUnary encUnary))
abbrev TerminalOffsetInputEncoding := encProd TerminalOffsetParametersEncoding
  (encProd TerminalOffsetsEncoding (encList TerminalSelectorHeaderEncoding))

/-- Sum each independent public charge on the requested prefix of selectors. -/
def terminalHeaderSum (project : TerminalHeaderCosts → ℕ) (p : TerminalOffsetParameters)
    (headers : List TerminalSelectorHeader) : ℕ :=
  (headers.map fun h => project (terminalHeaderCosts p h)).sum

theorem terminalHeaderSum_polyTime {A : Type} {enc : A ↪ List Bool} {p : A → TerminalOffsetParameters}
    {headers : A → List TerminalSelectorHeader} {project : TerminalHeaderCosts → ℕ}
    (hProject : ComputableInPolyTime project TerminalHeaderCostsEncoding encUnary)
    (hp : ComputableInPolyTime p enc TerminalOffsetParametersEncoding)
    (hHeaders : ComputableInPolyTime headers enc (encList TerminalSelectorHeaderEncoding)) :
    ComputableInPolyTime (fun x => terminalHeaderSum project (p x) (headers x)) enc encUnary :=
  unary_sum.comp (mapWith (hProject.comp terminalHeaderCosts_polyTime) hp hHeaders)

def terminalOffsetPrefix (p : TerminalOffsetInput) (n : ℕ) : DescentPlan.Offsets :=
  let b := p.2.1
  let headers := p.2.2.take n
  (b.1 + terminalHeaderSum Prod.fst p.1 headers,
    b.2.1 + terminalHeaderSum (fun x => x.2.1) p.1 headers,
    b.2.2.1 + terminalHeaderSum (fun x => x.2.2.1) p.1 headers,
    b.2.2.2 + terminalHeaderSum (fun x => x.2.2.2.1) p.1 headers)

theorem terminalOffsetPrefix_polyTime :
    ComputableInPolyTime (fun p : TerminalOffsetInput × ℕ => terminalOffsetPrefix p.1 p.2)
      (encProd TerminalOffsetInputEncoding encUnary) TerminalOffsetsEncoding := by
  let h := fst TerminalOffsetInputEncoding encUnary
  let headers := listTakeWithInput h.snd'.snd' (snd TerminalOffsetInputEncoding encUnary)
  let cost := id' (encIn := TerminalHeaderCostsEncoding)
  let a := terminalHeaderSum_polyTime cost.fst' h.fst' headers
  let b := terminalHeaderSum_polyTime cost.snd'.fst' h.fst' headers
  let c := terminalHeaderSum_polyTime cost.snd'.snd'.fst' h.fst' headers
  let d := terminalHeaderSum_polyTime cost.snd'.snd'.snd'.fst' h.fst' headers
  let start := h.snd'.fst'
  exact (unary_add' start.fst' a).prod ((unary_add' start.snd'.fst' b).prod
    ((unary_add' start.snd'.snd'.fst' c).prod (unary_add' start.snd'.snd'.snd' d)))

def terminalRawSelectorAt (position : DescentPlan.Offsets) (h : TerminalSelectorHeader) : RawSelector :=
  let ((node, cap, g, m), omissions) := h
  ([node, cap, g, m, position.1, position.2.1, position.2.2.1, position.2.2.2], omissions)

private theorem terminalRawSelectorAt_polyTime :
    ComputableInPolyTime (fun p : DescentPlan.Offsets × TerminalSelectorHeader => terminalRawSelectorAt p.1 p.2)
      (encProd TerminalOffsetsEncoding TerminalSelectorHeaderEncoding) rawSelectorEncoding := by
  let h := snd TerminalOffsetsEncoding TerminalSelectorHeaderEncoding
  let b := fst TerminalOffsetsEncoding TerminalSelectorHeaderEncoding
  let fields := cons' (unary_to_binary.comp h.fst'.fst')
    (cons' (unary_to_binary.comp h.fst'.snd'.fst')
    (cons' (unary_to_binary.comp h.fst'.snd'.snd'.fst')
    (cons' (unary_to_binary.comp h.fst'.snd'.snd'.snd')
    (cons' (unary_to_binary.comp b.fst')
    (cons' (unary_to_binary.comp b.snd'.fst')
    (cons' (unary_to_binary.comp b.snd'.snd'.fst')
    (cons' (unary_to_binary.comp b.snd'.snd'.snd') (const []))))))))
  have omissions : ComputableInPolyTime (fun p : DescentPlan.Offsets × TerminalSelectorHeader => p.2.2)
      (encProd TerminalOffsetsEncoding TerminalSelectorHeaderEncoding) (encList encNat) := by
    simpa only [Function.comp_def, List.map_id'] using (map unary_to_binary).comp h.snd'
  exact fields.prod omissions

def terminalOffsetSelectors (p : TerminalOffsetInput) : List RawSelector × ℕ :=
  (p.2.2.zipIdx.map fun (header, index) => terminalRawSelectorAt (terminalOffsetPrefix p index) header,
    (terminalOffsetPrefix p p.2.2.length).1)

theorem terminalOffsetSelectors_polyTime :
    ComputableInPolyTime terminalOffsetSelectors TerminalOffsetInputEncoding
      (encProd (encList rawSelectorEncoding) encUnary) := by
  let h := id' (encIn := TerminalOffsetInputEncoding)
  let index := encProd TerminalSelectorHeaderEncoding encUnary
  let indexed := (zipIdx TerminalSelectorHeaderEncoding).comp h.snd'.snd'
  let inp := fst TerminalOffsetInputEncoding index
  let entry := snd TerminalOffsetInputEncoding index
  let raw := terminalRawSelectorAt_polyTime.comp
    ((terminalOffsetPrefix_polyTime.comp (inp.prod entry.snd')).prod entry.fst')
  let width := (length_list TerminalSelectorHeaderEncoding).comp h.snd'.snd'
  exact (mapWith raw h indexed).prod ((terminalOffsetPrefix_polyTime.comp (h.prod width)).fst')

set_option maxHeartbeats 650000 in
/-- The prefix sums exactly reproduce the frozen selector records and ending row address. -/
theorem terminalOffsetSelectors_eq_native {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (F : def_pairing) (κ ell t start : ℕ) :
    let native := D.selectorInstructions F κ ell t start
    let p := (SelectorPayloadLength F κ, SelectorPayWidth F κ, ell)
    let o := (start, D.rawFirstCount (t + 1), D.rawSecondCount (t + 1), 0)
    terminalOffsetSelectors (p, o, native.1.map terminalSelectorHeader) =
      (native.1.map SelectionInstructions.raw, native.2) := by
  intro native p offsets
  have hPrefix (i : ℕ) : terminalOffsetPrefix (p, offsets, native.1.map terminalSelectorHeader) i =
      (start + (((native.1.take i).map fun S => S.drawWidth F κ ell).sum),
        D.rawFirstCount (t + 1) + (((native.1.take i).map fun S => S.leftCount F κ).sum),
        D.rawSecondCount (t + 1) + (((native.1.take i).map fun S => S.rightCount F κ).sum),
        (((native.1.take i).map fun S => S.outputCount F κ).sum)) := by
    simp only [terminalOffsetPrefix, terminalHeaderSum, ← List.map_take, List.map_map, Function.comp_def,
      p, terminalHeaderCosts_eq_native, offsets, Nat.zero_add]
  refine Prod.ext ?_ ?_
  · apply List.ext_getElem (by simp [terminalOffsetSelectors])
    intro i hi _
    have hi' : i < native.1.length := by simpa only [terminalOffsetSelectors, List.length_map, List.length_zipIdx] using hi
    obtain ⟨hT, hL, hR, hQ⟩ := D.selectorInstructions_get F κ ell t start ⟨i, hi'⟩
    simp only [terminalOffsetSelectors, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      hPrefix, terminalRawSelectorAt, terminalSelectorHeader, SelectionInstructions.raw]
    simp only [List.get_eq_getElem] at hT hL hR hQ
    rw [← hT, ← hL, ← hR, ← hQ]
  · simp only [terminalOffsetSelectors, List.length_map, hPrefix, List.take_length]
    exact (D.selectorInstructions_end F κ ell t start).symm

private theorem terminalSelectorHeader_emit {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (F : def_pairing) (κ ell t : ℕ) (nodes : List D.SelectionNode) (start : DescentPlan.Offsets) :
    (D.emitSelectors F κ ell t nodes start).map terminalSelectorHeader =
      nodes.map (fun node => terminalSelectorHeader (D.nodeInstructions t node (0, 0, 0, 0))) := by
  induction nodes generalizing start with
  | nil => rfl
  | cons node nodes ih =>
    simp only [DescentPlan.emitSelectors, List.map_cons, ih]
    rfl

theorem terminalSelectorHeaders_eq_native {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (F : def_pairing) (κ ell t start : ℕ) :
    terminalSelectorHeaders k (terminalLevelInput D.schedule D.addresses D.forestShapes t) =
      (D.selectorInstructions F κ ell t start).1.map terminalSelectorHeader := by
  rw [terminalSelectorHeaders_eq D t, (D.selectorInstructions_emit F κ ell t start).1,
    terminalSelectorHeader_emit]

/-- Live selector metadata gives the same instructions and final offset as native setup. -/
theorem terminalOffsetSelectors_eq_live {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (F : def_pairing) (κ ell t start : ℕ) :
    let p := (SelectorPayloadLength F κ, SelectorPayWidth F κ, ell)
    let o := (start, D.rawFirstCount (t + 1), D.rawSecondCount (t + 1), 0)
    terminalOffsetSelectors (p, o, terminalSelectorHeaders k (terminalLevelInput D.schedule D.addresses D.forestShapes t)) =
      ((D.selectorInstructions F κ ell t start).1.map SelectionInstructions.raw,
        (D.selectorInstructions F κ ell t start).2) := by
  rw [terminalSelectorHeaders_eq_native D F κ ell t start]
  exact terminalOffsetSelectors_eq_native D F κ ell t start

end Obfuscation.FE1

end
