module

public import Obfuscation.Lib.FE1.TerminalRawTable
public import Obfuscation.Lib.FE1.TerminalSelectorHeaders
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
Outside Lean: cslib-frontier's polynomial-time `flatMapWithInput`,
`mapWithInput`, `unary_pow_clog_const`, and `range`.
Checks the live candidate weight pointers in their frozen order.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

abbrev TerminalWeightGroup := ℕ × ℕ × ℕ × ℕ
abbrev terminalWeightGroupEncoding := encProd encUnary (encProd encUnary (encProd encUnary encUnary))

def terminalWeightGroup (tag : ℕ) (p : TerminalWeightGroup) : List RawPointer :=
  (List.range p.2.2.1).flatMap fun ordinal =>
    (List.range p.2.2.2).map fun bit => terminalWeightPointer (tag, p.1, p.2.1, ordinal, bit)

private theorem terminalWeightGroup_polyTime (tag : ℕ) :
    ComputableInPolyTime (terminalWeightGroup tag) terminalWeightGroupEncoding (encList rawPointerEncoding) := by
  let p := fst terminalWeightGroupEncoding encUnary
  let group := snd terminalWeightGroupEncoding encUnary
  let env := encProd terminalWeightGroupEncoding encUnary
  let old := fst env encUnary
  let bit := snd env encUnary
  have pointer := terminalWeightPointer_polyTime.comp
    ((const tag).prod (old.fst'.fst'.prod (old.fst'.snd'.fst'.prod (old.snd'.prod bit))))
  exact flatMapWithInput (range.comp (id' (encIn := terminalWeightGroupEncoding)).snd'.snd'.fst')
    (mapWithInput (range.comp p.snd'.snd'.snd') pointer)

abbrev TerminalWeightHeaderInput := (ℕ × ℕ) × TerminalSelectorHeader
abbrev TerminalWeightHeaderInputEncoding := encProd (encProd encUnary encUnary) TerminalSelectorHeaderEncoding

def terminalWeightHeader (p : TerminalWeightHeaderInput) : List RawPointer :=
  let ((node, cap, grids, matchings), _) := p.2
  let invocations := 4 * p.1.1 * digitBase cap ^ 2
  (List.range invocations).flatMap fun i =>
    terminalWeightGroup 1 (node, i, grids, p.1.2) ++ terminalWeightGroup 2 (node, i, matchings, p.1.2)

theorem terminalWeightHeader_polyTime :
    ComputableInPolyTime terminalWeightHeader TerminalWeightHeaderInputEncoding (encList rawPointerEncoding) := by
  let h := id' (encIn := TerminalWeightHeaderInputEncoding)
  let old := fst TerminalWeightHeaderInputEncoding encUnary
  let i := snd TerminalWeightHeaderInputEncoding encUnary
  let hdr := old.snd'.fst'
  have base := unary_pow_clog_const (unary_add' h.snd'.fst'.snd'.fst' (const 1)) 2 4
  have invocations := unary_mul' (unary_mul' (const 4) h.fst'.fst') (unary_mul' base base)
  have grids := (terminalWeightGroup_polyTime 1).comp
    (hdr.fst'.prod (i.prod (hdr.snd'.snd'.fst'.prod old.fst'.snd')))
  have matchings := (terminalWeightGroup_polyTime 2).comp
    (hdr.fst'.prod (i.prod (hdr.snd'.snd'.snd'.prod old.fst'.snd')))
  refine (flatMapWithInput (f := fun (p : TerminalWeightHeaderInput) i =>
    terminalWeightGroup 1 (p.2.1.1, i, p.2.1.2.2.1, p.1.2) ++
      terminalWeightGroup 2 (p.2.1.1, i, p.2.1.2.2.2, p.1.2))
    (range.comp invocations) (listAppend' grids matchings)).of_enc_eq ?_
  intro p
  simp only [terminalWeightHeader, Function.comp_def, pow_two]
  rfl

abbrev TerminalWeightLevelsInput := (ℕ × ℕ) × List (List TerminalSelectorHeader)
abbrev TerminalWeightLevelsInputEncoding := encProd (encProd encUnary encUnary)
  (encList (encList TerminalSelectorHeaderEncoding))

def terminalWeightCandidates (p : TerminalWeightLevelsInput) : List RawPointer :=
  p.2.flatMap fun headers => headers.flatMap fun h => terminalWeightHeader (p.1, h)

theorem terminalWeightCandidates_polyTime :
    ComputableInPolyTime terminalWeightCandidates TerminalWeightLevelsInputEncoding (encList rawPointerEncoding) := by
  let h := id' (encIn := TerminalWeightLevelsInputEncoding)
  let old := fst TerminalWeightLevelsInputEncoding (encList TerminalSelectorHeaderEncoding)
  let headers := snd TerminalWeightLevelsInputEncoding (encList TerminalSelectorHeaderEncoding)
  let env := encProd TerminalWeightLevelsInputEncoding (encList TerminalSelectorHeaderEncoding)
  let src := fst env TerminalSelectorHeaderEncoding
  let hdr := snd env TerminalSelectorHeaderEncoding
  exact flatMapWithInput h.snd' (flatMapWithInput headers (terminalWeightHeader_polyTime.comp (src.fst'.fst'.prod hdr)))

theorem terminalWeightCandidates_eq {k M m roots n : ℕ} (D : DescentPlan k M m roots n)
    (ell₁ ell₂ : ℕ) (hRule : D.rule = selectorInvocationRule D.schedule M ell₁ ell₂) :
    terminalWeightCandidates ((payloadLength ell₁ ell₂, n), (List.range k).map fun t =>
      terminalSelectorHeaders k (terminalLevelInput D.schedule D.addresses D.forestShapes t)) =
      D.weightPointers.map BitPointer.raw := by
  simp only [terminalWeightCandidates, List.flatMap_map, DescentPlan.weightPointers, List.map_flatMap]
  apply List.flatMap_congr
  intro t _
  rw [terminalSelectorHeaders_eq, List.flatMap_map]
  apply List.flatMap_congr
  intro node hn
  have hp := Nat.ne_of_gt (D.selectionNode_data hn).2.2
  simp only [terminalWeightHeader, terminalSelectorHeader, DescentPlan.nodeInstructions,
    invocationCount, hp, ite_false, hRule, selectorInvocationRule, weightedInvocationRule, weightedInvocations]
  apply List.flatMap_congr
  intro i _
  simp only [List.map_append, List.map_flatMap, List.map_map, terminalWeightGroup]
  rfl

end Obfuscation.FE1

end
