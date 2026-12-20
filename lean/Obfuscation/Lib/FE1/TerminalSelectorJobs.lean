module

public import Obfuscation.Lib.FE1.TerminalSelectorTapeRead
public import Obfuscation.Lib.FE1.PublicWorkSelectorInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Tactic.Ring

/-!
Checks the polynomial-time numeric addresses for one column of a live
suffix selector, with bounded dimensions and omission coordinates.
Outside Lean: cslib-frontier's `unary_div'`, `unary_mod'`,
`binary_min_unary'`, `unary_clog_const`, `unary_pow_clog_const` and
list lookup, range, mapping, flattening and composition laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear PublicWorkNetwork SelectorNetwork
open Turing.MultiTapeTM ComputableInPolyTime

/-- Matrix side, old second-list width, payload width, and field word width. -/
abbrev TerminalSelectorParameters := ℕ × ℕ × ℕ × ℕ
abbrev terminalSelectorParametersEncoding :=
  encProd encUnary (encProd encUnary (encProd encUnary encUnary))

/-- Each job stores a live omission and payload coordinate, then the fair tape offsets. -/
abbrev TerminalSelectorJob := List ℕ
abbrev terminalSelectorJobEncoding := encList encUnary

/-- Parameters and selector, with starting tape bit and local column ordinal. -/
abbrev TerminalSelectorJobInput := TerminalSelectorParameters × RawSelector × ℕ × ℕ
abbrev terminalSelectorJobInputEncoding :=
  encProd terminalSelectorParametersEncoding (encProd rawSelectorEncoding (encProd encUnary encUnary))

abbrev selectorJob (payload ell : ℕ) (node : SelectionInstructions) (start j pos : ℕ) :
    TerminalSelectorJob :=
  let D := node.digitBase
  let e := node.digitWidth
  let stack := j / (payload * 2)
  let pair := stack / (D * D)
  let guess := stack % (D * D)
  [pos, j / 2 % payload, j % 2, guess / D, guess % D, e, start + e * (pair * 2),
    start + (terminalSelectorGuessWidth node + (pair * 3) * ell),
    start + (terminalSelectorGuessWidth node + (terminalSelectorMaskWidth node ell + j * ell))]

/-- Compute the readout job at a specified selector column. -/
def terminalSelectorJob (p : TerminalSelectorJobInput) : TerminalSelectorJob :=
  let node := selectorFromRaw p.1.1 p.2.1
  let payload := p.1.2.2.1
  let ell := p.1.2.2.2
  let j := p.2.2.2
  let pair := j / (payload * 2) / (node.digitBase * node.digitBase)
  let pos := min p.1.2.1 (p.2.1.2.getD pair 0)
  selectorJob payload ell node p.2.2.1 j pos

/-- Every unary quantity is obtained from the input size or from a clamped binary field. -/
theorem terminalSelectorJob_polyTime :
    ComputableInPolyTime terminalSelectorJob terminalSelectorJobInputEncoding terminalSelectorJobEncoding := by
  let env := terminalSelectorJobInputEncoding
  let hIn := ComputableInPolyTime.id' (encIn := env)
  let raw := hIn.snd'.fst'
  let side := hIn.fst'.fst'
  let old := hIn.fst'.snd'.fst'
  let payload := hIn.fst'.snd'.snd'.fst'
  let ell := hIn.fst'.snd'.snd'.snd'
  let start := hIn.snd'.snd'.fst'
  let j := hIn.snd'.snd'.snd'
  obtain ⟨grids, matchings, cap, _⟩ := computable_selectorFromRaw_fields side raw
  have e := (unary_clog_const 4).comp (unary_add' cap (const 1))
  have D := unary_pow_clog_const (unary_add' cap (const 1)) 2 4
  have stack := unary_div' j (unary_mul' payload (const 2))
  have pair := unary_div' stack (unary_mul' D D)
  have guess := unary_mod' stack (unary_mul' D D)
  have pos := binary_min_unary' old (listGetD_binary 0 raw.snd' (unary_to_binary.comp pair))
  have bit := unary_mod' (unary_div' j (const 2)) payload
  have entry := unary_mod' j (const 2)
  have high := unary_div' guess D
  have low := unary_mod' guess D
  have triples := unary_mul' grids matchings
  have guessesWidth := unary_mul' (unary_mul' triples (const 2)) e
  have masksWidth := unary_mul' (unary_mul' triples (const 3)) ell
  have shiftOffset := unary_add' start (unary_mul' e (unary_mul' pair (const 2)))
  have maskOffset := unary_add' start
    (unary_add' guessesWidth (unary_mul' (unary_mul' pair (const 3)) ell))
  have freshOffset := unary_add' start (unary_add' guessesWidth (unary_add' masksWidth (unary_mul' j ell)))
  exact cons' pos (cons' bit (cons' entry (cons' high (cons' low (cons' e
    (cons' shiftOffset (cons' maskOffset (cons' freshOffset (const [])))))))))

/-- Jobs share the layout of the fixed-plan tape decoder. -/
def terminalSelectorPackedWidth (p : TerminalSelectorParameters) (raw : RawSelector) : ℕ :=
  let node := selectorFromRaw p.1 raw
  let L := p.2.2.1
  let ell := p.2.2.2
  terminalSelectorGuessWidth node +
    (terminalSelectorMaskWidth node ell + selectorKeyColumnCount L node.digitBase node.triples * ell)

theorem terminalSelectorPackedWidth_polyTime :
    ComputableInPolyTime (fun p : TerminalSelectorParameters × RawSelector => terminalSelectorPackedWidth p.1 p.2)
      (encProd terminalSelectorParametersEncoding rawSelectorEncoding) encUnary := by
  let param := fst terminalSelectorParametersEncoding rawSelectorEncoding
  let raw := snd terminalSelectorParametersEncoding rawSelectorEncoding
  have ⟨g, m, cap, _⟩ := computable_selectorFromRaw_fields param.fst' raw
  have e := (unary_clog_const 4).comp (unary_add' cap (const 1))
  have D := unary_pow_clog_const (unary_add' cap (const 1)) 2 4
  have L := param.snd'.snd'.fst'
  have ell := param.snd'.snd'.snd'
  have triples := unary_mul' g m
  have guesses := unary_mul' (unary_mul' triples (const 2)) e
  have masks := unary_mul' (unary_mul' triples (const 3)) ell
  have out := unary_mul' (unary_mul' (unary_mul' (const 2) L) triples) (unary_mul' D D)
  exact (unary_add' guesses (unary_add' masks (unary_mul' out ell))).of_enc_eq fun p => by
    simp only [terminalSelectorPackedWidth, selectorKeyColumnCount, pow_two]
    rfl

/-- The output count is the length of the selector's contribution to the live quadratic input. -/
def terminalSelectorRawOutputCount (p : TerminalSelectorParameters) (raw : RawSelector) : ℕ :=
  let n := selectorFromRaw p.1 raw
  selectorKeyColumnCount p.2.2.1 n.digitBase n.triples

theorem terminalSelectorRawOutputCount_polyTime :
    ComputableInPolyTime (fun p : TerminalSelectorParameters × RawSelector =>
      terminalSelectorRawOutputCount p.1 p.2) (encProd terminalSelectorParametersEncoding rawSelectorEncoding) encUnary := by
  let param := fst terminalSelectorParametersEncoding rawSelectorEncoding
  let raw := snd terminalSelectorParametersEncoding rawSelectorEncoding
  have ⟨g, m, cap, _⟩ := computable_selectorFromRaw_fields param.fst' raw
  have D := unary_pow_clog_const (unary_add' cap (const 1)) 2 4
  have L := param.snd'.snd'.fst'
  exact (unary_mul' (unary_mul' (unary_mul' (const 2) L) (unary_mul' g m))
    (unary_mul' D D)).of_enc_eq fun p => by
      simp only [terminalSelectorRawOutputCount, selectorKeyColumnCount, pow_two]
      rfl

variable {F : def_pairing} {κ ell : ℕ}

theorem terminalSelectorPackedWidth_eq (side v : ℕ) (node : SelectionInstructions)
    (cap : node.matchingCap ≤ side) (count : node.omissions.size = node.triples) (active : 0 < node.triples) :
    terminalSelectorPackedWidth (side, v, SelectorPayloadLength F κ, ell) node.raw =
      (terminalSelectorCodec F κ ell node).width := by
  unfold terminalSelectorPackedWidth
  rw [selectorFromRaw_eq _ _ cap count active, terminalSelectorCodec_width]
  rfl

theorem terminalSelectorRawOutputCount_eq (side v : ℕ) (node : SelectionInstructions)
    (cap : node.matchingCap ≤ side) (count : node.omissions.size = node.triples) (active : 0 < node.triples) :
    terminalSelectorRawOutputCount (side, v, SelectorPayloadLength F κ, ell) node.raw =
      (node.outputOrder F κ).length := by
  unfold terminalSelectorRawOutputCount
  rw [selectorFromRaw_eq _ _ cap count active, (node.order_lengths F κ).2.2]
  rfl

set_option maxHeartbeats 900000 in
/-- Numeric unranking agrees with the native output coordinate, including the two digit guesses. -/
theorem terminalSelectorJob_at (side v start : ℕ) (node : SelectionInstructions)
    (cap : node.matchingCap ≤ side) (count : node.omissions.size = node.triples) (active : 0 < node.triples)
    (slot : SelectorPlacedSlot F κ node) :
    let j := (terminalPlacedOrdinal F κ node slot).val
    let pair := node.omissionOrdinal slot.1
    terminalSelectorJob ((side, v, SelectorPayloadLength F κ, ell), node.raw, start, j) =
      [min v (node.position slot.1.1 slot.1.2), slot.2.2.1.val, slot.2.2.2.val,
        slot.2.1.1.val, slot.2.1.2.val, node.digitWidth,
        start + node.digitWidth * (pair * 2), start + (terminalSelectorGuessWidth node + pair * 3 * ell),
        start + (terminalSelectorGuessWidth node + (terminalSelectorMaskWidth node ell + j * ell))] := by
  obtain ⟨pair, guess, bit, entry⟩ := slot
  intro j q
  let D := node.digitBase
  let L := SelectorPayloadLength F κ
  let g := guess.2.val + D * guess.1.val
  let stack := g + (D * D) * q
  have hL : 0 < L := Nat.zero_lt_of_lt bit.isLt
  have hD : 0 < D := Nat.zero_lt_of_lt guess.1.isLt
  have hg : g < D * D := (finProdFinEquiv guess).isLt
  have rank : j = entry.val + 2 * (bit.val + L * stack) := by
    unfold j
    rw [terminalPlacedOrdinal_val, SelectionInstructions.outputColumn]
    rw [Nat.add_assoc node.columnStart, Nat.add_sub_cancel_left]
    dsimp only [stack, q, g, L, D, SelectionInstructions.omissionOrdinal]
    ring
  have hj : j / 2 = bit.val + L * stack := by
    rw [rank, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt entry.isLt, Nat.zero_add]
  have hStack : j / (L * 2) = stack := by
    rw [Nat.mul_comm L, ← Nat.div_div_eq_div_mul, hj, Nat.add_mul_div_left _ _ hL,
      Nat.div_eq_of_lt bit.isLt, Nat.zero_add]
  have hPair : j / (L * 2) / (D * D) = q := by
    rw [hStack]
    dsimp only [stack]
    rw [Nat.add_mul_div_left _ _ (Nat.mul_pos hD hD), Nat.div_eq_of_lt hg, Nat.zero_add]
  have hGuess : j / (L * 2) % (D * D) = g := by
    rw [hStack]
    dsimp only [stack]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
  have hEntry : j % 2 = entry.val := by
    rw [rank, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt entry.isLt]
  have hBit : j / 2 % L = bit.val := by
    rw [hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bit.isLt]
  have hHigh : g / D = guess.1.val := by
    dsimp only [g]
    rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt guess.2.isLt, Nat.zero_add]
  have hLow : g % D = guess.2.val := by
    dsimp only [g]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt guess.2.isLt]
  unfold terminalSelectorJob
  dsimp only
  rw [selectorFromRaw_eq _ _ cap count active]
  unfold selectorJob
  dsimp only
  rw [hPair, hGuess, hEntry, hBit, hHigh, hLow]
  simp only [SelectionInstructions.raw, q, SelectionInstructions.omissionOrdinal, SelectionInstructions.position,
    List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- Level jobs preserve public selector order and start at a given bit of the fair tape. -/
def terminalSelectorLevelJobs (p : TerminalSelectorParameters) (nodes : List RawSelector) (start : ℕ) :
    List TerminalSelectorJob :=
  (List.range nodes.length).flatMap fun i =>
    let raw := nodes.getD i ([], [])
    let base := start + (((nodes.take i).map (terminalSelectorPackedWidth p)).sum)
    (List.range (terminalSelectorRawOutputCount p raw)).map fun j => terminalSelectorJob (p, raw, base, j)

abbrev TerminalSelectorLevelInput := TerminalSelectorParameters × List RawSelector × ℕ
abbrev terminalSelectorLevelInputEncoding :=
  encProd terminalSelectorParametersEncoding (encProd (encList rawSelectorEncoding) encUnary)

theorem terminalSelectorLevelJobs_polyTime :
    ComputableInPolyTime (fun p : TerminalSelectorLevelInput => terminalSelectorLevelJobs p.1 p.2.1 p.2.2)
      terminalSelectorLevelInputEncoding (encList terminalSelectorJobEncoding) := by
  let env := terminalSelectorLevelInputEncoding
  let hIn := ComputableInPolyTime.id' (encIn := env)
  let nodes := hIn.snd'.fst'
  have indices := range.comp ((length_list rawSelectorEncoding).comp nodes)
  refine flatMapWithInput indices ?_
  let param := fst env encUnary
  let i := snd env encUnary
  let list := param.snd'.fst'
  have raw := listGetDWithInput list i ([], [])
  have count := terminalSelectorRawOutputCount_polyTime.comp (param.fst'.prod raw)
  have before := listTakeWithInput list i
  have widths := mapWith terminalSelectorPackedWidth_polyTime param.fst' before
  have base := unary_add' param.snd'.snd' (unary_sum.comp widths)
  refine mapWithInput (range.comp count) ?_
  let env' := encProd env encUnary
  let beforeJob := fst env' encUnary
  let j := snd env' encUnary
  exact terminalSelectorJob_polyTime.comp (beforeJob.fst'.fst'.prod
    ((raw.comp beforeJob).prod ((base.comp beforeJob).prod j)))

theorem terminalSelectorLevelJobs_cons (p : TerminalSelectorParameters) (node : RawSelector)
    (nodes : List RawSelector) (start : ℕ) :
    terminalSelectorLevelJobs p (node :: nodes) start =
      ((List.range (terminalSelectorRawOutputCount p node)).map (fun j => terminalSelectorJob (p, node, start, j))) ++
        terminalSelectorLevelJobs p nodes (start + terminalSelectorPackedWidth p node) := by
  unfold terminalSelectorLevelJobs
  rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
  apply congrArg (_ ++ ·)
  apply congrArg (fun f => (List.range nodes.length).flatMap f)
  funext i
  simp only [List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]

end Obfuscation.FE1

end
