module

public import Obfuscation.Lib.FE1.TerminalCellExpansion
import Obfuscation.Lib.FE1.DescentLayoutLaw
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's polynomial-time list lookup and search,
unary arithmetic, and option elimination; Lean's mapped list search
and finite index equations.
Checks the exact member and cell lookup in the live terminal forest and
supplies the local signed expansion from the frozen layout.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalRawAddress := ℕ × List (List ℕ)
abbrev TerminalRawAddressEncoding := encProd encUnary (encList (encList encUnary))

def terminalRawAddress {roots pBits : ℕ} (addr : ForestAddress roots pBits) : TerminalRawAddress :=
  (addr.root.val, addr.path.map terminalEdgeCode)

theorem terminalRawAddress_injective {roots pBits : ℕ} :
    Function.Injective (@terminalRawAddress roots pBits) := by
  have hEdge : Function.Injective (@terminalEdgeCode pBits) := by
    intro e e' h
    cases e <;> cases e' <;> simp_all [terminalEdgeCode, Fin.val_inj]
  intro a b h
  have hRoot : a.root = b.root := Fin.ext (congrArg Prod.fst h)
  have hPath : a.path = b.path := (List.map_injective_iff.mpr hEdge) (congrArg Prod.snd h)
  cases a
  cases b
  congr

/-- The raw address is extended using the frozen child-edge code. -/
def terminalRawChildAddress (addr : TerminalRawAddress) (edge : List ℕ) : TerminalRawAddress :=
  (addr.1, addr.2 ++ [edge])

theorem terminalRawChildAddress_eq {roots pBits : ℕ} (addr : ForestAddress roots pBits)
    (edge : Descent pBits) :
    terminalRawChildAddress (terminalRawAddress addr) (terminalEdgeCode edge) =
      terminalRawAddress (addr.child edge) := by
  simp [terminalRawChildAddress, terminalRawAddress, ForestAddress.child]

theorem terminalRawChildAddress_polyTime :
    ComputableInPolyTime (fun p : TerminalRawAddress × List ℕ => terminalRawChildAddress p.1 p.2)
      (encProd TerminalRawAddressEncoding (encList encUnary)) TerminalRawAddressEncoding := by
  let h := ComputableInPolyTime.id' (encIn := encProd TerminalRawAddressEncoding (encList encUnary))
  exact h.fst'.fst'.prod (ComputableInPolyTime.listAppend' h.fst'.snd'
    (ComputableInPolyTime.cons' h.snd' (ComputableInPolyTime.const [])))

def terminalFindMember (p : TerminalLevelInput) (addr : TerminalRawAddress) : Option TerminalMember :=
  (terminalLevelMembers p).find? (fun member => member.1.1 == addr)

theorem terminalFindMember_polyTime :
    ComputableInPolyTime (fun p : TerminalLevelInput × TerminalRawAddress => terminalFindMember p.1 p.2)
      (encProd TerminalLevelInputEncoding TerminalRawAddressEncoding) (encSilentOption TerminalMemberEncoding) := by
  let input := encProd TerminalLevelInputEncoding TerminalRawAddressEncoding
  let h := ComputableInPolyTime.id' (encIn := input)
  let p := ComputableInPolyTime.fst input TerminalMemberEncoding
  let member := ComputableInPolyTime.snd input TerminalMemberEncoding
  have hEqual := ComputableInPolyTime.decide_eq' member.fst'.fst' p.snd'
  exact ComputableInPolyTime.findWithInput (terminalLevelMembers_polyTime.comp h.fst')
    (hEqual.of_enc_eq fun _ => by simp only [Bool.beq_eq_decide_eq])

theorem terminalFindMember_eq {k M m roots n : ℕ} (s : Schedule k) (a : Fin roots → Addresses k M m)
    (shapes : List (ForestNodeShape k M roots n)) (t : ℕ) (addr : ForestAddress roots n) :
    let nodes := descentLevelShapes shapes t
    terminalFindMember (terminalLevelInput s a shapes t) (terminalRawAddress addr) =
      ((List.finRange nodes.length).find? (fun i => decide ((nodes.get i).address = addr))).map
        (fun i => (terminalRawNode (nodes.get i), i.val)) := by
  unfold terminalFindMember terminalLevelMembers terminalLevelInput
  rw [terminalFilterLevel_eq, List.find?_map]
  congr 2
  funext i
  change ((terminalRawAddress ((descentLevelShapes shapes t).get i).address) == terminalRawAddress addr) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, terminalRawAddress_injective.eq_iff, decide_eq_true_eq]

abbrev TerminalCellInput := TerminalMemberInput × TileCellCode

abbrev TerminalCellInputEncoding := encProd TerminalMemberInputEncoding TileCellCodeEncoding

/-- Locate the requested cell before reading its local signed expansion. -/
def terminalLookupExpansion (k : ℕ) (p : TerminalCellInput) : Option TileExpansionCode :=
  let data := terminalLiveSecondKeyInput p.1
  let round := data.1.2.1
  let next := if round + 1 < k then (p.1.1.2.1.1.getD (round + 1) (0, 0)).1 else 0
  let B := data.1.2.2.2.1
  let r := data.1.2.2.2.2
  ((rawRoundCells B data.2).find? (fun c => rawCellCode c == p.2)).map fun cell =>
    terminalLocalCode ((decide (round + 1 < k), data.1.1), B, next, r, data.2, cell)

set_option maxHeartbeats 1000000 in
theorem terminalLookupExpansion_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalLookupExpansion k) TerminalCellInputEncoding
      (encSilentOption TileExpansionCodeEncoding) := by
  let h := ComputableInPolyTime.id' (encIn := TerminalCellInputEncoding)
  have data := terminalLiveSecondKeyInput_polyTime.comp h.fst'
  let round := data.fst'.snd'.fst'
  have following := ComputableInPolyTime.unary_add' round (ComputableInPolyTime.const 1)
  have active := ComputableInPolyTime.unary_lt' following (ComputableInPolyTime.const k)
  have params := ComputableInPolyTime.listGetDWithInput h.fst'.fst'.snd'.fst'.fst' following (0, 0)
  have next := active.ite' params.fst' (ComputableInPolyTime.const 0 (encOut := encUnary))
  let B := data.fst'.snd'.snd'.snd'.fst'
  let r := data.fst'.snd'.snd'.snd'.snd'
  have cells := rawRoundCells_polyTime.comp (B.prod data.snd')
  let env := ComputableInPolyTime.fst TerminalCellInputEncoding PublicCellDatumEncoding
  let cell := ComputableInPolyTime.snd TerminalCellInputEncoding PublicCellDatumEncoding
  have code : ComputableInPolyTime rawCellCode PublicCellDatumEncoding TileCellCodeEncoding := by
    let input := ComputableInPolyTime.id' (encIn := PublicCellDatumEncoding)
    exact ComputableInPolyTime.cons' input.fst'.fst'
      (ComputableInPolyTime.cons' input.fst'.snd' (ComputableInPolyTime.cons' input.snd'.snd'.fst'.fst'
        (ComputableInPolyTime.cons' input.snd'.snd'.snd' (ComputableInPolyTime.const []))))
  have equal := ComputableInPolyTime.decide_eq' (code.comp cell) env.snd'
  have found := ComputableInPolyTime.findWithInput
    (test := fun p c => rawCellCode c == p.2) cells
    (equal.of_enc_eq fun _ => by simp only [Bool.beq_eq_decide_eq, Function.comp_apply])
  have hLocal := terminalLocalCode_polyTime.comp
    (((active.prod data.fst'.fst').comp env).prod ((B.comp env).prod ((next.comp env).prod
      ((r.comp env).prod ((data.snd'.comp env).prod cell)))))
  let output (p : TerminalCellInput) (c : PublicCellDatum) :=
    let d := terminalLiveSecondKeyInput p.1
    let test := decide (d.1.2.1 + 1 < k)
    terminalLocalCode ((test, d.1.1), d.1.2.2.2.1,
      if test then (p.1.1.2.1.1.getD (d.1.2.1 + 1) (0, 0)).1 else 0,
      d.1.2.2.2.2, d.2, c)
  refine (ComputableInPolyTime.optionMapWithInput (f := output) found hLocal).of_enc_eq fun p => ?_
  simp only [terminalLookupExpansion, Function.comp_apply, output, decide_eq_true_eq]

private theorem terminalNextWidth_eq {k M : ℕ} (s : Schedule k) (round : Fin k) :
    (if round.val + 1 < k then
      ((terminalRecipeRoundTable (M := M) s).getD (round.val + 1) (0, 0)).1 else 0) =
      if h : round.val + 1 < k then s.B M (RealisationLayout.asStep round h).next else 0 := by
  split
  · rename_i active
    let next := (RealisationLayout.asStep round active).next
    exact congrArg Prod.fst (List.getD_ofFn _ next _)
  · rfl

theorem terminalLookupExpansion_at {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (shapes : List (ForestNodeShape k M roots n)) (t : ℕ)
    (well : (descentLevelLayout s shapes t).WellShaped s)
    (closed : (descentLevelLayout s shapes t).PublicClosed s (descentLevelAddresses s a shapes t))
    (i : Fin (descentLevelLayout s shapes t).count)
    (cell : ((descentLevelLayout s shapes t).shape i).Cell ((descentLevelLayout s shapes t).width i)) :
    let L := descentLevelLayout s shapes t
    let maps := descentLevelAddresses s a shapes t
    let member := (terminalRawNode ((descentLevelShapes shapes t).get i), i.val)
    ∃ e : L.Expansion, L.localExpansion s (maps i) i cell = some e ∧
      terminalLookupExpansion k ((terminalLevelInput s a shapes t, member), cell.code) =
        some (e.first, e.second, e.subtractions.map (fun ch => ch.2.code)) ∧
      ∀ w ∈ e.subtractions, L.subtraction i = some w.1 := by
  dsimp only
  let L := descentLevelLayout s shapes t
  let maps := descentLevelAddresses s a shapes t
  obtain ⟨e, hExpand, hRaw, hNext⟩ := terminalLocalCode_eq s maps well closed i cell
  refine ⟨e, hExpand, ?_, hNext⟩
  have hData := terminalLiveSecondKeyInput_eq s a shapes t i
  rw [terminalLookupExpansion, hData]
  dsimp only [terminalSecondKeyInput]
  rw [rawRoundCells_eq, List.find?_map]
  have hCell : ((L.shape i).cells (L.width i)).find?
      (fun d => rawCellCode (publicCellDatum (L.shape i) (maps i (L.round i)) d) == cell.code) = some cell := by
    apply list_find_unique _ _ _ (Shape.mem_cells _ _)
    intro d
    change (d.code == cell.code) = true ↔ _
    rw [beq_iff_eq]
    exact ⟨fun h => shapeCell_code_injective _ h, fun h => congrArg Shape.Cell.code h⟩
  simp only [Function.comp_def]
  rw [hCell, Option.map_some, Option.map_some]
  apply congrArg some
  exact (congrArg (fun next => terminalLocalCode ((decide ((L.round i).val + 1 < k), i.val),
    L.width i, next, if h : (L.round i).val + 1 < k then s.r M (RealisationLayout.asStep (L.round i) h) else 0,
    publicHistories (L.shape i) (maps i (L.round i)),
    publicCellDatum (L.shape i) (maps i (L.round i)) cell))
    (terminalNextWidth_eq (M := M) s (L.round i))).trans hRaw

/-- A missing native cell is also absent in the raw member's search. -/
theorem terminalLookupExpansion_none {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (shapes : List (ForestNodeShape k M roots n)) (t : ℕ)
    (i : Fin (descentLevelLayout s shapes t).count) (code : TileCellCode)
    (absent : (((descentLevelLayout s shapes t).shape i).cells
      ((descentLevelLayout s shapes t).width i)).find? (fun c => c.code == code) = none) :
    terminalLookupExpansion k
      ((terminalLevelInput s a shapes t, terminalRawNode ((descentLevelShapes shapes t).get i), i.val), code) =
      none := by
  rw [terminalLookupExpansion, terminalLiveSecondKeyInput_eq s a shapes t i]
  dsimp only [terminalSecondKeyInput]
  rw [rawRoundCells_eq, List.find?_map]
  change Option.map _ (Option.map _ (((descentLevelLayout s shapes t).shape i).cells
    ((descentLevelLayout s shapes t).width i) |>.find? (fun c => c.code == code))) = none
  rw [absent]
  rfl

end Obfuscation.FE1

end
