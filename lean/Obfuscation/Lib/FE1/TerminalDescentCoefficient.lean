module

public import Obfuscation.Lib.FE1.TerminalCellLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
Outside Lean: cslib-frontier's polynomial-time integer arithmetic
(`intBin_sum`, `intBin_sub'`), list mapping, option elimination and equality
tests; Lean's list and option equations.
Checks the signed recurrence computing an entry of the frozen descent
coefficient matrix from the live forest's member and cell tables.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalCoeffAuxInput := TerminalCellInput × TerminalKey × TerminalKey
abbrev TerminalCoeffAuxInputEncoding := encProd TerminalCellInputEncoding
  (encProd TerminalKeyEncoding TerminalKeyEncoding)

def terminalSubMember (p : TerminalMemberInput) : Option TerminalMember :=
  terminalFindMember p.1 (terminalRawChildAddress p.2.1.1 [0])

theorem terminalSubMember_polyTime :
    ComputableInPolyTime terminalSubMember TerminalMemberInputEncoding (encSilentOption TerminalMemberEncoding) := by
  let h := ComputableInPolyTime.id' (encIn := TerminalMemberInputEncoding)
  exact terminalFindMember_polyTime.comp (h.fst'.prod
    (terminalRawChildAddress_polyTime.comp (h.snd'.fst'.fst'.prod (ComputableInPolyTime.const [0]))))

/-- Follow the local expansion and subtract each recursively computed child entry. -/
def terminalCoefficientAux (k : ℕ) : ℕ → TerminalCoeffAuxInput → ℤ
  | 0, _ => 0
  | fuel + 1, p =>
    (terminalLookupExpansion k p.1).elim 0 fun e =>
      let child := terminalSubMember p.1.1
      let localTerm : ℤ := if p.2.1 = e.1 ∧ p.2.2 = e.2.1 then 1 else 0
      localTerm - (e.2.2.map (fun code => child.elim 0 fun node =>
        terminalCoefficientAux k fuel (((p.1.1.1, node), code), p.2))).sum

set_option maxHeartbeats 1000000 in
theorem terminalCoefficientAux_polyTime (k fuel : ℕ) :
    ComputableInPolyTime (terminalCoefficientAux k fuel) TerminalCoeffAuxInputEncoding encIntBin := by
  induction fuel with
  | zero => exact ComputableInPolyTime.const 0
  | succ fuel ih =>
    let input := TerminalCoeffAuxInputEncoding
    let ctx := encProd input TileExpansionCodeEncoding
    let hIn := ComputableInPolyTime.id' (encIn := input)
    let p := ComputableInPolyTime.fst input TileExpansionCodeEncoding
    let e := ComputableInPolyTime.snd input TileExpansionCodeEncoding
    have hExpand := (terminalLookupExpansion_polyTime k).comp hIn.fst'
    have hLeft := ComputableInPolyTime.decide_eq' p.snd'.fst' e.fst'
    have hRight := ComputableInPolyTime.decide_eq' p.snd'.snd' e.snd'.fst'
    have hLocal := (ComputableInPolyTime.decide_and hLeft hRight).ite'
      (ComputableInPolyTime.const (encOut := encIntBin) 1)
      (ComputableInPolyTime.const (encOut := encIntBin) 0)
    let pe := ComputableInPolyTime.fst ctx TileCellCodeEncoding
    let pc := ComputableInPolyTime.fst (encProd ctx TileCellCodeEncoding) TerminalMemberEncoding
    let node := ComputableInPolyTime.snd (encProd ctx TileCellCodeEncoding) TerminalMemberEncoding
    have hChild := terminalSubMember_polyTime.comp pe.fst'.fst'.fst'
    have hRec := ih.comp ((pc.fst'.fst'.fst'.fst'.fst'.prod node).prod pc.snd' |>.prod pc.fst'.fst'.snd')
    have hTerm := ComputableInPolyTime.optionElimWithInput
      (body := fun (p : (TerminalCoeffAuxInput × TileExpansionCode) × TileCellCode) child =>
        terminalCoefficientAux k fuel (((p.1.1.1.1.1, child), p.2), p.1.1.2))
      hChild (ComputableInPolyTime.const 0) hRec
    have hTerms := ComputableInPolyTime.mapWithInput
      (f := fun (p : TerminalCoeffAuxInput × TileExpansionCode) code =>
        (terminalSubMember p.1.1.1).elim 0 fun node =>
          terminalCoefficientAux k fuel (((p.1.1.1.1, node), code), p.1.2))
      e.snd'.snd' hTerm
    have hEval := ComputableInPolyTime.intBin_sub' hLocal (ComputableInPolyTime.intBin_sum.comp hTerms)
    let eval (p : TerminalCoeffAuxInput) (e : TileExpansionCode) : ℤ :=
      (if decide (p.2.1 = e.1 ∧ p.2.2 = e.2.1) then 1 else 0) -
        (e.2.2.map fun code => (terminalSubMember p.1.1).elim 0 fun node =>
          terminalCoefficientAux k fuel (((p.1.1.1, node), code), p.2)).sum
    refine (ComputableInPolyTime.optionElimWithInput (body := eval) hExpand (ComputableInPolyTime.const 0)
      hEval).of_enc_eq fun _ => ?_
    simp only [terminalCoefficientAux, eval, decide_eq_true_eq, Function.comp_apply]

theorem terminalSubMember_eq {k M m roots n : ℕ} (s : Schedule k) (a : Fin roots → Addresses k M m)
    (shapes : List (ForestNodeShape k M roots n)) (t : ℕ)
    (i : Fin (descentLevelLayout s shapes t).count) :
    let L := descentLevelLayout s shapes t
    let nodes := descentLevelShapes shapes t
    terminalSubMember (terminalLevelInput s a shapes t, terminalRawNode (nodes.get i), i.val) =
      (L.subtraction i).map (fun j => (terminalRawNode (nodes.get j), j.val)) := by
  let nodes := descentLevelShapes shapes t
  have hRaw := terminalRawChildAddress_eq (nodes.get i).address (.subtraction : Descent n)
  change terminalFindMember (terminalLevelInput s a shapes t)
    (terminalRawChildAddress (terminalRawAddress (nodes.get i).address) [0]) = _
  rw [show [0] = terminalEdgeCode (.subtraction : Descent n) from rfl, hRaw,
    terminalFindMember_eq]
  rfl

set_option maxHeartbeats 900000 in
theorem terminalCoefficientAux_at {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (shapes : List (ForestNodeShape k M roots n)) (t : ℕ)
    (well : (descentLevelLayout s shapes t).WellShaped s)
    (closed : (descentLevelLayout s shapes t).PublicClosed s (descentLevelAddresses s a shapes t))
    (fuel : ℕ) :
    let L := descentLevelLayout s shapes t
    let maps := descentLevelAddresses s a shapes t
    ∀ (i : Fin L.count) (c : (L.shape i).Cell (L.width i))
      (left : Fin (L.firstCount m)) (right : Fin (L.secondCount s maps)),
    terminalCoefficientAux k fuel
        (((terminalLevelInput s a shapes t, terminalRawNode ((descentLevelShapes shapes t).get i), i.val), c.code),
          ((L.firstRecipes m).get left).1, ((L.secondRecipes s maps).get right).1) =
      descentCellCoefficient s maps fuel ⟨i, c⟩ left right := by
  let L := descentLevelLayout s shapes t
  let maps := descentLevelAddresses s a shapes t
  dsimp only
  intro i c left right
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨e, hE, hRaw, hChildren⟩ := terminalLookupExpansion_at s a shapes t well closed i c
    rw [terminalCoefficientAux, hRaw, descentCellCoefficient, hE]
    simp only [Option.elim_some, List.map_map]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro w hw
    have hSub := hChildren w hw
    rw [terminalSubMember_eq, hSub]
    cases w with
    | mk member cell => exact ih member cell

end Obfuscation.FE1

end
