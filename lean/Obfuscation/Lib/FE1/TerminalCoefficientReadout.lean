module

public import Obfuscation.Lib.FE1.TerminalDescentCoefficient
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

/-!
Outside Lean: cslib-frontier's polynomial-time option elimination and
unary list lookup; Lean's list-search and option equations.
Checks a live descent coefficient lookup at the native matrix indices,
including the zero extension when the address, cell or basis entry is absent.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalCoeffKeyInput := TerminalLevelInput × TerminalRawAddress × TileCellCode × TerminalKey × TerminalKey
abbrev TerminalCoeffKeyInputEncoding := encProd TerminalLevelInputEncoding
  (encProd TerminalRawAddressEncoding (encProd TileCellCodeEncoding (encProd TerminalKeyEncoding TerminalKeyEncoding)))

def terminalLevelCoefficientKeyed (k : ℕ) (p : TerminalCoeffKeyInput) : ℤ :=
  (terminalFindMember p.1 p.2.1).elim 0 fun member =>
    terminalCoefficientAux k k (((p.1, member), p.2.2.1), p.2.2.2)

theorem terminalLevelCoefficientKeyed_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalLevelCoefficientKeyed k) TerminalCoeffKeyInputEncoding encIntBin := by
  let input := TerminalCoeffKeyInputEncoding
  let hIn := ComputableInPolyTime.id' (encIn := input)
  let p := ComputableInPolyTime.fst input TerminalMemberEncoding
  let node := ComputableInPolyTime.snd input TerminalMemberEncoding
  have hFind := terminalFindMember_polyTime.comp (hIn.fst'.prod hIn.snd'.fst')
  have hRec := (terminalCoefficientAux_polyTime k k).comp
    (((p.fst'.prod node).prod p.snd'.snd'.fst').prod p.snd'.snd'.snd')
  exact ComputableInPolyTime.optionElimWithInput
    (body := fun (p : TerminalCoeffKeyInput) member =>
      terminalCoefficientAux k k (((p.1, member), p.2.2.1), p.2.2.2))
    hFind (ComputableInPolyTime.const 0) hRec

set_option maxHeartbeats 900000 in
theorem terminalLevelCoefficientKeyed_eq {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (shapes : List (ForestNodeShape k M roots n)) (t : ℕ)
    (well : (descentLevelLayout s shapes t).WellShaped s)
    (closed : (descentLevelLayout s shapes t).PublicClosed s (descentLevelAddresses s a shapes t))
    (addr : ForestAddress roots n) (code : TileCellCode) :
    let L := descentLevelLayout s shapes t
    let maps := descentLevelAddresses s a shapes t
    ∀ (x : Fin (L.firstCount m)) (y : Fin (L.secondCount s maps)),
      terminalLevelCoefficientKeyed k (terminalLevelInput s a shapes t, terminalRawAddress addr, code,
        ((L.firstRecipes m).get x).1, ((L.secondRecipes s maps).get y).1) =
        descentLevelCoefficient s a shapes t addr code x y := by
  let L := descentLevelLayout s shapes t
  let maps := descentLevelAddresses s a shapes t
  let member := (List.finRange L.count).find? (fun i =>
    decide (((descentLevelShapes shapes t).get i).address = addr))
  dsimp only
  intro x y
  rw [terminalLevelCoefficientKeyed, terminalFindMember_eq, descentLevelCoefficient, descentLevelCoefficient?]
  change ((member.map _).elim 0 _) =
    ((member.bind fun i => (((L.shape i).cells (L.width i)).find? fun c => c.code == code).bind
      (fun c => some (descentCellCoefficient s maps k ⟨i, c⟩))).getD 0) x y
  cases h : member with
  | none => rfl
  | some i =>
    let cells := (L.shape i).cells (L.width i)
    cases hCell : cells.find? (fun c => c.code == code) with
    | none =>
      have hRaw := terminalLookupExpansion_none s a shapes t i code hCell
      simp only [Option.map_some, Option.elim_some, Option.bind_some]
      change terminalCoefficientAux k k _ = (((cells.find? fun c => c.code == code).bind
        (fun c => some (descentCellCoefficient s maps k ⟨i, c⟩))).getD 0) x y
      rw [hCell]
      cases k with
      | zero => rfl
      | succ fuel => simp only [terminalCoefficientAux, hRaw, Option.elim_none]; rfl
    | some cell =>
      have hTest := List.find?_some hCell
      have hCode : cell.code = code := beq_iff_eq.mp hTest
      simp only [Option.map_some, Option.elim_some, Option.bind_some]
      change terminalCoefficientAux k k _ = (((cells.find? fun c => c.code == code).bind
        (fun c => some (descentCellCoefficient s maps k ⟨i, c⟩))).getD 0) x y
      rw [hCell, Option.bind_some]
      change terminalCoefficientAux k k _ = descentCellCoefficient s maps k ⟨i, cell⟩ x y
      rw [← hCode]
      exact terminalCoefficientAux_at s a shapes t well closed k i cell x y

abbrev TerminalCoeffInput := TerminalLevelInput × TerminalRawAddress × TileCellCode × ℕ × ℕ
abbrev TerminalCoeffInputEncoding := encProd TerminalLevelInputEncoding
  (encProd TerminalRawAddressEncoding (encProd TileCellCodeEncoding (encProd encUnary encUnary)))

/-- The native coefficient entry is zero outside either basis list. -/
def terminalLevelCoefficient (k : ℕ) (p : TerminalCoeffInput) : ℤ :=
  ((terminalLevelFirstKeys p.1)[p.2.2.2.1]?).elim 0 fun left =>
    ((terminalLevelSecondKeys k p.1)[p.2.2.2.2]?).elim 0 fun right =>
      terminalLevelCoefficientKeyed k (p.1, p.2.1, p.2.2.1, left, right)

set_option maxHeartbeats 1000000 in
theorem terminalLevelCoefficient_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalLevelCoefficient k) TerminalCoeffInputEncoding encIntBin := by
  let input := TerminalCoeffInputEncoding
  let p := ComputableInPolyTime.id' (encIn := input)
  let leftEnv := encProd input TerminalKeyEncoding
  let leftInput := ComputableInPolyTime.fst input TerminalKeyEncoding
  let rightInput := ComputableInPolyTime.fst leftEnv TerminalKeyEncoding
  let right := ComputableInPolyTime.snd leftEnv TerminalKeyEncoding
  have hLeft := ComputableInPolyTime.getElem? (encA := TerminalKeyEncoding) (terminalLevelFirstKeys_polyTime.comp p.fst') p.snd'.snd'.snd'.fst'
  have hRight := ComputableInPolyTime.getElem? (encA := TerminalKeyEncoding)
    ((terminalLevelSecondKeys_polyTime k).comp leftInput.fst') leftInput.snd'.snd'.snd'.snd'
  let data := rightInput.fst'
  let hFields := data.fst'.prod
    (data.snd'.fst'.prod (data.snd'.snd'.fst'.prod (rightInput.snd'.prod right)))
  have hEval := (terminalLevelCoefficientKeyed_polyTime k).comp hFields
  have hWithLeft := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : TerminalCoeffInput × TerminalKey) right =>
      terminalLevelCoefficientKeyed k (p.1.1, p.1.2.1, p.1.2.2.1, p.2, right))
    hRight (ComputableInPolyTime.const 0) hEval
  exact ComputableInPolyTime.optionElimWithInput
    (body := fun (p : TerminalCoeffInput) left =>
      ((terminalLevelSecondKeys k p.1)[p.2.2.2.2]?).elim 0 fun right =>
        terminalLevelCoefficientKeyed k (p.1, p.2.1, p.2.2.1, left, right))
    hLeft (ComputableInPolyTime.const 0) hWithLeft

set_option maxHeartbeats 800000 in
theorem terminalLevelCoefficient_eq {k M m roots n u v : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (shapes : List (ForestNodeShape k M roots n)) (t : ℕ)
    (well : (descentLevelLayout s shapes t).WellShaped s)
    (closed : (descentLevelLayout s shapes t).PublicClosed s (descentLevelAddresses s a shapes t))
    (addr : ForestAddress roots n) (code : TileCellCode) (i : Fin u) (j : Fin v) :
    terminalLevelCoefficient k (terminalLevelInput s a shapes t, terminalRawAddress addr, code, i.val, j.val) =
      selectorExtendCoefficient (descentLevelCoefficient s a shapes t addr code) i j := by
  let L := descentLevelLayout s shapes t
  let maps := descentLevelAddresses s a shapes t
  unfold terminalLevelCoefficient selectorExtendCoefficient
  dsimp only
  rw [terminalLevelFirstKeys_eq, terminalLevelSecondKeys_eq]
  by_cases hi : i.val < L.firstCount m
  · have hi' : i.val < ((L.firstRecipes m).map Prod.fst).length := by
      rw [List.length_map]
      exact hi
    rw [List.getElem?_eq_getElem hi', List.getElem_map, Option.elim_some]
    by_cases hj : j.val < L.secondCount s maps
    · have hj' : j.val < ((L.secondRecipes s maps).map Prod.fst).length := by
        rw [List.length_map]
        exact hj
      rw [List.getElem?_eq_getElem hj', List.getElem_map, Option.elim_some, dite_eq_left (And.intro hi hj)]
      exact terminalLevelCoefficientKeyed_eq s a shapes t well closed addr code ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hj' : ((L.secondRecipes s maps).map Prod.fst).length ≤ j.val := by
        rw [List.length_map]
        exact Nat.le_of_not_gt hj
      rw [List.getElem?_eq_none hj', Option.elim_none, dite_eq_right (fun h => hj h.2)]
  · have hi' : ((L.firstRecipes m).map Prod.fst).length ≤ i.val := by
      rw [List.length_map]
      exact Nat.le_of_not_gt hi
    rw [List.getElem?_eq_none hi', Option.elim_none, dite_eq_right (fun h => hi h.1)]

end Obfuscation.FE1

end
