module

public import Obfuscation.Lib.FE1.TerminalRawTable
public import Obfuscation.Lib.FE1.TerminalMonomialWeights
public import Obfuscation.Lib.FE1.TerminalSymbolicForest
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Outside Lean: cslib-frontier's polynomial-time `listGetDWithInput`,
`optionMapWithInput`, `ite'`, arithmetic, and unary-to-binary conversion.
Checks live cross and weighted state transitions, including the exact
signed literal factors and the zero factors of incomplete rows and holes.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalRawStepInput := (TerminalChildParameters × TerminalRawNode) ×
  (List ℕ × ℕ) × TerminalRootLiteralTable × TerminalRawState × List ℕ
abbrev TerminalRawStepInputEncoding := encProd (encProd TerminalChildParametersEncoding TerminalRawNodeEncoding)
  (encProd (encProd (encList encUnary) encUnary)
    (encProd TerminalRootLiteralTableEncoding (encProd TerminalRawStateEncoding (encList encUnary))))
abbrev TerminalRawStepQuery := TerminalIndexQuery TerminalRawStepInput
abbrev TerminalRawStepQueryEncoding := TerminalIndexQueryEncoding TerminalRawStepInputEncoding

def terminalRawStepHistories (p : TerminalRawStepInput) : List PublicHistory :=
  terminalRawHistories p.2.1.1 p.1.2.2.2

private theorem terminalRawStepHistories_polyTime :
    ComputableInPolyTime terminalRawStepHistories TerminalRawStepInputEncoding (encList PublicHistoryEncoding) := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawStepInputEncoding)
  exact terminalRawHistories_polyTime.comp (h.snd'.fst'.fst'.prod h.fst'.snd'.snd'.snd')

def terminalRawStepWeighted (p : TerminalRawStepInput) : Bool := decide (p.2.2.2.2.getD 0 0 = 1)

private theorem terminalRawStepWeighted_polyTime :
    ComputableInPolyTime terminalRawStepWeighted TerminalRawStepInputEncoding encBool := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawStepInputEncoding)
  exact ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.listGetDWithInput h.snd'.snd'.snd'.snd' (ComputableInPolyTime.const 0) 0)
    (ComputableInPolyTime.const 1)

def terminalRawStepSource (weighted : Bool) (p : TerminalRawStepQuery) : TerminalSourceCell :=
  let params := p.1.1.1
  terminalParentCell ((weighted, params.1), terminalRawStepHistories p.1, p.2)

private theorem terminalRawStepSource_polyTime (weighted : Bool) :
    ComputableInPolyTime (terminalRawStepSource weighted) TerminalRawStepQueryEncoding TerminalSourceCellEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawStepQueryEncoding)
  have hData := (ComputableInPolyTime.const (encOut := encBool) weighted).prod h.fst'.fst'.fst'.fst'
  exact terminalParentCell_polyTime.comp
    (hData.prod ((terminalRawStepHistories_polyTime.comp h.fst').prod h.snd'))

abbrev TerminalRawWeightInput := ℕ × List ℕ × Option ℕ
abbrev TerminalRawWeightInputEncoding := encProd encUnary
  (encProd (encList encUnary) (encSilentOption encUnary))

def terminalRawWeight (tag bitField : ℕ) (p : TerminalRawWeightInput) : TerminalRawMonomial :=
  p.2.2.map fun index => [terminalWeightPointer (tag, p.1, p.2.1.getD 1 0, index, p.2.1.getD bitField 0)]

private theorem terminalRawWeight_polyTime (tag bitField : ℕ) :
    ComputableInPolyTime (terminalRawWeight tag bitField) TerminalRawWeightInputEncoding TerminalRawMonomialEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawWeightInputEncoding)
  let hOld := ComputableInPolyTime.fst TerminalRawWeightInputEncoding encUnary
  let hIndex := ComputableInPolyTime.snd TerminalRawWeightInputEncoding encUnary
  have hField (i : ℕ) := ComputableInPolyTime.listGetDWithInput hOld.snd'.fst' (ComputableInPolyTime.const i) 0
  have hPtr := terminalWeightPointer_polyTime.comp ((ComputableInPolyTime.const tag).prod
    (hOld.fst'.prod ((hField 1).prod (hIndex.prod (hField bitField)))))
  exact ComputableInPolyTime.optionMapWithInput h.snd'.snd'
    (ComputableInPolyTime.cons' hPtr (ComputableInPolyTime.const []))

def terminalRawStepTable (weighted : Bool) (p : TerminalRawStepQuery) : TerminalRawColumn :=
  let src := terminalRawStepSource weighted p
  let col := terminalRawColumn (p.1.2.2.2.1, src.1.1, src.2.1, src.2.2.1)
  let params := p.1.1.1
  let factor := if weighted then
    let j := terminalMatchingOrdinal (params.1.2.2.2, src.1.2, src.2.2.1)
    terminalRawWeight 2 3 (p.1.2.1.2, p.1.2.2.2.2, j)
  else some []
  (col.1, factor)

private theorem terminalRawStepTable_polyTime (weighted : Bool) :
    ComputableInPolyTime (terminalRawStepTable weighted) TerminalRawStepQueryEncoding TerminalRawColumnEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawStepQueryEncoding)
  let hSrc := terminalRawStepSource_polyTime weighted
  have hCol := terminalRawColumn_polyTime.comp (h.fst'.snd'.snd'.snd'.fst'.prod
    (hSrc.fst'.fst'.prod (hSrc.snd'.fst'.prod hSrc.snd'.snd'.fst')))
  have hSlot := terminalMatchingOrdinal_polyTime.comp (h.fst'.fst'.fst'.fst'.snd'.snd'.snd'.prod
    ((ComputableInPolyTime.unary_to_binary.comp hSrc.fst'.snd').prod
      (ComputableInPolyTime.unary_to_binary.comp hSrc.snd'.snd'.fst')))
  have hFactor := (terminalRawWeight_polyTime 2 3).comp
    (h.fst'.snd'.fst'.snd'.prod (h.fst'.snd'.snd'.snd'.snd'.prod hSlot))
  cases weighted
  · exact hCol.fst'.prod (ComputableInPolyTime.const (some []))
  · exact hCol.fst'.prod hFactor

def terminalRawStepMultiplier (weighted : Bool) (p : TerminalRawStepQuery) : TerminalRawMonomial :=
  let src := terminalRawStepSource weighted (p.1, p.2.1, p.2.2.1, 0)
  let parent := p.1.1.2
  let params := p.1.1.1
  let state := p.1.2.2.2.1
  let row := p.2.2.2
  let addr := p.1.2.1.1.getD row 0
  let inherited := terminalRawMultiplier (state, src.1.1, src.2.1, row)
  let factor := if weighted then
    let grid := terminalGridOrdinal ((params.2.1, params.1.1), terminalRawStepHistories p.1,
      src.1.1, src.2.1, row, addr)
    terminalRawWeight 1 2 (p.1.2.1.2, p.1.2.2.2.2, grid)
  else terminalRawTable ((p.1.2.2.1, state), parent.2.1, parent.2.1, src.1.1, src.2.1, src.2.2.2, addr)
  terminalRawMonomialMul inherited factor

private theorem terminalRawStepMultiplier_polyTime (weighted : Bool) :
    ComputableInPolyTime (terminalRawStepMultiplier weighted) TerminalRawStepQueryEncoding
      TerminalRawMonomialEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawStepQueryEncoding)
  let hP := h.fst'
  let hPar := hP.fst'.snd'
  let hParams := hP.fst'.fst'
  let hRound := hPar.snd'.fst'
  let hState := hP.snd'.snd'.snd'.fst'
  let hRow := h.snd'.snd'.snd'
  have hSrc := (terminalRawStepSource_polyTime weighted).comp
    (hP.prod (h.snd'.fst'.prod (h.snd'.snd'.fst'.prod (ComputableInPolyTime.const 0))))
  have hAddr := ComputableInPolyTime.listGetDWithInput hP.snd'.fst'.fst' hRow 0
  have hInherited := terminalRawMultiplier_polyTime.comp
    (hState.prod (hSrc.fst'.fst'.prod (hSrc.snd'.fst'.prod hRow)))
  have hTable := terminalRawTable_polyTime.comp ((hP.snd'.snd'.fst'.prod hState).prod
    (hRound.prod (hRound.prod (hSrc.fst'.fst'.prod (hSrc.snd'.fst'.prod (hSrc.snd'.snd'.snd'.prod hAddr))))))
  have hGrid := terminalGridOrdinal_polyTime.comp ((hParams.snd'.fst'.prod hParams.fst'.fst').prod
    ((terminalRawStepHistories_polyTime.comp hP).prod
      (hSrc.fst'.fst'.prod (hSrc.snd'.fst'.prod (hRow.prod hAddr)))))
  have hFactor := (terminalRawWeight_polyTime 1 2).comp (hP.snd'.fst'.snd'.prod (hP.snd'.snd'.snd'.snd'.prod hGrid))
  cases weighted
  · exact terminalRawMonomialMul_polyTime.comp (hInherited.prod hTable)
  · exact terminalRawMonomialMul_polyTime.comp (hInherited.prod hFactor)

def terminalRawChildState (p : TerminalRawStepInput × TerminalRawShape) : TerminalRawState :=
  let weighted := terminalRawStepWeighted p.1
  terminalTabulate (terminalRawStepTable weighted) (terminalRawStepMultiplier weighted)
    (p.1, p.1.1.1.1.2.1, p.2)

theorem terminalRawChildState_polyTime :
    ComputableInPolyTime terminalRawChildState (encProd TerminalRawStepInputEncoding TerminalRawShapeEncoding)
      TerminalRawStateEncoding := by
  let h := ComputableInPolyTime.id' (encIn := encProd TerminalRawStepInputEncoding TerminalRawShapeEncoding)
  have hW := terminalRawStepWeighted_polyTime.comp h.fst'
  have hIn := h.fst'.prod (h.fst'.fst'.fst'.fst'.snd'.fst'.prod h.snd')
  have hRun (b : Bool) := (terminalTabulate_polyTime (terminalRawStepTable_polyTime b)
    (terminalRawStepMultiplier_polyTime b)).comp hIn
  refine (hW.ite' (hRun true) (hRun false)).of_enc_eq fun p => congrArg TerminalRawStateEncoding ?_
  simp only [terminalRawChildState, Function.comp_apply]
  cases terminalRawStepWeighted p.1 <;> rfl


def terminalRawStepOnState {k M m roots n : ℕ} {s : Schedule k} (ν : Step k) (a : Addresses k M m)
    (T : TerminalSymbolicState M ν.round (s.B M ν.round)) (address : ForestAddress roots n)
    (ell₁ ell₂ ordinal : ℕ) (literals : Fin k → Fin m → Fin M → BitPointer) (edge : Descent n) :
    TerminalRawStepInput :=
  ((terminalChildParameters (M := M) (m := m) s ν ell₁ ell₂ n,
    terminalRawNode (⟨ν.round, address, T.shape⟩ : ForestNodeShape k M roots n)),
    (terminalAddressList (a ν.round), ordinal), terminalRootLiteralTable literals,
    terminalRawState T, terminalEdgeCode edge)

theorem terminalRawChildState_cross_eq {k M m roots n : ℕ} {s : Schedule k} (ν : Step k) (a : Addresses k M m)
    (T : TerminalSymbolicState M ν.round (s.B M ν.round)) (address : ForestAddress roots n)
    (ell₁ ell₂ ordinal : ℕ) (literals : Fin k → Fin m → Fin M → BitPointer) :
    let S := T.cross ν a literals
    terminalRawChildState (terminalRawStepOnState ν a T address ell₁ ell₂ ordinal literals .subtraction,
      S.shape.code) = terminalRawState S := by
  let raw := crossRawShape T.shape (a ν.round) (roundPartition (M := M) s ν) (s.B M ν.next)
  let arg := terminalRawStepOnState ν a T address ell₁ ell₂ ordinal literals .subtraction
  let S := T.cross ν a literals
  have hw : terminalRawStepWeighted arg = false := rfl
  change terminalTabulate (terminalRawStepTable (terminalRawStepWeighted arg))
      (terminalRawStepMultiplier (terminalRawStepWeighted arg)) (arg, s.B M ν.next, S.shape.code) = _
  rw [hw]
  apply terminalTabulate_eq
  · intro b y
    let b' : raw.reduce.Bucket := b
    let d := crossRawBucket (raw.liftBucket b')
    let src := crossTableRecipe T.shape (a ν.round) (roundPartition (M := M) s ν) (s.B M ν.next) (raw.liftBucket b') y
    have hSrc : terminalRawStepSource false (arg, b.1.val, b.2.val, y.val) =
        ((d.1.1.val, d.1.2.val), d.2.1.val, src.2.val, d.2.2.1.val) := by
      change terminalParentCell ((false, s.B M ν.round, s.B M ν.next, partitionDescription (roundPartition s ν)),
        terminalRawHistories (terminalAddressList (a ν.round)) T.shape.code, b.1.val, b.2.val, y.val) = _
      rw [terminalRawHistories_eq]
      exact terminalParentCell_cross T.shape (a ν.round) (roundPartition s ν) b' y
    change ((terminalRawColumn (terminalRawState T,
      (terminalRawStepSource false (arg, b.1.val, b.2.val, y.val)).1.1,
      (terminalRawStepSource false (arg, b.1.val, b.2.val, y.val)).2.1,
      (terminalRawStepSource false (arg, b.1.val, b.2.val, y.val)).2.2.1)).1, some []) = _
    rw [hSrc]
    change ((terminalRawColumn (terminalRawState T, src.1.1.val, src.1.2.val, src.2.val)).1, some []) = _
    rw [terminalRawColumn_eq T src.1 src.2]
    rfl
  · intro b row
    let b' : raw.reduce.Bucket := b
    let d := crossRawBucket (raw.liftBucket b')
    let u := originalRow (show raw.Row (raw.liftBucket b').1 from row)
    let parent : T.shape.Bucket := ⟨d.1.1, d.2.1⟩
    let y : Fin (s.B M ν.next) := ⟨0, s.B_pos M ν.next⟩
    let src := crossTableRecipe T.shape (a ν.round) (roundPartition (M := M) s ν) (s.B M ν.next) (raw.liftBucket b') y
    have hSrc : terminalRawStepSource false (arg, b.1.val, b.2.val, 0) =
        ((d.1.1.val, d.1.2.val), d.2.1.val, src.2.val, d.2.2.1.val) := by
      change terminalParentCell ((false, s.B M ν.round, s.B M ν.next, partitionDescription (roundPartition s ν)),
        terminalRawHistories (terminalAddressList (a ν.round)) T.shape.code, b.1.val, b.2.val, y.val) = _
      rw [terminalRawHistories_eq]
      exact terminalParentCell_cross T.shape (a ν.round) (roundPartition s ν) b' y
    have hA : (terminalAddressList (a ν.round)).getD row.val.val 0 = (a ν.round u.val).val :=
      List.getD_ofFn _ row.val _
    unfold terminalRawStepMultiplier
    dsimp only
    rw [hSrc]
    change terminalRawMonomialMul (terminalRawMultiplier (terminalRawState T, parent.1.val, parent.2.val, u.val.val))
      (terminalRawTable ((terminalRootLiteralTable literals, terminalRawState T), ν.round.val, ν.round.val,
        parent.1.val, parent.2.val, d.2.2.1.val, (terminalAddressList (a ν.round)).getD row.val.val 0)) = _
    rw [hA, terminalRawMultiplier_eq T parent u, terminalRawTable_eq T literals ⟨ν.round, le_rfl⟩ parent d.2.2.1,
      ← terminalRawMonomial_mul]
    rfl


private theorem terminalMatchingOrdinal_schedule {k M : ℕ} (s : Schedule k) (ν : Step k)
    (c : GridCell (s.B M ν.round)) :
    terminalMatchingOrdinal ((partitionDescription (roundPartition (M := M) s ν)).2, (c.1.val, c.2.val)) =
      ((roundPartition (M := M) s ν).matchingAt c).map (fun C =>
        (selectorNodeMatchingOrder M s ν).findIdx (fun x => decide (x = C))) := by
  refine (terminalMatchingOrdinal_eq (r := s.r M ν) c).trans ?_
  apply congrArg (fun f => ((roundPartition (M := M) s ν).matchingAt c).map f)
  funext C
  unfold selectorNodeMatchingOrder
  rw [List.findIdx_map]
  apply congrArg (fun pred => (roundPartition (M := M) s ν).matchingOrder.attach.findIdx pred)
  funext d
  simp only [Function.comp_apply]
  exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq, Subtype.ext_iff])

theorem terminalRawChildState_weighted_eq {k M m roots n : ℕ} {s : Schedule k} (ν : Step k)
    (a : Addresses k M m) (T : TerminalSymbolicState M ν.round (s.B M ν.round))
    (address : ForestAddress roots n) (ell₁ ell₂ ordinal inv : ℕ) (i j : Fin n)
    (literals : Fin k → Fin m → Fin M → BitPointer) (divides : s.B M ν.next ∣ s.B M ν.round) :
    let grid : TerminalSymbolicState.TerminalGridPointer ν a T := fun g => .gridWeight ordinal inv
      ((selectorNodeGridOrder s ν a T.shape).findIdx (fun x => x.code == g.code)) i.val
    let matching : TerminalSymbolicState.TerminalMatchingPointer ν s M := fun c => .matchingWeight ordinal inv
      ((selectorNodeMatchingOrder M s ν).findIdx (fun x => decide (x = c))) j.val
    let S := T.weighted ν a divides grid matching
    terminalRawChildState (terminalRawStepOnState ν a T address ell₁ ell₂ ordinal literals (.weighted inv i j),
      S.shape.code) = terminalRawState S := by
  dsimp only
  let P := roundPartition (M := M) s ν
  let raw := weightedRawShape T.shape (a ν.round) (s.B M ν.round) (s.B M ν.next)
  let arg := terminalRawStepOnState ν a T address ell₁ ell₂ ordinal literals (.weighted inv i j)
  let grid : TerminalSymbolicState.TerminalGridPointer ν a T := fun g => .gridWeight ordinal inv
    ((selectorNodeGridOrder s ν a T.shape).findIdx (fun x => x.code == g.code)) i.val
  let matching : TerminalSymbolicState.TerminalMatchingPointer ν s M := fun c => .matchingWeight ordinal inv
    ((selectorNodeMatchingOrder M s ν).findIdx (fun x => decide (x = c))) j.val
  let S := T.weighted ν a divides grid matching
  have hw : terminalRawStepWeighted arg = true := rfl
  change terminalTabulate (terminalRawStepTable (terminalRawStepWeighted arg))
      (terminalRawStepMultiplier (terminalRawStepWeighted arg)) (arg, s.B M ν.next, S.shape.code) = _
  rw [hw]
  have stepSrc (b : raw.reduce.Bucket) (y : Fin (s.B M ν.next)) :
      let d := weightedRawBucket (raw.liftBucket b)
      let src := weightedTableRecipe T.shape (a ν.round) (s.B M ν.round) (s.B M ν.next) divides
        (raw.liftBucket b) y
      terminalRawStepSource true (arg, b.1.val, b.2.val, y.val) =
        ((d.1.1.val, d.1.2.val), d.2.1.val, src.2.2.val, 0) := by
    change terminalParentCell ((true, s.B M ν.round, s.B M ν.next, partitionDescription P),
      terminalRawHistories (terminalAddressList (a ν.round)) T.shape.code, b.1.val, b.2.val, y.val) = _
    rw [terminalRawHistories_eq]
    exact terminalParentCell_weighted T.shape (a ν.round) P divides b y
  apply terminalTabulate_eq
  · intro b y
    let b' : raw.reduce.Bucket := b
    let d := weightedRawBucket (raw.liftBucket b')
    let src := weightedTableRecipe T.shape (a ν.round) (s.B M ν.round) (s.B M ν.next) divides (raw.liftBucket b') y
    unfold terminalRawStepTable
    dsimp only
    rw [stepSrc b' y]
    change ((terminalRawColumn (terminalRawState T, src.1.1.val, src.1.2.val, src.2.2.val)).1,
      terminalRawWeight 2 3 (ordinal, [1, inv, i.val, j.val],
        terminalMatchingOrdinal ((partitionDescription P).2, src.2.1.val, src.2.2.val))) = _
    rw [terminalRawColumn_eq T src.1 src.2.2, terminalMatchingOrdinal_schedule]
    change ((T.column src.1 src.2.2).val, terminalRawWeight 2 3 (ordinal, [1, inv, i.val, j.val],
      (P.matchingAt src.2).map (fun C => (selectorNodeMatchingOrder M s ν).findIdx (fun x => decide (x = C))))) =
      ((T.column src.1 src.2.2).val, terminalRawMonomial ((P.matchingAt src.2).map (fun c => [matching c])))
    congr 1
    cases P.matchingAt src.2 <;> rfl
  · intro b row
    let b' : raw.reduce.Bucket := b
    let d := weightedRawBucket (raw.liftBucket b')
    let u := originalRow (show raw.Row (raw.liftBucket b').1 from row)
    let parent : T.shape.Bucket := ⟨d.1.1, d.2.1⟩
    let y : Fin (s.B M ν.next) := ⟨0, s.B_pos M ν.next⟩
    have hSrc0 : terminalRawStepSource true (arg, b.1.val, b.2.val, 0) = _ := stepSrc b' y
    have hA : (terminalAddressList (a ν.round)).getD row.val.val 0 = (a ν.round u.val).val :=
      List.getD_ofFn _ row.val _
    unfold terminalRawStepMultiplier
    dsimp only
    rw [hSrc0]
    change terminalRawMonomialMul (terminalRawMultiplier (terminalRawState T, parent.1.val, parent.2.val, u.val.val))
      (terminalRawWeight 1 2 (ordinal, [1, inv, i.val, j.val], terminalGridOrdinal
        ((m, s.B M ν.round), terminalRawHistories (terminalAddressList (a ν.round)) T.shape.code,
          parent.1.val, parent.2.val, u.val.val, (terminalAddressList (a ν.round)).getD row.val.val 0))) = _
    rw [hA, terminalRawHistories_eq, terminalRawMultiplier_eq T parent u, terminalGridOrdinal_eq T.shape (a ν.round) parent u]
    let factor := (rowGroupAt T.shape (a ν.round) (s.B M ν.round) parent.1 u).elim none
      (fun g => TerminalMonomial.single (grid ⟨parent, g.1⟩))
    have hFactor : S.multiplier b row = (T.multiplier parent u).mul factor := rfl
    rw [hFactor, terminalRawMonomial_mul]
    congr 1
    change terminalRawWeight 1 2 (ordinal, [1, inv, i.val, j.val],
      (rowGroupAt T.shape (a ν.round) (s.B M ν.round) parent.1 u).map (fun g =>
        (selectorNodeGridOrder s ν a T.shape).findIdx (fun x => x.code == (Grid.code ⟨parent, g.1⟩)))) =
      terminalRawMonomial ((rowGroupAt T.shape (a ν.round) (s.B M ν.round) parent.1 u).elim none
        (fun g => TerminalMonomial.single (grid ⟨parent, g.1⟩)))
    cases rowGroupAt T.shape (a ν.round) (s.B M ν.round) parent.1 u <;> rfl

end Obfuscation.FE1

end
