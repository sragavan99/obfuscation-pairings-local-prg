module

public import Obfuscation.Lib.FE1.TerminalSymbolicState
public import Obfuscation.Lib.FE1.TerminalParentCells
public import Obfuscation.Lib.FE1.TerminalSelectorHeaders
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Outside Lean: cslib-frontier's polynomial-time `optionElimWithInput`,
`listAppend'`, `listGetDWithInput`, `idxOfWithInput`, and `mapWithInput`.
Checks the finite list representation of symbolic columns and multipliers,
and the polynomial-time lookups used to carry monomials through the forest.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM PublicWorkNetwork

abbrev TerminalRawMonomial := Option (List RawPointer)
abbrev TerminalRawMonomialEncoding := encSilentOption (encList rawPointerEncoding)
abbrev TerminalRawColumn := ℕ × TerminalRawMonomial
abbrev TerminalRawColumnEncoding := encProd encUnary TerminalRawMonomialEncoding
abbrev TerminalRawBucket := List TerminalRawColumn × List TerminalRawMonomial
abbrev TerminalRawBucketEncoding := encProd (encList TerminalRawColumnEncoding) (encList TerminalRawMonomialEncoding)
abbrev TerminalRawStateHistory := List ℕ × List TerminalRawBucket
abbrev TerminalRawStateHistoryEncoding := encProd (encList encUnary) (encList TerminalRawBucketEncoding)
abbrev TerminalRawState := List TerminalRawStateHistory
abbrev TerminalRawStateEncoding := encList TerminalRawStateHistoryEncoding

def terminalRawMonomial (term : TerminalMonomial) : TerminalRawMonomial :=
  term.map (List.map BitPointer.raw)

def terminalRawMonomialMul (a b : TerminalRawMonomial) : TerminalRawMonomial :=
  a.elim none (fun xs => b.elim none (fun ys => some (xs ++ ys)))

theorem terminalRawMonomial_mul (a b : TerminalMonomial) :
    terminalRawMonomial (a.mul b) = terminalRawMonomialMul (terminalRawMonomial a) (terminalRawMonomial b) := by
  cases a <;> cases b <;> simp [TerminalMonomial.mul, terminalRawMonomial, terminalRawMonomialMul]

theorem terminalRawMonomialMul_polyTime :
    ComputableInPolyTime (fun p : TerminalRawMonomial × TerminalRawMonomial => terminalRawMonomialMul p.1 p.2)
      (encProd TerminalRawMonomialEncoding TerminalRawMonomialEncoding) TerminalRawMonomialEncoding := by
  let terms := encList rawPointerEncoding
  let opt := TerminalRawMonomialEncoding
  let input := encProd opt opt
  let env := encProd input terms
  let hP := ComputableInPolyTime.fst opt opt
  let hEnv := ComputableInPolyTime.id' (encIn := env)
  let hOld := ComputableInPolyTime.fst env terms
  let hB := ComputableInPolyTime.snd env terms
  have hMul := (ComputableInPolyTime.optionSome terms).comp (ComputableInPolyTime.listAppend' hOld.snd' hB)
  have hSecond : ComputableInPolyTime (fun p : (TerminalRawMonomial × TerminalRawMonomial) × List RawPointer =>
      p.1.2.elim none (fun b => some (p.2 ++ b))) env opt :=
    ComputableInPolyTime.optionElimWithInput hEnv.fst'.snd' (ComputableInPolyTime.const none) hMul
  exact ComputableInPolyTime.optionElimWithInput hP (ComputableInPolyTime.const none) hSecond

def terminalRawState {k M B : ℕ} {r : Fin k} (T : TerminalSymbolicState M r B) : TerminalRawState :=
  (List.finRange T.shape.historyCount).map fun h =>
    ((T.shape.rows h).sort.map Fin.val, (List.finRange (T.shape.buckets h)).map fun b =>
      ((List.finRange B).map fun y => ((T.column ⟨h, b⟩ y).val, terminalRawMonomial (T.weight ⟨h, b⟩ y)),
        (T.shape.rows h).sort.attach.map fun row => terminalRawMonomial
          (T.multiplier ⟨h, b⟩ ⟨row.val, (Finset.mem_sort _).mp row.property⟩)))

abbrev TerminalRawStateQuery := TerminalRawState × ℕ × ℕ × ℕ
abbrev TerminalRawStateQueryEncoding := encProd TerminalRawStateEncoding (encProd encUnary (encProd encUnary encUnary))

def terminalRawStateHistory (p : TerminalRawStateQuery) : TerminalRawStateHistory := p.1.getD p.2.1 ([], [])

def terminalRawStateBucket (p : TerminalRawStateQuery) : TerminalRawBucket :=
  (terminalRawStateHistory p).2.getD p.2.2.1 ([], [])

def terminalRawColumn (p : TerminalRawStateQuery) : TerminalRawColumn :=
  (terminalRawStateBucket p).1.getD p.2.2.2 (0, none)

def terminalRawMultiplier (p : TerminalRawStateQuery) : TerminalRawMonomial :=
  (terminalRawStateBucket p).2.getD (terminalIndexOf (terminalRawStateHistory p).1 p.2.2.2) none

private theorem terminalRawStateHistory_polyTime :
    ComputableInPolyTime terminalRawStateHistory TerminalRawStateQueryEncoding TerminalRawStateHistoryEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawStateQueryEncoding)
  exact ComputableInPolyTime.listGetDWithInput h.fst' h.snd'.fst' ([], [])

private theorem terminalRawStateBucket_polyTime :
    ComputableInPolyTime terminalRawStateBucket TerminalRawStateQueryEncoding TerminalRawBucketEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawStateQueryEncoding)
  exact ComputableInPolyTime.listGetDWithInput terminalRawStateHistory_polyTime.snd' h.snd'.snd'.fst' ([], [])

theorem terminalRawColumn_polyTime :
    ComputableInPolyTime terminalRawColumn TerminalRawStateQueryEncoding TerminalRawColumnEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawStateQueryEncoding)
  exact ComputableInPolyTime.listGetDWithInput terminalRawStateBucket_polyTime.fst' h.snd'.snd'.snd' (0, none)

theorem terminalRawMultiplier_polyTime :
    ComputableInPolyTime terminalRawMultiplier TerminalRawStateQueryEncoding TerminalRawMonomialEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalRawStateQueryEncoding)
  have hRow : ComputableInPolyTime (fun p : TerminalRawStateQuery =>
      terminalIndexOf (terminalRawStateHistory p).1 p.2.2.2) TerminalRawStateQueryEncoding encUnary :=
    ComputableInPolyTime.idxOfWithInput terminalRawStateHistory_polyTime.fst' h.snd'.snd'.snd'
  exact ComputableInPolyTime.listGetDWithInput terminalRawStateBucket_polyTime.snd' hRow none

theorem terminalRawColumn_eq {k M B : ℕ} {r : Fin k} (T : TerminalSymbolicState M r B)
    (b : T.shape.Bucket) (y : Fin B) :
    terminalRawColumn (terminalRawState T, b.1.val, b.2.val, y.val) =
      ((T.column b y).val, terminalRawMonomial (T.weight b y)) := by
  unfold terminalRawColumn terminalRawStateBucket terminalRawStateHistory terminalRawState
  dsimp only
  rw [getD_map_finRange _ b.1 _, getD_map_finRange _ b.2 _, getD_map_finRange _ y _]

theorem terminalRawMultiplier_eq {k M B : ℕ} {r : Fin k} (T : TerminalSymbolicState M r B)
    (b : T.shape.Bucket) (row : T.shape.Row b.1) :
    terminalRawMultiplier (terminalRawState T, b.1.val, b.2.val, row.val.val) =
      terminalRawMonomial (T.multiplier b row) := by
  unfold terminalRawMultiplier terminalRawStateBucket terminalRawStateHistory terminalRawState
  dsimp only
  rw [getD_map_finRange _ b.1 _, getD_map_finRange _ b.2 _, terminalIndexOf_eq,
    idxOf_map_injective (fun _ _ h => Fin.ext h)]
  let rows := (T.shape.rows b.1).sort
  have hMember : row.val ∈ rows := (Finset.mem_sort _).mpr row.property
  have hIdx : rows.idxOf row.val < rows.length := List.idxOf_lt_length_of_mem hMember
  have hIdx' : rows.idxOf row.val < rows.attach.length := by simpa only [List.length_attach] using hIdx
  change (rows.attach.map _).getD (rows.idxOf row.val) none = _
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hIdx'), List.getElem_map]
  have hr : (rows.attach[rows.idxOf row.val]'hIdx').val = row.val := by
    simp only [List.getElem_attach]
    exact List.getElem_idxOf hIdx
  congr 2
  exact Subtype.ext hr


abbrev TerminalRootLiteralTable := List (List (List RawPointer))
abbrev TerminalRootLiteralTableEncoding := encList (encList (encList rawPointerEncoding))
abbrev TerminalLiteralTable := List TerminalRootLiteralTable
abbrev TerminalLiteralTableEncoding := encList TerminalRootLiteralTableEncoding

abbrev TerminalReadRootLiteralInput := TerminalRootLiteralTable × ℕ × ℕ × ℕ
abbrev TerminalReadRootLiteralInputEncoding := encProd TerminalRootLiteralTableEncoding
  (encProd encUnary (encProd encUnary encUnary))

abbrev TerminalReadLiteralInput := TerminalLiteralTable × ℕ × ℕ × ℕ × ℕ
abbrev TerminalReadLiteralInputEncoding := encProd TerminalLiteralTableEncoding
  (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))

def terminalReadRootLiteral (p : TerminalReadRootLiteralInput) : RawPointer :=
  ((p.1.getD p.2.1 []).getD p.2.2.1 []).getD p.2.2.2 ([], false)

def terminalReadLiteral (p : TerminalReadLiteralInput) : RawPointer :=
  terminalReadRootLiteral (p.1.getD p.2.1 [], p.2.2)

theorem terminalReadRootLiteral_polyTime :
    ComputableInPolyTime terminalReadRootLiteral TerminalReadRootLiteralInputEncoding rawPointerEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalReadRootLiteralInputEncoding)
  have hRound := ComputableInPolyTime.listGetDWithInput h.fst' h.snd'.fst' []
  have hA := ComputableInPolyTime.listGetDWithInput hRound h.snd'.snd'.fst' []
  exact ComputableInPolyTime.listGetDWithInput hA h.snd'.snd'.snd' ([], false)

theorem terminalReadLiteral_polyTime :
    ComputableInPolyTime terminalReadLiteral TerminalReadLiteralInputEncoding rawPointerEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalReadLiteralInputEncoding)
  exact terminalReadRootLiteral_polyTime.comp
    ((ComputableInPolyTime.listGetDWithInput h.fst' h.snd'.fst' []).prod h.snd'.snd')

def terminalRootLiteralTable {k M m : ℕ} (literals : Fin k → Fin m → Fin M → BitPointer) :
    TerminalRootLiteralTable :=
  List.ofFn fun round => List.ofFn fun addr => List.ofFn fun col => (literals round addr col).raw

def terminalLiteralTable {k M m roots : ℕ} (literals : RootLiterals k M m roots) : TerminalLiteralTable :=
  List.ofFn fun root => terminalRootLiteralTable (literals root)

theorem terminalReadRootLiteral_eq {k M m : ℕ} (literals : Fin k → Fin m → Fin M → BitPointer)
    (round : Fin k) (addr : Fin m) (col : Fin M) :
    terminalReadRootLiteral (terminalRootLiteralTable literals, round.val, addr.val, col.val) =
      (literals round addr col).raw := by
  unfold terminalReadRootLiteral terminalRootLiteralTable
  dsimp only
  rw [List.getD_ofFn _ round _, List.getD_ofFn _ addr _, List.getD_ofFn _ col _]

theorem terminalReadLiteral_eq {k M m roots : ℕ} (literals : RootLiterals k M m roots) (root : Fin roots)
    (round : Fin k) (addr : Fin m) (col : Fin M) :
    terminalReadLiteral (terminalLiteralTable literals, root.val, round.val, addr.val, col.val) =
      (literals root round addr col).raw := by
  unfold terminalReadLiteral terminalLiteralTable
  rw [show (List.ofFn (fun root => terminalRootLiteralTable (literals root))).getD root.val [] =
      terminalRootLiteralTable (literals root) from List.getD_ofFn _ root _]
  exact terminalReadRootLiteral_eq _ round addr col

end Obfuscation.FE1

end
