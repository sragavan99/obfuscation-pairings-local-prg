module

public import Obfuscation.Lib.Bilinear.TileProgramInput
public import Obfuscation.Lib.Bilinear.TileSymbolic
public import Obfuscation.Lib.Bilinear.RoundPublicShapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's polynomial-time list and arithmetic composition
(`length_list`, `mapWithInput`, `listGetDWithInput`, `idxOfWithInput`,
`range`, `replicate`, `unary_div'`, `ite'`) and Mathlib's list lookup
and natural ceiling division laws (`List.getD_eq_getElem`, `List.getElem_idxOf`,
`Nat.ceilDiv_eq_add_pred_div`).

Checks the public representation of a symbolic tile state, its address,
column and multiplier lookups, and the initial rebucketed state.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Turing.MultiTapeTM Cslib.Encoding

abbrev TileRawBucket := List ℕ × List (List TileEntry)
abbrev TileRawHistory := List ℕ × List TileRawBucket
abbrev TileRawState := List TileRawHistory

abbrev TileRawEntryEncoding := encProd encUnary (encProd encUnary encUnary)
abbrev TileRawBucketEncoding := encProd (encList encUnary) (encList (encList TileRawEntryEncoding))
abbrev TileRawHistoryEncoding := encProd (encList encUnary) (encList TileRawBucketEncoding)
abbrev TileRawStateEncoding := encList TileRawHistoryEncoding

def tileEncodeBucket {k M m B : ℕ} {q : Fin k} (T : TileSymbolicState M m q B)
    (b : T.shape.Bucket) : TileRawBucket :=
  ((List.finRange B).map fun y => (T.column b y).val,
    ((T.shape.rows b.1).sort.attach).map fun row =>
      (T.multiplier b ⟨row.val, (Finset.mem_sort _).mp row.property⟩).map TileArrayIndex.code)

def tileEncodeHistory {k M m B : ℕ} {q : Fin k} (T : TileSymbolicState M m q B)
    (h : T.shape.History) : TileRawHistory :=
  ((T.shape.rows h).sort.map Fin.val,
    (List.finRange (T.shape.buckets h)).map fun b => tileEncodeBucket T ⟨h, b⟩)

def tileEncodeState {k M m B : ℕ} {q : Fin k} (T : TileSymbolicState M m q B) : TileRawState :=
  (List.finRange T.shape.historyCount).map (tileEncodeHistory T)

def tileRawColumn (S : TileRawState) (h b y : ℕ) : ℕ :=
  (((S.getD h ([], [])).2.getD b ([], [])).1).getD y 0

def tileRawMultiplier (S : TileRawState) (h b row : ℕ) : List TileEntry :=
  let history := S.getD h ([], [])
  ((history.2.getD b ([], [])).2).getD (history.1.idxOf row) []

abbrev TileRawLookupEncoding := encProd TileRawStateEncoding (encProd encUnary (encProd encUnary encUnary))

private theorem tileRawHistory_polyTime :
    ComputableInPolyTime (fun p : TileRawState × ℕ × ℕ × ℕ => p.1.getD p.2.1 ([], []))
      TileRawLookupEncoding TileRawHistoryEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := TileRawLookupEncoding)
  exact ComputableInPolyTime.listGetDWithInput hP.fst' hP.snd'.fst' ([], [])

private theorem tileRawBucket_polyTime :
    ComputableInPolyTime
      (fun p : TileRawState × ℕ × ℕ × ℕ => ((p.1.getD p.2.1 ([], [])).2.getD p.2.2.1 ([], [])))
      TileRawLookupEncoding TileRawBucketEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := TileRawLookupEncoding)
  exact ComputableInPolyTime.listGetDWithInput tileRawHistory_polyTime.snd' hP.snd'.snd'.fst' ([], [])

theorem tileRawColumn_polyTime :
    ComputableInPolyTime (fun p : TileRawState × ℕ × ℕ × ℕ => tileRawColumn p.1 p.2.1 p.2.2.1 p.2.2.2)
      TileRawLookupEncoding encUnary := by
  let hP := ComputableInPolyTime.id' (encIn := TileRawLookupEncoding)
  exact ComputableInPolyTime.listGetDWithInput tileRawBucket_polyTime.fst' hP.snd'.snd'.snd' 0

theorem tileRawMultiplier_polyTime :
    ComputableInPolyTime (fun p : TileRawState × ℕ × ℕ × ℕ =>
      tileRawMultiplier p.1 p.2.1 p.2.2.1 p.2.2.2)
      TileRawLookupEncoding (encList TileRawEntryEncoding) := by
  let hP := ComputableInPolyTime.id' (encIn := TileRawLookupEncoding)
  have hRow := ComputableInPolyTime.idxOfWithInput tileRawHistory_polyTime.fst' hP.snd'.snd'.snd'
  exact ComputableInPolyTime.listGetDWithInput tileRawBucket_polyTime.snd' hRow []

theorem getD_map_finRange {A : Type} {n : ℕ} (f : Fin n → A) (i : Fin n) (d : A) :
    ((List.finRange n).map f).getD i.val d = f i := by
  have hi : i.val < ((List.finRange n).map f).length := by simpa only [List.length_map, List.length_finRange] using i.isLt
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_finRange]
  congr 1

theorem tileRawColumn_eq {k M m B : ℕ} {q : Fin k} (T : TileSymbolicState M m q B)
    (b : T.shape.Bucket) (y : Fin B) :
    tileRawColumn (tileEncodeState T) b.1.val b.2.val y.val = (T.column b y).val := by
  rw [tileRawColumn, tileEncodeState, getD_map_finRange, tileEncodeHistory, getD_map_finRange,
    tileEncodeBucket, getD_map_finRange]

theorem tileRawMultiplier_eq {k M m B : ℕ} {q : Fin k} (T : TileSymbolicState M m q B)
    (b : T.shape.Bucket) (row : T.shape.Row b.1) :
    tileRawMultiplier (tileEncodeState T) b.1.val b.2.val row.val.val =
      (T.multiplier b row).map TileArrayIndex.code := by
  simp only [tileRawMultiplier, tileEncodeState, getD_map_finRange, tileEncodeHistory, tileEncodeBucket]
  let rs := (T.shape.rows b.1).sort
  have hmem : row.val ∈ rs := (Finset.mem_sort _).mpr row.property
  rw [idxOf_map_injective Fin.val_injective]
  let i := rs.idxOf row.val
  have hi : i < rs.length := List.idxOf_lt_length_iff.mpr hmem
  have hi' : i < (rs.attach.map fun j =>
      (T.multiplier b ⟨j.val, (Finset.mem_sort _).mp j.property⟩).map TileArrayIndex.code).length := by
    simpa only [List.length_map, List.length_attach] using hi
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map]
  congr 2
  apply Subtype.ext
  simp only [List.getElem_attach]
  exact List.getElem_idxOf hi

def tileRawHistories (p : TileInput) (q : ℕ) (S : TileRawState) : List PublicHistory :=
  S.map fun h => (h.2.length, h.1.map fun row => (row, tileAddress p q row))

theorem tileRawHistories_polyTime :
    ComputableInPolyTime (fun p : TileInput × ℕ × TileRawState => tileRawHistories p.1 p.2.1 p.2.2)
      (encProd TileNaturalInputEncoding (encProd encUnary TileRawStateEncoding))
      (encList PublicHistoryEncoding) := by
  let input := encProd TileNaturalInputEncoding (encProd encUnary TileRawStateEncoding)
  let item := encProd input TileRawHistoryEncoding
  let hOuter := ComputableInPolyTime.fst item encUnary
  let hRow := ComputableInPolyTime.snd item encUnary
  have hAddr := tileAddress_polyTime.comp
    (hOuter.fst'.fst'.prod (hOuter.fst'.snd'.fst'.prod hRow))
  let hP := ComputableInPolyTime.id' (encIn := input)
  let hHistory := ComputableInPolyTime.snd input TileRawHistoryEncoding
  have hRows := ComputableInPolyTime.mapWithInput
    (f := fun (p : (TileInput × ℕ × TileRawState) × TileRawHistory) row =>
      (row, tileAddress p.1.1 p.1.2.1 row)) hHistory.fst' (hRow.prod hAddr)
  have hCount := (ComputableInPolyTime.length_list TileRawBucketEncoding).comp hHistory.snd'
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : TileInput × ℕ × TileRawState) h =>
      (h.2.length, h.1.map fun row => (row, tileAddress p.1 p.2.1 row))) hP.snd'.snd'
    (hCount.prod hRows)

theorem tileRawHistories_eq {k M m B : ℕ} {ν : Fin k} (a : Addresses k M m) (q : Fin k)
    (T : TileSymbolicState M m ν B) :
    tileRawHistories (tileInput a) q.val (tileEncodeState T) = publicHistories T.shape (a q) := by
  unfold tileRawHistories tileEncodeState publicHistories
  rw [List.map_map]
  apply List.map_congr_left
  intro h _
  simp only [Function.comp_apply, tileEncodeHistory, publicHistory, List.length_map, List.length_finRange,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  rw [Function.comp_apply, tileAddress_eq]

def tileRawRoot (M B : ℕ) : TileRawState :=
  [(List.range M, (List.range (M ⌈/⌉ B)).map fun b =>
    ((List.range B).map fun y => if b * B + y < M then b * B + y else b * B,
      List.replicate M []))]

theorem tileRawRoot_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => tileRawRoot p.1 p.2)
      PublicRowEncoding TileRawStateEncoding := by
  let hP := ComputableInPolyTime.id' (encIn := PublicRowEncoding)
  have hM := hP.fst'
  have hB := hP.snd'
  have hRows := ComputableInPolyTime.range.comp hM
  have hBuckets := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_add' hM hB) (ComputableInPolyTime.const 1)) hB)
  let bucketInput := encProd PublicRowEncoding encUnary
  let hInput := ComputableInPolyTime.fst bucketInput encUnary
  let hY := ComputableInPolyTime.snd bucketInput encUnary
  have hBase := ComputableInPolyTime.unary_mul' hInput.snd' hInput.fst'.snd'
  have hCol := ComputableInPolyTime.unary_add' hBase hY
  have hValid := ComputableInPolyTime.unary_lt' hCol hInput.fst'.fst'
  have hCols := ComputableInPolyTime.mapWithInput
    (f := fun (p : (ℕ × ℕ) × ℕ) y => if p.2 * p.1.2 + y < p.1.1 then p.2 * p.1.2 + y else p.2 * p.1.2)
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst PublicRowEncoding encUnary).snd')
    (by simpa only [decide_eq_true_eq] using hValid.ite' hCol hBase)
  have hWords := ComputableInPolyTime.replicate (ComputableInPolyTime.fst PublicRowEncoding encUnary).fst'
    (ComputableInPolyTime.const (encOut := encList TileRawEntryEncoding) [])
  have hData := ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × ℕ) b =>
      ((List.range p.2).map fun y => if b * p.2 + y < p.1 then b * p.2 + y else b * p.2,
        List.replicate p.1 []))
    hBuckets (hCols.prod hWords)
  simp only [tileRawRoot, Nat.ceilDiv_eq_add_pred_div]
  exact ComputableInPolyTime.cons' (hRows.prod hData) (ComputableInPolyTime.const [])

theorem tileRawRoot_eq {k M m B : ℕ} (hk : 0 < k) (hM : 0 < M) (hB : 0 < B) :
    tileRawRoot M B = tileEncodeState (TileSymbolicState.root (m := m) hk hM hB) := by
  let T := TileSymbolicState.root (m := m) hk hM hB
  let f : Fin 1 → TileRawHistory := fun h => tileEncodeHistory T h
  change [(_, _)] = (List.finRange 1).map f
  rw [show List.finRange 1 = [0] from rfl]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, f, tileEncodeHistory]
  congr 1
  · change List.range M = (Finset.univ.sort (· ≤ ·) : List (Fin M)).map Fin.val
    rw [Fin.sort_univ, ← range_eq_finRange]
  · let h : T.shape.History := ⟨0, by change 0 < 1; decide⟩
    have hCount : T.shape.buckets h = M ⌈/⌉ B := Nat.one_mul _
    change _ = (List.finRange (T.shape.buckets h)).map (fun b => tileEncodeBucket T ⟨h, b⟩)
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, List.length_range, List.length_finRange, hCount]
    · intro b hb hb'
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      let d := (List.finRange (T.shape.buckets h))[b]'(by simpa only [List.length_map] using hb')
      have hd : d.val = b := by simp [d]
      change (_, _) = tileEncodeBucket T ⟨h, d⟩
      unfold tileEncodeBucket
      congr 1
      · rw [range_eq_finRange B, List.map_map]
        apply List.map_congr_left
        intro y _
        have hb0 : b < M ⌈/⌉ B := by simpa only [List.length_map, List.length_range] using hb
        have hv : d.val % (M ⌈/⌉ B) = b := by rw [hd, Nat.mod_eq_of_lt hb0]
        change (if b * B + y.val < M then b * B + y.val else b * B) =
          ((rebucketColumn hB (⟨d.val % (M ⌈/⌉ B), Nat.mod_lt _ (by omega)⟩) y)).val
        simp only [hv, rebucketColumn]
        split <;> simp_all
      · change List.replicate M [] = ((Finset.univ.sort (· ≤ ·) : List (Fin M)).attach.map fun _ => [])
        simp

end Obfuscation.Bilinear

end
