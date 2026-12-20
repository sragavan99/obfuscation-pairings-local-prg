module

public import Obfuscation.Defs.Routing.Coloring
public import Obfuscation.Lib.Univ.NormalizationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
Outside Lean: the cslib-frontier multi-tape PolyTime modules `FoldBounds`
(`foldlWith_inv`, `length_encList_le_mul`), `Fold` (`foldlWith_spec`),
`Iteration` (`iterateWith_spec`), `Captured` (`listSetWithInput`),
`List` (`findWith`, `mapWith`, `zipIdx`, `listGetDWithInput`) and
`Option` (`optionElimWithInput`), and Lean's array-to-list equations
(`Array.toList_modify`, `Array.toList_filter`, `Array.toList_setIfInBounds`,
`Array.foldl_toList`).
Checks agreement and polynomial time for the layout compiler's Euler splitting
and four-colour assignment.
-/

public section

namespace Obfuscation.Routing

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Obfuscation.Universal (DemandData encDemandData countUses countUses_polyTime)

private theorem listGetD_toList {α : Type} (a : Array α) (i : ℕ) (d : α) :
    a.toList.getD i d = a.getD i d := by
  rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]

private theorem foldl_arrayAgreement {α β γ : Type} {project : β → γ} {step : β → α → β}
    {step' : γ → α → γ} (h : ∀ b a, project (step b a) = step' (project b) a)
    (xs : Array α) (init : β) :
    project (xs.foldl step init) = xs.toList.foldl step' (project init) := by
  rw [← Array.foldl_toList]
  suffices ∀ (items : List α) (start : β),
      project (items.foldl step start) = items.foldl step' (project start) by
    exact this _ _
  intro items
  induction items with
  | nil => intro; rfl
  | cons a rest ih => intro; simp only [List.foldl_cons, ← h, ih]

private abbrev PairInput := ℕ × List DemandData

private abbrev encPairs : PairInput ↪ List Bool := encProd encUnary (encList encDemandData)

private def pairCounts (m : ℕ) (ends : List ℕ) : List ℕ :=
  (List.range m).map (countUses ends)

private theorem bumpFold_size {α : Type} (pick : α → ℕ) (xs : List α) (counts : Array ℕ) :
    (xs.foldl (fun (s : Array ℕ) item => s.modify (pick item) (· + 1)) counts).size =
      counts.size := by
  induction xs generalizing counts with
  | nil => rfl
  | cons a tail ih => simp [ih]

private theorem pairCounts_eq (m : ℕ) (ends : List ℕ) :
    pairCounts m ends =
      (ends.foldl (fun (counts : Array ℕ) i => counts.modify i (· + 1))
        (Array.replicate m 0)).toList := by
  simpa only [pairCounts, Universal.sourceFanoutList, Universal.codeUses, Universal.sourceFanout,
    List.flatMap_nil, List.nil_append, List.foldl_nil] using Universal.sourceFanoutList_eq m ([], ends)

private theorem pairCounts_polyTime : ComputableInPolyTime
    (fun p : ℕ × List ℕ => pairCounts p.1 p.2) (encProd encUnary (encList encUnary))
    (encList encUnary) :=
  mapWith countUses_polyTime (snd _ _) (range.comp (fst _ _))

private def deficitData (counts : List ℕ) : List ℕ :=
  counts.zipIdx.flatMap fun (count, i) => List.replicate (4 - count) i

private theorem deficitData_polyTime : ComputableInPolyTime deficitData (encList encUnary)
    (encList encUnary) := by
  let entry := snd encBool (encProd encUnary encUnary)
  exact flatMapWith (replicate (unary_sub' (const 4) entry.fst') entry.snd')
    (const false) (zipIdx _)

private theorem deficitData_eq (m : ℕ) (counts : Array ℕ) (sz : counts.size = m) :
    deficitData counts.toList = pairDeficits m counts := by
  unfold deficitData pairDeficits
  have z : counts.toList.zipIdx = (List.range m).map
      (fun i => (counts.getD i 0, i)) := by
    apply List.ext_getElem
    · simp [sz]
    · intro i hi hj
      simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_range, Array.getElem_toList,
        Nat.zero_add]
      congr 1
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi)]
      rfl
  rw [z, List.flatMap_map]

private def padPairData (p : PairInput) : List DemandData :=
  let left := pairCounts p.1 (p.2.map Prod.fst)
  let right := pairCounts p.1 (p.2.map Prod.snd)
  p.2 ++ (deficitData left).zip (deficitData right)

private theorem padPairData_polyTime :
    ComputableInPolyTime padPairData encPairs (encList encDemandData) := by
  let e := encList encDemandData
  let edges := snd encUnary e
  let bound := fst encUnary e
  let edge := snd encBool encDemandData
  let left := pairCounts_polyTime.comp (bound.prod (mapWith edge.fst' (const false) edges))
  let right := pairCounts_polyTime.comp (bound.prod (mapWith edge.snd' (const false) edges))
  exact listAppend' edges ((zip encUnary encUnary).comp
    ((deficitData_polyTime.comp left).prod (deficitData_polyTime.comp right)))

private theorem padPairData_eq (m : ℕ) (edges : PairEdges) :
    padPairData (m, edges.toList) = (padPairEdges m edges).toList := by
  let zero := Array.replicate m (0 : ℕ)
  let bump (counts : Array ℕ) (i : ℕ) := counts.modify i (· + 1)
  have left := foldl_arrayAgreement
    (step := fun s : Array ℕ × Array ℕ => fun (i, j) => (bump s.1 i, bump s.2 j))
    (project := Prod.fst) (step' := fun s (i, _) => bump s i)
    (fun _ _ => rfl) edges (zero, zero)
  have right := foldl_arrayAgreement
    (step := fun s : Array ℕ × Array ℕ => fun (i, j) => (bump s.1 i, bump s.2 j))
    (project := Prod.snd) (step' := fun s (_, j) => bump s j)
    (fun _ _ => rfl) edges (zero, zero)
  change (pairDegrees m edges).1 = _ at left
  change (pairDegrees m edges).2 = _ at right
  have sizeLeft : (pairDegrees m edges).1.size = m := by
    rw [left]
    simpa [zero, bump] using bumpFold_size Prod.fst edges.toList zero
  have sizeRight : (pairDegrees m edges).2.size = m := by
    rw [right]
    simpa [zero, bump] using bumpFold_size Prod.snd edges.toList zero
  simp only [padPairData, padPairEdges, Array.toList_append, pairCounts_eq, List.foldl_map]
  rw [← left, ← right, deficitData_eq _ _ sizeLeft, deficitData_eq _ _ sizeRight]

private abbrev IncidenceData := List (List ℕ)
private abbrev ColorData := List (Option Bool)
private abbrev encIncidence : IncidenceData ↪ List Bool := encList (encList encUnary)
private abbrev encColor : ColorData ↪ List Bool := encList (encSilentOption encBool)
private abbrev encMaybeBool : Option Bool ↪ List Bool := encSilentOption encBool

private def prependIncidence (table : IncidenceData) (i k : ℕ) : IncidenceData :=
  table.set i (k :: table.getD i [])

private theorem prependIncidence_eq (table : Array (List ℕ)) (i k : ℕ) :
    prependIncidence table.toList i k = (table.modify i (k :: ·)).toList := by
  rw [Array.toList_modify]
  change table.toList.set i (k :: table.toList.getD i []) = table.toList.modify i (k :: ·)
  generalize table.toList = xs
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons a tail ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.modify_succ_cons, List.set_cons_succ]
      exact congrArg (a :: ·) (ih i)

private def incidenceStep (m : ℕ) (table : IncidenceData) (item : DemandData × ℕ) :
    IncidenceData :=
  prependIncidence (prependIncidence table item.1.1 item.2) (m + item.1.2) item.2

private abbrev encEdgeOrdinal : (DemandData × ℕ) ↪ List Bool :=
  encProd encDemandData encUnary

private theorem incidenceStep_polyTime : ComputableInPolyTime
    (fun p : (ℕ × IncidenceData) × (DemandData × ℕ) => incidenceStep p.1.1 p.1.2 p.2)
    (encProd (encProd encUnary encIncidence) encEdgeOrdinal) encIncidence := by
  let ctx := fst (encProd encUnary encIncidence) encEdgeOrdinal
  let item := snd (encProd encUnary encIncidence) encEdgeOrdinal
  let first := item.fst'.fst'
  let second := unary_add' ctx.fst' item.fst'.snd'
  let edge := item.snd'
  let one := listSetWithInput (encList encUnary) ctx.snd' first
    (cons' edge (listGetDWithInput ctx.snd' first []))
  exact listSetWithInput (encList encUnary) one second
    (cons' edge (listGetDWithInput one second []))

private def incidenceData (p : PairInput) : IncidenceData :=
  p.2.zipIdx.foldl (incidenceStep p.1) (List.replicate (2 * p.1) [])

private theorem incidenceData_eq (m : ℕ) (edges : PairEdges) :
    incidenceData (m, edges.toList) = (pairIncidence m edges).toList := by
  unfold incidenceData pairIncidence
  have h := foldl_arrayAgreement
    (project := Array.toList)
    (step := fun table : Array (List ℕ) => fun ((i, j), k) =>
      (table.modify i (k :: ·)).modify (m + j) (k :: ·))
    (step' := incidenceStep m)
    (fun table item => by
      rcases item with ⟨⟨i, j⟩, k⟩
      change ((table.modify i (k :: ·)).modify (m + j) (k :: ·)).toList =
        prependIncidence (prependIncidence table.toList i k) (m + j) k
      rw [prependIncidence_eq, prependIncidence_eq])
    edges.zipIdx (Array.replicate (2 * m) [])
  simpa only [Array.toList_zipIdx, Array.toList_replicate] using h.symm

private def BoundedIncidence (rows cols ordinal : ℕ) (table : IncidenceData) : Prop :=
  table.length ≤ rows ∧ ∀ entries ∈ table, entries.length ≤ cols ∧ ∀ k ∈ entries, k ≤ ordinal

private theorem getD_from_list {α : Type} (l : List α) (i : ℕ) (fallback : α) :
    l.getD i fallback ∈ l ∨ l.getD i fallback = fallback := by
  by_cases h : i < l.length
  · left
    rw [← List.getElem_eq_getD (h := h) fallback]
    exact List.getElem_mem h
  · right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

private theorem BoundedIncidence.get {table : IncidenceData} {rows cols ordinal : ℕ}
    (h : BoundedIncidence rows cols ordinal table) (i : ℕ) :
    (table.getD i []).length ≤ cols ∧ ∀ k ∈ table.getD i [], k ≤ ordinal := by
  rcases getD_from_list table i [] with hm | he
  · exact h.2 _ hm
  · rw [he]
    simp

private theorem BoundedIncidence.prepend {table : IncidenceData} {rows cols ordinal i k : ℕ}
    (h : BoundedIncidence rows cols ordinal table) (hk : k ≤ ordinal) :
    BoundedIncidence rows (cols + 1) ordinal (prependIncidence table i k) := by
  refine ⟨by simpa [prependIncidence] using h.1, ?_⟩
  intro entries hMem
  rcases List.mem_or_eq_of_mem_set hMem with hOld | rfl
  · obtain ⟨hl, ht⟩ := h.2 _ hOld
    exact ⟨by omega, ht⟩
  · obtain ⟨hl, ht⟩ := h.get i
    refine ⟨by simpa using hl, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hRest
    · exact hk
    · exact ht r hRest

private theorem BoundedIncidence.encodedLength {table : IncidenceData} {rows cols ordinal : ℕ}
    (h : BoundedIncidence rows cols ordinal table) :
    (encIncidence table).length ≤ rows * (2 * (cols * (2 * ordinal + 1)) + 1) :=
  length_encList_le_mul (encList encUnary) h.1 fun entries hm =>
    length_encList_unary_le (h.2 entries hm).1 (h.2 entries hm).2

private theorem incidenceData_spec :
    ComputableInPolyTime incidenceData encPairs encIncidence ∧
    ∀ p, BoundedIncidence (2 * p.1) (2 * p.2.length) p.2.length (incidenceData p) := by
  let hm := fst encUnary (encList encDemandData)
  let he := snd encUnary (encList encDemandData)
  let hRows := unary_mul' (const 2) hm
  let hLen := (length_list encDemandData).comp he
  let hShape := unary_add' (unary_mul' (const 2) hLen) (const 1)
  let hSize := unary_mul' hRows
    (unary_add' (unary_mul' (const 2) (unary_mul' (unary_mul' (const 2) hLen) hShape)) (const 1))
  obtain ⟨hTime, hInv⟩ := foldlWith_spec hm ((zipIdx _).comp he)
    (replicate hRows (const [])) incidenceStep_polyTime
    (fun p xs table => BoundedIncidence (2 * p.1) (2 * xs.length) p.2.length table)
    (fun p => by simp [BoundedIncidence])
    (fun p pre table item hPrefix h => by
      have member : item ∈ p.2.zipIdx := hPrefix.subset (by simp)
      have ord : item.2 ≤ p.2.length := by
        have := (List.mem_zipIdx' member).1
        omega
      simpa [incidenceStep, Nat.mul_add, Nat.add_assoc] using (h.prepend ord).prepend ord)
    hSize.polyBounded
    (fun p pre table hp h => by
      have hLen := hp.length_le
      simp only [Function.comp_apply, List.length_zipIdx] at hLen
      have hb : BoundedIncidence (2 * p.1) (2 * p.2.length) p.2.length table :=
        ⟨h.1, fun row hRow => ⟨(h.2 row hRow).1.trans (Nat.mul_le_mul_left 2 hLen), (h.2 row hRow).2⟩⟩
      exact hb.encodedLength)
  exact ⟨hTime, by simpa only [incidenceData, Function.comp_apply, List.length_zipIdx] using hInv⟩

private def findAvailable (colors : ColorData) (entries : List ℕ) : Option (ℕ × ℕ) :=
  entries.zipIdx.find? fun item => (colors.getD item.1 none).isNone

private def takeUnusedData (colors : ColorData) (entries : List ℕ) : List ℕ × Option ℕ :=
  (findAvailable colors entries).elim ([], none) fun (edge, i) =>
    (entries.drop (i + 1), some edge)

private abbrev encNatPair : (ℕ × ℕ) ↪ List Bool := encProd encUnary encUnary
private abbrev encUnused : (List ℕ × Option ℕ) ↪ List Bool :=
  encProd (encList encUnary) (encSilentOption encUnary)

private theorem takeUnusedData_polyTime : ComputableInPolyTime
    (fun p : ColorData × List ℕ => takeUnusedData p.1 p.2)
    (encProd encColor (encList encUnary)) encUnused := by
  let eIn := encProd encColor (encList encUnary)
  let test := optionIsNone (listGetDWithInput (fst encColor encNatPair)
    (snd encColor encNatPair).fst' none)
  let found := findWith test (fst encColor (encList encUnary))
    ((zipIdx encUnary).comp (snd encColor (encList encUnary)))
  let ctx := fst eIn encNatPair
  let picked := snd eIn encNatPair
  let tail := listDropWithInput ctx.snd' (unary_add' picked.snd' (const 1))
  exact optionElimWithInput found (const ([], none))
    (tail.prod ((optionSome encUnary).comp picked.fst'))

private theorem findAvailable_cons_skip (colors : ColorData) (edge : ℕ) (rest : List ℕ)
    (h : (colors.getD edge none).isNone = false) :
    findAvailable colors (edge :: rest) =
      (findAvailable colors rest).map (fun (k, i) => (k, i + 1)) := by
  unfold findAvailable
  rw [List.zipIdx_cons]
  simp only [List.find?_cons, h]
  rw [List.zipIdx_succ, List.find?_map]
  rfl

private theorem takeUnusedData_eq (colors : Array (Option Bool)) (entries : List ℕ) :
    takeUnusedData colors.toList entries =
      ((takeUnused colors entries).1, (takeUnused colors entries).2.1) := by
  induction entries with
  | nil => rfl
  | cons edge rest ih =>
    cases h : (colors.getD edge none).isNone with
    | true =>
      have hl : (colors.toList.getD edge none).isNone = true := by simpa only [listGetD_toList] using h
      simp only [takeUnusedData, findAvailable, List.zipIdx_cons, List.find?_cons, hl, takeUnused,
        h, ite_true]
      rfl
    | false =>
      have hl : (colors.toList.getD edge none).isNone = false := by simpa only [listGetD_toList] using h
      simp only [takeUnused, h, Bool.false_eq_true, ite_false]
      rcases hr : takeUnused colors rest with ⟨remaining, picked, visits⟩
      rw [hr] at ih
      rw [← ih]
      unfold takeUnusedData
      rw [findAvailable_cons_skip _ _ _ hl]
      cases hf : findAvailable colors.toList rest with
      | none => rfl
      | some item =>
        rcases item with ⟨e, i⟩
        rfl

private theorem takeUnusedData_rest (colors : ColorData) (entries : List ℕ) :
    List.Sublist (takeUnusedData colors entries).1 entries := by
  unfold takeUnusedData
  cases findAvailable colors entries with
  | none => exact List.nil_sublist _
  | some item => exact (List.drop_sublist (item.2 + 1) entries)


private abbrev EulerData := IncidenceData × ColorData
private abbrev encEuler : EulerData ↪ List Bool := encProd encIncidence encColor
private abbrev Cursor := ℕ × Bool
private abbrev encCursor : Cursor ↪ List Bool := encProd encUnary encBool
private abbrev TrailData := EulerData × Option Cursor
private abbrev encTrail : TrailData ↪ List Bool := encProd encEuler (encSilentOption encCursor)

private def trailAtVertex (p : PairInput) (state : EulerData)
    (position : Cursor) : TrailData :=
  let (cursor, nextColor) := position
  let pick := takeUnusedData state.2 (state.1.getD cursor [])
  let incident := state.1.set cursor pick.1
  pick.2.elim ((incident, state.2), none) fun k =>
    let (i, j) := p.2.getD k (0, 0)
    let next := if cursor < p.1 then p.1 + j else i
    ((incident, state.2.set k (some nextColor)), some (next, !nextColor))

private def trailStep (p : PairInput) (state : TrailData) : TrailData :=
  state.2.elim state (trailAtVertex p state.1)

private theorem trailStep_polyTime : ComputableInPolyTime
    (fun p : PairInput × TrailData => trailStep p.1 p.2)
    (encProd encPairs encTrail) encTrail := by
  let eIn := encProd encPairs encTrail
  let eRun := encProd eIn encCursor
  let start := fst eIn encCursor
  let atVertex := snd eIn encCursor
  let entries := listGetDWithInput start.snd'.fst'.fst' atVertex.fst' []
  let pick := takeUnusedData_polyTime.comp (start.snd'.fst'.snd'.prod entries)
  let incident := listSetWithInput (encList encUnary) start.snd'.fst'.fst' atVertex.fst' pick.fst'
  let ePicked := encProd eRun encUnary
  let ctx := fst eRun encUnary
  let k := snd eRun encUnary
  let endpoints := listGetDWithInput ctx.fst'.fst'.snd' k (0, 0)
  let m := ctx.fst'.fst'.fst'
  let nc := ctx.snd'.snd'
  let next := ite_decide (unary_lt' ctx.snd'.fst' m) (unary_add' m endpoints.snd') endpoints.fst'
  let paint := listSetWithInput encMaybeBool ctx.fst'.snd'.fst'.snd' k
    ((optionSome encBool).comp nc)
  let body := ((incident.comp ctx).prod paint).prod
    ((optionSome encCursor).comp (next.prod (bool_not.comp nc)))
  have branch : ComputableInPolyTime
      (fun input : (PairInput × TrailData) × Cursor =>
        trailAtVertex input.1.1 input.1.2.1 input.2) eRun encTrail :=
    optionElimWithInput pick.snd' ((incident.prod start.snd'.fst'.snd').prod (const none)) body
  exact optionElimWithInput (snd encPairs encTrail).snd' (snd encPairs encTrail) branch

private def EulerState.asList (s : EulerState) : EulerData := (s.incident.toList, s.color.toList)

private theorem trailIter_stopped (p : PairInput) (fuel : ℕ) (state : EulerData) :
    (trailStep p)^[fuel] (state, none) = (state, none) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private theorem trailIter_eq (m : ℕ) (edges : PairEdges) (fuel cursor : ℕ) (nextColor : Bool)
    (state : EulerState) :
    (((trailStep (m, edges.toList))^[fuel]) (state.asList, some (cursor, nextColor))).1 =
      (colorTrail m edges fuel cursor nextColor state).asList := by
  induction fuel generalizing cursor nextColor state with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases ht : takeUnused state.color (state.incident.getD cursor []) with
    | mk rest tail =>
      rcases tail with ⟨optionEdge, visits⟩
      have hPick :
          takeUnusedData state.color.toList (state.incident.toList.getD cursor []) =
            (rest, optionEdge) := by
        simpa only [listGetD_toList, ht] using
          takeUnusedData_eq state.color (state.incident.toList.getD cursor [])
      cases optionEdge with
      | none =>
        have hStep : trailStep (m, edges.toList) (state.asList, some (cursor, nextColor)) =
            ((state.incident.toList.set cursor rest, state.color.toList), none) := by
          simp only [trailStep, trailAtVertex, EulerState.asList, Option.elim_some, hPick]
          rfl
        rw [hStep, trailIter_stopped]
        simp only [colorTrail, ht, EulerState.asList, Array.toList_setIfInBounds]
      | some k =>
        let next := if cursor < m then m + (edges.getD k (0, 0)).2 else (edges.getD k (0, 0)).1
        let updated : EulerState :=
          ⟨state.incident.setIfInBounds cursor rest, state.color.setIfInBounds k (some nextColor),
            state.inspected + visits⟩
        have hStep : trailStep (m, edges.toList) (state.asList, some (cursor, nextColor)) =
            (updated.asList, some (next, !nextColor)) := by
          simp only [trailStep, trailAtVertex, EulerState.asList, Option.elim_some, hPick,
            updated, next, Array.toList_setIfInBounds]
          simp only [listGetD_toList]
        rw [hStep, ih]
        simp only [colorTrail, ht]
        rfl

private theorem encodedElement_le {α : Type} (enc : α ↪ List Bool)
    {item : α} {items : List α} (h : item ∈ items) :
    (enc item).length ≤ (encList enc items).length := by
  induction items with
  | nil => contradiction
  | cons item' tail ih =>
    simp only [encList_cons, List.length_append, Cslib.Encoding.length_delimit]
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have hTail := ih hm
      omega

private theorem endpointBound (p : PairInput) (k : ℕ) :
    let e := p.2.getD k (0, 0)
    e.1 ≤ (encList encDemandData p.2).length ∧ e.2 ≤ (encList encDemandData p.2).length := by
  rcases getD_from_list p.2 k (0, 0) with h | h
  · have hEncoded := encodedElement_le encDemandData h
    simp only [encDemandData, Cslib.Encoding.length_encProd, encUnary_apply,
      List.length_replicate] at hEncoded
    dsimp only [encDemandData]
    omega
  · rw [h]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem BoundedIncidence.replace {table : IncidenceData} {rows cols ordinal cursor : ℕ}
    (h : BoundedIncidence rows cols ordinal table) {rest : List ℕ}
    (hRest : List.Sublist rest (table.getD cursor [])) :
    BoundedIncidence rows cols ordinal (table.set cursor rest) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro entries hMem
  rcases List.mem_or_eq_of_mem_set hMem with hOld | rfl
  · exact h.2 _ hOld
  · obtain ⟨hl, ht⟩ := h.get cursor
    exact ⟨hRest.length_le.trans hl, fun k hk => ht k (hRest.subset hk)⟩

private def BoundedTrail (rows cols ordinal colors cursor : ℕ) (state : TrailData) : Prop :=
  BoundedIncidence rows cols ordinal state.1.1 ∧ state.1.2.length ≤ colors ∧
    ∀ position, state.2 = some position → position.1 ≤ cursor

private theorem trailStep_bound (p : PairInput) (s : TrailData)
    {rows cols ordinal colors cursor : ℕ} (hCursor : p.1 + (encList encDemandData p.2).length ≤ cursor)
    (h : BoundedTrail rows cols ordinal colors cursor s) :
    BoundedTrail rows cols ordinal colors cursor (trailStep p s) := by
  rcases s with ⟨state, place⟩
  cases place with
  | none => exact h
  | some position =>
    obtain ⟨atVertex, nextColor⟩ := position
    let entries := state.1.getD atVertex []
    have keep := h.1.replace (takeUnusedData_rest state.2 entries)
    cases hp : takeUnusedData state.2 entries with
    | mk remaining edge =>
      change takeUnusedData state.2 (state.1.getD atVertex []) = _ at hp
      change BoundedIncidence _ _ _ (state.1.set atVertex (takeUnusedData state.2
        (state.1.getD atVertex [])).1) at keep
      rw [hp] at keep
      unfold trailStep trailAtVertex
      dsimp only [Prod.snd, Prod.fst, Option.elim_some]
      rw [hp]
      cases edge with
      | none => exact ⟨keep, h.2.1, by simp⟩
      | some k =>
        refine ⟨keep, by simpa using h.2.1, ?_⟩
        intro position hEq
        obtain rfl := Option.some.inj hEq |>.symm
        obtain ⟨hi, hj⟩ := endpointBound p k
        dsimp only
        split <;> omega


private def runTrail (p : PairInput) (fuel : ℕ) (position : Cursor) (state : EulerData) : EulerData :=
  (((trailStep p)^[fuel]) (state, some position)).1

private abbrev TrailInput := PairInput × ℕ × Cursor × EulerData
private abbrev encTrailInput : TrailInput ↪ List Bool :=
  encProd encPairs (encProd encUnary (encProd encCursor encEuler))

private theorem colorLength_le {colors : ColorData} {bound : ℕ} (h : colors.length ≤ bound) :
    (encColor colors).length ≤ 5 * bound := by
  have hb := length_encList_le_mul encMaybeBool h
    (fun elem _ => length_encOption_le encBool (b := 1) (o := elem) (by simp))
  simpa [encColor, encMaybeBool, Nat.mul_comm] using hb

private theorem boundedIncidence_of_encoding (table : IncidenceData) :
    let n := (encIncidence table).length
    BoundedIncidence n n n table := by
  refine ⟨length_le_length_encList _ _, ?_⟩
  intro row hm
  have hs := encodedElement_le (encList encUnary) hm
  refine ⟨(length_le_length_encList _ _).trans hs, ?_⟩
  intro i hi
  have hEntry := encodedElement_le encUnary hi
  simp only [encUnary_apply, List.length_replicate] at hEntry
  exact hEntry.trans hs

private theorem trailLength_le {state : TrailData} {rows cols ordinal colors cursor : ℕ}
    (h : BoundedTrail rows cols ordinal colors cursor state) :
    (encTrail state).length ≤ 4 * (rows * (2 * (cols * (2 * ordinal + 1)) + 1)) +
      10 * colors + 2 * cursor + 6 := by
  have hi := h.1.encodedLength
  have hc := colorLength_le h.2.1
  have hp := length_encOption_le encCursor (b := 2 * cursor + 2)
    (o := state.2) fun position he => by
      have hb := h.2.2 position he
      simp only [encCursor, Cslib.Encoding.length_encProd, encUnary_apply,
        List.length_replicate, encBool_apply, List.length_cons, List.length_nil]
      omega
  simp only [encTrail, encEuler, Cslib.Encoding.length_encProd]
  omega

private theorem runTrail_preserves (p : PairInput) (fuel : ℕ) (position : Cursor)
    (state : EulerData) {rows cols ordinal colors : ℕ}
    (hInc : BoundedIncidence rows cols ordinal state.1) (hColors : state.2.length ≤ colors) :
    BoundedIncidence rows cols ordinal (runTrail p fuel position state).1 ∧
      (runTrail p fuel position state).2.length ≤ colors := by
  let bound := p.1 + (encList encDemandData p.2).length + position.1
  have h : BoundedTrail rows cols ordinal colors bound
      ((trailStep p)^[fuel] (state, some position)) := by
    induction fuel with
    | zero => exact ⟨hInc, hColors, fun x hx => by
        obtain rfl := Option.some.inj hx
        dsimp [bound]
        omega⟩
    | succ fuel ih =>
      rw [Function.iterate_succ_apply']
      exact trailStep_bound _ _ (by dsimp [bound]; omega) ih
  exact ⟨h.1, h.2.1⟩

private theorem runTrail_polyTime :
    ComputableInPolyTime (fun p : TrailInput => runTrail p.1 p.2.1 p.2.2.1 p.2.2.2)
      encTrailInput encEuler := by
  let hPairs := fst encPairs (encProd encUnary (encProd encCursor encEuler))
  let hRest := snd encPairs (encProd encUnary (encProd encCursor encEuler))
  let hState := hRest.snd'.snd'
  let hPosition := hRest.snd'.fst'
  let hRows := (length_list (encList encUnary)).comp hState.fst'
  let hOrdinal := (encoding_length encIncidence).comp hState.fst'
  let hColors := (length_list encMaybeBool).comp hState.snd'
  let hCursor := unary_add'
    (unary_add' hPairs.fst' ((encoding_length (encList encDemandData)).comp hPairs.snd')) hPosition.fst'
  let hIncBits := unary_mul' hRows (unary_add' (unary_mul' (const 2)
    (unary_mul' hOrdinal (unary_add' (unary_mul' (const 2) hOrdinal) (const 1)))) (const 1))
  let hSize := unary_add' (unary_add' (unary_mul' (const 4) hIncBits) (unary_mul' (const 10) hColors))
    (unary_add' (unary_mul' (const 2) hCursor) (const 6))
  have hTime := (iterateWith_spec hPairs hRest.fst'
    (hState.prod ((optionSome encCursor).comp hPosition)) trailStep_polyTime
    (fun p _ state => BoundedTrail p.2.2.2.1.length
      (encIncidence p.2.2.2.1).length (encIncidence p.2.2.2.1).length p.2.2.2.2.length
      (p.1.1 + (encList encDemandData p.1.2).length + p.2.2.1.1) state)
    (fun p => by
      have hInc := boundedIncidence_of_encoding p.2.2.2.1
      refine ⟨⟨le_rfl, hInc.2⟩, le_rfl, ?_⟩
      intro xy hxy
      obtain rfl := Option.some.inj hxy
      dsimp only
      omega)
    (fun p _ state _ h => trailStep_bound p.1 state (by omega) h)
    hSize.polyBounded
    (fun _ _ _ _ h => by
      have hb := trailLength_le h
      dsimp only [Function.comp_apply, Prod.fst, Prod.snd, encoding_length] at *
      omega)).1
  exact hTime.fst'

private def splitEvenData (p : PairInput) : ColorData :=
  let start := (incidenceData p, List.replicate p.2.length none)
  ((List.range (2 * p.1)).foldl
    (fun state cursor => runTrail p (p.2.length + 1) (cursor, false) state) start).2

private theorem splitEvenData_eq (m : ℕ) (edges : PairEdges) :
    splitEvenData (m, edges.toList) = (splitEven m edges).1.toList := by
  unfold splitEvenData splitEven
  have fold (xs : List ℕ) (s : EulerState) :
      (xs.foldl (fun state cursor =>
        runTrail (m, edges.toList) (edges.toList.length + 1) (cursor, false) state) s.asList) =
        (xs.foldl (fun state cursor => colorTrail m edges (edges.size + 1) cursor false state) s).asList := by
    induction xs generalizing s with
    | nil => rfl
    | cons cursor tail ih =>
      have step := trailIter_eq m edges (edges.size + 1) cursor false s
      have first : runTrail (m, edges.toList) (edges.toList.length + 1) (cursor, false) s.asList =
          (colorTrail m edges (edges.size + 1) cursor false s).asList := by
        simpa only [runTrail, Array.length_toList] using step
      rw [List.foldl_cons, List.foldl_cons, first, ih]
  rw [incidenceData_eq]
  have start : ((pairIncidence m edges).toList, List.replicate edges.toList.length none) =
      (EulerState.mk (pairIncidence m edges) (Array.replicate edges.size none) 0).asList := by
    simp [EulerState.asList]
  rw [start]
  dsimp only
  rw [fold]
  rfl

private theorem splitEvenData_polyTime : ComputableInPolyTime splitEvenData encPairs encColor := by
  let hm := fst encUnary (encList encDemandData)
  let he := snd encUnary (encList encDemandData)
  let hRows := unary_mul' (const 2) hm
  let hLen := (length_list encDemandData).comp he
  let hInit : ComputableInPolyTime
      (fun p : PairInput => (incidenceData p, List.replicate p.2.length none)) encPairs encEuler :=
    incidenceData_spec.1.prod (replicate hLen (const (encOut := encMaybeBool) none))
  let hP := (fst (encProd encPairs encEuler) encUnary).fst'
  let hData := (fst (encProd encPairs encEuler) encUnary).snd'
  let hCursor := snd (encProd encPairs encEuler) encUnary
  let hFuel := unary_add' ((length_list encDemandData).comp hP.snd') (const 1)
  let hStep := runTrail_polyTime.comp
    (hP.prod (hFuel.prod ((hCursor.prod (const false)).prod hData)))
  let hIncBits := unary_mul' hRows (unary_add' (unary_mul' (const 2)
    (unary_mul' (unary_mul' (const 2) hLen) (unary_add' (unary_mul' (const 2) hLen) (const 1))))
    (const 1))
  let hSize := unary_add' (unary_mul' (const 2) hIncBits)
    (unary_add' (unary_mul' (const 5) hLen) (const 1))
  have ht := foldlWith_inv (step := fun p state cursor =>
    runTrail p (p.2.length + 1) (cursor, false) state) id' (range.comp hRows) hInit hStep
    (fun p state => BoundedIncidence (2 * p.1) (2 * p.2.length) p.2.length state.1 ∧
      state.2.length ≤ p.2.length)
    (fun p => ⟨incidenceData_spec.2 p, by simp⟩)
    (fun p state cursor _ h => runTrail_preserves p _ (cursor, false) state h.1 h.2)
    hSize.polyBounded (fun _ _ h => by
      have hi := h.1.encodedLength
      have hc := colorLength_le h.2
      simp only [encEuler, Cslib.Encoding.length_encProd, Function.comp_apply] at *
      omega)
  exact ht.snd'


private def colorPartData (padded : List DemandData) (colors : ColorData) (child : Bool) :
    List (DemandData × ℕ) :=
  padded.zipIdx.filter fun (_, i) => colors.getD i none == some child

private abbrev PartInput := List DemandData × ColorData × Bool
private abbrev encPart : PartInput ↪ List Bool :=
  encProd (encList encDemandData) (encProd encColor encBool)

private theorem colorPartData_polyTime :
    ComputableInPolyTime (fun p : PartInput => colorPartData p.1 p.2.1 p.2.2)
      encPart (encList encEdgeOrdinal) := by
  let ctx := fst encPart encEdgeOrdinal
  let item := snd encPart encEdgeOrdinal
  let color := listGetDWithInput ctx.snd'.fst' item.snd' none
  let child := (optionSome encBool).comp ctx.snd'.snd'
  have hEq : ComputableInPolyTime (fun p : Option Bool × Option Bool => p.1 == p.2)
      (encProd encMaybeBool encMaybeBool) encBool := of_finite _
  exact filterWith (hEq.comp (color.prod child)) id'
    ((zipIdx encDemandData).comp (fst (encList encDemandData) (encProd encColor encBool)))

private theorem colorPartData_eq (padded : PairEdges) (colors : Array (Option Bool)) (child : Bool) :
    colorPartData padded.toList colors.toList child = (colorPart padded colors child).toList := by
  simp only [colorPartData, colorPart, Array.toList_filter, Array.toList_zipIdx, listGetD_toList]

private def writeChildColor (info : ColorData × Bool) (colors : List ℕ)
    (item : (DemandData × ℕ) × ℕ) : List ℕ :=
  let port := (info.1.getD item.2 none).getD false
  colors.set item.1.2 (2 * info.2.toNat + port.toNat)

private abbrev encColorWrite : ((DemandData × ℕ) × ℕ) ↪ List Bool :=
  encProd encEdgeOrdinal encUnary
private abbrev encPaint : (ColorData × Bool) ↪ List Bool := encProd encColor encBool

private theorem writeChildColor_polyTime :
    ComputableInPolyTime
      (fun p : ((ColorData × Bool) × List ℕ) × ((DemandData × ℕ) × ℕ) =>
        writeChildColor p.1.1 p.1.2 p.2)
      (encProd (encProd encPaint (encList encUnary)) encColorWrite) (encList encUnary) := by
  let ctx := fst (encProd encPaint (encList encUnary)) encColorWrite
  let item := snd (encProd encPaint (encList encUnary)) encColorWrite
  let port := optionGetDWithInput (listGetDWithInput ctx.fst'.fst' item.snd' none) (const false)
  let child := ctx.fst'.snd'
  have hNat : ComputableInPolyTime Bool.toNat encBool encUnary := of_finite _
  exact listSetWithInput encUnary ctx.snd' item.fst'.snd'
    (unary_add' (unary_mul' (const 2) (hNat.comp child)) (hNat.comp port))

private theorem writeChildColor_bound (info : ColorData × Bool) (colors : List ℕ)
    (item : (DemandData × ℕ) × ℕ) {cap : ℕ} (hCap : 3 ≤ cap)
    (hColors : ∀ value ∈ colors, value ≤ cap) :
    ∀ value ∈ writeChildColor info colors item, value ≤ cap := by
  intro value hm
  rcases List.mem_or_eq_of_mem_set hm with hOld | rfl
  · exact hColors value hOld
  · exact (show ∀ a b : Bool, 2 * a.toNat + b.toNat ≤ 3 from by decide) _ _ |>.trans hCap

private def colorChildData (m : ℕ) (input : PartInput) (colors : List ℕ) : List ℕ :=
  let part := colorPartData input.1 input.2.1 input.2.2
  let last := splitEvenData (m, part.map Prod.fst)
  part.zipIdx.foldl (writeChildColor (last, input.2.2)) colors

private abbrev ChildInput := ℕ × PartInput × List ℕ
private abbrev encChild : ChildInput ↪ List Bool :=
  encProd encUnary (encProd encPart (encList encUnary))

private theorem colorChildData_polyTime :
    ComputableInPolyTime (fun p : ChildInput => colorChildData p.1 p.2.1 p.2.2)
      encChild (encList encUnary) := by
  let hm := fst encUnary (encProd encPart (encList encUnary))
  let hRest := snd encUnary (encProd encPart (encList encUnary))
  let hPart := colorPartData_polyTime.comp hRest.fst'
  let hMember := (snd encBool encEdgeOrdinal).fst'
  let hLast := splitEvenData_polyTime.comp (hm.prod (mapWith hMember (const false) hPart))
  let hColors := hRest.snd'
  let hColorCount := (length_list encUnary).comp hColors
  let hValue := unary_add' ((encoding_length (encList encUnary)).comp hColors) (const 3)
  let hSize := unary_mul' hColorCount (unary_add' (unary_mul' (const 2) hValue) (const 1))
  exact foldlWith_inv (hLast.prod hRest.fst'.snd'.snd')
    ((zipIdx encEdgeOrdinal).comp hPart) hColors writeChildColor_polyTime
    (fun p state => state.length ≤ p.2.2.length ∧
      ∀ v ∈ state, v ≤ (encList encUnary p.2.2).length + 3)
    (fun p => ⟨le_rfl, fun v h => by
      have hv := encodedElement_le encUnary h
      simp only [encUnary_apply, List.length_replicate] at hv
      omega⟩)
    (fun p state item _ h => ⟨by simpa [writeChildColor] using h.1,
      writeChildColor_bound _ _ item (by omega) h.2⟩)
    hSize.polyBounded (fun _ _ h => length_encList_unary_le h.1 h.2)

private theorem colorChildData_eq (m : ℕ) (padded : PairEdges) (firstColor : Array (Option Bool))
    (child : Bool) (colors : Array ℕ) :
    colorChildData m (padded.toList, firstColor.toList, child) colors.toList =
      (colorChild m padded firstColor child colors).1.toList := by
  unfold colorChildData colorChild
  simp only [colorPartData_eq]
  let part := colorPart padded firstColor child
  have last :
      splitEvenData (m, part.toList.map Prod.fst) = (splitEven m (part.map Prod.fst)).1.toList := by
    rw [← Array.toList_map, splitEvenData_eq]
  rw [last]
  have h := foldl_arrayAgreement
    (project := Array.toList)
    (step := fun (colors : Array ℕ) (item : (DemandData × ℕ) × ℕ) =>
      let port := ((splitEven m (part.map Prod.fst)).1.getD item.2 none).getD false
      colors.setIfInBounds item.1.2 (2 * child.toNat + port.toNat))
    (step' := writeChildColor ((splitEven m (part.map Prod.fst)).1.toList, child))
    (fun xs item => by simp only [writeChildColor, listGetD_toList, Array.toList_setIfInBounds])
    part.zipIdx colors
  exact (by simpa only [Array.toList_zipIdx] using h.symm)

/-- The compiler's deterministic Euler partition and its two child partitions,
with the edge ordinals and list ordering of the frozen array implementation. -/
def colorPairsData (p : ℕ × List DemandData) : List ℕ :=
  let padded := padPairData p
  let first := splitEvenData (p.1, padded)
  let low := colorChildData p.1 (padded, first, false) (List.replicate p.2.length 0)
  colorChildData p.1 (padded, first, true) low

theorem colorPairsData_polyTime : ComputableInPolyTime colorPairsData
    (encProd encUnary (encList encDemandData)) (encList encUnary) := by
  let hm := fst encUnary (encList encDemandData)
  let he := snd encUnary (encList encDemandData)
  have hFirst : ComputableInPolyTime (fun p : PairInput => splitEvenData (p.1, padPairData p))
      encPairs encColor :=
    splitEvenData_polyTime.comp (hm.prod padPairData_polyTime)
  have hPart (child : Bool) : ComputableInPolyTime
      (fun p : PairInput => (padPairData p, splitEvenData (p.1, padPairData p), child))
      encPairs encPart := padPairData_polyTime.prod (hFirst.prod (const child))
  have hZero : ComputableInPolyTime (fun p : PairInput => List.replicate p.2.length 0)
      encPairs (encList encUnary) :=
    replicate ((length_list encDemandData).comp he) (const 0)
  have hInputLow : ComputableInPolyTime
      (fun p : PairInput => (p.1, (padPairData p, splitEvenData (p.1, padPairData p), false),
        List.replicate p.2.length 0)) encPairs encChild :=
    hm.prod ((hPart false).prod hZero)
  let hLow := colorChildData_polyTime.comp hInputLow
  let hInputHigh := hm.prod ((hPart true).prod hLow)
  have result := colorChildData_polyTime.comp hInputHigh
  exact result.of_enc_eq fun p => by rfl

theorem colorPairsData_eq (m : ℕ) (edges : PairEdges) :
    colorPairsData (m, edges.toList) = (colorPairs m edges).1.toList := by
  simp only [colorPairsData, padPairData_eq, splitEvenData_eq, colorPairs, Array.length_toList,
    ← Array.toList_replicate, colorChildData_eq]

end Obfuscation.Routing

end
