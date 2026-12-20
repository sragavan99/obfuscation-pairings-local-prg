module

public import Obfuscation.Lib.Routing.LayoutTimeEmissionPlacement
public import Obfuscation.Lib.Routing.NetworkTimeEdges
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
Outside Lean: cslib-frontier's multi-tape `Complexity.PolyTime.List`
(`mapWith`, `listGetDWithInput`, `reencodeList`, `range`),
`.Prefix` (`findIdxWithInput`), `.Nat` (`unary_mul'`, `unary_add'`),
`.Plain` (`encoding_comp`), `Internal.PolyTimeOptionPrimitives` (`optionElimWithInput`),
`Internal.PolyTimeNatFrontends` (`unary_to_binary`) and `Foundations.Data.List.Blocks`
(`List.flatMap_range_mul`).
Uses `Mathlib.Data.List.GetD` (`List.getD_map`) and Lean's
`List.findIdx_eq`, `List.Nodup.getElem_inj` and `Array.getD_eq_getD_getElem?`.

Checks that the routed predecessor array and the placed computation cells
serialize to the compiler's selected and complete layouts, in position
number order with the final output copy addresses.
-/

public section

namespace Obfuscation.Routing

open Obfuscation.Universal (allocateSites)
open NetworkTime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private abbrev EmitContext := Dimensions × List PlacementRecord × List (Option ℕ)

abbrev encPrevious : List (Option ℕ) ↪ List Bool := encList (encSilentOption encUnary)

private abbrev encEmitContext : EmitContext ↪ List Bool :=
  encProd encDimensions (encProd (encList encPlacementRecord) encPrevious)

private def predecessorOrdinal (dims : Dimensions) (number source : ℕ) : ℕ :=
  (numberedPredecessors (dims, number)).findIdx fun edge => edge.1 == source

private theorem predecessorOrdinal_polyTime :
    ComputableInPolyTime (fun p : (Dimensions × ℕ) × ℕ => predecessorOrdinal p.1.1 p.1.2 p.2)
      (encProd (encProd encDimensions encUnary) encUnary) encUnary := by
  let e := encProd encDimensions encUnary
  let en := encProd e encUnary
  let preds := numberedPredecessors_polyTime.comp (fst e encUnary)
  let source := snd e encUnary
  let x := fst en encIncident
  let label := (snd en encIncident).fst'
  exact findIdxWithInput preds (beq label (unary_to_binary.comp (source.comp x)))

private theorem predecessorOrdinal_eq {q : ℕ} {u v : Position q} {g : Gate v} (copy : CopyGate u g) :
    predecessorOrdinal (bM q, siteCount q) v.number.val u.number.val =
      (g.inputs ⟨0, by rw [copy.one]; decide⟩).val := by
  let i : Fin g.arity := ⟨0, by rw [copy.one]; decide⟩
  let j := g.inputs i
  have hit : ((predecessors v).get j).position = u := copy.reads i
  unfold predecessorOrdinal
  rw [numberedPredecessors_eq, List.findIdx_map]
  refine (List.findIdx_eq j.isLt).mpr ⟨?_, ?_⟩
  · change (((predecessors v).get j).position.number.val == u.number.val) = true
    rw [hit, beq_self_eq_true]
  · intro k hk
    let hs := hk.trans j.isLt
    change (((predecessors v)[k]'hs).position.number.val == u.number.val) = false
    apply beq_eq_false_iff_ne.mpr
    intro same
    have atK : ((predecessors v)[k]'hs).position = u :=
      Position.number_injective (Fin.ext same)
    have hk' : k < ((predecessors v).map Incident.position).length := by simpa using hs
    have hj' : j.val < ((predecessors v).map Incident.position).length := by simp
    have eq : k = j.val := ((predecessors_ports v).getElem_inj (hi := hk') (hj := hj')).mp (by
      rw [List.getElem_map, List.getElem_map]
      exact atK.trans hit.symm)
    exact (Nat.ne_of_lt hk) eq

private theorem copyData_eq {q N : ℕ} {u v : Position q} {g : Gate v} (copy : CopyGate u g) :
    (Cell.gate g : Cell N v).asLayoutData =
      copyCellData ((g.inputs ⟨0, by rw [copy.one]; decide⟩).val) := by
  let i : Fin g.arity := ⟨0, by rw [copy.one]; decide⟩
  have hArgs : (List.ofFn fun j => (g.inputs j).val) = [(g.inputs i).val] := by
    apply List.ext_getElem
    · simp [copy.one]
    · intro j _ hj
      obtain rfl : j = 0 := by simpa using hj
      simp [i]
  have hCount : 2 ^ g.arity = 2 := by rw [copy.one]; rfl
  simp only [Cell.asLayoutData, hArgs, hCount]
  change gateCellData [(g.inputs i).val] [g.table (fun j => (0 : ℕ).testBit j.val),
      g.table (fun j => (1 : ℕ).testBit j.val)] = copyCellData (g.inputs i).val
  rw [copy.table, copy.table]
  simp

private def selectedData (ctx : EmitContext) (number : ℕ) : LayoutCellData :=
  (ctx.2.2.getD number none).elim (placedCellData ctx.2.1 ctx.1.2 number)
    (fun source => copyCellData (predecessorOrdinal ctx.1 number source))

private theorem selectedData_polyTime :
    ComputableInPolyTime (fun p : EmitContext × ℕ => selectedData p.1 p.2)
      (encProd encEmitContext encUnary) encLayoutCellData := by
  let ctx := fst encEmitContext encUnary
  let number := snd encEmitContext encUnary
  let next := listGetDWithInput ctx.snd'.snd' number none
  let defaultData := placedCellData_polyTime.comp (ctx.snd'.fst'.prod (ctx.fst'.snd'.prod number))
  let e := encProd encEmitContext encUnary
  let input := fst e encUnary
  let ordinal := predecessorOrdinal_polyTime.comp
    (((ctx.fst'.comp input).prod (number.comp input)).prod (snd e encUnary))
  exact optionElimWithInput next defaultData
    ((const 3).prod ((const 0).prod ((cons' ordinal (const [])).prod (const [false, true]))))

private def previousNumbers {q : ℕ} (routing : PortRouting q) : List (Option ℕ) :=
  routing.previous.toList.map (Option.map fun v => v.number.val)

private theorem previousNumbers_getD {q : ℕ} (routing : PortRouting q) (number : ℕ) :
    (previousNumbers routing).getD number none =
      (routing.previous.getD number none).map (fun v => v.number.val) := by
  unfold previousNumbers
  rw [show (none : Option ℕ) = (none : Option (Position q)).map (fun v => v.number.val) from rfl,
    List.getD_map]
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

private theorem selectedData_eq {q N o : ℕ} {C : NormalCircuit N o} {plan : PlacementPlan q C}
    {cells : CellArray q N} {routing : PortRouting q} {v : Position q} {cell : Cell N v}
    (allocated : allocateSites C.sourceCount C.demands = (plan.occupied, plan.locations))
    (placed : PlacementCells plan cells) (materialized : CellMaterialized cells routing v cell) :
    selectedData ((bM q, siteCount q), placementRecords (siteCount q) C.asData, previousNumbers routing)
      v.number.val = cell.asLayoutData := by
  have lookup := previousNumbers_getD routing v.number.val
  unfold CellMaterialized at materialized
  unfold selectedData
  change ((previousNumbers routing).getD v.number.val none).elim _ _ = _
  rw [lookup]
  cases prev : routing.previous.getD v.number.val none with
  | none =>
    rw [prev] at materialized
    subst cell
    exact placedCellData_eq allocated placed v
  | some u =>
    rw [prev] at materialized
    obtain ⟨g, rfl, copy⟩ := materialized
    change copyCellData (predecessorOrdinal (bM q, siteCount q) v.number.val u.number.val) = _
    rw [predecessorOrdinal_eq copy, copyData_eq copy]

private def vertexCount (dims : Dimensions) : ℕ := (1 + 4 * dims.1) * dims.2

private theorem vertexCount_polyTime : ComputableInPolyTime vertexCount encDimensions encUnary :=
  unary_mul' (unary_add' (const 1) (unary_mul' (const 4) (fst encUnary encUnary))) (snd encUnary encUnary)

private theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  exact (List.ofFn_eq_map).symm.trans (ofFn_val_eq_range n)

private theorem trackNumbers_eq (q : ℕ) :
    (tracks q).map (fun t => t.number.val) = List.range (D q) := by
  let width := bM q
  have hRange : List.range 4 = [0, 1, 2, 3] := rfl
  have tail :
      (List.finRange width).flatMap (fun r => [1 + 4 * r.val, 1 + 4 * r.val + 1,
          3 + 4 * r.val, 3 + 4 * r.val + 1]) =
        (List.range (width * 4)).map (1 + ·) := by
    rw [← List.flatMap_range_mul]
    rw [← finRange_values width]
    simp only [List.flatMap_map, List.map_flatMap, hRange, List.map_cons, List.map_nil]
    congr 1
    funext r
    have h : r.val * 4 = 4 * r.val := Nat.mul_comm ..
    rw [h]
    have h1 : 1 + 4 * r.val + 1 = 1 + (4 * r.val + 1) := by omega
    have h2 : 3 + 4 * r.val = 1 + (4 * r.val + 2) := by omega
    simp [h1, h2]
    omega
  unfold tracks
  rw [List.map_cons, List.map_flatMap]
  change 0 :: (List.finRange width).flatMap (fun r => [1 + 4 * r.val, 1 + 4 * r.val + 1,
    3 + 4 * r.val, 3 + 4 * r.val + 1]) = _
  rw [tail, show D q = 1 + width * 4 by simp [D, width, Nat.mul_comm],
    List.range_add]
  rfl

private theorem positionNumbers_eq (q : ℕ) :
    (positions q).map (fun v => v.number.val) = List.range (vertexCount (bM q, siteCount q)) := by
  unfold positions
  simp only [List.map_flatMap, List.map_map, Function.comp_def, Position.number]
  have ranges (t : Track q) :
      (List.finRange (siteCount q)).map (fun x => t.number.val * siteCount q + x.val) =
      (List.range (siteCount q)).map (fun x => t.number.val * siteCount q + x) := by
    rw [← finRange_values (siteCount q), List.map_map]
    rfl
  simp_rw [ranges]
  rw [show vertexCount (bM q, siteCount q) = D q * siteCount q from rfl,
    ← List.flatMap_range_mul, ← trackNumbers_eq, List.flatMap_map]

private def emitCellWord (full : Bool) (ctx : EmitContext) (number : ℕ) : List Bool :=
  let data := selectedData ctx number
  encodedLayoutCell (if full then completeLayoutData (numberedPredecessors (ctx.1, number)).length data
    else data)

private theorem emitCellWord_polyTime (full : Bool) :
    ComputableInPolyTime (fun p : EmitContext × ℕ => emitCellWord full p.1 p.2)
      (encProd encEmitContext encUnary) encBits := by
  let ctx := fst encEmitContext encUnary
  let n := snd encEmitContext encUnary
  let degree := length_list' (numberedPredecessors_polyTime.comp (ctx.fst'.prod n))
  cases full
  · exact encodedLayoutCell_polyTime.comp selectedData_polyTime
  · exact encodedLayoutCell_polyTime.comp (completeLayoutData_polyTime.comp (degree.prod selectedData_polyTime))

private def emitCells (full : Bool) (ctx : EmitContext) : List (List Bool) :=
  (List.range (vertexCount ctx.1)).map (emitCellWord full ctx)

private theorem emitCells_polyTime (full : Bool) :
    ComputableInPolyTime (emitCells full) encEmitContext (encList encBits) :=
  mapWith (emitCellWord_polyTime full) id'
    (range.comp (vertexCount_polyTime.comp (fst encDimensions (encProd (encList encPlacementRecord) encPrevious))))

private abbrev encLayout : (List (List Bool) × List ℕ) ↪ List Bool :=
  encProd (encList encBits) (encList encNat)

abbrev LayoutEmissionInput := Dimensions × NormalLayoutCode × List (Option ℕ)

abbrev encLayoutEmissionInput : LayoutEmissionInput ↪ List Bool :=
  encProd encDimensions (encProd encUnaryLayoutCode encPrevious)

/-- Serialize the full layout pair, in the same selected-then-complete order as the compiler. -/
def emitLayoutWord (p : LayoutEmissionInput) : List Bool :=
  let ctx := (p.1, placementRecords p.1.2 p.2.1, p.2.2)
  let out := layoutOutputNumbers p.1.2 p.2.1.2.2.length
  encProd encBits encBits (encLayout (emitCells false ctx, out), encLayout (emitCells true ctx, out))

theorem emitLayoutWord_polyTime : ComputableInPolyTime emitLayoutWord encLayoutEmissionInput encBits := by
  let dims := fst encDimensions (encProd encUnaryLayoutCode encPrevious)
  let payload := snd encDimensions (encProd encUnaryLayoutCode encPrevious)
  let code := payload.fst'
  let ctx := dims.prod ((placementRecords_polyTime.comp (dims.snd'.prod code)).prod payload.snd')
  let out := reencodeList (layoutOutputNumbers_polyTime.comp
    (dims.snd'.prod (length_list' code.snd'.snd'))) unary_to_binary
  have half (full : Bool) :
      ComputableInPolyTime (fun p : LayoutEmissionInput =>
        encLayout (emitCells full (p.1, placementRecords p.1.2 p.2.1, p.2.2),
          layoutOutputNumbers p.1.2 p.2.1.2.2.length)) encLayoutEmissionInput encBits :=
    encoding_comp (((emitCells_polyTime full).comp ctx).prod out)
  exact encoding_comp ((half false).prod (half true))

/-- The bounded machine emission agrees with the actual materialized cells and output copies. -/
theorem emitLayoutWord_eq {q N o : ℕ} {C : NormalCircuit N o} {plan : PlacementPlan q C}
    {cells : CellArray q N} {routing : PortRouting q} {compiled : Compilation q N o}
    (positive : 0 < q)
    (allocated : allocateSites C.sourceCount C.demands = (plan.occupied, plan.locations))
    (placed : PlacementCells plan cells)
    (materialized : ∀ v, CellMaterialized cells routing v (compiled.selected.cell v))
    (completed : ∀ v, compiled.complete.cell v = completeCell (compiled.selected.cell v))
    (selectedOutput : compiled.selected.output = outputPosition plan.fits)
    (completeOutput : compiled.complete.output = outputPosition plan.fits) :
    emitLayoutWord ((bM q, siteCount q), C.asData, routing.previous.toList.map (Option.map fun v => v.number.val)) =
      compilationWord compiled := by
  let ctx : EmitContext := ((bM q, siteCount q), placementRecords (siteCount q) C.asData, previousNumbers routing)
  have selected (v : Position q) :
      emitCellWord false ctx v.number.val = (compiled.selected.cell v).word := by
    unfold emitCellWord
    rw [show selectedData ctx v.number.val = (compiled.selected.cell v).asLayoutData from
      selectedData_eq allocated placed (materialized v)]
    exact encodedLayoutCell_eq _
  have full (v : Position q) : emitCellWord true ctx v.number.val = (compiled.complete.cell v).word := by
    unfold emitCellWord
    simp only [ite_true]
    rw [show selectedData ctx v.number.val = (compiled.selected.cell v).asLayoutData from
      selectedData_eq allocated placed (materialized v)]
    rw [show numberedPredecessors (ctx.1, v.number.val) = _ from numberedPredecessors_eq v,
      List.length_map, completeLayoutData_eq _ (degree_table positive v).2.2.1,
      encodedLayoutCell_eq, completed]
  unfold emitLayoutWord compilationWord
  change encProd encBits encBits
    (encLayout (emitCells false ctx, _), encLayout (emitCells true ctx, _)) = _
  have width : C.asData.2.2.length = o := by simp [NormalCircuit.asData]
  have reorder (flag : Bool) :
      emitCells flag ctx = (positions q).map (fun v => emitCellWord flag ctx v.number.val) := by
    unfold emitCells
    rw [show ctx.1 = (bM q, siteCount q) from rfl, ← positionNumbers_eq, List.map_map]
    rfl
  simp only [layoutWord, width, layoutOutputNumbers_eq plan.fits, reorder, selected, full,
    selectedOutput, completeOutput]

end Obfuscation.Routing

end
