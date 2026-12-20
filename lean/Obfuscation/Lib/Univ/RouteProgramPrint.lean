module

public import Obfuscation.Lib.Univ.RouteDemandData
public import Obfuscation.Lib.Univ.ProgramPrint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

@[expose] public section

namespace Obfuscation.Universal

open Obfuscation
open Cslib.Circuits.Boolean.UpperBounds (benesRoute benesSwitchCount)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def outerInputWord (half : ℕ) (tab : PermTable) : List Bool :=
  (List.range half).map fun j => routeColor half tab (tab.2.getD j 0)

def outerOutputWord (half : ℕ) (tab : PermTable) : List Bool :=
  (List.range half).map (routeColor half tab)

private theorem outerInputWord_polyTime :
    ComputableInPolyTime (fun p : ℕ × PermTable => outerInputWord p.1 p.2)
      (encProd encUnary encPermTable) encTableBits := by
  let hPar := fst (encProd encUnary encPermTable) encUnary
  let hJ := snd (encProd encUnary encPermTable) encUnary
  exact mapWith (routeColor_polyTime.comp (hPar.prod (listGetDWithInput hPar.snd'.snd' hJ 0)))
    id' (range.comp (fst encUnary encPermTable))

private theorem outerOutputWord_polyTime :
    ComputableInPolyTime (fun p : ℕ × PermTable => outerOutputWord p.1 p.2)
      (encProd encUnary encPermTable) encTableBits :=
  mapWith routeColor_polyTime id' (range.comp (fst encUnary encPermTable))

/-- Agreement of the numbered orbit walk with the exact switch bits used by the pin. -/
structure RouteBitLaw : Prop where
  base (π : Equiv.Perm (Fin (2 ^ 1))) :
    (Array.ofFn (benesRoute 1 π)).toList = [decide ((permTable π).1.getD 0 0 ≠ 0)]
  outer (k : ℕ) (π : Equiv.Perm (Fin (2 ^ (k + 2)))) :
    (routeInputSwitches k π).toList = outerInputWord (2 ^ (k + 1)) (permTable π) ∧
      (routeOutputSwitches k π).toList = outerOutputWord (2 ^ (k + 1)) (permTable π)

abbrev RouteBuildNode := ℕ × ℕ × PermTable × List DemandData

abbrev encRouteBuildNode : RouteBuildNode ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encPermTable (encList encDemandData)))

abbrev RouteBuildSegment := Bool × List Bool

abbrev encRouteBuildSegment : RouteBuildSegment ↪ List Bool := encProd encBool encTableBits

abbrev RouteBuildItem := RouteBuildSegment ⊕ RouteBuildNode

abbrev encRouteBuildItem : RouteBuildItem ↪ List Bool := encSum encRouteBuildSegment encRouteBuildNode

def RouteBuildNode.half (p : RouteBuildNode) : ℕ := p.2.1 / 2

def RouteBuildNode.outerIn (p : RouteBuildNode) : List Bool := outerInputWord p.half p.2.2.1

def RouteBuildNode.outerOut (p : RouteBuildNode) : List Bool := outerOutputWord p.half p.2.2.1

def RouteBuildNode.child (p : RouteBuildNode) (side : Bool) : RouteBuildNode :=
  let half := p.half
  let tab := p.2.2.1
  let i := p.outerIn
  let o := p.outerOut
  let childP := (childTable (half, side, o, tab.1), childTable (half, side, i, tab.2))
  (p.1 - 1, half, childP, childDemandList (half, p.1 - 1, i, side) p.2.2.2)

def expandRouteNode (p : RouteBuildNode) : List RouteBuildItem :=
  if p.1 = 0 then [] else
  if p.1 = 1 then
    [.inl (false, [decide (p.2.2.1.1.getD 0 0 ≠ 0)]), .inl (true, [!p.2.2.2.isEmpty])]
  else
    [.inl (false, p.outerIn), .inl (true, bypassWord p.half p.2.2.2),
      .inr (p.child false), .inr (p.child true), .inl (false, p.outerOut)]

def expandRouteItem : RouteBuildItem → List RouteBuildItem :=
  Sum.elim (fun s => [.inl s]) expandRouteNode

def expandRoute (l : List RouteBuildItem) : List RouteBuildItem := l.flatMap expandRouteItem

private theorem routeNode_half_polyTime : ComputableInPolyTime RouteBuildNode.half encRouteBuildNode encUnary :=
  unary_div' ((snd encUnary _).fst') (const 2)

private theorem routeNode_outerIn_polyTime :
    ComputableInPolyTime RouteBuildNode.outerIn encRouteBuildNode encTableBits :=
  outerInputWord_polyTime.comp (routeNode_half_polyTime.prod (snd encUnary _).snd'.fst')

private theorem routeNode_outerOut_polyTime :
    ComputableInPolyTime RouteBuildNode.outerOut encRouteBuildNode encTableBits :=
  outerOutputWord_polyTime.comp (routeNode_half_polyTime.prod (snd encUnary _).snd'.fst')

private theorem routeNode_child_polyTime (side : Bool) :
    ComputableInPolyTime (fun p : RouteBuildNode => p.child side) encRouteBuildNode encRouteBuildNode := by
  let hFields := snd encUnary (encProd encUnary (encProd encPermTable (encList encDemandData)))
  let hTab := hFields.snd'.fst'
  let hOrder := unary_sub' (fst encUnary (encProd encUnary (encProd encPermTable (encList encDemandData)))) (const 1)
  let hH := routeNode_half_polyTime
  let hChild (switches : RouteBuildNode → List Bool) (word : RouteBuildNode → List ℕ)
      (hs : ComputableInPolyTime switches encRouteBuildNode encTableBits)
      (hw : ComputableInPolyTime word encRouteBuildNode (encList encUnary)) :=
    childTable_polyTime.comp (hH.prod ((const side).prod (hs.prod hw)))
  have hIn := hChild _ _ routeNode_outerOut_polyTime hTab.fst'
  have hOut := hChild _ _ routeNode_outerIn_polyTime hTab.snd'
  let hDemands := childDemandList_polyTime.comp
    ((hH.prod (hOrder.prod (routeNode_outerIn_polyTime.prod (const side)))).prod hFields.snd'.snd')
  exact hOrder.prod (hH.prod ((hIn.prod hOut).prod hDemands))

private theorem expandRouteNode_polyTime : ComputableInPolyTime
    expandRouteNode encRouteBuildNode (encList encRouteBuildItem) := by
  let eF := encProd encUnary (encProd encPermTable (encList encDemandData))
  let hp := snd encUnary eF
  let ho := fst encUnary eF
  let seg := sumInl encRouteBuildSegment encRouteBuildNode
  let node := sumInr encRouteBuildSegment encRouteBuildNode
  let hIn := seg.comp ((const false).prod routeNode_outerIn_polyTime)
  let hOut := seg.comp ((const false).prod routeNode_outerOut_polyTime)
  let hBypass := seg.comp ((const true).prod
    (bypassWord_polyTime.comp (routeNode_half_polyTime.prod hp.snd'.snd')))
  let hChild (b : Bool) := node.comp (routeNode_child_polyTime b)
  let hStep := cons' hIn (cons' hBypass (cons' (hChild false)
    (cons' (hChild true) (cons' hOut (const [])))))
  let hBaseSwitch := unary_beq (listGetDWithInput hp.snd'.fst'.fst' (const 0) 0) (const 0)
  let hBaseEmpty := unary_beq ((length_list encDemandData).comp hp.snd'.snd') (const 0)
  have hNot : ComputableInPolyTime Bool.not encBool encBool := of_finite _
  let hBase := cons' (seg.comp ((const false).prod (cons' (hNot.comp hBaseSwitch) (const []))))
    (cons' (seg.comp ((const true).prod (cons' (hNot.comp hBaseEmpty) (const [])))) (const []))
  have h := ite' (unary_beq ho (const 0)) (const []) (ite' (unary_beq ho (const 1)) hBase hStep)
  exact h.of_enc_eq fun p => by
    simp only [expandRouteNode, beq_iff_eq]
    split <;> try rfl
    split <;> try rfl
    have heq : decide (p.2.2.1.1.getD 0 0 = 0) = (p.2.2.1.1.getD 0 0 == 0) :=
      Bool.eq_iff_iff.mpr (by simp)
    have hempty : p.2.2.2.isEmpty = (p.2.2.2.length == 0) := Bool.eq_iff_iff.mpr (by simp)
    simp only [Function.comp_def, decide_not, heq, hempty]

private theorem expandRouteItem_polyTime :
    ComputableInPolyTime expandRouteItem encRouteBuildItem (encList encRouteBuildItem) :=
  sumElim (cons' (sumInl encRouteBuildSegment encRouteBuildNode) (const [])) expandRouteNode_polyTime

theorem expandRoute_polyTime :
    ComputableInPolyTime expandRoute (encList encRouteBuildItem) (encList encRouteBuildItem) :=
  flatMapWith (expandRouteItem_polyTime.comp (snd encBool encRouteBuildItem)) (const false) id'

def routeSegment (b : Bool) : RouteBuildItem → List Bool :=
  Sum.elim (fun s => if s.1 = b then s.2 else []) (fun _ => [])

def collectRoute (b : Bool) (items : List RouteBuildItem) : List Bool :=
  items.flatMap (routeSegment b)

private theorem collectRoute_polyTime (b : Bool) :
    ComputableInPolyTime (collectRoute b) (encList encRouteBuildItem) encTableBits := by
  let hFlag := fst encBool encTableBits
  let hBits := snd encBool encTableBits
  have heq : ComputableInPolyTime (fun s : RouteBuildSegment => s.1 == b) encRouteBuildSegment encBool :=
    (of_finite (fun z : Bool => z == b)).comp hFlag
  have h := sumElim (ite' heq hBits (const [])) (const (encIn := encRouteBuildNode) [])
  exact flatMapWith ((h.of_enc_eq fun s => by
    cases s <;> simp [beq_iff_eq]).comp (snd encBool encRouteBuildItem)) (const false) id'

private theorem expandRoute_iterate_append (fuel : ℕ) (a b : List RouteBuildItem) :
    (expandRoute^[fuel]) (a ++ b) = (expandRoute^[fuel]) a ++ (expandRoute^[fuel]) b := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ fuel ih => simp only [Function.iterate_succ_apply, expandRoute, List.flatMap_append, ih]

@[simp] private theorem expandRoute_iterate_nil (fuel : ℕ) :
    (expandRoute^[fuel]) [] = [] := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simpa only [Function.iterate_succ_apply, expandRoute, List.flatMap_nil] using ih

private theorem expandRoute_iterate_segment (fuel : ℕ) (seg : RouteBuildSegment) :
    (expandRoute^[fuel]) [Sum.inl seg] = [Sum.inl seg] := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private theorem node_child_spec {k : ℕ} {π : Equiv.Perm (Fin (2 ^ (k + 2)))} {ds : Array WireDemand}
    (hBits : RouteBitLaw) {π' : Equiv.Perm (Fin (2 ^ (k + 1)))} {side : Bool}
    (hChild : childPermutation π (routeOutputSwitches k π) (routeInputSwitches k π) side = some π') :
    let p : RouteBuildNode := (k + 2, 2 ^ (k + 2), permTable π, ds.toList.map WireDemand.asData)
    p.child side = (k + 1, 2 ^ (k + 1), permTable π',
      ((if side then (splitDemands (routeInputSwitches k π) ds).second
        else (splitDemands (routeInputSwitches k π) ds).first).toList.map WireDemand.asData)) := by
  have hHalf : 2 ^ (k + 2) / 2 = 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
  obtain ⟨hIn, hOut⟩ := hBits.outer k π
  dsimp only [RouteBuildNode.child, RouteBuildNode.half, RouteBuildNode.outerIn, RouteBuildNode.outerOut]
  rw [hHalf, ← hIn, ← hOut, childTables_spec hChild]
  have hSub : k + 2 - 1 = k + 1 := by omega
  rw [hSub]
  obtain ⟨hF, hS⟩ := splitDemands_children (routeInputSwitches k π) ds
  cases side
  · simp only [Bool.false_eq_true, ite_false]
    exact congrArg (fun d => (k + 1, 2 ^ (k + 1), permTable π', d)) hF.symm
  · simp only [ite_true]
    exact congrArg (fun d => (k + 1, 2 ^ (k + 1), permTable π', d)) hS.symm

set_option maxHeartbeats 1200000 in
theorem collectRoute_spec (hBits : RouteBitLaw) (hStripping : RouteStrippingLaw) (order : ℕ)
    (π : Equiv.Perm (Fin (2 ^ order))) (ds : Array WireDemand) {sw bp : Array Bool}
    (hRoute : routeForward order π ds = some (sw, bp)) (fuel : ℕ) (hFuel : order ≤ fuel) :
    let p : RouteBuildNode := (order, 2 ^ order, permTable π, ds.toList.map WireDemand.asData)
    let items := (expandRoute^[fuel]) [.inr p]
    collectRoute false items = sw.toList ∧ collectRoute true items = bp.toList := by
  induction order using Nat.strong_induction_on generalizing fuel ds sw bp with
  | ind order ih =>
    match order with
    | 0 =>
      simp only [routeForward, Option.some.injEq, Prod.mk.injEq] at hRoute
      rcases hRoute with ⟨rfl, rfl⟩
      cases fuel <;> simp [Function.iterate_succ_apply, expandRoute, expandRouteItem, expandRouteNode,
        collectRoute, routeSegment]
    | 1 =>
      simp only [routeForward, Option.some.injEq, Prod.mk.injEq] at hRoute
      rcases hRoute with ⟨rfl, rfl⟩
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      dsimp only
      rw [Function.iterate_succ_apply]
      have hExpand :
          expandRoute [.inr (1, 2 ^ 1, permTable π, ds.toList.map WireDemand.asData)] =
            [.inl (false, [decide ((permTable π).1.getD 0 0 ≠ 0)]),
              .inl (true, [!ds.isEmpty])] := by
        simp [expandRoute, expandRouteItem, expandRouteNode]
      rw [hExpand]
      have hList (a b : RouteBuildSegment) : [Sum.inl a, Sum.inl b] =
          ([Sum.inl a] : List RouteBuildItem) ++ [Sum.inl b] := rfl
      rw [hList, expandRoute_iterate_append, expandRoute_iterate_segment, expandRoute_iterate_segment,
        hBits.base π]
      simp [collectRoute, routeSegment]
    | k + 2 =>
      let i := routeInputSwitches k π
      let o := routeOutputSwitches k π
      let s := splitDemands i ds
      obtain ⟨πF, hF, _⟩ := childPermutation_spec π o i false (hStripping k π)
      obtain ⟨πS, hS, _⟩ := childPermutation_spec π o i true (hStripping k π)
      obtain ⟨fsw, fbp, hFR, _, _⟩ := routeForward_length hStripping (k + 1) πF s.first
      obtain ⟨ssw, sbp, hSR, _, _⟩ := routeForward_length hStripping (k + 1) πS s.second
      rw [routeForward_step] at hRoute
      change (do
        let a ← childPermutation π o i false
        let b ← childPermutation π o i true
        let f ← routeForward (k + 1) a s.first
        let g ← routeForward (k + 1) b s.second
        pure (i.toArray ++ f.1 ++ g.1 ++ o.toArray, s.bypasses ++ f.2 ++ g.2)) = _ at hRoute
      simp only [hF, hS, hFR, hSR, bind, Option.bind_some, pure, Option.some.injEq,
        Prod.mk.injEq] at hRoute
      rcases hRoute with ⟨rfl, rfl⟩
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      let p : RouteBuildNode := (k + 2, 2 ^ (k + 2), permTable π, ds.toList.map WireDemand.asData)
      let child (π' : Equiv.Perm (Fin (2 ^ (k + 1)))) (ds' : Array WireDemand) : RouteBuildItem :=
        .inr (k + 1, 2 ^ (k + 1), permTable π', ds'.toList.map WireDemand.asData)
      have hHalf : p.half = 2 ^ (k + 1) := by
        change 2 ^ (k + 2) / 2 = 2 ^ (k + 1)
        rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hI : p.outerIn = i.toList := by
        change outerInputWord p.half (permTable π) = _
        rw [hHalf, (hBits.outer k π).1]
      have hO : p.outerOut = o.toList := by
        change outerOutputWord p.half (permTable π) = _
        rw [hHalf, (hBits.outer k π).2]
      have hBp : bypassWord p.half p.2.2.2 = s.bypasses.toList := by
        rw [hHalf]
        exact (splitDemands_bypassWord i ds).symm
      have hExpand : expandRoute [.inr p] =
          [.inl (false, i.toList)] ++ [.inl (true, s.bypasses.toList)] ++
            [child πF s.first] ++ [child πS s.second] ++ [.inl (false, o.toList)] := by
        have hF' := node_child_spec hBits (ds := ds) hF
        have hS' := node_child_spec hBits (ds := ds) hS
        change p.child false = _ at hF'
        change p.child true = _ at hS'
        simp only [expandRoute, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          expandRouteItem, Sum.elim_inr, expandRouteNode, show p.1 = k + 2 from rfl,
          show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ite_false, hI, hO, hBp,
          hF', hS', child, Bool.false_eq_true, ite_true]
        rfl
      change collectRoute false ((expandRoute^[fuel + 1]) [.inr p]) = _ ∧
        collectRoute true ((expandRoute^[fuel + 1]) [.inr p]) = _
      rw [Function.iterate_succ_apply, hExpand]
      obtain ⟨hFS, hFB⟩ := ih (k + 1) (by omega) πF s.first hFR fuel (by omega)
      obtain ⟨hSS, hSB⟩ := ih (k + 1) (by omega) πS s.second hSR fuel (by omega)
      change (collectRoute false ((expandRoute^[fuel]) [child πF s.first]) = _) at hFS
      change (collectRoute true ((expandRoute^[fuel]) [child πF s.first]) = _) at hFB
      change (collectRoute false ((expandRoute^[fuel]) [child πS s.second]) = _) at hSS
      change (collectRoute true ((expandRoute^[fuel]) [child πS s.second]) = _) at hSB
      simp only [expandRoute_iterate_append, expandRoute_iterate_segment, collectRoute,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, routeSegment,
        Sum.elim_inl, Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true,
        List.nil_append, List.append_assoc, Array.toList_append] at *
      rw [hFS, hFB, hSS, hSB]
      exact ⟨rfl, rfl⟩

def clampDemandList (width : ℕ) (ds : List DemandData) : List DemandData :=
  ds.map fun w => (min width w.1, min width w.2)

private theorem clampDemandList_polyTime : ComputableInPolyTime
    (fun p : ℕ × List DemandData => clampDemandList p.1 p.2)
    encProgramRouterInput (encList encDemandData) := by
  let hw := fst encUnary encDemandData
  let ha := (snd encUnary encDemandData).fst'
  let hb := (snd encUnary encDemandData).snd'
  have h := mapWith ((ite_decide (unary_lt' hw ha) hw ha).prod
    (ite_decide (unary_lt' hw hb) hw hb)) (fst encUnary (encList encDemandData))
    (snd encUnary (encList encDemandData))
  exact h.of_enc_eq fun p => by
    apply congrArg (encList encDemandData)
    apply List.map_congr_left
    intro w _
    dsimp only
    have hm (a b : ℕ) : min a b = (if a < b then a else b) := by
      by_cases hab : a < b
      · rw [ite_eq_left hab, min_eq_left hab.le]
      · rw [ite_eq_right hab, min_eq_right (Nat.le_of_not_gt hab)]
    rw [hm p.1 w.1, hm p.1 w.2]

def rootRouteOrder (p : ℕ × List DemandData) : ℕ := bridgeDepth p.1 + 1

def rootRouteWidth (p : ℕ × List DemandData) : ℕ := 2 * bridgeSiteCount p.1

private theorem rootRouteWidth_eq (p : ℕ × List DemandData) :
    rootRouteWidth p = 2 ^ rootRouteOrder p := by
  rw [rootRouteWidth, rootRouteOrder, bridgeSiteCount, pow_succ, Nat.mul_comm]

private theorem rootRouteOrder_polyTime : ComputableInPolyTime rootRouteOrder encProgramRouterInput encUnary :=
  unary_add' (bridgeDepth_polyTime.comp (fst encUnary (encList encDemandData))) (const 1)

private theorem rootRouteWidth_polyTime : ComputableInPolyTime rootRouteWidth encProgramRouterInput encUnary :=
  unary_mul' (const 2) (bridgeSiteCount_polyTime.comp (fst encUnary (encList encDemandData)))

def rootRouteBuildNode (p : ℕ × List DemandData) : RouteBuildNode :=
  let width := rootRouteWidth p
  let order := rootRouteOrder p
  let ds := clampDemandList width p.2
  (order, width, completeTable (width, order) ds, ds)

private theorem rootRouteBuildNode_polyTime :
    ComputableInPolyTime rootRouteBuildNode encProgramRouterInput encRouteBuildNode := by
  let hW := rootRouteWidth_polyTime
  let hO := rootRouteOrder_polyTime
  let hd := clampDemandList_polyTime.comp (hW.prod (snd encUnary (encList encDemandData)))
  exact hO.prod (hW.prod ((completeTable_polyTime.comp ((hW.prod hO).prod hd)).prod hd))

private def RouteBuildNode.Fits (cap maxDemands : ℕ) (p : RouteBuildNode) : Prop :=
  p.2.1 = 2 ^ p.1 ∧ p.2.1 ≤ cap ∧ p.2.2.1.Fits cap ∧
    p.2.2.2.length ≤ maxDemands ∧ ∀ w ∈ p.2.2.2, w.1 ≤ cap ∧ w.2 ≤ cap

private def RouteBuildItem.Fits (cap maxDemands : ℕ) : RouteBuildItem → Prop :=
  Sum.elim (fun s => s.2.length ≤ cap) (RouteBuildNode.Fits cap maxDemands)

private theorem RouteBuildNode.Fits.width_pos {cap num : ℕ} {p : RouteBuildNode}
    (hp : RouteBuildNode.Fits cap num p) : 0 < p.2.1 := hp.1 ▸ Nat.two_pow_pos _

private theorem RouteBuildNode.Fits.half_pos {cap num : ℕ} {p : RouteBuildNode}
    (hp : RouteBuildNode.Fits cap num p) (ho : 0 < p.1) : 0 < p.half := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.1 ≠ 0)
  rw [RouteBuildNode.half, hp.1, hk, pow_succ, Nat.mul_div_cancel _ (by decide)]
  exact Nat.two_pow_pos _

private theorem RouteBuildNode.Fits.half_le {cap num : ℕ} {p : RouteBuildNode}
    (hp : RouteBuildNode.Fits cap num p) : p.half ≤ cap := (Nat.div_le_self _ _).trans hp.2.1

private theorem RouteBuildNode.Fits.child_fits {cap num : ℕ} {p : RouteBuildNode}
    (hp : RouteBuildNode.Fits cap num p) (ho : 0 < p.1) (side : Bool) :
    RouteBuildNode.Fits cap num (p.child side) := by
  have hpw : p.half = 2 ^ (p.1 - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.1 ≠ 0)
    rw [RouteBuildNode.half, hp.1, hk, pow_succ, Nat.mul_div_cancel _ (by decide)]
    rfl
  have hTab (d : ChildTableInput) (hd : d.1 = p.half) :
      (childTable d).length ≤ cap ∧ ∀ x ∈ childTable d, x ≤ cap := by
    have hd' := hd ▸ hp.half_pos ho
    exact ⟨(childTable_length d).le.trans (hd ▸ hp.half_le),
      fun x hx => (childTable_port_lt hd' hx).le.trans (hd ▸ hp.half_le)⟩
  refine ⟨hpw, hp.half_le, ⟨hTab _ rfl, hTab _ rfl⟩,
    (childDemandList_length_le _ _).trans hp.2.2.2.1, ?_⟩
  exact fun w hw => childDemandList_ports_le hp.2.2.2.2 hw

private theorem expandRouteItem_fits {cap num : ℕ} {a b : RouteBuildItem}
    (ha : RouteBuildItem.Fits cap num a) (hb : b ∈ expandRouteItem a) :
    RouteBuildItem.Fits cap num b := by
  cases a with
  | inl s =>
    have : b = .inl s := by simpa [expandRouteItem] using hb
    exact this ▸ ha
  | inr p =>
    have hp : RouteBuildNode.Fits cap num p := ha
    have hCap : 1 ≤ cap := hp.width_pos.trans_le hp.2.1
    simp only [expandRouteItem, Sum.elim_inr, expandRouteNode] at hb
    split at hb
    · simp at hb
    · rename_i hz
      have hO : 0 < p.1 := by omega
      split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> exact hCap
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · change p.outerIn.length ≤ cap
          simpa [RouteBuildNode.outerIn, outerInputWord] using hp.half_le
        · change (bypassWord p.half p.2.2.2).length ≤ cap
          simpa [bypassWord] using hp.half_le
        · exact hp.child_fits hO false
        · exact hp.child_fits hO true
        · change p.outerOut.length ≤ cap
          simpa [RouteBuildNode.outerOut, outerOutputWord] using hp.half_le

private def routeItemWeight : RouteBuildItem → ℕ :=
  Sum.elim (fun _ => 1) (fun p => 4 * p.2.1 - 3)

private def routeItemsWeight (items : List RouteBuildItem) : ℕ :=
  (items.map routeItemWeight).sum

private theorem expandRouteItem_weight_le {cap num : ℕ} {a : RouteBuildItem}
    (ha : RouteBuildItem.Fits cap num a) :
    routeItemsWeight (expandRouteItem a) ≤ routeItemWeight a := by
  cases a with
  | inl s => simp [expandRouteItem, routeItemWeight, routeItemsWeight]
  | inr p =>
    have hp : RouteBuildNode.Fits cap num p := ha
    simp only [expandRouteItem, Sum.elim_inr, expandRouteNode, routeItemWeight]
    split
    · simp [routeItemsWeight]
    · rename_i hz
      split
      · rename_i h1
        have hWidth : p.2.1 = 2 := by rw [hp.1, h1]; rfl
        simp [routeItemsWeight, routeItemWeight, hWidth]
      · have hEven : 2 * p.half = p.2.1 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
          rw [RouteBuildNode.half, hp.1, hk, pow_succ, Nat.mul_div_cancel _ (by decide)]
          omega
        have hH := hp.half_pos (by omega)
        simp only [routeItemsWeight, routeItemWeight, List.map_cons, Sum.elim_inl, Sum.elim_inr,
          RouteBuildNode.child, List.map_nil, List.sum_cons, List.sum_nil]
        omega

private theorem expandRoute_weight_le {cap num : ℕ} {items : List RouteBuildItem}
    (h : ∀ a ∈ items, RouteBuildItem.Fits cap num a) :
    routeItemsWeight (expandRoute items) ≤ routeItemsWeight items := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    have ha := expandRouteItem_weight_le (h _ List.mem_cons_self)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [expandRoute, List.flatMap_cons, routeItemsWeight,
      List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ha hl ⊢
    omega

private theorem routeItems_length_le {cap num : ℕ} {items : List RouteBuildItem}
    (h : ∀ a ∈ items, RouteBuildItem.Fits cap num a) :
    items.length ≤ routeItemsWeight items := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    have hA : 1 ≤ routeItemWeight a := by
      cases a with
      | inl s => exact le_rfl
      | inr p =>
        have hp : RouteBuildNode.Fits cap num p := h _ List.mem_cons_self
        have h0 := hp.width_pos
        change 1 ≤ 4 * p.2.1 - 3
        omega
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, routeItemsWeight, List.map_cons, List.sum_cons] at hl ⊢
    omega

private theorem RouteBuildItem.Fits.enc_length {cap num : ℕ} {item : RouteBuildItem}
    (h : RouteBuildItem.Fits cap num item) :
    (encRouteBuildItem item).length ≤
      12 * cap + 6 * (cap * (2 * cap + 1)) + num * (6 * cap + 3) + 16 := by
  cases item with
  | inl s =>
    change s.2.length ≤ cap at h
    simp only [encRouteBuildItem, encSum_inl, List.length_cons, encRouteBuildSegment,
      length_encProd, encBool_apply, List.length_nil]
    have hs : (encTableBits s.2).length ≤ 3 * s.2.length := by
      simpa [encTableBits, encBool_apply, Nat.mul_comm 3] using
        (length_encList_le_mul (b := 1) encBool (n := s.2.length) le_rfl
          (fun b (_ : b ∈ s.2) => by simp [encBool_apply]))
    omega
  | inr p =>
    have hp : RouteBuildNode.Fits cap num p := h
    have hOrder : p.1 ≤ cap := Nat.lt_two_pow_self.le.trans (hp.1 ▸ hp.2.1)
    have hPerm := hp.2.2.1.enc_length
    simp only [encPermTable, length_encProd] at hPerm
    have hDemand : (encList encDemandData p.2.2.2).length ≤ num * (6 * cap + 3) := by
      have hBound (w : DemandData) (hw : w ∈ p.2.2.2) : (encDemandData w).length ≤ 3 * cap + 1 := by
        have h := hp.2.2.2.2 w hw
        simp only [encDemandData, length_encProd, encUnary_apply, List.length_replicate]
        omega
      simpa only [show 2 * (3 * cap + 1) + 1 = 6 * cap + 3 by omega] using
        length_encList_le_mul encDemandData hp.2.2.2.1 hBound
    have hWidth := hp.2.1
    simp only [encRouteBuildItem, encSum_inr, List.length_cons, encRouteBuildNode,
      length_encProd, encUnary_apply, List.length_replicate]
    omega

private theorem rootRouteBuildNode_fits (p : ℕ × List DemandData) :
    RouteBuildNode.Fits (rootRouteWidth p) p.2.length (rootRouteBuildNode p) := by
  refine ⟨rootRouteWidth_eq p, le_rfl, completeTable_fits _ _, by simp [rootRouteBuildNode, clampDemandList], ?_⟩
  intro w hw
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
  exact ⟨min_le_left _ _, min_le_left _ _⟩

private def routeBuildInvariant (p : ℕ × List DemandData) (items : List RouteBuildItem) : Prop :=
  (∀ a ∈ items, RouteBuildItem.Fits (rootRouteWidth p) p.2.length a) ∧
    routeItemsWeight items ≤ 4 * rootRouteWidth p

private theorem routeBuildInvariant_start (p : ℕ × List DemandData) :
    routeBuildInvariant p [.inr (rootRouteBuildNode p)] := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [List.mem_singleton.mp ha]
    exact rootRouteBuildNode_fits p
  · simp [routeItemsWeight, routeItemWeight, rootRouteBuildNode]

private theorem routeBuildInvariant_step {p : ℕ × List DemandData} {items : List RouteBuildItem}
    (h : routeBuildInvariant p items) : routeBuildInvariant p (expandRoute items) := by
  refine ⟨?_, (expandRoute_weight_le h.1).trans h.2⟩
  intro b hb
  obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hb
  exact expandRouteItem_fits (h.1 a ha) hb

private def routeBuildItemBound (cap num : ℕ) : ℕ :=
  12 * cap + 6 * (cap * (2 * cap + 1)) + num * (6 * cap + 3) + 16

private theorem routeBuildItemBound_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => routeBuildItemBound x.1 x.2)
      (encProd encUnary encUnary) encUnary := by
  let hc := fst encUnary encUnary
  let hn := snd encUnary encUnary
  exact unary_add' (unary_add' (unary_add' (unary_mul' (const 12) hc)
    (unary_mul' (const 6) (unary_mul' hc (unary_add' (unary_mul' (const 2) hc) (const 1)))))
    (unary_mul' hn (unary_add' (unary_mul' (const 6) hc) (const 3)))) (const 16)

def routeBuildItems (p : ℕ × List DemandData) : List RouteBuildItem :=
  (expandRoute^[rootRouteOrder p]) [.inr (rootRouteBuildNode p)]

theorem routeBuildItems_polyTime :
    ComputableInPolyTime routeBuildItems encProgramRouterInput (encList encRouteBuildItem) := by
  let hRoot := (sumInr encRouteBuildSegment encRouteBuildNode).comp rootRouteBuildNode_polyTime
  let hStart := cons' hRoot (const [])
  let hWidth := rootRouteWidth_polyTime
  let hNum := (length_list encDemandData).comp (snd encUnary (encList encDemandData))
  let hItemSize := routeBuildItemBound_polyTime.comp (hWidth.prod hNum)
  let hSize := unary_mul' (unary_mul' (const 4) hWidth)
    (unary_add' (unary_mul' (const 2) hItemSize) (const 1))
  exact (iterate_spec rootRouteOrder_polyTime hStart expandRoute_polyTime
    (fun p _ items => routeBuildInvariant p items) routeBuildInvariant_start
    (fun _ _ _ _ h => routeBuildInvariant_step h) hSize.polyBounded
    (fun p _ items _ h => length_encList_le_mul encRouteBuildItem
      ((routeItems_length_le h.1).trans h.2) (fun a ha => (h.1 a ha).enc_length))).1

def numberedRouter (p : ℕ × List DemandData) : Option (List Bool) :=
  if validDemandList (rootRouteWidth p) p.2 then
    let items := routeBuildItems p
    some (collectRoute false items ++ collectRoute true items)
  else none

theorem numberedRouter_polyTime :
    ComputableInPolyTime numberedRouter encProgramRouterInput (encSilentOption encBits) := by
  let hValid := validDemandList_polyTime.comp (rootRouteWidth_polyTime.prod (snd _ _))
  let hA := listToBits.comp ((collectRoute_polyTime false).comp routeBuildItems_polyTime)
  let hB := listToBits.comp ((collectRoute_polyTime true).comp routeBuildItems_polyTime)
  exact ite' hValid ((optionSome encBits).comp (ComputableInPolyTime.bitsAppend hA hB)) (const none)

theorem numberedRouter_matches (hBits : RouteBitLaw) (hStripping : RouteStrippingLaw) :
    routerMatches numberedRouter := by
  intro S ds
  let p := (S, ds.toList.map WireDemand.asData)
  have hOrder : rootRouteOrder p = bridgeDepth S + 1 := rfl
  have hWidth : rootRouteWidth p = 2 ^ (bridgeDepth S + 1) := rootRouteWidth_eq p
  have hVal : validDemandList (rootRouteWidth p) p.2 = validDemands (bridgeDepth S) ds :=
    hWidth ▸ validDemandList_eq (bridgeDepth S) ds
  change numberedRouter p = _
  rw [numberedRouter, hVal]
  cases hV : validDemands (bridgeDepth S) ds
  · simp [routerProgram, hV]
  · obtain ⟨π, hPerm, _⟩ := completePermutation_spec hV
    obtain ⟨sw, bp, hRoute, _, _⟩ := routeForward_length hStripping (bridgeDepth S + 1) π ds
    simp only [routerProgram, hV, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      hPerm, hRoute, bind, Option.bind_some, pure, Option.map_some, Array.toList_append]
    have hClamp : clampDemandList (rootRouteWidth p) p.2 = p.2 := by
      rw [clampDemandList, ← List.map_id p.2]
      rw [List.map_map]
      apply List.map_congr_left
      intro w hw
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
      have h := (validDemands_iff _ _).mp hV |>.1 z (Array.mem_toList_iff.mp hz)
      have ht : z.target < rootRouteWidth p := hWidth.symm ▸ h.2
      change (min (rootRouteWidth p) z.source, min (rootRouteWidth p) z.target) = (z.source, z.target)
      rw [min_eq_right (by omega), min_eq_right ht.le]
    have hNode : rootRouteBuildNode p =
        (bridgeDepth S + 1, 2 ^ (bridgeDepth S + 1), permTable π, p.2) := by
      dsimp only [rootRouteBuildNode]
      rw [hClamp, hWidth, hOrder, completeTable_eq hPerm]
    obtain ⟨hFS, hFB⟩ := collectRoute_spec hBits hStripping (bridgeDepth S + 1) π ds hRoute
      (bridgeDepth S + 1) le_rfl
    rw [routeBuildItems, hNode, hOrder, hFS, hFB]

/-- The exact program-printer clause follows from the pinned outer-bit and stripping equations. -/
theorem universalProgramUniform_of_benes (hBits : RouteBitLaw) (hStripping : RouteStrippingLaw) :
    ∃ buildProgram : UnivParameters × List Bool → List Bool,
      ComputableInPolyTime buildProgram (encProd univParameterEncoding encBits) encBits ∧
      ∀ S n o (hS : 0 < S) (C : BoundedCircuit S n o),
        buildProgram ((S, n, o), List.ofFn (def_code C)) =
          List.ofFn ((paddedUniversal S n o hS).program C) :=
  universalProgramUniform_of_router numberedRouter_polyTime (numberedRouter_matches hBits hStripping)

end Obfuscation.Universal

end
