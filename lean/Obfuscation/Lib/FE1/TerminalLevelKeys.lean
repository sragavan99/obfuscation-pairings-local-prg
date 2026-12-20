module

public import Obfuscation.Lib.FE1.TerminalSecondKeys
public import Obfuscation.Lib.FE1.TerminalRawForest
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's polynomial-time `zipIdx`, `range`,
`filterWithInput`, `flatMapWithInput`, `listGetDWithInput`, and
`List.getD_ofFn`; Mathlib's `List.filter_map` and `List.flatMap_map`.
Checks public forest level selection and polynomial-time enumeration of
both raw basis key lists in their frozen per-level order.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Encoding Turing.MultiTapeTM

abbrev TerminalMember := TerminalRawNode × ℕ
abbrev TerminalMemberEncoding := encProd TerminalRawNodeEncoding encUnary
abbrev TerminalLevelInput := (ℕ × ℕ) × (List (ℕ × ℕ) × TerminalAddressTable) × List TerminalRawNode
abbrev TerminalLevelInputEncoding := encProd (encProd encUnary encUnary)
  (encProd (encProd (encList (encProd encUnary encUnary)) TerminalAddressTableEncoding)
    (encList TerminalRawNodeEncoding))

/-- The level counts weighted edges, so the many subtraction descendants keep their level. -/
def terminalNodeLevel (n : TerminalRawNode) : ℕ :=
  (n.1.2.filter (fun edge => edge.headD 0 == 1)).length

theorem terminalNodeLevel_polyTime :
    ComputableInPolyTime terminalNodeLevel TerminalRawNodeEncoding encUnary := by
  let hNode := ComputableInPolyTime.id' (encIn := TerminalRawNodeEncoding)
  let hEdge := ComputableInPolyTime.id' (encIn := encList encUnary)
  have hBit := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.listHeadDWithInput hEdge (ComputableInPolyTime.const 0)) (ComputableInPolyTime.const 1)
  exact (ComputableInPolyTime.length_list (encList encUnary)).comp
    ((ComputableInPolyTime.filter hBit).comp hNode.fst'.snd')

theorem terminalNodeLevel_eq {k M root n : ℕ} (S : ForestNodeShape k M root n) :
    terminalNodeLevel (terminalRawNode S) = S.address.level := by
  unfold terminalNodeLevel terminalRawNode ForestAddress.level
  simp only [List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  congr 1
  funext edge
  cases edge <;> rfl

def terminalLevelMembers (p : TerminalLevelInput) : List TerminalMember :=
  (p.2.2.filter (fun n => terminalNodeLevel n == p.1.1)).zipIdx

theorem terminalLevelMembers_polyTime :
    ComputableInPolyTime terminalLevelMembers TerminalLevelInputEncoding (encList TerminalMemberEncoding) := by
  let hInput := ComputableInPolyTime.id' (encIn := TerminalLevelInputEncoding)
  let hP := ComputableInPolyTime.fst TerminalLevelInputEncoding TerminalRawNodeEncoding
  let hNode := ComputableInPolyTime.snd TerminalLevelInputEncoding TerminalRawNodeEncoding
  have hEq := ComputableInPolyTime.decide_eq' (terminalNodeLevel_polyTime.comp hNode) hP.fst'.fst'
  exact (ComputableInPolyTime.zipIdx TerminalRawNodeEncoding).comp
    (ComputableInPolyTime.filterWithInput hInput.snd'.snd' hEq)

theorem terminalFilterLevel_eq {k M root n : ℕ} (S : List (ForestNodeShape k M root n)) (t : ℕ) :
    ((S.map terminalRawNode).filter (fun n => terminalNodeLevel n == t)).zipIdx =
      (((List.finRange (descentLevelShapes S t).length).map fun i =>
        (terminalRawNode ((descentLevelShapes S t).get i), i.val))) := by
  rw [List.filter_map]
  have pred : (fun n => terminalNodeLevel n == t) ∘ (@terminalRawNode k M root n) =
      (fun s : ForestNodeShape k M root n => decide (s.address.level = t)) := by
    funext node
    change (terminalNodeLevel (terminalRawNode node) == t) = _
    rw [terminalNodeLevel_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  rw [pred, ← descentLevelShapes]
  have eqList : (descentLevelShapes S t) = (List.finRange (descentLevelShapes S t).length).map
      (descentLevelShapes S t).get := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  conv => lhs; rw [eqList]
  rw [List.map_map, zipIdx_map_finRange]
  rfl

def terminalRecipeRoundTable {k M : ℕ} (s : Schedule k) : List (ℕ × ℕ) :=
  List.ofFn fun round : Fin k =>
    (s.B M round, if h : round.val + 1 < k then s.r M (RealisationLayout.asStep round h) else 0)

abbrev TerminalMemberInput := TerminalLevelInput × TerminalMember
abbrev TerminalMemberInputEncoding := encProd TerminalLevelInputEncoding TerminalMemberEncoding

def terminalMemberParameters (p : TerminalMemberInput) : ℕ × ℕ :=
  p.1.2.1.1.getD p.2.1.2.1 (0, 0)

theorem terminalMemberParameters_polyTime :
    ComputableInPolyTime terminalMemberParameters TerminalMemberInputEncoding (encProd encUnary encUnary) := by
  let h := ComputableInPolyTime.id' (encIn := TerminalMemberInputEncoding)
  exact ComputableInPolyTime.listGetDWithInput h.fst'.snd'.fst'.fst' h.snd'.fst'.snd'.fst' (0, 0)

def terminalLiveSecondKeyInput (p : TerminalMemberInput) : TerminalSecondKeyInput :=
  let node := p.2.1
  let params := terminalMemberParameters p
  ((p.2.2, node.2.1, p.1.1.2, params.1, params.2),
    terminalRawHistories (terminalNodeAddresses (p.1.2.1.2, node)) node.2.2)

theorem terminalLiveSecondKeyInput_polyTime :
    ComputableInPolyTime terminalLiveSecondKeyInput TerminalMemberInputEncoding TerminalSecondKeyInputEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalMemberInputEncoding)
  let hNode := h.snd'.fst'
  have hRoot := ComputableInPolyTime.listGetDWithInput h.fst'.snd'.fst'.snd' hNode.fst'.fst' []
  have hAddresses := ComputableInPolyTime.listGetDWithInput hRoot hNode.snd'.fst' []
  have hHist := terminalRawHistories_polyTime.comp (hAddresses.prod hNode.snd'.snd')
  exact (h.snd'.snd'.prod (hNode.snd'.fst'.prod (h.fst'.fst'.snd'.prod
    terminalMemberParameters_polyTime))).prod hHist

def terminalLevelSecondKeys (levels : ℕ) (p : TerminalLevelInput) : List TerminalKey :=
  (terminalLevelMembers p).flatMap (fun m => terminalSecondKeys levels (terminalLiveSecondKeyInput (p, m)))

theorem terminalLevelSecondKeys_polyTime (levels : ℕ) :
    ComputableInPolyTime (terminalLevelSecondKeys levels) TerminalLevelInputEncoding (encList TerminalKeyEncoding) :=
  ComputableInPolyTime.flatMapWithInput terminalLevelMembers_polyTime
    ((terminalSecondKeys_polyTime levels).comp terminalLiveSecondKeyInput_polyTime)

def terminalLevelInput {k M m roots n : ℕ} (s : Schedule k) (addr : Fin roots → Addresses k M m)
    (shapes : List (ForestNodeShape k M roots n)) (t : ℕ) : TerminalLevelInput :=
  ((t, m), ((terminalRecipeRoundTable (M := M) s, terminalAddressTable addr), shapes.map terminalRawNode))

theorem terminalLiveSecondKeyInput_eq {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (shapes : List (ForestNodeShape k M roots n)) (t : ℕ)
    (i : Fin (descentLevelShapes shapes t).length) :
    let L := descentLevelLayout s shapes t
    let node := (descentLevelShapes shapes t).get i
    terminalLiveSecondKeyInput (terminalLevelInput s a shapes t, terminalRawNode node, i.val) =
      terminalSecondKeyInput L s (descentLevelAddresses s a shapes t) i := by
  dsimp only
  let node := (descentLevelShapes shapes t).get i
  have hRound : (terminalRecipeRoundTable (M := M) s).getD node.round.val (0, 0) =
      (s.B M node.round, if h : node.round.val + 1 < k then s.r M (RealisationLayout.asStep node.round h) else 0) :=
    List.getD_ofFn _ node.round _
  have hAddr : terminalNodeAddresses (terminalAddressTable a, terminalRawNode node) =
      terminalAddressList (a node.address.root node.round) := by
    unfold terminalNodeAddresses
    change ((terminalAddressTable a).getD node.address.root.val []).getD node.round.val [] = _
    rw [show (terminalAddressTable a).getD node.address.root.val [] =
        List.ofFn (fun round => terminalAddressList (a node.address.root round)) from
        List.getD_ofFn _ node.address.root _, List.getD_ofFn]
  unfold terminalLiveSecondKeyInput terminalSecondKeyInput terminalMemberParameters
  change ((i.val, node.round.val, m, _, _),
     terminalRawHistories (terminalNodeAddresses (terminalAddressTable a, terminalRawNode node)) node.shape.code) = _
  rw [hAddr, terminalRawHistories_eq]
  change ((i.val, node.round.val, m, ((terminalRecipeRoundTable (M := M) s).getD node.round.val (0, 0)).1,
      ((terminalRecipeRoundTable (M := M) s).getD node.round.val (0, 0)).2), _) = _
  rw [hRound]
  rfl

theorem terminalLevelSecondKeys_eq {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (shapes : List (ForestNodeShape k M roots n)) (t : ℕ) :
    let L := descentLevelLayout s shapes t
    terminalLevelSecondKeys k (terminalLevelInput s a shapes t) =
      (L.secondRecipes s (descentLevelAddresses s a shapes t)).map Prod.fst := by
  unfold terminalLevelSecondKeys terminalLevelMembers
  dsimp only [terminalLevelInput]
  rw [terminalFilterLevel_eq, ← terminalSecondKeys_eq, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  exact congrArg (terminalSecondKeys k) (terminalLiveSecondKeyInput_eq s a shapes t i)


abbrev TerminalFirstKeyInput := (ℕ × ℕ × ℕ) × TerminalRawShape
abbrev TerminalFirstKeyInputEncoding := encProd (encProd encUnary (encProd encUnary encUnary)) TerminalRawShapeEncoding

def terminalFirstKeys (p : TerminalFirstKeyInput) : List TerminalKey :=
  let (i, m, B) := p.1
  [i, 0] :: p.2.zipIdx.flatMap fun (history, h) =>
    (List.range (history.headD 0)).flatMap fun b =>
      (List.range B).flatMap fun y => (List.range m).map fun addr => [i, 1, h, b, y, addr]

theorem terminalFirstKeys_polyTime :
    ComputableInPolyTime terminalFirstKeys TerminalFirstKeyInputEncoding (encList TerminalKeyEncoding) := by
  let input := TerminalFirstKeyInputEncoding
  let historyEnc := encProd (encList encUnary) encUnary
  let envH := encProd input historyEnc
  let envB := encProd envH encUnary
  let envY := encProd envB encUnary
  let envA := encProd envY encUnary
  let hHistory := ComputableInPolyTime.snd input historyEnc
  let hP := ComputableInPolyTime.id' (encIn := input)
  let hWithBucket := ComputableInPolyTime.id' (encIn := envB)
  let hWithColumn := ComputableInPolyTime.id' (encIn := envY)
  let hWithAddress := ComputableInPolyTime.id' (encIn := envA)
  have hWord := ComputableInPolyTime.cons' hWithAddress.fst'.fst'.fst'.fst'.fst'.fst'
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.cons' hWithAddress.fst'.fst'.fst'.snd'.snd'
        (ComputableInPolyTime.cons' hWithAddress.fst'.fst'.snd'
          (ComputableInPolyTime.cons' hWithAddress.fst'.snd'
            (ComputableInPolyTime.cons' hWithAddress.snd' (ComputableInPolyTime.const []))))))
  have hAddrs := ComputableInPolyTime.mapWithInput
    (f := fun (p : ((TerminalFirstKeyInput × (List ℕ × ℕ)) × ℕ) × ℕ) addr =>
      [p.1.1.1.1.1, 1, p.1.1.2.2, p.1.2, p.2, addr])
    (ComputableInPolyTime.range.comp hWithColumn.fst'.fst'.fst'.fst'.snd'.fst') hWord
  have hColumns := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : (TerminalFirstKeyInput × (List ℕ × ℕ)) × ℕ) y =>
      (List.range p.1.1.1.2.1).map fun addr => [p.1.1.1.1, 1, p.1.2.2, p.2, y, addr])
    (ComputableInPolyTime.range.comp hWithBucket.fst'.fst'.fst'.snd'.snd') hAddrs
  have hBuckets := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : TerminalFirstKeyInput × (List ℕ × ℕ)) b =>
      (List.range p.1.1.2.2).flatMap fun y =>
        (List.range p.1.1.2.1).map fun addr => [p.1.1.1, 1, p.2.2, b, y, addr])
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.listHeadDWithInput hHistory.fst'
      (ComputableInPolyTime.const 0))) hColumns
  have hKeys := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : TerminalFirstKeyInput) (hist : List ℕ × ℕ) =>
      (List.range (hist.1.headD 0)).flatMap fun b => (List.range p.1.2.2).flatMap fun y =>
        (List.range p.1.2.1).map fun addr => [p.1.1, 1, hist.2, b, y, addr])
    ((ComputableInPolyTime.zipIdx (encList encUnary)).comp hP.snd') hBuckets
  exact ComputableInPolyTime.cons' (ComputableInPolyTime.cons' hP.fst'.fst'
    (ComputableInPolyTime.const [0])) hKeys

private theorem terminalFirstKey_member_eq {k M : ℕ} (L : RealisationLayout k M) (m : ℕ)
    (i : Fin L.count) :
    terminalFirstKeys ((i.val, m, L.width i), (L.shape i).code) =
      ((L.constantKey i, fun (_ : L.States m) => (1 : ℤ)) ::
        (List.finRange (L.shape i).historyCount).flatMap fun h =>
          (List.finRange ((L.shape i).buckets h)).flatMap fun b =>
            (List.finRange (L.width i)).flatMap fun y =>
              (List.finRange m).map fun addr =>
                (L.tableKey i ⟨h, b⟩ y addr, fun E => (L.state E i).table ⟨L.round i, le_rfl⟩ ⟨h, b⟩ y addr)).map Prod.fst := by
  unfold terminalFirstKeys Shape.code
  dsimp only
  rw [zipIdx_map_finRange, List.flatMap_map, List.map_cons]
  congr 1
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro h _
  simp only [List.headD_cons]
  rw [range_eq_finRange ((L.shape i).buckets h), List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro b _
  rw [range_eq_finRange (L.width i), List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro y _
  rw [range_eq_finRange m, List.map_map, List.map_map]
  rfl

def terminalLiveFirstKeyInput (p : TerminalMemberInput) : TerminalFirstKeyInput :=
  ((p.2.2, p.1.1.2, (terminalMemberParameters p).1), p.2.1.2.2)

private theorem terminalLiveFirstKeyInput_polyTime :
    ComputableInPolyTime terminalLiveFirstKeyInput TerminalMemberInputEncoding TerminalFirstKeyInputEncoding := by
  let h := ComputableInPolyTime.id' (encIn := TerminalMemberInputEncoding)
  exact (h.snd'.snd'.prod (h.fst'.fst'.snd'.prod terminalMemberParameters_polyTime.fst')).prod h.snd'.fst'.snd'.snd'

def terminalLevelFirstKeys (p : TerminalLevelInput) : List TerminalKey :=
  (terminalLevelMembers p).flatMap (fun m => terminalFirstKeys (terminalLiveFirstKeyInput (p, m)))

theorem terminalLevelFirstKeys_polyTime :
    ComputableInPolyTime terminalLevelFirstKeys TerminalLevelInputEncoding (encList TerminalKeyEncoding) :=
  ComputableInPolyTime.flatMapWithInput terminalLevelMembers_polyTime
    (terminalFirstKeys_polyTime.comp terminalLiveFirstKeyInput_polyTime)

theorem terminalLevelFirstKeys_eq {k M m roots n : ℕ} (s : Schedule k)
    (a : Fin roots → Addresses k M m) (shapes : List (ForestNodeShape k M roots n)) (t : ℕ) :
    let L := descentLevelLayout s shapes t
    terminalLevelFirstKeys (terminalLevelInput s a shapes t) = (L.firstRecipes m).map Prod.fst := by
  unfold terminalLevelFirstKeys terminalLevelMembers
  dsimp only [terminalLevelInput]
  rw [terminalFilterLevel_eq, RealisationLayout.firstRecipes, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  let node := (descentLevelShapes shapes t).get i
  let L := descentLevelLayout s shapes t
  have hRound : (terminalRecipeRoundTable (M := M) s).getD node.round.val (0, 0) =
      (s.B M node.round, if h : node.round.val + 1 < k then s.r M (RealisationLayout.asStep node.round h) else 0) :=
    List.getD_ofFn _ node.round _
  change terminalFirstKeys ((i.val, m, ((terminalRecipeRoundTable (M := M) s).getD node.round.val (0, 0)).1),
    node.shape.code) = _
  rw [hRound]
  exact terminalFirstKey_member_eq L m i

end Obfuscation.FE1

end
