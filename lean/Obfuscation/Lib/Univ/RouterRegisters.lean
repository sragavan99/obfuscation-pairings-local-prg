module

public import Obfuscation.Lib.Univ.OrbitCircuit
public import Obfuscation.Lib.Univ.RouteProgramPrint
import Mathlib.Data.List.GetD

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits.Boolean.UpperBounds (benesRoute benesSwitchCount)

def registerBit (width : ℕ) (b : Bool) : Register width :=
  if b then 1 else 0

theorem registerBit_toNat {width : ℕ} (h : 0 < width) (b : Bool) :
    (registerBit width b).toNat = b.toNat := by
  cases b <;> simp [registerBit, h]

theorem registerBit_nonzero {width : ℕ} (h : 0 < width) (b : Bool) :
    (registerBit width b ≠ 0) ↔ b = true := by
  cases b <;> simp [registerBit, h.ne']

structure RegisterRouteData (order demandCount width : ℕ) where
  image : Fin (2 ^ order) → Register width
  inverse : Fin (2 ^ order) → Register width
  source : Fin demandCount → Register width
  target : Fin demandCount → Register width
  active : Fin demandCount → Register width

namespace RegisterRouteData

variable {order count width : ℕ}

/-- Read active requests in their original order, ignoring cleared entries. -/
def demands (data : RegisterRouteData order count width) : List DemandData :=
  (List.finRange count).filterMap fun j =>
    if data.active j = 0 then none else some ((data.source j).toNat, (data.target j).toNat)

/-- Relate the two register tables and active requests to the frozen routing call. -/
def Represents (data : RegisterRouteData order count width)
    (π : Equiv.Perm (Fin (2 ^ order))) (ds : Array WireDemand) : Prop :=
  (∀ j, data.image j = BitVec.ofNat width (π j).val) ∧
    (∀ j, data.inverse j = BitVec.ofNat width (π.symm j).val) ∧
    data.demands = ds.toList.map WireDemand.asData

def castPorts (k : ℕ) : Fin (2 * 2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finCongr (by rw [pow_succ, Nat.mul_comm])

def color {k : ℕ} (data : RegisterRouteData (k + 1) count width) (port : Register width) :
    Register width :=
  registerColor (data.image ∘ castPorts k) (data.inverse ∘ castPorts k) port

def inputSwitches {k : ℕ} (data : RegisterRouteData (k + 1) count width) :
    Fin (2 ^ k) → Register width :=
  fun j => data.color (data.inverse (halfPort false j))

def outputSwitches {k : ℕ} (data : RegisterRouteData (k + 1) count width) :
    Fin (2 ^ k) → Register width :=
  fun j => data.color (BitVec.ofNat width j.val)

private theorem permTable_conjugate {a b : ℕ} (h : a = b) (π : Equiv.Perm (Fin b)) :
    permTable ((finCongr h).trans (π.trans (finCongr h).symm)) = permTable π := by
  subst b
  rfl

private theorem color_value {k : ℕ} (data : RegisterRouteData (k + 1) count width)
    {π : Equiv.Perm (Fin (2 ^ (k + 1)))} {ds : Array WireDemand}
    (hr : data.Represents π ds) (hw : 2 ^ (k + 1) ≤ 2 ^ width) (j : Fin (2 ^ (k + 1))) :
    data.color (BitVec.ofNat width j.val) = registerBit width
      (routeColor (2 ^ k) (permTable π) j.val) := by
  let e := castPorts k
  let π' := e.trans (π.trans e.symm)
  have hi : data.image ∘ e = fun i => BitVec.ofNat width (π' i).val := funext fun i => hr.1 (e i)
  have hj : data.inverse ∘ e = fun i => BitVec.ofNat width (π'.symm i).val :=
    funext fun i => hr.2.1 (e i)
  have hSize : 2 * 2 ^ k ≤ 2 ^ width := by rw [Nat.mul_comm, ← pow_succ]; exact hw
  have hTab : permTable π' = permTable π := permTable_conjugate _ _
  unfold color
  change registerColor (data.image ∘ e) (data.inverse ∘ e) (BitVec.ofNat width (e.symm j).val) = _
  rw [hi, hj, registerColor_value hSize π' (e.symm j), hTab]
  rfl

private theorem outerSwitches_value {k : ℕ} (hBits : RouteBitLaw)
    (data : RegisterRouteData (k + 2) count width)
    {π : Equiv.Perm (Fin (2 ^ (k + 2)))} {ds : Array WireDemand}
    (hr : data.Represents π ds) (hw : 2 ^ (k + 2) ≤ 2 ^ width) (j : Fin (2 ^ (k + 1))) :
    data.inputSwitches j = registerBit width ((routeInputSwitches k π).get j) ∧
      data.outputSwitches j = registerBit width ((routeOutputSwitches k π).get j) := by
  have hLower : (halfPort false j).val = j.val := by simp [halfPort, switchPort, Vector.get]
  have hIn := congrArg (fun l : List Bool => l.getD j.val false) (hBits.outer k π).1
  have hOut := congrArg (fun l : List Bool => l.getD j.val false) (hBits.outer k π).2
  have read (cfg : Vector Bool (2 ^ (k + 1))) :
      cfg.toList.getD j.val false = cfg.get j := by
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]
    simp [Vector.get]
  change (routeInputSwitches k π).toList.getD j.val false = _ at hIn
  change (routeOutputSwitches k π).toList.getD j.val false = _ at hOut
  rw [read, List.getD_eq_getElem _ _ (by simp [outerInputWord])] at hIn
  rw [read, List.getD_eq_getElem _ _ (by simp [outerOutputWord])] at hOut
  have hInv : (permTable π).2.getD j.val 0 = (π.symm (halfPort false j)).val := by
    simp only [permTable]
    have hPort := (halfPort false j).isLt
    rw [hLower] at hPort
    rw [List.getD_eq_getElem _ _ (by simp [hPort]), List.getElem_ofFn]
    exact congrArg (fun i => (π.symm i).val) (Fin.ext hLower.symm)
  unfold outputSwitches outerOutputWord at *
  unfold inputSwitches
  have he : data.color (BitVec.ofNat width j.val) =
      registerBit width (routeColor (2 ^ (k + 1)) (permTable π) j.val) := by
    simpa only [hLower] using color_value data hr hw (halfPort false j)
  rw [hr.2.1, color_value data hr hw, he]
  simp only [outerInputWord, List.getElem_map, List.getElem_range, hInv] at hIn hOut
  rw [hIn, hOut]
  exact ⟨rfl, rfl⟩

/-- Restrict a permutation table to one child. The outer switches choose the queried
half, and the residue gives the child's port number. -/
def childTable {k : ℕ} (table : Fin (2 ^ (k + 1)) → Register width)
    (switches : Fin (2 ^ k) → Register width) (side : Bool) (j : Fin (2 ^ k)) :
    Register width :=
  let a := BitVec.ofNat width (j.val + if side != decide (switches j ≠ 0) then 2 ^ k else 0)
  BitVec.ofNat width ((RegisterSynthesis.read table a 0).toNat % 2 ^ k)

private theorem childTable_value {k : ℕ} (hw : 2 ^ (k + 1) ≤ 2 ^ width) (hw' : 0 < width)
    (π : Equiv.Perm (Fin (2 ^ (k + 1)))) (cfg : Vector Bool (2 ^ k)) (side : Bool) (j : Fin (2 ^ k)) :
    childTable (fun i => BitVec.ofNat width (π i).val) (fun i => registerBit width (cfg.get i)) side j =
      BitVec.ofNat width ((π (switchPort cfg side j)).val % 2 ^ k) := by
  have hBit : decide (registerBit width (cfg.get j) ≠ 0) = cfg.get j := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact registerBit_nonzero hw' _
  let addr := switchPort cfg side j
  unfold childTable
  rw [hBit]
  change BitVec.ofNat width ((RegisterSynthesis.read _ (BitVec.ofNat width addr.val) 0).toNat % _) = _
  rw [RegisterSynthesis.read_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (addr.isLt.trans_le hw),
    dite_eq_left addr.isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((π addr).isLt.trans_le hw)]

/-- Build the child's data without moving active entries. Clearing a flag implements
filtering and leaves both the entry order and the circuit's storage layout fixed. -/
def child {k : ℕ} (data : RegisterRouteData (k + 1) count width) (side : Bool) :
    RegisterRouteData k count width :=
  ⟨childTable data.image data.outputSwitches side, childTable data.inverse data.inputSwitches side,
    fun r => BitVec.ofNat width ((data.source r).toNat / 2),
    fun r => BitVec.ofNat width ((data.target r).toNat / 2),
    fun r => registerBit width (data.active r != 0 &&
      splitLane (2 ^ k, k, List.ofFn (fun j => data.inputSwitches j != 0), side)
        ((data.source r).toNat, (data.target r).toNat))⟩

private theorem child_demands {k : ℕ}
    (data : RegisterRouteData (k + 1) count width) (side : Bool) (hw : 0 < width) :
    (data.child side).demands =
      childDemandList (2 ^ k, k, List.ofFn (fun j => data.inputSwitches j != 0), side) data.demands := by
  unfold demands childDemandList
  generalize List.finRange count = candidates
  induction candidates with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.filterMap_cons] at ih ⊢
    let q := ((data.source r).toNat, (data.target r).toNat)
    let c := (2 ^ k, k, List.ofFn (fun j => data.inputSwitches j != 0), side)
    have hA : ((data.child side).source r).toNat = (data.source r).toNat / 2 := by
      change (BitVec.ofNat width ((data.source r).toNat / 2)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        ((Nat.div_le_self _ 2).trans_lt (data.source r).isLt)]
    have hB : ((data.child side).target r).toNat = (data.target r).toNat / 2 := by
      change (BitVec.ofNat width ((data.target r).toNat / 2)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        ((Nat.div_le_self _ 2).trans_lt (data.target r).isLt)]
    have hAct : (data.child side).active r = registerBit width (data.active r != 0 && splitLane c q) := rfl
    rw [hA, hB, hAct, ih]
    by_cases ha : data.active r = 0
    · have hFalse : (data.active r != 0) = false := by simp [ha]
      rw [hFalse, ite_eq_left ha]
      rfl
    · have hTrue : (data.active r != 0) = true := by simpa only [bne_iff_ne] using ha
      rw [hTrue, ite_eq_right ha]
      cases hf : splitLane c q
      · have hf' : splitLane (2 ^ k, k, List.ofFn fun j => data.inputSwitches j != 0, side)
            ((data.source r).toNat, (data.target r).toNat) = false := hf
        simp only [Bool.true_and, registerBit, Bool.false_eq_true, ite_false, List.filter_cons, hf', ite_true]
      · have hf' : splitLane (2 ^ k, k, List.ofFn fun j => data.inputSwitches j != 0, side)
            ((data.source r).toNat, (data.target r).toNat) = true := hf
        have hn : registerBit width true ≠ 0 := (registerBit_nonzero hw true).2 rfl
        simp only [Bool.true_and, ite_eq_right hn, List.filter_cons, hf', ite_true, List.map_cons,
          shrinkDemand]

theorem child_represents {k : ℕ} (hBits : RouteBitLaw)
    (data : RegisterRouteData (k + 2) count width) (side : Bool)
    {π : Equiv.Perm (Fin (2 ^ (k + 2)))} {π' : Equiv.Perm (Fin (2 ^ (k + 1)))}
    {ds : Array WireDemand} (hr : data.Represents π ds) (hw : 2 ^ (k + 2) ≤ 2 ^ width)
    (hw' : 0 < width)
    (hChild : childPermutation π (routeOutputSwitches k π) (routeInputSwitches k π) side = some π') :
    (data.child side).Represents π' (childDemands (splitDemands (routeInputSwitches k π) ds) side) := by
  let input := routeInputSwitches k π
  let output := routeOutputSwitches k π
  have inputEq : data.inputSwitches = fun j => registerBit width (input.get j) :=
    funext fun j => (outerSwitches_value hBits data hr hw j).1
  have outputEq : data.outputSwitches = fun j => registerBit width (output.get j) :=
    funext fun j => (outerSwitches_value hBits data hr hw j).2
  have hin : (List.ofFn fun j => data.inputSwitches j != 0) = input.toList := by
    apply List.ext_getElem (by simp)
    simp only [List.getElem_ofFn, inputEq, Vector.getElem_toList]
    intro i hi hi'
    have h := registerBit_nonzero hw' (input.get ⟨i, by simpa using hi⟩)
    apply Bool.eq_iff_iff.mpr
    change (registerBit width (input.get ⟨i, by simpa using hi⟩) != 0) = true ↔
      input.get ⟨i, by simpa using hi⟩ = true
    simpa only [bne_iff_ne] using h
  have hImg : data.image = fun j => BitVec.ofNat width (π j).val := funext hr.1
  have hInv : data.inverse = fun j => BitVec.ofNat width (π.symm j).val := funext hr.2.1
  have hR : (data.child side).demands =
      (childDemands (splitDemands input ds) side).toList.map WireDemand.asData := by
    rw [child_demands data side hw', hin, hr.2.2]
    obtain ⟨hF, hS⟩ := splitDemands_children input ds
    cases side
    · exact hF.symm
    · exact hS.symm
  unfold childPermutation checkedPermutation at hChild
  dsimp only at hChild
  split at hChild
  · injection hChild with hChild
    subst π'
    refine ⟨?_, ?_, hR⟩
    · intro j
      change childTable data.image data.outputSwitches side j = _
      rw [hImg, outputEq, childTable_value hw hw']
      change BitVec.ofNat width ((π (switchPort output side j)).val % 2 ^ (k+1)) =
        BitVec.ofNat width ((Vector.ofFn fun port => (⟨(π (switchPort output side port)).val %
          2 ^ (k+1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (k+1)))).get j).val
      simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
      rfl
    · intro j
      change childTable data.inverse data.inputSwitches side j = _
      rw [hInv, inputEq, childTable_value hw hw']
      change BitVec.ofNat width ((π.symm (switchPort input side j)).val % 2 ^ (k+1)) =
        BitVec.ofNat width ((Vector.ofFn fun port => (⟨(π.symm (switchPort input side port)).val %
          2 ^ (k+1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ (k+1)))).get j).val
      simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
      rfl
  · contradiction

/-- At a nonterminal node a bypass control is set just when one active demand stays
within that pair. -/
def bypass (data : RegisterRouteData order count width) (pair : ℕ) : Register width :=
  registerBit width ((List.finRange count).any fun i =>
    data.active i != 0 &&
      localDemand pair ((data.source i).toNat, (data.target i).toNat))

private theorem bypass_eq {k : ℕ} (data : RegisterRouteData (k + 1) count width) (j : Fin (2 ^ k)) :
    data.bypass j.val = registerBit width ((bypassWord (2 ^ k) data.demands).getD j.val false) := by
  unfold bypass bypassWord
  rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne]
  unfold demands
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi, test⟩
    exact ⟨_, ⟨i, ite_eq_right hi⟩, test⟩
  · rintro ⟨p, ⟨i, hi⟩, test⟩
    split at hi
    · contradiction
    · obtain ⟨rfl⟩ := hi
      exact ⟨i, by assumption, test⟩

/-- At width two the network consists of one bypass and one recorded switch bit. -/
def anyActive (data : RegisterRouteData order count width) : Register width :=
  registerBit width ((List.finRange count).any fun i => data.active i != 0)

private theorem anyActive_value (data : RegisterRouteData order count width) :
    data.anyActive = registerBit width (!data.demands.isEmpty) := by
  unfold anyActive demands
  congr 1
  generalize List.finRange count = candidates
  induction candidates with
  | nil => rfl
  | cons i rest ih =>
    rw [List.any_cons, List.filterMap_cons]
    by_cases h : data.active i = 0
    · have hn : (data.active i != 0) = false := by simp [h]
      simpa only [hn, Bool.false_or, ite_eq_left h] using ih
    · have hn : (data.active i != 0) = true := bne_iff_ne.mpr h
      rw [hn, Bool.true_or, ite_eq_right h]
      rfl

/-- Print the two control arrays with a fixed recursive circuit layout. Inactive
items occupy registers but do not contribute to lane selection or bypasses. -/
def controls : (order : ℕ) → RegisterRouteData order count width →
    List (Register width) × List (Register width)
  | 0, _ => ([], [])
  | 1, data => ([registerBit width (data.image 0 != 0)], [data.anyActive])
  | k + 2, data =>
    let f := controls (k + 1) (data.child false)
    let g := controls (k + 1) (data.child true)
    (List.ofFn data.inputSwitches ++ (f.1 ++ g.1) ++ List.ofFn data.outputSwitches,
      (List.range (2 ^ (k + 1))).map data.bypass ++ (f.2 ++ g.2))

theorem controls_length (order : ℕ) (data : RegisterRouteData order count width) :
    (data.controls order).1.length = benesSwitchCount order ∧
      (data.controls order).2.length = bypassWidth order := by
  induction order using Nat.strong_induction_on with
  | ind order ih =>
    match order with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl⟩
    | k + 2 =>
      obtain ⟨hf₁, hf₂⟩ := ih (k + 1) (by omega) (data.child false)
      obtain ⟨hg₁, hg₂⟩ := ih (k + 1) (by omega) (data.child true)
      simp only [controls, List.length_append, List.length_ofFn, List.length_map, List.length_range,
        hf₁, hf₂, hg₁, hg₂]
      refine ⟨rfl, ?_⟩
      change 2 ^ (k + 1) + (bypassWidth (k + 1) + bypassWidth (k + 1)) =
        2 ^ (k + 1) + 2 * bypassWidth (k + 1)
      omega

set_option maxHeartbeats 1000000 in
theorem controls_value (hBits : RouteBitLaw) (hStrip : RouteStrippingLaw) (hw' : 0 < width)
    (order : ℕ) (data : RegisterRouteData order count width)
    (hw : 2 ^ order ≤ 2 ^ width) {π : Equiv.Perm (Fin (2 ^ order))} {ds : Array WireDemand}
    (hr : data.Represents π ds) {sw bp : Array Bool} (hRoute : routeForward order π ds = some (sw, bp)) :
    (data.controls order).1 = sw.toList.map (registerBit width) ∧
      (data.controls order).2 = bp.toList.map (registerBit width) := by
  induction order using Nat.strong_induction_on generalizing ds sw bp with
  | ind order ih =>
    match order with
    | 0 =>
      simp only [routeForward, Option.some.injEq, Prod.mk.injEq] at hRoute
      rcases hRoute with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | 1 =>
      simp only [routeForward, Option.some.injEq, Prod.mk.injEq] at hRoute
      rcases hRoute with ⟨rfl, rfl⟩
      simp only [controls, hBits.base, List.map_cons, List.map_nil]
      constructor
      · have hRead : (permTable π).1.getD 0 0 = (π 0).val := rfl
        have hNat : (data.image 0).toNat = (π 0).val := by
          rw [hr.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((π 0).isLt.trans_le hw)]
        have hBit : (data.image 0 != 0) = decide ((permTable π).1.getD 0 0 ≠ 0) := by
          rw [hRead, ← hNat]
          apply Bool.eq_iff_iff.mpr
          simp only [bne_iff_ne, decide_eq_true_eq]
          apply not_congr
          constructor
          · intro h
            rw [h]
            rfl
          · intro h
            exact BitVec.eq_of_toNat_eq h
        rw [hBit]
      · rw [anyActive_value, hr.2.2]
        simp
    | k + 2 =>
      let i := routeInputSwitches k π
      let o := routeOutputSwitches k π
      let s := splitDemands i ds
      obtain ⟨πF, hF, _⟩ := childPermutation_spec π o i false (hStrip k π)
      obtain ⟨πS, hS, _⟩ := childPermutation_spec π o i true (hStrip k π)
      obtain ⟨fsw, fbp, hf, _, _⟩ := routeForward_length hStrip (k + 1) πF s.first
      obtain ⟨ssw, sbp, hg, _, _⟩ := routeForward_length hStrip (k + 1) πS s.second
      rw [routeForward_step] at hRoute
      change (do
        let a ← childPermutation π o i false
        let b ← childPermutation π o i true
        let f ← routeForward (k + 1) a s.first
        let g ← routeForward (k + 1) b s.second
        pure (i.toArray ++ f.1 ++ g.1 ++ o.toArray, s.bypasses ++ f.2 ++ g.2)) = _ at hRoute
      simp only [hF, hS, hf, hg, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at hRoute
      rcases hRoute with ⟨rfl, rfl⟩
      have childWidth : 2 ^ (k + 1) ≤ 2 ^ width :=
        (Nat.pow_le_pow_right (by decide) (by omega)).trans hw
      have hRF := child_represents hBits data false hr hw hw' hF
      have hRS := child_represents hBits data true hr hw hw' hS
      obtain ⟨hf₁, hf₂⟩ := ih (k + 1) (by omega) (data.child false) childWidth hRF hf
      obtain ⟨hg₁, hg₂⟩ := ih (k + 1) (by omega) (data.child true) childWidth hRS hg
      have hIn : List.ofFn data.inputSwitches = i.toList.map (registerBit width) := by
        apply List.ext_getElem (by simp)
        intro j h₁ h₂
        have hj : j < 2 ^ (k + 1) := by simpa using h₁
        rw [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]
        change data.inputSwitches ⟨j, hj⟩ = registerBit width (i.get ⟨j, hj⟩)
        exact (outerSwitches_value hBits data hr hw ⟨j, hj⟩).1
      have hOut : List.ofFn data.outputSwitches = o.toList.map (registerBit width) := by
        apply List.ext_getElem (by simp)
        intro j h₁ h₂
        have hj : j < 2 ^ (k + 1) := by simpa using h₁
        rw [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]
        change data.outputSwitches ⟨j, hj⟩ = registerBit width (o.get ⟨j, hj⟩)
        exact (outerSwitches_value hBits data hr hw ⟨j, hj⟩).2
      have hBypass : (List.range (2 ^ (k + 1))).map data.bypass =
          s.bypasses.toList.map (registerBit width) := by
        rw [splitDemands_bypassWord, ← hr.2.2]
        apply List.ext_getElem (by simp [bypassWord])
        intro j h₁ h₂
        have hj : j < 2 ^ (k + 1) := by simpa using h₁
        have hGet : j < (bypassWord (2 ^ (k + 1)) data.demands).length := by simp [bypassWord, hj]
        simpa only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hGet] using
          bypass_eq data ⟨j, hj⟩
      simp only [controls, hIn, hOut, hBypass, hf₁, hf₂, hg₁, hg₂, Array.toList_append,
        Vector.toList_toArray, List.map_append, List.append_assoc]
      exact ⟨trivial, trivial⟩

end RegisterRouteData

end Obfuscation.Universal

end
