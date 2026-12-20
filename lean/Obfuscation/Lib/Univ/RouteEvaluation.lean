module

public import Obfuscation.Lib.Univ.AssemblyEvaluation
public import Obfuscation.Lib.Univ.RouteDemandProof
import Mathlib.Data.List.GetD

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount)

def laneArm (side : Bool) : Fin 2 := ⟨side.toNat, by cases side <;> decide⟩

theorem laneArm_testBit (p : ℕ) : (laneArm (p.testBit 0)).val = p % 2 := by
  have hMod := Nat.mod_lt p (by decide : 0 < 2)
  rcases (show p % 2 = 0 ∨ p % 2 = 1 by omega) with h | h <;> simp [laneArm, h]

/-- The exact converted two-port switch, in logical low/high order. -/
def RouterSwitchLaw : Prop :=
  ∀ low high c side : Bool, evalCircuit benesSwitch ![low, high, c] (laneArm side) =
    if side != c then high else low

def ArrayWordMatches (bits : ℕ → Bool) (start : ℕ) (word : Array Bool) : Prop :=
  ∀ j < word.size, bits (start + j) = word[j]?.getD false

theorem ArrayWordMatches.append_left {bits : ℕ → Bool} {start : ℕ} {x y : Array Bool}
    (h : ArrayWordMatches bits start (x ++ y)) : ArrayWordMatches bits start x := by
  intro j hj
  rw [h j (by simp; omega), Array.getElem?_append_left hj]

theorem ArrayWordMatches.append_right {bits : ℕ → Bool} {start : ℕ} {x y : Array Bool}
    (h : ArrayWordMatches bits start (x ++ y)) : ArrayWordMatches bits (start + x.size) y := by
  intro j hj
  rw [Nat.add_assoc, h (x.size + j) (by simp [hj]), Array.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

private theorem vectorWord_read {k : ℕ} {cfg : Vector Bool (2 ^ k)} {bits : ℕ → Bool} {start : ℕ}
    (h : ArrayWordMatches bits start cfg.toArray) (p : ℕ) :
    bits (start + reversePort k p) = cfg.getD (reversePort k p) false := by
  have hp := reversePort_lt k p
  rw [h _ (cfg.size_toArray.symm ▸ hp)]
  rw [Array.getElem?_eq_getElem (cfg.size_toArray.symm ▸ hp)]
  simp [Vector.getD, Array.getD, hp, cfg.size_toArray]

def portLane {k : ℕ} (c : Vector Bool (2 ^ k)) (p : ℕ) : Bool :=
  p.testBit 0 != c.getD (reversePort k (p / 2)) false

theorem portLane_target {k : ℕ} (c : Vector Bool (2 ^ k)) (w : WireDemand) :
    portLane c w.target = targetLane c w := rfl

theorem portLane_source {k : ℕ} (c : Vector Bool (2 ^ k)) (w : WireDemand) :
    portLane c w.source = demandLane c w := rfl

private theorem routerExit_value {k sw : ℕ} {src : ℕ → Signal} {width : ℕ} {bits vals : ℕ → Bool}
    (law : RouterSwitchLaw) {i : Vector Bool (2 ^ k)} (hI : ArrayWordMatches bits sw i.toArray)
    (q : ℕ) (side : Bool) (hEq : (routerExit k sw src q).Equations width bits vals) :
    (childRouterSource k sw side.toNat q).value width bits vals =
      (src (2 * q + (side != i.getD (reversePort k q) false).toNat)).value width bits vals := by
  have h := hEq (laneArm side)
  change vals (2 * (sw + reversePort k q) + side.toNat) = evalCircuit benesSwitch
    ![(src (2 * q)).value width bits vals, (src (2 * q + 1)).value width bits vals,
      bits (sw + reversePort k q)] (laneArm side) at h
  rw [law, vectorWord_read hI] at h
  change vals (2 * (sw + reversePort k q) + side.toNat) = _
  rw [h]
  cases side != i.getD (reversePort k q) false <;> simp

private theorem routedInput_entry {k sw bp : ℕ} (hk : 0 < k) (allow : Bool) (p : ℕ)
    (h : ¬ ((allow && p.testBit 0) = true)) :
    routedInput (k + 1) sw bp allow p =
      blockOutput (sw + outSwitchOffset k + reversePort k (p / 2)) (p % 2) := by
  unfold routedInput
  rw [ite_eq_right h]
  cases k with
  | zero => omega
  | succ k => rfl

def childReturnSignal (k sw bp : ℕ) (side : Bool) (pair : ℕ) : Signal :=
  if side then routedInput k (secondChildSwitches k sw) (secondChildBypasses k bp) true pair
  else routedInput k (firstChildSwitches k sw) (firstChildBypasses k bp) true pair

private theorem routerEntry_value {k sw bp width : ℕ} {bits vals : ℕ → Bool}
    (law : RouterSwitchLaw) {o : Vector Bool (2 ^ k)}
    (hO : ArrayWordMatches bits (sw + outSwitchOffset k) o.toArray)
    (p : ℕ) (hEq : (routerEntry k sw bp (p / 2)).Equations width bits vals) :
    (blockOutput (sw + outSwitchOffset k + reversePort k (p / 2)) (p % 2)).value width bits vals =
      (childReturnSignal k sw bp (portLane o p) (p / 2)).value width bits vals := by
  have h := hEq (laneArm (p.testBit 0))
  change vals (2 * (sw + outSwitchOffset k + reversePort k (p / 2)) +
    (laneArm (p.testBit 0)).val) = evalCircuit benesSwitch
      ![(routedInput k (firstChildSwitches k sw) (firstChildBypasses k bp) true (p / 2)).value width bits vals,
        (routedInput k (secondChildSwitches k sw) (secondChildBypasses k bp) true (p / 2)).value width bits vals,
        bits (sw + outSwitchOffset k + reversePort k (p / 2))] (laneArm (p.testBit 0)) at h
  rw [laneArm_testBit, law, vectorWord_read hO] at h
  change vals (2 * (sw + outSwitchOffset k + reversePort k (p / 2)) + p % 2) = _
  rw [h]
  unfold childReturnSignal portLane
  split <;> rfl

private theorem routerNode_return {k sw bp width : ℕ} (hk : 0 < k) {allow : Bool} {src : ℕ → Signal}
    {bits vals : ℕ → Bool} (law : RouterSwitchLaw) {o : Vector Bool (2 ^ k)}
    (hO : ArrayWordMatches bits (sw + outSwitchOffset k) o.toArray)
    (heq : ∀ b ∈ routerBlocks (k + 1) sw bp allow src, b.Equations width bits vals)
    (p : ℕ) (hp : p < 2 ^ (k + 1)) :
    (routedInput (k + 1) sw bp allow p).value width bits vals =
      if (allow && p.testBit 0) && bits (bp + p / 2) then
        (src (2 * (p / 2))).value width bits vals
      else (childReturnSignal k sw bp (portLane o p) (p / 2)).value width bits vals := by
  have hCap := hp
  rw [pow_succ] at hCap
  have hPair : p / 2 < 2 ^ k := by omega
  have hEntry : (routerEntry k sw bp (p / 2)).Equations width bits vals := by
    apply heq
    rw [routerBlocks_step hk]
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (List.mem_map_of_mem (List.mem_range.mpr hPair)))))
  have hEntryV := routerEntry_value law hO p hEntry
  cases hAllow : allow && p.testBit 0
  · rw [routedInput_entry hk allow p (fun h => Bool.noConfusion (hAllow.symm.trans h)), hEntryV]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  · have hOn : allow = true ∧ p.testBit 0 = true := Bool.and_eq_true_iff.mp hAllow
    have hBypass : (routerBypass k sw bp src (p / 2)).Equations width bits vals := by
      apply heq
      rw [routerBlocks_step hk, hOn.1]
      simp only [ite_true, List.mem_append]
      exact .inl (.inl (.inr (List.mem_map_of_mem (List.mem_range.mpr hPair))))
    have hBit : p % 2 = 1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr hOn.2
    change vals (2 * (bp + p / 2)) =
      (if bits (bp + p / 2) then (src (2 * (p / 2))).value width bits vals else
        (blockOutput (sw + outSwitchOffset k + reversePort k (p / 2)) 1).value width bits vals) at hBypass
    rw [← hBit, hEntryV] at hBypass
    unfold routedInput
    simp only [hAllow, ite_true, Bool.true_and, blockOutput, Nat.add_zero, Signal.value, hBypass]

def RouterTracks (order : ℕ) (ds : Array WireDemand) (source output : ℕ → Bool) : Prop :=
  (∀ w ∈ ds, output w.target = source w.source) ∧
    (∀ p < 2 ^ order, (∀ w ∈ ds, w.target ≠ p) → output p = false)

def AllowsDemands (allow : Bool) (ds : Array WireDemand) : Prop :=
  ∀ w ∈ ds, allow = false → w.source / 2 < w.target / 2

private theorem RoutedDemands.source_eq_of_target {k : ℕ} {π : Equiv.Perm (Fin (2 ^ k))}
    {ds : Array WireDemand} (h : RoutedDemands π ds) {x y : WireDemand}
    (hx : x ∈ ds) (hy : y ∈ ds) (he : x.target = y.target) : x.source = y.source := by
  obtain ⟨hxF, hxC, hxP⟩ := h x hx
  obtain ⟨hyF, hyC, hyP⟩ := h y hy
  rw [he, hyP] at hxP
  apply reversePort_inj (hxF.trans hxC) (hyF.trans hyC)
  simpa only [slotIndex_val] using congrArg Fin.val hxP.symm

private theorem trackRouter_base {π : Equiv.Perm (Fin (2 ^ 1))} {ds : Array WireDemand}
    (hDs : RoutedDemands π ds) {sw bp width : ℕ} {allow : Bool} {src : ℕ → Signal}
    {bits vals : ℕ → Bool} (hAllow : AllowsDemands allow ds)
    (hBp : ArrayWordMatches bits bp #[!ds.isEmpty])
    (hEq : ∀ b ∈ routerBlocks 1 sw bp allow src, b.Equations width bits vals) :
    RouterTracks 1 ds (fun p => (src p).value width bits vals)
      (fun p => (routedInput 1 sw bp allow p).value width bits vals) := by
  have hOnly (w : WireDemand) (hw : w ∈ ds) : w.source = 0 ∧ w.target = 1 := by
    obtain ⟨hf, hCap, _⟩ := hDs w hw
    change w.target < 2 at hCap
    omega
  have hBp' : bits bp = !ds.isEmpty := by simpa using hBp 0 (by simp)
  have hVal (h : allow = true) : vals (2 * bp) =
      if !ds.isEmpty then (src 0).value width bits vals else false := by
    have he := hEq ⟨.bypass, bp, .zero, src 0⟩ (by simp [routerBlocks, h])
    change vals (2 * bp) = (if bits bp then (src 0).value width bits vals else false) at he
    rwa [hBp'] at he
  constructor
  · intro w hw
    obtain ⟨hs, ht⟩ := hOnly w hw
    have ha : allow = true := by
      cases h : allow
      · have hf := hAllow w hw h
        omega
      · rfl
    have hNonempty : ds.isEmpty = false := by
      rw [Array.isEmpty_eq_false_iff]
      intro h
      simp [h] at hw
    simp [hs, ht, ha, routedInput, blockOutput, Signal.value, hVal ha, hNonempty]
  · intro p hp hNo
    have hCases : p = 0 ∨ p = 1 := by change p < 2 at hp; omega
    rcases hCases with rfl | rfl
    · simp [routedInput, Signal.value]
    · have hEmpty : ds.isEmpty = true := by
        rw [Array.isEmpty_iff]
        by_contra hNe
        obtain ⟨w, hw⟩ := Array.exists_mem_of_ne_empty ds hNe
        exact hNo w hw (hOnly w hw).2
      cases h : allow
      · simp [routedInput, Signal.value]
      · simp [routedInput, blockOutput, Signal.value, hVal h, hEmpty]

private theorem portLane_undo {k : ℕ} (cfg : Vector Bool (2 ^ k)) (p : ℕ) :
    2 * (p / 2) + (portLane cfg p != cfg.getD (reversePort k (p / 2)) false).toNat = p := by
  have hCancel : (portLane cfg p != cfg.getD (reversePort k (p / 2)) false) = p.testBit 0 := by
    unfold portLane
    cases p.testBit 0 <;> cases cfg.getD (reversePort k (p / 2)) false <;> rfl
  rw [hCancel, ← show (laneArm (p.testBit 0)).val = (p.testBit 0).toNat from rfl, laneArm_testBit]
  omega

private theorem portLane_injective_with_pair {k : ℕ} (cfg : Vector Bool (2 ^ k)) {p q : ℕ}
    (hPair : p / 2 = q / 2) (hLane : portLane cfg p = portLane cfg q) : p = q := by
  rw [← portLane_undo cfg p, ← portLane_undo cfg q, hPair, hLane]

private theorem routerTracks_parent {k : ℕ} {π : Equiv.Perm (Fin (2 ^ (k + 1)))}
    {ds : Array WireDemand} {enter leave : Vector Bool (2 ^ k)} {allow : Bool}
    (hDs : RoutedDemands π ds) (hAllow : AllowsDemands allow ds)
    (hStrip : ∀ p, halfSide (stripLayers π leave enter p) = halfSide p)
    {source output : ℕ → Bool} {childOut : Bool → ℕ → Bool} {bypass : ℕ → Bool}
    (hB : ∀ p < 2 ^ k, bypass p = true ↔ ∃ w ∈ ds, w.source = 2 * p ∧ w.target = 2 * p + 1)
    (hOut : ∀ p < 2 ^ (k + 1), output p =
      if (allow && p.testBit 0) && bypass (p / 2) then source (2 * (p / 2)) else
        childOut (portLane leave p) (p / 2))
    (hChild : ∀ side, RouterTracks k (childDemands (splitDemands enter ds) side)
      (fun q => source (2 * q + (side != enter.getD (reversePort k q) false).toNat))
      (childOut side)) :
    RouterTracks (k + 1) ds source output := by
  have hWidth := pow_succ (2 : ℕ) k
  constructor
  · intro w hw
    obtain ⟨hF, hCap, hMatch⟩ := hDs w hw
    have hPCap : w.target / 2 < 2 ^ k := by omega
    rw [hOut _ hCap]
    by_cases hLocal : w.source / 2 = w.target / 2
    · have hS : w.source = 2 * (w.target / 2) := by omega
      have hT : w.target = 2 * (w.target / 2) + 1 := by omega
      have ha : allow = true := by
        cases h : allow
        · have hf := hAllow w hw h
          omega
        · rfl
      have hOdd : w.target.testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
      have hb := (hB _ hPCap).mpr ⟨w, hw, hS, hT⟩
      simp only [ha, hOdd, hb, Bool.and_self, ite_true, ← hS]
    · have hOff : ((allow && w.target.testBit 0) && bypass (w.target / 2)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨hOn, hBy⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨v, hv, hs, ht⟩ := (hB _ hPCap).mp hBy
        have hOdd := Nat.mod_two_eq_one_iff_testBit_zero.mpr (Bool.and_eq_true_iff.mp hOn).2
        have hSame : v.target = w.target := by omega
        have hSrc := hDs.source_eq_of_target hv hw hSame
        omega
      simp only [hOff, Bool.false_eq_true, ite_false]
      let side := portLane leave w.target
      have hSide : demandLane enter w = side := routedDemand_lanes_eq hStrip hMatch
      have hMem := (splitDemands_child_mem enter ds side ⟨w.source / 2, w.target / 2⟩).mpr
        ⟨w, hw, hLocal, hSide, rfl⟩
      have hTrack := (hChild side).1 ⟨w.source / 2, w.target / 2⟩ hMem
      change childOut side (w.target / 2) =
        source (2 * (w.source / 2) + (side != enter.getD (reversePort k (w.source / 2)) false).toNat) at hTrack
      have hSrc : 2 * (w.source / 2) + (side != enter.getD (reversePort k (w.source / 2)) false).toNat =
          w.source := by rw [← hSide, ← portLane_source, portLane_undo]
      rw [hSrc] at hTrack
      exact hTrack
  · intro p hp hNo
    have hPCap : p / 2 < 2 ^ k := by omega
    rw [hOut p hp]
    have hOff : ((allow && p.testBit 0) && bypass (p / 2)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨hOn, hBy⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨v, hv, _, ht⟩ := (hB _ hPCap).mp hBy
      have hOdd := Nat.mod_two_eq_one_iff_testBit_zero.mpr (Bool.and_eq_true_iff.mp hOn).2
      exact hNo v hv (by omega)
    simp only [hOff, Bool.false_eq_true, ite_false]
    apply (hChild (portLane leave p)).2 _ hPCap
    intro w hw he
    obtain ⟨v, hv, _, hLane, rfl⟩ := (splitDemands_child_mem enter ds _ w).mp hw
    have hTarget : portLane leave v.target = portLane leave p :=
      (routedDemand_lanes_eq hStrip (hDs v hv).2.2).symm.trans hLane
    exact hNo v hv (portLane_injective_with_pair leave he hTarget)

set_option maxHeartbeats 1400000 in
/-- The forward router transmits each demand and has zero at every unused target. -/
theorem routeForward_tracks (switchLaw : RouterSwitchLaw) (stripLaw : RouteStrippingLaw)
    {order : ℕ} {π : Equiv.Perm (Fin (2 ^ order))} {ds : Array WireDemand}
    (hDs : RoutedDemands π ds) {sw bp width : ℕ} {allow : Bool} {src : ℕ → Signal}
    {bits vals : ℕ → Bool} {switches bypasses : Array Bool}
    (hAllow : AllowsDemands allow ds)
    (hRoute : routeForward order π ds = some (switches, bypasses))
    (hSwitches : ArrayWordMatches bits sw switches) (hBypasses : ArrayWordMatches bits bp bypasses)
    (hEq : ∀ b ∈ routerBlocks order sw bp allow src, b.Equations width bits vals) :
    RouterTracks order ds (fun p => (src p).value width bits vals)
      (fun p => (routedInput order sw bp allow p).value width bits vals) := by
  induction order using Nat.strong_induction_on generalizing ds sw bp allow src switches bypasses with
  | ind order ih =>
    match order with
    | 0 =>
      refine ⟨?_, ?_⟩
      · intro w hw
        obtain ⟨h, hc, _⟩ := hDs w hw
        change w.target < 1 at hc
        omega
      · intro p hp _
        have : p = 0 := by change p < 1 at hp; omega
        subst p
        simp [routedInput, Signal.value]
    | 1 =>
      simp only [routeForward, Option.some.injEq, Prod.mk.injEq] at hRoute
      rcases hRoute with ⟨rfl, rfl⟩
      exact trackRouter_base hDs hAllow hBypasses hEq
    | k + 2 =>
      let K := k + 1
      have hK : 0 < K := by dsimp [K]; omega
      let i := routeInputSwitches k π
      let o := routeOutputSwitches k π
      let split := splitDemands i ds
      have hStrip := stripLaw k π
      obtain ⟨πF, hF, hFchild⟩ := childPermutation_spec π o i false hStrip
      obtain ⟨πS, hS, hSchild⟩ := childPermutation_spec π o i true hStrip
      obtain ⟨fsw, fbp, hFR, hfSW, hfBP⟩ := routeForward_length stripLaw K πF split.first
      obtain ⟨ssw, sbp, hSR, hsSW, _⟩ := routeForward_length stripLaw K πS split.second
      rw [routeForward_step] at hRoute
      change (do
        let a ← childPermutation π o i false
        let b ← childPermutation π o i true
        let f ← routeForward K a split.first
        let g ← routeForward K b split.second
        pure (i.toArray ++ f.1 ++ g.1 ++ o.toArray, split.bypasses ++ f.2 ++ g.2)) = _ at hRoute
      simp only [hF, hS, hFR, hSR, bind, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at hRoute
      rcases hRoute with ⟨rfl, rfl⟩
      have hInput := hSwitches.append_left.append_left.append_left
      have hOutput : ArrayWordMatches bits (sw + outSwitchOffset K) o.toArray := by
        have h := hSwitches.append_right
        simp only [Array.size_append, Vector.size_toArray, hfSW, hsSW] at h
        exact (show sw + (2 ^ K + benesSwitchCount K + benesSwitchCount K) = sw + outSwitchOffset K
          by unfold outSwitchOffset; omega) ▸ h
      have hF_Sw : ArrayWordMatches bits (firstChildSwitches K sw) fsw := by
        simpa only [firstChildSwitches, Vector.size_toArray] using hSwitches.append_left.append_left.append_right
      have hS_Sw : ArrayWordMatches bits (secondChildSwitches K sw) ssw := by
        simpa only [secondChildSwitches, firstChildSwitches, Array.size_append, Vector.size_toArray,
          hfSW, Nat.add_assoc] using hSwitches.append_left.append_right
      have hLocalSize : split.bypasses.size = 2 ^ K := by
        have hLen := congrArg List.length (splitDemands_bypassWord i ds)
        simpa [split, bypassWord, K] using hLen
      have hF_Bp : ArrayWordMatches bits (firstChildBypasses K bp) fbp := by
        simpa only [firstChildBypasses, hLocalSize] using hBypasses.append_left.append_right
      have hS_Bp : ArrayWordMatches bits (secondChildBypasses K bp) sbp := by
        simpa only [secondChildBypasses, firstChildBypasses, Array.size_append, hLocalSize, hfBP,
          Nat.add_assoc] using hBypasses.append_right
      have hExit (q : ℕ) (hq : q < 2 ^ K) : (routerExit K sw src q).Equations width bits vals := by
        apply hEq
        rw [routerBlocks_step hK]
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inr (List.mem_map_of_mem (List.mem_range.mpr hq)))))
      have hChildF (b : Block) (hb : b ∈ routerBlocks K (firstChildSwitches K sw)
          (firstChildBypasses K bp) true (childRouterSource K sw 0)) :
          b.Equations width bits vals := by
        apply hEq
        rw [routerBlocks_step hK]
        exact List.mem_append_left _ (List.mem_append_right _ hb)
      have hChildS (b : Block) (hb : b ∈ routerBlocks K (secondChildSwitches K sw)
          (secondChildBypasses K bp) true (childRouterSource K sw 1)) :
          b.Equations width bits vals := by
        apply hEq
        rw [routerBlocks_step hK]
        exact List.mem_append_right _ hb
      have hDsF : RoutedDemands πF split.first := childRoutedDemands hDs hStrip hFchild
      have hDsS : RoutedDemands πS split.second := childRoutedDemands hDs hStrip hSchild
      have hLocal (q : ℕ) (hq : q < 2 ^ K) :
          bits (bp + q) = true ↔ ∃ w ∈ ds, w.source = 2 * q ∧ w.target = 2 * q + 1 := by
        rw [hBypasses.append_left.append_left q (by rwa [hLocalSize])]
        exact splitDemands_local_iff hDs hq
      let source (p : ℕ) := (src p).value width bits vals
      let output (p : ℕ) := (routedInput (K + 1) sw bp allow p).value width bits vals
      let childOut (s : Bool) (p : ℕ) := (childReturnSignal K sw bp s p).value width bits vals
      refine routerTracks_parent hDs hAllow hStrip hLocal (source := source) (output := output)
        (childOut := childOut) (fun p hp => routerNode_return hK switchLaw hOutput hEq p hp) ?_
      intro side
      have hSource (q : ℕ) (hq : q < 2 ^ K) :
          (childRouterSource K sw side.toNat q).value width bits vals =
            source (2 * q + (side != i.getD (reversePort K q) false).toNat) :=
        routerExit_value switchLaw hInput q side (hExit q hq)
      have hK' : K < k + 2 := by dsimp [K]; omega
      cases side
      · obtain ⟨hW, hZero⟩ := ih K hK' hDsF
          (sw := firstChildSwitches K sw) (bp := firstChildBypasses K bp)
          (allow := true) (src := childRouterSource K sw 0)
          (fun _ _ h => by cases h) hFR hF_Sw hF_Bp hChildF
        refine ⟨?_, hZero⟩
        intro w hw
        exact (hW w hw).trans (hSource _ ((hDsF w hw).1.trans (hDsF w hw).2.1))
      · obtain ⟨hW, hZero⟩ := ih K hK' hDsS
          (sw := secondChildSwitches K sw) (bp := secondChildBypasses K bp)
          (allow := true) (src := childRouterSource K sw 1)
          (fun _ _ h => by cases h) hSR hS_Sw hS_Bp hChildS
        refine ⟨?_, hZero⟩
        intro w hw
        exact (hW w hw).trans (hSource _ ((hDsS w hw).1.trans (hDsS w hw).2.1))

end Obfuscation.Universal

end
