module

public import Obfuscation.Lib.Univ.RouterRegisters
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Sum

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits
open Cslib.Circuits.Boolean.UpperBounds (benesSwitchCount)
open RegisterRouteData

/-- All fields of one router node, indexed in a fixed register layout. -/
abbrev RouterField (order count : ℕ) :=
  (Fin (2 ^ order) ⊕ Fin (2 ^ order)) ⊕ (Fin count ⊕ Fin count ⊕ Fin count)

def RegisterRouteData.readField {order count width : ℕ} (data : RegisterRouteData order count width) :
    RouterField order count → Register width
  | .inl (.inl i) => data.image i
  | .inl (.inr i) => data.inverse i
  | .inr (.inl i) => data.source i
  | .inr (.inr (.inl i)) => data.target i
  | .inr (.inr (.inr i)) => data.active i

def routerFields {n order count width : ℕ} (data : (Fin n → Register width) → RegisterRouteData order count width) :
    Set (RegisterFn n width) :=
  Set.range fun i x => (data x).readField i

section Local

variable {n k count width : ℕ} (data : (Fin n → Register width) → RegisterRouteData (k + 1) count width)
  {s : Set (RegisterFn n width)} (hData : routerFields data ⊆ s)
  (hZero : (fun _ => (0 : Register width)) ∈ s) (hWidth : 0 < width)

include hData hZero hWidth

private theorem color_wire (port : RegisterFn n width) (hPort : port ∈ s) :
    RegisterSynthesis s {fun x => (data x).color (port x)}
      (4 + 2 * ((2 * 2 ^ k) - 1) * (16 * 2 ^ k + 4)) :=
  registerColor_synthesis hWidth (fun i x => (data x).image (castPorts k i))
    (fun i x => (data x).inverse (castPorts k i)) port
    (fun i => hData ⟨.inl (.inl (castPorts k i)), rfl⟩)
    (fun i => hData ⟨.inl (.inr (castPorts k i)), rfl⟩) hPort hZero

def routerLayerCost (half : ℕ) : ℕ :=
  half * (5 + 2 * (2 * half - 1) * (16 * half + 4))

theorem routerLayers_synthesis :
    RegisterSynthesis s
      (Set.range (fun j x => (data x).inputSwitches j) ∪
        Set.range (fun j x => (data x).outputSwitches j)) (2 * routerLayerCost (2 ^ k)) := by
  have hIn : RegisterSynthesis s (Set.range fun j x => (data x).inputSwitches j) (routerLayerCost (2 ^ k)) := by
    simpa only [Fintype.card_fin, routerLayerCost] using
      RegisterSynthesis.family (fun j x => (data x).inputSwitches j)
        (5 + 2 * ((2 * 2 ^ k) - 1) * (16 * 2 ^ k + 4)) fun j =>
          (color_wire data hData hZero hWidth (fun x => (data x).inverse (halfPort false j))
            (hData ⟨.inl (.inr (halfPort false j)), rfl⟩)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hOut : RegisterSynthesis s (Set.range fun j x => (data x).outputSwitches j) (routerLayerCost (2 ^ k)) := by
    simpa only [Fintype.card_fin, routerLayerCost] using
      RegisterSynthesis.family (fun j x => (data x).outputSwitches j)
        (5 + 2 * ((2 * 2 ^ k) - 1) * (16 * 2 ^ k + 4)) fun j => by
      let p : Register width := BitVec.ofNat width j.val
      have hConst : RegisterSynthesis s {fun _ => p} 1 := RegisterSynthesis.const p
      have hColor := color_wire data (s := s ∪ {fun _ => p})
        (fun _ hp => Or.inl (hData hp)) (Or.inl hZero) hWidth (fun _ => p) (Or.inr rfl)
      exact (hConst.trans hColor).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  exact (hIn.union hOut).mono Set.Subset.rfl Set.Subset.rfl (by omega)

omit hData in
private theorem childTable_wire (side : Bool)
    (table : Fin (2 ^ (k + 1)) → RegisterFn n width) (switches : Fin (2 ^ k) → RegisterFn n width)
    (hTable : ∀ i, table i ∈ s) (hSwitch : ∀ i, switches i ∈ s) (j : Fin (2 ^ k)) :
    RegisterSynthesis s
      {fun x => RegisterRouteData.childTable (fun i => table i x) (fun i => switches i x) side j} (4 * 2 ^ (k + 1) + 2) := by
  let addr (x : Fin n → Register width) :=
    BitVec.ofNat width (j.val + if side != decide (switches j x ≠ 0) then 2 ^ k else 0)
  let value (x : Fin n → Register width) := RegisterSynthesis.read (fun i => table i x) (addr x) 0
  have hAddr : RegisterSynthesis s {addr} 1 :=
    RegisterSynthesis.map (hSwitch j) (fun c => BitVec.ofNat width
      (j.val + if side != decide (c ≠ 0) then 2 ^ k else 0))
  have hVal : RegisterSynthesis (s ∪ {addr}) {value} (4 * 2 ^ (k + 1)) :=
    RegisterSynthesis.read_bound table addr (fun _ => 0) (fun j => Or.inl (hTable j))
      (Or.inr rfl) (Or.inl hZero) hWidth
  have hFinish : RegisterSynthesis (s ∪ ({addr} ∪ {value}))
      {fun x => RegisterRouteData.childTable (fun i => table i x) (fun i => switches i x) side j} 1 :=
    RegisterSynthesis.map (f := value) (Or.inr (Or.inr rfl)) (fun w => BitVec.ofNat width (w.toNat % 2 ^ k))
  exact ((hAddr.comp hVal).trans hFinish).mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem childEnable_wire (hFit : 2 ^ k ≤ 2 ^ width)
    (hInput : ∀ i, (fun x => (data x).inputSwitches i) ∈ s)
    (side : Bool) (r : Fin count) :
    RegisterSynthesis s {fun x => ((data x).child side).active r} (4 * 2 ^ k + 5) := by
  let src (x : Fin n → Register width) := (data x).source r
  let dst (x : Fin n → Register width) := (data x).target r
  let enabled (x : Fin n → Register width) := (data x).active r
  let addr (x : Fin n → Register width) := BitVec.ofNat width (reversePort k ((src x).toNat / 2))
  let sw (x : Fin n → Register width) :=
    RegisterSynthesis.read (fun i => (data x).inputSwitches i) (addr x) 0
  let cross (x : Fin n → Register width) := registerBit width ((src x).toNat / 2 != (dst x).toNat / 2)
  let lane (x : Fin n → Register width) := registerBit width ((((src x).toNat % 2 == 1) != (sw x != 0)) == side)
  let valid (x : Fin n → Register width) := registerBit width ((enabled x != 0) && (cross x != 0))
  have hSrc : src ∈ s := hData ⟨.inr (.inl r), rfl⟩
  have hDst : dst ∈ s := hData ⟨.inr (.inr (.inl r)), rfl⟩
  have hEnabled : enabled ∈ s := hData ⟨.inr (.inr (.inr r)), rfl⟩
  have hAddr : RegisterSynthesis s {addr} 1 :=
    RegisterSynthesis.map hSrc (fun a => BitVec.ofNat width (reversePort k (a.toNat / 2)))
  have hCross : RegisterSynthesis s {cross} 1 :=
    RegisterSynthesis.map₂ hSrc hDst (fun a b => registerBit width (a.toNat / 2 != b.toNat / 2))
  let T := ({addr} ∪ {cross} : Set (RegisterFn n width))
  have hSw : RegisterSynthesis (s ∪ T) {sw} (4 * 2 ^ k) :=
    RegisterSynthesis.read_bound (fun i x => (data x).inputSwitches i) addr (fun _ => 0)
      (fun i => Or.inl (hInput i)) (Or.inr (Or.inl rfl)) (Or.inl hZero) hWidth
  have hLane : RegisterSynthesis (s ∪ (T ∪ {sw})) {lane} 1 :=
    RegisterSynthesis.map₂ (Or.inl hSrc) (g := sw) (Or.inr (Or.inr rfl))
      (fun a b => registerBit width (((a.toNat % 2 == 1) != (b != 0)) == side))
  have hValid : RegisterSynthesis (s ∪ ((T ∪ {sw}) ∪ {lane})) {valid} 1 :=
    RegisterSynthesis.map₂ (Or.inl hEnabled) (g := cross) (Or.inr (Or.inl (Or.inl (Or.inr rfl))))
      (fun a b => registerBit width ((a != 0) && (b != 0)))
  have hFinish := RegisterSynthesis.map₂ (s := s ∪ (((T ∪ {sw}) ∪ {lane}) ∪ {valid}))
    (f := valid) (g := lane) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl (Or.inr rfl)))
    (fun a b => registerBit width ((a != 0) && (b != 0)))
  refine ((((hAddr.union hCross).comp hSw).comp hLane).comp hValid).trans hFinish |>.mono
    Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) (by omega)
  have hBit (b : Bool) : (registerBit width b != 0) = b :=
    Bool.eq_iff_iff.mpr ((bne_iff_ne).trans (registerBit_nonzero hWidth b))
  have hSwRead (x : Fin n → Register width) :
      (sw x != 0) = (List.ofFn fun j => (data x).inputSwitches j != 0).getD
        (reversePortWithin (2 ^ k) k ((src x).toNat / 2)) false := by
    rw [reversePortWithin_eq]
    have hIndex := reversePort_lt k ((src x).toNat / 2)
    have hAddrNat : (addr x).toNat = reversePort k ((src x).toNat / 2) := by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hIndex.trans_le hFit)]
    unfold sw
    rw [RegisterSynthesis.read_eq, hAddrNat, dite_eq_left hIndex,
      List.getD_eq_getElem _ _ (by simpa using hIndex), List.getElem_ofFn]
  have hEq : (fun x => registerBit width ((valid x != 0) && (lane x != 0))) =
      fun x => ((data x).child side).active r := by
    funext x
    simp only [valid, lane, cross, hBit, hSwRead, Bool.and_assoc, child, splitLane, enabled, src, dst]
  exact hEq ▸ Set.mem_singleton _

def routerChildCost (half count : ℕ) : ℕ :=
  (2 * half + 3 * count) * (8 * half + 5)

theorem routerChild_synthesis (hFit : 2 ^ k ≤ 2 ^ width)
    (hIn : ∀ j, (fun x => (data x).inputSwitches j) ∈ s)
    (hOut : ∀ j, (fun x => (data x).outputSwitches j) ∈ s) (side : Bool) :
    RegisterSynthesis s (routerFields fun x => (data x).child side) (routerChildCost (2 ^ k) count) := by
  have hCard : Fintype.card (RouterField k count) = 2 * 2 ^ k + 3 * count := by
    simp [RouterField]; omega
  rw [routerChildCost, ← hCard]
  apply RegisterSynthesis.family
  intro field
  have hCases : 4 * 2 ^ (k + 1) + 2 ≤ 8 * 2 ^ k + 5 := by rw [pow_succ]; omega
  rcases field with (j | j) | (r | r | r)
  · exact (childTable_wire hZero hWidth side (fun i x => (data x).image i)
      (fun i x => (data x).outputSwitches i) (fun i => hData ⟨.inl (.inl i), rfl⟩) hOut j).mono
      Set.Subset.rfl Set.Subset.rfl hCases
  · exact (childTable_wire hZero hWidth side (fun i x => (data x).inverse i)
      (fun i x => (data x).inputSwitches i) (fun i => hData ⟨.inl (.inr i), rfl⟩) hIn j).mono
      Set.Subset.rfl Set.Subset.rfl hCases
  · have hMap := RegisterSynthesis.map (f := fun x => (data x).source r) (hData ⟨.inr (.inl r), rfl⟩)
      (fun v => BitVec.ofNat width (v.toNat / 2))
    exact hMap.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  · have hMap := RegisterSynthesis.map (f := fun x => (data x).target r)
      (hData ⟨.inr (.inr (.inl r)), rfl⟩) (fun v => BitVec.ofNat width (v.toNat / 2))
    exact hMap.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  · exact (childEnable_wire data hData hZero hWidth hFit hIn side r).mono
      Set.Subset.rfl Set.Subset.rfl (by omega)

end Local

theorem registerAny_synthesis {n width : ℕ} {ι : Type}
    (hWidth : 0 < width) {s : Set (RegisterFn n width)} (hZero : (fun _ => (0 : Register width)) ∈ s)
    (indices : List ι) (test : ι → (Fin n → Register width) → Bool) (cost : ℕ)
    (hTest : ∀ i ∈ indices, RegisterSynthesis s {fun x => registerBit width (test i x)} cost) :
    RegisterSynthesis s {fun x => registerBit width (indices.any fun j => test j x)}
      (indices.length * (cost + 1)) := by
  let op (a b : Register width) := registerBit width ((a != 0) || (b != 0))
  let f (i : ι) (x : Fin n → Register width) := registerBit width (test i x)
  have hRun := Synthesis.foldr (I := fullInterpretation (k := 2)) op 1
    (fun a b => RegisterSynthesis.map₂ (f := a) (g := b) (by simp) (by simp) op)
    indices (f := f) (cost := fun _ => cost) (Synthesis.of_mem hZero) hTest
  have hSpec (x : Fin n → Register width) (is : List ι) :
      is.foldr (fun i a => op (f i x) a) 0 = registerBit width (is.any fun j => test j x) := by
    have hBit (b : Bool) : (registerBit width b != 0) = b :=
      Bool.eq_iff_iff.mpr ((bne_iff_ne).trans (registerBit_nonzero hWidth b))
    induction is with
    | nil => rfl
    | cons j rest ih =>
      rw [List.foldr_cons, ih]
      simp only [op, f, hBit, List.any_cons]
  simpa only [hSpec, List.map_const', List.sum_replicate, smul_eq_mul, Nat.add_zero, f] using hRun

variable {n k count width : ℕ}

private theorem routerAnyActive_synthesis {order : ℕ}
    (data : (Fin n → Register width) → RegisterRouteData order count width)
    {s : Set (RegisterFn n width)} (hData : routerFields data ⊆ s)
    (hZero : (fun _ => (0 : Register width)) ∈ s) (hWidth : 0 < width) :
    RegisterSynthesis s {fun x => (data x).anyActive} (2 * count) := by
  simpa only [anyActive, List.length_finRange, Nat.mul_comm] using
    registerAny_synthesis hWidth hZero (List.finRange count)
      (fun i x => (data x).active i != 0) 1
      (fun i _ => RegisterSynthesis.map (f := fun x => (data x).active i)
        (hData ⟨.inr (.inr (.inr i)), rfl⟩) (fun a => registerBit width (a != 0)))

private theorem routerBypass_synthesis {order : ℕ}
    (data : (Fin n → Register width) → RegisterRouteData order count width)
    {s : Set (RegisterFn n width)} (hData : routerFields data ⊆ s)
    (hZero : (fun _ => (0 : Register width)) ∈ s) (hWidth : 0 < width)
    (pair : ℕ) :
    RegisterSynthesis s {fun x => (data x).bypass pair} (3 * count) := by
  let localBit (i : Fin count) (x : Fin n → Register width) :=
    localDemand pair ((data x).source i |>.toNat, (data x).target i |>.toNat)
  have hBit (b : Bool) : (registerBit width b != 0) = b :=
    Bool.eq_iff_iff.mpr ((bne_iff_ne).trans (registerBit_nonzero hWidth b))
  have hLocal (i : Fin count) : RegisterSynthesis s {fun x => registerBit width (localBit i x)} 1 :=
    RegisterSynthesis.map₂ (f := fun x => (data x).source i) (g := fun x => (data x).target i)
      (hData ⟨.inr (.inl i), rfl⟩) (hData ⟨.inr (.inr (.inl i)), rfl⟩)
      (fun a b => registerBit width (localDemand pair (a.toNat, b.toNat)))
  simp only [bypass]
  have h := registerAny_synthesis hWidth hZero (List.finRange count)
    (fun i x => (data x).active i != 0 && localBit i x) 2 fun i _ => by
      have hFinal := RegisterSynthesis.map₂ (s := s ∪ {fun x => registerBit width (localBit i x)})
        (f := fun x => (data x).active i) (g := fun x => registerBit width (localBit i x))
        (Or.inl (hData ⟨.inr (.inr (.inr i)), rfl⟩)) (Or.inr rfl)
        (fun a b => registerBit width ((a != 0) && (b != 0)))
      simpa only [hBit] using (hLocal i).trans hFinal
  simpa only [List.length_finRange, Nat.mul_comm, localBit] using h

/-- Constant-index reads are free after a list of output coordinates has been computed. -/
def listRegisterWires (f : (Fin n → Register width) → List (Register width)) : Set (RegisterFn n width) :=
  Set.range fun j : ℕ => fun x => (f x).getD j 0

theorem listRegisterWires_ofFn {m : ℕ} (f : Fin m → RegisterFn n width)
    {s : Set (RegisterFn n width)} (hf : ∀ i, f i ∈ s)
    (hZero : (fun _ => (0 : Register width)) ∈ s) :
    listRegisterWires (fun x => List.ofFn fun i => f i x) ⊆ s := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j < m
  · have hRead (x : Fin n → Register width) :
      (List.ofFn fun i => f i x).getD j 0 = f ⟨j, h⟩ x := by
      rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
    simpa only [hRead] using hf ⟨j, h⟩
  · have hRead (x : Fin n → Register width) :
      (List.ofFn fun i => f i x).getD j 0 = 0 :=
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)
    simpa only [hRead] using hZero

private theorem listRegisterWires_append {f g : (Fin n → Register width) → List (Register width)}
    {m : ℕ} (hf : ∀ x, (f x).length = m) :
    listRegisterWires (fun x => f x ++ g x) ⊆ listRegisterWires f ∪ listRegisterWires g := by
  rintro _ ⟨j, rfl⟩
  by_cases hj : j < m
  · refine Or.inl ⟨j, funext fun x => ?_⟩
    change (f x).getD j 0 = (f x ++ g x).getD j 0
    rw [List.getD_append _ _ _ _ (by simpa only [hf] using hj)]
  · refine Or.inr ⟨j - m, funext fun x => ?_⟩
    change (g x).getD (j-m) 0 = (f x ++ g x).getD j 0
    rw [List.getD_append_right _ _ _ _ (by simpa only [hf] using Nat.le_of_not_gt hj), hf]

def routerControlsWires (order : ℕ)
    (data : (Fin n → Register width) → RegisterRouteData order count width) : Set (RegisterFn n width) :=
  listRegisterWires (fun x => ((data x).controls order).1) ∪
    listRegisterWires (fun x => ((data x).controls order).2)

private theorem listRegisterWires_nil {s : Set (RegisterFn n width)}
    (hZero : (fun _ => (0 : Register width)) ∈ s) :
    listRegisterWires (fun _ => []) ⊆ s := by
  rintro _ ⟨j, rfl⟩
  exact hZero

private theorem listRegisterWires_singleton {s : Set (RegisterFn n width)} {f : RegisterFn n width}
    (hf : f ∈ s) (hZero : (fun _ => (0 : Register width)) ∈ s) :
    listRegisterWires (fun x => [f x]) ⊆ s := by
  rintro _ ⟨j, rfl⟩
  cases j with
  | zero => exact hf
  | succ j => exact hZero

/-- The same bound is available at each node, and child nodes operate on half the
width and retain the original number of request positions. -/
def routeNodeBudget (cap : ℕ) : ℕ := 1024 * (cap + 1) ^ 3

private theorem nodeBudget_bound {cap half count : ℕ} (hHalf : half ≤ cap) (hCount : count ≤ cap) :
    2 * routerLayerCost half + half * (3 * count) + 2 * routerChildCost half count ≤ routeNodeBudget cap := by
  have h₁ : 2 * routerLayerCost half ≤ 2 * (cap + 1) * (5 + 4 * (cap + 1) * (20 * (cap + 1))) := by
    unfold routerLayerCost
    calc
      _ ≤ 2 * (cap + 1) * (5 + 2 * (2 * (cap + 1)) * (20 * (cap + 1))) := by
        rw [Nat.mul_assoc 2 (cap + 1)]
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul (by omega)
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul
        · omega
        · omega
      _ = _ := by ring
  have h₂ : half * (3 * count) ≤ 3 * (cap + 1) ^ 2 := by
    calc
      _ ≤ (cap + 1) * (3 * (cap + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have h₃ : 2 * routerChildCost half count ≤ 2 * (5 * (cap + 1)) * (13 * (cap + 1)) := by
    unfold routerChildCost
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hp : (cap + 1)^2 ≤ (cap + 1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hq : cap + 1 ≤ (cap + 1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := cap + 1) (by omega) (by decide : 1 ≤ 3)
  unfold routeNodeBudget
  nlinarith only [h₁, h₂, h₃, hp, hq]

private theorem listRegisterWires_range {m : ℕ} (f : ℕ → RegisterFn n width)
    {s : Set (RegisterFn n width)} (hf : ∀ i < m, f i ∈ s)
    (hZero : (fun _ => (0 : Register width)) ∈ s) :
    listRegisterWires (fun x => (List.range m).map fun i => f i x) ⊆ s := by
  have hEq (x : Fin n → Register width) :
      (List.range m).map (fun i => f i x) = List.ofFn (fun i : Fin m => f i.val x) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  simp only [hEq]
  exact listRegisterWires_ofFn (fun i => f i.val) (fun i => hf _ i.isLt) hZero

private theorem listRegisterWires_append_to {s : Set (RegisterFn n width)}
    {f g : (Fin n → Register width) → List (Register width)} {m : ℕ}
    (hf : ∀ x, (f x).length = m) (hF : listRegisterWires f ⊆ s) (hG : listRegisterWires g ⊆ s) :
    listRegisterWires (fun x => f x ++ g x) ⊆ s :=
  (listRegisterWires_append hf).trans (Set.union_subset hF hG)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Unroll the fixed recursive router into a circuit. The bound charges each node once
and permits the two children to share the switch bits computed at their parent. -/
theorem routerControls_synthesis (cap order : ℕ) (hCap : 2 ^ order ≤ cap) (hCount : count ≤ cap)
    (hFit : 2 ^ order ≤ 2 ^ width) (hWidth : 0 < width)
    (data : (Fin n → Register width) → RegisterRouteData order count width)
    {s : Set (RegisterFn n width)} (hData : routerFields data ⊆ s)
    (hZero : (fun _ => (0 : Register width)) ∈ s) :
    RegisterSynthesis s (routerControlsWires order data) ((2 ^ order - 1) * routeNodeBudget cap) := by
  induction order using Nat.strong_induction_on generalizing s with
  | ind order ih =>
    match order with
    | 0 =>
      rw [pow_zero, Nat.sub_self, Nat.zero_mul]
      refine Synthesis.of_subset ?_
      change listRegisterWires (fun _ => []) ∪ listRegisterWires (fun _ => []) ⊆ s
      exact Set.union_subset (listRegisterWires_nil hZero) (listRegisterWires_nil hZero)
    | 1 =>
      let switch (x : Fin n → Register width) := registerBit width ((data x).image 0 != 0)
      let bypass (x : Fin n → Register width) := (data x).anyActive
      have hS : RegisterSynthesis s {switch} 1 := RegisterSynthesis.map
        (f := fun x => (data x).image 0) (hData ⟨.inl (.inl 0), rfl⟩)
        (fun a => registerBit width (a != 0))
      have hB := routerAnyActive_synthesis data hData hZero hWidth
      have hEnd : routerControlsWires 1 data ⊆ s ∪ ({switch} ∪ {bypass}) :=
        Set.union_subset (listRegisterWires_singleton (Or.inr (Or.inl rfl)) (Or.inl hZero))
          (listRegisterWires_singleton (Or.inr (Or.inr rfl)) (Or.inl hZero))
      have hBase : 1 + 2 * count + 0 ≤ (2 ^ 1 - 1) * routeNodeBudget cap := by
        simp only [routeNodeBudget, Nat.reducePow, Nat.reduceSub, one_mul]
        have h : cap + 1 ≤ (cap + 1)^3 := by
          simpa only [pow_one] using Nat.pow_le_pow_right (n := cap+1) (by omega) (by decide : 1 ≤ 3)
        omega
      exact ((hS.union hB).trans (Synthesis.of_subset hEnd)).mono Set.Subset.rfl Set.Subset.rfl hBase
    | k + 2 =>
      let half := 2 ^ (k + 1)
      let left (x : Fin n → Register width) := (data x).child false
      let right (x : Fin n → Register width) := (data x).child true
      let L := Set.range (fun j x => (data x).inputSwitches j) ∪ Set.range (fun j x => (data x).outputSwitches j)
      let B := Set.range fun j : Fin half => fun x => (data x).bypass j.val
      let T := L ∪ B
      let P := routerFields left ∪ routerFields right
      let F := routerControlsWires (k + 1) left
      let G := routerControlsWires (k + 1) right
      have hHalf : half ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hHalfFit := hHalf.trans hFit
      have hHalfCap := hHalf.trans hCap
      have hL : RegisterSynthesis s L (2 * routerLayerCost half) :=
        routerLayers_synthesis data hData hZero hWidth
      have hB : RegisterSynthesis s B (half * (3 * count)) := by
        simpa only [Fintype.card_fin] using RegisterSynthesis.family (fun j : Fin half => fun x => (data x).bypass j.val)
          (3 * count) (fun j => routerBypass_synthesis data hData hZero hWidth j.val)
      have hIn (j : Fin half) : (fun x => (data x).inputSwitches j) ∈ s ∪ T :=
        Or.inr (Or.inl (Or.inl ⟨j, rfl⟩))
      have hOut (j : Fin half) : (fun x => (data x).outputSwitches j) ∈ s ∪ T :=
        Or.inr (Or.inl (Or.inr ⟨j, rfl⟩))
      have hChild (side : Bool) := routerChild_synthesis data (s := s ∪ T)
        (fun _ h => Or.inl (hData h)) (Or.inl hZero) hWidth hHalfFit hIn hOut side
      have hP : RegisterSynthesis (s ∪ T) P (2 * routerChildCost half count) :=
        ((hChild false).union (hChild true)).mono Set.Subset.rfl Set.Subset.rfl (by dsimp only [half]; omega)
      have hF : RegisterSynthesis (s ∪ (T ∪ P)) F ((half - 1) * routeNodeBudget cap) :=
        ih (k + 1) (by omega) hHalfCap hHalfFit left (s := s ∪ (T ∪ P))
          (fun _ h => Or.inr (Or.inr (Or.inl h))) (Or.inl hZero)
      have hG : RegisterSynthesis (s ∪ (T ∪ P)) G ((half - 1) * routeNodeBudget cap) :=
        ih (k + 1) (by omega) hHalfCap hHalfFit right (s := s ∪ (T ∪ P))
          (fun _ h => Or.inr (Or.inr (Or.inr h))) (Or.inl hZero)
      let dest := s ∪ ((T ∪ P) ∪ (F ∪ G))
      have hDest0 : (fun _ => (0 : Register width)) ∈ dest := Or.inl hZero
      have hInput : listRegisterWires (fun x => List.ofFn (data x).inputSwitches) ⊆ dest :=
        listRegisterWires_ofFn (fun j x => (data x).inputSwitches j)
          (fun j => Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))))) hDest0
      have hOutput : listRegisterWires (fun x => List.ofFn (data x).outputSwitches) ⊆ dest :=
        listRegisterWires_ofFn (fun j x => (data x).outputSwitches j)
          (fun j => Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))) hDest0
      have hByp : listRegisterWires (fun x => (List.range half).map (data x).bypass) ⊆ dest :=
        listRegisterWires_range (fun j x => (data x).bypass j)
          (fun j hj => Or.inr (Or.inl (Or.inl (Or.inr ⟨⟨j, hj⟩, rfl⟩)))) hDest0
      have hRest₁ : listRegisterWires (fun x => ((left x).controls (k + 1)).1 ++
          ((right x).controls (k + 1)).1) ⊆ dest := by
        exact listRegisterWires_append_to (fun x => (controls_length (k+1) (left x)).1)
          (fun _ h => Or.inr (Or.inr (Or.inl (Or.inl h))))
          (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hRest₂ : listRegisterWires (fun x => ((left x).controls (k + 1)).2 ++
          ((right x).controls (k + 1)).2) ⊆ dest := by
        exact listRegisterWires_append_to (fun x => (controls_length (k+1) (left x)).2)
          (fun _ h => Or.inr (Or.inr (Or.inl (Or.inr h))))
          (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))
      have hRoots₁ : listRegisterWires (fun x => List.ofFn (data x).inputSwitches ++
          (((left x).controls (k + 1)).1 ++ ((right x).controls (k + 1)).1)) ⊆ dest :=
        listRegisterWires_append_to (fun _ => List.length_ofFn) hInput hRest₁
      have hEnd : routerControlsWires (k + 2) data ⊆ dest := by
        refine Set.union_subset ?_ ?_
        · exact listRegisterWires_append_to
            (m := half + (benesSwitchCount (k+1) + benesSwitchCount (k+1))) (fun x => by
              change (List.ofFn (data x).inputSwitches ++ (((left x).controls (k+1)).1 ++
                ((right x).controls (k+1)).1)).length = _
              simp only [List.length_append, List.length_ofFn, (controls_length (k+1) (left x)).1,
                (controls_length (k+1) (right x)).1, half]) hRoots₁ hOutput
        · exact listRegisterWires_append_to (m := half) (fun _ => by simp [half]) hByp hRest₂
      have hRec : routeNodeBudget cap + (((half - 1) * routeNodeBudget cap) +
          ((half - 1) * routeNodeBudget cap)) =
          (2 ^ (k + 2) - 1) * routeNodeBudget cap := by
        have hPos : 0 < half := Nat.two_pow_pos _
        have hDecomp : 2 ^ (k+2) - 1 = 1 + ((half - 1) + (half - 1)) := by
          rw [show 2 ^ (k+2) = half * 2 from pow_succ _ _]
          omega
        rw [hDecomp, Nat.add_mul, Nat.add_mul, one_mul]
      refine ((((hL.union hB).comp hP).comp (hF.union hG)).trans (Synthesis.of_subset hEnd)).mono
        Set.Subset.rfl Set.Subset.rfl ?_
      rw [← hRec, Nat.add_zero]
      exact Nat.add_le_add_right (nodeBudget_bound hHalfCap hCount) _

end Obfuscation.Universal

end
