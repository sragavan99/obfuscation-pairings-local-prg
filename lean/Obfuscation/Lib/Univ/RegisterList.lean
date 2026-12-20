module

public import Obfuscation.Lib.Univ.RouterCircuit
import Mathlib.Data.List.GetD

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits

def registerStateWires {n width : ℕ} {State Index : Type}
    (read : State → Index → Register width) (z : (Fin n → Register width) → State) :
    Set (RegisterFn n width) :=
  Set.range fun i x => read (z x) i

theorem registerFoldl_synthesis {n width : ℕ} {State Index Item : Type}
    {s : Set (RegisterFn n width)}
    (read : State → Index → Register width)
    (step : (Fin n → Register width) → State → Item → State)
    {start : (Fin n → Register width) → State} {startCost : ℕ}
    (hStart : RegisterSynthesis s (registerStateWires read start) startCost)
    (items : List Item) (stepCost : ℕ)
    (hStep : ∀ item, item ∈ items → ∀ (state : (Fin n → Register width) → State),
      RegisterSynthesis (s ∪ registerStateWires read state)
        (registerStateWires read (fun x => step x (state x) item)) stepCost) :
    RegisterSynthesis s (registerStateWires read (fun x => items.foldl (step x) (start x)))
      (startCost + items.length * stepCost) := by
  induction items using List.reverseRecOn with
  | nil => simpa using hStart
  | append_singleton rest item ih =>
    have hRest := ih (fun i hi => hStep i (List.mem_append_left _ hi))
    have hLast := hStep item (List.mem_append_right _ (by simp))
      (fun x => rest.foldl (step x) (start x))
    simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton,
      Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hRest.trans hLast

/-- One enable flag and address control a word write. All other cells retain their
values. -/
def registerWrite {cap width : ℕ} (cells : Fin cap → Register width)
    (enabled address value : Register width) (j : Fin cap) : Register width :=
  if enabled ≠ 0 ∧ address.toNat = j.val then value else cells j

theorem registerWrite_synthesis {n cap width : ℕ} {s : Set (RegisterFn n width)}
    (hWidth : 0 < width) (cells : Fin cap → RegisterFn n width)
    {enabled address value : RegisterFn n width} (hCells : ∀ j, cells j ∈ s)
    (hEnabled : enabled ∈ s) (hAddress : address ∈ s) (hValue : value ∈ s) (j : Fin cap) :
    RegisterSynthesis s {fun x => registerWrite (fun i => cells i x) (enabled x) (address x) (value x) j} 4 := by
  let test (x : Fin n → Register width) := registerBit width (decide (enabled x ≠ 0 ∧ (address x).toNat = j.val))
  have hTest : RegisterSynthesis s {test} 1 := RegisterSynthesis.map₂ hEnabled hAddress
    (fun e a => registerBit width (decide (e ≠ 0 ∧ a.toNat = j.val)))
  have hWrite := RegisterSynthesis.choose (s := s ∪ {test}) (c := test)
    (Or.inr rfl) (Or.inl hValue) (Or.inl (hCells j))
  refine (hTest.trans hWrite).mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
  have hEq : (fun x => registerWrite (fun i => cells i x) (enabled x) (address x) (value x) j) =
      (fun x => if test x = 0 then cells j x else value x) := by
    funext x
    have ht : test x ≠ 0 ↔ enabled x ≠ 0 ∧ (address x).toNat = j.val :=
      (registerBit_nonzero hWidth _).trans (by simp)
    unfold registerWrite
    by_cases h : enabled x ≠ 0 ∧ (address x).toNat = j.val
    · rw [ite_eq_left h, ite_eq_right (ht.mpr h)]
    · rw [ite_eq_right h, ite_eq_left (Classical.not_not.mp (mt ht.mp h))]
  exact hEq ▸ Set.mem_singleton _

/-- A variable-length sequence in a fixed array. Both its count and cells are registers. -/
structure PackedRegisterList (cap width : ℕ) where
  count : Register width
  cells : Fin cap → Register width

namespace PackedRegisterList

variable {n cap width : ℕ}

def ofList (values : List (Register width)) : PackedRegisterList cap width :=
  ⟨BitVec.ofNat width values.length, fun j => values.getD j.val 0⟩

def readField (state : PackedRegisterList cap width) : Unit ⊕ Fin cap → Register width
  | .inl _ => state.count
  | .inr i => state.cells i

def push (state : PackedRegisterList cap width) (enable value : Register width) :
    PackedRegisterList cap width :=
  ⟨if enable = 0 then state.count else BitVec.ofNat width (state.count.toNat + 1),
    registerWrite state.cells enable state.count value⟩

theorem push_ofList (values : List (Register width)) (hRoom : values.length < cap)
    (hFit : cap < 2 ^ width) (enable value : Register width) :
    push (ofList values : PackedRegisterList cap width) enable value =
      ofList (if enable = 0 then values else values ++ [value]) := by
  have hLen : (BitVec.ofNat width values.length).toNat = values.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hRoom.trans hFit)]
  by_cases h : enable = 0
  · subst enable
    have hr : registerWrite (fun j : Fin cap => values.getD j.val 0) 0
        (BitVec.ofNat width values.length) value = (fun j => values.getD j.val 0) := by
      funext j
      simp only [registerWrite, ne_eq, not_true_eq_false, false_and, ite_false]
    simp only [push, ofList, ite_true, hr]
  · simp only [ite_eq_right h, push, ofList, hLen, List.length_append, List.length_singleton]
    congr 1
    funext j
    simp only [registerWrite, hLen]
    by_cases hj : j.val < values.length
    · rw [ite_eq_right (show ¬(enable ≠ 0 ∧ values.length = j.val) from by omega), List.getD_append _ _ _ _ hj]
    · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_gt hj)]
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hj)]
      by_cases he : values.length = j.val
      · rw [ite_eq_left (And.intro h he), ← he, Nat.sub_self]
        rfl
      · rw [ite_eq_right (show ¬(enable ≠ 0 ∧ values.length = j.val) from fun v => he v.2),
          List.getD_eq_default _ _ (by simp; omega)]

def pack {m : ℕ} (flags values : Fin m → Register width) : PackedRegisterList cap width :=
  (List.finRange m).foldl (fun state i => state.push (flags i) (values i)) (ofList [])

theorem pack_of_filter {m : ℕ} (hm : m ≤ cap) (hFit : cap < 2 ^ width)
    (flags values : Fin m → Register width) :
    (pack flags values : PackedRegisterList cap width) =
      ofList ((List.finRange m).filterMap fun i => if flags i = 0 then none else some (values i)) := by
  have h (items : List (Fin m)) (prior : List (Register width))
      (hLen : prior.length + items.length ≤ cap) :
      items.foldl (fun state i => push state (flags i) (values i)) (ofList prior : PackedRegisterList cap width) =
        ofList (prior ++ items.filterMap fun i => if flags i = 0 then none else some (values i)) := by
    induction items generalizing prior with
    | nil => simp
    | cons j rest ih =>
      rw [List.length_cons] at hLen
      rw [List.foldl_cons, push_ofList _ (by omega) hFit]
      by_cases hj : flags j = 0
      · simpa only [List.filterMap_cons, ite_eq_left hj] using ih prior (by omega)
      · rw [ite_eq_right hj, ih _ (by simp; omega), List.filterMap_cons, ite_eq_right hj]
        simp
  simpa only [pack, List.nil_append] using h (List.finRange m) [] (by simpa using hm)

theorem push_synthesis {s : Set (RegisterFn n width)}
    (hWidth : 0 < width) (state : (Fin n → Register width) → PackedRegisterList cap width)
    {enable value : RegisterFn n width} (hEnable : enable ∈ s) (hValue : value ∈ s)
    (hState : registerStateWires readField state ⊆ s) :
    RegisterSynthesis s (registerStateWires readField (fun x => (state x).push (enable x) (value x)))
      (1 + 4 * cap) := by
  have hCount : (fun x => (state x).count) ∈ s := hState ⟨.inl (), rfl⟩
  have hCells (i : Fin cap) : (fun x => (state x).cells i) ∈ s := hState ⟨.inr i, rfl⟩
  have hNextCount : RegisterSynthesis s {fun x => ((state x).push (enable x) (value x)).count} 1 :=
    RegisterSynthesis.map₂ (g := fun x => (state x).count) hEnable hCount
      (fun e c => if e = 0 then c else BitVec.ofNat width (c.toNat + 1))
  have hNextCells : RegisterSynthesis s (Set.range fun j x => ((state x).push (enable x) (value x)).cells j)
      (cap * 4) := by
    simpa only [Fintype.card_fin] using
      RegisterSynthesis.family (fun j x => ((state x).push (enable x) (value x)).cells j) 4 fun j =>
        registerWrite_synthesis hWidth (fun i x => (state x).cells i) hCells hEnable hCount hValue j
  refine (hNextCount.union hNextCells).mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨i | i, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, rfl⟩

theorem pack_synthesis {m : ℕ} {s : Set (RegisterFn n width)} (hWidth : 0 < width)
    (flags values : Fin m → RegisterFn n width) (hFlags : ∀ i, flags i ∈ s) (hValues : ∀ i, values i ∈ s)
    (hZero : (fun _ => (0 : Register width)) ∈ s) :
    RegisterSynthesis s (registerStateWires readField (fun x => pack (fun i => flags i x)
      (fun i => values i x) : (Fin n → Register width) → PackedRegisterList cap width))
      (m * (1 + 4 * cap)) := by
  have hInit : RegisterSynthesis s (registerStateWires readField (fun _ => ofList [] : _ → PackedRegisterList cap width))
      0 := by
    apply Synthesis.of_subset
    rintro _ ⟨i | i, rfl⟩ <;> exact hZero
  have hBuild := registerFoldl_synthesis readField
    (fun x state j => push state (flags j x) (values j x)) hInit (List.finRange m)
    (1 + 4 * cap) (fun i _ state => push_synthesis hWidth state
      (Or.inl (hFlags i)) (Or.inl (hValues i)) Set.subset_union_right)
  simpa only [pack, List.length_finRange, Nat.zero_add] using hBuild

end PackedRegisterList

theorem finRange_filterMap_getElem {α : Type} (items : List α) {cap : ℕ}
    (hCap : items.length ≤ cap) :
    ((List.finRange cap).filterMap fun j => items[j.val]?) = items := by
  have hTake (n : ℕ) : ((List.finRange n).filterMap fun j => items[j.val]?) = items.take n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
      simp only [Function.comp_apply, Fin.val_castSucc]
      rw [ih, List.filterMap_cons, List.take_add_one]
      simp only [Fin.val_last, List.filterMap_nil]
      cases items[n]? <;> rfl
  rw [hTake, List.take_of_length_le hCap]

theorem finRange_filterMap_zipIdx {α β : Type} (items : List α) {cap : ℕ}
    (hCap : items.length ≤ cap) (f : α × ℕ → Option β) :
    ((List.finRange cap).filterMap fun j => (items[j.val]?.map (fun a => (a, j.val))).bind f) =
      items.zipIdx.filterMap f := by
  have h := finRange_filterMap_getElem items.zipIdx (by simpa using hCap)
  conv_rhs => rw [← h]
  rw [List.filterMap_filterMap]
  simp only [List.getElem?_zipIdx, Nat.zero_add]

theorem finRange_flatMap_zipIdx {α β : Type} (items : List α) {cap : ℕ}
    (hCap : items.length ≤ cap) (f : α × ℕ → List β) :
    ((List.finRange cap).flatMap fun j => (items[j.val]?.map (fun a => (a, j.val))).elim [] f) =
      items.zipIdx.flatMap f := by
  have h := finRange_filterMap_getElem items.zipIdx (by simpa using hCap)
  conv_rhs => rw [← h]
  have hFlat (js : List (Fin cap)) :
      js.flatMap (fun j => (items.zipIdx[j.val]?).elim [] f) =
        (js.filterMap fun j => items.zipIdx[j.val]?).flatMap f := by
    induction js with
    | nil => rfl
    | cons j rest ih =>
      rw [List.flatMap_cons, List.filterMap_cons, ih]
      cases items.zipIdx[j.val]? <;> rfl
  simpa only [List.getElem?_zipIdx, Nat.zero_add] using hFlat (List.finRange cap)

end Obfuscation.Universal

end
