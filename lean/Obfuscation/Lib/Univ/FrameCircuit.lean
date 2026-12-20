module

public import Obfuscation.Lib.Univ.WindowCircuit
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Split

@[expose] public noncomputable section

namespace Obfuscation.Universal.RegisterWindow

open Cslib.Circuits Cslib.Encoding Turing.MultiTapeTM

variable {width m n : ℕ}

theorem bit_at {mem : Fin m → Register width} {i : ℕ} (hi : i < m) :
    bit mem i = (mem ⟨i, hi⟩ != 0) := by simp only [bit, cell, dite_eq_left hi]

/-- The represented word is stored at the beginning of memory. Its tail is unrestricted. -/
structure Reads (mem : Fin m → Register width) (word : List Bool) : Prop where
  length_le : word.length ≤ m
  getD_eq (i : ℕ) (hi : i < word.length) : bit mem i = word.getD i false

theorem Reads.takeLeft {mem : Fin m → Register width} {a b : List Bool} (hr : Reads mem (a ++ b)) :
    Reads mem a := by
  have hl : a.length ≤ (a ++ b).length := by simp
  exact ⟨hl.trans hr.length_le, fun i hi => by
    rw [hr.getD_eq i (hi.trans_le hl), List.getD_append _ _ _ _ hi]⟩

theorem delimit_getD_even (word : List Bool) (i : ℕ) (hi : i ≤ word.length) :
    (delimit word).getD (2 * i) false = decide (i < word.length) := by
  induction word generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst i
    rfl
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : i ≤ rest.length := by simpa using hi
      rw [show 2 * (i + 1) = (2 * i).succ.succ by omega, delimit_cons,
        List.getD_cons_succ, List.getD_cons_succ, List.length_cons]
      simpa only [Nat.succ_lt_succ_iff] using ih i h

theorem delimit_getD_odd (word : List Bool) (i : ℕ) (hi : i < word.length) :
    (delimit word).getD (2 * i + 1) false = word.getD i false := by
  induction word generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < rest.length := by simpa using hi
      rw [show 2 * (i + 1) + 1 = (2 * i + 1).succ.succ by omega, delimit_cons,
        List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      exact ih i h

theorem Reads.undelimit_odd {m' : ℕ} {mem : Fin m → Register width} {word : List Bool}
    (hr : Reads mem (delimit word)) (hle : word.length ≤ m') :
    Reads (fun i : Fin m' => cell mem (2 * i.val + 1)) word := by
  refine ⟨hle, fun i hi => ?_⟩
  have hIdx : 2 * i + 1 < (delimit word).length := by simp only [length_delimit]; omega
  have hMem : 2 * i + 1 < m := hIdx.trans_le hr.length_le
  rw [bit_at (hi.trans_le hle)]
  change bit mem (2 * i + 1) = _
  rw [hr.getD_eq _ hIdx, delimit_getD_odd word i hi]

/-- Number of payload bits up to the first cleared tag, for a frame beginning at zero. -/
def payloadLength (cap : ℕ) (mem : Fin m → Register width) : Register width :=
  (List.range cap).foldr (fun j length =>
    if cell mem (2 * j) = 0 then BitVec.ofNat width j else length) (BitVec.ofNat width cap)

theorem payloadLength_eq {cap : ℕ} {mem : Fin m → Register width} {word : List Bool}
    (hMem : Reads mem (delimit word)) (hCap : word.length < cap) :
    payloadLength cap mem = BitVec.ofNat width word.length := by
  unfold payloadLength
  have hTags (j : ℕ) (hj : j ≤ word.length) :
      (cell mem (2 * j) != 0) = decide (j < word.length) := by
    change bit mem (2 * j) = _
    rw [hMem.getD_eq _ (by simp only [length_delimit]; omega), delimit_getD_even word j hj]
  rw [show cap = (word.length + 1) + (cap - (word.length + 1)) by omega, List.range_add]
  rw [List.foldr_append, show word.length + 1 = word.length.succ from rfl, List.range_succ, List.foldr_append]
  have hLast : cell mem (2 * word.length) = 0 := by
    have ht := hTags _ le_rfl
    simpa using ht
  rw [List.foldr_cons, ite_eq_left hLast]
  have hPrior (js : List ℕ) (hs : ∀ j ∈ js, j < word.length) :
      js.foldr (fun j length => if cell mem (2 * j) = 0 then BitVec.ofNat width j else length)
        (BitVec.ofNat width word.length) = BitVec.ofNat width word.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have hj := hs j List.mem_cons_self
      have hNonzero : cell mem (2 * j) ≠ 0 := by
        have ht := hTags _ hj.le
        rw [decide_eq_true hj] at ht
        exact bne_iff_ne.mp ht
      rw [List.foldr_cons, ite_eq_right hNonzero]
      exact ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))
  exact hPrior _ (by simpa only [List.mem_range] using fun j (hj : j < word.length) => hj)

theorem payloadLength_synthesis {s : Set (RegisterFn n width)}
    (mem : Fin m → RegisterFn n width) (hMem : ∀ j, mem j ∈ s)
    (cap : ℕ) (hZero : (fun _ => (0 : Register width)) ∈ s) :
    RegisterSynthesis s {fun x => payloadLength cap (fun i => mem i x)} (1 + 3 * cap) := by
  have hCell (j : ℕ) : (fun x => cell (fun i => mem i x) (2 * j)) ∈ s := by
    by_cases h : 2 * j < m
    · simpa only [cell, dite_eq_left h] using hMem ⟨2 * j, h⟩
    · simpa only [cell, dite_eq_right h] using hZero
  let step (j : ℕ) (prev : RegisterFn n width) (x : Fin n → Register width) :=
    if cell (fun i => mem i x) (2 * j) = 0 then BitVec.ofNat width j else prev x
  have hFold (js : List ℕ) : RegisterSynthesis s
      {js.foldr step (fun _ => BitVec.ofNat width cap)} (1 + 3 * js.length) := by
    induction js with
    | nil => simpa using RegisterSynthesis.const (s := s) (BitVec.ofNat width cap)
    | cons j rest ih =>
      let prev := rest.foldr step (fun _ => BitVec.ofNat width cap)
      let a (x : Fin n → Register width) := cell (fun i => mem i x) (2 * j)
      let p (x : Fin n → Register width) := if a x = 0 then BitVec.ofNat width j else 0
      let q (x : Fin n → Register width) := if a x = 0 then 0 else prev x
      have hP : RegisterSynthesis (s ∪ {prev}) {p} 1 :=
        RegisterSynthesis.map (Or.inl (hCell j)) (fun v => if v = 0 then BitVec.ofNat width j else 0)
      have hQ : RegisterSynthesis (s ∪ {prev}) {q} 1 :=
        RegisterSynthesis.map₂ (Or.inl (hCell j)) (g := prev) (Or.inr rfl)
          (fun v w => if v = 0 then 0 else w)
      have hJoin : RegisterSynthesis ((s ∪ {prev}) ∪ ({p} ∪ {q})) {fun x => p x + q x} 1 :=
        RegisterSynthesis.map₂ (f := p) (g := q) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (· + ·)
      have he : step j prev = fun x => p x + q x := by
        funext x
        change (if a x = 0 then BitVec.ofNat width j else prev x) = p x + q x
        by_cases ha : a x = 0
        · simp only [p, q, ite_eq_left ha]; exact (BitVec.add_zero _).symm
        · simp only [p, q, ite_eq_right ha]; exact (BitVec.zero_add _).symm
      rw [List.foldr_cons, show rest.foldr step (fun _ => BitVec.ofNat width cap) = prev from rfl, he]
      exact (ih.trans ((hP.union hQ).trans hJoin)).mono Set.Subset.rfl Set.Subset.rfl (by simp; omega)
  have hPointwise (js : List ℕ) (x : Fin n → Register width) :
      js.foldr step (fun _ => BitVec.ofNat width cap) x =
        js.foldr (fun j acc => if cell (fun i => mem i x) (2 * j) = 0 then BitVec.ofNat width j else acc)
          (BitVec.ofNat width cap) := by
    induction js with
    | nil => rfl
    | cons j rest ih => simp only [List.foldr_cons, step, ih]
  have hEq : (List.range cap).foldr step (fun _ => BitVec.ofNat width cap) =
      fun x => payloadLength cap (fun i => mem i x) := funext (hPointwise (List.range cap))
  simpa only [hEq, List.length_range] using hFold (List.range cap)

/-- Advance by one delimited item while staying inside the encoded list. -/
def advance (mem : Fin m → Register width) (limit pos : Register width) : Register width :=
  BitVec.ofNat width (min limit.toNat (pos.toNat + 2 * (undelimit (bits (read mem pos))).length + 1))

def position (mem : Fin m → Register width) (limit start : Register width) (j : ℕ) : Register width :=
  (advance mem limit)^[j] start

private theorem read_frame {mem : Fin m → Register width} {a b c : List Bool}
    (hMem : Reads mem (a ++ delimit b ++ c)) (hFit : m < 2 ^ width)
    (hLocal : (delimit b).length ≤ width) :
    undelimit (bits (read mem (BitVec.ofNat width a.length))) = b := by
  have ha : a.length + (delimit b).length ≤ m := by
    have h := hMem.length_le
    simp only [List.length_append] at h
    omega
  have hAddr : (BitVec.ofNat width a.length).toNat = a.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt (ha.trans_lt hFit))]
  refine read_undelimit _ _ b (by simpa only [hAddr] using ha.trans hFit.le) hLocal ?_
  intro i hi
  have hIdx : a.length + i < (a ++ delimit b ++ c).length := by simp only [List.length_append]; omega
  rw [hAddr, hMem.getD_eq _ hIdx,
    List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
    List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

section FramedList

variable {α : Type} {mem : Fin m → Register width} {prefixWord suffixWord : List Bool}
  {enc : α ↪ List Bool} {items : List α}

private theorem listPayload_prefix (enc : α ↪ List Bool) (items : List α) (j : ℕ) :
    encList enc (items.take j) <+: encList enc items := by
  refine ⟨encList enc (items.drop j), ?_⟩
  rw [← encList_append, List.take_append_drop]

theorem position_value
    (hMem : Reads mem (prefixWord ++ encList enc items ++ suffixWord)) (hFit : m < 2 ^ width)
    (hItems : ∀ a ∈ items, (delimit (enc a)).length ≤ width) (j : ℕ) :
    let start := BitVec.ofNat width prefixWord.length
    let limit := BitVec.ofNat width (prefixWord.length + (encList enc items).length)
    position mem limit start j = BitVec.ofNat width
      (prefixWord.length + (encList enc (items.take j)).length) := by
  let limitNat := prefixWord.length + (encList enc items).length
  have hLimit : limitNat < 2 ^ width := by
    have h := hMem.length_le
    simp only [List.length_append] at h
    exact (show limitNat ≤ m from by dsimp only [limitNat]; omega).trans_lt hFit
  have hPrefix (i : ℕ) : prefixWord.length + (encList enc (items.take i)).length ≤ limitNat :=
    Nat.add_le_add_left (listPayload_prefix enc items i).length_le _
  dsimp only
  induction j with
  | zero => simp [position]
  | succ j ih =>
    simp only [position, Function.iterate_succ_apply'] at *
    rw [ih]
    have hValue : (BitVec.ofNat width (prefixWord.length + (encList enc (items.take j)).length)).toNat =
        prefixWord.length + (encList enc (items.take j)).length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((hPrefix j).trans_lt hLimit)]
    by_cases hj : j < items.length
    · have hMem' : Reads mem ((prefixWord ++ encList enc (items.take j)) ++
          delimit (enc items[j]) ++ (encList enc (items.drop (j + 1)) ++ suffixWord)) := by
        convert hMem using 1
        rw [encList_split_at enc items hj]
        simp only [List.append_assoc]
      have hRead := read_frame hMem' hFit (hItems _ (List.getElem_mem hj))
      rw [List.length_append] at hRead
      have hTake : items.take (j + 1) = items.take j ++ [items[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj]
        rfl
      have hLen : (encList enc (items.take (j + 1))).length =
          (encList enc (items.take j)).length + (delimit (enc items[j])).length := by
        simp only [hTake, encList_append, encList_singleton, List.length_append]
      unfold advance
      rw [hValue, hRead, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLimit, hLen]
      have hSum : prefixWord.length + (encList enc (items.take j)).length +
          2 * (enc items[j]).length + 1 = prefixWord.length + (encList enc (items.take (j+1))).length := by
        simp only [hLen, length_delimit]
        omega
      rw [hSum, min_eq_right (hPrefix (j + 1)), hLen]
    · have hTake := List.take_of_length_le (Nat.le_of_not_gt hj)
      have hTake' := List.take_of_length_le (show items.length ≤ j + 1 by omega)
      unfold advance
      rw [hValue, hTake, hTake', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLimit, min_eq_left (by omega)]

theorem position_read
    (hMem : Reads mem (prefixWord ++ encList enc items ++ suffixWord)) (hFit : m < 2 ^ width)
    (hItems : ∀ a ∈ items, (delimit (enc a)).length ≤ width) {j : ℕ} (hj : j < items.length) :
    let start := BitVec.ofNat width prefixWord.length
    let limit := BitVec.ofNat width (prefixWord.length + (encList enc items).length)
    undelimit (bits (read mem (position mem limit start j))) = enc items[j] := by
  dsimp only
  rw [position_value hMem hFit hItems j]
  have hMem' : Reads mem ((prefixWord ++ encList enc (items.take j)) ++
      delimit (enc items[j]) ++ (encList enc (items.drop (j + 1)) ++ suffixWord)) := by
    convert hMem using 1
    rw [encList_split_at enc items hj]
    simp only [List.append_assoc]
  simpa only [List.length_append] using read_frame hMem' hFit (hItems _ (List.getElem_mem hj))

theorem position_active
    (hMem : Reads mem (prefixWord ++ encList enc items ++ suffixWord)) (hFit : m < 2 ^ width)
    (hItems : ∀ a ∈ items, (delimit (enc a)).length ≤ width) (j : ℕ) :
    let start := BitVec.ofNat width prefixWord.length
    let limit := BitVec.ofNat width (prefixWord.length + (encList enc items).length)
    (position mem limit start j).toNat < limit.toNat ↔ j < items.length := by
  have hLimit : prefixWord.length + (encList enc items).length < 2 ^ width := by
    have h := hMem.length_le
    simp only [List.length_append] at h
    omega
  have hPrefix := (listPayload_prefix enc items j).length_le
  dsimp only
  rw [position_value hMem hFit hItems j, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show prefixWord.length + (encList enc (items.take j)).length < 2 ^ width by omega),
    Nat.mod_eq_of_lt hLimit, Nat.add_lt_add_iff_left]
  by_cases hj : j < items.length
  · refine ⟨fun _ => hj, fun _ => ?_⟩
    conv_rhs => rw [encList_split_at enc items hj]
    simp only [List.length_append, length_delimit]
    omega
  · simp only [iff_false_intro hj, List.take_of_length_le (Nat.le_of_not_gt hj), lt_self_iff_false]

end FramedList

private theorem advance_synthesis {s : Set (RegisterFn n width)} (hWidth : 0 < width)
    (mem : Fin m → RegisterFn n width) (hMem : ∀ j, mem j ∈ s)
    (limit pos : RegisterFn n width) (hLimit : limit ∈ s) (hPos : pos ∈ s)
    (hZero : (fun _ => (0 : Register width)) ∈ s) :
    RegisterSynthesis s {fun x => advance (fun j => mem j x) (limit x) (pos x)}
      (width * (4 * m + 3) + 2) := by
  let window (x : Fin n → Register width) := read (fun j => mem j x) (pos x)
  let delta (w : Register width) := 2 * (undelimit (bits w)).length + 1
  have hW : RegisterSynthesis s {window} (width * (4 * m + 3)) :=
    read_synthesis hWidth mem hMem pos hPos hZero
  -- Use the saturated successor so the final minimum sees the true value even at the word cap.
  let clamped (x : Fin n → Register width) := BitVec.ofNat width
    (min (2 ^ width - 1) ((pos x).toNat + delta (window x)))
  have hClamped : RegisterSynthesis (s ∪ {window}) {clamped} 1 :=
    RegisterSynthesis.map₂ (Or.inl hPos) (g := window) (Or.inr rfl)
      (fun p w => BitVec.ofNat width (min (2 ^ width - 1) (p.toNat + delta w)))
  have hOut := RegisterSynthesis.map₂ (s := s ∪ ({window} ∪ {clamped}))
    (Or.inl hLimit) (g := clamped) (Or.inr (Or.inr rfl)) (fun l p => BitVec.ofNat width (min l.toNat p.toNat))
  refine ((hW.comp hClamped).trans hOut).mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) (by omega)
  have hEq : (fun x => advance (fun j => mem j x) (limit x) (pos x)) =
      (fun x => BitVec.ofNat width (min (limit x).toNat (clamped x).toNat)) := by
    funext x
    have hL := (limit x).isLt
    have hM : min (2 ^ width - 1) ((pos x).toNat + delta (window x)) < 2 ^ width := by
      have := Nat.two_pow_pos width
      have := min_le_left (2 ^ width - 1) ((pos x).toNat + delta (window x))
      omega
    have hBound : (limit x).toNat ≤ 2 ^ width - 1 := by omega
    dsimp only [clamped]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM,
      ← min_assoc (limit x).toNat, min_eq_left hBound]
    simp only [advance, delta, window, Nat.add_assoc]
  exact hEq ▸ Set.mem_singleton _

theorem position_synthesis {s : Set (RegisterFn n width)} (hWidth : 0 < width)
    (mem : Fin m → RegisterFn n width) (hMem : ∀ j, mem j ∈ s)
    (limit start : RegisterFn n width) (hLimit : limit ∈ s) (hStart : start ∈ s)
    (hZero : (fun _ => (0 : Register width)) ∈ s) (j : ℕ) :
    RegisterSynthesis s {fun x => position (fun i => mem i x) (limit x) (start x) j}
      (j * (width * (4 * m + 3) + 2)) := by
  induction j with
  | zero => simpa only [position, Function.iterate_zero_apply, Nat.zero_mul] using Synthesis.of_mem hStart
  | succ j ih =>
    rw [Nat.succ_mul]
    let pos (x : Fin n → Register width) := position (fun i => mem i x) (limit x) (start x) j
    have hNext := advance_synthesis (s := s ∪ {pos}) hWidth mem (fun i => Or.inl (hMem i)) limit
      pos (Or.inl hLimit) (Or.inr rfl) (Or.inl hZero)
    simpa only [pos, position, Function.iterate_succ_apply'] using ih.trans hNext

/-- Take one field from the indexed item. Positions beyond the end of the list supply zero. -/
def decodeField (mem : Fin m → Register width) (limit start : Register width)
    (j : ℕ) (field : List Bool → Register width) : Register width :=
  let pos := position mem limit start j
  if pos.toNat < limit.toNat then field (undelimit (bits (read mem pos))) else 0

theorem decodeField_value {α : Type} {mem : Fin m → Register width} {pre post : List Bool}
    {enc : α ↪ List Bool} {items : List α}
    (hMem : Reads mem (pre ++ encList enc items ++ post)) (hFit : m < 2 ^ width)
    (hItems : ∀ a ∈ items, (delimit (enc a)).length ≤ width)
    (j : ℕ) (field : List Bool → Register width) :
    decodeField mem (BitVec.ofNat width (pre.length + (encList enc items).length)) (BitVec.ofNat width pre.length)
      j field = items[j]?.elim 0 (field ∘ enc) := by
  unfold decodeField
  have hAct := position_active hMem hFit hItems j
  dsimp only at hAct ⊢
  by_cases hj : j < items.length
  · have h := position_read hMem hFit hItems hj
    dsimp only at h
    rw [ite_eq_left (hAct.mpr hj), h, List.getElem?_eq_getElem hj]
    rfl
  · rw [ite_eq_right (mt hAct.mp hj), List.getElem?_eq_none (Nat.le_of_not_gt hj)]
    rfl

theorem decodeField_synthesis {s : Set (RegisterFn n width)} (hWidth : 0 < width)
    (mem : Fin m → RegisterFn n width) (hMem : ∀ j, mem j ∈ s)
    (limit start : RegisterFn n width) (hLimit : limit ∈ s) (hStart : start ∈ s)
    (hZero : (fun _ => (0 : Register width)) ∈ s) (j : ℕ) (field : List Bool → Register width) :
    RegisterSynthesis s {fun x => decodeField (fun i => mem i x) (limit x) (start x) j field}
      ((j + 1) * (width * (4 * m + 3) + 2)) := by
  let pos (x : Fin n → Register width) := position (fun i => mem i x) (limit x) (start x) j
  let window (x : Fin n → Register width) := read (fun i => mem i x) (pos x)
  let active (x : Fin n → Register width) := registerBit width (decide ((pos x).toNat < (limit x).toNat))
  have hPos : RegisterSynthesis s {pos} (j * (width * (4 * m + 3) + 2)) :=
    position_synthesis hWidth mem hMem limit start hLimit hStart hZero j
  have hW : RegisterSynthesis (s ∪ {pos}) {window} (width * (4 * m + 3)) :=
    read_synthesis hWidth mem (fun i => Or.inl (hMem i)) pos (Or.inr rfl) (Or.inl hZero)
  have hF : RegisterSynthesis (s ∪ {pos}) {active} 1 :=
    RegisterSynthesis.map₂ (f := pos) (Or.inr rfl) (Or.inl hLimit)
      (fun p l => registerBit width (decide (p.toNat < l.toNat)))
  have hEnd := RegisterSynthesis.map₂ (s := s ∪ ({pos} ∪ ({window} ∪ {active})))
    (f := window) (g := active) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
    (fun w a => if a = 0 then 0 else field (undelimit (bits w)))
  refine ((hPos.comp (hW.union hF)).trans hEnd).mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_)
    (by rw [Nat.add_mul]; omega)
  have he : (fun x => decodeField (fun i => mem i x) (limit x) (start x) j field) =
      (fun x => if active x = 0 then 0 else field (undelimit (bits (window x)))) := by
    funext x
    have hAct : active x ≠ 0 ↔ (pos x).toNat < (limit x).toNat :=
      (registerBit_nonzero hWidth _).trans (by simp)
    change (if (pos x).toNat < (limit x).toNat then field (undelimit (bits (window x))) else 0) = _
    by_cases h : (pos x).toNat < (limit x).toNat
    · rw [ite_eq_left h, ite_eq_right (hAct.mpr h)]
    · rw [ite_eq_right h, ite_eq_left (Classical.not_not.mp (mt hAct.mp h))]
  exact he ▸ Set.mem_singleton _

end Obfuscation.Universal.RegisterWindow

end
