module

public import Obfuscation.Lib.Univ.DecodeCircuit
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Basic

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits

/-- Fixed order of potential requests, including two possible arguments for each gate. -/
abbrev RequestPosition (S o : ℕ) := (Fin S × Fin 2) ⊕ Fin o

def requestPositions (S o : ℕ) : List (RequestPosition S o) :=
  ((List.finRange S).flatMap fun j => (List.finRange 2).map fun k => .inl (j, k)) ++
    (List.finRange o).map Sum.inr

theorem requestPositions_length (S o : ℕ) : (requestPositions S o).length = 2 * S + o := by
  simp only [requestPositions, List.length_append, List.length_flatMap, List.length_map,
    List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

def sourceWire {S o : ℕ} (code : CircuitCode) : RequestPosition S o → Option ℕ
  | .inl (j, k) => code.1[j.val]?.bind fun gate => gate.2[k.val]?
  | .inr j => code.2[j.val]?

theorem sourceWire_mem_codeUses {S o : ℕ} {code : CircuitCode} {i : RequestPosition S o}
    {v : ℕ} (h : sourceWire code i = some v) : v ∈ codeUses code := by
  unfold codeUses
  rcases i with ⟨j, k⟩ | j
  · unfold sourceWire at h
    cases hGet : code.1[j.val]? with
    | none => simp [hGet] at h
    | some g =>
      have hg := List.mem_of_getElem? hGet
      have hv := List.mem_of_getElem? (show g.2[k.val]? = some v from by simpa only [hGet, Option.bind_some] using h)
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, hg, hv⟩)
  · exact List.mem_append_right _ (List.mem_of_getElem? h)

def candidateTarget {S o : ℕ} (n siteCount : ℕ) (root : ℕ → ℕ) : RequestPosition S o → ℕ
  | .inl (j, k) => 2 * root (n + j.val) + k.val
  | .inr j => 2 * (siteCount - o + j.val)

private theorem wireSlots {α β : Type} (l : List α) (cap : ℕ) (h : l.length ≤ cap)
    (f : α × ℕ → β) :
    ((List.finRange cap).filterMap fun j => l[j.val]?.map fun a => f (a, j.val)) = l.zipIdx.map f := by
  have hMap := finRange_filterMap_zipIdx l h (fun v => some (f v))
  rw [List.filterMap_eq_map'] at hMap
  have he (j : Fin cap) : (l[j.val]?.map (fun a => (a, j.val))).bind (fun v => some (f v)) =
      l[j.val]?.map (fun a => f (a, j.val)) := by cases l[j.val]? <;> rfl
  simpa only [he] using hMap

theorem requests_value {S n o siteCount : ℕ} (code : CircuitCode) (sources : List SourceSiteData)
    (hCount : code.1.length ≤ S) (hOutputs : code.2.length = o)
    (hArity : ∀ g ∈ code.1, g.2.length ≤ 2) :
    (requestPositions S o).filterMap (fun i =>
      (sourceWire code i).map fun w =>
        (w, candidateTarget n siteCount (fun j => (sources.getD j (0, 0, 0)).1) i)) =
      gateRequests n sources code.1 ++ outputRequests siteCount code.2 := by
  rw [requestPositions, List.filterMap_append, List.filterMap_flatMap]
  congr 1
  · simp only [List.filterMap_map, Function.comp_apply, sourceWire, candidateTarget]
    unfold gateRequests
    rw [← finRange_flatMap_zipIdx code.1 hCount]
    apply List.flatMap_congr
    intro j _
    cases hj : code.1[j.val]? with
    | none => simp
    | some g =>
      simp only [Option.bind_some, Option.map_some, Option.elim_some]
      exact wireSlots g.2 2 (hArity _ (List.mem_of_getElem? hj))
        (fun a => (a.1, 2 * (sources.getD (n + j.val) (0, 0, 0)).1 + a.2))
  · simp only [List.filterMap_map, Function.comp_apply, sourceWire, candidateTarget, outputRequests]
    rw [← hOutputs]
    exact wireSlots code.2 code.2.length le_rfl (fun a => (a.1, 2 * (siteCount - code.2.length + a.2)))

theorem requestSources_eq {S o : ℕ} (code : CircuitCode) (hCount : code.1.length ≤ S)
    (hOutputs : code.2.length = o) (hArity : ∀ g ∈ code.1, g.2.length ≤ 2) :
    (requestPositions S o).filterMap (sourceWire code) = codeUses code := by
  have h := congrArg (List.map Prod.fst) (requests_value (n := 0) (siteCount := 0)
    (S := S) code [] hCount hOutputs hArity)
  simp only [List.map_filterMap, Function.comp_def, Option.map_map, List.map_append,
    gateRequests, List.map_flatMap, List.map_map, outputRequests, List.zipIdx_map_fst] at h
  change _ = List.flatMap Prod.snd code.1 ++ code.2
  have he : (fun a : RequestPosition S o =>
      (sourceWire code a).map (fun w => (w, candidateTarget 0 0 (fun j => (([] : List SourceSiteData).getD j (0,0,0)).1) a).1)) =
      sourceWire code := by
    funext a
    simp
  rw [he] at h
  change _ = code.1.zipIdx.flatMap (Prod.snd ∘ Prod.fst) ++ code.2 at h
  simp only [Function.comp_def] at h
  rw [← List.flatMap_map (g := Prod.snd) (f := Prod.fst), List.zipIdx_map_fst] at h
  exact h

def requestRegisterActive {S n o : ℕ} (x : RegisterCodeInput S n o) :
    RequestPosition S o → Register (compilerRegisterWidth S n o)
  | .inl (j, k) => registerBit _ (decide (k.val < (decodeRegisterCode x (.inl (j, 2))).toNat))
  | .inr _ => 1

def requestRegisterSource {S n o : ℕ} (x : RegisterCodeInput S n o) :
    RequestPosition S o → Register (compilerRegisterWidth S n o)
  | .inl (j, k) => decodeRegisterCode x (.inl (j, ⟨3 + k.val, by omega⟩))
  | .inr j => decodeRegisterCode x (.inr j)

theorem code_validForRegisters {S n o : ℕ} (C : BoundedCircuit S n o) :
    C.val.code.1.length ≤ S ∧ C.val.code.2.length = o ∧
      (∀ g ∈ C.val.code.1, g.2.length ≤ 2) ∧
      ∀ v ∈ codeUses C.val.code, v < n + C.val.code.1.length := by
  obtain ⟨hGate, hOut, hWires⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := C.val.code)).mp (by simp)
  have hCount := (gateCount_le_circuitSize C.val).trans C.property
  rw [← Circuit.length_code_fst] at hCount
  refine ⟨hCount, hOut, ?_, ?_⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    rw [(hGate.getElem j hj).1]
    cases (C.val.code.1[j]).1 <;> simp
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨g, hg, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
      exact ((hGate.getElem j hj).2 v hv).trans_le (by omega)
    · exact hWires v hv

theorem requestRegister_value {S n o : ℕ} (C : BoundedCircuit S n o) (i : RequestPosition S o) :
    let width := compilerRegisterWidth S n o
    let x := compilerRegisterInput width (def_code C)
    (if requestRegisterActive x i = 0 then none else some (requestRegisterSource x i).toNat) =
      sourceWire C.val.code i := by
  let width := compilerRegisterWidth S n o
  let x := compilerRegisterInput width (def_code C)
  have hWidth : 0 < width := by simp [width, compilerRegisterWidth]
  let b := S + n + o + 2
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hb2 : b ≤ b ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hFit : b < 2 ^ width := by
    have h2 := compilerRegisterWidth_fit S n o
    have h3 : b ^ 2 ≤ 128 * b ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
    exact (hb2.trans h3).trans_lt h2
  have h1 : n + S < 2 ^ width := (show n + S ≤ b by dsimp [b]; omega).trans_lt hFit
  have hTwo : 2 < 2 ^ width := hb.trans_lt hFit
  have ⟨hCount, hOutLen, hArity, hWires⟩ := code_validForRegisters C
  obtain ⟨hGate', hOut'⟩ := decodeRegisterCode_value C
  have hGate (j : Fin S) (f : Fin 5) : decodeRegisterCode x (.inl (j, f)) =
      C.val.code.1[j.val]?.elim 0 (registerGateField width f) := hGate' j f
  have hOut (j : Fin o) : decodeRegisterCode x (.inr j) =
      C.val.code.2[j.val]?.elim 0 (BitVec.ofNat width) := hOut' j
  change (if requestRegisterActive x i = 0 then none else some (requestRegisterSource x i).toNat) = _
  rcases i with ⟨j,k⟩ | j
  · change (if registerBit width (decide (k.val < (decodeRegisterCode x (.inl (j, 2))).toNat)) = 0 then
        none else some (decodeRegisterCode x (.inl (j, ⟨3 + k.val, by omega⟩))).toNat) =
      C.val.code.1[j.val]?.bind (fun g => g.2[k.val]?)
    rw [hGate j 2]
    cases hj : C.val.code.1[j.val]? with
    | none =>
      change (if registerBit width (decide (k.val < (0 : Register width).toNat)) = 0 then none else _) = none
      simp only [show (0 : Register width).toNat = 0 from BitVec.toNat_zero, Nat.not_lt_zero,
        decide_false, show registerBit width false = 0 from rfl, ite_true]
    | some gate =>
      change (if registerBit width (decide (k.val < (BitVec.ofNat width gate.2.length).toNat)) = 0 then
        none else some (decodeRegisterCode x (.inl (j, ⟨3 + k.val, by omega⟩))).toNat) = _
      rw [Option.bind_some]
      have hF0 : (⟨3 + k.val, by omega⟩ : Fin 5).val ≠ 0 := by simp
      have hF1 : (⟨3 + k.val, by omega⟩ : Fin 5).val ≠ 1 := by change 3 + k.val ≠ 1; omega
      have hF2 : (⟨3 + k.val, by omega⟩ : Fin 5).val ≠ 2 := by change 3 + k.val ≠ 2; omega
      have hAr := hArity gate (List.mem_of_getElem? hj)
      have hLen : (BitVec.ofNat width gate.2.length).toNat = gate.2.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hAr.trans_lt hTwo)]
      rw [hLen]
      by_cases hk : k.val < gate.2.length
      · have hn : registerBit width (decide (k.val < gate.2.length)) ≠ 0 :=
          (registerBit_nonzero hWidth _).mpr (decide_eq_true hk)
        rw [ite_eq_right hn, hGate, hj]
        simp only [Option.elim_some, registerGateField, hF0, hF1, hF2, ite_false,
          Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hk, List.getElem?_eq_getElem hk]
        have hv : gate.2[k.val] < 2 ^ width := by
          have hMem := List.mem_append_left C.val.code.2
            (List.mem_flatMap.mpr ⟨gate, List.mem_of_getElem? hj, List.getElem_mem hk⟩)
          exact ((hWires _ hMem).trans_le (by omega)).trans h1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
      · simp [hk, registerBit]
  · have hj : j.val < C.val.code.2.length := by rw [hOutLen]; exact j.isLt
    have hv : C.val.code.2[j.val] < 2 ^ width :=
      ((hWires _ (List.mem_append_right _ (List.getElem_mem hj))).trans_le (by omega)).trans h1
    change (if (1 : Register width) = 0 then none
      else some (decodeRegisterCode x (.inr j)).toNat) = C.val.code.2[j.val]?
    rw [hOut, List.getElem?_eq_getElem hj, Option.elim_some]
    rw [ite_eq_right (show (1 : Register width) ≠ 0 by simp [hWidth.ne']),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

def requestSourceWires (S n o : ℕ) : Set (RegisterFn (codeLength S n o) (compilerRegisterWidth S n o)) :=
  Set.range (fun i x => requestRegisterSource x i) ∪ Set.range (fun i x => requestRegisterActive x i)

theorem requestSourceWires_synthesis (S n o : ℕ) :
    RegisterSynthesis (registerCodeWires S n o) (requestSourceWires S n o) (2 * S + o) := by
  let s := registerCodeWires S n o
  have hCard : Fintype.card (RequestPosition S o) = 2 * S + o := by
    simp [RequestPosition, Nat.mul_comm]
  have hFlags : RegisterSynthesis s (Set.range (fun i x => requestRegisterActive x i)) (2 * S + o) := by
    simpa only [hCard, Nat.mul_one] using
      RegisterSynthesis.family (s := s) (fun i x => requestRegisterActive x i) 1 (fun i => by
        rcases i with ⟨j,k⟩ | j
        · exact RegisterSynthesis.map (s := s) (f := fun x => decodeRegisterCode x (.inl (j, 2)))
            ⟨.inl (j, 2), rfl⟩ (fun w => registerBit _ (decide (k.val < w.toNat)))
        · exact RegisterSynthesis.const (s := s) 1)
  have hSources : Set.range (fun i x => requestRegisterSource x i) ⊆ s := by
    rintro _ ⟨⟨j,k⟩ | j, rfl⟩
    · exact ⟨.inl (j, ⟨3 + k.val, by omega⟩), rfl⟩
    · exact ⟨.inr j, rfl⟩
  exact ((Synthesis.of_subset hSources).union hFlags).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Count an address in a fixed list of candidate requests, ignoring inactive entries. -/
def requestRegisterCount {S n o : ℕ} (x : RegisterCodeInput S n o)
    (items : List (RequestPosition S o)) (source : Register (compilerRegisterWidth S n o)) :
    Register (compilerRegisterWidth S n o) :=
  items.foldr (fun i acc => registerBit _ (requestRegisterActive x i != 0 &&
      requestRegisterSource x i == source) + acc) 0

theorem requestRegisterCount_value {S n o : ℕ} (C : BoundedCircuit S n o)
    (items : List (RequestPosition S o)) (source : Register (compilerRegisterWidth S n o)) :
    requestRegisterCount (compilerRegisterInput _ (def_code C)) items source =
      BitVec.ofNat _ ((items.filterMap (sourceWire C.val.code)).count source.toNat) := by
  let x : RegisterCodeInput S n o := compilerRegisterInput _ (def_code C)
  change requestRegisterCount x items source = _
  induction items with
  | nil => rfl
  | cons i items ih =>
    have h := requestRegister_value C i
    change (if requestRegisterActive x i = 0 then none else some (requestRegisterSource x i).toNat) = _ at h
    unfold requestRegisterCount
    rw [List.foldr_cons]
    change _ + requestRegisterCount x items source = _
    rw [ih, List.filterMap_cons, ← h]
    by_cases hi : requestRegisterActive x i = 0
    · rw [ite_eq_left hi]
      simp [hi, registerBit]
    · rw [ite_eq_right hi]
      have hn : (requestRegisterActive x i != 0) = true := bne_iff_ne.mpr hi
      rw [hn, Bool.true_and]
      by_cases he : requestRegisterSource x i = source
      · rw [he, beq_self_eq_true, List.count_cons_self]
        change BitVec.ofNat _ 1 + BitVec.ofNat _ _ = BitVec.ofNat _ (_ + 1)
        rw [BitVec.ofNat_add_ofNat, Nat.add_comm 1]
      · have hne : (requestRegisterSource x i).toNat ≠ source.toNat := mt BitVec.toNat_inj.mp he
        rw [List.count_cons_of_ne hne, beq_eq_false_iff_ne.mpr he]
        simp [registerBit]

theorem requestRegisterCount_synthesis {S n o : ℕ}
    {s : Set (RegisterFn (codeLength S n o) (compilerRegisterWidth S n o))}
    (hWires : requestSourceWires S n o ⊆ s)
    (items : List (RequestPosition S o)) (source : RegisterFn (codeLength S n o) (compilerRegisterWidth S n o))
    (hSource : source ∈ s)
    (hZero : (fun _ => (0 : Register (compilerRegisterWidth S n o))) ∈ s) :
    RegisterSynthesis s {fun x => requestRegisterCount x items (source x)} (3 * items.length) := by
  let width := compilerRegisterWidth S n o
  have hW : 0 < width := by simp [width, compilerRegisterWidth]
  let test (i : RequestPosition S o) (x : RegisterCodeInput S n o) :=
    registerBit width (requestRegisterActive x i != 0 && requestRegisterSource x i == source x)
  have hTest (i : RequestPosition S o) : RegisterSynthesis s {test i} 2 := by
    let eq (x : RegisterCodeInput S n o) := registerBit width (requestRegisterSource x i == source x)
    have hEq : RegisterSynthesis s {eq} 1 :=
      RegisterSynthesis.map₂ (f := fun x => requestRegisterSource x i)
        (hWires (Or.inl ⟨i,rfl⟩)) hSource (fun a b => registerBit width (a == b))
    have hActive : (fun x => requestRegisterActive x i) ∈ s := hWires (Or.inr ⟨i,rfl⟩)
    have hAnd := RegisterSynthesis.map₂ (s := s ∪ {eq}) (Or.inl hActive) (g := eq)
      (Or.inr rfl) (fun a b => registerBit width (a != 0 && b != 0))
    have hb (b : Bool) : (registerBit width b != 0) = b :=
      Bool.eq_iff_iff.mpr ((bne_iff_ne).trans (registerBit_nonzero hW b))
    simpa only [eq, test, hb, Nat.reduceAdd] using hEq.trans hAnd
  have h := Synthesis.foldr (I := fullInterpretation (k := 2)) (· + ·) 1
    (fun a b => RegisterSynthesis.map₂ (f := a) (g := b) (by simp) (by simp) (· + ·))
    items (f := test) (cost := fun _ => 2) (Synthesis.of_mem hZero) (fun i _ => hTest i)
  simpa only [requestRegisterCount, test, List.map_const', List.sum_replicate, smul_eq_mul,
    Nat.add_zero, Nat.reduceAdd, Nat.mul_comm] using h

end Obfuscation.Universal

end
