module

public import Obfuscation.Lib.Univ.DemandSynthesis
public import Obfuscation.Lib.Univ.NormalizationTables
import Mathlib.Data.List.GetD

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits

abbrev TablePosition (S n o : ℕ) := CopyPosition S n o ⊕ (Fin S ⊕ Fin o)

def tablePositions (S n o : ℕ) : List (TablePosition S n o) :=
  (copyPositions S n o).map Sum.inl ++
    ((List.finRange S).map (Sum.inr ∘ Sum.inl) ++ (List.finRange o).map (Sum.inr ∘ Sum.inr))

theorem tablePositions_length (S n o : ℕ) :
    (tablePositions S n o).length = (n + S) * (2 * S + o) + (S + o) := by
  simp only [tablePositions, List.length_append, List.length_map, List.length_finRange, copyPositions_length]

def tableActive {S n o : ℕ} (x : RegisterCodeInput S n o) :
    TablePosition S n o → Register (compilerRegisterWidth S n o)
  | .inl i => copyActive x i
  | .inr (.inl i) => decodeRegisterCode x (.inl (i, 0))
  | .inr (.inr _) => 1

def tableSite {S n o : ℕ} (x : RegisterCodeInput S n o) : TablePosition S n o → ℕ
  | .inl i => (registerSite x i.1.val).2.1.toNat + i.2.val
  | .inr (.inl i) => (registerSite x (n + i.val)).1.toNat
  | .inr (.inr i) => bridgeSiteCount S - o + i.val

def tableOp {S n o : ℕ} (x : RegisterCodeInput S n o) : TablePosition S n o → Option Boolean.Op
  | .inr (.inl i) => some (registerOpOfNumber (decodeRegisterCode x (.inl (i, 1))).toNat)
  | _ => none

def tableRegister (width : ℕ) (op : Option Boolean.Op) : Register width :=
  (BitVec.ofBoolListLE (tableWord op)).setWidth width

theorem tableRegister_bit {width : ℕ} (hWidth : 4 ≤ width) (op : Option Boolean.Op) (i : Fin 4) :
    (tableRegister width op).getLsbD i.val = op.elim (copyTable i) (fun g => gateTable g i) := by
  rw [tableRegister, BitVec.getLsbD_setWidth, decide_eq_true (i.isLt.trans_le hWidth), Bool.true_and,
    BitVec.getLsbD_ofBoolListLE, tableWord_read]

def tableWriteData {S n o : ℕ} (x : RegisterCodeInput S n o) (p : TablePosition S n o) : TableWrite :=
  (tableSite x p, tableOp x p)

def allTableWrites {S n o : ℕ} (C : BoundedCircuit S n o) : List TableWrite :=
  copyTableWrites (allocatedSources C) ++
    (gateTableWrites n (allocatedSources C) C.val.code.1 ++ outputTableWrites (bridgeSiteCount S) o)

set_option maxHeartbeats 1000000 in
private theorem tableWrites_value {S n o : ℕ} (C : BoundedCircuit S n o) :
    let x := compilerRegisterInput (compilerRegisterWidth S n o) (def_code C)
    (tablePositions S n o).filterMap (fun p => if tableActive x p = 0 then none else some (tableWriteData x p)) =
      allTableWrites C := by
  let width := compilerRegisterWidth S n o
  let x : RegisterCodeInput S n o := compilerRegisterInput width (def_code C)
  let accept (p : TablePosition S n o) := if tableActive x p = 0 then none else some (tableWriteData x p)
  have hWidth : 0 < width := by simp [width, compilerRegisterWidth]
  change (tablePositions S n o).filterMap accept = _
  have hCopy : (copyPositions S n o).filterMap (fun p => accept (.inl p)) = copyTableWrites (allocatedSources C) :=
    copyPositions_value C (fun site j => (site.2.1 + j, none))
  have hGates : (List.finRange S).filterMap (fun i => accept (.inr (.inl i))) =
      gateTableWrites n (allocatedSources C) C.val.code.1 := by
    let f : (Boolean.Op × List ℕ) × ℕ → TableWrite := fun (g,j) =>
      (((allocatedSources C).getD (n + j) (0,0,0)).1, some g.1)
    have h := finRange_filterMap_zipIdx C.val.code.1 (code_validForRegisters C).1 (fun a => some (f a))
    rw [List.filterMap_eq_map'] at h
    change _ = C.val.code.1.zipIdx.map f
    rw [← h]
    apply List.filterMap_congr rfl
    intro i _
    obtain ⟨hDecoder, _⟩ := decodeRegisterCode_value C
    have hField (j : Fin 5) : decodeRegisterCode x (.inl (i,j)) =
        C.val.code.1[i.val]?.elim 0 (registerGateField width j) := hDecoder i j
    cases hGet : C.val.code.1[i.val]? with
    | none =>
      have hAct : tableActive x (.inr (.inl i)) = 0 := by rw [tableActive, hField, hGet]; rfl
      simp only [accept, hAct, ite_true, Option.map_none, Option.bind_none]
    | some g =>
      have hAct : tableActive x (.inr (.inl i)) ≠ 0 := by
        rw [tableActive, hField, hGet]
        change (BitVec.ofNat width 1) ≠ 0
        exact (registerBit_nonzero hWidth true).mpr rfl
      have hi : i.val < C.val.code.1.length := List.getElem?_eq_some_iff.mp hGet |>.choose
      have hRoot := congrArg Prod.fst (registerSite_value C (show n + i.val < n + C.val.code.1.length by omega))
      change (registerSite x (n + i.val)).1.toNat = ((allocatedSources C).getD (n + i.val) (0,0,0)).1 at hRoot
      have hWidthFit : 5 ≤ 2 ^ width := by
        have h := compilerRegisterWidth_fit S n o
        have h' : 5 ≤ 128 * (S+n+o+2)^2 := by
          have hp : 1 ≤ (S+n+o+2)^2 := Nat.one_le_pow _ _ (by omega)
          omega
        exact h'.trans h.le
      have hOp : tableOp x (.inr (.inl i)) = some g.1 := by
        rw [tableOp, hField, hGet]
        change some (registerOpOfNumber (BitVec.ofNat width (registerOpNumber g.1)).toNat) = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((registerOpNumber_lt g.1).trans_le hWidthFit),
          registerOpOfNumber_roundtrip]
      simp only [accept, ite_eq_right hAct, Option.map_some, Option.bind_some]
      rw [tableWriteData, tableSite, hOp, hRoot]
  have hOut : (List.finRange o).filterMap (fun i => accept (.inr (.inr i))) =
      outputTableWrites (bridgeSiteCount S) o := by
    have hOne : (1 : Register width) ≠ 0 := (registerBit_nonzero hWidth true).mpr rfl
    have hAccept (i : Fin o) : accept (.inr (.inr i)) = some (bridgeSiteCount S - o + i.val, none) := by
      unfold accept
      change (if (1 : Register width) = 0 then none else _) = _
      rw [ite_eq_right hOne]
      rfl
    simp only [hAccept, List.filterMap_eq_map', outputTableWrites]
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  simp only [tablePositions, List.filterMap_append, List.filterMap_map, Function.comp_def,
    hCopy, hGates, hOut, allTableWrites]

private theorem allTableWrites_in_bounds {S n o : ℕ} (C : BoundedCircuit S n o)
    (w : TableWrite) (hw : w ∈ allTableWrites C) : w.1 < bridgeSiteCount S := by
  let cap := bridgeSiteCount S
  let fanout := sourceFanoutList (n + C.val.code.1.length) C.val.code
  have hShape : (allocateSitesList n fanout).1 + o ≤ cap :=
    (circuitSites_capacity C.val).trans (normalizedShape_space C)
  have hSources (i : ℕ) (hi : i < n + C.val.code.1.length) :
      (allocatedSources C).getD i (0,0,0) ∈ (allocateSitesList n fanout).2 :=
    layout_getD_mem (by simpa [fanout, sourceFanoutList] using hi)
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨p, hp, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have hOwn : p.Owns (p.2.1 + i) :=
      Or.inr ⟨by omega, by have := List.mem_range.mp hi; omega⟩
    have hOwn' : p.2.1 + i < (allocateSitesList n fanout).1 := layout_owns_lt hp hOwn
    exact hOwn'.trans_le (by omega)
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      have hp' := List.snd_lt_of_mem_zipIdx hp
      have hm := hSources (n + p.2) (by omega)
      exact (layout_owns_lt hm (Or.inl rfl)).trans_le (by omega)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      have hI := List.mem_range.mp hi
      change cap - o + i < cap
      omega

def registerTables {S n o : ℕ} (x : RegisterCodeInput S n o) :
    Fin (bridgeSiteCount S) → Register (compilerRegisterWidth S n o) :=
  (tablePositions S n o).foldl (fun mem p =>
    registerWrite mem (tableActive x p) (BitVec.ofNat _ (tableSite x p)) (tableRegister _ (tableOp x p)))
    (fun _ => 0)

def normalizedRegisterTables {S n o : ℕ} (x : RegisterCodeInput S n o) :
    List (Register (compilerRegisterWidth S n o)) :=
  List.ofFn fun i : Fin (4 * bridgeSiteCount S) =>
    let table := registerTables x ⟨i.val / 4, by have := i.isLt; omega⟩
    registerBit _ (table.getLsbD (i.val % 4))

theorem normalizedRegisterTables_value {S n o : ℕ} (hS : 0 < S) (C : BoundedCircuit S n o)
    {z : NormalizedCircuit} (hNorm : normalizeCircuit (bridgeSiteCount S) C.val = some z) :
    normalizedRegisterTables (compilerRegisterInput _ (def_code C)) =
      z.tables.toList.map (registerBit (compilerRegisterWidth S n o)) := by
  let width := compilerRegisterWidth S n o
  let cap := bridgeSiteCount S
  let x : RegisterCodeInput S n o := compilerRegisterInput width (def_code C)
  let accept (p : TablePosition S n o) := if tableActive x p = 0 then none else some (tableWriteData x p)
  let step (mem : Fin cap → Register width) (p : TablePosition S n o) :=
    registerWrite mem (tableActive x p) (BitVec.ofNat width (tableSite x p)) (tableRegister width (tableOp x p))
  have hWidth : 4 ≤ width := by simp [width, compilerRegisterWidth]; omega
  have hWrites : (tablePositions S n o).filterMap accept = allTableWrites C := tableWrites_value C
  have hFit : cap < 2 ^ width := by
    have hh := compilerRouterPorts_fit (n := n) (o := o) hS
    rw [pow_succ] at hh
    exact (show cap ≤ 2 ^ bridgeDepth S * 2 by unfold cap bridgeSiteCount; omega).trans_lt hh
  have hBound (p : TablePosition S n o) (hp : p ∈ tablePositions S n o) (ha : tableActive x p ≠ 0) :
      tableSite x p < 2 ^ width := by
    have hm : tableWriteData x p ∈ allTableWrites C := by
      rw [← hWrites]
      exact List.mem_filterMap.mpr ⟨p, hp, ite_eq_right ha⟩
    exact (allTableWrites_in_bounds C _ hm).trans hFit
  have hRun (jobs : List (TablePosition S n o)) (hJobs : jobs ⊆ tablePositions S n o)
      (mem : Fin cap → Register width) (bits : List Bool) (hLen : bits.length = 4 * cap)
      (hMem : ∀ (j : Fin cap) (a : Fin 4), (mem j).getLsbD a.val = bits.getD (4 * j.val + a.val) false)
      (j : Fin cap) (a : Fin 4) :
      ((jobs.foldl step mem) j).getLsbD a.val =
        ((jobs.filterMap accept).foldl writeTableList bits).getD (4 * j.val + a.val) false := by
    induction jobs generalizing mem bits with
    | nil => exact hMem j a
    | cons p rest ih =>
      have hRest : rest ⊆ tablePositions S n o := fun u hu => hJobs (List.mem_cons_of_mem _ hu)
      rw [List.foldl_cons, List.filterMap_cons]
      by_cases ha : tableActive x p = 0
      · rw [show accept p = none from ite_eq_left ha]
        have he : step mem p = mem := by
          funext k
          change registerWrite mem (tableActive x p) _ _ k = mem k
          change tableActive x p = (0 : Register width) at ha
          rw [registerWrite, ite_eq_right (fun h => h.1 ha)]
        rw [he]
        exact ih hRest mem bits hLen hMem
      · rw [show accept p = some (tableWriteData x p) from ite_eq_right ha, List.foldl_cons]
        apply ih hRest (step mem p) (writeTableList bits (tableWriteData x p))
          ((writeTableList_length _ _).trans hLen)
        intro k b
        have hIndex : 4 * k.val + b.val < bits.length := by
          have := k.isLt
          have := b.isLt
          omega
        have hAddr := Nat.mod_eq_of_lt (hBound p (hJobs List.mem_cons_self) ha)
        rw [writeTableList_read hIndex]
        change (registerWrite mem (tableActive x p) (BitVec.ofNat width (tableSite x p))
          (tableRegister width (tableOp x p)) k).getLsbD b.val = _
        change tableActive x p ≠ (0 : Register width) at ha
        simp only [registerWrite, BitVec.toNat_ofNat, hAddr, tableWriteData]
        change (if tableActive x p ≠ (0 : Register width) ∧ tableSite x p = k.val then
          tableRegister width (tableOp x p) else mem k).getLsbD b.val =
          (if tableSite x p = k.val then (tableOp x p).elim (copyTable b) (fun g => gateTable g b)
            else bits.getD (4 * k.val + b.val) false)
        by_cases hEq : tableSite x p = k.val
        · rw [ite_eq_left (And.intro ha hEq), ite_eq_left hEq, tableRegister_bit hWidth]
        · rw [ite_eq_right (fun h => hEq h.2), ite_eq_right hEq]
          exact hMem k b
  have hWriteNorm : buildTableList cap (allTableWrites C) = z.tables.toList := by
    have h := congrArg Prod.snd (normalizeProgramCode_eq C.val (normalizedShape_space C) hNorm)
    simpa only [normalizeProgramCode, allTableWrites, allocatedSources, List.append_assoc,
      (code_validForRegisters C).2.1] using h
  have hGet (j : Fin cap) (a : Fin 4) :
      (registerTables x j).getLsbD a.val =
        (z.tables.toList).getD (4 * j.val + a.val) false := by
    rw [← hWriteNorm]
    have hInit (k : Fin cap) (b : Fin 4) :
        (0 : Register width).getLsbD b.val = (List.replicate (4 * cap) false).getD (4 * k.val + b.val) false := by
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_replicate]; have := k.isLt; have := b.isLt; omega),
        List.getElem_replicate]
      exact BitVec.getLsbD_zero
    have h := hRun (tablePositions S n o) (List.Subset.refl _) (fun _ => 0)
      (List.replicate (4 * cap) false) (List.length_replicate ..) hInit j a
    rw [hWrites] at h
    exact h
  have hLen : z.tables.toList.length = 4 * cap := by
    rw [← hWriteNorm, buildTableList, foldTableWrites_length, List.length_replicate]
  change normalizedRegisterTables x = _
  apply List.ext_getElem (by simp only [normalizedRegisterTables, List.length_ofFn, List.length_map]; exact hLen.symm)
  intro i hi hi'
  have hI : i < 4 * cap := by simpa only [normalizedRegisterTables, List.length_ofFn] using hi
  have hiZ : i < z.tables.toList.length := by simpa only [List.length_map] using hi'
  simp only [List.getElem_map, normalizedRegisterTables, List.getElem_ofFn]
  change registerBit width ((registerTables x ⟨i / 4, by omega⟩).getLsbD (i%4)) =
    registerBit width z.tables.toList[i]
  rw [hGet ⟨i/4, by omega⟩ ⟨i%4, by omega⟩]
  change registerBit width (z.tables.toList.getD (4 * (i/4) + i%4) false) = _
  rw [show 4 * (i/4) + i%4 = i by omega, List.getD_eq_getElem _ _ hiZ]

section Synthesis

variable {S n o : ℕ}
  {s : Set (RegisterFn (codeLength S n o) (compilerRegisterWidth S n o))}
  (hCode : registerCodeWires S n o ⊆ s) (hSites : registerSiteWires S n o ⊆ s)

include hCode hSites in
private theorem tableActive_synthesis (p : TablePosition S n o) :
    RegisterSynthesis s {fun x => tableActive x p} 1 := by
  rcases p with i | (i | i)
  · exact copyActive_synthesis hSites i
  · have h : (fun x => decodeRegisterCode x (.inl (i, 0))) ∈ s := hCode ⟨.inl (i, 0), rfl⟩
    exact (Synthesis.of_mem h).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 1)
  · exact RegisterSynthesis.const 1

include hSites in
private theorem tableSite_synthesis (p : TablePosition S n o) :
    RegisterSynthesis s {fun x => BitVec.ofNat _ (tableSite x p)} 1 := by
  rcases p with i | (i | i)
  · have h : (fun x => (registerSite x i.1.val).2.1) ∈ s := hSites (Or.inr (Or.inl ⟨i.1, rfl⟩))
    exact RegisterSynthesis.map h (fun w => BitVec.ofNat _ (w.toNat + i.2.val))
  · let j : Fin (n + S) := ⟨n + i.val, by have := i.isLt; omega⟩
    have h : (fun x => (registerSite x j.val).1) ∈ s := hSites (Or.inl ⟨j, rfl⟩)
    exact RegisterSynthesis.map h (fun w => BitVec.ofNat _ w.toNat)
  · exact RegisterSynthesis.const (BitVec.ofNat _ (bridgeSiteCount S - o + i.val))

include hCode in
private theorem tableRegister_synthesis (p : TablePosition S n o) :
    RegisterSynthesis s {fun x => tableRegister _ (tableOp x p)} 1 := by
  rcases p with i | (i | i)
  · exact RegisterSynthesis.const (tableRegister _ none)
  · have h : (fun x => decodeRegisterCode x (.inl (i, 1))) ∈ s := hCode ⟨.inl (i, 1), rfl⟩
    exact RegisterSynthesis.map h (fun w => tableRegister _ (some (registerOpOfNumber w.toNat)))
  · exact RegisterSynthesis.const (tableRegister _ none)

def registerTableCost (S n o : ℕ) : ℕ :=
  (tablePositions S n o).length * (3 + 4 * bridgeSiteCount S) + 4 * bridgeSiteCount S

include hCode hSites in
theorem normalizedRegisterTables_synthesis
    (hZero : (fun _ => (0 : Register (compilerRegisterWidth S n o))) ∈ s) :
    RegisterSynthesis s (listRegisterWires (normalizedRegisterTables (S := S) (n := n) (o := o)))
      (registerTableCost S n o) := by
  let width := compilerRegisterWidth S n o
  let m := codeLength S n o
  let cap := bridgeSiteCount S
  have hWidth : 0 < width := by simp [width, compilerRegisterWidth]
  let read (mem : Fin cap → Register width) (i : Fin cap) := mem i
  let step (x : RegisterCodeInput S n o) (mem : Fin cap → Register width) (p : TablePosition S n o) :=
    registerWrite mem (tableActive x p) (BitVec.ofNat width (tableSite x p)) (tableRegister width (tableOp x p))
  have hStart : RegisterSynthesis s (registerStateWires read (fun _ _ => 0)) 0 := by
    apply Synthesis.of_subset
    rintro _ ⟨i, rfl⟩
    exact hZero
  have hStep (p : TablePosition S n o) (mem : RegisterCodeInput S n o → Fin cap → Register width) :
      RegisterSynthesis (s ∪ registerStateWires read mem) (registerStateWires read (fun x => step x (mem x) p))
        (3 + 4 * cap) := by
    let act (x : RegisterCodeInput S n o) := tableActive x p
    let addr (x : RegisterCodeInput S n o) := BitVec.ofNat width (tableSite x p)
    let value (x : RegisterCodeInput S n o) := tableRegister width (tableOp x p)
    let r := s ∪ registerStateWires read mem
    let T := ({act} ∪ ({addr} ∪ {value}) : Set (RegisterFn m width))
    have hParts : RegisterSynthesis r T 3 :=
      ((tableActive_synthesis hCode hSites p).union
        ((tableSite_synthesis hSites p).union (tableRegister_synthesis hCode p))).mono
        Set.subset_union_left Set.Subset.rfl le_rfl
    have hCells (i : Fin cap) : (fun x => mem x i) ∈ r ∪ T := Or.inl (Or.inr ⟨i,rfl⟩)
    have hUpdate : RegisterSynthesis (r ∪ T) (registerStateWires read (fun x => step x (mem x) p))
        (4 * cap) := by
      simpa only [registerStateWires, read, Fintype.card_fin, Nat.mul_comm] using
        RegisterSynthesis.family (fun i x => step x (mem x) p i) 4 (s := r ∪ T) (fun i =>
          registerWrite_synthesis hWidth (fun j x => mem x j) hCells
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) i)
    exact hParts.trans hUpdate
  have hBuild : RegisterSynthesis s (registerStateWires read (fun x => registerTables x))
      ((tablePositions S n o).length * (3 + 4 * cap)) := by
    simpa only [registerTables, step, Nat.zero_add] using
      registerFoldl_synthesis read step hStart (tablePositions S n o) (3 + 4 * cap)
        (fun i _ mem => hStep i mem)
  let output (i : Fin (4 * cap)) (x : RegisterCodeInput S n o) :=
    registerBit width ((registerTables x ⟨i.val / 4, by have := i.isLt; omega⟩).getLsbD (i.val % 4))
  let U := registerStateWires read (registerTables (S := S) (n := n) (o := o))
  have hOutputs : RegisterSynthesis (s ∪ U) (Set.range output) (4 * cap) := by
    have hSelect (i : Fin (4 * cap)) : RegisterSynthesis (s ∪ U) {output i} 1 :=
      RegisterSynthesis.map (f := fun x => registerTables x ⟨i.val / 4, by have := i.isLt; omega⟩)
        (Or.inr ⟨⟨i.val / 4, by have := i.isLt; omega⟩, rfl⟩)
        (fun w => registerBit width (w.getLsbD (i.val % 4)))
    simpa only [Fintype.card_fin, Nat.mul_one] using RegisterSynthesis.family output 1 hSelect
  have hSelected : listRegisterWires (normalizedRegisterTables (S := S) (n := n) (o := o)) ⊆
      s ∪ (U ∪ Set.range output) :=
    listRegisterWires_ofFn output (fun i => Or.inr (Or.inr ⟨i, rfl⟩)) (Or.inl hZero)
  exact ((hBuild.comp hOutputs).trans (Synthesis.of_subset hSelected)).mono Set.Subset.rfl Set.Subset.rfl
    (by dsimp [registerTableCost, cap]; omega)

end Synthesis

end Obfuscation.Universal

end
