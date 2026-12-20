module

public import Obfuscation.Lib.Univ.RegisterList
import Mathlib.Data.List.GetD

@[expose] public noncomputable section

namespace Obfuscation.Universal

open Cslib.Circuits

abbrev RegisterPermTable (order width : ℕ) := (Fin (2 ^ order) → Register width) × (Fin (2 ^ order) → Register width)

namespace RegisterPermTable

variable {n order count width : ℕ}

def readField (table : RegisterPermTable order width) : Fin (2 ^ order) ⊕ Fin (2 ^ order) → Register width
  | .inl i => table.1 i
  | .inr i => table.2 i

def ofTable (table : PermTable) : RegisterPermTable order width :=
  (fun j => BitVec.ofNat width (table.1.getD j.val 0), fun j => BitVec.ofNat width (table.2.getD j.val 0))

def identity (order width : ℕ) : RegisterPermTable order width :=
  (fun j => BitVec.ofNat width j.val, fun j => BitVec.ofNat width j.val)

private theorem identity_eq : identity order width =
    ofTable (List.range (2 ^ order), List.range (2 ^ order)) := by
  have hj (j : Fin (2 ^ order)) : j.val < (List.range (2 ^ order)).length := by
    simp [j.isLt]
  apply Prod.ext <;> funext j <;>
    simp only [identity, ofTable, List.getD_eq_getElem _ _ (hj j), List.getElem_range]

/-- Serialize the logical ports before placing the edge in the two permutation tables. -/
def setPair (table : RegisterPermTable order width) (enable target source : Register width) :
    RegisterPermTable order width :=
  let dest := BitVec.ofNat width (reversePort order target.toNat)
  let src := BitVec.ofNat width (reversePort order source.toNat)
  (registerWrite table.1 enable dest src, registerWrite table.2 enable src dest)

private theorem setPair_disabled (table : RegisterPermTable order width) (t s : Register width) :
    table.setPair 0 t s = table := by
  apply Prod.ext <;> funext j <;>
    simp only [setPair, registerWrite, ne_eq, not_true_eq_false, false_and, ite_false]

private theorem setPair_on {table : PermTable} (hI : table.1.length = 2 ^ order)
    (hS : table.2.length = 2 ^ order) (hFit : 2 ^ order < 2 ^ width)
    {t s : Register width} {enable : Register width} (hEnable : enable ≠ 0) :
    (ofTable table : RegisterPermTable order width).setPair enable t s =
      ofTable (setPermTable (2 ^ order, order) table (t.toNat, s.toNat)) := by
  have addr (p : Register width) : (BitVec.ofNat width (reversePort order p.toNat)).toNat =
      reversePort order p.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((reversePort_lt ..).trans hFit)]
  have update (l : List ℕ) (hl : l.length = 2 ^ order) (a b : ℕ) (j : Fin (2 ^ order)) :
      (if a = j.val then BitVec.ofNat width b else BitVec.ofNat width (l.getD j.val 0)) =
        BitVec.ofNat width ((l.set a b).getD j.val 0) := by
    have hj : j.val < l.length := hl.symm ▸ j.isLt
    have hj' : j.val < (l.set a b).length := by rwa [List.length_set]
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj', List.getElem_set]
    by_cases h : a = j.val <;> simp [h]
  apply Prod.ext <;> funext j <;>
    simp only [setPair, setPermTable, ofTable, registerWrite, reversePortWithin_eq, addr,
      show (enable ≠ 0) = True from propext (iff_true_intro hEnable), true_and]
  · exact update table.1 hI _ _ j
  · exact update table.2 hS _ _ j

private theorem foldSetPerm_length (items : List DemandData) (table : PermTable) :
    let next := items.foldl (setPermTable (2 ^ order, order)) table
    next.1.length = table.1.length ∧ next.2.length = table.2.length := by
  induction items generalizing table with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    rw [List.foldl_cons]
    obtain ⟨h₁, h₂⟩ := ih (setPermTable (2 ^ order, order) table p)
    simpa only [setPermTable, List.length_set] using And.intro h₁ h₂

/-- Keep unused logical ports in increasing order, using stable packing of a flag array. -/
def unused (data : RegisterRouteData order count width) (port : Fin count → Register width) :
    PackedRegisterList (2 ^ order) width :=
  PackedRegisterList.pack
    (fun j => registerBit width (!(List.finRange count).any fun r =>
      data.active r != 0 && (port r).toNat == j.val))
    (fun j : Fin (2 ^ order) => BitVec.ofNat width j.val)

private theorem unused_eq (data : RegisterRouteData order count width)
    (hFit : 2 ^ order < 2 ^ width) (hWidth : 0 < width) (side : Bool) :
    unused data (if side then data.target else data.source) =
      PackedRegisterList.ofList ((unassigned (2 ^ order)
        (data.demands.map (fun p => if side then p.2 else p.1))).map (BitVec.ofNat width)) := by
  rw [unused, PackedRegisterList.pack_of_filter (le_rfl : 2 ^ order ≤ 2 ^ order) hFit]
  congr 1
  have hAny (p : ℕ) :
      ((List.finRange count).any fun r => data.active r != 0 &&
        (((if side then data.target else data.source) r).toNat == p)) =
        ((data.demands.map (fun w => if side then w.2 else w.1)).any (· == p)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
      List.mem_map, RegisterRouteData.demands, List.mem_filterMap]
    constructor
    · rintro ⟨r, hr, hPort⟩
      refine ⟨p, ⟨_, ⟨r, ite_eq_right hr⟩, ?_⟩, rfl⟩
      cases side <;> exact hPort
    · rintro ⟨_, ⟨_, ⟨r, hr⟩, rfl⟩, hPort⟩
      split at hr
      · contradiction
      · obtain ⟨rfl⟩ := hr
        refine ⟨r, by assumption, ?_⟩
        cases side <;> exact hPort
  unfold unassigned
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.filter_map, List.map_map, Function.comp_def, hAny]
  generalize List.finRange (2 ^ order) = slots
  induction slots with
  | nil => rfl
  | cons j rest ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases h : !((data.demands.map fun w => if side then w.2 else w.1).any (· == j.val))
    · simpa only [show registerBit width false = 0 from rfl, ite_true, Bool.false_eq_true, ite_false] using ih
    · have hn : registerBit width true ≠ 0 := (registerBit_nonzero hWidth true).2 rfl
      simp only [ite_eq_right hn, ite_true, List.map_cons, ih]

/-- Complete the fixed root permutation by scattering assigned edges first, and then
scattering the pairs of unused ports from the two packed lists. -/
def complete (data : RegisterRouteData order count width) : RegisterRouteData order count width :=
  let assigned := (List.finRange count).foldl (fun t j =>
    t.setPair (data.active j) (data.target j) (data.source j)) (identity order width)
  let freeT := unused data data.target
  let freeS := unused data data.source
  let table := (List.finRange (2 ^ order)).foldl (fun t j =>
    t.setPair (registerBit width (decide (j.val < freeT.count.toNat ∧ j.val < freeS.count.toNat)))
      (freeT.cells j) (freeS.cells j)) assigned
  { data with image := table.1, inverse := table.2 }

private theorem scatter_assigned (data : RegisterRouteData order count width)
    (hFit : 2 ^ order < 2 ^ width) (items : List (Fin count)) (table : PermTable)
    (hI : table.1.length = 2 ^ order) (hS : table.2.length = 2 ^ order) :
    items.foldl (fun t j => t.setPair (data.active j) (data.target j) (data.source j))
      (ofTable table : RegisterPermTable order width) =
      ofTable ((items.filterMap (fun i => if data.active i = 0 then none
        else some ((data.target i).toNat, (data.source i).toNat))).foldl
          (setPermTable (2 ^ order, order)) table) := by
  induction items generalizing table with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons, List.filterMap_cons]
    by_cases h : data.active j = 0
    · rw [ite_eq_left h, h, setPair_disabled]
      exact ih table hI hS
    · rw [ite_eq_right h, List.foldl_cons, setPair_on hI hS hFit h]
      exact ih _ (by simpa only [setPermTable, List.length_set] using hI)
        (by simpa only [setPermTable, List.length_set] using hS)

private theorem scatter_zipped (hFit : 2 ^ order < 2 ^ width) (hWidth : 0 < width)
    (freeT freeS : List ℕ) (hTLen : freeT.length ≤ 2 ^ order) (hSLen : freeS.length ≤ 2 ^ order)
    (hTVal : ∀ v ∈ freeT, v < 2 ^ width) (hSVal : ∀ v ∈ freeS, v < 2 ^ width)
    (items : List (Fin (2 ^ order))) (table : PermTable)
    (hI : table.1.length = 2 ^ order) (hS : table.2.length = 2 ^ order) :
    let t := (PackedRegisterList.ofList (freeT.map (BitVec.ofNat width)) : PackedRegisterList (2 ^ order) width)
    let s := (PackedRegisterList.ofList (freeS.map (BitVec.ofNat width)) : PackedRegisterList (2 ^ order) width)
    items.foldl (fun tab j => tab.setPair
      (registerBit width (decide (j.val < t.count.toNat ∧ j.val < s.count.toNat))) (t.cells j) (s.cells j))
      (ofTable table : RegisterPermTable order width) =
      ofTable ((items.filterMap (fun j => (freeT.zip freeS)[j.val]?)).foldl
        (setPermTable (2 ^ order, order)) table) := by
  have hCount (l : List ℕ) (hl : l.length ≤ 2 ^ order) :
      (BitVec.ofNat width (l.map (BitVec.ofNat width)).length).toNat = l.length := by
    rw [List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl.trans_lt hFit)]
  have hRead (l : List ℕ) (hl : ∀ v ∈ l, v < 2 ^ width) {j : ℕ} (hj : j < l.length) :
      ((l.map (BitVec.ofNat width)).getD j 0).toNat = l[j] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hl _ (List.getElem_mem hj))]
  simp only [PackedRegisterList.ofList, hCount _ hTLen, hCount _ hSLen]
  induction items generalizing table with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons, List.filterMap_cons]
    by_cases hj : j.val < freeT.length ∧ j.val < freeS.length
    · have hZip : (freeT.zip freeS)[j.val]? = some (freeT[j.val]'hj.1, freeS[j.val]'hj.2) := by
        rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem_zip]
      have hOn : registerBit width (decide (j.val < freeT.length ∧ j.val < freeS.length)) ≠ 0 :=
        (registerBit_nonzero hWidth _).2 (decide_eq_true hj)
      rw [hZip, List.foldl_cons, setPair_on hI hS hFit hOn, hRead _ hTVal hj.1, hRead _ hSVal hj.2]
      exact ih _ (by simpa only [setPermTable, List.length_set] using hI)
        (by simpa only [setPermTable, List.length_set] using hS)
    · have hZip : (freeT.zip freeS)[j.val]? = none :=
        List.getElem?_eq_none (by simp only [List.length_zip]; omega)
      rw [hZip, decide_eq_false hj]
      change _ = _
      rw [show registerBit width false = 0 from rfl, setPair_disabled]
      exact ih table hI hS

private theorem filter_zip (a b : List ℕ) {cap : ℕ} (h : a.length ≤ cap) :
    ((List.finRange cap).filterMap fun j => (a.zip b)[j.val]?) = a.zip b := by
  have hBounds : (a.zip b).length ≤ cap := by
    rw [List.length_zip]
    exact (min_le_left a.length b.length).trans h
  generalize a.zip b = zip at *
  have hList (n : ℕ) : ((List.finRange n).filterMap fun j => zip[j.val]?) = zip.take n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
      simp only [Function.comp_apply, Fin.val_castSucc]
      rw [ih, List.filterMap_cons, List.take_add_one]
      simp only [Fin.val_last, List.filterMap_nil]
      cases zip[n]? <;> rfl
  rw [hList, List.take_of_length_le hBounds]

theorem complete_value (data : RegisterRouteData order count width) (hFit : 2 ^ order < 2 ^ width)
    (hWidth : 0 < width) :
    (data |> complete).image = (ofTable (completeTable (2 ^ order, order) data.demands)).1 ∧
    (data |> complete).inverse = (ofTable (completeTable (2 ^ order, order) data.demands)).2 := by
  let freeT := unassigned (2 ^ order) (data.demands.map Prod.snd)
  let freeS := unassigned (2 ^ order) (data.demands.map Prod.fst)
  have hT : unused data data.target = PackedRegisterList.ofList (freeT.map (BitVec.ofNat width)) :=
    unused_eq data hFit hWidth true
  have hS : unused data data.source = PackedRegisterList.ofList (freeS.map (BitVec.ofNat width)) :=
    unused_eq data hFit hWidth false
  have hFreeLen (l : List ℕ) : (unassigned (2 ^ order) l).length ≤ 2 ^ order := by
    unfold unassigned
    simpa using List.length_filter_le _ (List.range (2 ^ order))
  have hFreeVal (l : List ℕ) (j : ℕ) (hj : j ∈ unassigned (2 ^ order) l) : j < 2 ^ width :=
    (List.mem_range.mp (List.mem_filter.mp hj).1).trans hFit
  have hAssigned : ((List.finRange count).filterMap fun i => if data.active i = 0 then none
      else some ((data.target i).toNat, (data.source i).toNat)) = data.demands.map Prod.swap := by
    unfold RegisterRouteData.demands
    simp only [List.map_filterMap]
    congr 1
    funext i
    split <;> simp [*]
  unfold complete
  rw [identity_eq, scatter_assigned data hFit _ _ (by simp) (by simp), hAssigned, hT, hS]
  have hLen := foldSetPerm_length (order := order) (data.demands.map Prod.swap)
    (List.range (2 ^ order), List.range (2 ^ order))
  simp only [List.length_range] at hLen
  dsimp only
  rw [scatter_zipped hFit hWidth freeT freeS (hFreeLen _) (hFreeLen _) (hFreeVal _) (hFreeVal _)
    _ _ hLen.1 hLen.2, filter_zip freeT freeS (hFreeLen _)]
  unfold completeTable completePairs
  rw [List.foldl_append]
  exact ⟨rfl, rfl⟩

section Synthesis

variable {s : Set (RegisterFn n width)}

private theorem setPair_synthesis (hWidth : 0 < width)
    (table : (Fin n → Register width) → RegisterPermTable order width)
    (hTable : registerStateWires readField table ⊆ s)
    {enable target source : RegisterFn n width}
    (hEnable : enable ∈ s) (hT : target ∈ s) (hS : source ∈ s) :
    RegisterSynthesis s (registerStateWires readField
      (fun x => (table x).setPair (enable x) (target x) (source x))) (2 + 8 * 2 ^ order) := by
  let f (w : Register width) := BitVec.ofNat width (reversePort order w.toNat)
  have hTranslated := (RegisterSynthesis.map hT f).union (RegisterSynthesis.map hS f)
  let T := ({fun x => f (target x)} ∪ {fun x => f (source x)} : Set (RegisterFn n width))
  have hWrite := RegisterSynthesis.family
    (fun i x => ((table x).setPair (enable x) (target x) (source x)).readField i) 4
    (s := s ∪ T) fun i => by
      rcases i with i | i
      · exact registerWrite_synthesis hWidth (fun j x => (table x).1 j)
          (fun j => Or.inl (hTable ⟨.inl j, rfl⟩)) (Or.inl hEnable)
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) i
      · exact registerWrite_synthesis hWidth (fun j x => (table x).2 j)
          (fun j => Or.inl (hTable ⟨.inr j, rfl⟩)) (Or.inl hEnable)
          (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) i
  refine (hTranslated.trans hWrite).mono Set.Subset.rfl Set.Subset.rfl ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem unused_synthesis (hWidth : 0 < width) (hZero : (fun _ => (0 : Register width)) ∈ s)
    (data : (Fin n → Register width) → RegisterRouteData order count width)
    (port : Fin count → RegisterFn n width)
    (hActive : ∀ i, (fun x => (data x).active i) ∈ s) (hPort : ∀ i, port i ∈ s) :
    RegisterSynthesis s (registerStateWires PackedRegisterList.readField
      (fun x => unused (data x) (fun i => port i x))) (2 ^ order * (2 * count + 3 + 4 * 2 ^ order)) := by
  let test (j : Fin (2 ^ order)) (r : Fin count) (x : Fin n → Register width) :=
    (data x).active r != 0 && (port r x).toNat == j.val
  let any (j : Fin (2 ^ order)) (x : Fin n → Register width) :=
    registerBit width ((List.finRange count).any fun r => test j r x)
  let flag (j : Fin (2 ^ order)) (x : Fin n → Register width) :=
    registerBit width (!(List.finRange count).any fun r => test j r x)
  have hFlag (j : Fin (2 ^ order)) : RegisterSynthesis s {flag j} (2 * count + 1) := by
    have hAny : RegisterSynthesis s {any j} (2 * count) := by
      simpa only [any, List.length_finRange, Nat.mul_comm] using
        registerAny_synthesis hWidth hZero (List.finRange count) (test j) 1
          (fun r _ => RegisterSynthesis.map₂ (hActive r) (hPort r)
            (fun active p => registerBit width (active != 0 && p.toNat == j.val)))
    have hNeg := RegisterSynthesis.map (s := s ∪ {any j}) (f := any j) (Or.inr rfl)
      (fun v => registerBit width (v == 0))
    refine (hAny.trans hNeg).mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
    have hEq : flag j = fun x => registerBit width (any j x == 0) := by
      funext x
      unfold any flag
      cases h : (List.finRange count).any (fun r => test j r x) <;> simp [registerBit, hWidth.ne']
    exact hEq ▸ Set.mem_singleton _
  let value (j : Fin (2 ^ order)) (_ : Fin n → Register width) := BitVec.ofNat width j.val
  have hFlags := RegisterSynthesis.family flag (2 * count + 1) hFlag
  have hValues := RegisterSynthesis.family value 1 (fun j => RegisterSynthesis.const (BitVec.ofNat width j.val))
    (s := s)
  have hPack := PackedRegisterList.pack_synthesis (s := s ∪ (Set.range flag ∪ Set.range value))
    (cap := 2 ^ order) hWidth flag value (fun j => Or.inr (Or.inl ⟨j, rfl⟩))
    (fun j => Or.inr (Or.inr ⟨j, rfl⟩)) (Or.inl hZero)
  refine ((hFlags.union hValues).trans hPack).mono Set.Subset.rfl Set.Subset.rfl ?_
  simp only [Fintype.card_fin, Nat.mul_one, Nat.mul_add]
  omega

/-- Word gates used to complete a permutation table with the same fill order as the
frozen router. -/
def completionCost (ports count : ℕ) : ℕ :=
  ports + count * (2 + 8 * ports) + 2 * (ports * (2 * count + 3 + 4 * ports)) +
    ports * (3 + 8 * ports)

theorem complete_synthesis (hWidth : 0 < width) (hZero : (fun _ => (0 : Register width)) ∈ s)
    (data : (Fin n → Register width) → RegisterRouteData order count width)
    (hData : routerFields data ⊆ s) :
    RegisterSynthesis s (routerFields (fun x => complete (data x))) (completionCost (2 ^ order) count) := by
  let hSrc (i : Fin count) : (fun x => (data x).source i) ∈ s := hData ⟨.inr (.inl i), rfl⟩
  let hDst (i : Fin count) : (fun x => (data x).target i) ∈ s := hData ⟨.inr (.inr (.inl i)), rfl⟩
  let hAct (i : Fin count) : (fun x => (data x).active i) ∈ s := hData ⟨.inr (.inr (.inr i)), rfl⟩
  let value (j : Fin (2 ^ order)) (_ : Fin n → Register width) := BitVec.ofNat width j.val
  have hIdentity : RegisterSynthesis s (registerStateWires readField (fun _ => identity order width))
      (2 ^ order) := by
    have hs := RegisterSynthesis.family value 1 (fun j => RegisterSynthesis.const (BitVec.ofNat width j.val))
      (s := s)
    refine hs.mono Set.Subset.rfl ?_ (by simp)
    rintro _ ⟨j | j, rfl⟩ <;> exact ⟨j, rfl⟩
  let assigned (x : Fin n → Register width) := (List.finRange count).foldl (fun t j =>
    t.setPair ((data x).active j) ((data x).target j) ((data x).source j)) (identity order width)
  have hAssigned : RegisterSynthesis s (registerStateWires readField assigned)
      (2 ^ order + count * (2 + 8 * 2 ^ order)) := by
    simpa only [assigned, List.length_finRange] using
      registerFoldl_synthesis readField (fun x t (j : Fin count) =>
        t.setPair ((data x).active j) ((data x).target j) ((data x).source j)) hIdentity
        (List.finRange count) (2 + 8 * 2 ^ order) (fun j _ t =>
          setPair_synthesis hWidth t Set.subset_union_right
            (Or.inl (hAct j)) (Or.inl (hDst j)) (Or.inl (hSrc j)))
  let freeT (x : Fin n → Register width) := unused (data x) (data x).target
  let freeS (x : Fin n → Register width) := unused (data x) (data x).source
  let Free := registerStateWires PackedRegisterList.readField freeT ∪
    registerStateWires PackedRegisterList.readField freeS
  have hFree : RegisterSynthesis s Free (2 * (2 ^ order * (2 * count + 3 + 4 * 2 ^ order))) := by
    exact ((unused_synthesis hWidth hZero data _ hAct hDst).union
      (unused_synthesis hWidth hZero data _ hAct hSrc)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  let flag (j : Fin (2 ^ order)) (x : Fin n → Register width) :=
    registerBit width (decide (j.val < (freeT x).count.toNat ∧ j.val < (freeS x).count.toNat))
  let scatter (x : Fin n → Register width) (t : RegisterPermTable order width) (j : Fin (2 ^ order)) :=
    t.setPair (flag j x) ((freeT x).cells j) ((freeS x).cells j)
  have hTable : RegisterSynthesis (s ∪ Free) (registerStateWires readField
      (fun x => (List.finRange (2 ^ order)).foldl (scatter x) (assigned x)))
      (2 ^ order + count * (2 + 8 * 2 ^ order) + 2 ^ order * (3 + 8 * 2 ^ order)) := by
    have hRun := registerFoldl_synthesis readField scatter
      (hAssigned.mono (Set.subset_union_left : s ⊆ s ∪ Free) Set.Subset.rfl le_rfl)
      (List.finRange (2 ^ order)) (3 + 8 * 2 ^ order) (fun j _ t => by
        let A := (s ∪ Free) ∪ registerStateWires readField t
        have hFlag : RegisterSynthesis A {flag j} 1 :=
          RegisterSynthesis.map₂ (f := fun x => (freeT x).count) (g := fun x => (freeS x).count)
            (Or.inl (Or.inr (Or.inl ⟨.inl (), rfl⟩))) (Or.inl (Or.inr (Or.inr ⟨.inl (), rfl⟩)))
            (fun a b => registerBit width (decide (j.val < a.toNat ∧ j.val < b.toNat)))
        have hPair := setPair_synthesis (s := A ∪ {flag j}) hWidth t
          (fun _ h => Or.inl (Or.inr h)) (Or.inr rfl)
          (Or.inl (Or.inl (Or.inr (Or.inl ⟨.inr j, rfl⟩))))
          (Or.inl (Or.inl (Or.inr (Or.inr ⟨.inr j, rfl⟩))))
        exact (hFlag.trans hPair).mono Set.Subset.rfl Set.Subset.rfl (by omega))
    simpa only [List.length_finRange] using hRun
  refine ((hFree.comp hTable).union (Synthesis.of_subset hData)).mono Set.Subset.rfl ?_
    (by unfold completionCost; omega)
  rintro _ ⟨(j | j) | (j | j | j), rfl⟩
  · exact Or.inl (Or.inr ⟨.inl j, rfl⟩)
  · exact Or.inl (Or.inr ⟨.inr j, rfl⟩)
  · exact Or.inr ⟨.inr (.inl j), rfl⟩
  · exact Or.inr ⟨.inr (.inr (.inl j)), rfl⟩
  · exact Or.inr ⟨.inr (.inr (.inr j)), rfl⟩

end Synthesis

end RegisterPermTable

end Obfuscation.Universal

end
