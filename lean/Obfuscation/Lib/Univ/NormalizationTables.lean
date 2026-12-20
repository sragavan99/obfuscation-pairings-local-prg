module

public import Obfuscation.Lib.Univ.NormalizationDemands
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits

def tableRead (bits : Array Bool) (site : ℕ) (address : Fin 4) : Bool :=
  bits[4 * site + address.val]?.getD false

def tableAddress (low high : Bool) : Fin 4 :=
  ⟨(if low then 1 else 0) + (if high then 2 else 0), by cases low <;> cases high <;> decide⟩

@[simp] theorem copyTable_tableAddress (low high : Bool) : copyTable (tableAddress low high) = low := by
  cases low <;> cases high <;> rfl

theorem tableWord_read (op : Option Boolean.Op) (address : Fin 4) :
    (tableWord op).getD address.val false = op.elim (copyTable address) (fun g => gateTable g address) := by
  cases op <;> fin_cases address <;> rfl

private def setTableEntry (w : TableWrite) (bits : List Bool) (a : ℕ) : List Bool :=
  bits.set (4 * w.1 + a) ((tableWord w.2).getD a false)

private theorem foldTableEntries_length (w : TableWrite) (xs : List ℕ) (bits : List Bool) :
    (xs.foldl (setTableEntry w) bits).length = bits.length := by
  induction xs generalizing bits with
  | nil => rfl
  | cons a rest ih => simp only [List.foldl_cons, ih, setTableEntry, List.length_set]

private theorem foldTableEntries_read {bits : List Bool} {w : TableWrite}
    {xs : List ℕ} {site : ℕ} {address : Fin 4}
    (hValid : 4 * site + address.val < bits.length) (hx : ∀ a ∈ xs, a < 4) :
    (xs.foldl (setTableEntry w) bits).getD (4 * site + address.val) false =
      if w.1 = site ∧ address.val ∈ xs then (tableWord w.2).getD address.val false
      else bits.getD (4 * site + address.val) false := by
  induction xs generalizing bits with
  | nil => simp
  | cons a rest ih =>
    have ha := hx a List.mem_cons_self
    have hAddr := address.isLt
    have hRest (j : ℕ) (hj : j ∈ rest) := hx j (List.mem_cons_of_mem a hj)
    rw [List.foldl_cons, ih (by simpa [setTableEntry] using hValid) hRest]
    by_cases hSite : w.1 = site
    · by_cases hA : address.val = a
      · have hw : 4 * w.1 + a < bits.length := by omega
        simp only [hSite, hA, true_and, List.mem_cons_self, ite_true]
        split
        · rfl
        · rw [setTableEntry, hSite, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
          rfl
      · have hNe : 4 * w.1 + a ≠ 4 * site + address.val := by omega
        simp only [hSite, true_and, List.mem_cons, hA, false_or]
        split
        · rfl
        · rw [setTableEntry, List.getD_eq_getElem?_getD, List.getElem?_set_ne hNe]
          rfl
    · have hNe : 4 * w.1 + a ≠ 4 * site + address.val := by omega
      simp only [hSite, false_and, ite_false]
      rw [setTableEntry, List.getD_eq_getElem?_getD, List.getElem?_set_ne hNe]
      rfl

theorem writeTableList_read {bits : List Bool} {w : TableWrite}
    {site : ℕ} {address : Fin 4} (hValid : 4 * site + address.val < bits.length) :
    (writeTableList bits w).getD (4 * site + address.val) false =
      if w.1 = site then w.2.elim (copyTable address) (fun g => gateTable g address)
      else bits.getD (4 * site + address.val) false := by
  rw [writeTableList]
  change ((List.range 4).foldl (setTableEntry w) bits).getD _ _ = _
  rw [foldTableEntries_read hValid (fun _ => List.mem_range.mp), tableWord_read]
  simp [address.isLt]

theorem foldTableWrites_length (writes : List TableWrite) (bits : List Bool) :
    (writes.foldl writeTableList bits).length = bits.length := by
  induction writes generalizing bits with
  | nil => rfl
  | cons w rest ih =>
    rw [List.foldl_cons, ih]
    exact foldTableEntries_length w (List.range 4) bits

private theorem foldTableWrites_read {writes : List TableWrite} {bits : List Bool}
    {site : ℕ} {address : Fin 4} {op : Option Boolean.Op}
    (hValid : 4 * site + address.val < bits.length)
    (hUnique : ∀ w ∈ writes, w.1 = site → w.2 = op)
    (hHas : (site, op) ∈ writes ∨
      bits.getD (4 * site + address.val) false = op.elim (copyTable address) (fun g => gateTable g address)) :
    (writes.foldl writeTableList bits).getD (4 * site + address.val) false =
      op.elim (copyTable address) (fun g => gateTable g address) := by
  induction writes generalizing bits with
  | nil => exact hHas.resolve_left List.not_mem_nil
  | cons w rest ih =>
    rw [List.foldl_cons]
    apply ih (by rwa [show (writeTableList bits w).length = bits.length from
      foldTableEntries_length w (List.range 4) bits])
      (fun u hu => hUnique u (List.mem_cons_of_mem _ hu))
    rw [writeTableList_read hValid]
    by_cases h : w.1 = site
    · rw [ite_eq_left h, hUnique w List.mem_cons_self h]
      exact Or.inr rfl
    · rw [ite_eq_right h]
      rcases hHas with hh | hh
      · rcases List.mem_cons.mp hh with he | he
        · exact False.elim (h (congrArg Prod.fst he).symm)
        · exact Or.inl he
      · exact Or.inr hh

theorem buildTableList_read {writes : List TableWrite} {cap site : ℕ} {op : Option Boolean.Op}
    (hSite : site < cap) (hHas : (site, op) ∈ writes)
    (hUnique : ∀ w ∈ writes, w.1 = site → w.2 = op) (address : Fin 4) :
    (buildTableList cap writes).getD (4 * site + address.val) false =
      op.elim (copyTable address) (fun g => gateTable g address) := by
  apply foldTableWrites_read _ hUnique (Or.inl hHas)
  simp only [List.length_replicate]
  have ha := address.isLt
  omega

def circuitFanoutList {n o : ℕ} (C : def_circuit n o) : List ℕ :=
  sourceFanoutList (n + C.code.1.length) C.code

def circuitSites {n o : ℕ} (C : def_circuit n o) : LayoutData :=
  allocateSitesList n (circuitFanoutList C)

def circuitSite {n o : ℕ} (C : def_circuit n o) (i : ℕ) : SourceSiteData :=
  siteLayout (n := n) (circuitFanoutList C) i

theorem circuitFanoutList_length {n o : ℕ} (C : def_circuit n o) :
    (circuitFanoutList C).length = n + C.size := by
  rw [circuitFanoutList, sourceFanoutList, List.length_map, List.length_range, Circuit.length_code_fst]

theorem circuitSites_read {n o : ℕ} (C : def_circuit n o) {i : ℕ} (hi : i < n + C.size) :
    (circuitSites C).2.getD i (0, 0, 0) = circuitSite C i :=
  allocateSitesList_read (by rwa [circuitFanoutList_length])

theorem circuitSite_mem {n o : ℕ} (C : def_circuit n o) {i : ℕ} (hi : i < n + C.size) :
    circuitSite C i ∈ (circuitSites C).2 := by
  rw [← circuitSites_read C hi]
  exact layout_getD_mem (by rwa [circuitFanoutList_length])

theorem circuitSites_capacity {n o : ℕ} (C : def_circuit n o) :
    (circuitSites C).1 + o ≤ circuitSize C := by
  unfold circuitSites circuitFanoutList
  rw [sourceFanoutList_eq, allocateSitesList_eq, Circuit.length_code_fst]
  exact normalizedSites_le C

theorem circuitSite_root_input {n o : ℕ} (C : def_circuit n o) {i : ℕ} (hi : i < n) :
    (circuitSite C i).1 = i := by
  simp [circuitSite, siteLayout, hi]

theorem circuitSite_root_gate {n o : ℕ} (C : def_circuit n o) {i : ℕ} (hi : i < C.size) :
    n ≤ (circuitSite C (n + i)).1 := by
  have hLen : n + i ≤ (circuitFanoutList C).length := by rw [circuitFanoutList_length]; omega
  have hN := allocationPrefix_ge (n := n) hLen
  simpa [circuitSite, siteLayout] using hN

theorem circuitSite_copy_ge {n o : ℕ} (C : def_circuit n o) {i : ℕ} (hi : i < n + C.size) :
    n ≤ (circuitSite C i).2.1 :=
  siteLayout_copy_ge_input (by rwa [circuitFanoutList_length])

theorem circuitSite_owned_lt {n o : ℕ} (C : def_circuit n o) {i p : ℕ} (hi : i < n + C.size)
    (hp : (circuitSite C i).Owns p) : p < (circuitSites C).1 :=
  layout_owns_lt (circuitSite_mem C hi) hp

private def circuitWrites {n o : ℕ} (C : def_circuit n o) (cap : ℕ) : List TableWrite :=
  copyTableWrites (circuitSites C).2 ++ gateTableWrites n (circuitSites C).2 C.code.1 ++
    outputTableWrites cap o

private theorem outputCode_length {n o : ℕ} (C : def_circuit n o) : C.code.2.length = o := by
  simp [Circuit.code]

private theorem circuitWrites_read {n o cap : ℕ} (C : def_circuit n o) (hCap : circuitSize C ≤ cap)
    {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm)
    {site : ℕ} {op : Option Boolean.Op} (hSite : site < cap)
    (hHas : (site, op) ∈ circuitWrites C cap)
    (hUnique : ∀ w ∈ circuitWrites C cap, w.1 = site → w.2 = op) (address : Fin 4) :
    tableRead norm.tables site address = op.elim (copyTable address) (fun g => gateTable g address) := by
  have h := congrArg Prod.snd (normalizeProgramCode_eq C hCap hNorm)
  have hLists : buildTableList cap (circuitWrites C cap) = norm.tables.toList := by
    change buildTableList cap (copyTableWrites (circuitSites C).2 ++ gateTableWrites n (circuitSites C).2 C.code.1 ++
      outputTableWrites cap C.code.2.length) = norm.tables.toList at h
    rwa [outputCode_length] at h
  rw [tableRead, ← Array.getElem?_toList, ← List.getD_eq_getElem?_getD, ← hLists]
  exact buildTableList_read hSite hHas hUnique address

theorem zipIdx_get_mem {α : Type} (l : List α) (i : Fin l.length) : (l[i.val], i.val) ∈ l.zipIdx := by
  have hi : i.val < l.zipIdx.length := by simp
  simpa only [List.getElem_zipIdx, Nat.zero_add] using List.getElem_mem hi

private def GateWrite {n o : ℕ} (C : def_circuit n o) (i : Fin C.size) : TableWrite :=
  let j : Fin C.code.1.length := ⟨i.val, by rw [Circuit.length_code_fst]; exact i.isLt⟩
  ((circuitSite C (n + i.val)).1, some C.code.1[j.val].1)

private theorem GateWrite_mem {n o cap : ℕ} (C : def_circuit n o) (i : Fin C.size) :
    GateWrite C i ∈ circuitWrites C cap := by
  unfold GateWrite circuitWrites
  apply List.mem_append_left
  apply List.mem_append_right
  have hi : i.val < C.code.1.length := by rw [Circuit.length_code_fst]; exact i.isLt
  have hg := zipIdx_get_mem C.code.1 ⟨i.val, hi⟩
  have h := List.mem_map_of_mem (f := fun g : (Boolean.Op × List ℕ) × ℕ =>
    (((circuitSites C).2.getD (n + g.2) (0, 0, 0)).1, some g.1.1)) hg
  rw [circuitSites_read C (show n + i.val < n + C.size by omega)] at h
  exact h

private theorem CopyWrite_mem {n o cap : ℕ} (C : def_circuit n o) {i j : ℕ} (hi : i < n + C.size)
    (hj : j < (circuitSite C i).2.2) :
    ((circuitSite C i).2.1 + j, none) ∈ circuitWrites C cap := by
  unfold circuitWrites
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨_, circuitSite_mem C hi, List.mem_map_of_mem (List.mem_range.mpr hj)⟩

private theorem OutputWrite_mem {n o cap : ℕ} (C : def_circuit n o) (j : Fin o) :
    (cap - o + j.val, none) ∈ circuitWrites C cap := by
  unfold circuitWrites
  apply List.mem_append_right
  exact List.mem_map_of_mem (List.mem_range.mpr j.isLt)

private theorem circuitWrites_cases {n o cap : ℕ} (C : def_circuit n o) {w : TableWrite}
    (hw : w ∈ circuitWrites C cap) :
    (∃ i < n + C.size, ∃ j < (circuitSite C i).2.2, w = ((circuitSite C i).2.1 + j, none)) ∨
      (∃ i : Fin C.size, w = GateWrite C i) ∨
      (∃ j : Fin o, w = (cap - o + j.val, none)) := by
  unfold circuitWrites at hw
  rcases List.mem_append.mp hw with hw | hw
  · rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨i, hi, rfl⟩ := layout_mem hs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      exact .inl ⟨i, circuitFanoutList_length C ▸ hi, j, List.mem_range.mp hj, rfl⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
      obtain ⟨i, rfl⟩ := zipIdx_mem hg
      have hi : i.val < C.size := Circuit.length_code_fst C ▸ i.isLt
      have hRead := circuitSites_read C (show n + i.val < n + C.size by omega)
      refine .inr (.inl ⟨⟨i.val, hi⟩, ?_⟩)
      change ((circuitSites C).2.getD (n + i.val) (0, 0, 0) |>.1, some C.code.1[i.val].1) =
        GateWrite C ⟨i.val, hi⟩
      rw [hRead]
      rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    exact .inr (.inr ⟨⟨j, List.mem_range.mp hj⟩, rfl⟩)

private theorem circuitSite_owners_inj {n o : ℕ} (C : def_circuit n o) {i j p : ℕ}
    (hi : i < n + C.size) (hj : j < n + C.size)
    (hI : (circuitSite C i).Owns p) (hJ : (circuitSite C j).Owns p) : i = j :=
  siteLayout_owner_inj (by rwa [circuitFanoutList_length]) (by rwa [circuitFanoutList_length]) hI hJ

private theorem GateWrite_no_copy {n o : ℕ} (C : def_circuit n o) (i : Fin C.size)
    {s j : ℕ} (hs : s < n + C.size) (hj : j < (circuitSite C s).2.2) :
    (GateWrite C i).1 ≠ (circuitSite C s).2.1 + j := by
  intro h
  change (circuitSite C (n + i.val)).1 = (circuitSite C s).2.1 + j at h
  have hi : n + i.val < n + C.size := by omega
  have ho : (circuitSite C s).Owns ((circuitSite C s).2.1 + j) := .inr ⟨by omega, by omega⟩
  have he := circuitSite_owners_inj C hi hs (Or.inl h.symm) ho
  rw [← he] at h
  have hr := siteLayout_root_lt_copy (n := n) (fanout := circuitFanoutList C) (i := n + i.val)
    (by rwa [circuitFanoutList_length])
  change (circuitSite C (n + i.val)).1 < (circuitSite C (n + i.val)).2.1 at hr
  omega

private theorem GateWrite_no_output {n o cap : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ cap) (i : Fin C.size) (j : Fin o) :
    (GateWrite C i).1 ≠ cap - o + j.val := by
  have hi : n + i.val < n + C.size := by omega
  have hLt := circuitSite_owned_lt C hi (.inl rfl)
  change (GateWrite C i).1 < (circuitSites C).1 at hLt
  have hUsed := (circuitSites_capacity C).trans hCap
  omega

private theorem circuitWrites_agree {n o cap : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ cap) {a b : TableWrite}
    (ha : a ∈ circuitWrites C cap) (hb : b ∈ circuitWrites C cap) (he : a.1 = b.1) : a.2 = b.2 := by
  rcases circuitWrites_cases C ha with ⟨i, hi, j, hj, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
  rcases circuitWrites_cases C hb with ⟨s, hs, r, hr, rfl⟩ | ⟨s, rfl⟩ | ⟨r, rfl⟩
  · rfl
  · exact False.elim (GateWrite_no_copy C s hi hj he.symm)
  · rfl
  · exact False.elim (GateWrite_no_copy C i hs hr he)
  · have hi : n + i.val < n + C.size := by omega
    have hs : n + s.val < n + C.size := by omega
    have heI := circuitSite_owners_inj C hi hs (.inl rfl) (.inl he)
    have hI : i = s := Fin.ext (Nat.add_left_cancel heI)
    subst s
    rfl
  · exact False.elim (GateWrite_no_output C hCap i r he)
  · rfl
  · exact False.elim (GateWrite_no_output C hCap s j he.symm)
  · rfl

theorem normalizeCircuit_copyTable {n o cap : ℕ} (C : def_circuit n o) (hCap : circuitSize C ≤ cap)
    {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm)
    {i j : ℕ} (hi : i < n + C.size) (hj : j < (circuitSite C i).2.2) (a : Fin 4) :
    tableRead norm.tables ((circuitSite C i).2.1 + j) a = copyTable a := by
  have hMem := CopyWrite_mem (cap := cap) C hi hj
  have hp : (circuitSite C i).Owns ((circuitSite C i).2.1 + j) := .inr ⟨by omega, by omega⟩
  have hUpper := circuitSite_owned_lt C hi hp
  have hUsed := (circuitSites_capacity C).trans hCap
  exact circuitWrites_read C hCap hNorm (by omega) hMem
    (fun w hw he => circuitWrites_agree C hCap hw hMem he) a

theorem normalizeCircuit_gateTable {n o cap : ℕ} (C : def_circuit n o) (hCap : circuitSize C ≤ cap)
    {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm)
    (i : Fin C.size) (a : Fin 4) :
    tableRead norm.tables (circuitSite C (n + i.val)).1 a =
      gateTable (C.code.1[i.val]'(by rw [Circuit.length_code_fst]; exact i.isLt)).1 a := by
  have hMem := GateWrite_mem (cap := cap) C i
  have hUpper := circuitSite_owned_lt C (i := n + i.val) (by omega) (.inl rfl)
  change (GateWrite C i).1 < (circuitSites C).1 at hUpper
  have hUsed := (circuitSites_capacity C).trans hCap
  exact circuitWrites_read C hCap hNorm (by omega : (GateWrite C i).1 < cap) hMem
    (fun w hw he => circuitWrites_agree C hCap hw hMem he) a

theorem normalizeCircuit_outputTable {n o cap : ℕ} (C : def_circuit n o) (hCap : circuitSize C ≤ cap)
    {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm) (j : Fin o) (a : Fin 4) :
    tableRead norm.tables (cap - o + j.val) a = copyTable a := by
  have hMem := OutputWrite_mem (cap := cap) C j
  have hUsed := (circuitSites_capacity C).trans hCap
  have hj := j.isLt
  exact circuitWrites_read C hCap hNorm (by omega) hMem
    (fun w hw he => circuitWrites_agree C hCap hw hMem he) a

end Obfuscation.Universal

end
