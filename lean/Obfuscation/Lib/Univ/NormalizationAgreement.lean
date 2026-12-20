module

public import Obfuscation.Lib.Univ.NormalizationTime
import Mathlib.Data.List.Induction
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits

private theorem sites_getD (sources : Array SourceSites) {i : ℕ} (hi : i < sources.size) :
    (sources.toList.map SourceSites.asData).getD i (0, 0, 0) = sources[i].asData := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, Array.getElem_toList]

theorem assignDemandSlots_snoc (sources : List SourceSiteData) (requests : List DemandData)
    (r : DemandData) :
    assignDemandSlots sources (requests ++ [r]) =
      assignDemandSlots sources requests ++
        [(sourceSlotData (sources.getD r.1 (0, 0, 0)) (countUses (requests.map Prod.fst) r.1), r.2)] := by
  unfold assignDemandSlots
  simp only [List.zipIdx_append, Nat.zero_add, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro p hp
    have hi : p.2 ≤ requests.length := (List.snd_lt_of_mem_zipIdx hp).le
    rw [List.take_append_of_le_length hi]
  · simp [List.zipIdx_cons]

private theorem demandFold_matches (sources : Array SourceSites) (copies : Array WireDemand)
    (requests : List DemandData) {result : DemandAssignment}
    (h : requests.foldlM (fun a r => a.add sources r.1 r.2)
      ⟨Array.replicate sources.size 0, copies⟩ = some result) :
    result.usedSlots.size = sources.size ∧
      (∀ i < sources.size, result.usedSlots[i]? = some ((requests.map Prod.fst).count i)) ∧
      result.wires.toList.map WireDemand.asData = copies.toList.map WireDemand.asData ++
        assignDemandSlots (sources.toList.map SourceSites.asData) requests := by
  induction requests using List.reverseRecOn generalizing result with
  | nil =>
    cases h
    exact ⟨by simp, fun i hi => by simp [hi], by simp [assignDemandSlots]⟩
  | append_singleton earlier r ih =>
    rw [List.foldlM_append] at h
    cases hEarlier : earlier.foldlM (fun (a : DemandAssignment) r => a.add sources r.1 r.2)
        ⟨Array.replicate sources.size 0, copies⟩ with
    | none => simp [hEarlier] at h
    | some mid =>
      have hAdd : mid.add sources r.1 r.2 = some result := by simpa [hEarlier] using h
      obtain ⟨hSize, hCounts, hWires⟩ := ih hEarlier
      have hSrc : r.1 < sources.size := by
        by_contra hn
        simp [DemandAssignment.add, Array.getElem?_eq_none (Nat.le_of_not_gt hn)] at hAdd
      have hFound := Array.getElem?_eq_getElem hSrc
      have hUsed := hCounts r.1 hSrc
      let ordinal := (earlier.map Prod.fst).count r.1
      let demand : WireDemand := ⟨sources[r.1].slotForDemand ordinal, r.2⟩
      have hResult : result = ⟨mid.usedSlots.setIfInBounds r.1 (ordinal + 1),
          mid.wires.push demand⟩ := by
        unfold DemandAssignment.add at hAdd
        rw [hFound, hUsed] at hAdd
        exact (Option.some.inj hAdd).symm
      subst result
      refine ⟨by simp [hSize], ?_, ?_⟩
      · intro i hi
        by_cases he : i = r.1
        · subst i
          rw [Array.getElem?_setIfInBounds_self_of_lt (by rwa [hSize]), List.map_append,
            List.count_append]
          simp [ordinal]
        · rw [Array.getElem?_setIfInBounds_ne (Ne.symm he), hCounts i hi, List.map_append, List.count_append]
          simp [Ne.symm he]
      · rw [assignDemandSlots_snoc, sites_getD sources hSrc, sourceSlotData_eq]
        simp only [Array.toList_push, List.map_append, hWires, List.map_singleton, List.append_assoc]
        rfl

private theorem foldlM_congr_mem {α β : Type} (xs : List α) (init : β)
    (f g : β → α → Option β) (h : ∀ b, ∀ a ∈ xs, f b a = g b a) :
    xs.foldlM f init = xs.foldlM g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldlM_cons, h init a List.mem_cons_self]
    congr 1
    funext b
    exact ih b (fun b a ha => h b a (List.mem_cons_of_mem _ ha))

private theorem foldlM_list_flatMap {α β γ : Type} (xs : List α) (f : α → List β)
    (step : γ → β → Option γ) (start : γ) :
    (xs.flatMap f).foldlM step start =
      xs.foldlM (fun v x => (f x).foldlM step v) start := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.foldlM_append, List.foldlM_cons, ih]

private theorem gateRequestFold_eq (n : ℕ) (sources : Array SourceSites)
    (gates : List (Boolean.Op × List ℕ)) (hSources : n + gates.length ≤ sources.size)
    (state : DemandAssignment) :
    gates.toArray.zipIdx.foldlM (init := state) (fun a (gate, i) => do
      let site ← sources[n + i]?
      gate.2.toArray.zipIdx.foldlM (init := a) fun a (source, slot) =>
        a.add sources source (2 * site.root + slot)) =
    (gateRequests n (sources.toList.map SourceSites.asData) gates).foldlM
      (fun a r => a.add sources r.1 r.2) state := by
  rw [← Array.foldlM_toList, Array.toList_zipIdx, List.toList_toArray, gateRequests,
    foldlM_list_flatMap]
  apply foldlM_congr_mem
  rintro a ⟨gate, i⟩ hi
  have hiG : i < gates.length := List.snd_lt_of_mem_zipIdx hi
  have hiS : n + i < sources.size := by omega
  dsimp only
  rw [Array.getElem?_eq_getElem hiS, sites_getD sources hiS]
  change gate.2.toArray.zipIdx.foldlM _ _ = _
  rw [← Array.foldlM_toList, Array.toList_zipIdx, List.toList_toArray, List.foldlM_map]
  rfl

private theorem outputRequestFold_eq (siteCount o : ℕ) (sources : Array SourceSites)
    (outputs : List ℕ) (hLen : outputs.length = o) (state : DemandAssignment) :
    outputs.toArray.zipIdx.foldlM (init := state)
      (fun a (source, j) => a.add sources source (2 * (siteCount - o + j))) =
      (outputRequests siteCount outputs).foldlM (fun a r => a.add sources r.1 r.2) state := by
  rw [← Array.foldlM_toList, Array.toList_zipIdx, List.toList_toArray, outputRequests,
    List.foldlM_map, hLen]

def tableWriteArray (bits : Array Bool) (write : TableWrite) : Array Bool :=
  writeTable bits write.1 (write.2.elim copyTable gateTable)

private theorem writeTableList_eq (bits : Array Bool) (write : TableWrite) :
    writeTableList bits.toList write = (tableWriteArray bits write).toList := by
  let read := write.2.elim copyTable gateTable
  have hRead (i : Fin 4) : (tableWord write.2).getD i.val false = read i := by
    have hWord : tableWord write.2 = List.ofFn read := by
      cases hw : write.2 <;> simp [tableWord, read, hw]
    rw [hWord, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  let step := fun (acc : List Bool) i =>
    acc.set (4 * write.1 + i) ((tableWord write.2).getD i false)
  let arrStep := fun (acc : Array Bool) (i : Fin 4) =>
    acc.setIfInBounds (4 * write.1 + i.val) (read i)
  have hFold (xs : List (Fin 4)) (a : Array Bool) :
      (xs.map Fin.val).foldl step a.toList = (xs.foldl arrStep a).toList := by
    induction xs generalizing a with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons, List.foldl_cons, step, arrStep, hRead,
        ← Array.toList_setIfInBounds]
      exact ih _
  rw [writeTableList, ← List.map_coe_finRange_eq_range]
  exact hFold _ bits

private theorem buildTableList_eq (siteCount : ℕ) (writes : List TableWrite) :
    buildTableList siteCount writes =
      (writes.foldl tableWriteArray (Array.replicate (4 * siteCount) false)).toList := by
  have hFold (writes : List TableWrite) (bits : Array Bool) :
      writes.foldl writeTableList bits.toList = (writes.foldl tableWriteArray bits).toList := by
    induction writes generalizing bits with
    | nil => rfl
    | cons w writes ih =>
      rw [List.foldl_cons, List.foldl_cons, writeTableList_eq, ih]
  simpa only [buildTableList, Array.toList_replicate] using
    (hFold writes (Array.replicate (4 * siteCount) false))

private theorem copyTableWrites_foldl (sources : Array SourceSites) (bits : Array Bool) :
    (copyTableWrites (sources.toList.map SourceSites.asData)).foldl tableWriteArray bits =
      sources.foldl (init := bits) (fun table site =>
        (List.finRange site.copyCount).foldl (init := table) fun t i =>
          writeTable t (site.firstCopy + i.val) copyTable) := by
  rw [← Array.foldl_toList, copyTableWrites, List.flatMap_map, List.foldl_flatMap]
  congr 1
  funext t s
  rw [List.foldl_map, ← List.map_coe_finRange_eq_range, List.foldl_map]
  rfl

private theorem gateTableWrites_foldl (n : ℕ) (sources : Array SourceSites)
    (gates : List (Boolean.Op × List ℕ)) (hSources : n + gates.length ≤ sources.size)
    (bits : Array Bool) :
    gates.toArray.zipIdx.foldlM (init := bits) (fun table (g, i) => do
      let site ← sources[n + i]?
      pure (writeTable table site.root (gateTable g.1))) =
      some ((gateTableWrites n (sources.toList.map SourceSites.asData) gates).foldl tableWriteArray bits) := by
  rw [← Array.foldlM_toList, Array.toList_zipIdx, List.toList_toArray, gateTableWrites,
    List.foldl_map]
  have hPure : ∀ table : Array Bool, ∀ item ∈ gates.zipIdx,
      (sources[n + item.2]?.bind fun site => some (writeTable table site.root (gateTable item.1.1))) =
        some (tableWriteArray table
          (((sources.toList.map SourceSites.asData).getD (n + item.2) (0, 0, 0)).1, some item.1.1)) := by
    intro table item hmem
    have hiG : item.2 < gates.length := List.snd_lt_of_mem_zipIdx hmem
    have hiS : n + item.2 < sources.size := by omega
    rw [Array.getElem?_eq_getElem hiS, sites_getD sources hiS]
    rfl
  change List.foldlM (fun b a => sources[n + a.2]?.bind (fun site =>
    some (writeTable b site.root (gateTable a.1.1)))) bits gates.zipIdx = _
  rw [foldlM_congr_mem _ _ _ _ hPure]
  exact List.foldlM_pure

private theorem outputTableWrites_foldl (siteCount o : ℕ) (bits : Array Bool) :
    (outputTableWrites siteCount o).foldl tableWriteArray bits =
      (List.finRange o).foldl (init := bits) (fun table j =>
        writeTable table (siteCount - o + j.val) copyTable) := by
  rw [outputTableWrites, List.foldl_map, ← List.map_coe_finRange_eq_range, List.foldl_map]
  rfl

/-- The bounded list implementation reproduces both arrays of the frozen normalizer. -/
theorem normalizeProgramCode_eq {n o siteCount : ℕ} (C : def_circuit n o)
    (hSpace : circuitSize C ≤ siteCount) {normalized : NormalizedCircuit}
    (hNorm : normalizeCircuit siteCount C = some normalized) :
    normalizeProgramCode siteCount n C.code =
      (normalized.wires.toList.map WireDemand.asData, normalized.tables.toList) := by
  let layout := allocateSites n (sourceFanout (n + C.size) C.code.1 C.code.2)
  let sources := layout.2
  let data := sources.toList.map SourceSites.asData
  let copies := sources.flatMap SourceSites.copyWires
  let start : DemandAssignment := ⟨Array.replicate sources.size 0, copies⟩
  let gateJobs := gateRequests n data C.code.1
  let outputJobs := outputRequests siteCount C.code.2
  let step := fun (state : DemandAssignment) (r : DemandData) => state.add sources r.1 r.2
  let copyWrites := copyTableWrites data
  let gateWrites := gateTableWrites n data C.code.1
  let outputWrites := outputTableWrites siteCount o
  let tables := (copyWrites ++ gateWrites ++ outputWrites).foldl tableWriteArray
    (Array.replicate (4 * siteCount) false)
  have hCap : layout.1 + o ≤ siteCount := (normalizedSites_le C).trans hSpace
  have hSize : sources.size = n + C.size :=
    (allocateSites_bound n _).1.trans (sourceFanout_bound (n + C.size) _ _).1
  have hSources : n + C.code.1.length ≤ sources.size := by rw [Circuit.length_code_fst, hSize]
  have hLen : C.code.2.length = o := by simp [Circuit.code]
  have hReadData : (allocateSitesList n (sourceFanoutList (n + C.code.1.length) C.code)).2 = data := by
    rw [Circuit.length_code_fst, sourceFanoutList_eq, allocateSitesList_eq]
  have hFrozen : normalizeCircuit siteCount C =
      ((gateJobs ++ outputJobs).foldlM step start).map fun a => ⟨a.wires, tables⟩ := by
    unfold normalizeCircuit
    change (if layout.1 + o > siteCount then none else do
      let demands ← C.code.1.toArray.zipIdx.foldlM (init := start) fun a (g, i) => do
        let site ← sources[n + i]?
        g.2.toArray.zipIdx.foldlM (init := a) fun a (source, slot) =>
          a.add sources source (2 * site.root + slot)
      let demands ← C.code.2.toArray.zipIdx.foldlM (init := demands) fun a (source, j) =>
        a.add sources source (2 * (siteCount - o + j))
      let initialTables := sources.foldl (init := Array.replicate (4 * siteCount) false) fun table s =>
        (List.finRange s.copyCount).foldl (init := table) fun t i =>
          writeTable t (s.firstCopy + i.val) copyTable
      let written ← C.code.1.toArray.zipIdx.foldlM (init := initialTables) fun table (g, i) => do
        let site ← sources[n + i]?
        pure (writeTable table site.root (gateTable g.1))
      pure (NormalizedCircuit.mk demands.wires ((List.finRange o).foldl (init := written) fun table j =>
        writeTable table (siteCount - o + j.val) copyTable))) = _
    rw [ite_eq_right (Nat.not_lt.mpr hCap)]
    rw [gateRequestFold_eq n sources C.code.1 hSources]
    simp only [outputRequestFold_eq siteCount o sources C.code.2 hLen, ← copyTableWrites_foldl,
      gateTableWrites_foldl n sources C.code.1 hSources, ← outputTableWrites_foldl]
    simp only [bind, Option.bind_some, Option.pure_def]
    have hTables : tables = outputWrites.foldl tableWriteArray
        (gateWrites.foldl tableWriteArray (copyWrites.foldl tableWriteArray
          (Array.replicate (4 * siteCount) false))) := by
      simp only [tables, List.foldl_append]
    rw [← hTables]
    change (gateJobs.foldlM step start).bind (fun a =>
      (outputJobs.foldlM step a).bind (fun a => some (NormalizedCircuit.mk a.wires tables))) = _
    rw [List.foldlM_append]
    cases hg : gateJobs.foldlM step start with
    | none => rfl
    | some a =>
      simp only [bind, Option.bind_some]
      cases ho : outputJobs.foldlM step a <;> rfl
  rw [hFrozen] at hNorm
  cases hDemand : (gateJobs ++ outputJobs).foldlM step start with
  | none => simp [hDemand] at hNorm
  | some final =>
    have hEq : normalized = ⟨final.wires, tables⟩ := by simpa [hDemand] using hNorm.symm
    have hWires := (demandFold_matches sources copies (gateJobs ++ outputJobs) hDemand).2.2
    rw [normalizeProgramCode, hReadData, hEq]
    apply Prod.ext
    · simpa only [copyDemandsData_eq, data, copies, gateJobs, outputJobs] using hWires.symm
    · simp only [hLen, buildTableList_eq]
      rfl

end Obfuscation.Universal

end
