module

public import Obfuscation.Defs.UnivConstruction
import Mathlib.Data.List.FinRange

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits

private theorem sum_modify_succ_le (xs : List ℕ) (i : ℕ) :
    (xs.modify i (· + 1)).sum ≤ xs.sum + 1 := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp [List.modify]; omega
    | succ i =>
      have h := ih i
      change x + (xs.modify i (· + 1)).sum ≤ x + xs.sum + 1
      omega

private theorem fanout_fold_bound (uses : List ℕ) (counts : Array ℕ) :
    let counted := uses.foldl (fun counts source => counts.modify source (· + 1)) counts
    counted.size = counts.size ∧ counted.toList.sum ≤ counts.toList.sum + uses.length := by
  induction uses generalizing counts with
  | nil => simp
  | cons src uses ih =>
    have h := ih (counts.modify src (· + 1))
    have hStep : (counts.modify src (· + 1)).toList.sum ≤ counts.toList.sum + 1 := by
      simpa only [Array.toList_modify] using sum_modify_succ_le counts.toList src
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨h.1.trans Array.size_modify, h.2.trans (by omega)⟩

private theorem gate_fanout_fold_bound (gates : List (Boolean.Op × List ℕ)) (counts : Array ℕ) :
    let counted := gates.foldl (fun counts gate =>
      gate.2.foldl (fun counts source => counts.modify source (· + 1)) counts) counts
    counted.size = counts.size ∧
      counted.toList.sum ≤ counts.toList.sum +
        gates.foldl (fun acc gate => acc + gate.2.length) 0 := by
  have hFold (xs : List (Boolean.Op × List ℕ)) (start : ℕ) :
      xs.foldl (fun acc gate => acc + gate.2.length) start =
        start + (xs.map fun gate => gate.2.length).sum := by
    induction xs generalizing start with
    | nil => simp
    | cons gate rest ih => simp [ih, Nat.add_assoc]
  simp only [hFold, Nat.zero_add]
  induction gates generalizing counts with
  | nil => simp
  | cons gate rest ih =>
    have hStep := fanout_fold_bound gate.2 counts
    have h := ih (gate.2.foldl (fun counts source => counts.modify source (· + 1)) counts)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    exact ⟨h.1.trans hStep.1, h.2.trans (by omega)⟩

/-- The fanout counters have one entry per source and are bounded by the total wire incidences. -/
theorem sourceFanout_bound (sourceCount : ℕ) (gates : List (Boolean.Op × List ℕ))
    (outputs : List ℕ) :
    (sourceFanout sourceCount gates outputs).size = sourceCount ∧
      (sourceFanout sourceCount gates outputs).toList.sum ≤
        gates.foldl (fun count gate => count + gate.2.length) 0 + outputs.length := by
  let start := Array.replicate sourceCount (0 : ℕ)
  let counted := gates.foldl (init := start) fun counts gate =>
    gate.2.foldl (fun counts source => counts.modify source (· + 1)) counts
  have hG := gate_fanout_fold_bound gates start
  change counted.size = start.size ∧ counted.toList.sum ≤ start.toList.sum +
    gates.foldl (fun count gate => count + gate.2.length) 0 at hG
  have hO := fanout_fold_bound outputs counted
  have hZero : start.toList.sum = 0 := by simp [start]
  have hSize : start.size = sourceCount := by simp [start]
  exact ⟨hO.1.trans (hG.1.trans hSize), hO.2.trans (by omega)⟩

private theorem sum_finRange_ge (n k : ℕ) :
    ((List.finRange k).map fun i => if n ≤ i.val then 1 else 0).sum = k - n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map]
    have h : ((List.finRange k).map
        ((fun i : Fin (k + 1) => if n ≤ i.val then 1 else 0) ∘ Fin.castSucc)).sum = k - n := ih
    rw [h]
    simp only [List.map_singleton, Fin.val_last, List.sum_cons, List.sum_nil, Nat.add_zero]
    split <;> omega

/-- Allocation charges each non-input source one site and bounds the copy charge by fanout. -/
theorem allocateSites_bound (n : ℕ) (fanout : Array ℕ) :
    (allocateSites n fanout).2.size = fanout.size ∧
      (allocateSites n fanout).1 ≤ n + (fanout.size - n) + fanout.toList.sum := by
  let step : ℕ × Array SourceSites → Fin fanout.size → ℕ × Array SourceSites := fun (next, sites) i =>
    let copies := fanout[i] - 2
    let site := if i.val < n then ⟨i.val, next, copies⟩ else ⟨next, next + 1, copies⟩
    (site.firstCopy + copies, sites.push site)
  have hFold (xs : List (Fin fanout.size)) (init : ℕ × Array SourceSites) :
      (xs.foldl step init).2.size = init.2.size + xs.length ∧
        (xs.foldl step init).1 ≤ init.1 + ((xs.map fun i => if n ≤ i.val then 1 else 0).sum) +
          (xs.map fun i => fanout[i]).sum := by
    induction xs generalizing init with
    | nil => simp
    | cons i rest ih =>
      have hNext := ih (step init i)
      have hLen : (step init i).2.size = init.2.size + 1 := by
        rcases init with ⟨next, arr⟩
        simp [step]
      have hIndex : (step init i).1 ≤ init.1 + (if n ≤ i.val then 1 else 0) + fanout[i] := by
        rcases init with ⟨next, arr⟩
        by_cases h : n ≤ i.val
        · simp [step, h, Nat.not_lt.mpr h]
        · simp [step, h, Nat.lt_of_not_ge h]
      simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
      exact ⟨hNext.1.trans (by omega), hNext.2.trans (by omega)⟩
  have hToList : (List.finRange fanout.size).map (fun i => fanout[i]) = fanout.toList := by
    rw [← List.ofFn_eq_map]
    exact (List.ofFn_getElem (xs := fanout.toList))
  have h := hFold (List.finRange fanout.size) (n, #[])
  change (allocateSites n fanout).2.size = 0 + (List.finRange fanout.size).length ∧ _ at h
  rw [Nat.zero_add, List.length_finRange, sum_finRange_ge, hToList] at h
  exact h

/-- The normalization's check for site capacity succeeds at the circuit size bound. -/
theorem normalizedSites_le {n o : ℕ} (C : def_circuit n o) :
    (allocateSites n (sourceFanout (n + C.size) C.code.1 C.code.2)).1 + o ≤ circuitSize C := by
  let fanout := sourceFanout (n + C.size) C.code.1 C.code.2
  have ha := (allocateSites_bound n fanout).2
  obtain ⟨hSize, hUses⟩ := sourceFanout_bound (n + C.size) C.code.1 C.code.2
  have hOutputs : C.code.2.length = o := by simp [Circuit.code]
  have hNum : fanout.size - n = C.size := by rw [show fanout.size = n + C.size from hSize]; omega
  rw [hNum] at ha
  let incidences := C.code.1.foldl (fun count gate => count + gate.2.length) 0
  change fanout.toList.sum ≤ incidences + C.code.2.length at hUses
  rw [hOutputs] at hUses
  change (allocateSites n fanout).1 + o ≤ n + o + C.size + o + incidences
  omega

private theorem foldlM_some {α β : Type} (step : β → α → Option β) (ok : β → Prop)
    (xs : List α) (init : β) (hInit : ok init)
    (hStep : ∀ x ∈ xs, ∀ b, ok b → ∃ b', step b x = some b' ∧ ok b') :
    ∃ final, xs.foldlM step init = some final ∧ ok final := by
  induction xs generalizing init with
  | nil => exact ⟨init, rfl, hInit⟩
  | cons x rest ih =>
    obtain ⟨next, hNext, hOk⟩ := hStep x List.mem_cons_self init hInit
    obtain ⟨final, hTail, hDone⟩ :=
      ih next hOk (fun x hx => hStep x (List.mem_cons_of_mem _ hx))
    exact ⟨final, by simp [hNext, hTail], hDone⟩

private theorem array_foldlM_some {α β : Type} (step : β → α → Option β) (ok : β → Prop)
    (xs : Array α) (init : β) (hInit : ok init)
    (hStep : ∀ x ∈ xs, ∀ b, ok b → ∃ b', step b x = some b' ∧ ok b') :
    ∃ final, xs.foldlM step init = some final ∧ ok final := by
  obtain ⟨final, hFinal, hDone⟩ := foldlM_some step ok xs.toList init hInit
    (fun x hx => hStep x (by simpa using hx))
  exact ⟨final, by simpa using hFinal, hDone⟩

private theorem DemandAssignment.add_of_lt (assignment : DemandAssignment)
    (sources : Array SourceSites) (source target : ℕ)
    (hs : source < sources.size) (ha : assignment.usedSlots.size = sources.size) :
    ∃ next, assignment.add sources source target = some next ∧
      next.usedSlots.size = sources.size := by
  have hu : source < assignment.usedSlots.size := ha ▸ hs
  unfold DemandAssignment.add
  rw [Array.getElem?_eq_getElem hs]
  rw [Array.getElem?_eq_getElem hu]
  exact ⟨_, rfl, by simp [ha]⟩

private theorem foldl_size {α β : Type} (step : Array α → β → Array α) (xs : List β)
    (init : Array α) (hStep : ∀ a b, (step a b).size = a.size) :
    (xs.foldl step init).size = init.size := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih => rw [List.foldl_cons, ih, hStep]

private theorem writeTable_size (tables : Array Bool) (site : ℕ) (table : Fin 4 → Bool) :
    (writeTable tables site table).size = tables.size :=
  foldl_size _ _ _ (fun _ _ => Array.size_setIfInBounds)

private theorem writeCopies_size (sources : Array SourceSites) (tables : Array Bool) :
    (sources.foldl (init := tables) fun tables sites =>
      (List.finRange sites.copyCount).foldl (init := tables) fun tables i =>
        writeTable tables (sites.firstCopy + i.val) copyTable).size = tables.size := by
  rw [← Array.foldl_toList]
  exact foldl_size _ _ _ (fun _ _ => foldl_size _ _ _ (fun _ _ => writeTable_size ..))

private theorem mem_zipIdx_toArray {α : Type} {xs : List α} {x : α × ℕ}
    (h : x ∈ xs.toArray.zipIdx) :
    ∃ hi : x.2 < xs.length, xs[x.2] = x.1 := by
  obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp h
  rw [Array.getElem_zipIdx] at he
  simp only [Nat.zero_add] at he
  have hIdx : i = x.2 := congrArg Prod.snd he
  subst i
  exact ⟨by simpa using hi, congrArg Prod.fst he⟩

/-- On valid circuit code, the normalizer succeeds and fills exactly four bits per site. -/
theorem normalizeCircuit_some {n o siteCount : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ siteCount) :
    ∃ normalized, normalizeCircuit siteCount C = some normalized ∧
      normalized.tables.size = 4 * siteCount := by
  let gates := C.code.1
  let outputs := C.code.2
  let fanout := sourceFanout (n + C.size) gates outputs
  let sites := allocateSites n fanout
  let sources := sites.2
  have hSpace : sites.1 + o ≤ siteCount := (normalizedSites_le C).trans hCap
  have hSourceSize : sources.size = n + C.size :=
    (allocateSites_bound n fanout).1.trans (sourceFanout_bound (n + C.size) gates outputs).1
  obtain ⟨hGates, _, hOutputs⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := C.code)).mp (by simp)
  let init : DemandAssignment := ⟨Array.replicate sources.size 0,
    sources.flatMap SourceSites.copyWires⟩
  let gateDemands := fun (demands : DemandAssignment) (gate : (Boolean.Op × List ℕ) × ℕ) => do
    let site ← sources[n + gate.2]?
    gate.1.2.toArray.zipIdx.foldlM (init := demands) fun (demands : DemandAssignment) (source, slot) =>
      demands.add sources source (2 * site.root + slot)
  have hGateIndex (g : (Boolean.Op × List ℕ) × ℕ) (hg : g ∈ gates.toArray.zipIdx) :
      n + g.2 < sources.size := by
    obtain ⟨hi, _⟩ := mem_zipIdx_toArray hg
    rw [hSourceSize, ← Circuit.length_code_fst C]
    exact Nat.add_lt_add_left hi _
  have hGateDemand (g : (Boolean.Op × List ℕ) × ℕ) (hg : g ∈ gates.toArray.zipIdx)
      (state : DemandAssignment) (hState : state.usedSlots.size = sources.size) :
      ∃ next, gateDemands state g = some next ∧ next.usedSlots.size = sources.size := by
    obtain ⟨hi, he⟩ := mem_zipIdx_toArray hg
    have hS := hGateIndex g hg
    let site := sources[n + g.2]
    have hEq : sources[n + g.2]? = some site := Array.getElem?_eq_getElem hS
    have hSource (s : ℕ) (hs : s ∈ g.1.2) : s < sources.size := by
      have hWire : ∀ i ∈ gates[g.2].2, i < n + g.2 := (hGates.getElem _ hi).2
      have hs' : s ∈ gates[g.2].2 := he.symm ▸ hs
      have hThis := hWire s hs'
      omega
    have hEach : ∀ x ∈ g.1.2.toArray.zipIdx, ∀ a : DemandAssignment,
        a.usedSlots.size = sources.size → ∃ a',
          a.add sources x.1 (2 * site.root + x.2) = some a' ∧ a'.usedSlots.size = sources.size := by
      intro x hx a ha
      obtain ⟨hi, he⟩ := mem_zipIdx_toArray hx
      have hm : x.1 ∈ g.1.2 := he ▸ List.getElem_mem hi
      exact a.add_of_lt sources _ _ (hSource x.1 hm) ha
    obtain ⟨next, hNext, hDone⟩ := array_foldlM_some _ _ _ state hState hEach
    exact ⟨next, by simpa [gateDemands, hEq] using hNext, hDone⟩
  obtain ⟨haveGates, hGateDone, hGateState⟩ := array_foldlM_some gateDemands
    (fun a : DemandAssignment => a.usedSlots.size = sources.size) gates.toArray.zipIdx init
    (by simp [init]) hGateDemand
  let outputDemands := fun (demands : DemandAssignment) (output : ℕ × ℕ) =>
    demands.add sources output.1 (2 * (siteCount - o + output.2))
  have hEachOutput : ∀ x ∈ outputs.toArray.zipIdx, ∀ a : DemandAssignment,
      a.usedSlots.size = sources.size → ∃ a',
        outputDemands a x = some a' ∧ a'.usedSlots.size = sources.size := by
    intro x hx a ha
    obtain ⟨hi, he⟩ := mem_zipIdx_toArray hx
    have hm : x.1 ∈ C.code.2 := he ▸ List.getElem_mem hi
    have hwire := hOutputs x.1 hm
    rw [Circuit.length_code_fst C, ← hSourceSize] at hwire
    exact a.add_of_lt sources _ _ hwire ha
  obtain ⟨haveOutputs, hOutputDone, _⟩ := array_foldlM_some outputDemands _
    outputs.toArray.zipIdx haveGates hGateState hEachOutput
  let copyTables := sources.foldl (init := Array.replicate (4 * siteCount) false) fun tables sites =>
    (List.finRange sites.copyCount).foldl (init := tables) fun tables i =>
      writeTable tables (sites.firstCopy + i.val) copyTable
  let gateTables := fun (tables : Array Bool) (gate : (Boolean.Op × List ℕ) × ℕ) => do
    let site ← sources[n + gate.2]?
    pure (writeTable tables site.root (gateTable gate.1.1))
  have hEachTable : ∀ g ∈ gates.toArray.zipIdx, ∀ table : Array Bool, table.size = 4 * siteCount →
      ∃ table', gateTables table g = some table' ∧ table'.size = 4 * siteCount := by
    intro g hg table hTable
    have hi := hGateIndex g hg
    let site := sources[n + g.2]
    refine ⟨writeTable table site.root (gateTable g.1.1), ?_, ?_⟩
    · simp [gateTables, Array.getElem?_eq_getElem hi, site]
    · rw [writeTable_size, hTable]
  have hCopySize : copyTables.size = 4 * siteCount := by
    simpa only [Array.size_replicate] using writeCopies_size sources (Array.replicate (4 * siteCount) false)
  obtain ⟨tables, hTables, hTableSize⟩ := array_foldlM_some gateTables _
    gates.toArray.zipIdx copyTables hCopySize hEachTable
  let finalTables := (List.finRange o).foldl (init := tables) fun tables output =>
    writeTable tables (siteCount - o + output.val) copyTable
  have hFinalSize : finalTables.size = 4 * siteCount :=
    (foldl_size _ _ _ (fun _ _ => writeTable_size ..)).trans hTableSize
  refine ⟨⟨haveOutputs.wires, finalTables⟩, ?_, hFinalSize⟩
  unfold normalizeCircuit
  change (if sites.1 + o > siteCount then none else do
    let demands ← gates.toArray.zipIdx.foldlM gateDemands init
    let demands ← outputs.toArray.zipIdx.foldlM outputDemands demands
    let tables ← gates.toArray.zipIdx.foldlM gateTables copyTables
    pure (NormalizedCircuit.mk demands.wires ((List.finRange o).foldl (init := tables) fun tables output =>
      writeTable tables (siteCount - o + output.val) copyTable))) = _
  simp only [Nat.not_lt.mpr hSpace, ite_false, hGateDone, bind, Option.bind_some, hOutputDone, hTables]
  rfl

end Obfuscation.Universal

end
