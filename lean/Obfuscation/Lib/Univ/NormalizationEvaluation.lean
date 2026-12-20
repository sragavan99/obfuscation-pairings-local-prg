module

public import Obfuscation.Lib.Univ.NormalizationTables
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Obfuscation.Universal

open Cslib.Circuits

private def circuitRequests {n o : ℕ} (C : def_circuit n o) (cap : ℕ) : List DemandData :=
  gateRequests n (circuitSites C).2 C.code.1 ++ outputRequests cap C.code.2

private theorem normalizeCircuit_demandData {n o cap : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ cap) {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm) :
    copyDemandsData (circuitSites C).2 ++ assignDemandSlots (circuitSites C).2 (circuitRequests C cap) =
      norm.wires.toList.map WireDemand.asData :=
  congrArg Prod.fst (normalizeProgramCode_eq C hCap hNorm)

private theorem normalizeCircuit_copyWire {n o cap : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ cap) {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm)
    {i j : ℕ} (hi : i < n + C.size) (hj : j < (circuitSite C i).2.2) :
    ∃ w ∈ norm.wires,
      w.source / 2 = (if j = 0 then (circuitSite C i).1 else (circuitSite C i).2.1 + (j - 1)) ∧
      w.target = 2 * ((circuitSite C i).2.1 + j) := by
  let pos := circuitSite C i
  let prev := if j = 0 then pos.1 else pos.2.1 + (j - 1)
  have hCopy : (2 * prev + 1, 2 * (pos.2.1 + j)) ∈ copyDemandsData (circuitSites C).2 := by
    exact List.mem_flatMap.mpr ⟨pos, circuitSite_mem C hi, List.mem_map_of_mem (List.mem_range.mpr hj)⟩
  have hMem := List.mem_append_left (assignDemandSlots (circuitSites C).2 (circuitRequests C cap)) hCopy
  rw [normalizeCircuit_demandData C hCap hNorm] at hMem
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hMem
  have hS : w.source = 2 * prev + 1 := congrArg Prod.fst he
  exact ⟨w, Array.mem_toList_iff.mp hw, by change w.source / 2 = prev; omega, congrArg Prod.snd he⟩

private theorem normalizeCircuit_requestWire {n o cap : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ cap) {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm)
    {req : DemandData} (hReq : req ∈ circuitRequests C cap) (hSrc : req.1 < n + C.size) :
    ∃ w ∈ norm.wires, (circuitSite C req.1).Owns (w.source / 2) ∧ w.target = req.2 := by
  obtain ⟨k, hk⟩ := assignDemandSlots_for_request (sources := (circuitSites C).2) hReq
  have hMem := List.mem_append_right (copyDemandsData (circuitSites C).2) hk
  rw [normalizeCircuit_demandData C hCap hNorm] at hMem
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hMem
  have hS : w.source = sourceSlotData ((circuitSites C).2.getD req.1 (0, 0, 0)) k := congrArg Prod.fst he
  rw [circuitSites_read C hSrc] at hS
  refine ⟨w, Array.mem_toList_iff.mp hw, ?_, congrArg Prod.snd he⟩
  rw [hS]
  exact sourceSlotData_owns _ _

private theorem code_gate_eq {n o : ℕ} (C : def_circuit n o) (i : Fin C.size) :
    C.code.1[i.val]'(by rw [Circuit.length_code_fst]; exact i.isLt) = (C.program.lines i).code := by
  exact (List.getD_eq_getElem _ (Boolean.Op.const false, []) (by rw [Circuit.length_code_fst]; exact i.isLt)).symm.trans
    (C.program.getD_code i (.const false, []))

private theorem code_gate_wire {n o : ℕ} (C : def_circuit n o) (i : Fin C.size)
    (j : Fin (Boolean.signature.Arity (C.program.lines i).op)) :
    ((C.program.lines i).code.2.getD j.val 0) = ((C.program.lines i).wires j).toNat := by
  simp [Line.code]

private theorem normalizeCircuit_gateWire {n o cap : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ cap) {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm)
    (i : Fin C.size) (j : Fin (Boolean.signature.Arity (C.program.lines i).op)) :
    ∃ w ∈ norm.wires, (circuitSite C ((C.program.lines i).wires j).toNat).Owns (w.source / 2) ∧
      w.target = 2 * (circuitSite C (n + i.val)).1 + j.val := by
  let req : DemandData := (((C.program.lines i).wires j).toNat, 2 * (circuitSite C (n + i.val)).1 + j.val)
  apply normalizeCircuit_requestWire C hCap hNorm (req := req) ?_ (Wire.toNat_lt _)
  apply List.mem_append_left
  have hI : i.val < C.code.1.length := by rw [Circuit.length_code_fst]; exact i.isLt
  refine List.mem_flatMap.mpr ⟨(C.code.1[i.val], i.val), zipIdx_get_mem _ ⟨i.val, hI⟩, ?_⟩
  dsimp only
  rw [circuitSites_read C (by omega : n + i.val < n + C.size), code_gate_eq]
  have hJ : j.val < (C.program.lines i).code.2.length := by simp [j.isLt]
  have hjMem := zipIdx_get_mem (C.program.lines i).code.2 ⟨j.val, hJ⟩
  have hg := List.mem_map_of_mem (f := fun w : ℕ × ℕ =>
    (w.1, 2 * (circuitSite C (n + i.val)).1 + w.2)) hjMem
  rw [← List.getD_eq_getElem _ 0 hJ, code_gate_wire C i j] at hg
  exact hg

private theorem normalizeCircuit_outputWire {n o cap : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ cap) {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm)
    (j : Fin o) :
    ∃ w ∈ norm.wires, (circuitSite C (C.outputs j).toNat).Owns (w.source / 2) ∧
      w.target = 2 * (cap - o + j.val) := by
  let req : DemandData := ((C.outputs j).toNat, 2 * (cap - o + j.val))
  apply normalizeCircuit_requestWire C hCap hNorm (req := req) ?_ (Wire.toNat_lt _)
  apply List.mem_append_right
  have hj : j.val < C.code.2.length := by simp [Circuit.code]
  have h := zipIdx_get_mem C.code.2 ⟨j.val, hj⟩
  apply List.mem_map.mpr
  refine ⟨(C.code.2[j.val], j.val), h, ?_⟩
  simp [req, Circuit.code]

theorem gateTable_tableAddress (op : Boolean.Op) (args : Fin (Boolean.signature.Arity op) → Bool)
    (low high : Bool) (hArgs : ∀ j, (if j.val = 0 then low else high) = args j) :
    gateTable op (tableAddress low high) = Boolean.interpretation op args := by
  cases op
  · rfl
  · change gateTable .not (tableAddress low high) = !args 0
    rw [← hArgs 0]
    cases low <;> cases high <;> rfl
  · change gateTable .and (tableAddress low high) = (args 0 && args 1)
    rw [← hArgs 0, ← hArgs 1]
    cases low <;> cases high <;> rfl
  · change gateTable .or (tableAddress low high) = (args 0 || args 1)
    rw [← hArgs 0, ← hArgs 1]
    cases low <;> cases high <;> rfl

private def sourceWireValue {n o : ℕ} (C : def_circuit n o) (x : def_bits n) (i : ℕ) : Bool :=
  if hi : i < n + C.size then C.program.trace Boolean.interpretation x (Wire.ofNat i hi)
  else false

private theorem sourceWireValue_ofNat {n o : ℕ} (C : def_circuit n o) (x : def_bits n)
    (w : Wire n C.size) : sourceWireValue C x w.toNat = C.program.trace Boolean.interpretation x w := by
  simp [sourceWireValue, w.toNat_lt]

def SiteTableEquations (n cap : ℕ) (normalized : NormalizedCircuit) (sites targets : ℕ → Bool) : Prop :=
  ∀ p, n ≤ p → p < cap →
    sites p = tableRead normalized.tables p (tableAddress (targets (2 * p)) (targets (2 * p + 1)))

def DemandEquations (normalized : NormalizedCircuit) (sites targets : ℕ → Bool) : Prop :=
  ∀ w ∈ normalized.wires, targets w.target = sites (w.source / 2)

private theorem normalizeCircuit_copy_correct {n o cap : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ cap) {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm)
    {sites targets : ℕ → Bool} (hTables : SiteTableEquations n cap norm sites targets)
    (hDemands : DemandEquations norm sites targets) {i : ℕ} (hi : i < n + C.size) {v : Bool}
    (hRoot : sites (circuitSite C i).1 = v) (j : ℕ) (hj : j < (circuitSite C i).2.2) :
    sites ((circuitSite C i).2.1 + j) = v := by
  have hLo := circuitSite_copy_ge C hi
  have hSpace := (circuitSites_capacity C).trans hCap
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hHi := circuitSite_owned_lt C hi (p := (circuitSite C i).2.1 + j) (.inr ⟨by omega, by omega⟩)
    obtain ⟨w, hw, hs, ht⟩ := normalizeCircuit_copyWire C hCap hNorm hi hj
    have h := hTables ((circuitSite C i).2.1 + j) (by omega) (by omega)
    rw [normalizeCircuit_copyTable C hCap hNorm hi hj, copyTable_tableAddress] at h
    rw [h, ← ht, hDemands w hw, hs]
    by_cases hJ : j = 0
    · rw [ite_eq_left hJ]
      exact hRoot
    · rw [ite_eq_right hJ]
      exact ih (j - 1) (by omega) (by omega)

private theorem circuit_gate_earlier {n o : ℕ} (C : def_circuit n o) (i : Fin C.size)
    (j : Fin (Boolean.signature.Arity (C.program.lines i).op)) :
    ((C.program.lines i).wires j).toNat < n + i.val := by
  have hi : i.val < C.code.1.length := by rw [Circuit.length_code_fst]; exact i.isLt
  have hGates := (Circuit.isSome_ofCode_iff (n := n) (m := o) (code := C.code)).mp (by simp) |>.1
  have hW := (hGates.getElem i.val hi).2
  rw [code_gate_eq C i] at hW
  have hj : j.val < (C.program.lines i).code.2.length := by simp [j.isLt]
  have hMem := List.getElem_mem hj
  rw [← List.getD_eq_getElem _ 0 hj, code_gate_wire C i j] at hMem
  simpa only [Nat.add_zero] using hW _ hMem

private theorem gateArity_bound (op : Boolean.Op) : Boolean.signature.Arity op ≤ 2 := by
  cases op <;> decide +revert

set_option maxHeartbeats 1200000 in
private theorem normalizeCircuit_correct_sites {n o cap : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ cap) {norm : NormalizedCircuit} (hNorm : normalizeCircuit cap C = some norm)
    (x : def_bits n) {sites targets : ℕ → Bool}
    (hInputs : ∀ i : Fin n, sites i.val = x i)
    (hTables : SiteTableEquations n cap norm sites targets) (hDemands : DemandEquations norm sites targets)
    (i : ℕ) (hi : i < n + C.size) (site : ℕ) (hOwn : (circuitSite C i).Owns site) :
    sites site = sourceWireValue C x i := by
  have hSpace := (circuitSites_capacity C).trans hCap
  induction i using Nat.strong_induction_on generalizing site with
  | ind i ih =>
    have hRoot : sites (circuitSite C i).1 = sourceWireValue C x i := by
      by_cases hInput : i < n
      · rw [circuitSite_root_input C hInput]
        have hV := sourceWireValue_ofNat C x (.input ⟨i, hInput⟩)
        change sourceWireValue C x i = x ⟨i, hInput⟩ at hV
        exact (hInputs ⟨i, hInput⟩).trans hV.symm
      · let j : Fin C.size := ⟨i - n, by omega⟩
        have hI : i = n + j.val := by dsimp [j]; omega
        have hRootLower := hI.symm ▸ circuitSite_root_gate C j.isLt
        have hRootUpper := circuitSite_owned_lt C hi (.inl rfl)
        have h := hTables (circuitSite C i).1 hRootLower (by omega)
        have hRead (a : Fin 4) := normalizeCircuit_gateTable C hCap hNorm j a
        rw [code_gate_eq C j, ← hI] at hRead
        rw [h, hRead]
        have hV := sourceWireValue_ofNat C x (.gate j)
        change sourceWireValue C x (n + j.val) =
          C.program.trace Boolean.interpretation x (.gate j) at hV
        rw [← hI, Program.trace_gate] at hV
        rw [hV]
        apply gateTable_tableAddress
        intro a
        obtain ⟨w, hw, hs, ht⟩ := normalizeCircuit_gateWire C hCap hNorm j a
        let input := (C.program.lines j).wires a
        have hInputEarlier : input.toNat < i := hI.symm ▸ circuit_gate_earlier C j a
        have hValue := ih input.toNat hInputEarlier (Wire.toNat_lt input) _ hs
        rw [sourceWireValue_ofNat C x input] at hValue
        have hT : (if a.val = 0 then targets (2 * (circuitSite C i).1)
            else targets (2 * (circuitSite C i).1 + 1)) = targets w.target := by
          rw [ht, ← hI]
          have ha := a.isLt.trans_le (gateArity_bound _)
          by_cases hA : a.val = 0
          · simp [hA]
          · simp [show a.val = 1 by omega]
        exact hT.trans ((hDemands w hw).trans hValue)
    rcases hOwn with rfl | ⟨hL, hU⟩
    · exact hRoot
    · let j := site - (circuitSite C i).2.1
      have hS : site = (circuitSite C i).2.1 + j := by dsimp [j]; omega
      rw [hS]
      exact normalizeCircuit_copy_correct C hCap hNorm hTables hDemands hi hRoot j (by
        dsimp [j]
        omega)

/-- A solution of the normalized table and demand equations computes the source outputs. -/
theorem normalizeCircuit_correct_outputs {n o cap : ℕ} (C : def_circuit n o)
    (hCap : circuitSize C ≤ cap) (hPorts : n + o ≤ cap) {norm : NormalizedCircuit}
    (hNorm : normalizeCircuit cap C = some norm) (x : def_bits n) {sites targets : ℕ → Bool}
    (hInputs : ∀ i : Fin n, sites i.val = x i)
    (hTables : SiteTableEquations n cap norm sites targets) (hDemands : DemandEquations norm sites targets)
    (j : Fin o) : sites (cap - o + j.val) = evalCircuit C x j := by
  have hj := j.isLt
  have h := hTables (cap - o + j.val) (by omega) (by omega)
  rw [normalizeCircuit_outputTable C hCap hNorm, copyTable_tableAddress] at h
  obtain ⟨w, hw, hs, ht⟩ := normalizeCircuit_outputWire C hCap hNorm j
  have hOwned := normalizeCircuit_correct_sites C hCap hNorm x hInputs hTables hDemands
    (C.outputs j).toNat (Wire.toNat_lt _) _ hs
  rw [h, ← ht, hDemands w hw, hOwned, sourceWireValue_ofNat]
  rfl

end Obfuscation.Universal

end
