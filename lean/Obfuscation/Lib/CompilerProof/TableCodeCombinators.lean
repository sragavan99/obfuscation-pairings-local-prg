module

public import Obfuscation.Lib.CompilerProof.TableWireRouting

public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits

/-- The encoded gate and output rows, followed by the active gate count. -/
abbrev countedTableWidth (n s o : ℕ) : ℕ := circuitTableWidth n s o + (s + 1)

theorem bounded_code_length_fits {n s o : ℕ} (c : BoundedCircuit s n o) : c.val.code.1.length ≤ s := by
  rw [Circuit.length_code_fst]
  exact (gateCount_le_circuitSize c.val).trans c.property

theorem code_gate_wires_fit {n s o : ℕ} (c : def_circuit n o) (fit : c.code.1.length ≤ s) :
    ∀ gate ∈ c.code.1, ∀ w ∈ gate.2, w < n + s := by
  obtain ⟨hg, _, _⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := c.code)).mp (by simp)
  intro gate hgate w hw
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hgate
  have wire := (hg.getElem j hj).2 w hw
  omega

theorem code_output_wires_fit {n s o : ℕ} (c : def_circuit n o) (fit : c.code.1.length ≤ s) :
    ∀ w ∈ c.code.2, w < n + s := by
  obtain ⟨_, _, hw⟩ := (Circuit.isSome_ofCode_iff
    (n := n) (m := o) (code := c.code)).mp (by simp)
  intro w h
  have wire := hw w h
  omega

private def fixedRouteCircuitTable (n s o m t : ℕ) (route : ℕ → ℕ) :
    def_circuit (countedTableWidth n s o) (countedTableWidth m t o) :=
  (routeCircuitTable n s o m t).comp
    ((Circuit.id Boolean.signature _).append (literal (encodeAddressRouting (n + s) (m + t) route)))

private theorem eval_fixedRouteCircuitTable {n s o m t : ℕ} (c : def_circuit n o)
    (fit : c.code.1.length ≤ s) (route : ℕ → ℕ) :
    evalCircuit (fixedRouteCircuitTable n s o m t route)
      (encodeCountedCircuitTable n s o c.code) =
    encodeCountedCircuitTable m t o (routeRawCode c.code route) := by
  rw [fixedRouteCircuitTable, eval_comp, eval_append, eval_id, eval_literal]
  exact eval_routeCircuitTable _ _ fit (code_gate_wires_fit c fit) (code_output_wires_fit c fit)

private theorem gateCost_fixedRouteCircuitTable_le (n s o m t : ℕ) (route : ℕ → ℕ) :
    circuitGateCost (fixedRouteCircuitTable n s o m t route) ≤
      (n + s) * (m + t) +
      (3 * (t * (circuitTableGateWidth (n + s) + 2 * ((m + t) * (6 * (n + s) + 3)))) +
        3 * (o * ((m + t) * (6 * (n + s) + 3))) + 1) := by
  simp only [fixedRouteCircuitTable, circuitGateCost_comp, circuitGateCost_append,
    show ∀ n, circuitGateCost (Circuit.id Boolean.signature n) = 0 from fun _ => rfl,
    gateCost_literal, Nat.zero_add]
  exact Nat.add_le_add_left (gateCost_routeCircuitTable_le _ _ _ _ _) _

/-- Change the public gate capacity while keeping exactly the same raw code. -/
def resizeCircuitTable (n s o t : ℕ) : def_circuit (countedTableWidth n s o) (countedTableWidth n t o) :=
  fixedRouteCircuitTable n s o n t id

theorem eval_resizeCircuitTable {n s o t : ℕ} (c : def_circuit n o) (fit : c.code.1.length ≤ s) :
    evalCircuit (resizeCircuitTable n s o t) (encodeCountedCircuitTable n s o c.code) =
      encodeCountedCircuitTable n t o c.code := by
  rw [resizeCircuitTable, eval_fixedRouteCircuitTable c fit]
  simp [routeRawCode]

theorem gateCost_resizeCircuitTable_le (n s o t : ℕ) :
    circuitGateCost (resizeCircuitTable n s o t) ≤
      (n + s) * (n + t) +
      (3 * (t * (circuitTableGateWidth (n + s) + 2 * ((n + t) * (6 * (n + s) + 3)))) +
        3 * (o * ((n + t) * (6 * (n + s) + 3))) + 1) :=
  gateCost_fixedRouteCircuitTable_le _ _ _ _ _ _

/-- Apply a public input wiring to the exact encoded circuit syntax. -/
def mapInputsCircuitTable (n s o m : ℕ) (f : Fin n → Fin m) :
    def_circuit (countedTableWidth n s o) (countedTableWidth m s o) :=
  fixedRouteCircuitTable n s o m s (remapInputWire n m (List.ofFn fun j => (f j).val))

theorem eval_mapInputsCircuitTable {n s o m : ℕ} (f : Fin n → Fin m) (c : def_circuit n o)
    (fit : c.code.1.length ≤ s) :
    evalCircuit (mapInputsCircuitTable n s o m f) (encodeCountedCircuitTable n s o c.code) =
      encodeCountedCircuitTable m s o (c.mapInputs f).code := by
  rw [mapInputsCircuitTable, eval_fixedRouteCircuitTable c fit, mapInputs_code]
  rfl

theorem gateCost_mapInputsCircuitTable_le (n s o m : ℕ) (f : Fin n → Fin m) :
    circuitGateCost (mapInputsCircuitTable n s o m f) ≤
      (n + s) * (m + s) +
      (3 * (s * (circuitTableGateWidth (n + s) + 2 * ((m + s) * (6 * (n + s) + 3)))) +
        3 * (o * ((m + s) * (6 * (n + s) + 3))) + 1) :=
  gateCost_fixedRouteCircuitTable_le _ _ _ _ _ _

/-- Keep the gate rows and gate count, and select outputs by a public wiring. -/
def comapOutputsCircuitTable (n s oldOutputs newOutputs : ℕ) (f : Fin newOutputs → Fin oldOutputs) :
    def_circuit (countedTableWidth n s oldOutputs) (countedTableWidth n s newOutputs) :=
  Circuit.wiring Boolean.signature <| Fin.addCases
    (Fin.addCases
      (Fin.castAdd (s + 1) ∘ Fin.castAdd (oldOutputs * (n + s)))
      (fun i => Fin.castAdd (s + 1) (Fin.natAdd (s * circuitTableGateWidth (n + s))
        (finProdFinEquiv (f (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)))))
    (Fin.natAdd (circuitTableWidth n s oldOutputs))

theorem eval_comapOutputsCircuitTable {n s oldOutputs newOutputs : ℕ} (f : Fin newOutputs → Fin oldOutputs)
    (c : def_circuit n oldOutputs) :
    evalCircuit (comapOutputsCircuitTable n s oldOutputs newOutputs f)
      (encodeCountedCircuitTable n s oldOutputs c.code) =
    encodeCountedCircuitTable n s newOutputs (c.comapOutputs f).code := by
  rw [comapOutputs_code]
  simp only [comapOutputsCircuitTable, evalCircuit, Circuit.eval_wiring, encodeCountedCircuitTable,
    encodeCircuitTable, remapCodeOutputs]
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.addCases_left, bitsAppend, Fin.append_left]
    · simp only [Function.comp_apply, Fin.addCases_left, Fin.addCases_right, bitsAppend, Fin.append_left,
        Fin.append_right, BitString.blocksEquiv_symm_apply]
      rw [Equiv.symm_apply_apply]
      have hj : j.val / (n + s) < newOutputs := j.divNat.isLt
      simp [List.getD_eq_getElem?_getD, Circuit.code, List.getElem?_ofFn, hj]
      rfl
  · simp only [Function.comp_apply, Fin.addCases_right, bitsAppend, Fin.append_right]

@[simp]
theorem gateCost_comapOutputsCircuitTable (n s oldOutputs newOutputs : ℕ) (f : Fin newOutputs → Fin oldOutputs) :
    circuitGateCost (comapOutputsCircuitTable n s oldOutputs newOutputs f) = 0 := by
  simp [comapOutputsCircuitTable]

private def literalGateTable (o width : ℕ) (j : Fin o) :
    def_circuit o (circuitTableGateWidth width) :=
  ((literal (fun _ : Fin 2 => false)).append
    (Circuit.wiring Boolean.signature (fun _ : Fin 1 => j))).append
      (literal (fun _ => false))

private theorem eval_literalGateTable {o : ℕ} (width : ℕ) (j : Fin o) (word : def_bits o) :
    evalCircuit (literalGateTable o width j) word = encodeTableGate width (.const (word j), []) := by
  rw [literalGateTable, eval_append, eval_append, eval_literal, eval_literal]
  change bitsAppend (bitsAppend (fun _ : Fin 2 => false) (fun _ : Fin 1 => word j))
    (fun _ : Fin (width + width) => false) = _
  have tag (b : Bool) :
      bitsAppend (fun _ : Fin 2 => false) (fun _ : Fin 1 => b) =
        BitString.ofList 3 (circuitGateTag (.const b)) := by
    funext i
    fin_cases i <;> cases b <;> rfl
  rw [tag]
  congr
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact (Fin.append_left (fun _ : Fin width => false) (fun _ : Fin width => false) _).symm
  · exact (Fin.append_right (fun _ : Fin width => false) (fun _ : Fin width => false) _).symm

private theorem gateCost_literalGateTable {o : ℕ} (width : ℕ) (j : Fin o) :
    circuitGateCost (literalGateTable o width j) = 2 + (width + width) := by
  simp [literalGateTable]

/-- The exact counted table of one constant gate per bit of the supplied literal. -/
def literalCircuitTable (n o : ℕ) : def_circuit o (countedTableWidth n o o) :=
  ((Circuit.appendFamily (literalGateTable o (n + o))).append
    (literal (BitString.blocksEquiv.symm fun j : Fin o =>
      encodeTableAddress (n + o) (some (n + j.val))))).append
    (literal (encodeTableAddress (o + 1) (some o)))

theorem eval_literalCircuitTable (n o : ℕ) (word : def_bits o) :
    evalCircuit (literalCircuitTable n o) word =
      encodeCountedCircuitTable n o o (literal (n := n) word).code := by
  simp only [literalCircuitTable, eval_append, eval_appendFamily, eval_literalGateTable,
    eval_literal, literal_code, literalCode, List.map_ofFn, encodeCountedCircuitTable,
    encodeCircuitTable, List.length_ofFn]
  congr 2
  · congr 1
    funext j
    simp [List.getD_eq_getElem?_getD, j.isLt]
  · congr 1
    funext j
    simp [j.isLt]

theorem gateCost_literalCircuitTable_le (n o : ℕ) :
    circuitGateCost (literalCircuitTable n o) ≤
      3 * (o * (2 + ((n + o) + (n + o)))) + o * (n + o) + (o + 1) := by
  simp only [literalCircuitTable, circuitGateCost_append, gateCost_literal]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (gateCost_appendFamily_le _ (fun j => (gateCost_literalGateTable _ j).le)) _) _

end Obfuscation.Compiler

end
