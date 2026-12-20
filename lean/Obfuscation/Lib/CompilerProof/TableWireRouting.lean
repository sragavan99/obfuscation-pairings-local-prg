module

public import Obfuscation.Lib.CompilerProof.CountedCircuitTable
public import CslibFrontier.Computability.Circuit.Encoding.LogSpace

public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits

theorem gateCost_appendFamily_le {inputs rows width bound : ℕ}
    (family : Fin rows → def_circuit inputs width)
    (h : ∀ j, circuitGateCost (family j) ≤ bound) :
    circuitGateCost (Circuit.appendFamily family) ≤ 3 * (rows * bound) := by
  have sizeBound : (Circuit.appendFamily family).size ≤ rows * bound := by
    rw [Circuit.size_appendFamily]
    have hsize (j : Fin rows) : (family j).size ≤ bound :=
      (Nat.le_add_right _ _ : (family j).size ≤ circuitGateCost (family j)).trans (h j)
    exact (Finset.sum_le_sum fun j _ => hsize j).trans_eq (by simp)
  have := circuitSize_le_of_gateCount (Circuit.appendFamily family) sizeBound
  rw [circuitSize_eq_ports_add_gateCost] at this
  omega

theorem eval_appendFamily {inputs rows width : ℕ} (family : Fin rows → def_circuit inputs width)
    (x : def_bits inputs) :
    evalCircuit (Circuit.appendFamily family) x =
      BitString.blocksEquiv.symm (fun j => evalCircuit (family j) x) := by
  apply BitString.blocksEquiv.injective
  funext j
  simpa only [BitString.blocksEquiv_apply, BitString.block_blocksEquiv_symm] using
    Circuit.block_eval_appendFamily Boolean.interpretation family x j

private theorem eval_indexedRead_zero {rows wires out : ℕ}
    (f : Fin rows → Fin out → Option (Fin wires)) (x : def_bits wires) :
    evalCircuit (indexedRead f) (bitsAppend (fun _ => false) x) = fun _ => false := by
  funext j
  simp only [indexedRead, evalCircuit, Circuit.eval_pi, Formula.eval_toCircuit]
  rw [Bool.eq_iff_iff, eval_scanOr_eq_true]
  simp only [Bool.false_eq_true, iff_false]
  push Not
  intro i
  cases f i j <;> simp [bitsAppend]

/-- Each possible source wire has a row containing its new address. -/
@[expose] def encodeAddressRouting (oldWidth newWidth : ℕ) (route : ℕ → ℕ) :
    def_bits (oldWidth * newWidth) :=
  BitString.blocksEquiv.symm fun j : Fin oldWidth => encodeTableAddress newWidth (some (route j.val))

/-- Replace one address by the corresponding row of a routing table. -/
def routeAddressCircuit (oldWidth newWidth : ℕ) :
    def_circuit (oldWidth + oldWidth * newWidth) newWidth :=
  indexedRead fun i j => some (finProdFinEquiv (i, j))

theorem eval_routeAddressCircuit {oldWidth newWidth : ℕ} (route : ℕ → ℕ) (addr : Option ℕ)
    (valid : ∀ w, addr = some w → w < oldWidth) :
    evalCircuit (routeAddressCircuit oldWidth newWidth)
      (bitsAppend (encodeTableAddress oldWidth addr) (encodeAddressRouting oldWidth newWidth route)) =
      encodeTableAddress newWidth (addr.map route) := by
  cases addr with
  | none =>
    change evalCircuit (indexedRead _) (bitsAppend (fun _ => false) _) = fun _ => false
    exact eval_indexedRead_zero _ _
  | some w =>
    have h := valid w rfl
    rw [routeAddressCircuit, encodeTableAddress_some h, eval_indexedRead]
    exact congrFun (BitString.block_blocksEquiv_symm _) ⟨w, h⟩

/-- Choose the indicated row of an arbitrary bit table with a one-hot selector. -/
theorem eval_routeAddressCircuit_oneHot {rows width : ℕ} (j : Fin rows) (data : Fin rows → def_bits width) :
    evalCircuit (routeAddressCircuit rows width) (bitsAppend (oneHot j) (BitString.blocksEquiv.symm data)) =
      data j := by
  rw [routeAddressCircuit, eval_indexedRead]
  exact congrFun (BitString.block_blocksEquiv_symm data) j

theorem gateCost_routeAddressCircuit_le (oldWidth newWidth : ℕ) :
    circuitGateCost (routeAddressCircuit oldWidth newWidth) ≤ newWidth * (6 * oldWidth + 3) :=
  gateCost_indexedRead_le _

abbrev circuitTableGateWidth (w : ℕ) : ℕ := 3 + (w + w)

private def gateArgumentIndex (w : ℕ) (second : Bool) (j : Fin w) : Fin (circuitTableGateWidth w) :=
  Fin.natAdd 3 (if second then Fin.natAdd w j else Fin.castAdd w j)

private def routeGateArg (old new : ℕ) (second : Bool) :
    def_circuit (circuitTableGateWidth old + old * new) new :=
  (routeAddressCircuit old new).mapInputs (Fin.addCases
    (Fin.castAdd (old * new) ∘ gateArgumentIndex old second) (Fin.natAdd (circuitTableGateWidth old)))

private theorem eval_routeGateArg {old new : ℕ} (g : Boolean.Op × List ℕ)
    (valid : ∀ w ∈ g.2, w < old) (route : ℕ → ℕ) (second : Bool) :
    evalCircuit (routeGateArg old new second)
      (bitsAppend (encodeTableGate old g) (encodeAddressRouting old new route)) =
      encodeTableAddress new (g.2[if second then 1 else 0]?.map route) := by
  rw [routeGateArg, eval_mapInputs]
  let i := if second = true then 1 else 0
  have reroute :
      (bitsAppend (encodeTableGate old g) (encodeAddressRouting old new route)) ∘
          Fin.addCases (Fin.castAdd (old * new) ∘ gateArgumentIndex old second)
            (Fin.natAdd (circuitTableGateWidth old)) =
        bitsAppend (encodeTableAddress old g.2[i]?) (encodeAddressRouting old new route) := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [Function.comp_apply, Fin.addCases_left, bitsAppend, Fin.append_left]
      cases second
      · exact (Fin.append_right _ _ _).trans (Fin.append_left _ _ _)
      · exact (Fin.append_right _ _ _).trans (Fin.append_right _ _ _)
    · simp only [Function.comp_apply, Fin.addCases_right, bitsAppend, Fin.append_right]
  rw [reroute]
  exact eval_routeAddressCircuit route _ (fun w hw => valid w (List.mem_of_getElem? hw))

/-- Renumber the two addresses of a gate without changing its operation tag. -/
def routeGateCircuit (oldWidth newWidth : ℕ) :
    def_circuit (circuitTableGateWidth oldWidth + oldWidth * newWidth) (circuitTableGateWidth newWidth) :=
  (Circuit.wiring Boolean.signature (Fin.castAdd (oldWidth * newWidth) ∘
    Fin.castAdd (oldWidth + oldWidth))).append
      ((routeGateArg oldWidth newWidth false).append (routeGateArg oldWidth newWidth true))

theorem eval_routeGateCircuit {old new : ℕ} (g : Boolean.Op × List ℕ)
    (valid : ∀ w ∈ g.2, w < old) (route : ℕ → ℕ) :
    evalCircuit (routeGateCircuit old new)
      (bitsAppend (encodeTableGate old g) (encodeAddressRouting old new route)) =
      encodeTableGate new (g.1, g.2.map route) := by
  have tag :
      evalCircuit (Circuit.wiring Boolean.signature (Fin.castAdd (old * new) ∘
        Fin.castAdd (old + old)))
        (bitsAppend (encodeTableGate old g) (encodeAddressRouting old new route)) =
      BitString.ofList 3 (circuitGateTag g.1) := by
    funext j
    exact (Fin.append_left _ _ _).trans (Fin.append_left _ _ _)
  rw [routeGateCircuit, eval_append, eval_append, tag, eval_routeGateArg _ valid,
    eval_routeGateArg _ valid]
  simp [encodeTableGate, List.getElem?_map]

theorem gateCost_routeGateCircuit_le (oldWidth newWidth : ℕ) :
    circuitGateCost (routeGateCircuit oldWidth newWidth) ≤
      2 * (newWidth * (6 * oldWidth + 3)) := by
  simp only [routeGateCircuit, routeGateArg, circuitGateCost_append,
    circuitGateCost_mapInputs, circuitGateCost_wiring, Nat.zero_add, Nat.two_mul]
  exact Nat.add_le_add (gateCost_routeAddressCircuit_le _ _) (gateCost_routeAddressCircuit_le _ _)

/-- Select any gate from a counted circuit table. -/
def tableGateCircuit (n s o : ℕ) (j : Fin s) :
    def_circuit (circuitTableWidth n s o + (s + 1)) (circuitTableGateWidth (n + s)) :=
  Circuit.wiring Boolean.signature fun i =>
    Fin.castAdd (s + 1) (Fin.castAdd (o * (n + s)) (finProdFinEquiv (j, i)))

theorem eval_tableGateCircuit {n s o : ℕ} (code : RawCode) (j : Fin s) :
    evalCircuit (tableGateCircuit n s o j) (encodeCountedCircuitTable n s o code) =
      encodeTableGate (n + s) (code.1.getD j.val (.const false, [])) := by
  funext i
  simp only [tableGateCircuit, evalCircuit, Circuit.eval_wiring, Function.comp_apply,
    encodeCountedCircuitTable, encodeCircuitTable, bitsAppend, Fin.append_left]
  exact congrFun (congrFun (BitString.block_blocksEquiv_symm _) j) i

/-- Select an output address from a counted circuit table. -/
def tableOutputCircuit (n s o : ℕ) (j : Fin o) :
    def_circuit (circuitTableWidth n s o + (s + 1)) (n + s) :=
  Circuit.wiring Boolean.signature fun i =>
    Fin.castAdd (s + 1) (Fin.natAdd (s * circuitTableGateWidth (n + s)) (finProdFinEquiv (j, i)))

theorem eval_tableOutputCircuit {n s o : ℕ} (code : RawCode) (j : Fin o) :
    evalCircuit (tableOutputCircuit n s o j) (encodeCountedCircuitTable n s o code) =
      encodeTableAddress (n + s) code.2[j.val]? := by
  funext i
  simp only [tableOutputCircuit, evalCircuit, Circuit.eval_wiring, Function.comp_apply,
    encodeCountedCircuitTable, encodeCircuitTable, bitsAppend, Fin.append_left, Fin.append_right]
  exact congrFun (congrFun (BitString.block_blocksEquiv_symm _) j) i

/-- Select the one-hot count from a counted circuit table. -/
def tableCountCircuit (n s o : ℕ) :
    def_circuit (circuitTableWidth n s o + (s + 1)) (s + 1) :=
  Circuit.wiring Boolean.signature (Fin.natAdd (circuitTableWidth n s o))

theorem eval_tableCountCircuit {n s o : ℕ} (code : RawCode) :
    evalCircuit (tableCountCircuit n s o) (encodeCountedCircuitTable n s o code) =
      encodeTableAddress (s + 1) (some code.1.length) :=
  funext (Fin.append_right _ _)

@[simp] theorem gateCost_tableGateCircuit (n s o : ℕ) (j : Fin s) :
    circuitGateCost (tableGateCircuit n s o j) = 0 := by
  simp [tableGateCircuit]

@[simp] theorem gateCost_tableOutputCircuit (n s o : ℕ) (j : Fin o) :
    circuitGateCost (tableOutputCircuit n s o j) = 0 := by
  simp [tableOutputCircuit]

@[simp] theorem gateCost_tableCountCircuit (n s o : ℕ) :
    circuitGateCost (tableCountCircuit n s o) = 0 := by
  simp [tableCountCircuit]

/-- Select a gate row, supplying the default constant row beyond the capacity. -/
def tableGateAtCircuit (n s o : ℕ) (j : ℕ) :
    def_circuit (circuitTableWidth n s o + (s + 1)) (circuitTableGateWidth (n + s)) :=
  if h : j < s then tableGateCircuit n s o ⟨j, h⟩
  else literal (encodeTableGate (n + s) (.const false, []))

theorem eval_tableGateAtCircuit {n s o : ℕ} (code : RawCode) (fit : code.1.length ≤ s) (j : ℕ) :
    evalCircuit (tableGateAtCircuit n s o j) (encodeCountedCircuitTable n s o code) =
      encodeTableGate (n + s) (code.1.getD j (.const false, [])) := by
  unfold tableGateAtCircuit
  split
  · exact eval_tableGateCircuit code _
  · rw [eval_literal, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

theorem gateCost_tableGateAtCircuit_le (n s o j : ℕ) :
    circuitGateCost (tableGateAtCircuit n s o j) ≤ circuitTableGateWidth (n + s) := by
  unfold tableGateAtCircuit
  split <;> simp [tableGateCircuit]

private def movedGate (n s o m t : ℕ) (j : Fin t) :
    def_circuit ((circuitTableWidth n s o + (s + 1)) + (n + s) * (m + t)) (circuitTableGateWidth (m + t)) :=
  (routeGateCircuit (n + s) (m + t)).comp
    (parallelCircuit (tableGateAtCircuit n s o j.val) (Circuit.id _ ((n + s) * (m + t))))

private def movedOutput (n s o m t : ℕ) (j : Fin o) :
    def_circuit ((circuitTableWidth n s o + (s + 1)) + (n + s) * (m + t)) (m + t) :=
  (routeAddressCircuit (n + s) (m + t)).comp
    (parallelCircuit (tableOutputCircuit n s o j) (Circuit.id _ ((n + s) * (m + t))))

private def resizedCount (n s o m t : ℕ) :
    def_circuit ((circuitTableWidth n s o + (s + 1)) + (n + s) * (m + t)) (t + 1) :=
  ((resizeCircuit (s + 1) (t + 1)).comp (tableCountCircuit n s o)).mapInputs
    (Fin.castAdd ((n + s) * (m + t)))

private theorem eval_resizedCount {n s o m t : ℕ} (code : RawCode) (fit : code.1.length ≤ s)
    (routes : def_bits ((n + s) * (m + t))) :
    evalCircuit (resizedCount n s o m t) (bitsAppend (encodeCountedCircuitTable n s o code) routes) =
      encodeTableAddress (t + 1) (some code.1.length) := by
  rw [resizedCount, eval_mapInputs, show bitsAppend _ _ ∘ Fin.castAdd _ =
      encodeCountedCircuitTable n s o code from funext (Fin.append_left _ _),
    eval_comp, eval_tableCountCircuit, eval_resizeCircuit]
  funext j
  by_cases hj : j.val < s + 1
  · simp [resize, hj, encodeTableAddress]
  · have different : code.1.length ≠ j.val := by omega
    simp [resize, hj, encodeTableAddress, different]

/-- Reindex wires and resize the gate table without changing the active gate count. -/
def routeCircuitTable (n s o m t : ℕ) :
    def_circuit ((circuitTableWidth n s o + (s + 1)) + (n + s) * (m + t))
      (circuitTableWidth m t o + (t + 1)) :=
  ((Circuit.appendFamily (movedGate n s o m t)).append
    (Circuit.appendFamily (movedOutput n s o m t))).append (resizedCount n s o m t)

/-- The raw gate list and designated outputs after applying one wire-number map. -/
@[expose] def routeRawCode (code : RawCode) (route : ℕ → ℕ) : RawCode :=
  (code.1.map (fun g => (g.1, g.2.map route)), code.2.map route)

theorem eval_routeCircuitTable {n s o m t : ℕ} (code : RawCode) (route : ℕ → ℕ)
    (fit : code.1.length ≤ s)
    (gateWires : ∀ g ∈ code.1, ∀ w ∈ g.2, w < n + s)
    (outWires : ∀ w ∈ code.2, w < n + s) :
    evalCircuit (routeCircuitTable n s o m t)
      (bitsAppend (encodeCountedCircuitTable n s o code) (encodeAddressRouting (n + s) (m + t) route)) =
        encodeCountedCircuitTable m t o (routeRawCode code route) := by
  rw [routeCircuitTable, eval_append, eval_append, eval_appendFamily, eval_appendFamily,
    eval_resizedCount code fit]
  change bitsAppend (bitsAppend _ _) _ =
    bitsAppend (bitsAppend (BitString.blocksEquiv.symm fun j : Fin t => _)
      (BitString.blocksEquiv.symm fun j : Fin o => _))
      (encodeTableAddress (t + 1) (some (routeRawCode code route).1.length))
  rw [show (routeRawCode code route).1.length = code.1.length from List.length_map _]
  congr 2
  · congr 1
    funext j
    have hg : ∀ w ∈ (code.1.getD j.val (.const false, [])).2, w < n + s := by
      rw [List.getD_eq_getElem?_getD]
      cases h : code.1[j.val]? with
      | none => simp
      | some g => exact gateWires g (List.mem_of_getElem? h)
    rw [movedGate, eval_comp, eval_parallelCircuit, eval_tableGateAtCircuit code fit, eval_id,
      eval_routeGateCircuit _ hg]
    simp only [routeRawCode, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases code.1[j.val]? <;> rfl
  · congr 1
    funext j
    simp only [movedOutput, eval_comp, eval_parallelCircuit, eval_tableOutputCircuit,
      eval_id, routeRawCode, List.getElem?_map]
    exact eval_routeAddressCircuit route _ (fun w hw => outWires w (List.mem_of_getElem? hw))

theorem gateCost_routeCircuitTable_le (n s o m t : ℕ) :
    circuitGateCost (routeCircuitTable n s o m t) ≤
      3 * (t * (circuitTableGateWidth (n + s) + 2 * ((m + t) * (6 * (n + s) + 3)))) +
        3 * (o * ((m + t) * (6 * (n + s) + 3))) + 1 := by
  have hId : circuitGateCost (Circuit.id Boolean.signature ((n + s) * (m + t))) = 0 := rfl
  have hg (j : Fin t) :
      circuitGateCost (movedGate n s o m t j) ≤
        circuitTableGateWidth (n + s) + 2 * ((m + t) * (6 * (n + s) + 3)) := by
    simp only [movedGate, circuitGateCost_comp, gateCost_parallelCircuit, hId, Nat.add_zero]
    exact Nat.add_le_add (gateCost_tableGateAtCircuit_le _ _ _ _) (gateCost_routeGateCircuit_le _ _)
  have ho (j : Fin o) : circuitGateCost (movedOutput n s o m t j) ≤ (m + t) * (6 * (n + s) + 3) := by
    simp only [movedOutput, circuitGateCost_comp, gateCost_parallelCircuit, tableOutputCircuit, hId,
      circuitGateCost_wiring, Nat.zero_add]
    exact gateCost_routeAddressCircuit_le _ _
  have hc : circuitGateCost (resizedCount n s o m t) ≤ 1 := by
    simpa only [resizedCount, circuitGateCost_mapInputs, circuitGateCost_comp, tableCountCircuit,
      circuitGateCost_wiring, Nat.zero_add] using gateCost_resizeCircuit_le (s + 1) (t + 1)
  simp only [routeCircuitTable, circuitGateCost_append]
  exact Nat.add_le_add (Nat.add_le_add (gateCost_appendFamily_le _ hg) (gateCost_appendFamily_le _ ho)) hc

end Obfuscation.Compiler

end
