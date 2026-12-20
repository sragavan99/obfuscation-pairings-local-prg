module

public import Obfuscation.Lib.CompilerProof.TableSplice
public import Obfuscation.Lib.CompilerProof.CodecBounds

public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits

private theorem resize_address {src out : ℕ} (addr : Option ℕ) (fit : ∀ i, addr = some i → i < src) :
    (resize (encodeTableAddress src addr) : def_bits out) = encodeTableAddress out addr := by
  funext j
  unfold resize
  split
  · rfl
  · have neq : addr ≠ some j.val := fun h => ‹¬j.val < src› (fit _ h)
    simp [encodeTableAddress, neq]

private theorem length_code_outputs {n o : ℕ} (c : def_circuit n o) : c.code.2.length = o := by
  simp [Circuit.code]

private def rightWireRouteAt (n m s t o : ℕ)
    (inputRoute : Fin m → def_circuit (countedTableWidth n s o) (n + (s + t))) (i : Fin (m + t)) :
    def_circuit (countedTableWidth n s o) (n + (s + t)) :=
  if h : i.val < m then inputRoute ⟨i.val, h⟩
  else (shiftAddressCircuit (s + 1) (n + (s + t)) (n + (i.val - m))).comp (tableCountCircuit n s o)

private def rightWireRouting (n m s t o : ℕ)
    (inputRoute : Fin m → def_circuit (countedTableWidth n s o) (n + (s + t))) :
    def_circuit (countedTableWidth n s o) ((m + t) * (n + (s + t))) :=
  Circuit.appendFamily (rightWireRouteAt n m s t o inputRoute)

private theorem eval_rightWireRouting {n m s t o : ℕ}
    (inputRoute : Fin m → def_circuit (countedTableWidth n s o) (n + (s + t)))
    (L : RawCode) (fit : L.1.length ≤ s) (route : ℕ → ℕ)
    (hInput : ∀ j : Fin m, evalCircuit (inputRoute j) (encodeCountedCircuitTable n s o L) =
      encodeTableAddress (n + (s + t)) (some (route j.val)))
    (hInternal : ∀ j, m ≤ j → route j = n + L.1.length + (j - m)) :
    evalCircuit (rightWireRouting n m s t o inputRoute) (encodeCountedCircuitTable n s o L) =
      encodeAddressRouting (m + t) (n + (s + t)) route := by
  rw [rightWireRouting, eval_appendFamily, encodeAddressRouting]
  congr 1
  funext j
  rw [rightWireRouteAt]
  split
  · exact hInput _
  · rw [eval_comp, eval_tableCountCircuit, eval_shiftAddressCircuit (by omega),
      hInternal _ (by omega)]
    congr 2
    omega

private theorem gateCost_rightWireRouting_le {n m s t o bound : ℕ}
    (inputRoute : Fin m → def_circuit (countedTableWidth n s o) (n + (s + t)))
    (hInput : ∀ j, circuitGateCost (inputRoute j) ≤ bound) (hBound : 1 ≤ bound) :
    circuitGateCost (rightWireRouting n m s t o inputRoute) ≤ 3 * ((m + t) * bound) := by
  apply gateCost_appendFamily_le
  intro j
  rw [rightWireRouteAt]
  split
  · exact hInput _
  · simpa [gateCost_shiftAddressCircuit] using hBound

private def appendInputRoute (n s t o : ℕ) (j : Fin n) :
    def_circuit (countedTableWidth n s o) (n + (s + t)) :=
  literal (encodeTableAddress (n + (s + t)) (some j.val))

private theorem eval_appendWireRouting {n s t o : ℕ} (L : RawCode) (fit : L.1.length ≤ s) :
    evalCircuit (rightWireRouting n n s t o (appendInputRoute n s t o)) (encodeCountedCircuitTable n s o L) =
      encodeAddressRouting (n + t) (n + (s + t)) (Circuit.shiftCodeWire n L.1.length) := by
  apply eval_rightWireRouting _ L fit
  · intro j
    rw [appendInputRoute, eval_literal, Circuit.shiftCodeWire, ite_eq_left j.isLt]
  · intro j hj
    simp only [Circuit.shiftCodeWire, ite_eq_right (Nat.not_lt.mpr hj)]
    omega

private theorem gateCost_appendWireRouting_le (n s t o : ℕ) :
    circuitGateCost (rightWireRouting n n s t o (appendInputRoute n s t o)) ≤
      3 * ((n + t) * (n + (s + t) + 1)) := by
  apply gateCost_rightWireRouting_le
  · intro j
    simp [appendInputRoute]
  · omega

private def compInputRoute (n m s t : ℕ) (j : Fin m) :
    def_circuit (countedTableWidth n s m) (n + (s + t)) :=
  (resizeCircuit (n + s) (n + (s + t))).comp (tableOutputCircuit n s m j)

private theorem eval_compWireRouting {n m s t : ℕ} (c : def_circuit n m) (fit : c.code.1.length ≤ s) :
    evalCircuit (rightWireRouting n m s t m (compInputRoute n m s t))
      (encodeCountedCircuitTable n s m c.code) =
      encodeAddressRouting (m + t) (n + (s + t)) (Circuit.compCodeWire n c.code) := by
  have hout := length_code_outputs c
  apply eval_rightWireRouting _ c.code fit
  · intro j
    rw [compInputRoute, eval_comp, eval_tableOutputCircuit, eval_resizeCircuit,
      resize_address _ (fun i hi => code_output_wires_fit c fit i (List.mem_of_getElem? hi)),
      Circuit.compCodeWire, ite_eq_left (by simpa only [hout] using j.isLt),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · intro j hj
    simp [Circuit.compCodeWire, hout, Nat.not_lt.mpr hj]

private theorem gateCost_compWireRouting_le (n m s t : ℕ) :
    circuitGateCost (rightWireRouting n m s t m (compInputRoute n m s t)) ≤ 3 * (m + t) := by
  have h (j : Fin m) : circuitGateCost (compInputRoute n m s t j) ≤ 1 := by
    simpa [compInputRoute] using gateCost_resizeCircuit_le (n + s) (n + (s + t))
  simpa only [Nat.mul_one] using gateCost_rightWireRouting_le _ h le_rfl

private def assembleCircuitTables (n m s t o p out : ℕ) (outputs : Fin out → Fin (o + p))
    (routing : def_circuit (countedTableWidth n s o) ((m + t) * (n + (s + t)))) :
    def_circuit (countedTableWidth n s o + countedTableWidth m t p) (countedTableWidth n (s + t) out) :=
  let right := (routeCircuitTable m t p n (s + t)).comp
    (((Circuit.id Boolean.signature (countedTableWidth m t p)).mapInputs
      (Fin.natAdd (countedTableWidth n s o))).append
        (routing.mapInputs (Fin.castAdd (countedTableWidth m t p))))
  (spliceCircuitTables n (s + t) o p out outputs).comp
    (((resizeCircuitTable n s o (s + t)).mapInputs (Fin.castAdd (countedTableWidth m t p))).append right)

private theorem eval_assembleCircuitTables {n m s t o p out : ℕ} (outputs : Fin out → Fin (o + p))
    (routing : def_circuit (countedTableWidth n s o) ((m + t) * (n + (s + t))))
    (L : def_circuit n o) (R : def_circuit m p) (fitL : L.code.1.length ≤ s) (fitR : R.code.1.length ≤ t)
    (route : ℕ → ℕ)
    (hroute : evalCircuit routing (encodeCountedCircuitTable n s o L.code) =
      encodeAddressRouting (m + t) (n + (s + t)) route) :
    evalCircuit (assembleCircuitTables n m s t o p out outputs routing)
      (bitsAppend (encodeCountedCircuitTable n s o L.code) (encodeCountedCircuitTable m t p R.code)) =
    let rr := routeRawCode R.code route
    encodeCountedCircuitTable n (s + t) out (L.code.1 ++ rr.1,
      List.ofFn fun j => (L.code.2 ++ rr.2).getD (outputs j).val 0) := by
  let l := encodeCountedCircuitTable n s o L.code
  let r := encodeCountedCircuitTable m t p R.code
  have hleft : bitsAppend l r ∘ Fin.castAdd (countedTableWidth m t p) = l :=
    funext (Fin.append_left _ _)
  have hright : bitsAppend l r ∘ Fin.natAdd (countedTableWidth n s o) = r :=
    funext (Fin.append_right _ _)
  change evalCircuit _ (bitsAppend l r) = _
  rw [assembleCircuitTables, eval_comp, eval_append, eval_comp, eval_append]
  simp only [eval_mapInputs, hleft, hright, eval_id]
  change evalCircuit _ (bitsAppend (evalCircuit _ l)
    (evalCircuit _ (bitsAppend r (evalCircuit routing l)))) = _
  change evalCircuit routing l = _ at hroute
  rw [show evalCircuit (resizeCircuitTable n s o (s + t)) l = _
      from eval_resizeCircuitTable L fitL, hroute]
  rw [show evalCircuit (routeCircuitTable m t p n (s + t))
      (bitsAppend r (encodeAddressRouting (m + t) (n + (s + t)) route)) = _
    from eval_routeCircuitTable R.code route fitR (code_gate_wires_fit R fitR) (code_output_wires_fit R fitR)]
  exact eval_spliceCircuitTables (cap := s + t) outputs L.code (routeRawCode R.code route)
    (fitL.trans (Nat.le_add_right _ _))
    (by simpa [routeRawCode] using fitR.trans (Nat.le_add_left t s))
    (length_code_outputs L) (by simp [routeRawCode, length_code_outputs])

/-- Run the circuits on a shared input and concatenate their output columns. -/
def appendCircuitTables (n s t o p : ℕ) : def_circuit
    (countedTableWidth n s o + countedTableWidth n t p) (countedTableWidth n (s + t) (o + p)) :=
  assembleCircuitTables n n s t o p (o + p) id (rightWireRouting n n s t o (appendInputRoute n s t o))

private theorem ofFn_getD {m : ℕ} (l : List ℕ) (len : l.length = m) :
    List.ofFn (fun j : Fin m => l.getD j.val 0) = l := by
  apply List.ext_getElem?
  intro j
  by_cases h : j < m
  · simp only [List.getElem?_ofFn, dite_eq_left h, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j < l.length), Option.getD_some]
  · simp [h, List.getElem?_eq_none (by omega : l.length ≤ j)]

theorem eval_appendCircuitTables {n s t o p : ℕ} (L : def_circuit n o) (R : def_circuit n p)
    (fitL : L.code.1.length ≤ s) (fitR : R.code.1.length ≤ t) :
    evalCircuit (appendCircuitTables n s t o p)
      (bitsAppend (encodeCountedCircuitTable n s o L.code) (encodeCountedCircuitTable n t p R.code)) =
    encodeCountedCircuitTable n (s + t) (o + p) (L.append R).code := by
  rw [appendCircuitTables, eval_assembleCircuitTables _ _ L R fitL fitR _ (eval_appendWireRouting L.code fitL),
    Circuit.code_append]
  dsimp only [routeRawCode, Circuit.appendCode, id]
  rw [ofFn_getD _ (by simp [length_code_outputs])]

/-- Apply the second circuit to the outputs of the first, retaining both gate lists. -/
def compCircuitTables (n m p s t : ℕ) : def_circuit
    (countedTableWidth n s m + countedTableWidth m t p) (countedTableWidth n (s + t) p) :=
  assembleCircuitTables n m s t m p p (Fin.natAdd m) (rightWireRouting n m s t m (compInputRoute n m s t))

theorem eval_compCircuitTables {n m p s t : ℕ} (L : def_circuit n m) (R : def_circuit m p)
    (fitL : L.code.1.length ≤ s) (fitR : R.code.1.length ≤ t) :
    evalCircuit (compCircuitTables n m p s t)
      (bitsAppend (encodeCountedCircuitTable n s m L.code) (encodeCountedCircuitTable m t p R.code)) =
    encodeCountedCircuitTable n (s + t) p (R.comp L).code := by
  rw [compCircuitTables, eval_assembleCircuitTables _ _ L R fitL fitR _ (eval_compWireRouting L fitL),
    Circuit.code_comp]
  dsimp only [routeRawCode, Circuit.compCode]
  congr 2
  have hroute : (fun j : Fin p => (L.code.2 ++ R.code.2.map (Circuit.compCodeWire n L.code)).getD
      (Fin.natAdd m j).val 0) = fun j : Fin p => (R.code.2.map (Circuit.compCodeWire n L.code)).getD j.val 0 := by
    funext j
    have hj : L.code.2.length ≤ m + j.val := by rw [length_code_outputs]; omega
    simp only [List.getD_eq_getElem?_getD, Fin.val_natAdd,
      List.getElem?_append_right hj, length_code_outputs, Nat.add_sub_cancel_left]
  rw [hroute, ofFn_getD _ (by simp [length_code_outputs])]

private theorem le_square_of_pos {M : ℕ} (hM : 1 ≤ M) : M ≤ M ^ 2 := by
  simpa only [pow_one] using Nat.pow_le_pow_right hM (by decide : 1 ≤ 2)

private theorem square_le_cube_of_pos {M : ℕ} (hM : 1 ≤ M) : M ^ 2 ≤ M ^ 3 :=
  Nat.pow_le_pow_right hM (by decide : 2 ≤ 3)

theorem gateCost_literalCircuitTable_le_polynomial {M n o : ℕ} (hM : 1 ≤ M) (hwidth : n + o ≤ M) :
    circuitGateCost (literalCircuitTable n o) ≤ 15 * M ^ 3 := by
  have ho : o ≤ M := by omega
  have hM₂ := le_square_of_pos hM
  have hM₃ := square_le_cube_of_pos hM
  have hgate : 2 + ((n + o) + (n + o)) ≤ 4 * M := by omega
  calc
    _ ≤ _ := gateCost_literalCircuitTable_le n o
    _ ≤ 3 * (M * (4 * M)) + M * M + (M + 1) := by gcongr
    _ ≤ _ := by nlinarith only [hM, hM₂, hM₃]

private theorem gateCost_spliceCircuitTables_le_polynomial {M n cap o p out : ℕ}
    (outputs : Fin out → Fin (o + p)) (hM : 1 ≤ M) (hwidth : n + cap ≤ M) :
    circuitGateCost (spliceCircuitTables n cap o p out outputs) ≤ 111 * M ^ 3 := by
  have hcap : cap ≤ M := by omega
  have hGate : circuitTableGateWidth (n + cap) ≤ 5 * M := by
    dsimp only [circuitTableGateWidth]
    omega
  have hCount : cap + 1 ≤ 2 * M := by omega
  have hScan : 6 * (cap + 1) + 3 ≤ 15 * M := by omega
  have hM₂ := le_square_of_pos hM
  have hM₃ := square_le_cube_of_pos hM
  calc
    _ ≤ _ := gateCost_spliceCircuitTables_le _ _ _ _ _ outputs
    _ ≤ (M * (5 * M)) * (15 * M) + ((2 * M) * (15 * M) + 3 * (2 * M)) := by
      gcongr
    _ ≤ _ := by nlinarith only [hM₂, hM₃]

private theorem gateCost_assembleCircuitTables_le_polynomial {M n m s t o p out : ℕ}
    (outputs : Fin out → Fin (o + p))
    (routing : def_circuit (countedTableWidth n s o) ((m + t) * (n + (s + t))))
    (hM : 1 ≤ M) (hLeft : n + (s + t) ≤ M) (hRight : m + t ≤ M)
    (ho : o ≤ M) (hp : p ≤ M) (hRouting : circuitGateCost routing ≤ 6 * M ^ 3) :
    circuitGateCost (assembleCircuitTables n m s t o p out outputs routing) ≤ 400 * M ^ 3 := by
  simp only [assembleCircuitTables, circuitGateCost_comp, circuitGateCost_append,
    circuitGateCost_mapInputs, show ∀ n, circuitGateCost (Circuit.id Boolean.signature n) = 0 from fun _ => rfl,
    Nat.zero_add]
  have hl := gateCost_resizeCircuitTable_le_polynomial hM (by omega : n + s ≤ M) hLeft ho
  have hr := gateCost_routeCircuitTable_le_polynomial hM hRight hLeft hp
  have hs := gateCost_spliceCircuitTables_le_polynomial outputs hM hLeft
  omega

theorem gateCost_appendCircuitTables_le_polynomial {M n s t o p : ℕ} (hM : 1 ≤ M)
    (hWidth : n + (s + t) ≤ M) (ho : o ≤ M) (hp : p ≤ M) :
    circuitGateCost (appendCircuitTables n s t o p) ≤ 400 * M ^ 3 := by
  have hRight : n + t ≤ M := by omega
  have hWidth' : n + (s + t) + 1 ≤ 2 * M := by omega
  rw [appendCircuitTables]
  apply gateCost_assembleCircuitTables_le_polynomial id _ hM hWidth hRight ho hp
  have hM₃ := square_le_cube_of_pos hM
  calc
    _ ≤ _ := gateCost_appendWireRouting_le n s t o
    _ ≤ 3 * (M * (2 * M)) := by gcongr
    _ ≤ _ := by nlinarith only [hM₃]

theorem gateCost_compCircuitTables_le_polynomial {M n m p s t : ℕ} (hM : 1 ≤ M)
    (hLeft : n + (s + t) ≤ M) (hRight : m + t ≤ M) (hp : p ≤ M) :
    circuitGateCost (compCircuitTables n m p s t) ≤ 400 * M ^ 3 := by
  rw [compCircuitTables]
  apply gateCost_assembleCircuitTables_le_polynomial _ _ hM hLeft hRight (by omega) hp
  have hM₂ := le_square_of_pos hM
  have hM₃ := square_le_cube_of_pos hM
  exact (gateCost_compWireRouting_le _ _ _ _).trans (by omega)

end Obfuscation.Compiler

end
