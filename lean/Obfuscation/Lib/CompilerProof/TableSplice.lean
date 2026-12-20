module

public import Obfuscation.Lib.CompilerProof.TableCodeCombinators

public section

namespace Obfuscation.Compiler

open Cslib Cslib.Circuits

/-- Move a one-hot bit ahead by the specified offset, discarding out-of-range bits. -/
def shiftAddressCircuit (src out shift : ℕ) : def_circuit src out :=
  ((Circuit.id Boolean.signature src).append (literal (fun _ : Fin 1 => false))).comapOutputs
    (fun j => if h : shift ≤ j.val ∧ j.val - shift < src
      then Fin.castAdd 1 ⟨j.val - shift, h.2⟩
      else Fin.last src)

theorem eval_shiftAddressCircuit {src out shift k : ℕ} (fit : k < src) :
    evalCircuit (shiftAddressCircuit src out shift) (encodeTableAddress src (some k)) =
      encodeTableAddress out (some (k + shift)) := by
  rw [shiftAddressCircuit, eval_comapOutputs, eval_append, eval_literal, eval_id]
  funext j
  simp only [Function.comp_apply]
  split
  · rw [bitsAppend, Fin.append_left]
    apply Bool.eq_iff_iff.mpr
    simp only [encodeTableAddress, Option.some.injEq, decide_eq_true_eq]
    omega
  · rw [show Fin.last src = Fin.natAdd src (0 : Fin 1) from rfl, bitsAppend, Fin.append_right]
    simp only [encodeTableAddress, Option.some.injEq, Bool.false_eq, decide_eq_false_iff_not]
    omega

theorem gateCost_shiftAddressCircuit (src out shift : ℕ) :
    circuitGateCost (shiftAddressCircuit src out shift) = 1 := by
  simp [shiftAddressCircuit, show circuitGateCost (Circuit.id Boolean.signature src) = 0 from rfl]

private theorem eval_leftInput {a b w : ℕ} (C : def_circuit a w) (x : def_bits a) (y : def_bits b) :
    evalCircuit (C.mapInputs (Fin.castAdd b)) (bitsAppend x y) = evalCircuit C x := by
  rw [eval_mapInputs]
  exact congrArg (evalCircuit C) (left_append x y)

private theorem eval_rightInput {a b w : ℕ} (C : def_circuit b w) (x : def_bits a) (y : def_bits b) :
    evalCircuit (C.mapInputs (Fin.natAdd a)) (bitsAppend x y) = evalCircuit C y := by
  rw [eval_mapInputs]
  exact congrArg (evalCircuit C) (right_append x y)

private abbrev spliceInputs (n cap o p : ℕ) : ℕ :=
  countedTableWidth n cap o + countedTableWidth n cap p

private def spliceGateAt (n cap o p : ℕ) (cut : Fin (cap + 1)) (j : Fin cap) :
    def_circuit (spliceInputs n cap o p) (circuitTableGateWidth (n + cap)) :=
  if h : j.val < cut.val then
    (tableGateCircuit n cap o j).mapInputs (Fin.castAdd (countedTableWidth n cap p))
  else
    (tableGateCircuit n cap p ⟨j.val - cut.val, by omega⟩).mapInputs
      (Fin.natAdd (countedTableWidth n cap o))

private theorem eval_spliceGateAt {n cap o p : ℕ} (L R : RawCode) (cut : Fin (cap + 1))
    (hcut : cut.val = L.1.length) (j : Fin cap) :
    evalCircuit (spliceGateAt n cap o p cut j)
      (bitsAppend (encodeCountedCircuitTable n cap o L) (encodeCountedCircuitTable n cap p R)) =
    encodeTableGate (n + cap) ((L.1 ++ R.1).getD j.val (.const false, [])) := by
  unfold spliceGateAt
  split
  · rw [eval_leftInput, eval_tableGateCircuit]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j.val < L.1.length)]
  · rw [eval_rightInput, eval_tableGateCircuit]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : L.1.length ≤ j.val), hcut]

private theorem gateCost_spliceGateAt (n cap o p : ℕ) (cut : Fin (cap + 1)) (j : Fin cap) :
    circuitGateCost (spliceGateAt n cap o p cut j) = 0 := by
  unfold spliceGateAt
  split <;> simp

private def spliceOutputAt (n cap o p : ℕ) (j : Fin (o + p)) :
    def_circuit (spliceInputs n cap o p) (n + cap) :=
  Fin.addCases
    (fun i => (tableOutputCircuit n cap o i).mapInputs (Fin.castAdd (countedTableWidth n cap p)))
    (fun i => (tableOutputCircuit n cap p i).mapInputs (Fin.natAdd (countedTableWidth n cap o))) j

private theorem eval_spliceOutputAt {n cap o p : ℕ} (L R : RawCode) (hL : L.2.length = o)
    (j : Fin (o + p)) :
    evalCircuit (spliceOutputAt n cap o p j)
      (bitsAppend (encodeCountedCircuitTable n cap o L) (encodeCountedCircuitTable n cap p R)) =
    encodeTableAddress (n + cap) (L.2 ++ R.2)[j.val]? := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [spliceOutputAt, Fin.addCases_left, eval_leftInput, eval_tableOutputCircuit,
      List.getElem?_append_left (by simp [hL])]
    rfl
  · rw [spliceOutputAt, Fin.addCases_right, eval_rightInput, eval_tableOutputCircuit,
      List.getElem?_append_right (by simp [hL]), Fin.val_natAdd, hL, Nat.add_sub_cancel_left]

private theorem gateCost_spliceOutputAt (n cap o p : ℕ) (j : Fin (o + p)) :
    circuitGateCost (spliceOutputAt n cap o p j) = 0 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp [spliceOutputAt]

private def spliceCountAt (n cap o p : ℕ) (cut : Fin (cap + 1)) :
    def_circuit (spliceInputs n cap o p) (cap + 1) :=
  ((shiftAddressCircuit (cap + 1) (cap + 1) cut.val).comp (tableCountCircuit n cap p)).mapInputs
    (Fin.natAdd (countedTableWidth n cap o))

private theorem eval_spliceCountAt {n cap o p : ℕ} (L R : RawCode) (cut : Fin (cap + 1))
    (hcut : cut.val = L.1.length) (fitR : R.1.length ≤ cap) :
    evalCircuit (spliceCountAt n cap o p cut)
      (bitsAppend (encodeCountedCircuitTable n cap o L) (encodeCountedCircuitTable n cap p R)) =
    encodeTableAddress (cap + 1) (some (L.1 ++ R.1).length) := by
  rw [spliceCountAt, eval_rightInput, eval_comp, eval_tableCountCircuit,
    eval_shiftAddressCircuit (by omega), List.length_append, hcut, Nat.add_comm R.1.length L.1.length]

private theorem gateCost_spliceCountAt (n cap o p : ℕ) (cut : Fin (cap + 1)) :
    circuitGateCost (spliceCountAt n cap o p cut) = 1 := by
  simp [spliceCountAt, gateCost_shiftAddressCircuit]

private def spliceGates (n cap o p : ℕ) : def_circuit (spliceInputs n cap o p)
    (cap * circuitTableGateWidth (n + cap)) :=
  let width := cap * circuitTableGateWidth (n + cap)
  (routeAddressCircuit (cap + 1) width).comp
    (((tableCountCircuit n cap o).mapInputs (Fin.castAdd (countedTableWidth n cap p))).append
      (Circuit.appendFamily fun cut => Circuit.appendFamily (spliceGateAt n cap o p cut)))

private theorem eval_spliceGates {n cap o p : ℕ} (L R : RawCode) (fitL : L.1.length ≤ cap) :
    evalCircuit (spliceGates n cap o p)
      (bitsAppend (encodeCountedCircuitTable n cap o L) (encodeCountedCircuitTable n cap p R)) =
    BitString.blocksEquiv.symm (fun j : Fin cap =>
      encodeTableGate (n + cap) ((L.1 ++ R.1).getD j.val (.const false, []))) := by
  let cut : Fin (cap + 1) := ⟨L.1.length, by omega⟩
  rw [spliceGates, eval_comp, eval_append, eval_leftInput, eval_tableCountCircuit, eval_appendFamily,
    encodeTableAddress_some cut.isLt]
  rw [eval_routeAddressCircuit_oneHot, eval_appendFamily]
  congr 1
  funext j
  exact eval_spliceGateAt L R cut rfl j

private theorem gateCost_spliceGates_le (n cap o p : ℕ) :
    circuitGateCost (spliceGates n cap o p) ≤
      (cap * circuitTableGateWidth (n + cap)) * (6 * (cap + 1) + 3) := by
  unfold spliceGates
  have hFamily : circuitGateCost (Circuit.appendFamily fun cut =>
      Circuit.appendFamily (spliceGateAt n cap o p cut)) ≤ 0 := by
    have h := gateCost_appendFamily_le (fun cut => Circuit.appendFamily (spliceGateAt n cap o p cut))
      (bound := 0) fun cut => by
        simpa using gateCost_appendFamily_le (spliceGateAt n cap o p cut)
          (fun j => (gateCost_spliceGateAt n cap o p cut j).le)
    simpa using h
  simp only [circuitGateCost_comp, circuitGateCost_append, circuitGateCost_mapInputs, gateCost_tableCountCircuit,
    Nat.le_zero.mp hFamily, Nat.add_zero, Nat.zero_add]
  exact gateCost_routeAddressCircuit_le _ _

private def spliceCount (n cap o p : ℕ) : def_circuit (spliceInputs n cap o p) (cap + 1) :=
  (routeAddressCircuit (cap + 1) (cap + 1)).comp
    (((tableCountCircuit n cap o).mapInputs (Fin.castAdd (countedTableWidth n cap p))).append
      (Circuit.appendFamily (spliceCountAt n cap o p)))

private theorem eval_spliceCount {n cap o p : ℕ} (L R : RawCode) (fitL : L.1.length ≤ cap)
    (fitR : R.1.length ≤ cap) :
    evalCircuit (spliceCount n cap o p)
      (bitsAppend (encodeCountedCircuitTable n cap o L) (encodeCountedCircuitTable n cap p R)) =
    encodeTableAddress (cap + 1) (some (L.1 ++ R.1).length) := by
  let cut : Fin (cap + 1) := ⟨L.1.length, by omega⟩
  rw [spliceCount, eval_comp, eval_append, eval_leftInput, eval_tableCountCircuit, eval_appendFamily,
    encodeTableAddress_some cut.isLt, eval_routeAddressCircuit_oneHot]
  exact eval_spliceCountAt L R cut rfl fitR

private theorem gateCost_spliceCount_le (n cap o p : ℕ) :
    circuitGateCost (spliceCount n cap o p) ≤ (cap + 1) * (6 * (cap + 1) + 3) + 3 * (cap + 1) := by
  have hs := gateCost_appendFamily_le (spliceCountAt n cap o p)
    (fun cut => (gateCost_spliceCountAt n cap o p cut).le)
  simp only [Nat.mul_one] at hs
  simp only [spliceCount, circuitGateCost_comp, circuitGateCost_append, circuitGateCost_mapInputs,
    gateCost_tableCountCircuit, Nat.zero_add]
  exact (Nat.add_le_add hs (gateCost_routeAddressCircuit_le _ _)).trans_eq (Nat.add_comm _ _)

/-- Concatenate the active gate rows of two already-renumbered code tables. -/
def spliceCircuitTables (n cap o p out : ℕ) (outputs : Fin out → Fin (o + p)) :
    def_circuit (countedTableWidth n cap o + countedTableWidth n cap p) (countedTableWidth n cap out) :=
  ((spliceGates n cap o p).append (Circuit.appendFamily fun j =>
    spliceOutputAt n cap o p (outputs j))).append (spliceCount n cap o p)

/-- Exact concatenation of the active gate lists, with freely selected output rows. -/
theorem eval_spliceCircuitTables {n cap o p out : ℕ} (outputs : Fin out → Fin (o + p))
    (L R : RawCode) (fitL : L.1.length ≤ cap) (fitR : R.1.length ≤ cap)
    (hL : L.2.length = o) (hR : R.2.length = p) :
    evalCircuit (spliceCircuitTables n cap o p out outputs)
      (bitsAppend (encodeCountedCircuitTable n cap o L) (encodeCountedCircuitTable n cap p R)) =
    encodeCountedCircuitTable n cap out (L.1 ++ R.1, List.ofFn fun j => (L.2 ++ R.2).getD (outputs j).val 0) := by
  rw [spliceCircuitTables, eval_append, eval_append, eval_spliceGates L R fitL, eval_appendFamily,
    eval_spliceCount L R fitL fitR]
  change bitsAppend (bitsAppend _ _) _ =
    bitsAppend (bitsAppend (BitString.blocksEquiv.symm fun j : Fin cap => _)
      (BitString.blocksEquiv.symm fun j : Fin out => _)) _
  congr 2
  congr 1
  funext j
  rw [eval_spliceOutputAt L R hL, List.getElem?_ofFn, dite_eq_left j.isLt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hL, hR]), Option.getD_some]

theorem gateCost_spliceCircuitTables_le (n cap o p out : ℕ) (outputs : Fin out → Fin (o + p)) :
    circuitGateCost (spliceCircuitTables n cap o p out outputs) ≤
      (cap * circuitTableGateWidth (n + cap)) * (6 * (cap + 1) + 3) +
        ((cap + 1) * (6 * (cap + 1) + 3) + 3 * (cap + 1)) := by
  have hOutput : circuitGateCost (Circuit.appendFamily fun j =>
      spliceOutputAt n cap o p (outputs j)) = 0 :=
    Nat.le_zero.mp ((gateCost_appendFamily_le _ (fun j => (gateCost_spliceOutputAt _ _ _ _ (outputs j)).le)).trans_eq (by simp))
  simp only [spliceCircuitTables, circuitGateCost_append, hOutput, Nat.add_zero]
  exact Nat.add_le_add (gateCost_spliceGates_le _ _ _ _) (gateCost_spliceCount_le _ _ _ _)

end Obfuscation.Compiler

end
