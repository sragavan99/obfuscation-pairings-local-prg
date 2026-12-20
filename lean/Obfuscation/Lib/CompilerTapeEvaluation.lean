module

public import Obfuscation.Defs.Compiler.Circuits
public import Obfuscation.Lib.CircuitSize

@[expose] public section

namespace Obfuscation.Compiler

open Cslib.Circuits

@[simp] theorem eval_literal {n o : ℕ} (word : def_bits o) (x : def_bits n) :
    evalCircuit (literal word) x = word := by
  simp [literal]

private theorem eval_select {n w : ℕ} (c : def_circuit n 1) (a b : def_circuit n w)
    (x : def_bits n) :
    evalCircuit (select c a b) x =
      if evalCircuit c x 0 then evalCircuit b x else evalCircuit a x := by
  have control : evalCircuit c x = fun _ => evalCircuit c x 0 :=
    funext fun j => congrArg (evalCircuit c x) (Subsingleton.elim j 0)
  unfold select evalCircuit
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append]
  change (Boolean.muxCircuit w).eval Boolean.interpretation
      (bitsAppend (evalCircuit c x) (bitsAppend (evalCircuit b x) (evalCircuit a x))) = _
  conv_lhs => rw [show evalCircuit c x =
    (fun _ : Fin 1 => evalCircuit c x 0) from control]
  exact Boolean.eval_muxCircuit _ _ _

/-- The child selected by the path bit and its sibling are independent under a uniform
generator challenge. -/
theorem uniformBits_children {k : ℕ} (b : Bool) :
    ((uniformBits (2 * k)).map (fun both => (child both b, child both (!b)))) =
      (uniformBits k).bind (fun next => (uniformBits k).map (fun sibling => (next, sibling))) := by
  let split : def_bits (2 * k) ≃ (def_bits k × def_bits k) :=
    Cslib.BitString.blocksEquiv.trans
      ((finTwoArrowEquiv (def_bits k)).trans
        (if b then Equiv.prodComm _ _ else Equiv.refl _))
  have split_eq : (split : def_bits (2 * k) → def_bits k × def_bits k) =
      fun both => (child both b, child both (!b)) := by
    cases b <;> rfl
  rw [← split_eq]
  exact (Cslib.Probability.PMF.uniformOfFintype_map_equiv split).trans
    (Cslib.Probability.PMF.uniformOfFintype_prod (def_bits k) (def_bits k)).symm

private theorem child_false {k : ℕ} (both : def_bits (2 * k)) (j : Fin k) :
    child both false j = both ⟨j.val, by have := j.isLt; omega⟩ := by
  change both (finProdFinEquiv (0, j)) = _
  congr 1

private theorem child_true {k : ℕ} (both : def_bits (2 * k)) (j : Fin k) :
    child both true j = both ⟨k + j.val, by have := j.isLt; omega⟩ := by
  change both (finProdFinEquiv (1, j)) = _
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv_apply_val, Nat.add_comm]

private def chooseChild (k : ℕ) : def_circuit (1 + 2 * k) k :=
  (Boolean.muxCircuit k).comp ((inputs 0 (by omega)).append
    ((inputs (1 + k) (by omega)).append (inputs 1 (by omega))))

private theorem eval_chooseChild {k : ℕ} (b : Bool) (both : def_bits (2 * k)) :
    evalCircuit (chooseChild k) (bitsAppend (fun _ : Fin 1 => b) both) = child both b := by
  have hControl :
      evalCircuit (inputs 0 (by omega) : def_circuit (1 + 2 * k) 1)
        (bitsAppend (fun _ : Fin 1 => b) both) = (fun _ : Fin 1 => b) := by
    funext j
    simpa only [evalCircuit, inputs, Circuit.eval_wiring, Nat.zero_add, Function.comp_def, bitsAppend, Fin.castAdd, Fin.castLE] using
      (Fin.append_left (fun _ : Fin 1 => b) both j)
  have hRight :
      evalCircuit (inputs (1 + k) (by omega) : def_circuit (1 + 2 * k) k)
        (bitsAppend (fun _ : Fin 1 => b) both) = child both true := by
    funext j
    rw [child_true]
    simpa only [evalCircuit, inputs, Circuit.eval_wiring, Nat.add_assoc, Function.comp_def, bitsAppend, Fin.natAdd] using
      (Fin.append_right (fun _ : Fin 1 => b) both ⟨k + j.val, by have := j.isLt; omega⟩)
  have hLeft :
      evalCircuit (inputs 1 (by omega) : def_circuit (1 + 2 * k) k)
        (bitsAppend (fun _ : Fin 1 => b) both) = child both false := by
    funext j
    rw [child_false]
    exact Fin.append_right (fun _ : Fin 1 => b) both ⟨j.val, by have := j.isLt; omega⟩
  unfold chooseChild evalCircuit
  simp only [Circuit.eval_comp, Circuit.eval_append]
  unfold evalCircuit at hControl hRight hLeft
  rw [hControl, hRight, hLeft, Boolean.eval_muxCircuit]
  cases b <;> rfl

private def stateWord {i k : ℕ} (x : def_bits i) (seed : def_bits k) : def_bits (i + (k + 1)) :=
  bitsAppend x (bitsAppend seed (fun _ : Fin 1 => false))

private theorem eval_state_data {i k : ℕ} (x : def_bits i) (seed : def_bits k) :
    evalCircuit (inputs 0 (by omega) : def_circuit (i + (k + 1)) i) (stateWord x seed) = x := by
  funext j
  simpa only [evalCircuit, inputs, Circuit.eval_wiring, Nat.zero_add, stateWord, Function.comp_def, bitsAppend, Fin.castAdd, Fin.castLE] using
    (Fin.append_left x (bitsAppend seed (fun _ : Fin 1 => false)) j)

private theorem eval_state_seed {i k : ℕ} (x : def_bits i) (seed : def_bits k) :
    evalCircuit (inputs i (by omega) : def_circuit (i + (k + 1)) k) (stateWord x seed) = seed := by
  funext j
  change bitsAppend x (bitsAppend seed _) (Fin.natAdd i (Fin.castAdd 1 j)) = _
  simp only [bitsAppend, Fin.append_right, Fin.append_left]

private theorem state_flag {i k : ℕ} (x : def_bits i) (seed : def_bits k) :
    stateWord x seed ⟨i + k, by omega⟩ = false := by
  change bitsAppend x (bitsAppend seed _) (Fin.natAdd i (Fin.natAdd k 0)) = _
  simp only [bitsAppend, Fin.append_right]

private theorem eval_ordinary_step {k i : ℕ} (G : def_gen k) (key : TapeKey k G.wiringWidth i)
    (x : def_bits i) (seed : def_bits k) (j : Fin i) :
    evalCircuit (key.stepCircuit G j) (stateWord x seed) = stateWord x
      (child (evalCircuit G.step (bitsAppend (key.wirings j.castSucc) seed)) (x j)) := by
  let inputBit : Formula Boolean.signature (i + (k + 1)) :=
    .input ⟨j.val, by have := j.isLt; omega⟩
  let prefixFlag : Formula Boolean.signature (i + (k + 1)) :=
    .input ⟨i + k, by omega⟩
  let differs := if key.hole j then inputBit.not else inputBit
  let pair : def_circuit (i + (k + 1)) (2 * k) :=
    (Generator.fixedStep G (key.wirings j.castSucc)).comp (inputs i (by omega))
  let next := (chooseChild k).comp (inputBit.toCircuit.append pair)
  have hBit : evalCircuit inputBit.toCircuit (stateWord x seed) = fun _ => x j := by
    funext b
    rw [Subsingleton.elim b (0 : Fin 1)]
    simp only [evalCircuit, Formula.eval_toCircuit, inputBit, Formula.eval_input]
    exact Fin.append_left x (bitsAppend seed (fun _ : Fin 1 => false)) j
  have hFirst : evalCircuit (prefixFlag.and differs).toCircuit (stateWord x seed) 0 = false := by
    simp [evalCircuit, prefixFlag, state_flag]
  have hStill : evalCircuit (prefixFlag.and differs.not).toCircuit (stateWord x seed) =
      fun _ => false := by
    funext b
    rw [Subsingleton.elim b (0 : Fin 1)]
    simp [evalCircuit, prefixFlag, state_flag]
  have hPair : evalCircuit pair (stateWord x seed) =
      evalCircuit G.step (bitsAppend (key.wirings j.castSucc) seed) := by
    unfold pair evalCircuit
    rw [Circuit.eval_comp]
    change evalCircuit (Generator.fixedStep G (key.wirings j.castSucc)) (evalCircuit _ _) = _
    rw [eval_state_seed]
    simp [Generator.fixedStep, fixPrefix]
  have hNext : evalCircuit next (stateWord x seed) =
      child (evalCircuit G.step (bitsAppend (key.wirings j.castSucc) seed)) (x j) := by
    unfold next evalCircuit
    rw [Circuit.eval_comp, Circuit.eval_append]
    change evalCircuit (chooseChild k) (bitsAppend (evalCircuit inputBit.toCircuit _)
      (evalCircuit pair _)) = _
    rw [hBit, hPair, eval_chooseChild]
  change evalCircuit ((inputs 0 (by omega) : def_circuit (i + (k + 1)) i).append
    ((select (prefixFlag.and differs).toCircuit next (literal (key.siblings j))).append
      (prefixFlag.and differs.not).toCircuit)) (stateWord x seed) = _
  unfold evalCircuit
  rw [Circuit.eval_append, Circuit.eval_append]
  change bitsAppend (evalCircuit (inputs 0 (by omega) : def_circuit (i + (k + 1)) i) (stateWord x seed))
    (bitsAppend (evalCircuit (select _ _ _) (stateWord x seed))
      (evalCircuit (prefixFlag.and differs.not).toCircuit (stateWord x seed))) = _
  rw [eval_state_data, eval_select, hFirst, hStill]
  simp only [Bool.false_eq_true, ite_false]
  rw [hNext]
  rfl

private theorem eval_path {i k n : ℕ} (G : def_gen k) (key : TapeKey k G.wiringWidth i)
    (x : def_bits i) (index : Fin n → Fin i)
    (init : def_circuit i (i + (k + 1))) (root : def_bits k)
    (hinit : evalCircuit init x = stateWord x root) :
    evalCircuit (Fin.foldl n (fun acc j => (key.stepCircuit G (index j)).comp acc) init) x =
      stateWord x (Fin.foldl n (fun seed j =>
        child (evalCircuit G.step (bitsAppend (key.wirings (index j).castSucc) seed)) (x (index j)))
        root) := by
  induction n with
  | zero => simpa using hinit
  | succ n ih =>
    simp only [Fin.foldl_succ_last, Circuit.eval_comp]
    have step := ih (fun j => index j.castSucc)
    unfold evalCircuit at step
    rw [step]
    exact eval_ordinary_step G key x _ _

/-- An ordinary tape follows the chosen path from the root and expands the last seed. -/
theorem eval_regularTape_circuit {k i : ℕ} (G : def_gen k) (root : def_bits k)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (x : def_bits i) (R : ℕ) :
    evalCircuit ((TapeKey.regular root wirings).circuit G R) x =
      expand G (wirings (Fin.last i)) R
        (Fin.foldl i (fun seed j =>
          child (evalCircuit G.step (bitsAppend (wirings j.castSucc) seed)) (x j)) root) := by
  let key : TapeKey k G.wiringWidth i := TapeKey.regular root wirings
  let init : def_circuit i (i + (k + 1)) :=
    (Circuit.id Boolean.signature i).append
      ((literal root).append (literal fun _ => false))
  have hinit : evalCircuit init x = stateWord x root := by
    simp [init, stateWord]
  have hpath := eval_path G key x id init root hinit
  change evalCircuit ((select _ _ _).comp
    (Fin.foldl i (fun acc j => (key.stepCircuit G (id j)).comp acc) init)) x = _
  simp only [Circuit.eval_comp]
  change evalCircuit (select _ _ _) (evalCircuit _ x) = _
  rw [hpath, eval_select]
  have hflag (seed : def_bits k) :
      evalCircuit (inputs (i + k) (by omega) : def_circuit (i + (k + 1)) 1)
        (stateWord x seed) 0 = false :=
    state_flag x seed
  rw [hflag]
  simp only [Bool.false_eq_true, ite_false, Circuit.eval_comp, eval_state_seed]
  rfl

end Obfuscation.Compiler

end
