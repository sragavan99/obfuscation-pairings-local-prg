module

public import Obfuscation.Lib.CompilerProof.LevelEvaluation
public import Obfuscation.Lib.CompilerPuncturePath
public import Obfuscation.Lib.CompilerExpansionCircuits

@[expose] public section

namespace Obfuscation.Compiler

open Cslib.Circuits

private abbrev TapeState (k : ℕ) := def_bits k × Bool

private def stateWord {i k : ℕ} (x : def_bits i) (state : TapeState k) :
    def_bits (i + (k + 1)) :=
  bitsAppend x (bitsAppend state.1 (fun _ : Fin 1 => state.2))

private theorem state_data {i k : ℕ} (x : def_bits i) (state : TapeState k) :
    evalCircuit (inputs 0 (by omega) : def_circuit (i + (k + 1)) i) (stateWord x state) = x := by
  funext j
  simpa only [evalCircuit, inputs, Circuit.eval_wiring, Nat.zero_add, stateWord, Function.comp_def,
    bitsAppend, Fin.castAdd, Fin.castLE] using Fin.append_left x _ j

private theorem state_seed {i k : ℕ} (x : def_bits i) (state : TapeState k) :
    evalCircuit (inputs i (by omega) : def_circuit (i + (k + 1)) k)
      (stateWord x state) = state.1 := by
  funext j
  change bitsAppend x (bitsAppend state.1 _) (Fin.natAdd i (Fin.castAdd 1 j)) = _
  simp only [bitsAppend, Fin.append_right, Fin.append_left]

private theorem state_flag {i k : ℕ} (x : def_bits i) (state : TapeState k) :
    stateWord x state ⟨i + k, by omega⟩ = state.2 := by
  change bitsAppend x (bitsAppend state.1 _) (Fin.natAdd i (Fin.natAdd k 0)) = _
  simp only [bitsAppend, Fin.append_right]

private theorem state_bit {i k : ℕ} (x : def_bits i) (state : TapeState k) (j : Fin i) :
    stateWord x state ⟨j.val, by have := j.isLt; omega⟩ = x j :=
  Fin.append_left x _ j

private theorem child_false_apply {k : ℕ} (both : def_bits (2 * k)) (j : Fin k) :
    child both false j = both ⟨j.val, by have := j.isLt; omega⟩ := by
  change both (finProdFinEquiv (0, j)) = _
  congr 1

private theorem child_true_apply {k : ℕ} (both : def_bits (2 * k)) (j : Fin k) :
    child both true j = both ⟨k + j.val, by have := j.isLt; omega⟩ := by
  change both (finProdFinEquiv (1, j)) = _
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv_apply_val, Nat.add_comm]

private def childSelector (k : ℕ) : def_circuit (1 + 2 * k) k :=
  (Boolean.muxCircuit k).comp ((inputs 0 (by omega)).append
    ((inputs (1 + k) (by omega)).append (inputs 1 (by omega))))

private theorem eval_childSelector {k : ℕ} (b : Bool) (both : def_bits (2 * k)) :
    evalCircuit (childSelector k) (bitsAppend (fun _ : Fin 1 => b) both) = child both b := by
  have hControl :
      evalCircuit (inputs 0 (by omega) : def_circuit (1 + 2 * k) 1)
        (bitsAppend (fun _ : Fin 1 => b) both) = (fun _ : Fin 1 => b) := by
    funext j
    simpa only [evalCircuit, inputs, Circuit.eval_wiring, Nat.zero_add, Function.comp_def,
      bitsAppend, Fin.castAdd, Fin.castLE] using (Fin.append_left (fun _ : Fin 1 => b) both j)
  have hRight :
      evalCircuit (inputs (1 + k) (by omega) : def_circuit (1 + 2 * k) k)
        (bitsAppend (fun _ : Fin 1 => b) both) = child both true := by
    funext j
    rw [child_true_apply]
    simpa only [evalCircuit, inputs, Circuit.eval_wiring, Nat.add_assoc, Function.comp_def,
      bitsAppend, Fin.natAdd] using
        (Fin.append_right (fun _ : Fin 1 => b) both ⟨k + j.val, by have := j.isLt; omega⟩)
  have hLeft :
      evalCircuit (inputs 1 (by omega) : def_circuit (1 + 2 * k) k)
        (bitsAppend (fun _ : Fin 1 => b) both) = child both false := by
    funext j
    rw [child_false_apply]
    exact Fin.append_right (fun _ : Fin 1 => b) both ⟨j.val, by have := j.isLt; omega⟩
  unfold childSelector
  rw [eval_comp, eval_append, eval_append, hControl, hRight, hLeft]
  change (Boolean.muxCircuit k).eval Boolean.interpretation _ = _
  rw [Boolean.eval_muxCircuit]
  cases b <;> rfl

private def advanceSeed {k i : ℕ} (G : def_gen k) (wirings : Fin (i + 1) → def_bits G.wiringWidth)
    (x : def_bits i) (seed : def_bits k) (j : Fin i) : def_bits k :=
  child (evalCircuit (Generator.fixedStep G (wirings j.castSucc)) seed) (x j)

private def advanceTape {k i : ℕ} (G : def_gen k) (key : TapeKey k G.wiringWidth i)
    (x : def_bits i) (state : TapeState k) (j : Fin i) : TapeState k :=
  (if state.2 && (x j != key.hole j) then key.siblings j
    else advanceSeed G key.wirings x state.1 j,
   state.2 && (x j == key.hole j))

private theorem eval_stepCircuit {k i : ℕ} (G : def_gen k) (key : TapeKey k G.wiringWidth i)
    (x : def_bits i) (state : TapeState k) (j : Fin i) :
    evalCircuit (key.stepCircuit G j) (stateWord x state) =
      stateWord x (advanceTape G key x state j) := by
  let inputBit : Formula Boolean.signature (i + (k + 1)) := .input ⟨j.val, by
    have := j.isLt
    omega⟩
  let prefixFlag : Formula Boolean.signature (i + (k + 1)) := .input ⟨i + k, by omega⟩
  let differs := if key.hole j then inputBit.not else inputBit
  let pair : def_circuit (i + (k + 1)) (2 * k) :=
    (Generator.fixedStep G (key.wirings j.castSucc)).comp (inputs i (by omega))
  let next := (childSelector k).comp (inputBit.toCircuit.append pair)
  have hBit : evalCircuit inputBit.toCircuit (stateWord x state) = fun _ => x j := by
    funext b
    rw [Subsingleton.elim b (0 : Fin 1)]
    simp only [evalCircuit, Formula.eval_toCircuit, inputBit, Formula.eval_input]
    exact state_bit x state j
  have hd : differs.eval Boolean.interpretation (stateWord x state) = (x j != key.hole j) := by
    simp only [differs]
    split <;> rename_i h <;> simp_all [inputBit, state_bit]
  have hFirst : evalCircuit (prefixFlag.and differs).toCircuit (stateWord x state) 0 =
      (state.2 && (x j != key.hole j)) := by
    simp [evalCircuit, prefixFlag, state_flag, hd]
  have hStill : evalCircuit (prefixFlag.and differs.not).toCircuit (stateWord x state) =
      fun _ => state.2 && (x j == key.hole j) := by
    funext b
    rw [Subsingleton.elim b (0 : Fin 1)]
    simp only [evalCircuit, Formula.eval_toCircuit, Formula.eval_and, Formula.eval_not,
      prefixFlag, Formula.eval_input, state_flag, hd]
    cases x j <;> cases key.hole j <;> rfl
  have hPair : evalCircuit pair (stateWord x state) =
      evalCircuit (Generator.fixedStep G (key.wirings j.castSucc)) state.1 := by
    rw [show pair = (Generator.fixedStep G (key.wirings j.castSucc)).comp (inputs i (by omega)) from rfl,
      eval_comp, state_seed]
  have hNext : evalCircuit next (stateWord x state) = advanceSeed G key.wirings x state.1 j := by
    unfold next
    rw [eval_comp, eval_append, hBit, hPair, eval_childSelector]
    rfl
  change evalCircuit ((inputs 0 (by omega) : def_circuit (i + (k + 1)) i).append
    ((select (prefixFlag.and differs).toCircuit next (literal (key.siblings j))).append
      (prefixFlag.and differs.not).toCircuit)) (stateWord x state) = _
  simp only [eval_append]
  rw [state_data, eval_select_bits, hFirst, hStill, eval_literal, hNext]
  rfl

private def pathPrefix {α : Type} {i : ℕ} (f : α → Fin i → α) (initial : α)
    (m : ℕ) (room : m ≤ i) : α :=
  Fin.foldl m (fun state j => f state ⟨j.val, j.isLt.trans_le room⟩) initial

private theorem pathPrefix_full {α : Type} {i : ℕ} (f : α → Fin i → α) (initial : α) :
    pathPrefix f initial i le_rfl = Fin.foldl i f initial := by
  rfl

private theorem pathPrefix_step {α : Type} {i : ℕ} (f : α → Fin i → α) (initial : α)
    (m : ℕ) (room : m + 1 ≤ i) :
    pathPrefix f initial (m + 1) room =
      f (pathPrefix f initial m (by omega)) ⟨m, by omega⟩ := by
  simp only [pathPrefix, Fin.foldl_succ_last]
  rfl

private def recordSibling {k i : ℕ} (G : def_gen k)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (hole : def_bits i)
    (state : PunctureState k i) (j : Fin i) : PunctureState k i :=
  punctureRoute hole j state.2
    (evalCircuit (Generator.fixedStep G (wirings j.castSucc)) state.1)

private theorem recorded_seed {k i : ℕ} (G : def_gen k)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (hole : def_bits i)
    (state : PunctureState k i) (m : ℕ) (room : m ≤ i) :
    (pathPrefix (recordSibling G wirings hole) state m room).1 =
      pathPrefix (advanceSeed G wirings hole) state.1 m room := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pathPrefix_step, pathPrefix_step]
    change advanceSeed G wirings hole (pathPrefix (recordSibling G wirings hole) state m _).1 _ =
      advanceSeed G wirings hole (pathPrefix (advanceSeed G wirings hole) state.1 m _) _
    rw [ih (by omega)]

private theorem recorded_sibling {k i : ℕ} (G : def_gen k)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (hole : def_bits i)
    (state : PunctureState k i) (j : Fin i) (m : ℕ) (room : m ≤ i) (depth : j.val < m) :
    (pathPrefix (recordSibling G wirings hole) state m room).2 j =
      child (evalCircuit (Generator.fixedStep G (wirings j.castSucc))
        (pathPrefix (advanceSeed G wirings hole) state.1 j.val (by omega))) (!(hole j)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [pathPrefix_step]
    let index : Fin i := ⟨m, by omega⟩
    change Function.update (pathPrefix (recordSibling G wirings hole) state m _).2 index _ j = _
    by_cases hit : j = index
    · rw [hit, Function.update_self, recorded_seed]
    · rw [Function.update_of_ne hit]
      exact ih (by omega) (by
        have : j.val ≠ m := fun eq => hit (Fin.ext eq)
        omega)

private theorem puncture_sibling {k i : ℕ} (G : def_gen k)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (hole : def_bits i)
    (root : def_bits k) (j : Fin i) :
    ((TapeKey.regular root wirings).puncture G hole rfl).siblings j =
      child (evalCircuit (Generator.fixedStep G (wirings j.castSucc))
        (pathPrefix (advanceSeed G wirings hole) root j.val (by omega))) (!(hole j)) := by
  have h := recorded_sibling G wirings hole (root, fun _ _ => false) j i le_rfl j.isLt
  rw [pathPrefix_full] at h
  exact h

private theorem eval_pathPrefix {k i : ℕ} (G : def_gen k) (key : TapeKey k G.wiringWidth i)
    (x : def_bits i) (m : ℕ) (room : m ≤ i) :
    let init := (Circuit.id Boolean.signature i).append
      ((literal key.root).append (literal (fun _ : Fin 1 => key.punctured)))
    evalCircuit (pathPrefix (fun acc j => (key.stepCircuit G j).comp acc) init m room) x =
      stateWord x (pathPrefix (advanceTape G key x) (key.root, key.punctured) m room) := by
  dsimp only
  induction m with
  | zero => simp [pathPrefix, eval_literal, stateWord]
  | succ m ih =>
    rw [pathPrefix_step, pathPrefix_step, eval_comp, ih (by omega), eval_stepCircuit]

private theorem eval_tapeCircuit {k i : ℕ} (G : def_gen k) (key : TapeKey k G.wiringWidth i)
    (x : def_bits i) (R : ℕ) :
    let state := pathPrefix (advanceTape G key x) (key.root, key.punctured) i le_rfl
    evalCircuit (key.circuit G R) x = if state.2 then fun _ => false
      else expand G (key.wirings (Fin.last i)) R state.1 := by
  dsimp only
  have path := eval_pathPrefix G key x i le_rfl
  dsimp only at path
  simp only [pathPrefix_full] at path ⊢
  unfold TapeKey.circuit
  rw [eval_comp, path, eval_select_bits, eval_literal, eval_comp, state_seed]
  change (if stateWord (k := k) x _ ⟨i + k, by omega⟩ = true then _ else _) = _
  rw [state_flag]
  rfl

private theorem prefix_seed_eq {k i : ℕ} (G : def_gen k)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (x hole : def_bits i) (root : def_bits k)
    (m : ℕ) (room : m ≤ i) (same : ∀ j : Fin i, j.val < m → x j = hole j) :
    pathPrefix (advanceSeed G wirings x) root m room =
      pathPrefix (advanceSeed G wirings hole) root m room := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pathPrefix_step, pathPrefix_step, ih (by omega) (fun j hj => same j (by omega))]
    unfold advanceSeed
    rw [same _ (by simp)]

private theorem puncture_state {k i : ℕ} (G : def_gen k)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (x hole : def_bits i)
    (root : def_bits k) (m : ℕ) (room : m ≤ i) :
    let key := (TapeKey.regular root wirings).puncture G hole rfl
    let state := pathPrefix (advanceTape G key x) (key.root, key.punctured) m room
    (state.2 = true ↔ ∀ j : Fin i, j.val < m → x j = hole j) ∧
      (state.2 = false → state.1 = pathPrefix (advanceSeed G wirings x) root m room) := by
  let key := (TapeKey.regular root wirings).puncture G hole rfl
  let state (m : ℕ) (hm : m ≤ i) :=
    pathPrefix (advanceTape G key x) (key.root, key.punctured) m hm
  change ((state m room).2 = true ↔ _) ∧ ((state m room).2 = false → _)
  induction m with
  | zero =>
    constructor
    · simp [state, pathPrefix, key, TapeKey.puncture]
    · simp [state, pathPrefix, key, TapeKey.puncture]
  | succ m ih =>
    let j : Fin i := ⟨m, by omega⟩
    let prior := state m (by omega)
    have hStep : state (m + 1) room = advanceTape G key x prior j :=
      pathPrefix_step _ _ m room
    have hHole : key.hole = hole := rfl
    have hWirings : key.wirings = wirings := rfl
    have hp := ih (by omega)
    rcases hp with ⟨hprefix, hseed⟩
    change (prior.2 = true ↔ _) at hprefix
    change prior.2 = false → prior.1 = _ at hseed
    simp only [hStep, advanceTape, hHole, hWirings, pathPrefix_step]
    constructor
    · simp only [Bool.and_eq_true, beq_iff_eq, hprefix]
      constructor
      · rintro ⟨same, sameBit⟩ l hl
        by_cases atDepth : l = j
        · rw [atDepth, sameBit]
        · have : l.val ≠ m := fun he => atDepth (Fin.ext he)
          exact same l (by omega)
      · exact fun same => ⟨fun l hl => same l (by omega), same j (by simp [j])⟩
    · intro flag
      by_cases same : prior.2 = true
      · have differ : x j ≠ hole j := by simpa [same] using flag
        have priorMatch := prefix_seed_eq G wirings x hole root m
          (by omega) (hprefix.mp same)
        have hBit : x j = !(hole j) := by
          cases hx : x j <;> cases hy : hole j <;> simp_all
        change (if prior.2 && (x j != hole j) then key.siblings j
          else advanceSeed G wirings x prior.1 j) = _
        rw [same, Bool.true_and, bne_iff_ne.mpr differ, ite_eq_left rfl]
        change ((TapeKey.regular root wirings).puncture G hole rfl).siblings j =
          advanceSeed G wirings x (pathPrefix (advanceSeed G wirings x) root m _) j
        rw [puncture_sibling, advanceSeed, priorMatch, hBit]
      · have hf : prior.2 = false := Bool.eq_false_iff.mpr same
        change (if prior.2 && (x j != hole j) then key.siblings j
          else advanceSeed G wirings x prior.1 j) = _
        simp only [hf, Bool.false_and, Bool.false_eq_true, ite_false, hseed hf]
        rfl

/-- Puncturing preserves the tape at every other input and supplies zero at the hole. -/
theorem eval_tape_punctured {k i : ℕ} (G : def_gen k) (root : def_bits k)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (hole x : def_bits i) (R : ℕ) :
    evalCircuit (((TapeKey.regular root wirings).puncture G hole rfl).circuit G R) x =
      if x = hole then (fun _ => false)
      else evalCircuit ((TapeKey.regular root wirings).circuit G R) x := by
  let key := (TapeKey.regular root wirings).puncture G hole rfl
  let state := pathPrefix (advanceTape G key x) (key.root, key.punctured) i le_rfl
  have h := puncture_state G wirings x hole root i le_rfl
  change (state.2 = true ↔ _) ∧ (state.2 = false → _) at h
  have hWirings : key.wirings = wirings := rfl
  change evalCircuit (key.circuit G R) x = _
  rw [eval_tapeCircuit]
  change (if state.2 then _ else expand G (key.wirings (Fin.last i)) R state.1) = _
  by_cases equal : x = hole
  · rw [ite_eq_left equal, ite_eq_left (h.1.mpr (fun j _ => congrFun equal j))]
  · have hf : state.2 = false := Bool.eq_false_iff.mpr (fun flag =>
      equal (funext fun j => h.1.mp flag j j.isLt))
    rw [ite_eq_right equal, ite_eq_right (by rw [hf]; decide), hWirings, h.2 hf, pathPrefix_full,
      eval_regularTape_circuit]
    have advance_eq (seed : def_bits k) (j : Fin i) :
        advanceSeed G wirings x seed j =
          child (evalCircuit G.step (bitsAppend (wirings j.castSucc) seed)) (x j) := by
      rw [advanceSeed, eval_fixedStep]
    exact congrArg (fun step => expand G (wirings (Fin.last i)) R (Fin.foldl i step root))
      (funext fun seed => funext (advance_eq seed))

theorem eval_tape_punctured_away {k i : ℕ} (G : def_gen k) (root : def_bits k)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (hole x : def_bits i) (R : ℕ)
    (different : x ≠ hole) :
    evalCircuit (((TapeKey.regular root wirings).puncture G hole rfl).circuit G R) x =
      evalCircuit ((TapeKey.regular root wirings).circuit G R) x := by
  rw [eval_tape_punctured, ite_eq_right different]

end Obfuscation.Compiler

end
