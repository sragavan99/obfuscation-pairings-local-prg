module

public import Obfuscation.Lib.CompilerPuncturePath
public import Obfuscation.Lib.CompilerExpansionCircuits
public import Obfuscation.Lib.CompilerTapeEvaluation

@[expose] public section

namespace Obfuscation.Compiler

open Cslib.Circuits Cslib.BitString

/-- Width of the encoded punctured key. -/
abbrev punctureKeyWidth (k w i : ℕ) : ℕ := 1 + i + (i + 1) * (k + w)

/-- Serialize the punctured key, including the public wirings and the zeroed root field. -/
def punctureKeyWord {k w i : ℕ} (hole : def_bits i) (siblings : Fin i → def_bits k)
    (wirings : Fin (i + 1) → def_bits w) : def_bits (punctureKeyWidth k w i) :=
  (⟨true, hole, fun _ => false, siblings, wirings⟩ : TapeKey k w i).encode

private def WireOrConst {n : ℕ} (f : def_bits n → Bool) : Prop :=
  (∃ idx, ∀ x, f x = x idx) ∨ (∃ b, ∀ x, f x = b)

private theorem WireOrConst.const {n : ℕ} (b : Bool) :
    WireOrConst (fun _ : def_bits n => b) :=
  Or.inr ⟨b, fun _ => rfl⟩

private theorem WireOrConst.wire {n : ℕ} (j : Fin n) :
    WireOrConst (fun x : def_bits n => x j) :=
  Or.inl ⟨j, fun _ => rfl⟩

private theorem wireOrConst_circuit {n o : ℕ} (F : def_bits n → def_bits o)
    (h : ∀ j, WireOrConst (fun x => F x j)) :
    ∃ C : def_circuit n o, (∀ x, evalCircuit C x = F x) ∧ circuitGateCost C ≤ o := by
  classical
  have bitCircuits (j : Fin o) : ∃ c : def_circuit n 1,
      (∀ x, evalCircuit c x 0 = F x j) ∧ circuitGateCost c ≤ 1 := by
    rcases h j with ⟨idx, he⟩ | ⟨b, he⟩
    · exact ⟨Circuit.wiring Boolean.signature (fun _ => idx), fun x => (he x).symm, by simp⟩
    · exact ⟨constBitCircuit n b, fun x => (eval_constBitCircuit b x 0).trans (he x).symm,
        by simp⟩
  choose C hEval hCost using bitCircuits
  refine ⟨Circuit.pi C, fun x => ?_, ?_⟩
  · rw [show evalCircuit (Circuit.pi C) x = fun j => evalCircuit (C j) x 0 from Circuit.eval_pi C x]
    exact funext fun j => hEval j x
  · rw [circuitGateCost_pi]
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin o => 1) (fun j _ => hCost j)

private theorem punctureKeyWord_wireOrConst {n k w i : ℕ} (hole : def_bits i)
    (sibs : def_bits n → Fin i → def_bits k)
    (wiring : def_bits n → Fin (i + 1) → def_bits w)
    (hsib : ∀ j p, WireOrConst (fun x => sibs x j p))
    (hwire : ∀ j p, WireOrConst (fun x => wiring x j p)) (p : Fin (punctureKeyWidth k w i)) :
    WireOrConst (fun x => punctureKeyWord hole (sibs x) (wiring x) p) := by
  unfold punctureKeyWord TapeKey.encode
  induction p using Fin.addCases with
  | left p =>
    simp only [bitsAppend, Fin.append_left]
    exact WireOrConst.const _
  | right p =>
    simp only [bitsAppend, Fin.append_right, blocksEquiv_symm_apply]
    let depth := (finProdFinEquiv.symm p).1
    let bit := (finProdFinEquiv.symm p).2
    change WireOrConst (fun x => Fin.append (Fin.cases (fun _ => false) (sibs x) depth)
      (wiring x depth) bit)
    induction bit using Fin.addCases with
    | left bit =>
      simp only [Fin.append_left]
      induction depth using Fin.cases with
      | zero => exact WireOrConst.const false
      | succ j => exact hsib j bit
    | right bit =>
      simp only [Fin.append_right]
      exact hwire depth bit

private abbrev packedStateWidth (k i : ℕ) := k + i * k

private def packState {k i : ℕ} (state : PunctureState k i) : def_bits (packedStateWidth k i) :=
  bitsAppend state.1 (blocksEquiv.symm state.2)

private def unpackState {k i : ℕ} (word : def_bits (packedStateWidth k i)) : PunctureState k i :=
  (bitsLeft word, block (bitsRight word))

@[simp] private theorem unpack_packState {k i : ℕ} (state : PunctureState k i) :
    unpackState (packState state) = state := by
  simp [unpackState, packState]

private def childIndex {k : ℕ} (b : Bool) (j : Fin k) : Fin (2 * k) :=
  finProdFinEquiv (finTwoEquiv.symm b, j)

private theorem child_apply_index {k : ℕ} (word : def_bits (2 * k)) (b : Bool) (j : Fin k) :
    child word b j = word (childIndex b j) := rfl

/-- The post-step state reads the two new children and the unchanged recorded siblings by wiring. -/
private def routeIndices {k i : ℕ} (hole : def_bits i) (j : Fin i) :
    Fin (packedStateWidth k i) → Fin (packedStateWidth k i + 2 * k) :=
  Fin.addCases
    (fun bit => Fin.natAdd (packedStateWidth k i) (childIndex (hole j) bit))
    (fun bit =>
      let (depth, idx) := finProdFinEquiv.symm bit
      if depth = j then Fin.natAdd (packedStateWidth k i) (childIndex (!(hole j)) idx)
      else Fin.castAdd (2 * k) (Fin.natAdd k bit))

private theorem eval_routeIndices {k i : ℕ} (hole : def_bits i) (j : Fin i)
    (state : PunctureState k i) (both : def_bits (2 * k)) :
    evalCircuit (Circuit.wiring Boolean.signature (routeIndices hole j))
        (bitsAppend (packState state) both) =
      packState (punctureRoute hole j state.2 both) := by
  funext p
  induction p using Fin.addCases with
  | left p => simp [routeIndices, packState, punctureRoute, child_apply_index]
  | right p =>
    simp only [Circuit.eval_wiring, Function.comp_apply, routeIndices, Fin.addCases_right,
      packState, bitsAppend, Fin.append_right, blocksEquiv_symm_apply, punctureRoute]
    rcases h : finProdFinEquiv.symm p with ⟨depth, idx⟩
    by_cases eq : depth = j
    · simp [eq, child_apply_index]
    · simp [h, eq, blocksEquiv_symm_apply]

private def punctureStepCircuit {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wiring : def_bits G.wiringWidth) (j : Fin i) :
    def_circuit (packedStateWidth k i) (packedStateWidth k i) :=
  (Circuit.wiring Boolean.signature (routeIndices hole j)).comp
    ((Circuit.id Boolean.signature _).append
      ((Generator.fixedStep G wiring).mapInputs (Fin.castAdd (i * k))))

private theorem eval_punctureStepCircuit {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wiring : def_bits G.wiringWidth) (j : Fin i) (state : PunctureState k i) :
    evalCircuit (punctureStepCircuit G hole wiring j) (packState state) =
      packState (punctureRoute hole j state.2 (evalCircuit (Generator.fixedStep G wiring) state.1)) := by
  simp only [punctureStepCircuit, Circuit.eval_comp, Circuit.eval_append,
    Circuit.eval_mapInputs, Circuit.eval_wiring, Function.comp_id]
  have hp : packState state ∘ Fin.castAdd (i * k) = state.1 :=
    funext fun p => Fin.append_left _ _ p
  rw [hp]
  exact eval_routeIndices hole j state _

private theorem gateCost_fixedStep_le {k : ℕ} (G : def_gen k) (wiring : def_bits G.wiringWidth) :
    circuitGateCost (Generator.fixedStep G wiring) ≤ circuitSize G.step := by
  simp [Generator.fixedStep, fixPrefix, literal, circuitSize_eq_ports_add_gateCost]
  omega

private theorem gateCost_punctureStepCircuit_le {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wiring : def_bits G.wiringWidth) (j : Fin i) :
    circuitGateCost (punctureStepCircuit G hole wiring j) ≤ circuitSize G.step := by
  simpa [punctureStepCircuit] using gateCost_fixedStep_le G wiring

private def punctureSuffixCircuit {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (start : ℕ) :
    def_circuit (packedStateWidth k i) (packedStateWidth k i) :=
  foldPathSuffix (fun C j => (punctureStepCircuit G hole (wirings j.castSucc) j).comp C)
    start (Circuit.id Boolean.signature _)

private theorem eval_punctureSuffixCircuit {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (start : ℕ) (state : PunctureState k i) :
    evalCircuit (punctureSuffixCircuit G hole wirings start) (packState state) =
      packState (puncturePath G hole wirings start state) := by
  apply foldPathSuffix_congr (R := fun (C : def_circuit (packedStateWidth k i) _) s =>
    evalCircuit C (packState state) = packState s) _ _ _ rfl
  intro j _ C s hs
  rw [show evalCircuit ((punctureStepCircuit G hole (wirings j.castSucc) j).comp C)
    (packState state) = evalCircuit (punctureStepCircuit G hole (wirings j.castSucc) j)
      (evalCircuit C (packState state)) from Circuit.eval_comp _ _ _]
  rw [hs, eval_punctureStepCircuit]

private theorem gateCost_punctureSuffixCircuit_le {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (start : ℕ) :
    circuitGateCost (punctureSuffixCircuit G hole wirings start) ≤ i * circuitSize G.step := by
  suffices aux : ∀ count start (C : def_circuit (packedStateWidth k i) (packedStateWidth k i)),
      circuitGateCost (foldPathSteps
        (fun D j => (punctureStepCircuit G hole (wirings j.castSucc) j).comp D) count start C)
        ≤ circuitGateCost C + count * circuitSize G.step by
    exact (aux (i - start) start _).trans
      (by simpa using Nat.mul_le_mul_right (circuitSize G.step) (Nat.sub_le i start))
  intro count
  induction count with
  | zero => simp [foldPathSteps]
  | succ count ih =>
    intro start C
    by_cases hs : start < i
    · rw [foldPathSteps, dite_eq_left hs]
      refine (ih _ _).trans ?_
      rw [circuitGateCost_comp, Nat.add_mul count 1, Nat.one_mul]
      have bound := gateCost_punctureStepCircuit_le G hole (wirings (⟨start, hs⟩ : Fin i).castSucc) ⟨start, hs⟩
      omega
    · rw [foldPathSteps, dite_eq_right hs]
      exact Nat.le_add_right _ _

private theorem gateCost_expandFull {k : ℕ} (step : def_circuit k (2 * k)) (height : ℕ) :
    circuitGateCost (expandFull step height) = (2 ^ height - 1) * circuitGateCost step := by
  induction height with
  | zero => simp [expandFull]
  | succ h ih =>
    simp only [expandFull, circuitGateCost_comapOutputs, circuitGateCost_comp,
      circuitGateCost_append, circuitGateCost_mapInputs, ih, treeNodes_succ, Nat.add_mul, Nat.one_mul,
      Nat.two_mul]
    omega

private theorem gateCost_resizeCircuit_le (n out : ℕ) :
    circuitGateCost (resizeCircuit n out) ≤ 1 := by
  unfold resizeCircuit
  split <;> simp [inputs, literal]

private theorem gateCost_expandCircuit_le {k : ℕ} (G : def_gen k)
    (wiring : def_bits G.wiringWidth) (R : ℕ) :
    circuitGateCost (expandCircuit G wiring R) ≤
      (2 ^ expandHeight k R - 1) * circuitSize G.step + 1 := by
  unfold expandCircuit
  rw [circuitGateCost_comp, gateCost_expandFull]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (gateCost_fixedStep_le G wiring)) (gateCost_resizeCircuit_le _ _)

/-- An ordinary hop retains the challenged wiring, takes both children from the challenge, and
computes the remaining ordinary steps using the independent auxiliary wirings. -/
def punctureHopWord {k i R : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (siblings : Fin i → def_bits k)
    (idealTape : Bool) (randomTape : def_bits R)
    (input : def_bits (G.wiringWidth + 2 * k)) :
    def_bits (punctureKeyWidth k G.wiringWidth i + R) :=
  let state := puncturePath G hole wirings (j.val + 1) (punctureRoute hole j siblings (bitsRight input))
  bitsAppend (punctureKeyWord hole state.2 (Function.update wirings j.castSucc (bitsLeft input)))
    (if idealTape then randomTape else expand G (wirings (Fin.last i)) R state.1)

/-- At the end of the path hybrids, the seed and every sibling are uniform and independent. The
output of the expansion challenge is paired with the key carrying its supplied wiring. -/
def punctureExpansionWord {k w i R : ℕ} (hole : def_bits i) (wirings : Fin (i + 1) → def_bits w)
    (siblings : Fin i → def_bits k) (input : def_bits (w + R)) :
    def_bits (punctureKeyWidth k w i + R) :=
  bitsAppend (punctureKeyWord hole siblings (Function.update wirings (Fin.last i) (bitsLeft input)))
    (bitsRight input)

private theorem update_wiring_wireOrConst {n w i : ℕ} (wirings : Fin (i + 1) → def_bits w)
    (target : Fin (i + 1)) (readWire : Fin w → Fin n) (j : Fin (i + 1)) (p : Fin w) :
    WireOrConst (fun x : def_bits n => (Function.update wirings target (x ∘ readWire)) j p) := by
  by_cases h : j = target
  · subst j
    simpa only [Function.update_self, Function.comp_apply] using WireOrConst.wire (readWire p)
  · simpa only [Function.update_of_ne h] using WireOrConst.const (wirings j p)

theorem exists_punctureExpansionWord_circuit {k w i R : ℕ}
    (hole : def_bits i) (wirings : Fin (i + 1) → def_bits w) (siblings : Fin i → def_bits k) :
    ∃ C : def_circuit (w + R) (punctureKeyWidth k w i + R),
      (∀ input, evalCircuit C input = punctureExpansionWord hole wirings siblings input) ∧
        circuitGateCost C ≤ punctureKeyWidth k w i + R := by
  apply wireOrConst_circuit
  intro p
  unfold punctureExpansionWord
  induction p using Fin.addCases with
  | left p =>
    simp only [bitsAppend, Fin.append_left]
    apply punctureKeyWord_wireOrConst
    · exact fun j p => WireOrConst.const (siblings j p)
    · exact update_wiring_wireOrConst wirings (Fin.last i) (Fin.castAdd R)
  | right p =>
    simp only [bitsAppend, Fin.append_right]
    exact WireOrConst.wire (Fin.natAdd w p)

private theorem exists_routeStart_circuit {k i : ℕ} (hole : def_bits i) (j : Fin i)
    (siblings : Fin i → def_bits k) :
    ∃ C : def_circuit (2 * k) (packedStateWidth k i),
      (∀ both, evalCircuit C both = packState (punctureRoute hole j siblings both)) ∧
        circuitGateCost C ≤ packedStateWidth k i := by
  apply wireOrConst_circuit
  intro p
  unfold packState punctureRoute
  induction p using Fin.addCases with
  | left p =>
    simp only [bitsAppend, Fin.append_left]
    exact WireOrConst.wire (childIndex (hole j) p)
  | right p =>
    simp only [bitsAppend, Fin.append_right, blocksEquiv_symm_apply]
    let depth := (finProdFinEquiv.symm p).1
    let bit := (finProdFinEquiv.symm p).2
    by_cases eq : depth = j
    · change WireOrConst (fun both =>
        Function.update siblings j (child both (!(hole j))) depth bit)
      rw [eq]
      simpa only [Function.update_self, child_apply_index] using WireOrConst.wire (childIndex (!(hole j)) bit)
    · change WireOrConst (fun both =>
        Function.update siblings j (child both (!(hole j))) depth bit)
      simp only [Function.update_of_ne eq]
      exact WireOrConst.const (siblings depth bit)

private theorem exists_hopKey_circuit {k w i : ℕ} (hole : def_bits i) (j : Fin i)
    (wirings : Fin (i + 1) → def_bits w) :
    ∃ C : def_circuit (w + packedStateWidth k i) (punctureKeyWidth k w i),
      (∀ input, evalCircuit C input = punctureKeyWord hole (unpackState (bitsRight input)).2
        (Function.update wirings j.castSucc (bitsLeft input))) ∧
        circuitGateCost C ≤ punctureKeyWidth k w i := by
  apply wireOrConst_circuit
  intro p
  apply punctureKeyWord_wireOrConst
  · intro depth bit
    exact WireOrConst.wire (Fin.natAdd w (Fin.natAdd k (finProdFinEquiv (depth, bit))))
  · exact update_wiring_wireOrConst wirings j.castSucc (Fin.castAdd (packedStateWidth k i))

theorem exists_punctureHopWord_circuit {k i R : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (siblings : Fin i → def_bits k)
    (idealTape : Bool) (randomTape : def_bits R) :
    ∃ C : def_circuit (G.wiringWidth + 2 * k) (punctureKeyWidth k G.wiringWidth i + R),
      (∀ input, evalCircuit C input =
        punctureHopWord G hole j wirings siblings idealTape randomTape input) ∧
        circuitGateCost C ≤ (k + i * k) +
          (i + (2 ^ expandHeight k R - 1)) * circuitSize G.step +
          (punctureKeyWidth k G.wiringWidth i + R) + 1 := by
  obtain ⟨init, hinit, cinit⟩ := exists_routeStart_circuit hole j siblings
  obtain ⟨key, hkey, ckey⟩ := exists_hopKey_circuit (k := k) hole j wirings
  let suffix := punctureSuffixCircuit G hole wirings (j.val + 1)
  let tape : def_circuit (G.wiringWidth + packedStateWidth k i) R :=
    if idealTape then literal randomTape else
      (expandCircuit G (wirings (Fin.last i)) R).mapInputs
        (fun bit => Fin.natAdd G.wiringWidth (Fin.castAdd (i * k) bit))
  let preprocess := keepWiring ((suffix.comp init).mapInputs (Fin.natAdd G.wiringWidth))
  let C := (key.append tape).comp preprocess
  have epreprocess (input : def_bits (G.wiringWidth + 2 * k)) :
      evalCircuit preprocess input =
        bitsAppend (bitsLeft input)
          (packState (puncturePath G hole wirings (j.val + 1)
            (punctureRoute hole j siblings (bitsRight input)))) := by
    have hword : bitsAppend (bitsLeft input) (bitsRight input) = input := by
      funext p
      induction p using Fin.addCases with
      | left p => exact Fin.append_left _ _ _
      | right p => exact Fin.append_right _ _ _
    rw [← hword] at ⊢
    have hright : bitsAppend (bitsLeft input) (bitsRight input) ∘ Fin.natAdd G.wiringWidth =
        bitsRight input := funext fun b => Fin.append_right _ _ b
    simp only [preprocess, eval_keepWiring, Circuit.eval_mapInputs, Circuit.eval_comp,
      right_append, left_append, hright, hinit, suffix, eval_punctureSuffixCircuit]
  have etape (wiring : def_bits G.wiringWidth) (state : PunctureState k i) :
      evalCircuit tape (bitsAppend wiring (packState state)) =
        (if idealTape then randomTape else expand G (wirings (Fin.last i)) R state.1) := by
    by_cases h : idealTape
    · simp [tape, h]
    · simp only [tape, h, Bool.false_eq_true, ↓reduceIte, Circuit.eval_mapInputs]
      have hseed : bitsAppend wiring (packState state) ∘
          (fun bit => Fin.natAdd G.wiringWidth (Fin.castAdd (i * k) bit)) = state.1 := by
        funext bit
        simp [packState]
      rw [hseed]
      rfl
  refine ⟨C, fun input => ?_, ?_⟩
  · simp only [C, Circuit.eval_comp, Circuit.eval_append, epreprocess, hkey, etape,
      right_append, left_append, unpack_packState, punctureHopWord, bitsAppend]
  · have ctape : circuitGateCost tape ≤ (2 ^ expandHeight k R - 1) * circuitSize G.step + R + 1 := by
      by_cases h : idealTape
      · simp [tape, h, literal]
        omega
      · simp only [tape, h, Bool.false_eq_true, ↓reduceIte, circuitGateCost_mapInputs]
        have hexpand := gateCost_expandCircuit_le G (wirings (Fin.last i)) R
        omega
    change circuitGateCost init ≤ k + i * k at cinit
    have csuffix : circuitGateCost suffix ≤ i * circuitSize G.step := gateCost_punctureSuffixCircuit_le G hole wirings (j.val + 1)
    simp only [C, preprocess, circuitGateCost_comp, circuitGateCost_append,
      circuitGateCost_keepWiring, circuitGateCost_mapInputs, Nat.add_mul]
    omega

end Obfuscation.Compiler

end
