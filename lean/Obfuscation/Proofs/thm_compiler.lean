module

public import Obfuscation.Lib.CompilerDimensionBounds
public import Obfuscation.Lib.CompilerExpansion
public import Obfuscation.Lib.CompilerProof.BuildCorrectness
public import Obfuscation.Lib.CompilerProof.HybridCount
public import Obfuscation.Lib.CompilerProof.HybridSecurity
public import Obfuscation.Lib.CompilerProof.ReductionBounds
public import Obfuscation.Lib.CompilerProof.ReductionTests
public import Obfuscation.Lib.CompilerProof.SizeBounds
public import Obfuscation.Lib.CompilerPuncture
public import Obfuscation.Statements.thm_compiler
public import Obfuscation.Proofs.thm_univ

@[expose] public section

namespace Obfuscation

open scoped NNReal

/-- Arithmetic and per-level resource bounds for the obfuscation compiler. -/
theorem compiler_dimension_bounds (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (base : 2 ≤ i) (level : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let N := d.messageWidth i
    let output := d.levelOutput n o i
    let reciprocalSaving := (a.savingDenominator : ℝ)⁻¹
    let cap := d.w ^ a.dimensionExponent
    d.w ^ (4 * a.gateExponent + 64) * d.R ≤ d.S ∧
      d.mu + N + 2 ≤ d.w ^ (a.gateExponent + 3) ∧
      FEBudget d.mu N d.T a.succinctExponent delta ≤
        FEBudget d.mu N d.T a.succinctExponent reciprocalSaving ∧
      FEBudget d.mu N d.T a.succinctExponent reciprocalSaving ≤ (d.R : ℝ) ∧
      i + output ≤ d.S ∧
      d.P ≤ cap ∧ d.T ≤ cap ∧ d.R ≤ cap ∧ d.mu ≤ cap ∧ N ≤ cap ∧
      output ≤ cap ∧ 2 * d.d ≤ cap := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hgen : 1 ≤ a.generatorExponent := resources.2.2.1
  have hsaving : (a.savingDenominator : ℝ)⁻¹ ≤ delta := resources.2.2.2.2.2.2.1
  obtain ⟨hR, hTpos, hPT, hT⟩ := compilerDimensions_circuitCaps a lambda n s o
  obtain ⟨hMessage, hDoubleSeed⟩ := compilerDimensions_messageCaps a hgen lambda n s o i level
  have hFeBudget :
      FEBudget d.mu (d.messageWidth i) d.T a.succinctExponent delta ≤
        FEBudget d.mu (d.messageWidth i) d.T a.succinctExponent (a.savingDenominator : ℝ)⁻¹ := by
    unfold FEBudget
    have hTp : (1 : ℝ) ≤ (d.T : ℝ) := by exact_mod_cast hTpos
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hTp (by linarith))
      (by positivity)
  have hw : 32 ≤ d.w := by
    change 32 ≤ a.width lambda n s o
    unfold CompilerScale.width
    omega
  have hShape : i + o ≤ d.w := by
    change i + o ≤ a.width lambda n s o
    unfold CompilerScale.width
    omega
  have hJ : 2 ≤ a.circuitExponent := by
    unfold CompilerScale.circuitExponent
    have hp : 0 < 2 * (6 * a.gateExponent + 128 + (a.gateExponent + 3) * a.succinctExponent) *
        a.savingDenominator := by
      unfold CompilerScale.savingDenominator
      positivity
    omega
  have hSourceFits : 2 * d.w ≤ d.S := calc
    2 * d.w ≤ d.w * d.w := Nat.mul_le_mul_right _ (by omega)
    _ = d.w ^ 2 := (pow_two _).symm
    _ ≤ d.S := Nat.pow_le_pow_right (by omega) hJ
  have hScaleFactor : 4 ≤ d.w ^ (4 * a.gateExponent + 64) :=
    (show 4 ≤ d.w by omega).trans (Nat.le_pow (by omega))
  have hFourCiphertexts : 4 * d.R ≤ d.S :=
    (Nat.mul_le_mul_right _ hScaleFactor).trans hR
  have hOutput : i + d.levelOutput n o i ≤ d.S := by
    unfold CompilerDimensions.levelOutput
    split <;> omega
  have hSourceCap : d.S ≤ d.w ^ a.dimensionExponent := by
    change d.w ^ a.circuitExponent ≤ d.w ^ a.dimensionExponent
    apply Nat.pow_le_pow_right (by omega)
    unfold CompilerScale.dimensionExponent
    omega
  have hMessageCap : d.w ^ (a.gateExponent + 3) ≤ d.w ^ a.dimensionExponent := by
    apply Nat.pow_le_pow_right (by omega)
    unfold CompilerScale.dimensionExponent
    omega
  have hInputWidth : d.mu + d.messageWidth i + 2 ≤ d.w ^ a.dimensionExponent :=
    hMessage.trans hMessageCap
  have hMuCap : d.mu ≤ d.w ^ a.dimensionExponent := by omega
  have hInputCap : d.messageWidth i ≤ d.w ^ a.dimensionExponent := by omega
  have hCiphertextFits : d.R ≤ d.S := by omega
  exact ⟨hR, hMessage, hFeBudget, compilerDimensions_feBudget_le_rounding a lambda n s o i hMessage,
    hOutput, hPT.trans hT, hT, hCiphertextFits.trans hSourceCap,
    hMuCap, hInputCap, (show d.levelOutput n o i ≤ d.S by omega).trans hSourceCap,
    hDoubleSeed.trans hMessageCap⟩

/-- The actual wrapper, including both literal programs and the padded evaluator, fits the FE
function size cap. -/
theorem compiler_wrapper_size (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (base : 2 ≤ i) (level : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∀ slots : Bool → Compiler.ProgramSlot I.generator.wiringWidth d.P,
      circuitSize (Compiler.wrapper I.generator (I.universal i).evaluator slots) ≤ d.T :=
  compiler_wrapper_size_bound a delta E G resources lambda s n o i base level

/-- A key carrying an issued public key gives bounded public encryption and child circuits. -/
theorem compiler_child_size (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (base : 1 ≤ i) (level : i + 1 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    let levelFE := I.feAt (i + 1)
    ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 1)) (d.levelOutput n o (i + 1)))
      (j : def_bits levelFE.joint.coins) (key : Compiler.EncryptionKey d I.generator.wiringWidth (i + 1)),
      Compiler.resize key.publicKey = (FEJoint levelFE f j).1 →
      circuitSize (Compiler.compilePEnc I key) ≤ d.w ^ (2 * a.gateExponent + 16) * d.R ∧
        circuitSize (Compiler.childCircuit I i key) ≤ d.S :=
  compiler_child_size_bound a delta E G resources lambda s n o i base level

/-- An empty public wiring gives exactly the ordinary generator experiment in this circuit size model. -/
theorem compiler_unindexed_security {k : ℕ} (G : def_prg k) (t : ℕ) (eps : ℝ≥0) :
    def_gen_secure (def_gen.unindexed G) t eps ↔ PRGSecure G t eps := by
  /-
  Outside Lean: Mathlib.Probability.ProbabilityMassFunction.Constructions (PMF.map_comp),
  Mathlib.Probability.ProbabilityMassFunction.Monad (PMF.bind_const), and
  Cslib.Computability.Circuit.Basic (Circuit.eval_mapInputs).
  The compiler theorem in this file checks [BV15, Theorems 3.2–3.3] in concrete form.
  This bridge identifies the empty-wiring experiment with the generator used in [GGM86].
  -/
  open Cslib.Circuits in
  let empty : def_bits 0 := Fin.elim0
  let step : def_circuit (0 + k) (2 * k) := G.mapInputs (Fin.natAdd 0)
  have evalStep (s : def_bits k) :
      evalCircuit step (bitsAppend empty s) = evalCircuit G s := by
    simp only [step, Compiler.eval_mapInputs, Function.comp_def, bitsAppend, Fin.append_right]
  let wire (r : def_bits 0) : def_bits 0 :=
    (def_gen.unindexed G).sampleWiring.run Fin.elim0 r
  have sample (r : def_bits 0) : wire r = empty := Subsingleton.elim _ _
  have real :
      GenReal (def_gen.unindexed G) =
        ((uniformBits k).map (evalCircuit G)).map (bitsAppend empty) := by
    change ((uniformBits 0).bind fun r =>
      (uniformBits k).map fun s => bitsAppend (wire r) (evalCircuit step (bitsAppend (wire r) s))) =
      _
    simp only [sample, evalStep, PMF.bind_const, PMF.map_comp, Function.comp_def]
  have ideal :
      GenIdeal (def_gen.unindexed G) = (uniformBits (2 * k)).map (bitsAppend empty) := by
    change ((uniformBits 0).bind fun r => (uniformBits (2 * k)).map (bitsAppend (wire r))) = _
    simp only [sample, PMF.bind_const]
  let strip : Fin (0 + 2 * k) → Fin (2 * k) := Fin.cast (Nat.zero_add _)
  have testMap (D : def_circuit (0 + 2 * k) 1) (X : BitLaw (2 * k)) :
      testGame D (X.map (bitsAppend empty)) = testGame (D.mapInputs strip) X := by
    simp only [testGame, PMF.map_comp, Compiler.eval_mapInputs, Function.comp_def]
    congr 1
    funext x
    have append : bitsAppend empty x = x ∘ strip := by
      funext j
      have hj : Fin.natAdd 0 (strip j) = j := Fin.ext (by simp [strip])
      simpa only [Function.comp_apply, hj] using (Fin.append_right empty x (strip j))
    rw [append]
    rfl
  have sizeMap {a b : ℕ} (h : a = b) (D : def_circuit a 1) (f : Fin a → Fin b) :
      circuitSize (D.mapInputs f) = circuitSize D := by
    simp [circuitSize_eq_ports_add_gateCost, h]
  unfold def_gen_secure PRGSecure
  rw [real, ideal]
  change def_indist (m := 0 + 2 * k) t eps _ _ ↔ _
  unfold def_indist
  constructor
  · intro h D hD
    let lift : def_circuit (0 + 2 * k) 1 := D.mapInputs (Fin.cast (Nat.zero_add _).symm)
    have fit : def_test t lift := by
      unfold def_test
      change circuitSize (D.mapInputs (Fin.cast (Nat.zero_add _).symm : Fin (2 * k) → Fin (0 + 2 * k))) ≤ t
      rw [sizeMap (Nat.zero_add _).symm]
      exact hD
    have tested := h lift fit
    have evalLift (x : def_bits (2 * k)) :
        evalCircuit (lift.mapInputs strip) x = evalCircuit D x := by
      simp only [lift, Compiler.eval_mapInputs]
      rfl
    rw [def_adv, testMap, testMap] at tested
    simpa only [def_adv, testGame, evalLift] using tested
  · intro h D hD
    have fit : def_test t (D.mapInputs strip) := by
      unfold def_test
      rw [sizeMap (Nat.zero_add _)]
      exact hD
    have tested := h (D.mapInputs strip) fit
    simpa only [def_adv, testMap] using tested

/-- Convert the circuit size bound for tests to the gate-count bound used by cslib's GGM reductions. -/
theorem compiler_unindexed_gate_security {k : ℕ} (G : def_prg k) (t : ℕ) (eps : ℝ≥0) :
    def_gen_secure (def_gen.unindexed G) (2 * k + 2 + 3 * t) eps →
      (prgGenerator G).Secure (Cslib.Crypto.PRG.IsCircuitTest t) eps := by
  /-
  Outside Lean: Cslib.Crypto.Primitives.PRG.Defs (Generator.Secure and its experiments),
  CslibFrontier.Crypto.Primitives.PRG.Circuit (IsCircuitTest), and CslibFrontier.Crypto.Game
  (Game.coe_advantage).
  This translates the project's hypotheses to the circuit tests used for [GGM86].
  -/
  intro secure A hA
  obtain ⟨D, hD, rfl⟩ := isCircuitTest_exists_def_test hA
  have h := (compiler_unindexed_security G _ _).mp secure D hD
  have h' := NNReal.coe_le_coe.mpr h
  simpa only [def_adv, Cslib.Crypto.Game.coe_advantage, Cslib.Crypto.Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
    Cslib.Crypto.PRG.Generator.advantage, Cslib.Crypto.PRG.Generator.realExperiment,
    Cslib.Crypto.PRG.Generator.idealExperiment, Cslib.Crypto.PRG.Generator.outputDist,
    prgGenerator, Cslib.Crypto.PRG.Generator.coe_mk, testGame, uniformBits, PMF.map,
    Function.comp_def] using h'

/-- Empty-wiring expansion is the prefix of the lexicographic full GGM tree. -/
theorem compiler_unindexed_expansion {k : ℕ} (G : def_prg k) (positive : 0 < k)
    (seed : def_bits k) (out : ℕ) :
    Compiler.expand (def_gen.unindexed G) Fin.elim0 out seed = treeExpand G seed out := by
  /-
  Outside Lean: Cslib.Computability.Circuit.Basic (Circuit.eval_mapInputs, Circuit.eval_comapOutputs),
  Cslib.Computability.Circuit.Composition (Circuit.eval_comp, Circuit.eval_append),
  CslibFrontier.Foundations.Data.BitString.Block (BitString.block),
  CslibFrontier.Foundations.Data.BitString.List (BitString.ofList),
  Mathlib.Data.List.OfFn (List.ofFn_congr and List.ofFn_fin_append), and
  Mathlib.Data.Nat.Log (Nat.le_pow_clog).
  This checks the full-tree expansion used with the [GGM86] construction.
  -/
  open Compiler Cslib.Circuits in
  let step := Generator.fixedStep (def_gen.unindexed G) Fin.elim0
  have evalStep (s : def_bits k) : evalCircuit step s = evalCircuit G s := by
    calc
      _ = evalCircuit (def_gen.unindexed G).step (bitsAppend Fin.elim0 s) :=
        eval_fixedStep (def_gen.unindexed G) Fin.elim0 s
      _ = _ := by
        change evalCircuit (G.mapInputs (Fin.natAdd 0)) (bitsAppend Fin.elim0 s) = _
        simp only [eval_mapInputs, Function.comp_def, bitsAppend, Fin.append_right]
  have evalFull (h : ℕ) (s : def_bits k) :
      List.ofFn (evalCircuit (expandFull step h) s) = treeLeaves G s h := by
    induction h generalizing s with
    | zero =>
      simp only [expandFull, treeLeaves, eval_comapOutputs, eval_id]
      exact List.ofFn_congr (by simp) _
    | succ h ih =>
      have left :
          (fun (j : Fin k) => evalCircuit step s ⟨j.val, by have := j.isLt; omega⟩) =
            Cslib.BitString.block (evalCircuit G s) 0 := by
        rw [evalStep]
        funext j
        apply congrArg (evalCircuit G s)
        apply Fin.ext
        simp [finProdFinEquiv_apply_val]
      have right :
          (fun (j : Fin k) => evalCircuit step s ⟨k + j.val, by have := j.isLt; omega⟩) =
            Cslib.BitString.block (evalCircuit G s) 1 := by
        rw [evalStep]
        funext j
        apply congrArg (evalCircuit G s)
        apply Fin.ext
        simp [finProdFinEquiv_apply_val, Nat.add_comm]
      simp only [expandFull, treeLeaves, eval_comapOutputs, eval_comp,
        eval_append, eval_mapInputs, Function.comp_def, left, right]
      conv_lhs => rw [List.ofFn_congr (show (2 ^ (h + 1) * k : ℕ) = 2 ^ h * k + 2 ^ h * k by
        rw [pow_succ, Nat.mul_comm (2 ^ h) 2, Nat.two_mul, Nat.add_mul])]
      simp only [Fin.cast_cast, Fin.cast_refl, id_eq, List.ofFn_fin_append, ih]
  have ceil : out ≤ (out + (k - 1)) / k * k := by
    have hdiv := Nat.mod_add_div (out + (k - 1)) k
    have hmod := Nat.mod_lt (out + (k - 1)) positive
    rw [Nat.mul_comm k] at hdiv
    omega
  have fit : out ≤ 2 ^ expandHeight k out * k :=
    ceil.trans (Nat.mul_le_mul_right k (Nat.le_pow_clog (by decide) _))
  have depth : expandHeight k out = treeExpansionDepth k out := by
    unfold expandHeight treeExpansionDepth
    congr 2
    omega
  unfold expand expandCircuit
  rw [eval_comp, eval_resizeCircuit, treeExpand,
    ← depth, ← evalFull _ seed]
  funext j
  have hj := j.isLt.trans_le fit
  simp [resize, Cslib.BitString.ofList, List.getD_eq_getElem?_getD, hj]
  rfl

/-- A regular compiler tape follows the cslib GGM path before the final expansion. -/
theorem compiler_unindexed_tape {k n : ℕ} (G : def_prg k) (positive : 0 < k)
    (seed : def_bits k) (x : def_bits n) (out : ℕ) :
    let gen := def_gen.unindexed G
    let tape : Compiler.TapeKey k gen.wiringWidth n := Compiler.TapeKey.regular seed (fun _ => Fin.elim0)
    evalCircuit (tape.circuit gen out) x = treeExpand G (def_tree G seed x) out := by
  /-
  Outside Lean: CslibFrontier.Crypto.Computational.GGM.Circuit (GGM.evalBits_succ).
  This compares the compiler's regular tape with the [GGM86] path before expansion.
  -/
  open Compiler in
  let gen := def_gen.unindexed G
  let wires : Fin (n + 1) → def_bits gen.wiringWidth := fun _ => Fin.elim0
  have evalStep (s : def_bits k) :
      evalCircuit gen.step (bitsAppend (wires 0) s) = evalCircuit G s := by
    change evalCircuit (G.mapInputs (Fin.natAdd 0)) (bitsAppend Fin.elim0 s) = _
    simp only [eval_mapInputs, Function.comp_def, bitsAppend, Fin.append_right]
  have foldEval {m : ℕ} (s : def_bits k) (y : def_bits m) :
      Fin.foldl m (fun current j => child (evalCircuit G current) (y j)) s = def_tree G s y := by
    induction m generalizing s with
    | zero => rfl
    | succ m ih =>
      rw [Fin.foldl_succ]
      change _ = Cslib.Crypto.GGM.evalBits (prgGenerator G) s y
      rw [Cslib.Crypto.GGM.evalBits_succ]
      exact ih _ _
  change evalCircuit ((TapeKey.regular seed wires).circuit gen out) x = _
  calc
    _ = expand gen (wires (Fin.last n)) out
          (Fin.foldl n (fun current j =>
            child (evalCircuit gen.step (bitsAppend (wires j.castSucc) current)) (x j)) seed) :=
      eval_regularTape_circuit gen seed wires x out
    _ = _ := by
      change expand (def_gen.unindexed G) Fin.elim0 out
        (Fin.foldl n (fun current j =>
          child (evalCircuit gen.step (bitsAppend (wires 0) current)) (x j)) seed) = _
      rw [compiler_unindexed_expansion G positive]
      simp only [evalStep, foldEval]

/-- The empty-wiring tape retains the cslib co-path and evaluates it away from the hole.
At the hole, the compiler fills the tape with zeros. -/
theorem compiler_unindexed_puncture {k n : ℕ} (G : def_prg k) (positive : 0 < k)
    (seed : def_bits k) (hole : def_bits n) (out : ℕ) :
    let gen := def_gen.unindexed G
    let ordinary : Compiler.TapeKey k gen.wiringWidth n := Compiler.TapeKey.regular seed (fun _ => Fin.elim0)
    let tape := ordinary.puncture gen hole rfl
    let punc := treePuncture G seed hole
    tape.hole = punc.puncturedPoint ∧ tape.siblings = punc.copath ∧
      ∀ x, evalCircuit (tape.circuit gen out) x =
        ((treeEvalPunc G punc x).map fun seed => treeExpand G seed out).getD (fun _ => false) := by
  /-
  Outside Lean: CslibFrontier.Crypto.Primitives.PuncturablePRF (ggmPuncture,
  puncturedPoint_ggmPuncture, ggmEvalPunc_puncturedPoint, ggmEvalPunc_of_ne) and
  Mathlib.Data.Fin.Tuple.Basic (Fin.tail_update_succ).
  This compares the compiler's punctured tape with cslib-frontier's puncturing of [GGM86].
  -/
  open Compiler Cslib.Crypto in
  let gen := def_gen.unindexed G
  let wire : def_bits gen.wiringWidth := Fin.elim0
  let wires : Fin (n + 1) → def_bits gen.wiringWidth := fun _ => wire
  have evalStep (s : def_bits k) :
      evalCircuit (Generator.fixedStep gen wire) s = evalCircuit G s := by
    rw [eval_fixedStep]
    change evalCircuit (G.mapInputs (Fin.natAdd 0)) (bitsAppend Fin.elim0 s) = _
    simp only [eval_mapInputs, Function.comp_def, bitsAppend, Fin.append_right]
  let advance {m : ℕ} (h : def_bits m) (p : PunctureState k m) (j : Fin m) :
      PunctureState k m :=
    let both := evalCircuit G p.1
    (child both (h j), Function.update p.2 j (child both (!(h j))))
  have foldCopath {m : ℕ} (s : def_bits k) (h : def_bits m) (initial : Fin m → def_bits k) :
      (Fin.foldl m (advance h) (s, initial)).2 = (treePuncture G s h).copath := by
    induction m generalizing s with
    | zero => exact Subsingleton.elim _ _
    | succ m ih =>
      rw [Fin.foldl_succ]
      let first := advance h (s, initial) 0
      let last := Fin.foldl m (fun p j => advance h p j.succ) first
      let keepTail (p : PunctureState k (m + 1)) : PunctureState k m := (p.1, Fin.tail p.2)
      have tail :
          (Fin.foldl m (advance (Fin.tail h)) (keepTail first)) = keepTail last := by
        simp only [last, Fin.foldl_eq_finRange_foldl]
        apply List.foldl_hom
        intro p j
        simp only [advance, keepTail, Fin.tail_update_succ]
        rfl
      let keepHead (p : PunctureState k (m + 1)) : def_bits k := p.2 0
      have head : keepHead last = keepHead first := by
        simp only [last, Fin.foldl_eq_finRange_foldl]
        refine List.foldlRecOn (motive := fun p => keepHead p = keepHead first) _ _ rfl ?_
        intro p hp j _
        simpa [keepHead, advance, Ne.symm (Fin.succ_ne_zero j)] using hp
      change last.2 = (ggmPuncture (prgGenerator G) s h).copath
      simp only [ggmPuncture]
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [Fin.cons_zero]
        change keepHead last = _
        rw [head]
        simp only [keepHead, first, advance, Function.update_self, child, prgGenerator,
          PRG.Generator.coe_mk]
      · simp only [Fin.cons_succ]
        change (keepTail last).2 i = _
        rw [← tail]
        exact congrFun (ih (keepTail first).1 (Fin.tail h) (keepTail first).2) i
  let ordinary := TapeKey.regular seed wires
  let tape := ordinary.puncture gen hole rfl
  let punc := treePuncture G seed hole
  change tape.hole = punc.puncturedPoint ∧ tape.siblings = punc.copath ∧ _
  refine ⟨(puncturedPoint_ggmPuncture _ _ _).symm, ?_, ?_⟩
  · change
      (Fin.foldl n (fun (state : PunctureState k n) j =>
        let both := evalCircuit (Generator.fixedStep gen wire) state.1
        (child both (hole j), Function.update state.2 j (child both (!(hole j)))))
        (seed, fun _ _ => false)).2 = _
    simp only [evalStep]
    exact foldCopath seed hole (fun _ _ => false)
  · intro x
    change evalCircuit (tape.circuit gen out) x =
      ((treeEvalPunc G punc x).map fun seed => treeExpand G seed out).getD (fun _ => false)
    have circuitEval := eval_tape_punctured gen seed wires hole x out
    change evalCircuit (tape.circuit gen out) x = if x = hole then (fun _ => false)
      else evalCircuit (ordinary.circuit gen out) x at circuitEval
    rw [circuitEval]
    by_cases equal : x = hole
    · subst x
      have hnone : treeEvalPunc G punc hole = none := by
        simpa only [punc, puncturedPoint_ggmPuncture] using
          ggmEvalPunc_puncturedPoint (prgGenerator G) punc
      rw [ite_eq_left rfl, hnone]
      rfl
    · have hsome : treeEvalPunc G punc x = some (def_tree G seed x) :=
        ggmEvalPunc_of_ne (prgGenerator G) seed equal
      rw [ite_eq_right equal, hsome]
      exact compiler_unindexed_tape G positive seed x out

/-- The expansion hybrid for `expandFull` and its requested prefix. The same sampled
wiring accompanies the output in each law and is used at every internal node. -/
theorem compiler_public_wiring_expansion {k : ℕ} (G : def_gen k) (seedLength : 2 ≤ k)
    (out t : ℕ) (eps : ℝ≥0) :
    let nodes := 2 ^ Compiler.expandHeight k out - 1
    let charge := G.wiringWidth + 2 * k + 2 * (G.wiringWidth + out) +
      (nodes + 1) * (circuitSize G.step + 2 * k + 2)
    let view := fun (law : def_bits G.wiringWidth → BitLaw out) =>
      (uniformBits G.sampleWiring.coins).bind fun r =>
        let wiring := G.sampleWiring.run Fin.elim0 r
        (law wiring).map (bitsAppend wiring)
    def_gen_secure G (t + charge) eps →
      def_indist t ((nodes : ℝ≥0) * eps)
        (view fun wiring => (uniformBits k).map (Compiler.expand G wiring out))
        (view fun _ => uniformBits out) := by
  dsimp only
  intro secure D hD
  refine compiler_public_wiring_expansion_adv G seedLength out eps D ?_
  intro T hT
  apply secure T (hT.trans ?_)
  have sizeD : circuitSize D ≤ t := hD
  rw [circuitSize_eq_ports_add_gateCost] at sizeD
  have sizeStep := circuitGateCost_le_circuitSize G.step
  have hn := Nat.mul_le_mul (Nat.le_succ (2 ^ Compiler.expandHeight k out - 1))
    (show circuitGateCost G.step + k ≤ circuitSize G.step + 2 * k + 2 by omega)
  rw [Nat.succ_eq_add_one] at hn
  omega

/-- The puncture-point comparison retains the encoded punctured key in both laws. The loss pays
for changing the path to independent siblings, expanding once, and restoring the punctured-key
marginal. At a compiler level with `i ≤ R` the count is at most `i + 2 * R`, since the number of
expansion nodes for `k ≥ 2` is at most `R`. -/
theorem compiler_public_wiring_puncture {k i : ℕ} (G : def_gen k) (seedLength : 2 ≤ k)
    (hole : def_bits i) (R t : ℕ) (eps : ℝ≥0) :
    let nodes := 2 ^ Compiler.expandHeight k R - 1
    let keyWidth := 1 + i + (i + 1) * (k + G.wiringWidth)
    let charge := G.wiringWidth + 2 * k + 3 * (keyWidth + R) +
      (i + nodes + 1) * (circuitSize G.step + 2 * k + 2)
    let view := fun (tapeLaw : Compiler.TapeKey k G.wiringWidth i → BitLaw R) =>
      (uniformBits ((i + 1) * G.sampleWiring.coins)).bind fun coins =>
        let wirings := fun j : Fin (i + 1) => G.sampleWiring.run Fin.elim0
          (Cslib.BitString.block coins j)
        (uniformBits k).bind fun root =>
          let ordinary := Compiler.TapeKey.regular root wirings
          let punctured := ordinary.puncture G hole rfl
          (tapeLaw ordinary).map (bitsAppend punctured.encode)
    def_gen_secure G (t + charge) eps →
      def_indist t (((2 * i + nodes : ℕ) : ℝ≥0) * eps)
        (view fun ordinary => PMF.pure (evalCircuit (ordinary.circuit G R) hole))
        (view fun _ => uniformBits R) :=
  compiler_public_wiring_puncture_bound G seedLength hole R t eps

/-- The final evaluator fits the public encoding cap on every chain. -/
theorem compiler_emit_cap (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
    (resources : Statements.CompilerResources a delta E G) (lambda s n o : ℕ) :
    Compiler.EmitCap (compilerInput a lambda s n o E G) := by
  intro chain
  rw [Compiler.Input.emit, compiler_circuitSize_comapOutputs_cast]
  exact compiler_evaluator_size a delta E G resources lambda s n o (le_refl n) chain

/-- Instantiating the three families of reduction tests gives the compiler's concrete
security at the comparison sizes and loss stated in `thm_compiler`. -/
theorem compiler_security_of_level_tests (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
    (resources : Statements.CompilerResources a delta E G) (lambda s n o : ℕ)
    (hn : 2 ≤ n) (huniv : Statements.thm_univ) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    let q := a.reductionOverhead d.w
    ∀ (cap : Compiler.EmitCap I) (t : ℕ) (epsF epsG : ℝ≥0),
      (∀ i, 2 ≤ i → i ≤ n → FESelective (I.feAt i) (t + q) epsF) →
      def_gen_secure I.generator (t + q) epsG →
      (∀ D, def_test t D → Compiler.LevelReductionTests I cap D (t + q / 2) (t + q / 2)) →
      ∀ C₀ C₁ : BoundedCircuit s n o, (∀ x, evalCircuit C₀.val x = evalCircuit C₁.val x) →
        def_indist t (Statements.compilerGap d n epsF epsG)
          (IOView (def_compiler_io a E G lambda s n o) C₀)
          (IOView (def_compiler_io a E G lambda s n o) C₁) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let q := a.reductionOverhead d.w
  let M := compilerReductionWidth a d
  let U := compilerUniversalOverhead a d
  intro cap t epsF epsG hFE hGen tests C₀ C₁ same D hD
  let budget := t + q / 2
  have hM : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  have hMbudget : M ^ 3 ≤ 2 ^ 20 * (d.w + 1) * (M ^ 10 + U) :=
    (Nat.pow_le_pow_right (show 0 < M by omega) (by decide : 3 ≤ 10)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hhalf := compiler_reduction_budget_le_half a lambda s n o
  change 2 * (2 ^ 20 * (d.w + 1) * (M ^ 10 + U)) ≤ q at hhalf
  have hroom : q / 2 + M ^ 3 ≤ q := by omega
  have hseed : 2 ≤ d.d :=
    (compiler_generator_bounds a delta E G resources lambda s n o hn).1.1
  have expansion :
      def_indist (budget + (3 * I.generator.wiringWidth + 19 * d.P)) ((d.P : ℝ≥0) * epsG)
        (Compiler.realExpansion I.generator d.P) (Compiler.uniformExpansion I.generator d.P) := by
    have hcharge : compilerExpansionCharge d I.generator ≤ M ^ 3 :=
      (compiler_reduction_chargeBounds a delta E G resources lambda s n o n hn (le_refl n)).1
    have hreal := compiler_public_wiring_expansion I.generator hseed d.P
      (budget + (3 * I.generator.wiringWidth + 19 * d.P)) epsG
    have hsecured := hreal (by
      refine Compiler.indist_size_mono ?_ hGen
      change budget + (3 * I.generator.wiringWidth + 19 * d.P) +
        (I.generator.wiringWidth + 2 * d.d + 2 * (I.generator.wiringWidth + d.P) +
          (2 ^ Compiler.expandHeight d.d d.P - 1 + 1) *
          (circuitSize I.generator.step + 2 * d.d + 2)) ≤ t + q
      unfold compilerExpansionCharge at hcharge
      dsimp only [budget] at *
      omega)
    intro T hT
    have hNodes := Compiler.expand_nodes_le_output (out := d.P) hseed
    have hLoss : (((2 ^ Compiler.expandHeight d.d d.P - 1 : ℕ) : ℝ≥0) * epsG) ≤
        (d.P : ℝ≥0) * epsG := by gcongr
    exact (hsecured T hT).trans hLoss
  have puncture (i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) (hole : def_bits i) :
      def_indist budget (((2 * i + d.R : ℕ) : ℝ≥0) * epsG)
        (Compiler.realPointTape I.generator hole d.R) (Compiler.uniformPointTape I.generator hole d.R) := by
    have hcharge : compilerPunctureCharge d I.generator i ≤ M ^ 3 :=
      (compiler_reduction_chargeBounds a delta E G resources lambda s n o i hi hin).2
    have hreal := compiler_public_wiring_puncture I.generator hseed hole d.R budget epsG
    have hsecured := hreal (by
      refine Compiler.indist_size_mono ?_ hGen
      change budget + compilerPunctureCharge d I.generator i ≤ t + q
      dsimp only [budget]
      omega)
    intro T hT
    have hNodes := Compiler.expand_nodes_le_output (out := d.R) hseed
    have hLoss : (((2 * i + (2 ^ Compiler.expandHeight d.d d.R - 1) : ℕ) : ℝ≥0) * epsG) ≤
        ((2 * i + d.R : ℕ) : ℝ≥0) * epsG := by gcongr
    exact (hsecured T hT).trans hLoss
  have hCompare : budget ≤ t + q := by
    dsimp only [budget]
    omega
  have selective (i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) : FESelective (I.feAt i) budget epsF :=
    fun f x₀ x₁ equal => Compiler.indist_size_mono hCompare (hFE i hi hin f x₀ x₁ equal)
  let source (C : BoundedCircuit s n o) : BoundedCircuit d.S n (d.levelOutput n o n) :=
    ⟨C.val.comapOutputs (Fin.cast (by simp [CompilerDimensions.levelOutput])),
      compiler_source_size a lambda s n o C⟩
  have source_eq (x : def_bits n) : evalCircuit (source C₀).val x = evalCircuit (source C₁).val x := by
    dsimp only [source]
    rw [Compiler.eval_comapOutputs, Compiler.eval_comapOutputs, same x]
  have top_eq (C : BoundedCircuit s n o) :
      I.chainGame cap D .top (source C) = testGame D (IOView (def_compiler_io a E G lambda s n o) C) := by
    have totalBuild (r : def_bits (I.coinWidth n)) : ∃ chain, I.build n (source C) r = some chain := by
      obtain ⟨chain, h, _⟩ := compiler_build_succeeds_and_correct a delta E G resources lambda s n o n
        (le_refl n) (source C) r
      exact ⟨chain, h⟩
    rw [I.chainGame_top_eq cap D C (compiler_source_size a lambda s n o C) totalBuild
      ⟨C.val, C.property.trans (compilerDimensions_sourceFitsOutput a lambda n s o)⟩]
    simp only [testGame, IOView, PMF.map_comp, Function.comp_def]
    rfl
  have shape (i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) : i + d.levelOutput n o i ≤ d.S :=
    (compiler_dimension_bounds a delta E G resources lambda s n o i hi hin).2.2.2.2.1
  have chain := compiler_chain_security a delta E G resources lambda s n o huniv shape cap D budget budget
    epsF epsG expansion puncture selective (tests D hD) n (le_refl n) .top .top
    (source C₀) (source C₁) source_eq
  rw [top_eq C₀, top_eq C₁] at chain
  exact chain

/-- The compiler proof uses the correctness and program bound of the named universal circuit. -/
theorem thm_compiler_of_universal (universal : Statements.thm_univ) : Statements.thm_compiler := by
  intro a delta E G resources lambda s n o ho
  dsimp only
  obtain ⟨total, correct⟩ := compiler_total_and_correct a delta E G resources lambda s n o
  refine ⟨total, correct universal, compiler_io_size a delta E G resources lambda s n o, ?_,
    fun hn => compiler_base_views_eq a E G lambda s n o hn total⟩
  intro t epsF epsG hFE hGen
  refine ⟨compiler_gap_le_loss _ _ _ _, ?_⟩
  by_cases hn : n ≤ 1
  · intro C₀ C₁ heq
    rw [compiler_base_views_eq a E G lambda s n o hn total C₀ C₁ heq]
    intro D _
    simp [def_adv]
  · refine compiler_security_of_level_tests a delta E G resources lambda s n o (by omega) universal
      (compiler_emit_cap a delta E G resources lambda s n o) t epsF epsG hFE hGen ?_
    exact compiler_level_reduction_tests a delta E G resources universal lambda s n o
      (compiler_emit_cap a delta E G resources lambda s n o) t

theorem thm_compiler : Statements.thm_compiler :=
  thm_compiler_of_universal thm_univ

end Obfuscation

end
