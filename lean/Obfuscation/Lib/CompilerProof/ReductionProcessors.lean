module

public import Obfuscation.Lib.CompilerProof.ChildProcessor
public import Obfuscation.Lib.CompilerProof.HybridSecurity
public import Obfuscation.Lib.CompilerProof.ProcessorCosts

@[expose] public noncomputable section

namespace Obfuscation

open Compiler Cslib.Circuits

/-- A single recursive call uses the ordinary compiler's given wrapper and child bounds. -/
theorem compilerBuildLevel (a : CompilerScale) (delta : ℝ) (E : FEFamily) (G : GenFamily)
    (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (within : i + 2 ≤ n) :
    BuildLevel (compilerInput a lambda s n o E G) within where
  bound := compiler_wrapper_size_bound a delta E G resources lambda s n o (i + 2) (by omega) within
  fits := (compiler_level_resources a delta E G resources lambda s n o (i + 2) (by omega) within).fits
  childSize f j ek hpk :=
    (compiler_child_size_bound a delta E G resources lambda s n o (i + 1) (by omega) within f j ek hpk).2

theorem compiler_penc_and_child_sizes (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (within : i + 2 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
      (j : def_bits (I.feAt (i + 2)).joint.coins)
      (ek : EncryptionKey d I.generator.wiringWidth (i + 2)),
      resize ek.publicKey = (FEJoint (I.feAt (i + 2)) f j).1 →
      circuitSize (compilePEnc I ek) ≤ d.S ∧ circuitSize (childCircuit I (i + 1) ek) ≤ d.S := by
  dsimp only
  intro f j ek hpk
  let d := compilerDimensions a lambda n s o
  obtain ⟨hp, hc⟩ := compiler_child_size_bound a delta E G resources lambda s n o
    (i + 1) (by omega) within f j ek hpk
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hPow : d.w ^ (2 * a.gateExponent + 16) ≤ d.w ^ (4 * a.gateExponent + 64) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨hp.trans ((Nat.mul_le_mul_right d.R hPow).trans (compilerDimensions_circuitCaps a lambda n s o).1),
    hc⟩

def compilerStageBudget (a : CompilerScale) (d : CompilerDimensions) : ℕ :=
  compilerReductionWidth a d ^ 10 + compilerUniversalOverhead a d

private theorem compiler_step_processor (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (universal : Statements.thm_univ) (lambda s n o i : ℕ) (within : i + 2 ≤ n) :
    let d := compilerDimensions a lambda n s o
    (compilerBuildLevel a delta E G resources lambda s n o i within).HasProcessor
      (compilerStageBudget a d) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let M := compilerReductionWidth a d
  let U := compilerUniversalOverhead a d
  let F := I.feAt (i + 2)
  let level := compilerBuildLevel a delta E G resources lambda s n o i within
  have hm : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  have hFe := compiler_level_resources a delta E G resources lambda s n o (i + 2) (by omega) within
  obtain ⟨program, size, eval⟩ := compiler_universal_compiler_size_bound a delta E G resources
    universal lambda s n o (i + 2) within
  have has := level.hasProcessor_of_program hFe.efficient
    (compiler_penc_and_child_sizes a delta E G resources lambda s n o i within) program eval
    ((circuitGateCost_le_circuitSize _).trans size)
  refine BuildLevel.hasProcessor_mono has ?_
  have hIssue := (compiler_issuance_cost_bounds a delta E G resources lambda s n o (i + 2)
    (by omega) within).1
  have hChild : childProcessorCost I i ≤ M ^ 6 :=
    compiler_child_processor_cost a delta E G resources lambda s n o i within
  change circuitSize F.joint.circuit + codeLength d.T (d.messageWidth (i + 2))
      (d.levelOutput n o (i + 2)) + F.joint.coins +
      2 * (I.generator.wiringWidth + d.P + circuitGateCost (xorCircuit d.P)) ≤ 37 * M at hIssue
  have hSmall : 37 * M + M ^ 6 ≤ M ^ 10 := by
    have hs : 37 * M ≤ M * M := Nat.mul_le_mul_right _ (by omega)
    rw [← pow_two] at hs
    have ht : M ^ 2 ≤ M ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hx : 2 * M ^ 6 ≤ M ^ 7 := calc
      _ ≤ M ^ 6 * M := (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (by omega))
      _ = M ^ 7 := (pow_succ _ _).symm
    exact (show 37 * M + M ^ 6 ≤ 2 * M ^ 6 by omega).trans
      (hx.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  change U + (circuitSize F.joint.circuit +
      codeLength d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)) + F.joint.coins +
      2 * (I.generator.wiringWidth + d.P + circuitGateCost (xorCircuit d.P))) +
    childProcessorCost I i ≤ M ^ 10 + U
  omega

/-- All recursion beneath a hop can be performed with the known tapes. The bound charges the
final observer just once, and at most one stage for each level. -/
theorem compiler_lower_observer (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (universal : Statements.thm_univ) (lambda s n o i : ℕ) (within : i + 2 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∀ (cap : EmitCap I) (D : EmitTest (d := d) n o)
      (suffix : ChainSuffix d n (i + 2)), suffix.Valid I →
      ∀ (r : def_bits (I.coinWidth (i + 1))),
        ∃ test : def_circuit (SourceCodeWidth d n o (i + 1) + (d.R + (I.feAt (i + 2)).keyLen)) 1,
          circuitGateCost test ≤ circuitGateCost D + n * compilerStageBudget a d ∧
          ∀ (child : def_circuit (i + 1) (d.R + d.R)) (hchild : circuitSize child ≤ d.S)
            (pk : def_bits d.R) (key : def_bits (I.feAt (i + 2)).keyLen),
            let child' : BoundedCircuit d.S (i + 1) (d.levelOutput n o (i + 1)) :=
              ⟨child.comapOutputs (Fin.cast (lowerOutput_eq d (o := o) (by omega))),
                (compiler_circuitSize_comapOutputs_cast _ _).trans_le hchild⟩
            evalCircuit test (bitsAppend (def_code child') (bitsAppend pk key)) 0 =
              I.observeChild cap D suffix within child (paddedSecret pk key) r := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let M := compilerReductionWidth a d
  let K := compilerStageBudget a d
  intro cap D suffix valid r
  let levels := compilerBuildLevel a delta E G resources lambda s n o
  have fits (l : ℕ) (hl : 2 ≤ l) (hin : l ≤ n) : I.levelFits l :=
    (compiler_level_resources a delta E G resources lambda s n o l hl hin).fits
  have steps (k : ℕ) (hk : k + 2 ≤ n) : (levels k hk).HasProcessor K :=
    compiler_step_processor a delta E G resources universal lambda s n o k hk
  have base : 2 * (circuitGateCost (evaluatePaddedCode d.S 1 (d.levelOutput n o 1)) + 1) ≤ M ^ 5 :=
    compiler_base_evaluator_cost_bound a lambda s n o (by omega)
  obtain ⟨rebuild, rebuildSize, rebuildOk⟩ := exists_chainDataCircuit I levels fits K (M ^ 5)
    steps base (i + 1) (by omega) (by omega) r
  obtain ⟨test, testSize, testOk⟩ := exists_observeChildCircuit I within fits cap D suffix valid r rebuild rebuildOk
  refine ⟨test, ?_, testOk⟩
  have hW : d.w ≤ d.outputSize := compiler_width_le_outputSize a lambda s n o
  obtain ⟨_, hShape⟩ := compiler_width_bounds a lambda s n o
  change lambda + s + n + o ≤ d.w at hShape
  have output : codeLength d.outputSize n o ≤ M := compiler_codeLength_le_reductionWidth a lambda s n o
    le_rfl (show n ≤ d.outputSize by omega) (show o ≤ d.outputSize by omega)
  have hM : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
  have hPow : M ^ 5 ≤ K := (Nat.pow_le_pow_right (show 0 < M by omega) (by decide : 5 ≤ 10)).trans
    (Nat.le_add_right _ _)
  have hM' : M ≤ K := (Nat.le_pow (by decide : 0 < 5)).trans hPow
  have hSteps : (i + 2) * K ≤ n * K := Nat.mul_le_mul_right _ within
  rw [show (i + 2) * K = i * K + 2 * K by ring] at hSteps
  change circuitGateCost rebuild ≤ M ^ 5 + (i + 1 - 1) * K at rebuildSize
  simp only [Nat.add_sub_cancel] at rebuildSize
  change circuitGateCost test ≤ circuitGateCost D + circuitGateCost rebuild + codeLength d.outputSize n o at testSize
  change circuitGateCost test ≤ circuitGateCost D + n * K
  omega

theorem compiler_reduction_size_le (a : CompilerScale) (lambda s n o : ℕ)
    {w t : ℕ} (T : def_circuit w 1) :
    let d := compilerDimensions a lambda n s o
    let K := compilerStageBudget a d
    circuitSize T ≤ t + n * K + 2 * K →
      circuitSize T ≤ t + a.reductionOverhead d.w / 2 := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let K := compilerStageBudget a d
  intro hSize
  change circuitSize T ≤ t + n * K + 2 * K at hSize
  have hW : lambda + s + n + o ≤ d.w := (compiler_width_bounds a lambda s n o).2
  have hFactor : (n + 2) * K ≤ 2 ^ 20 * (d.w + 1) * K :=
    Nat.mul_le_mul_right _ (by omega)
  have hHalf : 2 * (2 ^ 20 * (d.w + 1) * K) ≤ a.reductionOverhead d.w :=
    compiler_reduction_budget_le_half a lambda s n o
  rw [show (n + 2) * K = n * K + 2 * K by ring] at hFactor
  change _ ≤ t + a.reductionOverhead d.w / 2
  omega

/-- Reserve space for the ports of the challenge test in addition to its gates. -/
theorem compiler_reduction_test_size (a : CompilerScale) (lambda s n o : ℕ)
    {w t : ℕ} {D : EmitTest (d := compilerDimensions a lambda n s o) n o} (hD : def_test t D)
    (T : def_circuit w 1) :
    let d := compilerDimensions a lambda n s o
    let K := compilerStageBudget a d
    w + 2 ≤ K → circuitGateCost T ≤ circuitGateCost D + n * K + K →
      circuitSize T ≤ t + a.reductionOverhead d.w / 2 := by
  dsimp only
  intro hPorts hCost
  have hGate : circuitGateCost D ≤ t := (circuitGateCost_le_circuitSize _).trans hD
  refine compiler_reduction_size_le a lambda s n o T ?_
  rw [circuitSize_eq_ports_add_gateCost]
  omega

/-- Feed an exposed slot through issuance and one ordinary child, then evaluate the shared
observer of its recursive output. -/
theorem compiler_exposed_slot_test (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (universal : Statements.thm_univ) (lambda s n o i : ℕ) (within : i + 2 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∀ (cap : EmitCap I) (t : ℕ) (D : EmitTest (d := d) n o), def_test t D →
      ∀ (suffix : ChainSuffix d n (i + 2)), suffix.Valid I →
      ∀ (bound : LevelWrapperBound I (i + 2)) (program : def_bits d.P)
        (coins : LevelDraw I (i + 2)) (r : def_bits (I.coinWidth (i + 1))),
        ∃ T : def_circuit (I.generator.wiringWidth + d.P) 1,
          circuitSize T ≤ t + a.reductionOverhead d.w / 2 ∧
          ∀ w, evalCircuit T w 0 = (exposeLevel I coins).observe bound program
            (fun key secret => I.observeChild cap D suffix within (childCircuit I (i + 1) key) secret r) w := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let M := compilerReductionWidth a d
  let K := compilerStageBudget a d
  let F := I.feAt (i + 2)
  intro cap t D hD suffix valid bound program coins r
  let draw := exposeLevel I coins
  have level := compiler_level_resources a delta E G resources lambda s n o (i + 2) (by omega) within
  have sizes (f : BoundedCircuit d.T (d.messageWidth (i + 2)) (d.levelOutput n o (i + 2)))
      (j : def_bits F.joint.coins) :
      let key : EncryptionKey d I.generator.wiringWidth (i + 2) :=
        ⟨resize (FEJoint F f j).1, draw.tape, draw.seed, draw.slot⟩
      circuitSize (compilePEnc I key) ≤ d.S ∧ circuitSize (childCircuit I (i + 1) key) ≤ d.S :=
    compiler_penc_and_child_sizes a delta E G resources lambda s n o i within f j _
      (resize_resize_of_le level.fits.1 _)
  obtain ⟨issue, issueCost, issueOk⟩ := exists_exposedIssuanceCircuit draw bound program
  obtain ⟨child, childCost, childOk⟩ :=
    exists_childFromIssuedCircuit I within draw.tape draw.seed draw.slot level.fits level.efficient sizes
  obtain ⟨observe, observeCost, observeOk⟩ :=
    compiler_lower_observer a delta E G resources universal lambda s n o i within cap D suffix valid r
  let T := observe.comp (child.comp issue)
  refine ⟨T, ?_, ?_⟩
  · have hM : 64 ≤ M := compiler_reductionWidth_ge a lambda s n o
    obtain ⟨hw, _⟩ := compiler_width_bounds a lambda s n o
    change 32 ≤ d.w at hw
    obtain ⟨_, _, hPT, hTD⟩ := compilerDimensions_circuitCaps a lambda n s o
    have hDcap := (compiler_dimensionCap_le_outputSize a lambda s n o).trans
      (compiler_outputSize_le_reductionWidth a lambda s n o)
    have hp : d.P ≤ M := (hPT.trans hTD).trans hDcap
    obtain ⟨_, _, hGenWidth, _, _⟩ := compiler_generator_bounds a delta E G resources lambda s n o
      (show 2 ≤ n by omega)
    have hGenCap : d.w ^ a.gateExponent ≤ d.w ^ a.dimensionExponent :=
      Nat.pow_le_pow_right (by omega) (by unfold CompilerScale.dimensionExponent; omega)
    have hWire : I.generator.wiringWidth ≤ M := hGenWidth.trans (hGenCap.trans hDcap)
    have hIssue := (compiler_issuance_cost_bounds a delta E G resources lambda s n o (i + 2)
      (by omega) within).2
    have hChild : childProcessorCost I i ≤ M ^ 6 :=
      compiler_child_processor_cost a delta E G resources lambda s n o i within
    change circuitSize F.joint.circuit + 3 * (codeLength d.T (d.messageWidth (i + 2))
      (d.levelOutput n o (i + 2)) + F.joint.coins) ≤ 7 * M at hIssue
    change circuitGateCost issue ≤ circuitSize F.joint.circuit + 3 * (codeLength d.T (d.messageWidth (i + 2))
      (d.levelOutput n o (i + 2)) + F.joint.coins) at issueCost
    change circuitGateCost observe ≤ circuitGateCost D + n * K at observeCost
    have hLin : 7 * M ≤ M ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
    have hQuad : M ^ 2 ≤ M ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hPower : 2 * M ^ 6 ≤ M ^ 10 := calc
      _ ≤ M ^ 6 * M := (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (by omega))
      _ = M ^ 7 := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    have hLocal : 7 * M + M ^ 6 ≤ K :=
      (show 7 * M + M ^ 6 ≤ 2 * M ^ 6 by omega).trans (hPower.trans (Nat.le_add_right _ _))
    apply compiler_reduction_test_size a lambda s n o hD T
    · change I.generator.wiringWidth + d.P + 2 ≤ K
      omega
    · change circuitGateCost T ≤ circuitGateCost D + n * K + K
      simp only [T, circuitGateCost_comp]
      omega
  · intro w
    rw [eval_comp, eval_comp, issueOk, childOk]
    let visible := ProgramSlot.make I.generator draw.wiring draw.seed program
    let f := levelFunction I bound (exposeSlot visible (decodeProgramSlot w) draw.slot)
    let j := draw.issuance
    let issued := FEJoint F f j
    let key : EncryptionKey d I.generator.wiringWidth (i + 2) :=
      ⟨resize issued.1, draw.tape, draw.seed, draw.slot⟩
    exact observeOk (childCircuit I (i + 1) key) (sizes f j).2 key.publicKey issued.2

end Obfuscation

end
