module

public import Obfuscation.Lib.CompilerProof.SizeCircuits
public import Obfuscation.Lib.CompilerDimensionBounds
public import Obfuscation.Proofs.thm_univ
public import Obfuscation.Statements.thm_compiler
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Obfuscation

open Cslib.Circuits Compiler

theorem compiler_width_bounds (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    32 ≤ d.w ∧ lambda + s + n + o ≤ d.w := by
  change 32 ≤ a.width lambda n s o ∧ lambda + s + n + o ≤ a.width lambda n s o
  unfold CompilerScale.width
  omega

private theorem compiler_gateExponent_pos (a : CompilerScale) : 1 ≤ a.gateExponent := by
  unfold CompilerScale.gateExponent
  omega

private theorem compiler_circuitExponent_ge_two (a : CompilerScale) : 2 ≤ a.circuitExponent := by
  unfold CompilerScale.circuitExponent CompilerScale.savingDenominator
  have hp : 0 < (2 : ℕ) * (6 * a.gateExponent + 128 +
      (a.gateExponent + 3) * a.succinctExponent) * (a.savingDenominatorOffset + 2) := by positivity
  omega

theorem compiler_level_shape (a : CompilerScale) (lambda s n o i : ℕ) (level : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    i + d.levelOutput n o i ≤ d.S := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  obtain ⟨hw, hshape⟩ := compiler_width_bounds a lambda s n o
  change 32 ≤ d.w at hw
  change lambda + s + n + o ≤ d.w at hshape
  have hTwoW : 2 * d.w ≤ d.S := calc
    _ ≤ d.w * d.w := Nat.mul_le_mul_right _ (by omega)
    _ = d.w ^ 2 := (pow_two _).symm
    _ ≤ d.S := Nat.pow_le_pow_right (by omega) (compiler_circuitExponent_ge_two a)
  have hR : d.w ^ (4 * a.gateExponent + 64) * d.R ≤ d.S :=
    (compilerDimensions_circuitCaps a lambda n s o).1
  have hR' : 4 * d.R ≤ d.S := by
    have hpow : 4 ≤ d.w ^ (4 * a.gateExponent + 64) :=
      (show 4 ≤ d.w by omega).trans (Nat.le_pow (by omega))
    exact (Nat.mul_le_mul_right _ hpow).trans hR
  change i + d.levelOutput n o i ≤ d.S
  unfold CompilerDimensions.levelOutput
  split <;> omega

theorem compiler_generator_bounds (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o : ℕ) (hlevel : 2 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    GenBounded I.generator a.generatorExponent ∧
      d.d ≤ d.w ^ a.gateExponent ∧ I.generator.wiringWidth ≤ d.w ^ a.gateExponent ∧
      I.generator.sampleWiring.coins ≤ d.w ^ a.gateExponent ∧
      circuitSize I.generator.step ≤ d.w ^ a.gateExponent := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  have hgen : GenBounded I.generator a.generatorExponent := resources.2.2.2.2.2.2.2.2 lambda s n o hlevel
  have hBg : 1 ≤ a.generatorExponent := resources.2.2.1
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hexp : a.seedExponent * a.generatorExponent ≤ a.gateExponent := by
    unfold CompilerScale.gateExponent
    omega
  have hPow : d.d ^ a.generatorExponent ≤ d.w ^ a.gateExponent := by
    change (d.w ^ a.seedExponent) ^ a.generatorExponent ≤ _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) hexp
  exact ⟨hgen, (Nat.le_pow (show 0 < a.generatorExponent by omega)).trans hPow,
    hgen.2.1.trans hPow, hgen.2.2.1.trans hPow, hgen.2.2.2.2.trans hPow⟩

theorem compiler_wrapper_size_bound (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (base : 2 ≤ i) (level : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∀ slots : Bool → ProgramSlot I.generator.wiringWidth d.P,
      circuitSize (wrapper I.generator (I.universal i).evaluator slots) ≤ d.T := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let H := d.w ^ a.gateExponent
  intro slots
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  obtain ⟨hgen, hd, _, _, hstep⟩ := compiler_generator_bounds a delta E G resources lambda s n o
    (base.trans level)
  change d.d ≤ H at hd
  change circuitSize I.generator.step ≤ H at hstep
  have hU : circuitSize (I.universal i).evaluator ≤ 2 * d.P :=
    (universalEvaluatorSizeBounds d.S i (d.levelOutput n o i)
      (compilerDimensions_sourceCap_pos a lambda n s o)
      (compiler_level_shape a lambda s n o i level)).2
  have hS : 0 < d.S := compilerDimensions_sourceCap_pos a lambda n s o
  have hP : 1 ≤ d.P := by
    change 1 ≤ 2 ^ 20 * d.S * Nat.clog 2 (d.S + 2)
    have : 0 < Nat.clog 2 (d.S + 2) := Nat.clog_pos (by decide) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by decide) hS) this
  have hH : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hpH : d.P ≤ d.P * H := by simpa using Nat.mul_le_mul_left d.P hH
  have hhP : H ≤ d.P * H := by simpa using Nat.mul_le_mul_right H hP
  have hPh : d.P * circuitSize I.generator.step ≤ d.P * H := Nat.mul_le_mul_left _ hstep
  have hw10 : 52 ≤ d.w ^ 10 := calc
    52 ≤ (32 : ℕ) ^ 2 := by decide
    _ ≤ d.w ^ 2 := Nat.pow_le_pow_left hw _
    _ ≤ d.w ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ circuitSize (I.universal i).evaluator + d.d + 1 +
        2 * (d.P * circuitSize I.generator.step) + 41 * d.P + 5 :=
      wrapper_size_le I.generator hgen.1 (I.universal i).evaluator slots
    _ ≤ 52 * (d.P * H) := by omega
    _ = 52 * H * d.P := by ring
    _ ≤ d.w ^ 10 * H * d.P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw10)
    _ = d.T := by
      change d.w ^ 10 * d.w ^ a.gateExponent * d.P = d.w ^ (a.gateExponent + 10) * d.P
      rw [← pow_add, Nat.add_comm 10]

theorem compiler_ciphertext_pos (a : CompilerScale) (lambda s n o : ℕ) :
    1 ≤ (compilerDimensions a lambda n s o).R := by
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hT : 1 ≤ d.T := (compilerDimensions_circuitCaps a lambda n s o).2.1
  change 1 ≤ compilerRootCeil a.savingDenominator
    (d.w ^ ((a.gateExponent + 3) * a.succinctExponent * a.savingDenominator) *
      d.T ^ (a.savingDenominator - 1))
  unfold compilerRootCeil
  have hprod : 0 < d.w ^ ((a.gateExponent + 3) * a.succinctExponent * a.savingDenominator) *
      d.T ^ (a.savingDenominator - 1) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hT)
  simp [Nat.ne_of_gt hprod]

theorem compiler_R_le_dimension_cap (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    d.R ≤ d.w ^ a.dimensionExponent := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hR : d.w ^ (4 * a.gateExponent + 64) * d.R ≤ d.S :=
    (compilerDimensions_circuitCaps a lambda n s o).1
  have hR' : d.R ≤ d.S := by
    have hb : 1 ≤ d.w ^ (4 * a.gateExponent + 64) := Nat.one_le_pow _ _ (by omega)
    exact (by simpa using Nat.mul_le_mul_right d.R hb : d.R ≤ _).trans hR
  refine hR'.trans (Nat.pow_le_pow_right (show 0 < d.w by omega) ?_)
  dsimp [CompilerScale.dimensionExponent]
  omega

/-- The frame fits because the encoded length field has width at most the raw key cap. -/
theorem compiler_secret_fit (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    d.R + d.secretLengthWidth + d.secretKeyCap ≤ d.secretWidth := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let M := d.w ^ a.dimensionExponent
  let K := d.secretKeyCap
  have hR : d.R ≤ M := compiler_R_le_dimension_cap a lambda s n o
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hM : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hK : 1 ≤ K := Nat.one_le_pow _ _ (show 0 < d.w by omega)
  have hlen : d.secretLengthWidth ≤ K := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := K))
  have hMK : M ≤ M * K := by simpa using Nat.mul_le_mul_left M hK
  have hKM : K ≤ M * K := by simpa using Nat.mul_le_mul_right K hM
  have hSix : 3 ≤ d.w ^ 6 := (show 3 ≤ d.w by omega).trans (Nat.le_pow (by decide))
  change d.R + d.secretLengthWidth + K ≤ d.secretWidth
  calc
    _ ≤ 3 * (M * K) := by omega
    _ ≤ d.w ^ 6 * (M * K) := Nat.mul_le_mul_right _ hSix
    _ = d.secretWidth := by
      change _ = d.w ^ (a.dimensionExponent + 6 + a.secretKeyExponent)
      dsimp [M, K, d, compilerDimensions, CompilerScale.dimensionsAt]
      simp only [← pow_add]
      congr 1
      omega

/-- Bounds for the actual FE instance, after certifying that its function class is inhabited. -/
structure CompilerLevelResources (a : CompilerScale) (delta : ℝ) {d : CompilerDimensions}
    {n o : ℕ} (I : Input d n o) (i : ℕ) : Prop where
  correct : FECorrect (I.feAt i)
  succinct : FESuccinct (I.feAt i) a.succinctExponent delta
  efficient : FEEfficient (I.feAt i) a.efficiencyExponent
  fits : I.levelFits i
  jointCoins : (I.feAt i).joint.coins ≤ d.secretKeyCap
  decSize : circuitSize (I.feAt i).dec ≤ d.secretKeyCap
  jointSize : circuitSize (I.feAt i).joint.circuit ≤ d.secretKeyCap
  compSize : circuitSize (I.feAt i).comp ≤ d.secretKeyCap
  encSize : ∀ (f : BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i))
    (j : def_bits (I.feAt i).joint.coins),
    circuitSize ((I.feAt i).compileEnc (FEJoint (I.feAt i) f j).1) ≤ d.R

theorem compiler_level_resources (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (base : 2 ≤ i) (level : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    CompilerLevelResources a delta (d := d) I i := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let F := I.feAt i
  let M := d.w ^ a.dimensionExponent
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hT : 1 ≤ d.T := (compilerDimensions_circuitCaps a lambda n s o).2.1
  have hTcap : d.T ≤ M := (compilerDimensions_circuitCaps a lambda n s o).2.2.2
  have hmu : 0 < d.mu := Nat.pow_pos (show 0 < d.w by omega)
  have hgen : 1 ≤ a.generatorExponent := resources.2.2.1
  have hsaving : (a.savingDenominator : ℝ)⁻¹ ≤ delta := resources.2.2.2.2.2.2.1
  have hResource := resources.2.2.2.2.2.2.2.1
  have hMessage := (compilerDimensions_messageCaps a hgen lambda n s o i level).1
  have hCap : d.mu + d.messageWidth i + 2 ≤ M := hMessage.trans
    (Nat.pow_le_pow_right (show 0 < d.w by omega) (by unfold CompilerScale.dimensionExponent; omega))
  let slots : Bool → ProgramSlot I.generator.wiringWidth d.P := fun _ =>
    ⟨fun _ => false, fun _ => false⟩
  have hWrapper := compiler_wrapper_size_bound a delta E G resources lambda s n o i base level slots
  have nonempty : Nonempty (BoundedCircuit d.T (d.messageWidth i) (d.levelOutput n o i)) :=
    ⟨⟨wrapper I.generator (I.universal i).evaluator slots, hWrapper⟩⟩
  obtain ⟨hc, hs, he⟩ := hResource d.mu (d.messageWidth i) d.T (d.levelOutput n o i)
    hmu hT nonempty
  have hGap : FEBudget d.mu (d.messageWidth i) d.T a.succinctExponent delta ≤ (d.R : ℝ) := by
    refine le_trans ?_ (compilerDimensions_feBudget_le_rounding a lambda n s o i hMessage)
    unfold FEBudget
    have hTp : (1 : ℝ) ≤ (d.T : ℝ) := by exact_mod_cast hT
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hTp (by linarith)) (by positivity)
  have hPoly : (d.mu + d.messageWidth i + d.T) ^ a.efficiencyExponent ≤ d.secretKeyCap := by
    rw [show d.secretKeyCap = (d.w ^ (a.dimensionExponent + 1)) ^ a.efficiencyExponent by
      change d.w ^ (a.efficiencyExponent * (a.dimensionExponent + 1)) = _
      rw [← pow_mul, Nat.mul_comm]]
    apply Nat.pow_le_pow_left
    have hMul : 3 * M ≤ d.w * M := Nat.mul_le_mul_right _ (by omega)
    have heq : d.w * M = d.w ^ (a.dimensionExponent + 1) := by simp [M, pow_succ, Nat.mul_comm]
    omega
  have hpk : F.pkLen ≤ d.R := by exact_mod_cast (hs.2.2.1.trans hGap)
  have hct : F.ctLen ≤ d.R := by exact_mod_cast (hs.2.2.2.1.trans hGap)
  have hcoin : F.enc.coins ≤ d.R := by exact_mod_cast (hs.2.2.2.2.1.trans hGap)
  have hkey : F.keyLen ≤ d.secretKeyCap := he.2.2.2.1.trans hPoly
  have hframe : d.R + d.secretLengthWidth + d.secretKeyCap ≤ d.secretWidth :=
    compiler_secret_fit a lambda s n o
  have fits : I.levelFits i := by
    change F.pkLen ≤ d.R ∧ F.ctLen ≤ d.R ∧ F.enc.coins ≤ d.R ∧ F.keyLen ≤ d.secretKeyCap ∧
      d.R + d.secretLengthWidth + F.keyLen ≤ d.secretWidth
    exact ⟨hpk, hct, hcoin, hkey, by omega⟩
  refine ⟨hc, hs, he, fits, he.2.2.1.trans hPoly,
    he.2.1.trans hPoly, he.1.trans hPoly, he.2.2.2.2.1.trans hPoly, ?_⟩
  intro f j
  exact_mod_cast ((hs.2.2.2.2.2 f j).1.trans hGap)

theorem compiler_child_size_bound (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o i : ℕ) (base : 1 ≤ i) (level : i + 1 ≤ n) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    let levelFE := I.feAt (i + 1)
    ∀ (f : BoundedCircuit d.T (d.messageWidth (i + 1)) (d.levelOutput n o (i + 1)))
      (j : def_bits levelFE.joint.coins) (key : EncryptionKey d I.generator.wiringWidth (i + 1)),
      resize key.publicKey = (FEJoint levelFE f j).1 →
      circuitSize (compilePEnc I key) ≤ d.w ^ (2 * a.gateExponent + 16) * d.R ∧
        circuitSize (childCircuit I i key) ≤ d.S := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  let H := d.w ^ a.gateExponent
  intro f j key hkey
  obtain ⟨hw, hshape⟩ := compiler_width_bounds a lambda s n o
  change 32 ≤ d.w at hw
  change lambda + s + n + o ≤ d.w at hshape
  obtain ⟨hgen, hd, _, _, hstep⟩ := compiler_generator_bounds a delta E G resources lambda s n o (by omega)
  change d.d ≤ H at hd
  change circuitSize I.generator.step ≤ H at hstep
  have hE := compiler_level_resources a delta E G resources lambda s n o (i + 1) (by omega) level
  have hEnc : circuitSize ((I.feAt (i + 1)).compileEnc (resize key.publicKey)) ≤ d.R := by
    rw [hkey]
    exact hE.encSize f j
  have hi : i + 1 ≤ H :=
    (show i + 1 ≤ d.w by omega).trans (Nat.le_pow (by have := compiler_gateExponent_pos a; omega))
  have hH : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hR : 1 ≤ d.R := compiler_ciphertext_pos a lambda s n o
  let Q := H * H * d.R
  have hQQ : H * H ≤ Q := by simpa [Q] using Nat.mul_le_mul_left (H * H) hR
  have hHQ : H ≤ Q := (by simpa using Nat.mul_le_mul_left H hH : H ≤ H * H).trans hQQ
  have hRQ : d.R ≤ Q := by
    have hHH := Nat.mul_le_mul hH hH
    simpa [Q] using Nat.mul_le_mul_right d.R hHH
  have hHR : d.R * H ≤ Q := calc
    _ ≤ d.R * (H * H) := Nat.mul_le_mul_left _
      (by simpa using Nat.mul_le_mul_left H hH)
    _ = Q := by simp [Q, Nat.mul_comm]
  have hPath : (i + 1) * (circuitSize I.generator.step + 19 * d.d + 24) ≤
      H * (20 * H + 24) := Nat.mul_le_mul hi (by omega)
  have hExpand : d.R * circuitSize I.generator.step ≤ d.R * H := Nat.mul_le_mul_left _ hstep
  have hUpper : 70 ≤ d.w ^ 16 := calc
    70 ≤ (32 : ℕ) ^ 2 := by decide
    _ ≤ d.w ^ 2 := Nat.pow_le_pow_left hw _
    _ ≤ d.w ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
  have hPEnc : circuitSize (compilePEnc I key) ≤ d.w ^ (2 * a.gateExponent + 16) * d.R := calc
    _ ≤ (i + 1) + 2 * d.d + 12 * d.R + 8 +
        (i + 1) * (circuitSize I.generator.step + 19 * d.d + 24) +
        d.R * circuitSize I.generator.step +
        circuitSize ((I.feAt (i + 1)).compileEnc (resize key.publicKey)) :=
      compilePEnc_size_le I hgen.1 key
    _ ≤ 3 * H + 13 * d.R + 8 + 20 * (H * H) + 24 * H + d.R * H := by
      rw [show H * (20 * H + 24) = 20 * (H * H) + 24 * H by ring] at hPath
      omega
    _ ≤ 70 * Q := by omega
    _ ≤ d.w ^ 16 * Q := Nat.mul_le_mul_right _ hUpper
    _ = _ := by
      dsimp only [Q, H]
      rw [show 2 * a.gateExponent + 16 = 16 + (a.gateExponent + a.gateExponent) by omega,
        pow_add, pow_add]
      ring
  refine ⟨hPEnc, (childCircuit_size_le_twice I i key).trans ?_⟩
  have hLarge : 2 * d.w ^ (2 * a.gateExponent + 16) ≤ d.w ^ (4 * a.gateExponent + 64) := calc
    _ ≤ d.w * d.w ^ (2 * a.gateExponent + 16) := Nat.mul_le_mul_right _ (by omega)
    _ = d.w ^ (2 * a.gateExponent + 16 + 1) :=
      (Nat.mul_comm _ _).trans (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ 2 * (d.w ^ (2 * a.gateExponent + 16) * d.R) := Nat.mul_le_mul_left 2 hPEnc
    _ = 2 * d.w ^ (2 * a.gateExponent + 16) * d.R := by ring
    _ ≤ d.w ^ (4 * a.gateExponent + 64) * d.R := Nat.mul_le_mul_right _ hLarge
    _ ≤ d.S := (compilerDimensions_circuitCaps a lambda n s o).1

@[simp] theorem compiler_circuitSize_comapOutputs_cast {i o p : ℕ} (C : def_circuit i o)
    (h : p = o) : circuitSize (C.comapOutputs (Fin.cast h)) = circuitSize C := by
  cases h
  simp [circuitSize_eq_ports_add_gateCost]

theorem compiler_source_size (a : CompilerScale) (lambda s n o : ℕ)
    (C : BoundedCircuit s n o) :
    let d := compilerDimensions a lambda n s o
    circuitSize (C.val.comapOutputs (Fin.cast (by simp [CompilerDimensions.levelOutput]) :
      Fin (d.levelOutput n o n) → Fin o)) ≤ d.S := by
  dsimp only
  obtain ⟨_, hshape⟩ := compiler_width_bounds a lambda s n o
  rw [compiler_circuitSize_comapOutputs_cast]
  exact C.property.trans ((show s ≤ (compilerDimensions a lambda n s o).w by omega).trans
    (Nat.le_pow (by have := compiler_circuitExponent_ge_two a; omega)))

theorem compiler_secret_size_caps (a : CompilerScale) (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    d.w ≤ d.secretWidth ∧ d.R ≤ d.secretWidth ∧ d.secretKeyCap ≤ d.secretWidth ∧
      d.w ^ a.gateExponent ≤ d.secretWidth := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have hw : 0 < d.w := (by decide : 0 < 32).trans_le (compiler_width_bounds a lambda s n o).1
  have hD : a.dimensionExponent ≤ a.secretExponent := by unfold CompilerScale.secretExponent; omega
  have hZ : a.secretKeyExponent ≤ a.secretExponent := by unfold CompilerScale.secretExponent; omega
  have hc : a.gateExponent ≤ a.dimensionExponent := by unfold CompilerScale.dimensionExponent; omega
  have hW : 0 < a.secretExponent := by unfold CompilerScale.secretExponent; omega
  exact ⟨Nat.le_pow hW, (compiler_R_le_dimension_cap a lambda s n o).trans
    (Nat.pow_le_pow_right hw hD), Nat.pow_le_pow_right hw hZ,
    Nat.pow_le_pow_right hw (hc.trans hD)⟩

private theorem compiler_levelOutput_le_secret (a : CompilerScale) (lambda s n o i : ℕ) :
    let d := compilerDimensions a lambda n s o
    d.levelOutput n o i ≤ 2 * d.secretWidth := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  have ho : o ≤ d.w := by
    have h : lambda + s + n + o ≤ d.w := (compiler_width_bounds a lambda s n o).2
    omega
  have hR : d.R ≤ d.secretWidth := (compiler_secret_size_caps a lambda s n o).2.1
  have hw : d.w ≤ d.secretWidth := (compiler_secret_size_caps a lambda s n o).1
  change d.levelOutput n o i ≤ 2 * d.secretWidth
  unfold CompilerDimensions.levelOutput
  split <;> omega

private theorem compiler_evaluator_gateCost (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∀ {i : ℕ}, i ≤ n → ∀ chain : Chain d n o i,
      circuitGateCost (I.evaluator chain) ≤ (i + 1) * (32 * d.secretWidth) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I : Input d n o := compilerInput a lambda s n o E G
  change ∀ {i : ℕ}, i ≤ n → ∀ chain : Chain d n o i,
    circuitGateCost (I.evaluator chain) ≤ (i + 1) * (32 * d.secretWidth)
  have hOut (i : ℕ) : d.levelOutput n o i ≤ 2 * d.secretWidth :=
    compiler_levelOutput_le_secret a lambda s n o i
  have hR : d.R ≤ d.secretWidth := (compiler_secret_size_caps a lambda s n o).2.1
  have hK : d.secretKeyCap ≤ d.secretWidth := (compiler_secret_size_caps a lambda s n o).2.2.1
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hW : d.w ≤ d.secretWidth := (compiler_secret_size_caps a lambda s n o).1
  intro i hi chain
  induction chain with
  | zero v =>
    have h := hOut 0
    simp only [Input.evaluator, gateCost_literal]
    omega
  | table left right =>
    have h := hOut 1
    have hm := gateCost_muxCircuit_le (d.levelOutput n o 1)
    simp only [Input.evaluator, select, circuitGateCost_comp, circuitGateCost_append,
      gateCost_inputs, gateCost_literal, Nat.zero_add]
    omega
  | @next j fit lower padded ih =>
    have h := ih (by omega)
    have hFE := compiler_level_resources a delta E G resources lambda s n o (j + 2) (by omega) fit
    have hkey : (I.feAt (j + 2)).keyLen ≤ d.secretKeyCap := hFE.fits.2.2.2.1
    have hdec : circuitGateCost (I.feAt (j + 2)).dec ≤ d.secretKeyCap :=
      (circuitGateCost_le_circuitSize _).trans hFE.decSize
    have hresize := gateCost_resizeCircuit_le d.R (I.feAt (j + 2)).ctLen
    have hmux := gateCost_muxCircuit_le d.R
    have hOut' := hOut (j + 2)
    simp only [Input.evaluator]
    split
    · rw [gateCost_literal]
      have hunit : 32 * d.secretWidth ≤ (j + 2 + 1) * (32 * d.secretWidth) :=
        by simpa using Nat.mul_le_mul_right (32 * d.secretWidth) (show 1 ≤ j + 2 + 1 by omega)
      omega
    · simp only [circuitGateCost_comp, circuitGateCost_append, circuitGateCost_comapOutputs,
        circuitGateCost_mapInputs, gateCost_inputs, gateCost_literal, Nat.zero_add]
      rw [show j + 2 + 1 = (j + 1 + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega

theorem compiler_evaluator_size (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o : ℕ) {i : ℕ} (hi : i ≤ n)
    (chain : Chain (compilerDimensions a lambda n s o) n o i) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    circuitSize (I.evaluator chain) ≤ d.outputSize := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I : Input d n o := compilerInput a lambda s n o E G
  change circuitSize (I.evaluator chain) ≤ d.outputSize
  have hg : circuitGateCost (I.evaluator chain) ≤ (i + 1) * (32 * d.secretWidth) :=
    compiler_evaluator_gateCost a delta E G resources lambda s n o hi chain
  have hOut : d.levelOutput n o i ≤ 2 * d.secretWidth :=
    compiler_levelOutput_le_secret a lambda s n o i
  obtain ⟨_, hshape⟩ := compiler_width_bounds a lambda s n o
  change lambda + s + n + o ≤ d.w at hshape
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hW : d.w ≤ d.secretWidth := (compiler_secret_size_caps a lambda s n o).1
  have hiw : i ≤ d.w := by omega
  have hiw' : i + 1 ≤ 2 * d.w := by omega
  have hAdd : i + 2 * d.levelOutput n o i ≤ 5 * d.secretWidth := by omega
  have hGate : (i + 1) * (32 * d.secretWidth) ≤ 64 * d.w * d.secretWidth := calc
    _ ≤ (2 * d.w) * (32 * d.secretWidth) := Nat.mul_le_mul_right _ hiw'
    _ = _ := by ring
  have hbase : 69 ≤ d.w ^ 3 := calc
    69 ≤ (32 : ℕ) ^ 3 := by decide
    _ ≤ d.w ^ 3 := Nat.pow_le_pow_left hw _
  rw [circuitSize_eq_ports_add_gateCost]
  calc
    _ ≤ (64 * d.w + 5) * d.secretWidth := by rw [Nat.add_mul]; omega
    _ ≤ (69 * d.w) * d.secretWidth := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (d.w ^ 3 * d.w) * d.secretWidth :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbase)
    _ = d.outputSize := by
      change (d.w ^ 3 * d.w) * d.w ^ a.secretExponent = d.w ^ (a.secretExponent + 4)
      rw [← pow_succ _ 3, ← pow_add, Nat.add_comm 4]

private theorem compiler_coinWidth_le (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    ∀ i ≤ n, I.coinWidth i ≤ i * (2 * d.w * d.secretWidth) := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I : Input d n o := compilerInput a lambda s n o E G
  change ∀ i ≤ n, I.coinWidth i ≤ i * (2 * d.w * d.secretWidth)
  obtain ⟨_, hshape⟩ := compiler_width_bounds a lambda s n o
  change lambda + s + n + o ≤ d.w at hshape
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  obtain ⟨hW, _, hK, hG⟩ := compiler_secret_size_caps a lambda s n o
  change d.w ≤ d.secretWidth at hW
  change d.secretKeyCap ≤ d.secretWidth at hK
  change d.w ^ a.gateExponent ≤ d.secretWidth at hG
  intro i
  induction i with
  | zero => simp [Input.coinWidth]
  | succ i ih =>
    cases i with
    | zero => simp [Input.coinWidth]
    | succ j =>
      intro hj
      have hjn : j + 2 ≤ n := hj
      have hPrev := ih (by omega)
      have hFE := compiler_level_resources a delta E G resources lambda s n o (j + 2) (by omega) hjn
      obtain ⟨_, hSeed, _, hWire, _⟩ :=
        compiler_generator_bounds a delta E G resources lambda s n o (by omega)
      have hSeed' : d.d ≤ d.secretWidth := hSeed.trans hG
      have hWire' : I.generator.sampleWiring.coins ≤ d.secretWidth := hWire.trans hG
      have hJoint : (I.feAt (j + 2)).joint.coins ≤ d.secretWidth := hFE.jointCoins.trans hK
      have hTree : (j + 2 + 1) * I.generator.sampleWiring.coins ≤ (d.w + 1) * d.secretWidth :=
        Nat.mul_le_mul (by omega) hWire'
      have hWidth : LevelCoins.width d.d I.generator.sampleWiring.coins (j + 2)
          (I.feAt (j + 2)).joint.coins ≤ 2 * d.w * d.secretWidth := by
        unfold LevelCoins.width
        have hTwo : (d.w + 8) * d.secretWidth ≤ (2 * d.w) * d.secretWidth :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at hTwo
        simp only [Nat.add_mul, Nat.one_mul] at hTree ⊢
        omega
      rw [Input.coinWidth]
      change LevelCoins.width d.d I.generator.sampleWiring.coins (j + 2) (I.feAt (j + 2)).joint.coins +
        I.coinWidth (j + 1) ≤ ((j + 1) + 1) * (2 * d.w * d.secretWidth)
      rw [Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add hWidth hPrev).trans_eq (Nat.add_comm _ _)

theorem compiler_coins_size (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    let I := compilerInput a lambda s n o E G
    I.coinWidth n ≤ d.w ^ a.workExponent := by
  dsimp only
  let d := compilerDimensions a lambda n s o
  let I := compilerInput a lambda s n o E G
  have hw : 32 ≤ d.w := (compiler_width_bounds a lambda s n o).1
  have hn : n ≤ d.w := by
    have h := (compiler_width_bounds a lambda s n o).2
    change n ≤ (compilerDimensions a lambda n s o).w
    omega
  have hW : 2 * d.w ^ 2 ≤ d.w ^ 4 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
    exact Nat.mul_le_mul_right _
      ((show 2 ≤ d.w by omega).trans (Nat.le_pow (by decide)))
  calc
    I.coinWidth n ≤ n * (2 * d.w * d.secretWidth) :=
      compiler_coinWidth_le a delta E G resources lambda s n o n le_rfl
    _ ≤ d.w * (2 * d.w * d.secretWidth) := Nat.mul_le_mul_right _ hn
    _ = (2 * d.w ^ 2) * d.secretWidth := by ring
    _ ≤ d.w ^ 4 * d.secretWidth := Nat.mul_le_mul_right _ hW
    _ = d.w ^ a.workExponent := by
      change d.w ^ 4 * d.w ^ a.secretExponent = d.w ^ (a.secretExponent + 4)
      rw [← pow_add, Nat.add_comm 4]

theorem compiler_io_size (a : CompilerScale) (delta : ℝ) (E : FEFamily)
    (G : GenFamily) (resources : Statements.CompilerResources a delta E G)
    (lambda s n o : ℕ) :
    let d := compilerDimensions a lambda n s o
    let O := def_compiler_io a E G lambda s n o
    IOSize O (Statements.compilerSizePolynomial a) ∧ O.coins ≤ d.w ^ a.workExponent := by
  dsimp only
  refine ⟨?_, compiler_coins_size a delta E G resources lambda s n o⟩
  simp only [IOSize, def_compiler_io, Statements.compilerSizePolynomial, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.C_add]
  change (a.width lambda n s o) ^ a.workExponent ≤ _
  rw [show a.width lambda n s o = lambda + (s + n + o + a.width 0 0 0 0) by
    unfold CompilerScale.width
    omega]

end Obfuscation

end
