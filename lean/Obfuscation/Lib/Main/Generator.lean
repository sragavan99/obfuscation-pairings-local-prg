module

public import Obfuscation.Defs.Theorem.MainConstruction
import Obfuscation.Lib.SPRG.GeneratorLengths
import Obfuscation.Proofs.rem_prg_from_hypothesis

/-!
Checks the generator side of Theorem 1 and its polynomial reserve, using the
every-length family of rem:prg-from-hypothesis.
Outside Lean: Mathlib.Analysis.SpecialFunctions.Pow.Real (Real.rpow_mul,
Real.rpow_natCast, Real.rpow_le_rpow and Real.rpow_le_rpow_of_exponent_le),
Mathlib.Algebra.Order.Archimedean.Basic (exists_rat_btwn),
Mathlib.Algebra.Order.Floor.Semiring (Nat.le_ceil and Nat.floor_le_of_le),
Mathlib.Algebra.Polynomial.Eval.Defs (Polynomial.eval_comp and evaluation
of sums, products and powers), Mathlib.Algebra.Order.BigOperators.Group.Finset
(Finset.sum_le_sum), Mathlib.Basic.NNReal.Defs (Real.toNNReal_mono),
Mathlib.Algebra.Order.GroupWithZero.Basic (pow_le_one₀) and
Mathlib.Algebra.Order.Monoid.Unbundled.Pow (pow_le_pow_right_of_le_one').
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem.MainProof

open scoped NNReal

/-- Generator data fixed before the shape, security mass and test cap. -/
structure GeneratorSupply (B : SPRG.Family) (e A : ℕ) where
  compression : ℚ
  generator : GenFamily
  seedExponent : ℕ
  generatorExponent : ℕ
  reserve : Polynomial ℕ
  compression_pos : 0 < compression
  compression_lt : (compression : ℝ) < B.stretch / (1 + B.stretch)
  seedExponent_pos : 0 < seedExponent
  generatorExponent_pos : 1 ≤ generatorExponent
  bounded : ∀ k ≥ 2, GenBounded (generator k) generatorExponent
  uniform : GenUniform generator
  realizes : RealizesGenerator B e compression generator
  widthBounds : ∀ w ≥ 32,
    w ^ 5 ≤ generatorTapeCount e compression (w ^ seedExponent) ∧
    2 * w ^ seedExponent ≤ SPRG.outputLength
      (generatorNativeSeed compression (w ^ seedExponent)) B.stretch ∧
    w ^ (5 * A) ≤ generatorNativeSeed compression (w ^ seedExponent)
  secure : ∀ w ≥ 32, ∀ (theta : unitInterval), 0 < (theta : ℝ) →
    ∀ (t : ℕ) (eps : ℝ≥0),
      (B.atLength (generatorNativeSeed compression (w ^ seedExponent))).Secure
        theta (t + reserve.eval w) eps →
      def_gen_secure (generator (w ^ seedExponent)) t
        ((generatorTapeCount e compression (w ^ seedExponent) : ℝ≥0) * eps +
          MainConstruction.badMass theta (w ^ 5))

theorem GeneratorSupply.compilerBounded {B : SPRG.Family} {e A : ℕ}
    (G : GeneratorSupply B e A) (scale : CompilerScale)
    (hSeed : scale.seedExponent = G.seedExponent)
    (hGenerator : scale.generatorExponent = G.generatorExponent)
    (lambda s n o : ℕ) :
    GenBounded (G.generator (compilerDimensions scale lambda n s o).d) scale.generatorExponent := by
  rw [hGenerator]
  apply G.bounded
  change 2 ≤ scale.width lambda n s o ^ scale.seedExponent
  have hWidth : 2 ≤ scale.width lambda n s o := by
    unfold CompilerScale.width
    omega
  exact hWidth.trans (Nat.le_pow (hSeed ▸ G.seedExponent_pos))

private theorem exists_seedExponent {B : SPRG.Family} (hStretch : 0 < B.stretch) (e A : ℕ)
    {compression : ℚ} (hCompression : 0 < compression)
    (hCompressionLt : (compression : ℝ) < B.stretch / (1 + B.stretch))
    {activityOnset : ℕ}
    (hActive : ∀ k ≥ activityOnset, 2 ≤ k → generatorIsActive B e compression k) :
    ∃ degree : ℕ, 0 < degree ∧ ∀ w ≥ 32,
      w ^ 5 ≤ generatorTapeCount e compression (w ^ degree) ∧
      2 * w ^ degree ≤ SPRG.outputLength (generatorNativeSeed compression (w ^ degree)) B.stretch ∧
      w ^ (5 * A) ≤ generatorNativeSeed compression (w ^ degree) := by
  have hCompressionReal : 0 < (compression : ℝ) := Rat.cast_pos.mpr hCompression
  have hCompressionOne := generatorCompression_lt_one hStretch hCompressionLt
  let power := min ((compression : ℝ) / 2) (1 - (compression : ℝ))
  have hPower : 0 < power := lt_min (by positivity) (sub_pos.mpr hCompressionOne)
  have hPowerLt : power < (compression : ℝ) :=
    (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨tapeOnset, hTape⟩ := eventual_generatorTapeCount hCompressionOne e hPower hPowerLt
  let ceiling := Nat.ceil ((5 + 5 * (A : ℝ)) / power)
  let degree := max (max activityOnset tapeOnset) (max 1 ceiling)
  have hDegree : 0 < degree := by
    dsimp only [degree]
    omega
  have hCeiling : ceiling ≤ degree := (le_max_right _ _).trans (le_max_right _ _)
  have hExponent : 5 + 5 * (A : ℝ) ≤ (degree : ℝ) * power :=
    (div_le_iff₀ hPower).mp ((show _ ≤ (ceiling : ℝ) from Nat.le_ceil _).trans
      (by exact_mod_cast hCeiling))
  refine ⟨degree, hDegree, fun w hw => ?_⟩
  let k := w ^ degree
  have hk : 2 ≤ k := (show 2 ≤ w by omega).trans (Nat.le_pow hDegree)
  have hkPos : 0 < k := by omega
  have hOnset : max activityOnset tapeOnset ≤ k :=
    (le_max_left _ _).trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
  have hWidthPower (u : ℕ) (hu : u ≤ 5 + 5 * A) :
      ((w ^ u : ℕ) : ℝ) ≤ (k : ℝ) ^ power := calc
    _ = (w : ℝ) ^ (u : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (w : ℝ) ^ ((degree : ℝ) * power) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ w by omega))
      exact le_trans (by exact_mod_cast hu) hExponent
    _ = _ := by
      simpa only [k, Nat.cast_pow, Real.rpow_natCast] using
        (Real.rpow_mul (Nat.cast_nonneg w) (degree : ℝ) power)
  have hNative : (k : ℝ) ^ power ≤ (generatorNativeSeed compression k : ℝ) := calc
    _ ≤ (k : ℝ) ^ (1 - (compression : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega)) (min_le_right _ _)
    _ ≤ _ := by
      simpa only [mul_one, Real.rpow_one] using
        (generatorNativeSeed_pow_lower compression k (r := 1) zero_le_one)
  have hTapesReal := (hWidthPower 5 (by omega)).trans
    (hTape k ((le_max_right _ _).trans hOnset) hkPos)
  have hNativeReal := (hWidthPower (5 * A) (by omega)).trans hNative
  exact ⟨by exact_mod_cast hTapesReal,
    (hActive k ((le_max_left _ _).trans hOnset) hk).2, by exact_mod_cast hNativeReal⟩

private def generatorReserve (B : SPRG.Family) (indexBound : Polynomial ℕ)
    (degree : ℕ) : Polynomial ℕ :=
  let seed := (Polynomial.X : Polynomial ℕ) ^ degree
  seed * indexBound.comp (seed + 1) + 4 * seed + seed ^ Nat.ceil (1 + B.stretch)

private theorem generator_charge_le_reserve {B : SPRG.Family} (hStretch : 0 < B.stretch)
    {compression : ℚ} (hCompression : 0 ≤ (compression : ℝ))
    (e : ℕ) (indexBound : Polynomial ℕ) {w degree size : ℕ} (hk : 0 < w ^ degree)
    (hSize : size ≤ indexBound.eval (w ^ degree + 1)) :
    let k := w ^ degree
    generatorTapeCount e compression k * size + 4 * k +
      SPRG.outputLength (generatorNativeSeed compression k) B.stretch ≤
      (generatorReserve B indexBound degree).eval w := by
  let k := w ^ degree
  have hOutput : SPRG.outputLength (generatorNativeSeed compression k) B.stretch ≤
      k ^ Nat.ceil (1 + B.stretch) := by
    unfold SPRG.outputLength
    apply Nat.floor_le_of_le
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    have hNative : (generatorNativeSeed compression k : ℝ) ≤ k := by
      exact_mod_cast generatorNativeSeed_le hCompression hk
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hNative (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k from hk)) (Nat.le_ceil _))
  simp only [generatorReserve, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul (generatorTapeCount_le e compression k) hSize) _) hOutput

private theorem geometricWeight_le_copies (h : ℕ) (theta : unitInterval) :
    Real.toNNReal (Trees.geometricWeight h theta) ≤ (h : ℝ≥0) := by
  have hBase := sub_nonneg.mpr theta.property.2
  have hWeight : Trees.geometricWeight h theta ≤ (h : ℝ) := calc
    _ ≤ ∑ _ : Fin h, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => pow_le_one₀ hBase (sub_le_self _ theta.property.1)
    _ = _ := by simp
  simpa only [Real.toNNReal_natCast] using Real.toNNReal_mono hWeight

private theorem badMass_anti (theta : unitInterval) {m n : ℕ} (h : m ≤ n) :
    MainConstruction.badMass theta n ≤ MainConstruction.badMass theta m := by
  have hBase : Real.toNNReal (1 - (theta : ℝ)) ≤ 1 := by
    simpa only [Real.toNNReal_one] using Real.toNNReal_mono (sub_le_self (1 : ℝ) theta.property.1)
  exact pow_le_pow_right_of_le_one' hBase h

/-- Fix the compression and compiled generator using the support and security
clauses of rem:prg-from-hypothesis, then choose one large enough seed exponent
and compose the generator reserve with that power of the compiler width. -/
theorem exists_generatorSupply (B : SPRG.Family) (hB : B.Valid) (e A : ℕ)
    (he : B.costExponent ≤ e) : Nonempty (GeneratorSupply B e A) := by
  let rate := min 1 B.stretch
  have hRate : (0 : ℝ) < rate := lt_min zero_lt_one hB.2.1
  obtain ⟨cG, hGPos, hGRange⟩ := exists_rat_btwn (show 0 < rate / (1 + rate) by positivity)
  obtain ⟨compression, G, sizeExponent, activityOnset, indexBound, hCompression, hCompressionLt,
      _, bounded, uniform, realizes, hReduction, hActivity, _, _⟩ :=
    (Obfuscation.rem_prg_from_hypothesis B hB).2.2 e 1 cG he zero_lt_one
      (Rat.cast_pos.mp hGPos) hGRange
  obtain ⟨degree, hDegree, hBounds⟩ :=
    exists_seedExponent hB.2.1 e A hCompression hCompressionLt hActivity
  refine ⟨⟨compression, G, degree, max 1 sizeExponent, generatorReserve B indexBound degree,
    hCompression, hCompressionLt, hDegree, le_max_left _ _, ?_, uniform, realizes, hBounds, ?_⟩⟩
  · intro k hk
    obtain ⟨_, hWiring, hCoins, hSample, hStep⟩ := bounded k hk
    have hPower := Nat.pow_le_pow_right (show 1 ≤ k by omega) (le_max_right 1 sizeExponent)
    exact ⟨hk, hWiring.trans hPower, hCoins.trans hPower, hSample.trans hPower, hStep.trans hPower⟩
  · intro w hw theta hTheta t eps hSource
    let k := w ^ degree
    let h := generatorTapeCount e compression k
    have hk : 2 ≤ k := (show 2 ≤ w by omega).trans (Nat.le_pow hDegree)
    obtain ⟨hTapes, hOutput, _⟩ := hBounds w hw
    have hActive : generatorIsActive B e compression k :=
      ⟨lt_of_lt_of_le (pow_pos (by omega : 0 < w) 5) hTapes, hOutput⟩
    obtain ⟨compile, _, hSize, reduce⟩ := hReduction k hk hActive
    have hCost := generator_charge_le_reserve hB.2.1 (Rat.cast_nonneg.mpr hCompression.le) e indexBound
      (show 0 < w ^ degree from lt_of_lt_of_le (by decide) hk) hSize
    have hCap :
        t + h * circuitSize compile + 4 * k +
          SPRG.outputLength (generatorNativeSeed compression k) B.stretch ≤
          t + (generatorReserve B indexBound degree).eval w := by
      simpa only [h, k, Nat.add_assoc] using Nat.add_le_add_left hCost t
    have hSource' : (B.atLength (generatorNativeSeed compression k)).Secure theta
        (t + h * circuitSize compile + 4 * k +
          SPRG.outputLength (generatorNativeSeed compression k) B.stretch) eps := by
      obtain ⟨weight, hMass, hControls⟩ := hSource
      exact ⟨weight, hMass, fun D hD => hControls D (hD.trans hCap)⟩
    intro D hD
    exact (reduce theta hTheta t eps hSource' D hD).trans
      (add_le_add (mul_le_mul_of_nonneg_right (geometricWeight_le_copies h theta) zero_le)
        (badMass_anti theta hTapes))

end Obfuscation.Theorem.MainProof

end
