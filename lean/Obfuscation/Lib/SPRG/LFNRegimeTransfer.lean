module

public import Obfuscation.Defs.Theorem.LFNReduction
public import Obfuscation.Defs.Theorem.Regimes
import Obfuscation.Lib.SPRG.LFNSeedParameters
import Obfuscation.Lib.SPRG.ProjectedWeight
import Obfuscation.Lib.SPRG.SubexponentialReserve
import Obfuscation.Lib.CompilerProof.TwoStageSecurity

/-!
Outside Lean: `Init.Data.Nat.Lemmas` (`Nat.lt_log2_self`), `Init.Data.Nat.Div.Basic`
(`Nat.div_add_mod`), `Mathlib.Analysis.SpecialFunctions.Pow.Real` (`Real.rpow_mul`,
`Real.mul_rpow`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`),
`Mathlib.Analysis.SpecialFunctions.Pow.NNReal` (`NNReal.rpow_add`,
`NNReal.rpow_le_rpow_of_exponent_le`), `Mathlib.Algebra.Order.Floor.Semiring`
(`Nat.floor_mono`), and `CslibFrontier.Probability.PMF.Variance` (`expect_const`).
This file checks the cap, gap and common-weight transfers in `cor:lfn`.
The change of scale follows the argument also used, in private lemmas, in the
Lean proof `cor_decision_sparse_lpn`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem.LFNReduction

open scoped NNReal
open Obfuscation.Statements (subexponentialGap subexponentialTestSize)

variable {A k : ℕ} {rho : ℝ} {S : LFNSamplerFamily k rho} {R : LFNReduction A S}

private theorem controls_le_double {m out t : ℕ} {B : SPRG.AtLength m out}
    {g : def_bits B.indexWidth → unitInterval} {mu : unitInterval} {eps : ℝ≥0}
    (h : B.WeightControls g t (2 * Real.toNNReal (mu : ℝ) * eps)) :
    B.WeightControls g t (2 * eps) := by
  have hMu : Real.toNNReal (mu : ℝ) ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ mu.property.1, NNReal.coe_one]
    exact mu.property.2
  intro D hD
  exact (h D hD).trans (NNReal.coe_le_coe.mpr (calc
    _ ≤ 2 * 1 * eps := by gcongr
    _ = _ := by rw [mul_one]))

/-- Use the concrete transfer at the exact reduction cap and retain the factor two. -/
theorem pointToSecure {delta : Set.Ioo (0 : ℝ) 1} {theta mu0 : unitInterval}
    (hTransfer : R.Transfers delta) (hMass : (theta : ℝ) ≤ (mu0 : ℝ))
    {m t : ℕ} {eps : ℝ≥0} (h : R.PointAt delta mu0 m t eps) :
    (R.block.atLength m).Secure theta t (2 * eps) := by
  obtain ⟨active, mu, hMu, _, _, _, G, Bad, hLaw, hTests⟩ := h
  obtain ⟨g, _, hMean, _, hControl⟩ := hTransfer m active t eps mu G Bad hLaw hTests
  exact ⟨g, (hMass.trans hMu).trans_eq hMean.symm, controls_le_double hControl⟩

private theorem nativeScale (A m : ℕ) : m ≤ 2 ^ (A + 1) * lfnScaleBase A m ^ (A + 1) := by
  let r := Nat.log2 m / (A + 1)
  have hmod : Nat.log2 m % (A + 1) < A + 1 := Nat.mod_lt _ (by omega)
  have hdiv : (A + 1) * r + Nat.log2 m % (A + 1) = Nat.log2 m := Nat.div_add_mod _ _
  have hlog : Nat.log2 m + 1 ≤ (r + 1) * (A + 1) := calc
    _ ≤ (A + 1) * r + (A + 1) := by omega
    _ = _ := by ring
  calc
    m ≤ 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self.le
    _ ≤ 2 ^ ((r + 1) * (A + 1)) := Nat.pow_le_pow_right (by decide) hlog
    _ = _ := by rw [Nat.add_mul, one_mul, pow_add, pow_mul, mul_comm]; rfl

private theorem nativeSquare (hA : 2 ≤ A) (m : ℕ) :
    m ≤ 2 ^ (A + 1) * lfnDimension A m ^ 2 := by
  have hz : 0 < lfnScaleBase A m := pow_pos (by decide) _
  apply (nativeScale A m).trans
  apply Nat.mul_le_mul_left
  rw [lfnDimension, ← pow_mul]
  exact Nat.pow_le_pow_right hz (by omega)

private theorem nativeCutoff (hA : 2 ≤ A) (onset : ℕ) : ∃ nativeOnset : ℕ,
    ∀ m ≥ nativeOnset, lfnActivityOnset A ≤ m ∧ onset ≤ lfnDimension A m := by
  let limit := 2 ^ (A + 1) * onset ^ 2
  refine ⟨max (lfnActivityOnset A) limit, fun m hm => ⟨(le_max_left _ _).trans hm, ?_⟩⟩
  by_contra h
  have hsmall : lfnDimension A m ^ 2 < onset ^ 2 :=
    Nat.pow_lt_pow_left (Nat.lt_of_not_ge h) (by decide)
  have hLimit : m < limit := (nativeSquare hA m).trans_lt
    (Nat.mul_lt_mul_of_pos_left hsmall (by positivity))
  exact (not_lt_of_ge ((le_max_right _ _).trans hm)) hLimit

private theorem nativePolynomial (hA : 2 ≤ A) (m : ℕ) :
    m + 1 ≤ (lfnDimension A m + 1) ^ (A + 3) := by
  have hn := lfnDimension_pos A m
  calc
    m + 1 ≤ 2 ^ (A + 1) * (lfnDimension A m + 1) ^ 2 := by
      have hSquare : lfnDimension A m ^ 2 < (lfnDimension A m + 1) ^ 2 :=
        Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
      exact (nativeSquare hA m).trans_lt (Nat.mul_lt_mul_of_pos_left hSquare (by positivity))
    _ ≤ (lfnDimension A m + 1) ^ (A + 1) * (lfnDimension A m + 1) ^ 2 := by
      gcongr
      omega
    _ = _ := by rw [← pow_add]

private theorem reserveDegree (hA : 2 ≤ A) (hR : R.Valid) : ∃ b : ℕ,
    ∀ m (active : lfnActivityOnset A ≤ m), R.overhead m active ≤ (lfnDimension A m + 1) ^ b := by
  obtain ⟨p, hp⟩ := poly_eval_le_pow R.overheadMajorant
  refine ⟨(A + 3) * p, fun m active => ?_⟩
  have ha : 2 ≤ lfnActivityOnset A := by
    have hPower : 0 < (2 * A + 3) * (A + 1) := by positivity
    change 2 ^ 1 ≤ 2 ^ ((2 * A + 3) * (A + 1))
    exact Nat.pow_le_pow_right (by decide) hPower
  have hOver := (hR.2.2.2.2.2 m active).2.2.2
  refine hOver.trans ((hp m (ha.trans active)).trans ?_)
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_succ m).trans (nativePolynomial hA m)) p

private theorem polynomialCap (hA : 2 ≤ A) (hR : R.Valid) (degree : ℕ) : ∃ b : ℕ,
    ∀ m (active : lfnActivityOnset A ≤ m),
      (m + 1) ^ degree + R.overhead m active ≤ (lfnDimension A m + 1) ^ b := by
  obtain ⟨reserve, hReserve⟩ := reserveDegree hA hR
  let b := max ((A + 3) * degree) reserve
  refine ⟨b + 1, fun m active => ?_⟩
  let n := lfnDimension A m
  have hn := lfnDimension_pos A m
  have hTest : (m + 1) ^ degree ≤ (n + 1) ^ ((A + 3) * degree) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (nativePolynomial hA m) _
  calc
    _ ≤ (n + 1) ^ b + (n + 1) ^ b := Nat.add_le_add
      (hTest.trans (Nat.pow_le_pow_right (by positivity) (le_max_left _ _)))
      ((hReserve m active).trans (Nat.pow_le_pow_right (by positivity) (le_max_right _ _)))
    _ ≤ _ := by
      change _ ≤ (n + 1) ^ (b + 1)
      rw [pow_succ, ← Nat.mul_two]
      exact Nat.mul_le_mul_left _ (by omega)

private theorem nativePower (hA : 2 ≤ A) (m : ℕ) :
    (m : ℝ) ≤ (2 : ℝ) ^ (A + 1) * (lfnDimension A m : ℝ) ^ (3 / 2 : ℝ) := by
  let z := lfnScaleBase A m
  have hz : (1 : ℝ) ≤ z := by exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) (Nat.log2 m / (A + 1)))
  have hA' : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hcast : (m : ℝ) ≤ (2 : ℝ) ^ (A + 1) * ((z : ℝ) ^ (A + 1)) := by
    exact_mod_cast nativeScale A m
  apply hcast.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ((z : ℝ) ^ (A + 1)) ≤ (((z ^ A : ℕ) : ℝ)) ^ (3 / 2 : ℝ)
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (z : ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le hz
  push_cast
  linarith

private theorem eventualNativePower (hA : 2 ≤ A) {factor c q : ℝ}
    (hFactor : 0 < factor) (hc : 0 < c) (hStrict : 3 * c / 4 < q) : ∃ onset : ℕ,
    ∀ m : ℕ, onset ≤ lfnDimension A m →
      factor * (m : ℝ) ^ (c / 2) ≤ (lfnDimension A m : ℝ) ^ q := by
  let base := (2 : ℝ) ^ (A + 1)
  have hb : 0 < base := by dsimp [base]; positivity
  obtain ⟨onset, hOnset⟩ := SPRG.eventualPowerFactor (factor := factor * base ^ (c / 2))
    (by positivity) hStrict
  refine ⟨onset, fun m hm => ?_⟩
  let n := lfnDimension A m
  have hNonneg : (0 : ℝ) ≤ n := by positivity
  have hmp : (m : ℝ) ^ (c / 2) ≤ base ^ (c / 2) * (n : ℝ) ^ (3 * c / 4) := calc
    _ ≤ (base * (n : ℝ) ^ (3 / 2 : ℝ)) ^ (c / 2) :=
      Real.rpow_le_rpow (by positivity) (nativePower hA m) (by positivity)
    _ = _ := by rw [Real.mul_rpow hb.le (by positivity), ← Real.rpow_mul hNonneg]; ring_nf
  exact (mul_le_mul_of_nonneg_left hmp hFactor.le).trans (by
    rw [← mul_assoc]
    exact hOnset n (lfnDimension_pos A m) hm)

private theorem gapAbsorb {n m : ℕ} {c rate : ℝ}
    (h : (m : ℝ) ^ (c / 2) + 1 ≤ rate * (n : ℝ) ^ c) :
    2 * subexponentialGap n c rate ≤ subexponentialGap m (c / 2) 1 := by
  change 2 * (2 : ℝ≥0) ^ (-(rate * (n : ℝ) ^ c)) ≤ (2 : ℝ≥0) ^ (-(1 * (m : ℝ) ^ (c / 2)))
  calc
    _ = (2 : ℝ≥0) ^ (1 + -(rate * (n : ℝ) ^ c)) := by rw [NNReal.rpow_add (by norm_num), NNReal.rpow_one]
    _ ≤ _ := NNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private theorem eventualGap (hA : 2 ≤ A) {c rate : ℝ} (hc : 0 < c) (hRate : 0 < rate) :
    ∃ onset : ℕ, ∀ m : ℕ, 0 < m → onset ≤ lfnDimension A m →
      2 * subexponentialGap (lfnDimension A m) c rate ≤ subexponentialGap m (c / 2) 1 := by
  obtain ⟨onset, hPower⟩ := eventualNativePower hA (factor := 2 / rate) (by positivity)
    hc (q := c) (by linarith)
  refine ⟨onset, fun m hm hn => gapAbsorb ?_⟩
  have h := hPower m hn
  rw [div_mul_eq_mul_div] at h
  have h' := (div_le_iff₀ hRate).mp h
  have hmOne : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hUnit : 1 ≤ (m : ℝ) ^ (c / 2) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hmOne (by positivity : 0 ≤ c / 2)
  linarith

private theorem pointFromCap {delta : Set.Ioo (0 : ℝ) 1} {mu0 : unitInterval} {m t cap : ℕ}
    {eps : ℝ≥0} (active : lfnActivityOnset A ≤ m) (hCap : t + R.overhead m active ≤ cap)
    (h : let n := lfnDimension A m
      let hn := lfnDimension_pos A m
      asm_lfn (m := lfnStretch n rho) (d := k) hn (S n hn) (lfnNoiseRate n hn delta) mu0 cap eps) :
    R.PointAt delta mu0 m t eps := by
  obtain ⟨hm, hk, hMass, G, Bad, hLaw, hTests⟩ := h
  exact ⟨active, mu0, le_rfl, hm, hk, hMass, G, Bad, hLaw, fun D hD => hTests D (hD.trans hCap)⟩

private theorem secureGap {m o t : ℕ} {B : SPRG.AtLength m o} {theta : unitInterval}
    {eps eps' : ℝ≥0} (h : B.Secure theta t eps) (hGap : eps ≤ eps') : B.Secure theta t eps' := by
  obtain ⟨g, hMean, hControl⟩ := h
  exact ⟨g, hMean, fun D hD => (hControl D hD).trans (NNReal.coe_le_coe.mpr hGap)⟩

/-- The simultaneous LFN cap supplies the simultaneous PRG cap past one native onset. -/
theorem subexpFromLFN (hA : 2 ≤ A) (hR : R.Valid) {delta : Set.Ioo (0 : ℝ) 1}
    (hTransfer : R.Transfers delta) {theta mu0 : unitInterval} (hMass : (theta : ℝ) ≤ (mu0 : ℝ))
    {c : ℝ} {onset : ℕ} (h : LFNSubexp S delta mu0 c onset) :
    ∃ nativeOnset, PRGSubexp R.block theta (c / 2) nativeOnset := by
  obtain ⟨_, _, _, hc, _, hSource⟩ := h
  obtain ⟨b, hReserve⟩ := reserveDegree hA hR
  obtain ⟨capOnset, hCapOnset⟩ := SPRG.eventualSubexpReserve b (c' := 7 * c / 8) (c := c)
    (by linarith) (by linarith)
  obtain ⟨powerOnset, hPower⟩ := eventualNativePower hA (factor := 1) (by norm_num) hc
    (q := 7 * c / 8) (by linarith)
  obtain ⟨gapOnset, hGap⟩ := eventualGap hA hc (rate := 1) one_pos
  obtain ⟨nativeOnset, hOnset⟩ := nativeCutoff hA (max (max onset capOnset) (max powerOnset gapOnset))
  refine ⟨nativeOnset, fun m hm hmOn => ?_⟩
  obtain ⟨active, hAll⟩ := hOnset m hmOn
  simp only [max_le_iff] at hAll
  let n := lfnDimension A m
  have hn := lfnDimension_pos A m
  have hPowerAt := hPower m hAll.2.1
  rw [one_mul] at hPowerAt
  have hTest : subexponentialTestSize m (c / 2) ≤ subexponentialTestSize n (7 * c / 8) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) hPowerAt)
  have hCap := (Nat.add_le_add hTest (hReserve m active)).trans (hCapOnset n hn hAll.1.2)
  exact secureGap (pointToSecure hTransfer hMass (pointFromCap active hCap (hSource n hn hAll.1.1)))
    (hGap m hm hAll.2.2)

/-- For a polynomial native cap, absorb the positive source rate into the onset. -/
theorem polyFromLFN (hA : 2 ≤ A) (hR : R.Valid) {delta : Set.Ioo (0 : ℝ) 1}
    (hTransfer : R.Transfers delta) {theta mu0 : unitInterval} (hMass : (theta : ℝ) ≤ (mu0 : ℝ))
    {c : ℝ} (h : LFNPoly S delta mu0 c) : PRGPoly R.block theta (c / 2) := by
  obtain ⟨_, _, _, hc, _, hSource⟩ := h
  intro degree
  obtain ⟨b, hCap⟩ := polynomialCap hA hR degree
  obtain ⟨rate, onset, hRate, _, hTest⟩ := hSource b
  obtain ⟨gapOnset, hGap⟩ := eventualGap hA hc hRate
  obtain ⟨nativeOnset, hOnset⟩ := nativeCutoff hA (max onset gapOnset)
  refine ⟨1, nativeOnset, one_pos, le_rfl, fun m hm hmOn => ?_⟩
  obtain ⟨active, hAll⟩ := hOnset m hmOn
  rw [max_le_iff] at hAll
  let n := lfnDimension A m
  have hn := lfnDimension_pos A m
  exact secureGap (pointToSecure hTransfer hMass (pointFromCap active (hCap m active) (hTest n hn hAll.1)))
    (hGap m hm hAll.2)

/-- Project the fixed Good law once per active native length. Uniqueness of the
pointwise density identifies this choice with the weight in every capped transfer. -/
theorem fixedPolyFromLFN (hA : 2 ≤ A) (hR : R.Valid) {delta : Set.Ioo (0 : ℝ) 1}
    (hTransfer : R.Transfers delta) {theta mu0 : unitInterval} (hMass : (theta : ℝ) ≤ (mu0 : ℝ))
    (D : LFNFixedMixtures S) {massOnset : ℕ} {c : ℝ}
    (h : D.Poly delta mu0 massOnset c) : R.FixedPolyTransfer theta D massOnset c := by
  classical
  obtain ⟨_, hc, hMassAt, hTests⟩ := h
  have existsWeight (m : ℕ) (active : lfnActivityOnset A ≤ m) :
      ∃ g, R.ProjectedWeight m active (D.mass (lfnDimension A m)) (D.good (lfnDimension A m)) g ∧
        (R.block.atLength m).weightMean g = (D.mass (lfnDimension A m) : ℝ) := by
    let n := lfnDimension A m
    have hn := lfnDimension_pos A m
    obtain ⟨g, hForm, hMean, _⟩ := SPRG.projectedMixtureWeight (lfnSamplerLaw (S n hn))
      (D.good n) (D.bad n) (D.mass n) (evalCircuit (R.indexCompiler m active)) (D.exactLaw n hn)
    have hLaw := (hR.2.2.2.2.2 m active).2.2.1
    refine ⟨g, ?_, ?_⟩
    · intro I
      rw [hLaw]
      exact hForm I
    · unfold SPRG.AtLength.weightMean
      rw [hLaw]
      exact hMean
  let g (m : ℕ) :=
    if h : lfnActivityOnset A ≤ m ∧ massOnset ≤ lfnDimension A m then
      Classical.choose (existsWeight m h.1)
    else fun _ => 1
  have hg (m : ℕ) (active : lfnActivityOnset A ≤ m) (hmass : massOnset ≤ lfnDimension A m) :
      R.ProjectedWeight m active (D.mass (lfnDimension A m)) (D.good (lfnDimension A m)) (g m) ∧
        (R.block.atLength m).weightMean (g m) = (D.mass (lfnDimension A m) : ℝ) := by
    simpa only [g, dite_eq_left (And.intro active hmass)] using Classical.choose_spec (existsWeight m active)
  have hgSmall (m : ℕ) (h : m < lfnActivityOnset A ∨ lfnDimension A m < massOnset) : g m = fun _ => 1 := by
    apply dite_eq_right
    intro hLarge
    exact h.elim (not_lt_of_ge hLarge.1) (not_lt_of_ge hLarge.2)
  refine ⟨g, ?_, fun m active hmass => (hg m active hmass).1, ?_, ?_⟩
  · intro m
    by_cases hLarge : lfnActivityOnset A ≤ m ∧ massOnset ≤ lfnDimension A m
    · rw [(hg m hLarge.1 hLarge.2).2]
      exact hMass.trans (hMassAt _ (lfnDimension_pos A m) hLarge.2)
    · rw [hgSmall m (by omega)]
      change (theta : ℝ) ≤ Cslib.Probability.PMF.expect (R.block.atLength m).indexLaw (fun _ => 1)
      rw [Cslib.Probability.PMF.expect_const]
      exact theta.property.2
  · intro m hSmall I
    rw [hgSmall m hSmall]
  · intro degree
    obtain ⟨b, hCap⟩ := polynomialCap hA hR degree
    obtain ⟨onset, hOnsetMass, hTest⟩ := hTests b
    obtain ⟨gapOnset, hGap⟩ := eventualGap hA hc (rate := 1) one_pos
    obtain ⟨nativeOnset, hOnset⟩ := nativeCutoff hA (max onset gapOnset)
    refine ⟨nativeOnset, fun m hm hmOn => ?_⟩
    obtain ⟨active, hAll⟩ := hOnset m hmOn
    rw [max_le_iff] at hAll
    let n := lfnDimension A m
    have hn := lfnDimension_pos A m
    obtain ⟨capWeight, hForm, _, _, hControl⟩ := hTransfer m active ((m + 1) ^ degree)
      (subexponentialGap n c 1) (D.mass n) (D.good n) (D.bad n) (D.exactLaw n hn)
      (fun T hT => hTest n hn hAll.1 T (hT.trans (hCap m active)))
    have hEq : g m = capWeight := by
      funext I
      apply Subtype.ext
      exact ((hg m active (hOnsetMass.trans hAll.1)).1 I).trans (hForm I).symm
    rw [hEq]
    intro T hT
    exact (controls_le_double hControl T hT).trans (NNReal.coe_le_coe.mpr (hGap m hm hAll.2))

/-- A common weight for all caps provides the per-cap interface with rate one. -/
theorem FixedPolyTransfer.toPRGPoly {theta : unitInterval} {D : LFNFixedMixtures S}
    {massOnset : ℕ} {c : ℝ} (h : R.FixedPolyTransfer theta D massOnset c) :
    PRGPoly R.block theta (c / 2) := by
  obtain ⟨g, hMass, _, _, hTests⟩ := h
  intro degree
  obtain ⟨onset, hTest⟩ := hTests degree
  exact ⟨1, onset, one_pos, le_rfl, fun m hm hOn => ⟨g m, hMass m, hTest m hm hOn⟩⟩

end Obfuscation.Theorem.LFNReduction

end
