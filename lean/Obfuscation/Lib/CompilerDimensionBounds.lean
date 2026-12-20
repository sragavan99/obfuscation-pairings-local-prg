module

public import Obfuscation.Defs.Compiler.Parameters
public import Obfuscation.Defs.FE
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Obfuscation

/-- The rounded integer root is at most any natural whose power reaches the radicand. -/
private theorem rootCeil_le_iff {den x bound : ℕ} (hden : den ≠ 0) :
    compilerRootCeil den x ≤ bound ↔ x ≤ bound ^ den := by
  by_cases hx : x = 0
  · simp [compilerRootCeil, hx]
  · rw [compilerRootCeil, ite_eq_right hx, Nat.add_comm 1]
    change Nat.nthRoot den (x - 1) < bound ↔ x ≤ bound ^ den
    rw [Nat.nthRoot_lt_iff hden]
    omega

/-- Bound the framing logarithm by a natural power, using the slack in the outer width and
exponent. This gives the integer estimate for the ciphertext-width comparison. -/
private theorem programLog_bound {w J M den : ℕ} (hw : 32 ≤ w)
    (hden : 12 * den ≤ w) (hJ : J = 2 * M * den + 1) (hM : 1 ≤ M) :
    Nat.clog 2 (w ^ J + 2) ≤ w ^ (M + 2) := by
  have hS : 1 ≤ w ^ J := Nat.one_le_pow _ _ (by omega)
  have hpow : w ^ J + 2 ≤ (2 : ℕ) ^ (w * (J + 1)) := calc
    w ^ J + 2 ≤ w ^ J * 3 := by omega
    _ ≤ w ^ J * w := Nat.mul_le_mul_left _ (by omega)
    _ = w ^ (J + 1) := (pow_succ _ _).symm
    _ ≤ (2 ^ w) ^ (J + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (w * (J + 1)) := (pow_mul _ _ _).symm
  have hJM : J + 1 ≤ w * M := calc
    J + 1 = (2 * den) * M + 2 := by rw [hJ]; ring
    _ ≤ (2 * den + 2) * M := by rw [Nat.add_mul]; omega
    _ ≤ w * M := Nat.mul_le_mul_right _ (by omega)
  have hMw : M ≤ w ^ M :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    Nat.clog 2 (w ^ J + 2) ≤ w * (J + 1) := Nat.clog_le_of_le_pow hpow
    _ ≤ w * (w * M) := Nat.mul_le_mul_left _ hJM
    _ ≤ w * (w * w ^ M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hMw)
    _ = w ^ (M + 2) := by rw [pow_add, pow_two]; ac_rfl

private theorem functionCap_le_pow (a : CompilerScale) {w J c logExponent : ℕ}
    (hw : 32 ≤ w) (hlog : Nat.clog 2 (w ^ J + 2) ≤ w ^ logExponent) :
    (a.dimensionsAt w J c).T ≤ w ^ (J + c + 14 + logExponent) := by
  have hpad : (2 : ℕ) ^ 20 ≤ w ^ 4 := by
    calc
      (2 : ℕ) ^ 20 = 32 ^ 4 := by decide
      _ ≤ w ^ 4 := Nat.pow_le_pow_left hw _
  change w ^ (c + 10) * (2 ^ 20 * w ^ J * Nat.clog 2 (w ^ J + 2)) ≤ _
  calc
    _ ≤ w ^ (c + 10) * (w ^ 4 * w ^ J * w ^ logExponent) := by gcongr
    _ = _ := by
      simp only [← pow_add]
      congr 1
      omega

/-- Bounds on the ciphertext, program and function widths at the compiler's chosen scale. -/
theorem compilerDimensions_circuitCaps (a : CompilerScale) (lambda n s o : ℕ) :
    let d := compilerDimensions a lambda n s o
    d.w ^ (4 * a.gateExponent + 64) * d.R ≤ d.S ∧
      1 ≤ d.T ∧ d.P ≤ d.T ∧ d.T ≤ d.w ^ a.dimensionExponent := by
  dsimp only
  let w := a.width lambda n s o
  let c := a.gateExponent
  let den := a.savingDenominator
  let A₀ := (c + 3) * a.succinctExponent
  let M := 6 * c + 128 + A₀
  let J := a.circuitExponent
  let C := 4 * c + 64
  let H := J - C
  let T := (a.dimensionsAt w J c).T
  have hw : 32 ≤ w := by dsimp [w, CompilerScale.width]; omega
  have hden : 2 ≤ den := by dsimp [den, CompilerScale.savingDenominator]; omega
  have hwden : 12 * den ≤ w := by dsimp [w, den, CompilerScale.width]; omega
  have hJ : J = 2 * M * den + 1 := rfl
  have hM : 128 ≤ M := by dsimp [M]; omega
  have h2M : 2 * M ≤ J := calc
    2 * M = 2 * M * 1 := (Nat.mul_one _).symm
    _ ≤ 2 * M * den := Nat.mul_le_mul_left _ (by omega)
    _ ≤ J := by rw [hJ]; omega
  have hlog := programLog_bound hw hwden hJ (by omega)
  have hTsmall : T ≤ w ^ (J + (c + 16 + M)) := by
    have hb := functionCap_le_pow a (c := c) hw hlog
    have hExp : J + c + 14 + (M + 2) = J + (c + 16 + M) := by omega
    rw [hExp] at hb
    exact hb
  have hHC : H + C = J := by
    apply Nat.sub_add_cancel
    dsimp [C]
    have hLarge : 2 * (6 * c + 128 + A₀) ≤ J := h2M
    omega
  have hExponents : A₀ * den + (J + (c + 16 + M)) * (den - 1) ≤ H * den := by
    apply Nat.le_of_add_le_add_right (b := C * den)
    calc
      A₀ * den + (J + (c + 16 + M)) * (den - 1) + C * den =
          J * (den - 1) + ((C + A₀) * den + (c + 16 + M) * (den - 1)) := by ring
      _ ≤ J * (den - 1) + ((C + A₀) * den + (c + 16 + M) * den) := by gcongr; omega
      _ = J * (den - 1) + (C + A₀ + (c + 16 + M)) * den := by ring
      _ ≤ J * (den - 1) + (2 * M) * den := by
        gcongr
        dsimp [C, M]
        omega
      _ ≤ J * (den - 1) + J := by rw [hJ]; omega
      _ = (H * den) + C * den := by
        conv_lhs => rw [← Nat.mul_succ, show (den - 1).succ = den by omega]
        rw [← Nat.add_mul, hHC]
  have hRsmall : (compilerDimensions a lambda n s o).R ≤ w ^ H := by
    change compilerRootCeil den (w ^ (A₀ * den) * T ^ (den - 1)) ≤ w ^ H
    apply (rootCeil_le_iff (by omega)).mpr
    calc
      _ ≤ w ^ (A₀ * den) * (w ^ (J + (c + 16 + M))) ^ (den - 1) := by gcongr
      _ = w ^ (A₀ * den + (J + (c + 16 + M)) * (den - 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ (w ^ H) ^ den := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) hExponents
  have hR :
      w ^ C * (compilerDimensions a lambda n s o).R ≤ w ^ J := calc
    _ ≤ w ^ C * w ^ H := Nat.mul_le_mul_left _ hRsmall
    _ = _ := by rw [← pow_add, Nat.add_comm C, hHC]
  have hwJpos : 1 ≤ w ^ J := Nat.one_le_pow _ _ (by omega)
  have hPpos : 1 ≤ (compilerDimensions a lambda n s o).P := by
    have hlogpos : 1 ≤ Nat.clog 2 (w ^ J + 2) := by
      apply Nat.succ_le_of_lt
      rw [Nat.lt_clog_iff_pow_lt (by decide)]
      simp only [pow_zero]
      omega
    change 1 ≤ 2 ^ 20 * w ^ J * Nat.clog 2 (w ^ J + 2)
    exact Nat.mul_pos (Nat.mul_pos (by decide) hwJpos) hlogpos
  have hP : (compilerDimensions a lambda n s o).P ≤ T := by
    change _ ≤ w ^ (c + 10) * (compilerDimensions a lambda n s o).P
    have hunit : 1 ≤ w ^ (c + 10) := Nat.one_le_pow _ _ (by omega)
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (compilerDimensions a lambda n s o).P hunit
  have hT : T ≤ w ^ a.dimensionExponent := by
    have hb := functionCap_le_pow a (c := c) hw (hlog.trans (Nat.pow_le_pow_right (by omega) (by omega : M + 2 ≤ J)))
    have hexp : J + c + 14 + J ≤ a.dimensionExponent := by
      change _ ≤ 2 * J + 2 * c + 40
      omega
    exact hb.trans (Nat.pow_le_pow_right (by omega) hexp)
  exact ⟨hR, hPpos.trans hP, hP, hT⟩

/-- The function message and doubled seed fit below the monomial used for the FE budget. -/
theorem compilerDimensions_messageCaps (a : CompilerScale) (hgen : 1 ≤ a.generatorExponent)
    (lambda n s o i : ℕ) (hi : i ≤ n) :
    let d := compilerDimensions a lambda n s o
    d.mu + d.messageWidth i + 2 ≤ d.w ^ (a.gateExponent + 3) ∧
      2 * d.d ≤ d.w ^ (a.gateExponent + 3) := by
  dsimp only
  let w := a.width lambda n s o
  let c := a.gateExponent
  have hw : 32 ≤ w := by dsimp [w, CompilerScale.width]; omega
  have hseed : a.seedExponent ≤ c := by
    have hx : a.seedExponent * 1 ≤ a.seedExponent * a.generatorExponent :=
      Nat.mul_le_mul_left _ hgen
    dsimp [c, CompilerScale.gateExponent]
    omega
  have hsecurity : a.securityExponent ≤ c := by dsimp [c, CompilerScale.gateExponent]; omega
  have hc : 1 ≤ c := by dsimp [c, CompilerScale.gateExponent]; omega
  have hiw : i ≤ w := by dsimp [w, CompilerScale.width]; omega
  have hwc : w ≤ w ^ c := Nat.le_pow (by omega)
  have hunit : 1 ≤ w ^ c := Nat.one_le_pow _ _ (by omega)
  have hm := Nat.pow_le_pow_right (by omega : 0 < w) hsecurity
  have hd := Nat.pow_le_pow_right (by omega : 0 < w) hseed
  have h6 : 6 ≤ w ^ 3 := calc
    6 ≤ (32 : ℕ) ^ 3 := by decide
    _ ≤ w ^ 3 := Nat.pow_le_pow_left hw _
  have hmul : w ^ c * 6 ≤ w ^ (c + 3) :=
    (Nat.mul_le_mul_left _ h6).trans_eq (pow_add _ _ _).symm
  change w ^ a.securityExponent + (i + (w ^ a.seedExponent + 1)) + 2 ≤ w ^ (c + 3) ∧
    2 * w ^ a.seedExponent ≤ w ^ (c + 3)
  have hii := hiw.trans hwc
  omega

/-- At the reciprocal saving, the ceiling-root formula rounds the FE budget upward. -/
theorem compilerDimensions_feBudget_le_rounding (a : CompilerScale) (lambda n s o i : ℕ)
    (hmessage : let d := compilerDimensions a lambda n s o
      d.mu + d.messageWidth i + 2 ≤ d.w ^ (a.gateExponent + 3)) :
    let d := compilerDimensions a lambda n s o
    FEBudget d.mu (d.messageWidth i) d.T a.succinctExponent (a.savingDenominator : ℝ)⁻¹ ≤
      (d.R : ℝ) := by
  dsimp only at hmessage ⊢
  let d := compilerDimensions a lambda n s o
  let A₀ := (a.gateExponent + 3) * a.succinctExponent
  let den := a.savingDenominator
  let radicand := d.w ^ (A₀ * den) * d.T ^ (den - 1)
  have hden : 1 ≤ den := by dsimp [den, CompilerScale.savingDenominator]; omega
  have hRnat : radicand ≤ d.R ^ den :=
    (rootCeil_le_iff (by omega)).mp (show compilerRootCeil den radicand ≤ d.R from le_rfl)
  have hR : (radicand : ℝ) ≤ (d.R : ℝ) ^ den := by exact_mod_cast hRnat
  have hbudget :
      FEBudget d.mu (d.messageWidth i) d.T a.succinctExponent (den : ℝ)⁻¹ ≤
        (d.w : ℝ) ^ A₀ * (d.T : ℝ) ^ (1 - (den : ℝ)⁻¹) := by
    unfold FEBudget
    have hb : ((d.mu + d.messageWidth i + 2 : ℕ) : ℝ) ≤ (d.w : ℝ) ^ (a.gateExponent + 3) := by
      exact_mod_cast hmessage
    rw [pow_mul]
    gcongr
  refine hbudget.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : den ≠ 0)).mp ?_)
  have hExp : (1 - (den : ℝ)⁻¹) * (den : ℝ) = ((den - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hden, Nat.cast_one, sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]
  calc
    ((d.w : ℝ) ^ A₀ * (d.T : ℝ) ^ (1 - (den : ℝ)⁻¹)) ^ den =
        (d.w : ℝ) ^ (A₀ * den) * (d.T : ℝ) ^ (den - 1) := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast (by positivity), hExp, Real.rpow_natCast]
    _ = (radicand : ℝ) := by simp [radicand]
    _ ≤ (d.R : ℝ) ^ den := hR

end Obfuscation

end
