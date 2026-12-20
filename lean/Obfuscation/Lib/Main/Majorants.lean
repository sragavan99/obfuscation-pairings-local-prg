module

public import Obfuscation.Defs.FE1.SelectiveSecurity
public import Obfuscation.Lib.FE1.SecurityCounts
import Obfuscation.Lib.FE1.PRFSecurity
import Obfuscation.Lib.CompilerDimensionBounds
import Obfuscation.Lib.CompilerProof.HybridCount
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
Outside Lean: Mathlib.Algebra.Polynomial.Eval.Defs (Polynomial.eval_comp,
Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C
and Polynomial.eval_X) and Mathlib.Data.Finset.Lattice.Fold (Finset.sup_le).

Checks the polynomial reserves and count majorants of thm:main and
lem:main-overheads at the compiler's public width.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem.MainProof

open FE1

/-- Reserve for both presentations of the selective FE reduction. -/
def feOverhead (native padded innerYBound : Polynomial ℕ) : Polynomial ℕ :=
  (native + padded).comp innerYBound

theorem feOverhead_bounds (native padded innerYBound : Polynomial ℕ) {Y w : ℕ}
    (hY : Y ≤ innerYBound.eval w) :
    native.eval Y ≤ (feOverhead native padded innerYBound).eval w ∧
      padded.eval Y ≤ (feOverhead native padded innerYBound).eval w := by
  rw [feOverhead, Polynomial.eval_comp, Polynomial.eval_add]
  exact ⟨(evalNatPolynomial_monotone native hY).trans (Nat.le_add_right _ _),
    (evalNatPolynomial_monotone padded hY).trans (Nat.le_add_left _ _)⟩

/-- Covers the FE statistical charges and the compiler's per-level generator cost. -/
def statisticsMajorant (reserve : Polynomial ℕ) (a : CompilerScale) : Polynomial ℕ :=
  reserve + Polynomial.C 32 * (1 + reserve) * (1 + reserve) +
    Polynomial.C 5 * Polynomial.X ^ a.dimensionExponent

/-- Absorbs the polynomial part of the hybrid count and all generator copies. -/
def lossMajorant (statistics : Polynomial ℕ) (a : CompilerScale) : Polynomial ℕ :=
  (Polynomial.X + Polynomial.C 2) ^ 2 * statistics * (1 + Polynomial.X ^ a.seedExponent)

private theorem compiler_stepLoss_le (C : MainConstruction) (s : PublicShape) :
    (C.dimensions s).stepLoss ≤ 5 * C.width s ^ C.scale.dimensionExponent := by
  let d := C.dimensions s
  let w := C.width s
  let a := C.scale
  obtain ⟨hR, _, hPT, hT⟩ := compilerDimensions_circuitCaps a s.security s.inputs s.size s.outputs
  change w ^ (4 * a.gateExponent + 64) * d.R ≤ d.S at hR
  change d.P ≤ d.T at hPT
  change d.T ≤ w ^ a.dimensionExponent at hT
  have hw : 0 < w := by
    change 0 < a.width s.security s.inputs s.size s.outputs
    unfold CompilerScale.width
    omega
  have hR' : d.R ≤ w ^ a.dimensionExponent := calc
    d.R ≤ w ^ (4 * a.gateExponent + 64) * d.R := by
      simpa only [one_mul] using
        Nat.mul_le_mul_right d.R (Nat.one_le_pow _ _ hw)
    _ ≤ d.S := hR
    _ ≤ w ^ a.dimensionExponent := by
      change w ^ a.circuitExponent ≤ w ^ a.dimensionExponent
      apply Nat.pow_le_pow_right hw
      unfold CompilerScale.dimensionExponent
      omega
  have hP := hPT.trans hT
  have hwPow : 1 ≤ w ^ a.dimensionExponent := Nat.one_le_pow _ _ hw
  change 2 * d.P + 2 * d.R + 1 ≤ 5 * w ^ a.dimensionExponent
  omega

private theorem compiler_stepLoss_le_statistics (main : MainConstruction) (s : PublicShape)
    (reserve : Polynomial ℕ) :
    (main.dimensions s).stepLoss ≤
      (statisticsMajorant reserve main.scale).eval (main.width s) := by
  refine (compiler_stepLoss_le main s).trans ?_
  simp only [statisticsMajorant, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
  exact Nat.le_add_left _ _

/-- The native selective theorem's fixed reserve dominates the exact compiler
tier counts supplied by the public records. -/
theorem tier_statistics_majorant (main : MainConstruction) (s : PublicShape)
    (scheme : Configuration) (constants_eq : scheme.constants = Constants.ofMain main)
    (valid : scheme.Valid) (i : ℕ)
    (shape : scheme.ValidInstance (Instance.ofCompiler (main.dimensions s) i))
    (choices_eq : main.publicChoices s i =
      scheme.publicChoices (Instance.ofCompiler (main.dimensions s) i) (scheme.levels_pos valid))
    {viewWidth nativeReserve paddedReserve innerYBound : Polynomial ℕ}
    (native : NativeSelectiveGuarantee scheme valid viewWidth nativeReserve SecurityCounts.sharpError)
    (hY : main.innerY s scheme.generator scheme.compression i ≤ innerYBound.eval (main.width s)) :
    main.feComparisons s scheme.generator scheme.compression i + 1 +
        main.fieldCharge s scheme.generator scheme.compression i ≤
      (statisticsMajorant (feOverhead nativeReserve paddedReserve innerYBound) main.scale).eval
        (main.width s) := by
  let I := Instance.ofCompiler (main.dimensions s) i
  let counts := scheme.securityCounts I (scheme.levels_pos valid)
  let R := (feOverhead nativeReserve paddedReserve innerYBound).eval (main.width s)
  obtain ⟨compEq, _, fieldEq, _⟩ := compiler_tier_security_counts main s scheme constants_eq i
    (scheme.levels_pos valid) choices_eq
  have hCount := (native I shape).1
  change 16 * (1 + counts.twoSidedComparisons + counts.fieldOperationBound) ≤
    nativeReserve.eval (I.innerY scheme.generator scheme.compression scheme.constants) at hCount
  have yEq : I.innerY scheme.generator scheme.compression scheme.constants =
      main.innerY s scheme.generator scheme.compression i := by
    rw [constants_eq]
    rfl
  rw [yEq] at hCount
  have hR := hCount.trans (feOverhead_bounds nativeReserve paddedReserve innerYBound hY).1
  change 16 * (1 + counts.twoSidedComparisons + counts.fieldOperationBound) ≤ R at hR
  have hComp : counts.twoSidedComparisons + 1 ≤ R := by omega
  have hField : counts.fieldOperationBound ≤ R := by omega
  rw [compEq, fieldEq, SecurityCounts.fieldCharge]
  simp only [statisticsMajorant, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
  change counts.twoSidedComparisons + 1 +
      32 * (1 + counts.twoSidedComparisons) * (1 + counts.fieldOperationBound) ≤
    R + 32 * (1 + R) * (1 + R) + _
  have hSum : 1 + counts.twoSidedComparisons ≤ 1 + R := by omega
  have hProd :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 32 hSum) (Nat.add_le_add_left hField 1)
  exact (Nat.add_le_add hComp hProd).trans (Nat.le_add_right _ _)

/-- The exact generator comparison count is covered by the common hybrid
count times the statistical polynomial. -/
theorem generator_comparisons_le (main : MainConstruction) (s : PublicShape)
    (reserve : Polynomial ℕ) :
    main.generatorComparisons s ≤ compilerHybridLoss s.inputs *
      (statisticsMajorant reserve main.scale).eval (main.width s) := by
  have hTree : compilerTreeCount s.inputs ≤ compilerHybridLoss s.inputs :=
    (Nat.le_add_left _ _).trans (compiler_count_le_loss s.inputs)
  unfold MainConstruction.generatorComparisons
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul hTree (compiler_stepLoss_le_statistics main s reserve)

/-- The FE and generator comparison counts give the required loss majorant. -/
theorem computational_loss_le (main : MainConstruction) (s : PublicShape)
    (B : SPRG.Family) (c : ℚ) (reserve : Polynomial ℕ)
    (tier : ∀ i ∈ Finset.Icc 2 s.inputs,
      main.feComparisons s B c i + 1 + main.fieldCharge s B c i ≤
        (statisticsMajorant reserve main.scale).eval (main.width s)) :
    main.computationalLoss s B c ≤ 2 ^ (s.inputs ^ 2) *
      (lossMajorant (statisticsMajorant reserve main.scale) main.scale).eval (main.width s) := by
  let w := main.width s
  let a := main.scale
  let S := (statisticsMajorant reserve a).eval w
  have hSup : (Finset.Icc 2 s.inputs).sup (main.feComparisons s B c) ≤ S :=
    Finset.sup_le fun i hi => (Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (tier i hi))
  have hStep : (main.dimensions s).stepLoss ≤ S :=
    compiler_stepLoss_le_statistics main s reserve
  have hCopies : main.generatorCopies s ≤ w ^ a.seedExponent := Nat.div_le_self _ _
  have hFE : (Finset.Icc 2 s.inputs).sup (main.feComparisons s B c) ≤ S * (1 + w ^ a.seedExponent) :=
    hSup.trans (by rw [Nat.mul_add, mul_one]; exact Nat.le_add_right _ _)
  have hG : (main.dimensions s).stepLoss * main.generatorCopies s ≤ S * (1 + w ^ a.seedExponent) :=
    (Nat.mul_le_mul hStep hCopies).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have hInput : s.inputs ≤ w := by
    change s.inputs ≤ a.width s.security s.inputs s.size s.outputs
    unfold CompilerScale.width
    omega
  have hSq : (s.inputs + 2) ^ 2 ≤ (w + 2) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hInput _) _
  simp only [lossMajorant, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  calc
    main.computationalLoss s B c =
        compilerFECount s.inputs * (Finset.Icc 2 s.inputs).sup (main.feComparisons s B c) +
          compilerTreeCount s.inputs * ((main.dimensions s).stepLoss * main.generatorCopies s) := by
        unfold MainConstruction.computationalLoss MainConstruction.generatorComparisons
        ac_rfl
    _ ≤ compilerFECount s.inputs * (S * (1 + w ^ a.seedExponent)) +
          compilerTreeCount s.inputs * (S * (1 + w ^ a.seedExponent)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hFE) (Nat.mul_le_mul_left _ hG)
    _ = (compilerFECount s.inputs + compilerTreeCount s.inputs) *
          (S * (1 + w ^ a.seedExponent)) := by rw [Nat.add_mul]
    _ ≤ compilerHybridLoss s.inputs * (S * (1 + w ^ a.seedExponent)) :=
        Nat.mul_le_mul_right _ (compiler_count_le_loss s.inputs)
    _ ≤ ((w + 2) ^ 2 * 2 ^ (s.inputs ^ 2)) * (S * (1 + w ^ a.seedExponent)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSq)
    _ = _ := by change _ = 2 ^ (s.inputs ^ 2) * (((w + 2) ^ 2 * S) * (1 + w ^ a.seedExponent)); ac_rfl

end Obfuscation.Theorem.MainProof

end
