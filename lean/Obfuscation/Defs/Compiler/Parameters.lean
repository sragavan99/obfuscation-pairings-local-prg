module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.NthRoot.Defs

/-! Public dimensions and comparison counts for the compiler. -/

@[expose] public section

namespace Obfuscation

/-- The exponents and reciprocal succinctness saving used to derive the outer dimensions.
The security and seed exponents are 16 and 4jb for the designated scale. -/
structure CompilerScale where
  securityExponent : ℕ
  seedExponent : ℕ
  succinctExponent : ℕ
  efficiencyExponent : ℕ
  generatorExponent : ℕ
  universalExponent : ℕ
  savingDenominatorOffset : ℕ

/-- The denominator of the saving in the FE encryption circuit. -/
def CompilerScale.savingDenominator (a : CompilerScale) : ℕ :=
  a.savingDenominatorOffset + 2

/-- The common exponent for the security, seed and public generator resources. -/
def CompilerScale.gateExponent (a : CompilerScale) : ℕ :=
  64 + max a.securityExponent (a.seedExponent * a.generatorExponent + 3)

/-- The outer parameter with the fixed offset that makes the size estimates apply. -/
def CompilerScale.width (a : CompilerScale) (lambda n s o : ℕ) : ℕ :=
  lambda + n + s + o + 32 + a.gateExponent + 12 * a.savingDenominator

/-- The exponent used to bound all raw circuit sizes in the recursion. -/
def CompilerScale.circuitExponent (a : CompilerScale) : ℕ :=
  2 * (6 * a.gateExponent + 128 + (a.gateExponent + 3) * a.succinctExponent) *
    a.savingDenominator + 1

/-- The scale choices for the outer construction. -/
def CompilerScale.fold1 (j b A B B_G B_U savingDenominatorOffset : ℕ) : CompilerScale :=
  { securityExponent := 16
    seedExponent := 4 * j * b
    succinctExponent := A
    efficiencyExponent := B
    generatorExponent := B_G
    universalExponent := B_U
    savingDenominatorOffset := savingDenominatorOffset }

/-- The common exponent bounding intermediate dimensions. -/
def CompilerScale.dimensionExponent (a : CompilerScale) : ℕ :=
  2 * a.circuitExponent + 2 * a.gateExponent + 40

/-- The exponent of the monomial bounding raw functional-key lengths. -/
def CompilerScale.secretKeyExponent (a : CompilerScale) : ℕ :=
  a.efficiencyExponent * (a.dimensionExponent + 1)

/-- The common exponent for padding each level's secret data. -/
def CompilerScale.secretExponent (a : CompilerScale) : ℕ :=
  a.dimensionExponent + 6 + a.secretKeyExponent

/-- The exponent for the size of the emitted evaluator. -/
def CompilerScale.workExponent (a : CompilerScale) : ℕ :=
  a.secretExponent + 4

/-- The reduction exponent budgets the scans and assembly of padded codes and the supplied
universal program compiler. -/
def CompilerScale.reductionExponent (a : CompilerScale) : ℕ :=
  32 * (a.workExponent + 4) + (a.dimensionExponent + 1) * a.universalExponent

/-- The polynomial overhead added to the test size in a compiler hop. -/
def CompilerScale.reductionOverhead (a : CompilerScale) (w : ℕ) : ℕ :=
  w ^ a.reductionExponent

/-- Integer upward rounding of a positive-denominator root. -/
def compilerRootCeil (den x : ℕ) : ℕ :=
  if x = 0 then 0 else 1 + Nat.nthRoot den (x - 1)

/-- The shared public widths in an obfuscation. -/
structure CompilerDimensions where
  w : ℕ
  d : ℕ
  mu : ℕ
  J : ℕ
  S : ℕ
  P : ℕ
  T : ℕ
  R : ℕ
  secretKeyCap : ℕ
  secretWidth : ℕ
  outputSize : ℕ

/-- Evaluate the dimension formulas at the given width, circuit exponent and gate exponent. -/
def CompilerScale.dimensionsAt (a : CompilerScale) (w J c_w : ℕ) : CompilerDimensions :=
  let S := w ^ J
  let P := 2 ^ 20 * S * Nat.clog 2 (S + 2)
  let T := w ^ (c_w + 10) * P
  let den := a.savingDenominator
  let R := compilerRootCeil den (w ^ ((c_w + 3) * a.succinctExponent * den) *
    T ^ (den - 1))
  { w := w
    d := w ^ a.seedExponent
    mu := w ^ a.securityExponent
    J := J
    S := S
    P := P
    T := T
    R := R
    secretKeyCap := w ^ a.secretKeyExponent
    secretWidth := w ^ a.secretExponent
    outputSize := w ^ a.workExponent }

/-- The outer dimensions `w`, `d`, `mu`, `J`, `S`, `P`, `T` and `R`. `T` is the function cap
and `S` is the source and recursive-child cap. The emitted evaluator's circuit size is bounded by
`outputSize = w^K`, where `K` is `a.workExponent`. -/
def compilerDimensions (a : CompilerScale) (lambda n s o : ℕ) : CompilerDimensions :=
  a.dimensionsAt (a.width lambda n s o) a.circuitExponent a.gateExponent

/-- The universal circuit cap is always positive. -/
theorem compilerDimensions_sourceCap_pos (a : CompilerScale) (lambda n s o : ℕ) :
    0 < (compilerDimensions a lambda n s o).S := by
  change 0 < a.width lambda n s o ^ a.circuitExponent
  apply Nat.pow_pos
  unfold CompilerScale.width
  omega

/-- The output cap also accommodates the source circuit. -/
theorem compilerDimensions_sourceFitsOutput (a : CompilerScale) (lambda n s o : ℕ) :
    s ≤ (compilerDimensions a lambda n s o).outputSize := by
  change s ≤ a.width lambda n s o ^ a.workExponent
  have hw : s ≤ a.width lambda n s o := by
    unfold CompilerScale.width
    omega
  exact hw.trans (Nat.le_pow (by simp [CompilerScale.workExponent]))

/-- The width of the public length field framing a level's functional key. -/
def CompilerDimensions.secretLengthWidth (d : CompilerDimensions) : ℕ :=
  Nat.clog 2 (d.secretKeyCap + 1)

/-- The top level returns the original output, and every lower level returns two ciphertexts. -/
def CompilerDimensions.levelOutput (d : CompilerDimensions) (n o i : ℕ) : ℕ :=
  if i = n then o else d.R + d.R

/-- The input of the FE function at a level, including a seed and the slot selector. -/
def CompilerDimensions.messageWidth (d : CompilerDimensions) (i : ℕ) : ℕ :=
  i + (d.d + 1)

/-- The exact FE count from the compiler's comparison recurrence. -/
def compilerFECount : ℕ → ℕ
  | 0 | 1 => 0
  | i + 2 => 2 ^ (i + 3) * compilerFECount (i + 1) + 2 ^ (i + 2)

/-- The exact coefficient of the compiler’s expansion and puncture loss. -/
def compilerTreeCount : ℕ → ℕ
  | 0 | 1 => 0
  | i + 2 => 2 ^ (i + 3) * compilerTreeCount (i + 1) + 4 + 2 ^ (i + 2) * (2 * (i + 2) + 2)

/-- The coefficient of the tree's one-level generator gap. -/
def CompilerDimensions.stepLoss (d : CompilerDimensions) : ℕ :=
  2 * d.P + 2 * d.R + 1

/-- The primitive-comparison count when an FE hop uses at most the given number of primitive
comparisons. -/
def compilerPrimitiveCount (d : CompilerDimensions) (n maxFE : ℕ) : ℕ :=
  d.stepLoss * compilerTreeCount n + compilerFECount n * maxFE

/-- The upper bound on the sum of comparison coefficients. -/
def compilerHybridLoss (n : ℕ) : ℕ :=
  (n + 2) ^ 2 * 2 ^ (n ^ 2)

end Obfuscation

end
