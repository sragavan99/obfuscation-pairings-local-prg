module

public import Obfuscation.Defs.OpenPower.Arithmetic
public import Obfuscation.Defs.Theorem.GeneratorSupply
public import Obfuscation.Defs.Theorem.Regimes

/-!
Provenance: new-here — `def:params`, `def:main-obfuscator`, `lem:fe-selective`,
`lem:main-overheads` and `thm:main`. The scale and security coefficients come
from the size-generic compiler, whose proof `thm_compiler` checks [BV15]
Theorems 3.2–3.3.

At a shape Ξ the Lean width is CompilerScale.width. The inner parameter λ̃,
message width and function cap are the compiler dimensions at each used
tier. Each FE instance uses one output-matrix PRG length and one group
parameter. The additional PRG length is determined at the compiler's seed
length. Both parameter sets are empty when n ≤ 1. The capacity threshold Y₀
gives the logarithmic envelope and the child tape bound. The six reads per template give k = 6d. Given the public-work
exponent E_1 and enlarged coefficient C_H, the paper sets E_* = 2+E_1+8j̄(b+1),
H = max(H_min, ceil(4E_*/γ)), Ȳ₀ = 2(Y₀+36+k+j̄+b) and
A_* = 2+E_*+ceil(log₂(2+C_H Ȳ₀^E_*)). The common succinctness exponent for
the compiler is A_* + 3, which covers the padded encryption circuit.

For each security mass θ, the tier statistics are (1−θ)^(Y^5) plus the field charge times
2^(-2W^4). The second term includes field draws, repairs, rank failures,
aborts and interval shifts, as in `lem:fe-selective`. The compiler's
comparison coefficients weight the FE and generator statistics. Fixed
polynomials bound the computational and statistical charges for the regimes.
`FixedParameters` pins the level count, depth-zero key columns, pad width,
aggregate columns and output types of each record, using the formula cap of
`lem:formula`. A clause of `thm_main` fixes the FE family and full records,
including the selections, both list lengths at each level and the key columns
at positive levels, to the padded scheme at the compiler's parameters.

The two reserves share the compiler and FE overhead and satisfy q_P ≤ q_B by
construction. The proof obligations of `thm_main` include both inequalities
q_P(w) ≥ q_C(w) + max_i q_FE(Y_i) and
q_B(w) ≥ max{q_P(w), q_C(w) + q_SP(Ξ) + q_⊕(m_⊕, h_⊕, 2)},
using the compiler's processing charge and generator reduction. All
dimensions and witnesses are chosen before the mass, test cap and gaps. Security
at a shape is stated for fixed pairs. The regime corollaries use the two-stage averaging
lemma after bounding each shape's gap.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open scoped NNReal

/-- A common public shape for equivalent challenge circuits. -/
structure PublicShape where
  security : ℕ
  inputs : ℕ
  size : ℕ
  outputs : ℕ

/-- Terms of one selection node in (15). -/
structure SelectionCounts where
  copies : ℕ
  products : ℕ
  depthWidth : ℕ
  columnWidth : ℕ

/-- Padded first and second lists and the key columns at one depth. -/
structure LevelCounts where
  firstList : ℕ
  secondList : ℕ
  keyColumns : ℕ

/-- Numeric data of a public choice at the fixed inner dimensions. -/
structure FECounts where
  selections : List SelectionCounts
  levels : List LevelCounts
  outputTypes : ℕ
  padWidth : ℕ
  aggregateColumns : ℕ

def stretchDenominator (B : SPRG.Family) : ℕ :=
  Nat.floor (1 / B.stretch) + 2

def powerDenominator (c : ℚ) : ℕ :=
  Nat.floor (1 / (c : ℝ)) + 2

def constructionExponent (B : SPRG.Family) (c : ℚ) : ℕ :=
  4 * powerDenominator c * stretchDenominator B

def depthCount (B : SPRG.Family) : ℕ :=
  6 * B.arity

/-- The final `len` descent weights u_(k−len+1), …, u_k. -/
def descentWeights (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => [3 ^ (k - 1)]
  | len + 2 =>
    let tail := descentWeights k (len + 1)
    let base := 3 ^ (k - (len + 2))
    max (128 * base) (64 * (tail.headD 0 - 2 * base)) :: tail

def feAlpha (B : SPRG.Family) : ℝ :=
  1 / ((stretchDenominator B : ℝ) + 1)

/-- The descent exponent γ at the FE dimensions. -/
def feGamma (B : SPRG.Family) : ℝ :=
  let k := depthCount B
  feAlpha B / ((descentWeights k k).sum : ℝ)

def succinctnessSaving (B : SPRG.Family) : ℝ :=
  feGamma B / 4

/-- The minimum root degree H_min of def:params. -/
def feMinimumRootDegree (B : SPRG.Family) (c : ℚ) : ℕ :=
  16 * (1 + powerDenominator c) * (1 + stretchDenominator B) * (1 + depthCount B)

/-- The exponent E_* used before the absorption of def:a-star. -/
def feWorkExponent (B : SPRG.Family) (c : ℚ) (E₁ : ℕ) : ℕ :=
  2 + E₁ + 8 * powerDenominator c * (stretchDenominator B + 1)

def feRootDegree (B : SPRG.Family) (c : ℚ) (E₁ : ℕ) : ℕ :=
  max (feMinimumRootDegree B c) (Nat.ceil (4 * (feWorkExponent B c E₁ : ℝ) / feGamma B))

def feCoefficientFactor (B : SPRG.Family) : ℕ :=
  2 ^ (2 * stretchDenominator B + 6)

/-- The coefficient C_H after integer enlargement. -/
def feEnlargedCoefficient (B : SPRG.Family) (coefficient : ℝ) : ℕ :=
  feCoefficientFactor B * Nat.ceil coefficient

/-- The scale envelope Ȳ₀ of def:a-star. -/
def feCapacityEnvelope (B : SPRG.Family) (c : ℚ) (capacityFloor : ℕ) : ℕ :=
  2 * (capacityFloor + 36 + depthCount B + powerDenominator c + stretchDenominator B)

/-- The paper's succinctness exponent A_*. -/
def feAbsorptionExponent (EStar C_H YBar₀ : ℕ) : ℕ :=
  2 + EStar + Nat.clog 2 (2 + C_H * YBar₀ ^ EStar)

def nextPowerOfTwo (n : ℕ) : ℕ :=
  2 ^ Nat.clog 2 n

/-- One chosen implementation and its fixed dimension and reduction bounds. -/
structure MainConstruction where
  scale : CompilerScale
  capacityFloor : ℕ
  functionRootDegree : ℕ
  publicWorkExponent : ℕ
  publicWorkCoefficient : ℕ
  compression : ℚ
  tapeExponent : ℕ
  fe : FEFamily
  generator : GenFamily
  publicChoices : PublicShape → ℕ → List FECounts
  feOverhead : Polynomial ℕ
  generatorOverhead : Polynomial ℕ
  lossMajorant : Polynomial ℕ
  statisticsMajorant : Polynomial ℕ

namespace MainConstruction

variable (C : MainConstruction) (s : PublicShape)

def dimensions : CompilerDimensions :=
  compilerDimensions C.scale s.security s.inputs s.size s.outputs

def width : ℕ :=
  (C.dimensions s).w

def obfuscator : IOFamily :=
  def_compiler_io C.scale C.fe C.generator

def innerY (B : SPRG.Family) (c : ℚ) (i : ℕ) : ℕ :=
  let d := C.dimensions s
  nextPowerOfTwo (C.capacityFloor + d.mu + d.messageWidth i + 32 +
    depthCount B + powerDenominator c + stretchDenominator B +
    compilerRootCeil C.functionRootDegree d.T)

def outputBase (B : SPRG.Family) (c : ℚ) (i : ℕ) : ℕ :=
  nextPowerOfTwo (max (C.innerY s B c i ^ (4 * powerDenominator c))
    (compilerRootCeil (2 * stretchDenominator B + 2) (16 * (C.dimensions s).T)))

def matrixWidth (B : SPRG.Family) (c : ℚ) (i : ℕ) : ℕ :=
  C.outputBase s B c i ^ (stretchDenominator B + 1)

def outputNativeLength (B : SPRG.Family) (c : ℚ) (i : ℕ) : ℕ :=
  C.outputBase s B c i ^ stretchDenominator B

def groupW (B : SPRG.Family) (c : ℚ) (i : ℕ) : ℕ :=
  C.innerY s B c i + Nat.clog 2 (2 * C.matrixWidth s B c i + 2)

def groupParameter {F : def_pairing} (P : PairingImplementation F) (B : SPRG.Family)
    (c : ℚ) (jP i : ℕ) : ℕ :=
  let initial := max P.orderOnset
    (Nat.ceil ((2 / (P.lowerOrderCoefficient : ℝ)) ^
      ((jP : ℝ) / ((jP : ℝ) - 1))))
  initial * C.groupW s B c i ^ (4 * jP)

/-- The generator uses a ceiling root power, with rational compression. -/
def generatorNativeLength : ℕ :=
  generatorNativeSeed C.compression (C.dimensions s).d

def generatorCopies : ℕ :=
  generatorTapeCount C.tapeExponent C.compression (C.dimensions s).d

def nativeLengths (B : SPRG.Family) (c : ℚ) : Finset ℕ :=
  if 2 ≤ s.inputs then
    insert (C.generatorNativeLength s) ((Finset.Icc 2 s.inputs).image (C.outputNativeLength s B c))
  else ∅

def groupParameters {F : def_pairing} (P : PairingImplementation F) (B : SPRG.Family)
    (c : ℚ) (jP : ℕ) : Finset ℕ :=
  (Finset.Icc 2 s.inputs).image (C.groupParameter s P B c jP)

/-- The pairing reserve covers the compiler and FE reductions. -/
def pairingOverhead : Polynomial ℕ :=
  Polynomial.X ^ C.scale.reductionExponent + C.feOverhead

/-- The PRG reserve also covers the compiler's generator reduction. -/
def prgOverhead : Polynomial ℕ :=
  C.pairingOverhead + C.generatorOverhead

/-- The sum of the PRG and pairing counts in lem:fe-selective for one public choice. -/
def comparisons (B : SPRG.Family) (c : ℚ) (i : ℕ) (X : FECounts) : ℕ :=
  let y := C.innerY s B c i
  let M := C.matrixWidth s B c i
  let D := 1 + 4 * (2 * Nat.log2 M)
  3 * depthCount B +
    (X.selections.map fun x => 2 * x.copies * x.products * x.depthWidth).sum +
    y ^ 5 * X.outputTypes * M + D * M ^ 2

/-- The expression maximized in lem:fe-selective before its factor of 2^12. -/
def fieldOperations (B : SPRG.Family) (c : ℚ) (i : ℕ) (X : FECounts) : ℕ :=
  let M := C.matrixWidth s B c i
  let D := 1 + 4 * (2 * Nat.log2 M)
  1 + (X.levels.map fun x => 1 + x.firstList + x.secondList + x.keyColumns).sum +
    (X.selections.map fun x =>
      x.copies * (1 + x.products * x.depthWidth) * (3 + x.columnWidth * x.depthWidth)).sum +
    (1 + X.padWidth + X.aggregateColumns + D) * M ^ 2

def feComparisons (B : SPRG.Family) (c : ℚ) (i : ℕ) : ℕ :=
  2 * ((C.publicChoices s i).map (C.comparisons s B c i)).foldl max 0

def fieldCharge (B : SPRG.Family) (c : ℚ) (i : ℕ) : ℕ :=
  let F := 2 ^ 12 * ((C.publicChoices s i).map (C.fieldOperations s B c i)).foldl max 0
  32 * (1 + C.feComparisons s B c i) * (1 + F)

def badMass (theta : unitInterval) (copies : ℕ) : ℝ≥0 :=
  (Real.toNNReal (1 - (theta : ℝ))) ^ copies

def feStatistics (B : SPRG.Family) (c : ℚ) (theta : unitInterval) (i : ℕ) : ℝ≥0 :=
  badMass theta (C.innerY s B c i ^ 5) +
    (C.fieldCharge s B c i : ℝ≥0) *
      (2 : ℝ≥0) ^ (-(2 * (C.groupW s B c i : ℝ) ^ (4 : ℕ)))

def generatorComparisons : ℕ :=
  (C.dimensions s).stepLoss * compilerTreeCount s.inputs

/-- Exact comparison weights for the two statistical charges. The outer
term uses the upper bound at w^5 copies. -/
def statistics (B : SPRG.Family) (c : ℚ) (theta : unitInterval) : ℝ≥0 :=
  (compilerFECount s.inputs : ℝ≥0) * (Finset.Icc 2 s.inputs).sup (C.feStatistics s B c theta) +
    (C.generatorComparisons s : ℝ≥0) * badMass theta (C.width s ^ 5)

def computationalLoss (B : SPRG.Family) (c : ℚ) : ℕ :=
  compilerFECount s.inputs * (Finset.Icc 2 s.inputs).sup (C.feComparisons s B c) +
    C.generatorComparisons s * C.generatorCopies s

def gap (B : SPRG.Family) (c : ℚ) (theta : unitInterval) (epsS epsP : ℝ≥0) : ℝ≥0 :=
  ((2 ^ (s.inputs ^ 2) * C.lossMajorant.eval (C.width s) : ℕ) : ℝ≥0) *
    (epsS + epsP) + C.statistics s B c theta

def FixedParameters (B : SPRG.Family) {F : def_pairing} (P : PairingImplementation F)
    (c : ℚ) (jP : ℕ) : Prop :=
  let EStar := feWorkExponent B c C.publicWorkExponent
  let YBar₀ := feCapacityEnvelope B c C.capacityFloor
  32 ≤ C.capacityFloor ∧ 16 ≤ C.scale.securityExponent ∧
  (∀ v ≥ C.capacityFloor,
    SPRG.logLength (v ^ constructionExponent B c) ^ C.tapeExponent ≤ v ∧
    v * SPRG.tapeLength (v ^ constructionExponent B c) C.tapeExponent ≤
      SPRG.outputLength (v ^ constructionExponent B c) B.stretch) ∧
  C.functionRootDegree = feRootDegree B c C.publicWorkExponent ∧
  feCoefficientFactor B ≤ C.publicWorkCoefficient ∧
  C.scale.succinctExponent = feAbsorptionExponent EStar C.publicWorkCoefficient YBar₀ + 3 ∧
  0 < C.compression ∧ (C.compression : ℝ) < B.stretch / (1 + B.stretch) ∧
  B.costExponent ≤ C.tapeExponent ∧
  Obfuscation.Statements.CompilerResources C.scale (succinctnessSaving B) C.fe C.generator ∧
  FEUniform C.fe ∧ GenUniform C.generator ∧
  RealizesGenerator B C.tapeExponent C.compression C.generator ∧
  (∀ s : PublicShape, 0 < s.security → 0 < s.outputs → 2 ≤ s.inputs →
    (C.width s ^ 5 ≤ C.generatorCopies s ∧
      2 * (C.dimensions s).d ≤ SPRG.outputLength (C.generatorNativeLength s) B.stretch) ∧
    (∀ i ∈ Finset.Icc 2 s.inputs,
      let Y := C.innerY s B c i
      let M := C.matrixWidth s B c i
      let W := C.groupW s B c i
      let shares := Y ^ 5
      let addressBits := 2 * Nat.log2 M
      let tracks := 1 + 4 * addressBits
      let fieldBits := P.upperOrderCoefficient * C.groupParameter s P B c jP i + 2 * W ^ 4
      let labelBits := 2 * fieldBits + 1
      let scalarPositions := tracks * (65 * labelBits + 1)
      let smudgingBits := OpenPower.maskWidth fieldBits W
      let openedBits := OpenPower.openedWidth fieldBits W shares
      let formulas := scalarPositions * openedBits
      let wireTypes := tracks * (4 * fieldBits + 1)
      let rawTypes := scalarPositions * smudgingBits
      let localChoices := (1 + addressBits) * wireTypes + rawTypes
      let graphOrder := 2 * OpenPower.formulaSizeBound fieldBits W shares
      let matrixEntries := (graphOrder - 1) * graphOrder
      let positionsPerEntry := matrixEntries * (1 + localChoices)
      let triplesPerShare := shares ^ 3 - (shares - 1) ^ 3
      let connectorEdges := 2 * positionsPerEntry * triplesPerShare - 1
      let templates := formulas * matrixEntries * positionsPerEntry *
        (shares ^ 3 + shares * triplesPerShare)
      C.publicChoices s i ≠ [] ∧
      M ≤ SPRG.outputLength (C.outputNativeLength s B c i) B.stretch ∧
      (∀ X ∈ C.publicChoices s i,
        X.levels.length = depthCount B ∧
        X.levels.head?.map LevelCounts.keyColumns = some ((templates + scalarPositions) * M ^ 2) ∧
        X.padWidth = 6 * 32 * labelBits ∧ X.aggregateColumns = scalarPositions ∧
        X.outputTypes = wireTypes + rawTypes + formulas * (graphOrder ^ 2 + matrixEntries * connectorEdges)) ∧
      C.feComparisons s B c i + 1 + C.fieldCharge s B c i ≤
        C.statisticsMajorant.eval (C.width s)) ∧
    (∀ m ∈ C.nativeLengths s B c, C.width s ^ (5 * constructionExponent B c) ≤ m) ∧
    (∀ κ ∈ C.groupParameters s P B c jP, C.width s ^ (64 * jP) ≤ κ) ∧
    C.computationalLoss s B c ≤ 2 ^ (s.inputs ^ 2) * C.lossMajorant.eval (C.width s) ∧
    C.generatorComparisons s ≤ (compilerHybridLoss s.inputs) *
      C.statisticsMajorant.eval (C.width s))

/-- Fixed-pair security at each shape. The supplied predicate can be SPRG security
or an instance at the exact native length and reduction cap. -/
def SecureFrom (B : SPRG.Family) {F : def_pairing} (P : PairingImplementation F)
    (c : ℚ) (jP : ℕ) (theta : unitInterval)
    (source : ℕ → ℕ → ℝ≥0 → Prop) (sourceFactor : ℝ≥0) : Prop :=
  let assumptions := fun (s : PublicShape) (t : ℕ) (epsS epsP : ℝ≥0) =>
    (∀ m ∈ C.nativeLengths s B c, source m (t + C.prgOverhead.eval (C.width s)) epsS) ∧
    (∀ κ ∈ C.groupParameters s P B c jP,
      Obfuscation.Statements.asm_bilateral F κ 2 3 1 (t + C.pairingOverhead.eval (C.width s)) epsP)
  ∀ s : PublicShape, 0 < s.security → 0 < s.outputs →
    (∀ t, s.inputs ≤ 1 → IOSecure (C.obfuscator s.security s.size s.inputs s.outputs) t 0) ∧
    ∀ t epsS epsP, assumptions s t epsS epsP →
      IOSecure (C.obfuscator s.security s.size s.inputs s.outputs) t
        (C.gap s B c theta (sourceFactor * epsS) epsP)

end MainConstruction

end Obfuscation.Theorem

end
