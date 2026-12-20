module

public import Obfuscation.Defs.Bilinear.ConstructionSchedule
public import Obfuscation.Defs.Sharing

/-!
Provenance: new-here — `def:params`, `lem:group-params`, `lem:dims` and `lem:formula`.

The scheme takes one inner FE shape directly. The shape of the
compiler at level i supplies (d.mu, d.messageWidth i, d.T). The arithmetic
reuses the project's ceiling root, power-of-two rounding and schedule. The
level count, γ, δ and H_min come from MainConstruction's shared parameters.
The formula depth and size come from the bounds in `lem:formula`. At the compiler tuple, the inner
scale, matrix and group dimensions agree by definitional equality.
The share count is Y^5, so its predecessor is the parameter h of the
connector-sharing interface, whose indices are Fin (h + 1).
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Obfuscation.Theorem

structure Constants where
  capacityFloor : ℕ
  functionRootDegree : ℕ
  tapeExponent : ℕ

structure Instance where
  security : ℕ
  messageWidth : ℕ
  functionCap : ℕ

/-- The compiler passes precisely these three inner parameters. -/
def Instance.ofCompiler (d : CompilerDimensions) (level : ℕ) : Instance :=
  ⟨d.mu, d.messageWidth level, d.T⟩

def Constants.ofMain (C : MainConstruction) : Constants :=
  ⟨C.capacityFloor, C.functionRootDegree, C.tapeExponent⟩

abbrev levelCount := Theorem.depthCount

abbrev stretchDenominator := Theorem.stretchDenominator
abbrev powerDenominator := Theorem.powerDenominator

abbrev alpha := Theorem.feAlpha
abbrev gamma := Theorem.feGamma
abbrev saving := Theorem.succinctnessSaving
abbrev minimumRootDegree := Theorem.feMinimumRootDegree

namespace Instance

variable (I : Instance) (B : SPRG.Family) (c : ℚ) (C : Constants)

/-- The power-of-two scale with the number of levels made explicit. -/
def innerYAtDepth (k : ℕ) : ℕ :=
  nextPowerOfTwo (C.capacityFloor + I.security + I.messageWidth + 32 +
    k + powerDenominator c + stretchDenominator B +
    compilerRootCeil C.functionRootDegree I.functionCap)

def innerY : ℕ := I.innerYAtDepth B c C (levelCount B)

def outputBaseFloor : ℕ :=
  max (I.innerY B c C ^ (4 * powerDenominator c))
    (compilerRootCeil (2 * stretchDenominator B + 2) (16 * I.functionCap))

def outputBase : ℕ := nextPowerOfTwo (I.outputBaseFloor B c C)

def matrixWidth : ℕ := I.outputBase B c C ^ (stretchDenominator B + 1)

def nativeLength : ℕ := I.outputBase B c C ^ stretchDenominator B

def gridLog : ℕ :=
  Nat.clog 2 (I.outputBaseFloor B c C) * (stretchDenominator B + 1)

theorem routingWidth_eq : Routing.M (I.gridLog B c C) = I.matrixWidth B c C := by
  simp only [Routing.M, gridLog, matrixWidth, outputBase, nextPowerOfTwo, pow_mul]

def groupW : ℕ := I.innerY B c C + Nat.clog 2 (2 * I.matrixWidth B c C + 2)

def groupInitial {F : def_pairing} (P : PairingImplementation F) (jP : ℕ) : ℕ :=
  max P.orderOnset
    (Nat.ceil ((2 / (P.lowerOrderCoefficient : ℝ)) ^
      ((jP : ℝ) / ((jP : ℝ) - 1))))

def groupParameter {F : def_pairing} (P : PairingImplementation F) (jP : ℕ) : ℕ :=
  groupInitial P jP * I.groupW B c C ^ (4 * jP)

def orderBits {F : def_pairing} (P : PairingImplementation F) (jP : ℕ) : ℕ :=
  P.upperOrderCoefficient * I.groupParameter B c C P jP + 1

def drawBits {F : def_pairing} (P : PairingImplementation F) (jP : ℕ) : ℕ :=
  P.upperOrderCoefficient * I.groupParameter B c C P jP + 2 * I.groupW B c C ^ 4

def shareCount : ℕ := I.innerY B c C ^ 5

def sharingIndex : ℕ := I.shareCount B c C - 1

theorem innerY_pos : 0 < I.innerY B c C := by
  unfold innerY innerYAtDepth nextPowerOfTwo
  exact Nat.two_pow_pos _

theorem sharingIndex_succ : I.sharingIndex B c C + 1 = I.shareCount B c C :=
  Nat.sub_add_cancel (pow_pos (I.innerY_pos B c C) _)

/-- Positivity and the fixed bounds from the setup of lem:dims. -/
def Valid : Prop :=
  0 < I.security ∧ 0 < I.messageWidth ∧ 0 < I.functionCap ∧
  0 < B.arity ∧ 0 < B.stretch ∧ 0 < c ∧ 32 ≤ C.capacityFloor ∧
  minimumRootDegree B c ≤ C.functionRootDegree

end Instance

/-- The cap used to pad every encoding of one masked scalar bit. -/
abbrev formulaDepth := OpenPower.formulaDepthBound

abbrev formulaCap := OpenPower.formulaSizeBound

end Obfuscation.FE1

end
