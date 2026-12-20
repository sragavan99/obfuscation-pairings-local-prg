module

public import Obfuscation.Defs.Bilinear.ConstructionSchedule
public import Obfuscation.Defs.Bilinear.Digits
public import Obfuscation.Defs.Bilinear.Forest
public import Mathlib.Data.ZMod.Basic

/-!
Provenance: new-here — the descent forest in `sec:bd-descents`, `cor:descents` and `lem:count`.

The public record carries the template count, the two source groups' encoding
length bounds at the common group parameter κ, the group orders, the field bit
length and one tuple of address maps per template. The payload order bounds
express the two numerical facts used in `lem:digit-facts`. The group scale
gives log₂ p ≥ 2W with W > ceil(log₂(2M + 2)). The distinct encodings of
length at most ℓ₁ give p < 2^(ℓ₁ + 1).
Each template occupies a block of 2ᵏ roots, one per pattern with that template's
maps. The forest uses the general descent builder with the construction's
invocation count. The counts hold for arbitrary arrays and bounded weights at
these public dimensions.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

/-- The invocation rule shared by the descent forest and the FE selector compiler. -/
def weightedInvocationRule {k : ℕ} (s : Schedule k) (M ℓ₁ ℓ₂ : ℕ) : ForestRule k M :=
  fun ν _ => weightedInvocations ℓ₁ ℓ₂ (s.r M ν)

structure ConstructionInputs (k M m : ℕ) (α : ℝ) where
  setup : Setup k M m α
  powerOfTwo : M.isPowerOfTwo
  templateCount : ℕ
  templateCount_pos : 0 < templateCount
  encodingLength₁ : ℕ
  encodingLength₂ : ℕ
  pBits : ℕ
  groupOrder : Fin k → ℕ
  groupOrder_prime : ∀ t, (groupOrder t).Prime
  groupOrder_bounds : ∀ t, 4 * M < groupOrder t ∧ groupOrder t < 2 ^ pBits
  groupOrder_payload_bounds : ∀ t,
    2 ^ (Nat.clog 2 (2 * M + 2) + 1) ≤ groupOrder t ∧
      groupOrder t < 2 ^ (encodingLength₁ + 1)
  addresses : Fin templateCount → Addresses k M m

namespace ConstructionInputs

variable {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)

def schedule : Schedule k :=
  constructionSchedule c.setup.rounds_pos c.setup.alpha_pos

def direct : Prop :=
  Direct M c.setup.rounds_pos c.setup.alpha_pos

def rootCount : ℕ :=
  c.templateCount * 2 ^ k

/-- The root's template is its block number in the root enumeration. -/
def rootAddresses (root : Fin c.rootCount) : Addresses k M m :=
  c.addresses ⟨root.val / 2 ^ k, (Nat.div_lt_iff_lt_mul (pow_pos (by decide) k)).2 root.isLt⟩

abbrev Node :=
  ForestNode c.schedule M m c.rootCount c.pBits

def invocationRule : ForestRule k M :=
  weightedInvocationRule c.schedule M c.encodingLength₁ c.encodingLength₂

abbrev Weights :=
  ForestWeights c.schedule c.rootAddresses c.invocationRule c.pBits

abbrev RootArrays :=
  Fin c.rootCount → Arrays k M m

def BitRoots (X : c.RootArrays) : Prop :=
  ∀ i, BitArrays (X i)

def forest (hA : c.schedule.Admissible) (X : c.RootArrays) (weights : c.Weights) :
    List c.Node :=
  descentForest c.schedule c.rootAddresses c.invocationRule weights
    c.setup.rounds_pos c.setup.rows_pos hA X

def forestShape (hA : c.schedule.Admissible) : List (ForestNodeShape k M c.rootCount c.pBits) :=
  descentForestShape c.schedule c.rootAddresses c.invocationRule c.pBits
    c.setup.rounds_pos c.setup.rows_pos hA

end ConstructionInputs

end Obfuscation.Bilinear

end
