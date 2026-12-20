module

public import Obfuscation.Lib.FE1.NativeSelectorReductions
public import Obfuscation.Lib.FE1.OrderQuadNativeComparison
public import Obfuscation.Lib.FE1.SelectiveGarblingReserve
public import Obfuscation.Lib.FE1.SelectiveGuaranteeAssembly

/-!
Checks that the fixed quadratic, selector and exponent-garbling reserves
combine into the pairing part of the native selective-security theorem.
Outside Lean: Mathlib's `Polynomial.eval_add` and natural monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped NNReal Cslib.Probability.PMF

private theorem bilateral_size_mono {F : def_pairing} {κ a b : ℕ} {eps : ℝ≥0}
    (fits : a ≤ b) (secure : Statements.asm_bilateral F κ 2 3 1 b eps) :
    Statements.asm_bilateral F κ 2 3 1 a eps :=
  fun A hA => secure A (hA.trans fits)

/-- A single polynomial reserve covers every pairing comparison on either side. -/
theorem exists_nativePairingReductions (C : Configuration) (valid : C.Valid) (width : Polynomial ℕ)
    (quadratic : ∃ q, NativeQuadraticReductions C valid width q)
    (selector : ∃ s, NativeSelectorReductions C valid width s)
    (garbling : ∃ g, NativeGarblingReductions C valid width g) :
    ∃ reserve, NativePairingReductions C valid width reserve := by
  obtain ⟨q, hQuad⟩ := quadratic
  obtain ⟨s, hSelector⟩ := selector
  obtain ⟨g, hGarbling⟩ := garbling
  refine ⟨q + s + g, ?_⟩
  intro I shape Y hk counts δ t eps secure o f x₀ x₁ D hD comparisonError
  have hTotal : (q + s + g).eval Y = q.eval Y + s.eval Y + g.eval Y := by simp only [Polynomial.eval_add]
  have useQuad : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + q.eval Y) eps :=
    bilateral_size_mono (Nat.add_le_add_left (by rw [hTotal]; omega) t) secure
  have useSelector : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + s.eval Y) eps :=
    bilateral_size_mono (Nat.add_le_add_left (by rw [hTotal]; omega) t) secure
  have useGarbling : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + g.eval Y) eps :=
    bilateral_size_mono (Nat.add_le_add_left (by rw [hTotal]; omega) t) secure
  constructor
  · intro b indices hIndices wirings hWirings
    let x := if b then x₁ else x₀
    have quad := hQuad I shape t eps useQuad f x D hD indices hIndices wirings hWirings
    exact ⟨fun j => (quad j).1, fun j => (quad j).2.1, fun j => (quad j).2.2,
      hSelector I shape t eps useSelector f x D hD indices hIndices wirings hWirings⟩
  · intro indices hIndices u S hWirings hPlan _ _
    exact hGarbling I shape t eps useGarbling x₀ x₁ D hD indices hIndices u S hWirings hPlan

end Obfuscation.FE1

end
