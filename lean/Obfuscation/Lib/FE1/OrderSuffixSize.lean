module

public import Obfuscation.Lib.FE1.OrderSuffixCircuit
public import Obfuscation.Lib.FE1.SelectivePublicBounds
import Obfuscation.Lib.FE1.SelectiveColumnWidths
import Obfuscation.Lib.FE1.OrderFormWidthBound
public import Obfuscation.Lib.FE1.OrderFormWidth

/-!
Checks a configuration-fixed polynomial allowance for suffix circuits as a
function of the initial circuit's gate allowance. The number of compositions
is the configuration's fixed number of levels.
Outside Lean: Mathlib's polynomial evaluation laws and natural monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem Polynomial

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- One positive-coefficient polynomial for the dimensions and local costs of a suffix step. -/
def suffixStepMajorant {R : Type*} [Semiring R] (b cap : R) : R :=
  let unit := b + 1024 * (b + 1) ^ 4
  let draw := b + b + (b + b * (22 * (b + 1) + 3))
  let write := (b + 1) * (3 * (b + 1) + 1) + 2 * ((b + 1) * (3 * (b + 1) + 1))
  let selector := 3 * (cap + unit) + 6 * draw + 18 * unit + 2 * write + draw + 4 * unit + 4 * b
  let g := unit + (draw + unit) + selector + draw
  let key := 3 * (((2 * b + 2 * b) * (6 * (b * b) + 4) + 6 * (b * b) + 7) * g) + 220 * g
  let publicKey := b + (2 * 3 * b +
    (2 * (2 * b + 2 * b) * b + (2 * b * b + (2 * b * b + 2 * b * b))))
  let ciphertext := 3 * b + (b * b + ((2 * b + 2 * b) * b + b * b))
  let view := publicKey + (b * 3 * b + ciphertext)
  cap + 4 + (31 * g + (1 + ((6 + 8 * b + 6 * b) * (3 * g) +
    (b * 3 * key + (3 + 3 * b + 3 * b) * (3 * g)))) + 4 * (1 + view))

/-- Iterate the bound over a fixed number of levels. -/
def suffixGateMajorant {R : Type*} [Semiring R] (b : R) : ℕ → R → R
  | 0, cap => cap
  | k + 1, cap => suffixGateMajorant b k (suffixStepMajorant b cap)

theorem suffixStepMajorant_mono {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    suffixStepMajorant a c ≤ suffixStepMajorant b d := by
  dsimp only [suffixStepMajorant]
  gcongr

theorem suffixStepMajorant_ge (b cap : ℕ) : cap ≤ suffixStepMajorant b cap := by
  dsimp only [suffixStepMajorant]
  omega

theorem suffixGateMajorant_mono {a b c d : ℕ} (k : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
    suffixGateMajorant a k c ≤ suffixGateMajorant b k d := by
  induction k generalizing c d with
  | zero => exact hcd
  | succ k ih => exact ih (suffixStepMajorant_mono hab hcd)

theorem suffixGateMajorant_levels_mono (b cap : ℕ) {a k : ℕ} (h : a ≤ k) :
    suffixGateMajorant b a cap ≤ suffixGateMajorant b k cap := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (suffixGateMajorant_mono _ le_rfl (suffixStepMajorant_ge b cap))

/-- Polynomial evaluation commutes with the fixed-length iteration. -/
theorem eval_suffixGateMajorant (Y : ℕ) (b cap : Polynomial ℕ) (k : ℕ) :
    (suffixGateMajorant b k cap).eval Y = suffixGateMajorant (b.eval Y) k (cap.eval Y) := by
  induction k generalizing cap with
  | zero => rfl
  | succ k ih =>
    rw [suffixGateMajorant, suffixGateMajorant, ih]
    simp only [suffixStepMajorant, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_one]

/-- A single number bounds the polynomial's elementary arguments for one plan. -/
structure SuffixGateDimensions (S : SetupPlan C I o) (width b : ℕ) : Prop where
  first : ∀ t, S.plan.firstWidth t ≤ b
  second : ∀ t, S.plan.secondWidth t ≤ b
  columns : ∀ t, S.plan.columns t ≤ b
  description : C.pairing.descriptionLength (C.groupIndex I) ≤ b
  element : ∀ side, C.pairing.elementLength side (C.groupIndex I) ≤ b
  scalar : C.pairing.scalarLength (C.groupIndex I) ≤ b
  gate : C.pairing.gateBound (C.groupIndex I) ≤ b
  tape : C.scalarTapeWidth I ≤ b
  form : width ≤ b

set_option maxHeartbeats 750000 in
/-- Arithmetic substitution of the public bounds into one suffix step. -/
theorem SetupPlan.orderSuffixStepGateBound_le_majorant (S : SetupPlan C I o) {width b cap : ℕ}
    (h : SuffixGateDimensions S width b) (t : Fin C.levels) :
    S.orderSuffixStepGateBound width t cap ≤ suffixStepMajorant b cap := by
  dsimp only [orderSuffixStepGateBound, quadSimulatorGates, quadSimulatorKeyGates,
    selectorSuffixPowerCost, selectorReshareGateCost, selectorWriteShareCost, reshareDrawCost,
    orderFormScalarGates, quadProcessorUnit, quadViewLength, quadPublicKeyLength, quadCiphertextLength,
    groupMatrixLength, suffixStepMajorant]
  gcongr <;> first | exact h.first t | exact h.second t | exact h.columns t | exact h.description |
    exact h.element _ | exact h.scalar | exact h.gate | exact h.tape | exact h.form

/-- Compose the uniform cost allowance for any list of remaining levels. -/
theorem SetupPlan.orderSuffixGateBound_le_majorant (S : SetupPlan C I o) {width b cap : ℕ}
    (h : SuffixGateDimensions S width b) (levels : List (Fin C.levels)) :
    S.orderSuffixGateBound width levels cap ≤ suffixGateMajorant b levels.length cap := by
  induction levels generalizing cap with
  | nil => rfl
  | cons t ts ih =>
    exact (ih (cap := S.orderSuffixStepGateBound width t cap)).trans
      (suffixGateMajorant_mono ts.length le_rfl (S.orderSuffixStepGateBound_le_majorant h t))

/-- A polynomial in the public scale bounds all dimensions of all supported plans. -/
theorem exists_suffixGateDimensions (C : Configuration) (valid : C.Valid) (formWidth : Instance → ℕ)
    (formPolynomial : Polynomial ℕ)
    (formFits : ∀ I, C.ValidInstance I → formWidth I ≤ formPolynomial.eval
      (I.innerY C.generator C.compression C.constants)) :
    ∃ bounds : Polynomial ℕ, ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o),
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk → S.plan.InstructionsCorrect →
      SuffixGateDimensions S (formWidth I) (bounds.eval (I.innerY C.generator C.compression C.constants)) := by
  classical
  by_cases h : ∃ I, C.ValidInstance I
  · obtain ⟨_, shape₀⟩ := h
    have hc := shape₀.2.2.2.2.2.1
    have floor := shape₀.2.2.2.2.2.2.1
    have hH := shape₀.2.2.2.2.2.2.2
    obtain ⟨a, da, roots⟩ := exists_rootColumns_monomial valid hc floor hH
    obtain ⟨b, db, masses⟩ := exists_instructionMass_monomial valid hc floor hH
    obtain ⟨du, units⟩ := publicWork_unit_bound C.generator C.compression C.constants.capacityFloor
      C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hc floor valid.2.2.1
    obtain ⟨u, _, hUnits⟩ := units C.constants.functionRootDegree hH
    let base : Polynomial ℕ := 1 + monomial du u + monomial da a + monomial db b
    let rowBound := (1 + base) * (115 * base) * base
    let colBound := base + (26 * base) * base ^ 2
    refine ⟨base + rowBound + colBound + formPolynomial, fun I shape o S hPlan correct => ?_⟩
    let Y := I.innerY C.generator C.compression C.constants
    let B := base.eval Y
    let P := S.plan
    let T := P.instructions.publicWorkMass
    let F := C.pairing
    let κ := C.groupIndex I
    let R := rowBound.eval Y
    let Q := colBound.eval Y
    have hUnit : publicWorkUnit C I ≤ B := by
      have h : publicWorkUnit C I ≤ u * Y ^ du := hUnits I shape
      simp only [B, base, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_monomial]
      omega
    have hRoot : C.rootColumns I ≤ B := by
      have h : C.rootColumns I ≤ a * Y ^ da := roots I shape
      simp only [B, base, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_monomial]
      omega
    have hMass : T ≤ B := by
      have h := masses I shape (C.rows I S.wirings) S.hk
      rw [← hPlan] at h
      change T ≤ b * Y ^ db at h
      simp only [B, base, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_monomial]
      omega
    have base_le : B ≤ B + R + Q + formPolynomial.eval Y := by omega
    have hRow : InstructionList.publicWorkRowFactor F κ ≤ 115 * B :=
      (publicWork_rowFactor_le_unit valid).trans (Nat.mul_le_mul_left 115 hUnit)
    have hBlocks : C.rootBlocks I ≤ B := (le_publicWorkUnit (by simp [publicWorkUnits])).trans hUnit
    have hPayload : 2 * SelectorPayloadLength F κ ≤ 26 * B := by
      have h : SelectorPayloadLength F κ ≤ 13 * B :=
        (publicWork_payload_le_unit valid).trans (Nat.mul_le_mul_left 13 hUnit)
      omega
    change SuffixGateDimensions S (formWidth I) ((base + rowBound + colBound + formPolynomial).eval Y)
    simp only [Polynomial.eval_add]
    change SuffixGateDimensions S (formWidth I) (B + R + Q + formPolynomial.eval Y)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      have leR : P.firstWidth t ≤ R := by
        simpa only [R, rowBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_ofNat] using
          ((P.instructions.firstCount_le_publicWorkMass F κ (C.rootBlocks I) correct.selectors_triples_pos t).trans
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_left hBlocks _) hRow) hMass))
      exact leR.trans (by omega)
    · intro t
      have leR : P.secondWidth t ≤ R := by
        refine (P.instructions.secondCount_le_publicWorkMass F κ correct.selectors_triples_pos t).trans ?_
        have h := Nat.mul_le_mul hRow hMass
        have hB := Nat.mul_le_mul_right B (Nat.le_mul_of_pos_left (115 * B) (Nat.succ_pos B))
        simp only [R, rowBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_ofNat]
        change InstructionList.publicWorkRowFactor F κ * T ≤ (1 + B) * (115 * B) * B
        exact h.trans (by simpa only [Nat.add_comm 1 B, Nat.succ_eq_add_one] using hB)
      exact leR.trans (by omega)
    · intro t
      have leQ : P.columns t ≤ Q := by
        refine (P.instructions.columns_le_outputMass (C := C) (I := I) t).trans ?_
        simpa only [Q, colBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_ofNat] using Nat.add_le_add hRoot (Nat.mul_le_mul hPayload (Nat.pow_le_pow_left hMass 2))
      exact leQ.trans (by omega)
    · exact (publicWork_groupResource_le valid).1.trans (hUnit.trans base_le)
    · exact fun side => ((publicWork_groupResource_le valid).2 side).trans (hUnit.trans base_le)
    · exact ((valid.2.1.2.2.2.2.2.2.1 κ).2.2.2.1).trans
        ((le_publicWorkUnit (by simp [κ, publicWorkUnits])).trans (hUnit.trans base_le))
    · exact ((valid.2.1.2.2.2.2.2.2.1 κ).2.1).trans
        ((le_publicWorkUnit (by simp [κ, publicWorkUnits])).trans (hUnit.trans base_le))
    · exact (le_publicWorkUnit (by simp [publicWorkUnits])).trans (hUnit.trans base_le)
    · have hForm : formWidth I ≤ formPolynomial.eval Y := formFits I shape
      exact hForm.trans (by omega)
  · exact ⟨0, fun I shape => (h ⟨I, shape⟩).elim⟩


set_option maxRecDepth 4000 in
/-- Choose an overhead polynomial before the instance or the setup plan. -/
theorem exists_orderSuffixGateReserve (C : Configuration) (valid : C.Valid) (initial : Polynomial ℕ) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o),
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk → S.plan.InstructionsCorrect →
      ∀ (levels : List (Fin C.levels)), levels.length ≤ C.levels → ∀ cap,
        cap ≤ initial.eval (I.innerY C.generator C.compression C.constants) →
        S.orderSuffixGateBound (orderFormWidth C I) levels cap ≤
          reserve.eval (I.innerY C.generator C.compression C.constants) := by
  obtain ⟨poly, fits⟩ := exists_orderFormWidth_poly C valid
  obtain ⟨bounds, hBounds⟩ := exists_suffixGateDimensions C valid (orderFormWidth C) poly fits
  refine ⟨suffixGateMajorant bounds C.levels initial, fun I shape o S publicPlan correct levels length cap hCap => ?_⟩
  rw [eval_suffixGateMajorant]
  exact (S.orderSuffixGateBound_le_majorant (hBounds I shape S publicPlan correct) levels).trans
    ((suffixGateMajorant_mono levels.length le_rfl hCap).trans
      (suffixGateMajorant_levels_mono _ _ length))

end Obfuscation.FE1

end
