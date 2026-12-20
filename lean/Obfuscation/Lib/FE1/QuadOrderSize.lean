module

public import Obfuscation.Lib.FE1.QuadOrderBudget
public import Obfuscation.Lib.FE1.OrderSuffixSize

/-!
Outside Lean: Mathlib's natural polynomial evaluation, addition, multiplication
and powers, and monotonicity of these operations over the naturals.
Checks one polynomial size reserve for all local quadratic reductions with
their description-dependent auxiliary circuit and their width substitutions.
-/

public noncomputable section

namespace Obfuscation.FE1

open Polynomial

private def quadBilateralWidthBound {R : Type*} [Semiring R] (b : R) : R :=
  let w := 3 + b + b
  b + ((w * 2 * b + w * 2 * b) + (w * 1 * b + w * 1 * b))

private def quadOrderLocalMajorant {R : Type*} [Semiring R] (b a c : R) : R :=
  let input := quadBilateralWidthBound b
  let count := 12 * (1 + b + b)
  let aux := a + (b * b + (b * b + b * (b * b) * b))
  let wide := input + (aux + count * b)
  let pk := b + (2 * 3 * b + (2 * (2 * b + 2 * b) * b + (2 * b * b + (2 * b * b + 2 * b * b))))
  let ct := 3 * b + (b * b + ((2 * b + 2 * b) * b + b * b))
  let output := b + (a + (1 + (pk + (b * 3 * b + ct))))
  let unit := b + 1024 * (b + 1) ^ 4
  let localGates := 31 * unit + 5 + 200 * (b + 1) * (b + b + 1) ^ 3 * unit
  let draw := b + b + (b + b * (22 * (b + 1) + 3))
  input + 2 * wide + 3 * (c + count * draw + 1) +
    (wide + 2 * output + 3 * (localGates + 1))

private def quadOrderLiftMajorant {R : Type*} [Semiring R] (b : R) : R :=
  let unit := b + 1024 * (b + 1) ^ 4
  let draw := b + b + (b + b * (22 * (b + 1) + 3))
  quadBilateralWidthBound b + 2 * quadBilateralWidthBound b +
    3 * (6 * (3 + b + b) * (3 * (draw + 2 * unit) + unit) + 2)

private def quadOrderProjectMajorant {R : Type*} [Semiring R] (b : R) : R :=
  b + ((2 * 3 * b + 1 * 3 * b) + (2 * 3 * b + 1 * 3 * b))

/-- The optional source projection and all local gates and ports have public majorants. -/
def quadOrderReductionMajorant {R : Type*} [Semiring R] (b a c : R) : R :=
  quadOrderLocalMajorant b a c + (quadOrderLiftMajorant b + quadOrderProjectMajorant b)

private theorem bilateralWidth_le (F : def_pairing) {κ w b : ℕ} (hw : w ≤ 3 + b + b)
    (hD : F.descriptionLength κ ≤ b) (hE : ∀ side, F.elementLength side κ ≤ b) :
    bilateralLength F κ 2 w 1 ≤ quadBilateralWidthBound b := by
  unfold bilateralLength quadBilateralWidthBound
  simp only [groupMatrixLength]
  gcongr
  all_goals exact hE _

private theorem widthChallengeLength_le (F : def_pairing) {κ w b : ℕ} (side : Option SourceSide)
    (hw : w ≤ 3 + b + b) (hD : F.descriptionLength κ ≤ b) (hE : ∀ side, F.elementLength side κ ≤ b) :
    widthChallengeLength F κ w side ≤ quadBilateralWidthBound b := by
  cases side with
  | none => exact bilateralWidth_le F hw hD hE
  | some s =>
    refine le_trans ?_ (bilateralWidth_le F hw hD hE)
    cases s <;> simp [mddhLength, bilateralLength, SourceSide.groupSide]
    all_goals omega

set_option maxHeartbeats 800000 in
private theorem quadOrderLocalCircuitSize_le (F : def_pairing) {κ u v Q a w c ell b count : ℕ}
    (side : Option SourceSide) (hW : w ≤ 3 + b + b)
    (hU : u ≤ b) (hV : v ≤ b) (hQ : Q ≤ b) (hTape : ell ≤ b) (hCount : count ≤ 12 * (1 + b + b))
    (hD : F.descriptionLength κ ≤ b) (hE : ∀ side, F.elementLength side κ ≤ b)
    (hScalar : F.scalarLength κ ≤ b) (hGate : F.gateBound κ ≤ b) :
    quadOrderLocalCircuitSize F κ u v Q a w c ell count side ≤ quadOrderLocalMajorant b a c := by
  have hIn := widthChallengeLength_le F side hW hD hE
  unfold quadOrderLocalCircuitSize quadOrderLocalMajorant quadAuxLength quadFormsLength orderLocalResultWidth
      quadViewLength quadPublicKeyLength quadCiphertextLength groupMatrixLength quadOrderTapeGateCost
      quadOrderLocalGates quadViewGateBound quadProcessorUnit
  dsimp only
  gcongr
  all_goals exact hE _

private theorem widthLift_le (F : def_pairing) {κ w ell b : ℕ} (hw : w ≤ 3 + b + b) (hTape : ell ≤ b)
    (source : Option SourceSide)
    (hD : F.descriptionLength κ ≤ b) (hE : ∀ side, F.elementLength side κ ≤ b)
    (hScalar : F.scalarLength κ ≤ b) (hGate : F.gateBound κ ≤ b) :
    fairWidthCircuitSize F κ w ell source ≤ quadOrderLiftMajorant b := by
  have hIn := widthChallengeLength_le F source (w := 3) (by omega) hD hE
  have hOut := widthChallengeLength_le F source hw hD hE
  unfold fairWidthCircuitSize fairWidthEntryGates quadOrderLiftMajorant quadOrderTapeGateCost quadProcessorUnit
  dsimp only
  gcongr

private theorem projection_le (F : def_pairing) {κ b : ℕ}
    (hD : F.descriptionLength κ ≤ b) (hE : ∀ side, F.elementLength side κ ≤ b) :
    c_bilateral_projection F κ 3 ≤ quadOrderProjectMajorant b := by
  unfold c_bilateral_projection bilateralRowLength groupMatrixLength quadOrderProjectMajorant
  gcongr
  all_goals exact hE _

private theorem quadOrderReductionMajorant_mono {b a a' c c' : ℕ} (ha : a ≤ a') (hc : c ≤ c') :
    quadOrderReductionMajorant b a c ≤ quadOrderReductionMajorant b a' c' := by
  unfold quadOrderReductionMajorant quadOrderLocalMajorant
  dsimp only
  gcongr

/-- All three reductions fit the same explicit budget for given maximum dimensions. -/
theorem quadOrderReductions_le_majorant (F : def_pairing) {κ u v Q a c ell b : ℕ}
    (hU : u ≤ b) (hV : v ≤ b) (hQ : Q ≤ b) (hTape : ell ≤ b)
    (hD : F.descriptionLength κ ≤ b) (hE : ∀ side, F.elementLength side κ ≤ b)
    (hScalar : F.scalarLength κ ≤ b) (hGate : F.gateBound κ ≤ b) :
    let cap := quadOrderReductionMajorant b a c
    quadOrderResponseReductionSize F κ u v Q a c ell ≤ cap ∧
    quadOrderFirstReductionSize F κ u v Q a c ell ≤ cap ∧
    quadOrderSecondReductionSize F κ u v Q a c ell ≤ cap := by
  dsimp only
  have hCount : quadOrderTapeCount u v ≤ 12 * (1 + b + b) :=
    (quadOrderTapeCount_le u v).trans (by gcongr)
  have hR := (le_max_left (Fintype.card (QuadResponseTape u v)) _).trans hCount
  have hF : Fintype.card (QuadFirstTape u v) ≤ 12 * (1 + b + b) :=
    (Nat.le_add_right _ (3 * u)).trans ((le_max_left ..).trans ((le_max_right ..).trans hCount))
  have hS : Fintype.card (QuadSecondTape u v) ≤ 12 * (1 + b + b) :=
    (Nat.le_add_right _ (3 * v)).trans ((le_max_right ..).trans ((le_max_right ..).trans hCount))
  have h3 : 3 ≤ 3 + b + b := by omega
  have hUW : u ≤ 3 + b + b := by omega
  have hVW : v ≤ 3 + b + b := by omega
  have hP := projection_le F hD hE
  have hLift₁ := widthLift_le F hUW hTape none hD hE hScalar hGate
  have hLift₂ := widthLift_le F hVW hTape (some .two) hD hE hScalar hGate
  exact ⟨Nat.add_le_add
      (quadOrderLocalCircuitSize_le F (some .one) h3 hU hV hQ hTape hR hD hE hScalar hGate)
      (hP.trans (Nat.le_add_left _ _)),
    Nat.add_le_add (quadOrderLocalCircuitSize_le F none hUW hU hV hQ hTape hF hD hE hScalar hGate)
      (Nat.add_le_add hLift₁ hP),
    Nat.add_le_add (quadOrderLocalCircuitSize_le F (some .two) hVW hU hV hQ hTape hS hD hE hScalar hGate)
      (Nat.add_le_add hLift₂ hP)⟩

/-- A polynomial fixed by the configuration and the auxiliary budgets suffices for every level. -/
theorem exists_quadOrderReductionReserve (C : Configuration) (valid : C.Valid)
    (auxWidth auxCap : Polynomial ℕ) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I → ∀ {o : ℕ} (S : SetupPlan C I o),
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk → S.plan.InstructionsCorrect →
      ∀ (t : Fin C.levels) (a c : ℕ),
      let Y := I.innerY C.generator C.compression C.constants
      a ≤ auxWidth.eval Y → c ≤ auxCap.eval Y →
      let cap := reserve.eval Y
      let u := S.plan.firstWidth t
      let v := S.plan.secondWidth t
      let Q := S.plan.columns t
      let F := C.pairing
      let κ := C.groupIndex I
      let ell := C.scalarTapeWidth I
      quadOrderResponseReductionSize F κ u v Q a c ell ≤ cap ∧
        quadOrderFirstReductionSize F κ u v Q a c ell ≤ cap ∧
        quadOrderSecondReductionSize F κ u v Q a c ell ≤ cap := by
  obtain ⟨p, hp⟩ := exists_suffixGateDimensions C valid (fun _ => 0) 0 (fun _ _ => Nat.zero_le _)
  refine ⟨quadOrderReductionMajorant p auxWidth auxCap, fun I shape o S hplan hc t a c => ?_⟩
  dsimp only
  intro ha hc'
  let Y := I.innerY C.generator C.compression C.constants
  let b := p.eval Y
  have h := hp I shape S hplan hc
  obtain ⟨hR, hF, hS⟩ := quadOrderReductions_le_majorant C.pairing (h.first t) (h.second t) (h.columns t)
    h.tape h.description h.element h.scalar h.gate (a := a) (c := c)
  have eval : (quadOrderReductionMajorant p auxWidth auxCap).eval Y =
      quadOrderReductionMajorant b (auxWidth.eval Y) (auxCap.eval Y) := by
    simp only [quadOrderReductionMajorant, quadOrderLocalMajorant, quadOrderLiftMajorant,
      quadOrderProjectMajorant, quadBilateralWidthBound, b, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one]
  rw [eval]
  have hcap := quadOrderReductionMajorant_mono (b := b) ha hc'
  exact ⟨hR.trans hcap, hF.trans hcap, hS.trans hcap⟩

end Obfuscation.FE1

end
