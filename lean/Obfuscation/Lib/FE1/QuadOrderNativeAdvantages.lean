module

public import Obfuscation.Lib.FE1.QuadOrderBudget
import Obfuscation.Lib.FE1.SelectiveFieldCharges
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's natural casts into nonnegative reals and ring laws.
Checks that the prefix, local tape, width-matrix and suffix replacements together use one
field-operation charge per endpoint of each native quadratic comparison.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open scoped NNReal Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {u v Q a c n t reserve : ℕ} {Ω : Type}

private theorem quadraticEndpointAdv_le {X Y X' Y' : BitLaw n} {base δ : ℝ≥0}
    {pre localDraws field : ℕ} (D : def_circuit n 1) (hD : def_test t D)
    (hX : dist X X' ≤ ((pre : ℝ≥0) * δ : ℝ≥0))
    (hY : dist Y Y' ≤ ((pre : ℝ≥0) * δ : ℝ≥0))
    (h : def_indist t (base + (localDraws : ℝ≥0) * δ + (localDraws : ℝ≥0) * δ) X' Y')
    (hDraw : pre + localDraws ≤ field) :
    def_adv D X Y ≤ base + 2 * (field : ℝ≥0) * δ := by
  have hField : (pre : ℝ≥0) + (localDraws : ℝ≥0) ≤ field := by exact_mod_cast hDraw
  calc
    _ ≤ _ := indist_of_dist_of_indist hX hY h D hD
    _ = base + 2 * ((pre : ℝ≥0) + (localDraws : ℝ≥0)) * δ := by ring
    _ ≤ _ := by gcongr

/-- Combine the native endpoint errors with both bounded-draw errors of each comparison. -/
theorem quadOrderNativeAdvantages (valid : C.Valid) (shape : C.ValidInstance I)
    (coins : PMF Ω) (aux : QuadAux C.pairing (C.groupIndex I) u v Q a c Ω)
    (processors : Ω → PMF (def_circuit (orderLocalResultWidth C.pairing (C.groupIndex I) u v Q a) n))
    (cap : ℕ) (fits : ∀ ω ∈ coins.support, ∀ P ∈ (processors ω).support, circuitSize P ≤ cap)
    (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hR : quadOrderResponseReductionSize C.pairing (C.groupIndex I) u v Q a c (C.scalarTapeWidth I) + cap ≤ reserve)
    (hF : quadOrderFirstReductionSize C.pairing (C.groupIndex I) u v Q a c (C.scalarTapeWidth I) + cap ≤ reserve)
    (hS : quadOrderSecondReductionSize C.pairing (C.groupIndex I) u v Q a c (C.scalarTapeWidth I) + cap ≤ reserve)
    (eps : ℝ≥0) (secure : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve) eps)
    (D : def_circuit n 1) (hD : def_test t D) (view : QuadOrderPhase → BitLaw n)
    (pre field : ℕ) (hDraw : pre + quadOrderTapeCount u v ≤ field)
    (hApprox : ∀ phase, dist (view phase) (quadOrderReadoutView coins aux processors phase) ≤
      ((pre : ℝ≥0) * SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ≥0)) :
    let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
    let error := eps + 2 * (field : ℝ≥0) * δ
    def_adv D (view .honest) (view .uniformStack) ≤ error ∧
      def_adv D (view .abortSingular) (view .uniformFirstRow) ≤ error + δ ∧
      def_adv D (view .uniformFirstRow) (view .uniformSecondRow) ≤ error + δ := by
  intro δ error
  have localResponse : pre + Fintype.card (QuadResponseTape u v) ≤ field :=
    (Nat.add_le_add_left (le_max_left ..) pre).trans hDraw
  have localFirst : pre + (Fintype.card (QuadFirstTape u v) + 3 * u) ≤ field :=
    (Nat.add_le_add_left ((le_max_left ..).trans (le_max_right ..)) pre).trans hDraw
  have localSecond : pre + (Fintype.card (QuadSecondTape u v) + 3 * v) ≤ field :=
    (Nat.add_le_add_left ((le_max_right ..).trans (le_max_right ..)) pre).trans hDraw
  have hRank := C.quadWidthSlack_le_fieldErrorUnit I valid shape
  have rankBound : (eps + quadWidthSlack C.pairing (C.groupIndex I)) +
      2 * (field : ℝ≥0) * δ ≤ error + δ := by
    dsimp only [error, δ]
    rw [add_right_comm eps (quadWidthSlack ..) _]
    gcongr
  refine ⟨?_, ?_, ?_⟩
  · have h := quadOrderResponse_indist valid shape coins aux processors cap fits hu hv hR secure
    exact quadraticEndpointAdv_le D hD (hApprox .honest) (hApprox .uniformStack)
      (by simpa only [add_assoc] using h) localResponse
  · have h := quadOrderFirst_indist valid shape coins aux processors cap fits hu hv hF secure
    exact (quadraticEndpointAdv_le D hD (hApprox .abortSingular) (hApprox .uniformFirstRow)
      (by simpa only [add_assoc] using h) localFirst).trans rankBound
  · have h := quadOrderSecond_indist valid shape coins aux processors cap fits hu hv hS secure
    exact (quadraticEndpointAdv_le D hD (hApprox .uniformFirstRow) (hApprox .uniformSecondRow)
      (by simpa only [add_assoc] using h) localSecond).trans rankBound

end Obfuscation.FE1

end
