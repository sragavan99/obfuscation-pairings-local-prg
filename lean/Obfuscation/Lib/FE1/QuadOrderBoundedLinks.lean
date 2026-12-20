module

public import Obfuscation.Lib.FE1.QuadOrderBoundedComparison
public import Obfuscation.Lib.FE1.FairWidthComparison
import Obfuscation.Proofs.lem_bilateral_width
import Obfuscation.Lib.TrackC.BilateralSerialization

/-!
Outside Lean: Mathlib's `NNReal.coe_mul`, `NNReal.coe_natCast` and ring laws.
Checks all three bounded quadratic link comparisons at the supplied common
reserve, with the local and width-matrix draws charged at each challenge endpoint. The width-three
link uses just source projection, so its comparison has no width-lift charge.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF NNReal

variable {C : Configuration} {I : Instance} {u v Q a c n t reserve : ℕ}
variable {Ω : Type} {eps : ℝ≥0}

def quadOrderResponseReductionSize (F : def_pairing) (κ u v Q a c b : ℕ) : ℕ :=
  quadOrderLocalCircuitSize F κ u v Q a 3 c b (Fintype.card (QuadResponseTape u v)) (some .one) +
    c_bilateral_projection F κ 3

theorem quadOrderResponse_indist (valid : C.Valid) (shape : C.ValidInstance I)
    (coins : PMF Ω) (aux : QuadAux C.pairing (C.groupIndex I) u v Q a c Ω)
    (processors : Ω → PMF (def_circuit (orderLocalResultWidth C.pairing (C.groupIndex I) u v Q a) n))
    (cap : ℕ) (fits : ∀ ω ∈ coins.support, ∀ P ∈ (processors ω).support, circuitSize P ≤ cap)
    (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hReserve : quadOrderResponseReductionSize C.pairing (C.groupIndex I) u v Q a c (C.scalarTapeWidth I) + cap ≤ reserve)
    (secure : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve) eps) :
    let δ := (Fintype.card (QuadResponseTape u v) : ℝ≥0) * SecurityCounts.fieldErrorUnit (C.groupW I)
    def_indist t (eps + (δ + δ))
      (quadOrderReadoutView coins aux processors .honest)
      (quadOrderReadoutView coins aux processors .uniformStack) := by
  intro δ
  obtain ⟨R, hR, distR⟩ := quadOrder_bounded_processors valid shape coins aux processors cap _
    fits (some .one) (fun b => if b then .honest else .uniformStack)
    (fun {d} => @quadOrderResponseOnTape C.pairing (C.groupIndex I) u v Q a d)
    (fun b _ out => quadOrderResponseOnTape_uniform out b)
    (fun ω tape => quadOrderResponse_circuit_exists aux ω tape hu hv)
  have hdist (b : Bool) := distR b
  simp only [← NNReal.coe_natCast, ← NNReal.coe_mul] at hdist
  apply indist_of_dist_of_indist (hdist true) (hdist false)
  apply processMixture_indist R hR
  have hrow := (lem_bilateral_width C.pairing (C.groupIndex I) 3 _ eps).1.mpr secure
  apply asm_bilateral_row_project _ _ _ _ _ .one
  intro D hD
  apply hrow D
  exact hD.trans (by
    have h := Nat.add_le_add_left hReserve t
    simpa only [quadOrderResponseReductionSize, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h)

def quadOrderFirstReductionSize (F : def_pairing) (κ u v Q a c b : ℕ) : ℕ :=
  quadOrderLocalCircuitSize F κ u v Q a u c b (Fintype.card (QuadFirstTape u v)) none +
    (fairWidthCircuitSize F κ u b none + c_bilateral_projection F κ 3)

theorem quadOrderFirst_indist (valid : C.Valid) (shape : C.ValidInstance I)
    (coins : PMF Ω) (aux : QuadAux C.pairing (C.groupIndex I) u v Q a c Ω)
    (processors : Ω → PMF (def_circuit (orderLocalResultWidth C.pairing (C.groupIndex I) u v Q a) n))
    (cap : ℕ) (fits : ∀ ω ∈ coins.support, ∀ P ∈ (processors ω).support, circuitSize P ≤ cap)
    (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hReserve : quadOrderFirstReductionSize C.pairing (C.groupIndex I) u v Q a c (C.scalarTapeWidth I) + cap ≤ reserve)
    (secure : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve) eps) :
    let δ := ((Fintype.card (QuadFirstTape u v) + 3 * u : ℕ) : ℝ≥0) * SecurityCounts.fieldErrorUnit (C.groupW I)
    def_indist t (eps + quadWidthSlack C.pairing (C.groupIndex I) + (δ + δ))
      (quadOrderReadoutView coins aux processors .abortSingular)
      (quadOrderReadoutView coins aux processors .uniformFirstRow) := by
  intro δ
  obtain ⟨R, hR, distR⟩ := quadOrder_bounded_processors valid shape coins aux processors cap _
    fits none (fun b => if b then .abortSingular else .uniformFirstRow)
    (fun {d} => @quadOrderFirstOnTape C.pairing (C.groupIndex I) u v Q a d)
    (fun b _ out => quadOrderFirstOnTape_uniform out b)
    (fun ω tape => quadOrderFirst_circuit_exists aux ω tape hu hv)
  have hdist (b : Bool) := distR b
  simp only [← NNReal.coe_natCast, ← NNReal.coe_mul] at hdist
  have h := C.widthComparison_indist_of_fair I valid shape R hR (hdist true) (hdist false)
    (by simpa only [quadOrderFirstReductionSize, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hReserve) secure
  intro D hD
  refine (h D hD).trans_eq ?_
  dsimp only [δ]
  push_cast
  ring

def quadOrderSecondReductionSize (F : def_pairing) (κ u v Q a c b : ℕ) : ℕ :=
  quadOrderLocalCircuitSize F κ u v Q a v c b (Fintype.card (QuadSecondTape u v)) (some .two) +
    (fairWidthCircuitSize F κ v b (some .two) + c_bilateral_projection F κ 3)

theorem quadOrderSecond_indist (valid : C.Valid) (shape : C.ValidInstance I)
    (coins : PMF Ω) (aux : QuadAux C.pairing (C.groupIndex I) u v Q a c Ω)
    (processors : Ω → PMF (def_circuit (orderLocalResultWidth C.pairing (C.groupIndex I) u v Q a) n))
    (cap : ℕ) (fits : ∀ ω ∈ coins.support, ∀ P ∈ (processors ω).support, circuitSize P ≤ cap)
    (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hReserve : quadOrderSecondReductionSize C.pairing (C.groupIndex I) u v Q a c (C.scalarTapeWidth I) + cap ≤ reserve)
    (secure : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve) eps) :
    let δ := ((Fintype.card (QuadSecondTape u v) + 3 * v : ℕ) : ℝ≥0) * SecurityCounts.fieldErrorUnit (C.groupW I)
    def_indist t (eps + quadWidthSlack C.pairing (C.groupIndex I) + (δ + δ))
      (quadOrderReadoutView coins aux processors .uniformFirstRow)
      (quadOrderReadoutView coins aux processors .uniformSecondRow) := by
  intro δ
  obtain ⟨R, hR, distR⟩ := quadOrder_bounded_processors valid shape coins aux processors cap _
    fits (some .two) (fun b => if b then .uniformFirstRow else .uniformSecondRow)
    (fun {d} => @quadOrderSecondOnTape C.pairing (C.groupIndex I) u v Q a d)
    (fun b _ out => quadOrderSecondOnTape_uniform out b)
    (fun ω tape => quadOrderSecond_circuit_exists aux ω tape hu hv)
  have hdist (b : Bool) := distR b
  simp only [← NNReal.coe_natCast, ← NNReal.coe_mul] at hdist
  have h := C.widthComparison_indist_of_fair I valid shape R hR (hdist true) (hdist false)
    (by simpa only [quadOrderSecondReductionSize, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hReserve) secure
  intro D hD
  refine (h D hD).trans_eq ?_
  dsimp only [δ]
  push_cast
  ring

end Obfuscation.FE1

end
