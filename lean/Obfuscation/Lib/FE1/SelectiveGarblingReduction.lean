module

public import Obfuscation.Lib.FE1.GarblingSimComparison
public import Obfuscation.Lib.FE1.SelectiveTestAssembly
public import Obfuscation.Lib.FE1.OrderTerminalCircuit
import Obfuscation.Lib.FE1.OrderSuffixDrawBound
public import Obfuscation.Lib.FE1.SimulationSizeBound
import Obfuscation.Lib.FE1.SelectiveFieldCharges
import Mathlib.Tactic.Ring

/-!
Checks the exponent-garbling comparison on the complete native view. The
one-share circuit and the remaining-level circuits use independent fixed
tapes, and the size and statistical estimates hold uniformly over their
advice.
Outside Lean: cslib-frontier's product-law support identity and Mathlib's
PMF bind and map laws, natural-number casts and ring arithmetic.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Routing Sharing Theorem Cslib.Probability
open scoped NNReal Cslib.Probability.PMF

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o n t reserve : ℕ} (S : SetupPlan C I o)

private theorem terminalLivePlan_eq_withRootGroup (groups : C.LevelDescriptions I)
    (d : C.pairing.Desc (C.groupIndex I)) :
    (S.suffixWithGroups groups).terminalLivePlan d = S.withRootGroup groups d := by
  have eq : (S.suffixWithGroups groups).terminalDescriptions d = (S.withRootGroup groups d).groups := by
    funext j
    have h : j = S.rootLevel ↔ j.val = 0 := by
      exact ⟨fun hj => congrArg Fin.val hj, fun hj => Fin.ext (show j.val = S.rootLevel.val from hj)⟩
    simp only [terminalDescriptions, suffixWithGroups, withRootGroup, h]
  cases S
  simp only [suffixWithGroups, withRootGroup] at eq ⊢
  rw [eq]

private theorem terminalFromPowers_cast {T U : SetupPlan C I o}
    (h : T = U) {d : C.pairing.Desc (C.groupIndex I)}
    (ht : T.groups T.rootLevel = d) (hu : U.groups U.rootLevel = d)
    (p : RootPowerView C I d) :
    T.orderTerminalFromPowers (n := n) (cast (congrArg (RootPowerView C I) ht.symm) p) =
      U.orderTerminalFromPowers (cast (congrArg (RootPowerView C I) hu.symm) p) := by
  subst U
  rfl

private theorem terminalFromInput_eq_switchedRootReadout (groups : C.LevelDescriptions I)
    (d : C.pairing.Desc (C.groupIndex I))
    (sim : SimulationView C.pairing (C.groupIndex I) d (C.gridLog I) (C.scalarTapeWidth I)
      (C.groupW I) (C.sharingIndex I) (C.formulaBound I)) :
    (S.suffixWithGroups groups).orderTerminalFromInput (n := n) ⟨d, RootPowerView.fromSharing sim⟩ =
      S.switchedRootReadout groups d sim := by
  unfold orderTerminalFromInput switchedRootReadout
  exact terminalFromPowers_cast (S.terminalLivePlan_eq_withRootGroup groups d)
    ((S.suffixWithGroups groups).terminalDescriptions_root d) rfl (RootPowerView.fromSharing sim)

/-- On one side of the garbling step, the width-lift and disclosure draws and the complete
terminal continuation fit the single field-operation count. -/
private theorem garblingDraws_le_fieldOperationBound
    (counts : SecurityCounts) (sameWidth : counts.matrixWidth = C.matrixSide I)
    (hChoice : S.plan.toFECounts ∈ counts.choices) :
    S.orderTerminalDraws + garblingDrawCount (C.gridLog I) (C.scalarTapeWidth I) +
      3 * wB (C.scalarTapeWidth I) ≤ counts.fieldOperationBound := by
  have terminal := S.orderTerminalDraws_le_fieldOperations counts
  have disclose : garblingDrawCount (C.gridLog I) (C.scalarTapeWidth I) ≤ counts.fieldOperations S.plan.toFECounts := by
    let A := AM (C.gridLog I) (C.scalarTapeWidth I)
    let M := C.matrixSide I
    have h : A ≤ 1 + S.plan.toFECounts.padWidth + S.plan.toFECounts.aggregateColumns + counts.tracks := by
      change A ≤ 1 + S.plan.toFECounts.padWidth + A + counts.tracks
      omega
    calc
      _ = A * M ^ 2 := by change M * M * A = _; ring
      _ ≤ (1 + S.plan.toFECounts.padWidth + S.plan.toFECounts.aggregateColumns + counts.tracks) * M ^ 2 :=
        Nat.mul_le_mul_right _ h
      _ ≤ _ := by
        unfold SecurityCounts.fieldOperations
        rw [sameWidth]
        exact Nat.le_add_left _ _
  have pad : wB (C.scalarTapeWidth I) ≤ counts.fieldOperations S.plan.toFECounts := by
    let M := C.matrixSide I
    have hM : 1 ≤ M ^ 2 := Nat.pow_pos (Nat.two_pow_pos _)
    have h : wB (C.scalarTapeWidth I) ≤ 1 + S.plan.toFECounts.padWidth +
        S.plan.toFECounts.aggregateColumns + counts.tracks := by
      change wB (C.scalarTapeWidth I) ≤ 1 + wB (C.scalarTapeWidth I) +
        S.plan.toFECounts.aggregateColumns + counts.tracks
      omega
    calc
      _ ≤ wB (C.scalarTapeWidth I) * M ^ 2 := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (wB (C.scalarTapeWidth I)) hM
      _ ≤ (1 + S.plan.toFECounts.padWidth + S.plan.toFECounts.aggregateColumns + counts.tracks) * M ^ 2 :=
        Nat.mul_le_mul_right _ h
      _ ≤ _ := by
        unfold SecurityCounts.fieldOperations
        rw [sameWidth]
        exact Nat.le_add_left _ _
  exact (show _ ≤ 13 * counts.fieldOperations S.plan.toFECounts by omega).trans
    (counts.scaledFieldOperations_le_fieldOperationBound _ hChoice (by decide))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- Use the circuit for the terminal continuation after the simulated disclosure. -/
theorem garblingComparisonBounds_of_reserve (valid : C.Valid) (shape : C.ValidInstance I)
    (hChoice : S.plan.toFECounts ∈ (C.securityCounts I (C.levels_pos valid)).choices)
    (x₀ x₁ : def_bits I.messageWidth) (u : Fin (C.shares I)) (D : def_circuit n 1) (hD : def_test t D)
    (eps : ℝ≥0)
    (enough : garblingPrefixCost C.pairing (C.groupIndex I) (C.gridLog I) (C.scalarTapeWidth I)
      (C.groupW I) (C.sharingIndex I) (C.formulaBound I) (C.extendedWidth I) +
      S.orderTerminalCircuitSize n ≤ reserve)
    (secure : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve) eps) :
    S.GarblingComparisonBounds u x₀ x₁ D
      (eps + 2 * ((C.securityCounts I (C.levels_pos valid)).fieldOperationBound : ℝ≥0) *
        SecurityCounts.fieldErrorUnit (C.groupW I)) := by
  intro b groups supported outside step
  dsimp only
  let plan := S.suffixWithGroups groups
  let x := if b then x₁ else x₀
  let F := C.pairing
  let κ := C.groupIndex I
  let _ : Finite (F.Desc κ) := Finite.of_injective (F.encodeDesc κ) (F.format κ).encodeDesc_injective
  let q := C.gridLog I
  let ellP := C.scalarTapeWidth I
  let W := C.groupW I
  let h := C.sharingIndex I
  let S₀ := C.formulaBound I
  let counts := C.securityCounts I (C.levels_pos valid)
  let δ := SecurityCounts.fieldErrorUnit W
  let err := (S.orderTerminalDraws : ℝ≥0) * δ
  let perSide := err + (garblingDrawCount q ellP : ℝ≥0) * δ + ((3 * wB ellP : ℕ) : ℝ≥0) * δ
  let readout (d : F.Desc κ) (powers : RootPowerView C I d) : BitLaw n :=
    plan.orderTerminalFromInput ⟨d, powers⟩
  have approx (d : F.Desc κ) (hd : d ∈ (F.setup κ).support) (powers : RootPowerView C I d) :
      dist (readout d powers) (plan.orderTerminalCircuitLaw.map
        (fun P => evalCircuit P (encodeRootPowerInput powers))) ≤ (err : ℝ) := by
    have hGood (i : Fin C.levels) : plan.terminalDescriptions d i ∈ (F.setup κ).support := by
      have hg : groups i ∈ (F.setup κ).support := (PMF.mem_support_pi_iff _ groups).mp supported i
      unfold terminalDescriptions
      split
      · exact hd
      · exact hg
    rw [dist_comm]
    change dist (plan.orderBoundedTerminalFromInput ⟨d, powers⟩) (plan.orderTerminalFromInput ⟨d, powers⟩) ≤ _
    have hDraws : plan.orderTerminalDraws = S.orderTerminalDraws := rfl
    simpa only [err, hDraws, NNReal.coe_mul, NNReal.coe_natCast] using
      (plan.orderTerminalCircuitLaw_dist (n := n) valid shape ⟨d, powers⟩ hGood)
  have hCap : plan.orderTerminalCircuitSize n = S.orderTerminalCircuitSize n := rfl
  have hEnough : garblingDisclosureCircuitSize F κ q ellP +
      (garblingSimRootSize F κ q ellP W h S₀ (C.extendedWidth I) + plan.orderTerminalCircuitSize n) +
      (fairWidthCircuitSize F κ (wB ellP) ellP (some .two) + c_bilateral_projection F κ 3) ≤ reserve := by
    rw [hCap]
    simpa only [garblingPrefixCost, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using enough
  have hGap := garblingChallengeSimRoot_indist valid shape S.sharing u outside S.layout x step readout
    plan.orderTerminalCircuitLaw (plan.orderTerminalCircuitSize n) plan.orderTerminalCircuitLaw_size
    err eps approx hEnough secure
  let simulation (view : GarblingView F κ q ellP) :=
    (simLaw F κ view.1 S.sharing u outside view.2).bind (fun sim =>
      readout view.1 (RootColumnPowers.ofEmitted sim.disclosure.matrixPower sim.emitted sim.maskPowers))
  have part : simulation = S.switchedGarblingReadout (n := n) groups u outside := by
    funext view
    unfold simulation switchedGarblingReadout
    apply congrArg (PMF.bind _)
    funext sim
    exact S.terminalFromInput_eq_switchedRootReadout groups view.1 sim
  have drawCount := S.garblingDraws_le_fieldOperationBound counts
    (I.routingWidth_eq _ _ _).symm hChoice
  have hCharge : perSide ≤ (counts.fieldOperationBound : ℝ≥0) * δ := by
    unfold perSide err
    rw [← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact mul_le_mul_left (by exact_mod_cast drawCount) δ
  have hSec : def_adv D ((garblingChallengeLaw F κ ellP S.layout x step true).bind simulation)
      ((garblingChallengeLaw F κ ellP S.layout x step false).bind simulation) ≤
      eps + quadWidthSlack F κ + (perSide + perSide) := hGap D hD
  rw [part] at hSec
  refine hSec.trans ?_
  calc
    _ ≤ eps + δ + ((counts.fieldOperationBound : ℝ≥0) * δ +
        (counts.fieldOperationBound : ℝ≥0) * δ) :=
      add_le_add (add_le_add le_rfl (C.quadWidthSlack_le_fieldErrorUnit I valid shape))
        (add_le_add hCharge hCharge)
    _ = _ := by change _ = eps + 2 * (counts.fieldOperationBound : ℝ≥0) * δ + δ; ring

end SetupPlan

end Obfuscation.FE1

end
