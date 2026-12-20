module

public import Obfuscation.Lib.FE1.SimulationRootCircuit
public import Obfuscation.Lib.FE1.GarblingBoundedComparison
public import Obfuscation.Lib.FE1.FairWidthComparison
import Obfuscation.Lib.FE1.GarblingMatrix

/-!
Outside Lean: cslib's `Circuit.eval_comp`, Mathlib's PMF support, map and bind
laws, and the total-variation triangle inequality.
Checks the garbling comparison with the exact fair-tape sharing simulation
and a size-bounded approximation to the terminal continuation.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Sharing Routing ExpGarbling Cslib.Probability Cslib.Probability.PMF
open scoped NNReal Cslib.Probability.PMF

variable {F : def_pairing} {κ q ellP W h S₀ XLen width : ℕ}

theorem garblingSimRootMixture_exists (data : SharingPublic q ellP W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q ellP W h S₀)) :
    ∃ A : PMF (def_circuit (garblingViewLength F κ q ellP) (rootPowerInputWidth F κ q ellP W h S₀)),
      (∀ P ∈ A.support, circuitSize P ≤ garblingSimRootSize F κ q ellP W h S₀ XLen) ∧
      ∀ view : GarblingView F κ q ellP,
        (A.map fun P => evalCircuit P (encodeGarblingView view)) =
          (simLaw F κ view.1 data u outside view.2).map fun sim =>
            encodeRootPowerInput (RootColumnPowers.ofEmitted sim.disclosure.matrixPower sim.emitted sim.maskPowers) := by
  let Tape := SimTapeCoordinate q ellP W h S₀ XLen → Bool
  let ordinal := simTapeOrdinal q ellP W h S₀ XLen
  choose P hP hEval using fun tape : Tape =>
    garblingSimRootCircuit_exists (F := F) (κ := κ) data u outside (tape ∘ ordinal.symm)
  refine ⟨(uniformOfFintype Tape).map P, ?_, fun view => ?_⟩
  · intro A hA
    obtain ⟨tape, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
    exact hP tape
  · simp only [PMF.map_comp, simLaw_eq_fairTape, Function.comp_def]
    apply congrArg (fun f => (uniformOfFintype Tape).map f)
    funext tape
    rw [hEval]
    have he : (tape ∘ ordinal.symm) ∘ simTapeOrdinal q ellP W h S₀ XLen = tape := by
      funext i
      exact congrArg tape (ordinal.symm_apply_apply i)
    simp only [he]

private theorem garblingDesc_support {n o : ℕ} (layout : Layout q n o) (x : def_bits n)
    (step : Fin (orderedPositions q).length) (b : Bool) {view : GarblingView F κ q ellP}
    (hv : view ∈ (garblingChallengeLaw F κ ellP layout x step b).support) :
    view.1 ∈ (F.setup κ).support := by
  obtain ⟨sample, hs, hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  obtain ⟨d, hd, hDraw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
  obtain ⟨_, _, hM⟩ := (PMF.mem_support_bind_iff _ _ _).mp hDraw
  obtain ⟨_, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hM
  exact hEq ▸ hd

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- Compose independently fixed circuits for the one-share simulation and the
terminal continuation, and charge each endpoint's bounded draws. -/
theorem garblingChallengeSimRoot_indist {C : Configuration} {I : Instance} {n o t reserve : ℕ}
    (valid : C.Valid) (shape : C.ValidInstance I)
    (data : SharingPublic q (C.scalarTapeWidth I) W h S₀ XLen) (u : Fin (h + 1))
    (outside : Fin h → ShareArray (M q) (outputTypeCount q (C.scalarTapeWidth I) W h S₀))
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length)
    (readout : (d : C.pairing.Desc (C.groupIndex I)) →
      RootColumnPowers C.pairing (C.groupIndex I) q (C.scalarTapeWidth I) W h S₀ d → BitLaw width)
    (B : PMF (def_circuit (rootPowerInputWidth C.pairing (C.groupIndex I) q (C.scalarTapeWidth I) W h S₀) width))
    (cap : ℕ) (hB : ∀ P ∈ B.support, circuitSize P ≤ cap)
    (error eps : ℝ≥0)
    (approx : ∀ d ∈ (C.pairing.setup (C.groupIndex I)).support, ∀ powers,
      dist (readout d powers) (B.map fun P => evalCircuit P (encodeRootPowerInput powers)) ≤ (error : ℝ))
    (enough : let F := C.pairing; let κ := C.groupIndex I; let ellP := C.scalarTapeWidth I
      garblingDisclosureCircuitSize F κ q ellP + (garblingSimRootSize F κ q ellP W h S₀ XLen + cap) +
        (fairWidthCircuitSize F κ (wB ellP) ellP (some .two) + c_bilateral_projection F κ 3) ≤ reserve)
    (secure : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve) eps) :
    let F := C.pairing
    let κ := C.groupIndex I
    let ellP := C.scalarTapeWidth I
    let dCost := (garblingDrawCount q ellP : ℝ≥0) * SecurityCounts.fieldErrorUnit (C.groupW I)
    let widthDraw := ((3 * wB ellP : ℕ) : ℝ≥0) * SecurityCounts.fieldErrorUnit (C.groupW I)
    let law := fun b => (garblingChallengeLaw F κ ellP layout x step b).bind fun view =>
      (simLaw F κ view.1 data u outside view.2).bind fun sim =>
        readout view.1 (RootColumnPowers.ofEmitted sim.disclosure.matrixPower sim.emitted sim.maskPowers)
    def_indist t (eps + quadWidthSlack F κ + ((error + dCost + widthDraw) + (error + dCost + widthDraw)))
      (law true) (law false) := by
  intro F κ ellP dCost widthDraw law
  obtain ⟨A, hA, hLaw⟩ := garblingSimRootMixture_exists (F := F) (κ := κ) data u outside
  let processors := A.bind fun P => B.map fun Q => Q.comp P
  have hProc : ∀ P ∈ processors.support, circuitSize P ≤ garblingSimRootSize F κ q ellP W h S₀ XLen + cap := by
    intro P hP
    obtain ⟨U, hU, hMap⟩ := (PMF.mem_support_bind_iff _ _ _).mp hP
    obtain ⟨V, hV, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hMap
    exact (circuitSize_comp_le V U).trans ((Nat.add_le_add (hB V hV) (hA U hU)).trans_eq (Nat.add_comm _ _))
  let short (view : GarblingView F κ q ellP) := processors.map fun P => evalCircuit P (encodeGarblingView view)
  have hShort (view : GarblingView F κ q ellP) : short view =
      (simLaw F κ view.1 data u outside view.2).bind fun sim =>
        B.map fun P => evalCircuit P (encodeRootPowerInput
          (RootColumnPowers.ofEmitted sim.disclosure.matrixPower sim.emitted sim.maskPowers)) := by
    let process (word : def_bits (rootPowerInputWidth F κ q ellP W h S₀)) :=
      B.map fun P => evalCircuit P word
    have hStep : short view = (A.map fun P => evalCircuit P (encodeGarblingView view)).bind process := by
      rw [PMF.bind_map]
      simp only [short, processors, PMF.map_bind, PMF.map_comp, Function.comp_def,
        Cslib.Circuits.Circuit.eval_comp, process]
      rfl
    rw [hStep, hLaw, PMF.bind_map]
    rfl
  obtain ⟨R, hR, hApprox⟩ := garblingChallenge_bounded_processors valid shape layout x step processors _ hProc
  have endpt (b : Bool) :
      dist (law b)
        (processMixture R (fun _ => widthChallengeLaw F κ (wB ellP) (some .two) b) id) ≤
          ((error + dCost : ℝ≥0) : ℝ) := by
    let L := garblingChallengeLaw F κ ellP layout x step b
    have hChange : dist (law b) (L.bind short) ≤ (error : ℝ) := by
      apply bind_dist_le_const
      intro view hView
      rw [hShort]
      apply bind_dist_le_const
      intro sim _
      exact approx view.1 (garblingDesc_support layout x step b hView) _
    have hDraw : dist (L.bind short)
        (processMixture R (fun _ => widthChallengeLaw F κ (wB ellP) (some .two) b) id) ≤ (dCost : ℝ) := by
      simpa only [L, short, dCost, NNReal.coe_mul, NNReal.coe_natCast] using hApprox b
    rw [NNReal.coe_add]
    exact (dist_triangle _ (L.bind short) _).trans (add_le_add hChange hDraw)
  have result := C.widthComparison_indist_of_fair I valid shape (w := wB ellP) (source := some .two)
    R hR (endpt true) (endpt false) enough secure
  simpa only [widthDraw, add_assoc, add_left_comm, add_comm] using result


end Obfuscation.FE1

end
