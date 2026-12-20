module

public import Obfuscation.Lib.FE1.FairWidthCircuit
public import Obfuscation.Lib.FE1.SelectiveComparison
import Obfuscation.Lib.FE1.SelectiveFieldCharges
import Obfuscation.Lib.FE1.GarblingMatrix
import Obfuscation.Proofs.lem_bilateral_width
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `PMF.pi_map`, `PMF.pi_uniformOfFintype`,
`PMF.uniformOfFintype_map_equiv`, `PMF.dist_bind_le`, and
`Game.advantage_triangle`, and Mathlib's PMF bind and map laws.
Checks the fair-tape width-lift comparison with an independent charge for its
bounded multiplier matrix at both endpoints and the existing rank loss.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Cslib.Crypto
open scoped NNReal Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {w n t cap reserve : ℕ}

private theorem widthChallengeLaw_eq (F : def_pairing) (κ w : ℕ) (source : Option SourceSide) (b : Bool) :
    widthChallengeLaw F κ w source b = (quadMddh F κ w b).map (encodeOrderWidthChallenge source) := by
  cases source <;> rfl

private theorem fairWidthSupport {F : def_pairing} {κ : ℕ} {b : Bool}
    {X : MDDHChallenge F κ 2 3 1} (hX : X ∈ (quadMddh F κ 3 b).support) : X.desc ∈ (F.setup κ).support := by
  obtain ⟨d, hd, hX⟩ := (PMF.mem_support_bind_iff _ _ _).mp hX
  obtain ⟨A, _, hA⟩ := (PMF.mem_support_bind_iff _ _ _).mp hX
  obtain ⟨y, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
  exact he ▸ hd

private theorem fairWidthDraws_law (F : def_pairing) (κ w ell : ℕ) (d : F.Desc κ) :
    (PMF.uniformOfFintype (FairWidthTape w ell)).map
      (fun tape (i : Fin w × Fin 3) => modPDraw (p := F.order κ d) (tape i)) =
      PMF.pi fun _ : Fin w × Fin 3 => modPDrawLaw ell (F.order κ d) := by
  rw [← PMF.pi_uniformOfFintype]
  exact (PMF.pi_map (fun _ : Fin w × Fin 3 => PMF.uniformOfFintype (def_bits ell))
    (fun _ tape => modPDraw (p := F.order κ d) tape)).symm

set_option maxHeartbeats 1000000 in
private theorem fairWidthTransport_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (source : Option SourceSide) (b : Bool) :
    let F := C.pairing
    let κ := C.groupIndex I
    dist ((widthTransportLaw F κ w b).map (encodeOrderWidthChallenge source))
      ((PMF.uniformOfFintype (FairWidthTape w (C.scalarTapeWidth I))).bind fun tape =>
        (quadMddh F κ 3 b).map fun X =>
          encodeOrderWidthChallenge source (widthTransport X (fairWidthMatrix F κ X.desc tape))) ≤
      ((3 * w : ℕ) : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  intro F κ
  rw [widthTransportLaw_eq_coin_bind]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm (widthCoinLaw F κ w) (quadMddh F κ 3 b),
    PMF.bind_comm (PMF.uniformOfFintype (FairWidthTape w (C.scalarTapeWidth I))) (quadMddh F κ 3 b)]
  apply bind_dist_le_const
  intro X hX
  let e : ((Fin w × Fin 3) → F.Scalar κ X.desc) ≃ Matrix (Fin w) (Fin 3) (F.Scalar κ X.desc) :=
    Equiv.curry (Fin w) (Fin 3) (F.Scalar κ X.desc)
  let readout (R : (Fin w × Fin 3) → F.Scalar κ X.desc) : BitLaw (widthChallengeLength F κ w source) :=
    PMF.pure (encodeOrderWidthChallenge source (widthTransport X (e R)))
  let readMatrix (R : Matrix (Fin w) (Fin 3) (F.Scalar κ X.desc)) :=
    PMF.pure (encodeOrderWidthChallenge source (widthTransport X R))
  change dist ((widthCoinLaw F κ w).bind (readMatrix ∘ widthCoinMatrix F κ w X.desc)) _ ≤ _
  rw [← PMF.bind_map, widthCoinLaw_map, ← PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  change dist ((PMF.uniformOfFintype ((Fin w × Fin 3) → F.Scalar κ X.desc)).bind readout)
    ((PMF.uniformOfFintype (FairWidthTape w (C.scalarTapeWidth I))).bind
      (readout ∘ (fun tape i => modPDraw (tape i)))) ≤ _
  rw [← PMF.bind_map, fairWidthDraws_law, dist_comm]
  refine (PMF.dist_bind_le _ _ readout).trans ?_
  have h := C.boundedFieldDraws_dist I valid shape (fun _ : Fin w × Fin 3 => X.desc)
    (fun _ => fairWidthSupport hX)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm 3 w] using h

private theorem quadWidthSlack_double (F : def_pairing) (κ : ℕ) :
    quadWidthSlack F κ = quadSingularSlack F κ + quadSingularSlack F κ := by
  unfold quadWidthSlack quadSingularSlack
  rw [← add_div]
  norm_num

set_option maxHeartbeats 1000000 in
/-- Lift the rank-two comparison using a bounded mod-p draw for every width matrix entry. -/
theorem Configuration.widthChallengeLaw_fair_indist (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I) (source : Option SourceSide) (eps : ℝ≥0)
    (secure : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1
      (t + (fairWidthCircuitSize C.pairing (C.groupIndex I) w (C.scalarTapeWidth I) source +
        c_bilateral_projection C.pairing (C.groupIndex I) 3)) eps) :
    let draw := ((3 * w : ℕ) : ℝ≥0) * SecurityCounts.fieldErrorUnit (C.groupW I)
    def_indist t (eps + quadWidthSlack C.pairing (C.groupIndex I) + (draw + draw))
      (widthChallengeLaw C.pairing (C.groupIndex I) w source true)
      (widthChallengeLaw C.pairing (C.groupIndex I) w source false) := by
  classical
  intro draw
  let F := C.pairing
  let κ := C.groupIndex I
  let ell := C.scalarTapeWidth I
  let size := fairWidthCircuitSize F κ w ell source
  let fair := PMF.uniformOfFintype (FairWidthTape w ell)
  choose A hA hEval using fun tape : FairWidthTape w ell => fairWidthCircuit_exists (F := F) (κ := κ) source tape
  let alg := fair.map A
  let exactLaw (b : Bool) := (widthTransportLaw F κ w b).map (encodeOrderWidthChallenge source)
  let bounded (b : Bool) := processMixture alg (fun _ => widthChallengeLaw F κ 3 source b) id
  have hSize : ∀ R ∈ alg.support, circuitSize R ≤ size := by
    intro R hR
    obtain ⟨tape, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hR
    exact hA tape
  have hLaw (b : Bool) : bounded b = fair.bind (fun tape =>
      (quadMddh F κ 3 b).map fun X => encodeOrderWidthChallenge source
        (widthTransport X (fairWidthMatrix F κ X.desc tape))) := by
    unfold bounded processMixture alg
    simp only [PMF.bind_map, Function.comp_def, id_eq, widthChallengeLaw_eq, PMF.map_comp, hEval]
  have hDraw (b : Bool) : dist (exactLaw b) (bounded b) ≤ draw := by
    rw [hLaw]
    exact fairWidthTransport_dist (w := w) valid shape source b
  have hSmall : def_indist (t + size) eps (widthChallengeLaw F κ 3 source true)
      (widthChallengeLaw F κ 3 source false) := by
    cases source with
    | none =>
      intro D hD
      exact secure D (hD.trans (by
        change t + fairWidthCircuitSize F κ w ell none ≤ t + (fairWidthCircuitSize F κ w ell none + _)
        omega))
    | some s =>
      apply asm_bilateral_row_project F κ 3 _ eps s
      have hRow := (lem_bilateral_width F κ 3 _ eps).1.mpr secure
      simpa only [Nat.add_assoc] using hRow
  have hMid := indist_of_dist_of_indist (hDraw true) (hDraw false) (processMixture_indist alg hSize hSmall)
  intro D hD
  let test (X : MDDHChallenge F κ 2 w 1) := evalCircuit D (encodeOrderWidthChallenge source X) 0
  have hRank (b : Bool) : def_adv D (exactLaw b) (widthChallengeLaw F κ w source b) ≤ quadSingularSlack F κ := by
    simpa only [exactLaw, widthChallengeLaw_eq, def_adv, testGame, PMF.map_comp, Function.comp_def, test] using
      widthTransportLaw_advantage F κ w b test
  have hLeft : def_adv D (widthChallengeLaw F κ w source true) (exactLaw true) ≤ quadSingularSlack F κ := by
    rw [def_adv, Game.advantage_comm]
    exact hRank true
  calc
    _ ≤ def_adv D (widthChallengeLaw F κ w source true) (exactLaw true) +
        (def_adv D (exactLaw true) (exactLaw false) +
          def_adv D (exactLaw false) (widthChallengeLaw F κ w source false)) :=
      (Game.advantage_triangle _ (testGame D (exactLaw true)) _).trans
        (add_le_add le_rfl (Game.advantage_triangle _ (testGame D (exactLaw false)) _))
    _ ≤ quadSingularSlack F κ + ((eps + (draw + draw)) + quadSingularSlack F κ) :=
      add_le_add hLeft (add_le_add (hMid D hD) (hRank false))
    _ = _ := by rw [quadWidthSlack_double]; ac_rfl

/-- Compose the fair width lift and its statistical charge with a bounded comparison processor. -/
theorem Configuration.widthComparison_indist_of_fair (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I) {eps left right : ℝ≥0} {source : Option SourceSide}
    {X Y : BitLaw n}
    (algorithms : PMF (def_circuit (widthChallengeLength C.pairing (C.groupIndex I) w source) n))
    (fits : ∀ A ∈ algorithms.support, circuitSize A ≤ cap)
    (hX : dist X (processMixture algorithms
      (fun _ => widthChallengeLaw C.pairing (C.groupIndex I) w source true) id) ≤ left)
    (hY : dist Y (processMixture algorithms
      (fun _ => widthChallengeLaw C.pairing (C.groupIndex I) w source false) id) ≤ right)
    (enough : cap + (fairWidthCircuitSize C.pairing (C.groupIndex I) w (C.scalarTapeWidth I) source +
      c_bilateral_projection C.pairing (C.groupIndex I) 3) ≤ reserve)
    (secure : Statements.asm_bilateral C.pairing (C.groupIndex I) 2 3 1 (t + reserve) eps) :
    let draw := ((3 * w : ℕ) : ℝ≥0) * SecurityCounts.fieldErrorUnit (C.groupW I)
    def_indist t (eps + quadWidthSlack C.pairing (C.groupIndex I) + (draw + draw) + (left + right)) X Y := by
  intro draw
  apply indist_of_dist_of_indist hX hY
  apply processMixture_indist algorithms fits
  apply C.widthChallengeLaw_fair_indist I valid shape source
  intro D hD
  exact secure D (hD.trans (by simpa only [Nat.add_assoc] using Nat.add_le_add_left enough t))

end Obfuscation.FE1

end
