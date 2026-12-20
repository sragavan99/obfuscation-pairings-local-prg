module

public import Obfuscation.Lib.FE1.QuadOrderChallengeCircuits
public import Obfuscation.Lib.FE1.QuadOrderLocalLaws
public import Obfuscation.Lib.FE1.SelectiveComparison
import Obfuscation.Lib.FE1.SelectiveFieldCharges
import Obfuscation.Lib.FE1.GarblingMatrix
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product

/-!
Outside Lean: cslib-frontier's `PMF.pi_map`, `PMF.pi_uniformOfFintype`,
`PMF.bind_congr_on_support`, `PMF.dist_bind_le`, cslib's
`Circuit.eval_comp`, and Mathlib's PMF bind, map and support laws.
Checks common mixtures of size-bounded quadratic challenge reductions and the
statistical charge for replacing independent uniform field tape entries by
bounded mod-p draws at either endpoint.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF NNReal

variable {F : def_pairing} {κ w u v Q a c n : ℕ} {Ω : Type}
variable {C : Configuration} {I : Instance}

abbrev QuadOrderTapeMap (F : def_pairing) (κ w u v Q a : ℕ) (ι : Type) :=
  {d : F.Desc κ} → QuadAuxData (F.Scalar κ d) u v Q a →
    Matrix (Fin 2) (Fin w) (F.Scalar κ d) → (Fin w → F.Scalar κ d) →
    (ι → F.Scalar κ d) → Option (def_bits (quadViewLength F κ u v Q))

/-- A quadratic hybrid read out by a common continuation mixture with fixed advice. -/
def quadOrderReadoutView (coins : PMF Ω) (aux : QuadAux F κ u v Q a c Ω)
    (processors : Ω → PMF (def_circuit (orderLocalResultWidth F κ u v Q a) n))
    (phase : QuadOrderPhase) : BitLaw n :=
  (F.setup κ).bind fun d => coins.bind fun ω =>
    (quadOrderGivenGroup (aux.output d ω) phase).bind fun view =>
      (processors ω).map fun P => evalCircuit P (encodeOrderLocalResult d (aux.output d ω).data view)

private theorem supportedDesc {real : Bool} {X : MDDHChallenge F κ 2 w 1}
    (h : X ∈ (quadMddh F κ w real).support) : X.desc ∈ (F.setup κ).support := by
  obtain ⟨d, hd, hX⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨A, _, hA⟩ := (PMF.mem_support_bind_iff _ _ _).mp hX
  obtain ⟨y, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
  exact he ▸ hd

private theorem widthChallengeLaw_eq (side : Option SourceSide) (real : Bool) :
    widthChallengeLaw F κ w side real = (quadMddh F κ w real).map (encodeOrderWidthChallenge side) := by
  cases side <;> rfl

private theorem quadOrderDraws_law {ι : Type} [Fintype ι] [DecidableEq ι] {b p : ℕ} [NeZero p] :
    (PMF.uniformOfFintype (ι → def_bits b)).map (fun tape i => modPDraw (p := p) (tape i)) =
      PMF.pi fun _ : ι => modPDrawLaw b p := by
  rw [← PMF.pi_uniformOfFintype]
  exact (PMF.pi_map (fun _ : ι => PMF.uniformOfFintype (def_bits b))
    (fun _ tape => modPDraw (p := p) tape)).symm

private theorem quadOrderReadoutView_exactTape {ι : Type} [Fintype ι] [DecidableEq ι]
    (coins : PMF Ω) (aux : QuadAux F κ u v Q a c Ω)
    (processors : Ω → PMF (def_circuit (orderLocalResultWidth F κ u v Q a) n))
    (onTape : QuadOrderTapeMap F κ w u v Q a ι) (phase : QuadOrderPhase) (real : Bool)
    (law : ∀ (d : F.Desc κ) (out : QuadAuxData (F.Scalar κ d) u v Q a),
      ((quadRowSample (F.Scalar κ d) w real).bind fun pair =>
        (PMF.uniformOfFintype (ι → F.Scalar κ d)).map (onTape out pair.1 pair.2)) =
          quadOrderGivenGroup out phase) :
    quadOrderReadoutView coins aux processors phase =
      (quadMddh F κ w real).bind fun X => coins.bind fun ω =>
        (PMF.uniformOfFintype (ι → F.Scalar κ X.desc)).bind fun tape =>
          (processors ω).map fun P => evalCircuit P (encodeOrderLocalResult X.desc (aux.output X.desc ω).data
            (onTape (aux.output X.desc ω) X.matrix.transpose (fun j => X.response j 0) tape)) := by
  rw [quadBind_mddhRows F κ w real (fun d A row => coins.bind fun ω =>
    (PMF.uniformOfFintype (ι → F.Scalar κ d)).bind fun tape =>
      (processors ω).map fun P => evalCircuit P (encodeOrderLocalResult d (aux.output d ω).data
        (onTape (aux.output d ω) A row tape)))]
  unfold quadOrderReadoutView
  apply congrArg (F.setup κ).bind
  funext d
  rw [PMF.bind_comm]
  apply congrArg coins.bind
  funext ω
  rw [← law d (aux.output d ω), PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]

private theorem quadOrderBoundedTape_dist {ι : Type} [Fintype ι] [DecidableEq ι]
    (valid : C.Valid) (shape : C.ValidInstance I) (real : Bool)
    (readout : (X : MDDHChallenge C.pairing (C.groupIndex I) 2 w 1) →
      (ι → C.pairing.Scalar (C.groupIndex I) X.desc) → BitLaw n) :
    dist ((quadMddh C.pairing (C.groupIndex I) w real).bind fun X =>
      (PMF.uniformOfFintype (ι → C.pairing.Scalar (C.groupIndex I) X.desc)).bind (readout X))
      ((quadMddh C.pairing (C.groupIndex I) w real).bind fun X =>
        (PMF.uniformOfFintype (ι → def_bits (C.scalarTapeWidth I))).bind fun tape =>
          readout X (quadBoundedTape X tape)) ≤
      (Fintype.card ι : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  apply bind_dist_le_const
  intro X hX
  rw [show (fun tape : ι → def_bits (C.scalarTapeWidth I) => readout X (quadBoundedTape X tape)) =
    readout X ∘ (fun tape i => modPDraw (tape i)) from rfl,
    ← PMF.bind_map, quadOrderDraws_law, dist_comm]
  exact (PMF.dist_bind_le _ _ _).trans
    (C.boundedFieldDraws_dist I valid shape (fun _ : ι => X.desc) fun _ => supportedDesc hX)

set_option maxHeartbeats 1200000 in
/-- The bounded tape and the continuation are fixed jointly before either MDDH input. -/
theorem quadOrder_bounded_processors {ι : Type} [Fintype ι] [DecidableEq ι]
    (valid : C.Valid) (shape : C.ValidInstance I)
    (coins : PMF Ω) (aux : QuadAux C.pairing (C.groupIndex I) u v Q a c Ω)
    (processors : Ω → PMF (def_circuit (orderLocalResultWidth C.pairing (C.groupIndex I) u v Q a) n))
    (cap prepCap : ℕ)
    (fits : ∀ ω ∈ coins.support, ∀ P ∈ (processors ω).support, circuitSize P ≤ cap)
    (side : Option SourceSide) (phase : Bool → QuadOrderPhase)
    (onTape : QuadOrderTapeMap C.pairing (C.groupIndex I) w u v Q a ι)
    (law : ∀ (real : Bool) (d : C.pairing.Desc (C.groupIndex I))
      (out : QuadAuxData (C.pairing.Scalar (C.groupIndex I) d) u v Q a),
      ((quadRowSample (C.pairing.Scalar (C.groupIndex I) d) w real).bind fun pair =>
        (PMF.uniformOfFintype (ι → C.pairing.Scalar (C.groupIndex I) d)).map (onTape out pair.1 pair.2)) =
          quadOrderGivenGroup out (phase real))
    (build : ∀ (ω : Ω) (tape : ι → def_bits (C.scalarTapeWidth I)),
      ∃ R : def_circuit (widthChallengeLength C.pairing (C.groupIndex I) w side)
          (orderLocalResultWidth C.pairing (C.groupIndex I) u v Q a),
        circuitSize R ≤ prepCap ∧
        ∀ X : QuadSupportedChallenge C.pairing (C.groupIndex I) w,
          evalCircuit R (encodeOrderWidthChallenge side X.val) =
            encodeOrderLocalResult X.val.desc (aux.output X.val.desc ω).data
              (onTape (aux.output X.val.desc ω) X.val.matrix.transpose
                (fun j => X.val.response j 0) (quadBoundedTape X.val tape))) :
    ∃ reductions : PMF (def_circuit (widthChallengeLength C.pairing (C.groupIndex I) w side) n),
      (∀ R ∈ reductions.support, circuitSize R ≤ prepCap + cap) ∧
      ∀ real : Bool, dist (quadOrderReadoutView coins aux processors (phase real))
        (processMixture reductions (fun _ => widthChallengeLaw C.pairing (C.groupIndex I) w side real) id) ≤
          (Fintype.card ι : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  classical
  let Tape := ι → def_bits (C.scalarTapeWidth I)
  let fair := PMF.uniformOfFintype Tape
  choose R hR hEval using build
  let reductions := coins.bind fun ω => fair.bind fun tape => (processors ω).map fun P => P.comp (R ω tape)
  refine ⟨reductions, ?_, fun real => ?_⟩
  · intro T hT
    obtain ⟨ω, hω, hT⟩ := (PMF.mem_support_bind_iff _ _ _).mp hT
    obtain ⟨tape, _, hT⟩ := (PMF.mem_support_bind_iff _ _ _).mp hT
    obtain ⟨P, hP, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hT
    exact (circuitSize_comp_le P _).trans
      ((Nat.add_le_add (fits ω hω P hP) (hR ω tape)).trans_eq (Nat.add_comm _ _))
  let challenge := quadMddh C.pairing (C.groupIndex I) w real
  let readout (ω : Ω) (X : MDDHChallenge C.pairing (C.groupIndex I) 2 w 1)
      (tape : ι → C.pairing.Scalar (C.groupIndex I) X.desc) : BitLaw n :=
    (processors ω).map fun P => evalCircuit P (encodeOrderLocalResult X.desc (aux.output X.desc ω).data
      (onTape (aux.output X.desc ω) X.matrix.transpose (fun j => X.response j 0) tape))
  have hLaw : processMixture reductions
      (fun _ => widthChallengeLaw C.pairing (C.groupIndex I) w side real) id =
      challenge.bind (fun X => coins.bind fun ω => fair.bind fun tape =>
        readout ω X (quadBoundedTape X tape)) := by
    unfold processMixture
    simp only [reductions, PMF.bind_bind, Function.comp_def, id_eq, widthChallengeLaw_eq,
      ← PMF.bind_pure_comp, PMF.pure_bind, Cslib.Circuits.Circuit.eval_comp]
    change (coins.bind fun ω => fair.bind fun tape => (processors ω).bind fun P =>
      challenge.bind fun X => PMF.pure (evalCircuit P (evalCircuit (R ω tape) (encodeOrderWidthChallenge side X)))) = _
    rw [PMF.bind_comm challenge coins]
    apply congrArg coins.bind
    funext ω
    rw [PMF.bind_comm challenge fair]
    apply congrArg fair.bind
    funext tape
    rw [PMF.bind_comm (processors ω) challenge]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro X hX
    simp only [readout, ← PMF.bind_pure_comp, Function.comp_def]
    apply congrArg (processors ω).bind
    funext P
    exact congrArg (PMF.pure ∘ evalCircuit P) (hEval ω tape ⟨X, supportedDesc hX⟩)
  rw [hLaw, quadOrderReadoutView_exactTape coins aux processors onTape (phase real) real (law real)]
  change dist (challenge.bind fun X => coins.bind fun ω =>
    (PMF.uniformOfFintype (ι → C.pairing.Scalar (C.groupIndex I) X.desc)).bind (readout ω X)) _ ≤ _
  rw [PMF.bind_comm challenge coins, PMF.bind_comm challenge coins]
  exact bind_dist_le_const coins _ _ _ fun ω _ => quadOrderBoundedTape_dist valid shape real (readout ω)

end Obfuscation.FE1

end
