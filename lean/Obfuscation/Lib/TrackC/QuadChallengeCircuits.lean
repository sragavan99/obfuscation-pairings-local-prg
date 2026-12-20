module

public import Obfuscation.Lib.TrackC.QuadProcessor
public import Obfuscation.Lib.TrackC.QuadExactSampling
import Obfuscation.Lib.CircuitSize

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Circuits Cslib.Probability
open scoped NNReal

/-- The scalar MDDH challenge shared by the one-sided and bilateral quadratic substitutions. -/
abbrev quadMddh (P : def_pairing) (κ w : ℕ) (real : Bool) :=
  mddhSample P κ 2 w 1 (uniformMDDHBase P κ 2 w) real

/-- The auxiliary correctness premise is needed only on descriptions that occur. -/
abbrev QuadSupportedChallenge (P : def_pairing) (κ w : ℕ) :=
  {X : MDDHChallenge P κ 2 w 1 // X.desc ∈ (P.setup κ).support}

private theorem quadMddh_support (P : def_pairing) (κ w : ℕ) (real : Bool)
    {X : MDDHChallenge P κ 2 w 1} (h : X ∈ (quadMddh P κ w real).support) :
    X.desc ∈ (P.setup κ).support := by
  obtain ⟨d, hd, hX⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨A, _, hA⟩ := (PMF.mem_support_bind_iff _ _ _).mp hX
  obtain ⟨y, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
  exact he ▸ hd

/-- The raw challenge followed by the encoded auxiliary output. -/
def quadChallengeInput {P : def_pairing} {κ u v Q a c_aux w n : ℕ} {Ω : Type}
    (aux : QuadAux P κ u v Q a c_aux Ω) (ω : Ω)
    (encode : MDDHChallenge P κ 2 w 1 → def_bits n) (X : QuadSupportedChallenge P κ w) :
    def_bits (n + quadAuxLength P κ u v Q a) :=
  bitsAppend (encode X.val) (quadEncodeAuxData (aux.output X.val.desc ω))

/-- The local field-order draws can be factored off as one common, description-independent law. -/
def quadTapeLaw (b : ℕ) (ι : Type) [Fintype ι] : PMF (ι → Fin (2 ^ (2 * b))) :=
  PMF.pi fun _ => quadScalarCoinLaw b

/-- Comparison in which all the local scalar draws are made by one such common coin tape. -/
def quadFixedCoinLaw {P : def_pairing} {κ w o : ℕ} {Ω ι : Type} [Fintype ι] (coins : PMF Ω)
    (f : (X : MDDHChallenge P κ 2 w 1) → Ω → (ι → P.Scalar κ X.desc) → def_bits o)
    (real : Bool) : BitLaw o :=
  coins.bind fun ω =>
    (quadTapeLaw (P.scalarLength κ) ι).bind fun tape =>
      (quadMddh P κ w real).map fun X => f X ω
        (fun i => quadScalarFromCoin (P.order κ X.desc) (tape i))

theorem quadFixedCoinLaw_exact {P : def_pairing} {κ w o : ℕ} {Ω ι : Type} [Fintype ι]
    [DecidableEq ι] (coins : PMF Ω)
    (f : (X : MDDHChallenge P κ 2 w 1) → Ω → (ι → P.Scalar κ X.desc) → def_bits o)
    (real : Bool) :
    quadFixedCoinLaw coins f real = (quadMddh P κ w real).bind fun X => coins.bind fun ω =>
      (PMF.uniformOfFintype (ι → P.Scalar κ X.desc)).map (f X ω) := by
  simp only [quadFixedCoinLaw, ← PMF.bind_pure_comp, Function.comp_def]
  simp_rw [PMF.bind_comm (quadTapeLaw (P.scalarLength κ) ι) (quadMddh P κ w real),
    PMF.bind_comm coins (quadMddh P κ w real)]
  congr 1
  funext X
  congr 1
  funext ω
  change (quadTapeLaw (P.scalarLength κ) ι).bind ((fun r => PMF.pure (f X ω r)) ∘
    (fun tape i => quadScalarFromCoin (P.order κ X.desc) (tape i))) = _
  rw [← PMF.bind_map]
  simp only [quadTapeLaw]
  rw [quadScalarCoinLaw_uniform_array _ _ ((P.format κ).orderFits X.desc).le]

private theorem quadMap_congr_on {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  classical
  ext b
  simp only [PMF.map_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · have hzero : p x = 0 := by simpa only [PMF.mem_support_iff, not_ne_iff] using hx
    simp [hzero]

private theorem quad_compose_test_size {n d m o t c g : ℕ}
    (test : def_circuit o 1) (hD : def_test t test)
    (aux : def_circuit d m) (ha : circuitSize aux ≤ c)
    (wires : Fin d → Fin n) (post : def_circuit (n + m) o) (hp : post.size ≤ g) :
    def_test (t + c + (n + 3 * g))
      (test.comp (post.comp ((Circuit.wiring Boolean.signature id).append (aux.mapInputs wires)))) := by
  have hpost := circuitSize_le_of_gateCount post hp
  rw [circuitSize_eq_ports_add_gateCost] at hpost
  have haux := (circuitGateCost_le_circuitSize aux).trans ha
  unfold def_test at hD ⊢
  simp only [circuitSize_eq_ports_add_gateCost, circuitGateCost_comp, circuitGateCost_append,
    circuitGateCost_mapInputs, circuitGateCost_wiring, zero_add] at hD ⊢
  omega

set_option maxHeartbeats 1400000 in
/-- Fixing independent coins leaves one bounded circuit on the original challenge.  The
auxiliary circuit is evaluated once, with the final test connected by composition. -/
theorem quadComparison_of_postprocessors {P : def_pairing} {κ u v Q a c_aux n w o cap t : ℕ}
    {Ω ι : Type} [Fintype ι] (coins : PMF Ω) (aux : QuadAux P κ u v Q a c_aux Ω)
    (encode : MDDHChallenge P κ 2 w 1 → def_bits n)
    (wires : Fin (P.descriptionLength κ) → Fin n)
    (hdesc : ∀ X, (fun i => encode X (wires i)) = P.encodeDesc κ X.desc)
    (f : (X : MDDHChallenge P κ 2 w 1) → Ω → (ι → P.Scalar κ X.desc) → def_bits o)
    (hcap : n + 3 * (cap + 1) ≤ c_quad P κ u v Q)
    (hc : ∀ (ω : Ω) (tape : ι → Fin (2 ^ (2 * P.scalarLength κ))),
      QuadComputes (quadChallengeInput aux ω encode)
        (fun X => f X.val ω (fun i => quadScalarFromCoin (P.order κ X.val.desc) (tape i))) cap)
    {eps : ℝ≥0} (hassm : def_indist (t + c_aux + c_quad P κ u v Q) eps
      ((quadMddh P κ w true).map encode) ((quadMddh P κ w false).map encode)) :
    def_indist t eps (quadFixedCoinLaw coins f true) (quadFixedCoinLaw coins f false) := by
  intro D hD
  simp only [def_adv, testGame, quadFixedCoinLaw, PMF.map_bind]
  apply Cslib.Crypto.Game.advantage_bind_le_of_support
  intro ω _
  apply Cslib.Crypto.Game.advantage_bind_le_of_support
  intro tape _
  obtain ⟨post, hp, hpost⟩ := (hc ω tape).exists_circuit
  let pre := (Circuit.wiring Boolean.signature id).append ((aux.circuit ω).mapInputs wires)
  let test := D.comp (post.comp pre)
  have ht : def_test (t + c_aux + c_quad P κ u v Q) test :=
    (quad_compose_test_size D hD (aux.circuit ω) (aux.size_le ω) wires post hp).trans
      (Nat.add_le_add_left hcap _)
  have heq (real : Bool) :
      ((quadMddh P κ w real).map fun X => f X ω
        (fun i => quadScalarFromCoin (P.order κ X.desc) (tape i))).map (fun x => evalCircuit D x 0) =
      testGame test ((quadMddh P κ w real).map encode) := by
    simp only [testGame, PMF.map_comp, Function.comp_def]
    apply quadMap_congr_on
    intro X hx
    have hd := quadMddh_support P κ w real hx
    have hpre : evalCircuit pre (encode X) = quadChallengeInput aux ω encode ⟨X, hd⟩ := by
      simp only [pre, Circuit.eval_append, Circuit.eval_mapInputs, Circuit.eval_wiring,
        Function.comp_def, id_eq, hdesc]
      change bitsAppend (encode X) (evalCircuit (aux.circuit ω) (P.encodeDesc κ X.desc)) = _
      rw [aux.correct X.desc hd ω]
      rfl
    simp only [test, Circuit.eval_comp, hpre, hpost]
  rw [heq true, heq false]
  exact hassm test ht

end Obfuscation

end
