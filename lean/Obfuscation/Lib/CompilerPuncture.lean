module

public import Obfuscation.Lib.CompilerPunctureCircuits
public import Obfuscation.Lib.CompilerExpansion
public import Obfuscation.Proofs.lem_post
public import Obfuscation.Proofs.lem_hybrid
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PMFSwap

@[expose] public noncomputable section

namespace Obfuscation

open scoped NNReal

namespace Compiler

open Cslib Cslib.Crypto Cslib.Circuits Cslib.Probability

private abbrev WiringCoins {k : ℕ} (G : def_gen k) (i : ℕ) :=
  Fin (i + 1) → def_bits G.sampleWiring.coins

private def sampleWirings {k i : ℕ} (G : def_gen k) (coins : WiringCoins G i) :
    Fin (i + 1) → def_bits G.wiringWidth :=
  fun j => G.sampleWiring.run Fin.elim0 (coins j)

private theorem sampleWirings_update {k i : ℕ} (G : def_gen k) (coins : WiringCoins G i)
    (j : Fin (i + 1)) (active : def_bits G.sampleWiring.coins) :
    sampleWirings G (Function.update coins j active) =
      Function.update (sampleWirings G coins) j (G.sampleWiring.run Fin.elim0 active) := by
  funext d
  by_cases h : d = j
  · subst d
    simp [sampleWirings]
  · simp [sampleWirings, Function.update_of_ne h]

private def withPunctureCoins {α : Type} {k i : ℕ} (G : def_gen k) (R : ℕ)
    (f : (Fin i → def_bits k) → def_bits R → WiringCoins G i → PMF α) : PMF α :=
  (PMF.uniformOfFintype (Fin i → def_bits k)).bind fun siblings =>
    (uniformBits R).bind fun tape =>
      (PMF.uniformOfFintype (WiringCoins G i)).bind fun coins => f siblings tape coins

private theorem withPunctureCoins_refreshWiring {α : Type} {k i : ℕ} (G : def_gen k) (R : ℕ)
    (j : Fin (i + 1)) (f : (Fin i → def_bits k) → def_bits R → WiringCoins G i → PMF α) :
    withPunctureCoins G R f =
      (uniformBits G.sampleWiring.coins).bind fun active =>
        withPunctureCoins G R (fun siblings tape coins => f siblings tape
          (Function.update coins j active)) := by
  unfold withPunctureCoins
  calc
    _ = (PMF.uniformOfFintype (Fin i → def_bits k)).bind fun siblings =>
          (uniformBits R).bind fun tape =>
          (uniformBits G.sampleWiring.coins).bind fun active =>
          (PMF.uniformOfFintype (WiringCoins G i)).bind fun coins =>
          f siblings tape (Function.update coins j active) := by
            congr 1
            funext siblings
            congr 1
            funext tape
            exact PMF.bind_uniformOfFintype_update j _
    _ = _ := by pmf_swap

private theorem withPunctureCoins_refreshSibling {α : Type} {k i : ℕ} (G : def_gen k) (R : ℕ)
    (j : Fin i) (f : (Fin i → def_bits k) → def_bits R → WiringCoins G i → PMF α) :
    withPunctureCoins G R f =
      (uniformBits k).bind fun sibling =>
        withPunctureCoins G R (fun siblings tape coins => f
          (Function.update siblings j sibling) tape coins) :=
  PMF.bind_uniformOfFintype_update j _

private def finishPunctureWord {k i R : ℕ} (G : def_gen k) (hole : def_bits i)
    (wirings : Fin (i + 1) → def_bits G.wiringWidth) (idealTape : Bool) (randomTape : def_bits R)
    (state : PunctureState k i) :
    def_bits (punctureKeyWidth k G.wiringWidth i + R) :=
  bitsAppend (punctureKeyWord hole state.2 wirings)
    (if idealTape then randomTape else expand G (wirings (Fin.last i)) R state.1)

private def pathHybridWord {k i R : ℕ} (G : def_gen k) (hole : def_bits i)
    (idealTape : Bool) (start : ℕ) (siblings : Fin i → def_bits k) (randomTape : def_bits R)
    (coins : WiringCoins G i) (seed : def_bits k) : def_bits (punctureKeyWidth k G.wiringWidth i + R) :=
  let wirings := sampleWirings G coins
  finishPunctureWord G hole wirings idealTape randomTape
    (puncturePath G hole wirings start (seed, siblings))

private def pathHybrid {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (R : ℕ) (idealTape : Bool) (start : ℕ) : BitLaw (punctureKeyWidth k G.wiringWidth i + R) :=
  withPunctureCoins G R fun siblings tape coins =>
    (uniformBits k).map (pathHybridWord G hole idealTape start siblings tape coins)

private def pathHop {k i : ℕ} (G : def_gen k) (hole : def_bits i) (R : ℕ)
    (idealTape : Bool) (j : Fin i) (law : BitLaw (G.wiringWidth + 2 * k)) :
    BitLaw (punctureKeyWidth k G.wiringWidth i + R) :=
  withPunctureCoins G R fun siblings tape coins =>
    law.map (punctureHopWord G hole j (sampleWirings G coins) siblings idealTape tape)

private theorem eval_punctureHopWord {k i R : ℕ} (G : def_gen k) (hole : def_bits i)
    (j : Fin i) (wirings : Fin (i + 1) → def_bits G.wiringWidth) (siblings : Fin i → def_bits k)
    (idealTape : Bool) (randomTape : def_bits R) (wiring : def_bits G.wiringWidth)
    (both : def_bits (2 * k)) :
    punctureHopWord G hole j wirings siblings idealTape randomTape (bitsAppend wiring both) =
      let updated := Function.update wirings j.castSucc wiring
      finishPunctureWord G hole updated idealTape randomTape
        (puncturePath G hole updated (j.val + 1) (punctureRoute hole j siblings both)) := by
  simp only [punctureHopWord, left_append, right_append, finishPunctureWord]
  have pathEq : puncturePath G hole (Function.update wirings j.castSucc wiring) (j.val + 1)
        (punctureRoute hole j siblings both) =
      puncturePath G hole wirings (j.val + 1) (punctureRoute hole j siblings both) := by
    apply puncturePath_congr_wirings
    intro q hq
    have neq : q.castSucc ≠ j.castSucc := by
      intro eq
      have hv := congrArg Fin.val eq
      simp only [Fin.val_castSucc] at hv
      omega
    exact Function.update_of_ne neq wiring wirings
  have lastEq : Function.update wirings j.castSucc wiring (Fin.last i) = wirings (Fin.last i) := by
    apply Function.update_of_ne
    intro eq
    have hv := congrArg Fin.val eq
    simp only [Fin.val_last, Fin.val_castSucc] at hv
    omega
  rw [pathEq, lastEq]

private theorem pathHybrid_realHop {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (R : ℕ) (idealTape : Bool) (j : Fin i) :
    pathHybrid G hole R idealTape j.val = pathHop G hole R idealTape j (GenReal G) := by
  unfold pathHybrid
  rw [withPunctureCoins_refreshWiring _ _ j.castSucc]
  simp only [pathHop, withPunctureCoins, GenReal, PMF.map_bind, PMF.map_comp, Function.comp_def]
  pmf_swap with active siblings tape coins seed
  simp only [pathHybridWord, sampleWirings_update, puncturePath_step,
    Function.update_self, eval_fixedStep, eval_punctureHopWord]

private theorem pathHop_idealLaw {k i R : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i)
    (siblings : Fin i → def_bits k) (tape : def_bits R) (coins : WiringCoins G i)
    (active : def_bits G.sampleWiring.coins) (idealTape : Bool) :
    (uniformBits (2 * k)).map
        (fun both => punctureHopWord G hole j (sampleWirings G coins) siblings idealTape tape
          (bitsAppend (G.sampleWiring.run Fin.elim0 active) both)) =
      (uniformBits k).bind fun next =>
        (uniformBits k).map fun sib =>
          pathHybridWord G hole idealTape (j.val + 1) (Function.update siblings j sib) tape
            (Function.update coins j.castSucc active) next := by
  let F : def_bits k × def_bits k → def_bits (punctureKeyWidth k G.wiringWidth i + R) :=
    fun p => pathHybridWord G hole idealTape (j.val + 1) (Function.update siblings j p.2) tape
      (Function.update coins j.castSucc active) p.1
  have hopEq :
      (fun both => punctureHopWord G hole j (sampleWirings G coins) siblings idealTape tape
        (bitsAppend (G.sampleWiring.run Fin.elim0 active) both)) =
      F ∘ (fun both => (child both (hole j), child both (!(hole j)))) := by
    funext both
    rw [eval_punctureHopWord]
    simp only [Function.comp_apply, F, pathHybridWord, sampleWirings_update, punctureRoute]
  rw [hopEq, ← PMF.map_comp, uniformBits_children]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, F]

private theorem pathHybrid_idealHop {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (R : ℕ) (idealTape : Bool) (j : Fin i) :
    pathHybrid G hole R idealTape (j.val + 1) = pathHop G hole R idealTape j (GenIdeal G) := by
  unfold pathHybrid
  rw [withPunctureCoins_refreshSibling _ _ j]
  conv_lhs =>
    enter [2, sib]
    rw [withPunctureCoins_refreshWiring _ _ j.castSucc]
  simp only [pathHop, withPunctureCoins, GenIdeal, PMF.map_bind, PMF.map_comp, Function.comp_def,
    pathHop_idealLaw]
  pmf_swap with siblings tape coins active
  simp only [PMF.map, Function.comp_def]
  exact PMF.bind_comm _ _ _

def punctureCharge {k : ℕ} (G : def_gen k) (i R : ℕ) : ℕ :=
  G.wiringWidth + 2 * k + 3 * (punctureKeyWidth k G.wiringWidth i + R) +
    (i + (2 ^ expandHeight k R - 1) + 1) * (circuitSize G.step + 2 * k + 2)

private theorem advantage_punctureCoin_bind {k i R : ℕ} (G : def_gen k)
    (ideal real :
      (Fin i → def_bits k) → def_bits R → WiringCoins G i → BitLaw (punctureKeyWidth k G.wiringWidth i + R))
    (D : def_circuit (punctureKeyWidth k G.wiringWidth i + R) 1)
    (eps : ℝ≥0) (h : ∀ siblings tape coins, def_adv D (real siblings tape coins)
      (ideal siblings tape coins) ≤ eps) :
    def_adv D (withPunctureCoins G R real) (withPunctureCoins G R ideal) ≤ eps := by
  simp only [def_adv, testGame, withPunctureCoins, PMF.map_bind]
  apply Game.advantage_bind_le_of_support
  intro siblings _
  apply Game.advantage_bind_le_of_support
  intro tape _
  apply Game.advantage_bind_le_of_support
  intro coins _
  exact h siblings tape coins

private theorem path_hop_adv {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (R t : ℕ) (eps : ℝ≥0) (idealTape : Bool) (j : Fin i)
    (secure : def_gen_secure G (t + punctureCharge G i R) eps) :
    def_indist t eps (pathHybrid G hole R idealTape j.val)
      (pathHybrid G hole R idealTape (j.val + 1)) := by
  rw [pathHybrid_realHop, pathHybrid_idealHop]
  intro D hD
  apply advantage_punctureCoin_bind
  intro siblings tape coins
  obtain ⟨P, evalP, costP⟩ :=
    exists_punctureHopWord_circuit G hole j (sampleWirings G coins) siblings idealTape tape
  have chargeP : circuitSize P ≤ punctureCharge G i R := by
    let nodes := 2 ^ expandHeight k R - 1
    let size := circuitSize G.step
    have hsz : (i + nodes) * size ≤ (i + nodes + 1) * size :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hinit : k + i * k + 1 ≤ (i + nodes + 1) * (2 * k + 2) := by
      calc
        _ ≤ (i + 1) * (k + 1) := by rw [Nat.add_mul i, Nat.one_mul, Nat.mul_add i]; omega
        _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
    change circuitGateCost P ≤ k + i * k + (i + nodes) * size +
      (punctureKeyWidth k G.wiringWidth i + R) + 1 at costP
    rw [circuitSize_eq_ports_add_gateCost, punctureCharge]
    change G.wiringWidth + 2 * k + 2 * (punctureKeyWidth k G.wiringWidth i + R) +
      circuitGateCost P ≤ G.wiringWidth + 2 * k + 3 * (punctureKeyWidth k G.wiringWidth i + R) +
        (i + nodes + 1) * (size + 2 * k + 2)
    rw [Nat.add_assoc size (2 * k) 2, Nat.mul_add (i + nodes + 1) size (2 * k + 2)]
    omega
  have h := lem_post P chargeP secure D hD
  rw [show evalCircuit P =
    punctureHopWord G hole j (sampleWirings G coins) siblings idealTape tape from funext evalP] at h
  exact h

private theorem path_chain_adv {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (R t : ℕ) (eps : ℝ≥0) (idealTape : Bool)
    (secure : def_gen_secure G (t + punctureCharge G i R) eps) :
    def_indist t ((i : ℝ≥0) * eps) (pathHybrid G hole R idealTape 0)
      (pathHybrid G hole R idealTape i) := by
  have h := lem_hybrid (fun j : Fin (i + 1) => pathHybrid G hole R idealTape j.val)
    (fun _ => eps) (fun j => path_hop_adv G hole R t eps idealTape j secure)
  simpa [nsmul_eq_mul] using h

private def expansionLaw {k : ℕ} (G : def_gen k) (R : ℕ) (idealTape : Bool) :
    BitLaw (G.wiringWidth + R) :=
  (uniformBits G.sampleWiring.coins).bind fun active =>
    let wire := G.sampleWiring.run Fin.elim0 active
    (if idealTape then uniformBits R else (uniformBits k).map (expand G wire R)).map (bitsAppend wire)

private def expansionHop {k i : ℕ} (G : def_gen k) (hole : def_bits i) (R : ℕ) (idealTape : Bool) :
    BitLaw (punctureKeyWidth k G.wiringWidth i + R) :=
  withPunctureCoins G R fun siblings _ coins =>
    (expansionLaw G R idealTape).map (punctureExpansionWord hole (sampleWirings G coins) siblings)

private theorem pathHybrid_end {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (R : ℕ) (idealTape : Bool) :
    pathHybrid G hole R idealTape i = expansionHop G hole R idealTape := by
  unfold pathHybrid
  rw [withPunctureCoins_refreshWiring _ _ (Fin.last i)]
  simp only [expansionHop, withPunctureCoins, expansionLaw, PMF.map,
    Function.comp_def, punctureExpansionWord, pathHybridWord, puncturePath_done, finishPunctureWord,
    sampleWirings_update, Function.update_self]
  cases idealTape with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
      left_append, right_append, PMF.bind_const]
    pmf_swap
  | true =>
    simp only [↓reduceIte, PMF.bind_const]
    pmf_swap
    simp only [PMF.pure_bind, left_append, right_append]

private theorem expansion_hop_adv {k i : ℕ} (G : def_gen k) (seedLength : 2 ≤ k)
    (hole : def_bits i) (R t : ℕ) (eps : ℝ≥0)
    (secure : def_gen_secure G (t + punctureCharge G i R) eps) :
    def_indist t (((2 ^ expandHeight k R - 1 : ℕ) : ℝ≥0) * eps)
      (pathHybrid G hole R false i) (pathHybrid G hole R true i) := by
  rw [pathHybrid_end, pathHybrid_end]
  intro D hD
  apply advantage_punctureCoin_bind
  intro siblings _ coins
  obtain ⟨P, evalP, costP⟩ :=
    exists_punctureExpansionWord_circuit (R := R) hole (sampleWirings G coins) siblings
  have hstep : circuitGateCost G.step + k ≤ circuitSize G.step := by
    rw [circuitSize_eq_ports_add_gateCost]
    omega
  let nodes := 2 ^ expandHeight k R - 1
  have hsz : nodes * (circuitGateCost G.step + k) ≤
      (i + nodes + 1) * (circuitSize G.step + 2 * k + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have chargeP : G.wiringWidth + 2 * k + 2 + circuitGateCost (D.comp P) +
      nodes * (circuitGateCost G.step + k) ≤ t + punctureCharge G i R := by
    unfold def_test at hD
    simp only [circuitSize_eq_ports_add_gateCost] at hD
    rw [circuitGateCost_comp, punctureCharge]
    change _ ≤ t + (G.wiringWidth + 2 * k + 3 * (punctureKeyWidth k G.wiringWidth i + R) +
      (i + nodes + 1) * (circuitSize G.step + 2 * k + 2))
    omega
  have tightened : def_gen_secure G (G.wiringWidth + 2 * k + 2 + circuitGateCost (D.comp P) +
      nodes * (circuitGateCost G.step + k)) eps :=
    fun A hA => secure A (hA.trans chargeP)
  have bound := compiler_public_wiring_expansion_adv G seedLength R eps (D.comp P) tightened
  have obs (law : BitLaw (G.wiringWidth + R)) :
      testGame (D.comp P) law =
        testGame D (law.map (punctureExpansionWord hole (sampleWirings G coins) siblings)) := by
    simp only [testGame, PMF.map_comp, Function.comp_def, Circuit.eval_comp]
    congr 1
    funext input
    exact congrArg (fun packed => evalCircuit D packed 0) (evalP input)
  change def_adv (D.comp P) (expansionLaw G R false) (expansionLaw G R true) ≤
    (nodes : ℝ≥0) * eps at bound
  simpa only [def_adv, obs] using bound

def puncturedTapeView {k i : ℕ} (G : def_gen k) (hole : def_bits i) (R : ℕ)
    (law : TapeKey k G.wiringWidth i → BitLaw R) :
    BitLaw (punctureKeyWidth k G.wiringWidth i + R) :=
  (uniformBits ((i + 1) * G.sampleWiring.coins)).bind fun coins =>
    let wirings := fun j : Fin (i + 1) => G.sampleWiring.run Fin.elim0 (BitString.block coins j)
    (uniformBits k).bind fun root =>
      let ordinary := TapeKey.regular root wirings
      let punctured := ordinary.puncture G hole rfl
      (law ordinary).map (bitsAppend punctured.encode)

private theorem wiring_coins_blocks {k i : ℕ} (G : def_gen k) :
    (uniformBits ((i + 1) * G.sampleWiring.coins)).map BitString.block =
      PMF.uniformOfFintype (WiringCoins G i) := by
  change (PMF.uniformOfFintype _).map
    (BitString.blocksEquiv (m := i + 1) (k := G.sampleWiring.coins) (α := Bool)) = _
  exact PMF.uniformOfFintype_map_equiv _

private theorem pathHybridWord_zero {k i R : ℕ} (G : def_gen k) (hole : def_bits i)
    (idealTape : Bool) (siblings : Fin i → def_bits k) (tape : def_bits R) (coins : WiringCoins G i)
    (seed : def_bits k) :
    pathHybridWord G hole idealTape 0 siblings tape coins seed =
      let ordinary := TapeKey.regular seed (sampleWirings G coins)
      bitsAppend (ordinary.puncture G hole rfl).encode
        (if idealTape then tape else evalCircuit (ordinary.circuit G R) hole) := by
  simp only [pathHybridWord, finishPunctureWord, punctureKeyWord,
    puncturePath_zero_key, puncturePath_zero_seed, eval_regularTape_circuit, eval_fixedStep]

private theorem pathHybrid_start {k i : ℕ} (G : def_gen k) (hole : def_bits i)
    (R : ℕ) (idealTape : Bool) :
    pathHybrid G hole R idealTape 0 = puncturedTapeView G hole R (fun ordinary =>
      if idealTape then uniformBits R else PMF.pure (evalCircuit (ordinary.circuit G R) hole)) := by
  have coinsRewritten :
      puncturedTapeView G hole R (fun ordinary =>
        if idealTape then uniformBits R else PMF.pure (evalCircuit (ordinary.circuit G R) hole)) =
      (PMF.uniformOfFintype (WiringCoins G i)).bind fun coins =>
        (uniformBits k).bind fun seed =>
          let ordinary := TapeKey.regular seed (sampleWirings G coins)
          (if idealTape then uniformBits R else PMF.pure (evalCircuit (ordinary.circuit G R) hole)).map
            (bitsAppend (ordinary.puncture G hole rfl).encode) := by
    rw [← wiring_coins_blocks]
    simp only [PMF.bind_map, Function.comp_def, puncturedTapeView]
    rfl
  rw [coinsRewritten]
  simp only [pathHybrid, withPunctureCoins, PMF.map, Function.comp_def, pathHybridWord_zero,
    PMF.bind_const]
  cases idealTape with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.bind_const]
  | true =>
    simp only [↓reduceIte]
    pmf_swap

end Compiler

open Compiler

/-- A path hybrid with ordinary tape output, one public-wiring expansion, then the reversed
path hybrid with independent tape output. The endpoint keys are encoded real punctured keys. -/
theorem compiler_public_wiring_puncture_bound {k i : ℕ} (G : def_gen k) (seedLength : 2 ≤ k)
    (hole : def_bits i) (R t : ℕ) (eps : ℝ≥0)
    (secure : def_gen_secure G (t + punctureCharge G i R) eps) :
    def_indist t (((2 * i + (2 ^ expandHeight k R - 1) : ℕ) : ℝ≥0) * eps)
      (puncturedTapeView G hole R (fun ordinary => PMF.pure (evalCircuit (ordinary.circuit G R) hole)))
      (puncturedTapeView G hole R (fun _ => uniformBits R)) := by
  have realStart := pathHybrid_start G hole R false
  have idealStart := pathHybrid_start G hole R true
  simp only [Bool.false_eq_true, ↓reduceIte] at realStart idealStart
  rw [← realStart, ← idealStart]
  intro D hD
  have h₁ := path_chain_adv G hole R t eps false secure D hD
  have h₂ := expansion_hop_adv G seedLength hole R t eps secure D hD
  have h₃ := path_chain_adv G hole R t eps true secure D hD
  let A := pathHybrid G hole R false 0
  let B := pathHybrid G hole R false i
  let C := pathHybrid G hole R true i
  let E := pathHybrid G hole R true 0
  have triangle (X Y Z : BitLaw (punctureKeyWidth k G.wiringWidth i + R)) :
      def_adv D X Z ≤ def_adv D X Y + def_adv D Y Z :=
    Cslib.Crypto.Game.advantage_triangle _ _ _
  have h₃' : def_adv D C E ≤ (i : ℝ≥0) * eps :=
    (Cslib.Crypto.Game.advantage_comm _ _).trans_le h₃
  calc
    def_adv D A E ≤ def_adv D A B + (def_adv D B C + def_adv D C E) :=
      (triangle A B E).trans (add_le_add le_rfl (triangle B C E))
    _ ≤ (i : ℝ≥0) * eps + (((2 ^ expandHeight k R - 1 : ℕ) : ℝ≥0) * eps + (i : ℝ≥0) * eps) :=
      add_le_add h₁ (add_le_add h₂ h₃')
    _ = _ := by push_cast; ring

end Obfuscation

end
