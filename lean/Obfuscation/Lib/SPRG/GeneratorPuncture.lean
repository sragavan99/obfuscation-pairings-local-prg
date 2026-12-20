module

public import Obfuscation.Lib.SPRG.GeneratorPathHybrid
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.CompilerProof.SizeCircuits
import Obfuscation.Proofs.lem_post
import CslibFrontier.Tactic.PMFSwap

/-!
Outside Lean: `CslibFrontier.Crypto.Game` (`Game.advantage_bind_le_of_support`,
`Game.advantage_triangle`, `Game.advantage_comm`), `CslibFrontier.Tactic.PMFSwap` (`pmf_swap`),
and Mathlib's PMF map and bind laws (`PMF.map_bind`, `PMF.map_comp`, `PMF.bind_map`, `PMF.bind_const`).
This file checks the two-sided punctured expansion of [GGM86, BW13, BGI14, KPTZ13]
in `rem:prg-from-hypothesis`. Both endpoint views retain the real punctured key.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Compiler Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Use the actual punctured key in both games. The ideal value is an independent word. -/
def sharedPuncturedView {k i : ℕ} (G : def_gen k) (hole : def_bits i) (R : ℕ) (real : Bool) :
    BitLaw ((G.wiringWidth + (i + i * k)) + R) :=
  (G.sampleWiring.law Fin.elim0).bind fun W =>
    (uniformBits k).bind fun root =>
      let step := Generator.fixedStep G W
      let key := bitsAppend W (encodePuncturedKey (treePuncture step root hole))
      if real then PMF.pure (bitsAppend key (treeExpand step (def_tree step root hole) R))
      else (uniformBits R).map (bitsAppend key)

private def uniformTailHybrid {k i : ℕ} (G : def_gen k) (hole : def_bits i) (R start : ℕ) :
    BitLaw ((G.wiringWidth + (i + i * k)) + R) :=
  (uniformBits R).bind fun word => sharedPathHybrid G hole (literal word) start

private theorem sharedPuncturedView_real_start {k i : ℕ} (G : def_gen k) (hk : 0 < k)
    (hole : def_bits i) (R : ℕ) :
    sharedPuncturedView G hole R true = sharedPathHybrid G hole (sharedExpansionCircuit G R) 0 := by
  rw [sharedPathHybrid_start]
  simp only [sharedPuncturedView, eval_sharedExpansionCircuit, expand_eq_treeExpand G hk, ↓reduceIte, PMF.map,
    Function.comp_def]

private theorem sharedPuncturedView_ideal_start {k i : ℕ} (G : def_gen k)
    (hole : def_bits i) (R : ℕ) :
    sharedPuncturedView G hole R false = uniformTailHybrid G hole R 0 := by
  simp only [sharedPuncturedView, Bool.false_eq_true, ↓reduceIte, uniformTailHybrid,
    sharedPathHybrid_start, eval_literal, PMF.map, Function.comp_def]
  pmf_swap

private def attachSharedKey {k w i R : ℕ} (hole : def_bits i) (siblings : Fin i → def_bits k)
    (input : def_bits (w + R)) : def_bits ((w + (i + i * k)) + R) :=
  bitsAppend (bitsAppend (bitsLeft input) (bitsAppend hole (BitString.blocksEquiv.symm siblings)))
    (bitsRight input)

private def pathEndView {k i R : ℕ} (G : def_gen k) (hole : def_bits i)
    (law : def_bits G.wiringWidth → BitLaw R) : BitLaw ((G.wiringWidth + (i + i * k)) + R) :=
  withSharedPathSiblings fun siblings => (wiringView G law).map (attachSharedKey hole siblings)

private theorem realTail_end {k i : ℕ} (G : def_gen k) (hole : def_bits i) (R : ℕ) :
    sharedPathHybrid G hole (sharedExpansionCircuit G R) i =
      pathEndView G hole (fun W => (uniformBits k).map (expand G W R)) := by
  simp only [sharedPathHybrid_end, pathEndView, withSharedPathSiblings, wiringView, attachSharedKey,
    pathOutput, eval_sharedExpansionCircuit, PMF.map_bind, PMF.map_comp, Function.comp_def,
    left_append, right_append]

private theorem uniformTail_end {k i : ℕ} (G : def_gen k) (hole : def_bits i) (R : ℕ) :
    uniformTailHybrid G hole R i = pathEndView G hole (fun _ => uniformBits R) := by
  simp only [uniformTailHybrid, sharedPathHybrid_end, pathEndView, withSharedPathSiblings, wiringView,
    attachSharedKey, pathOutput, eval_literal, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
    left_append, right_append, PMF.bind_const]
  pmf_swap

def keyAttachmentCharge (k w i R : ℕ) : ℕ := w + R + 2 * ((w + (i + i * k)) + R) + (i + i * k)

private theorem exists_attachSharedKey_circuit {k w i R : ℕ} (hole : def_bits i) (siblings : Fin i → def_bits k) :
    ∃ C : def_circuit (w + R) ((w + (i + i * k)) + R),
      evalCircuit C = attachSharedKey hole siblings ∧ circuitSize C ≤ keyAttachmentCharge k w i R := by
  let left : def_circuit (w + R) w := Circuit.wiring Boolean.signature (Fin.castAdd R)
  let right : def_circuit (w + R) R := Circuit.wiring Boolean.signature (Fin.natAdd w)
  let C := (left.append (literal (bitsAppend hole (BitString.blocksEquiv.symm siblings)))).append right
  refine ⟨C, ?_, ?_⟩
  · funext input
    simp only [C, left, right, eval_append, eval_literal, Circuit.eval_wiring, attachSharedKey]
    rfl
  · simp [C, left, right, circuitSize_eq_ports_add_gateCost, keyAttachmentCharge]

private theorem sharedPunctured_middle {k i : ℕ} (G : def_gen k) (hk : 2 ≤ k) (hole : def_bits i)
    (R t : ℕ) (eps : ℝ≥0)
    (secure : def_gen_secure G (t + keyAttachmentCharge k G.wiringWidth i R + sharedExpansionCharge G R) eps) :
    def_indist t ((expansionNodes k R : ℝ≥0) * eps)
      (sharedPathHybrid G hole (sharedExpansionCircuit G R) i) (uniformTailHybrid G hole R i) := by
  rw [realTail_end, uniformTail_end]
  intro D hD
  simp only [def_adv, testGame, pathEndView, withSharedPathSiblings, PMF.map_bind]
  apply Game.advantage_bind_le_of_support
  intro siblings _
  obtain ⟨C, hC, hCost⟩ := exists_attachSharedKey_circuit hole siblings
  have h := lem_post C hCost (sharedExpansion_indist G hk R _ eps secure) D hD
  rwa [hC] at h

def sharedPunctureCharge {k : ℕ} (G : def_gen k) (i R : ℕ) : ℕ :=
  sharedPathCharge G i R (expansionNodes k R * circuitGateCost G.step + 1 + R) +
    (keyAttachmentCharge k G.wiringWidth i R + sharedExpansionCharge G R)

theorem sharedPuncture_indist {k i : ℕ} (G : def_gen k) (hk : 2 ≤ k) (hole : def_bits i) (R t : ℕ)
    (eps : ℝ≥0) (secure : def_gen_secure G (t + sharedPunctureCharge G i R) eps) :
    def_indist t ((2 * i + expansionNodes k R) * eps)
      (sharedPuncturedView G hole R true) (sharedPuncturedView G hole R false) := by
  have hk' : 0 < k := by omega
  have hPath (tail : def_circuit (G.wiringWidth + k) R)
      (tailSize : circuitGateCost tail ≤ expansionNodes k R * circuitGateCost G.step + 1 + R) :
      def_indist t ((i : ℝ≥0) * eps) (sharedPathHybrid G hole tail 0) (sharedPathHybrid G hole tail i) := by
    have hCost : t + sharedPathCharge G i R (circuitGateCost tail) ≤ t + sharedPunctureCharge G i R := by
      dsimp only [sharedPunctureCharge, sharedPathCharge]
      omega
    exact sharedPathChain_indist G hole tail t eps (def_gen_secure_mono hCost secure)
  have hLeft := hPath (sharedExpansionCircuit G R)
    ((cost_sharedExpansionCircuit G hk' R).trans (Nat.le_add_right _ _))
  have hMiddleCost : t + keyAttachmentCharge k G.wiringWidth i R + sharedExpansionCharge G R ≤
      t + sharedPunctureCharge G i R := by
    unfold sharedPunctureCharge
    omega
  have hMiddle := sharedPunctured_middle G hk hole R t eps (def_gen_secure_mono hMiddleCost secure)
  have hRight : def_indist t ((i : ℝ≥0) * eps) (uniformTailHybrid G hole R 0) (uniformTailHybrid G hole R i) := by
    intro D hD
    simp only [def_adv, testGame, uniformTailHybrid, PMF.map_bind]
    apply Game.advantage_bind_le_of_support
    intro word _
    have hSize : circuitGateCost (literal (n := G.wiringWidth + k) word) ≤
        expansionNodes k R * circuitGateCost G.step + 1 + R := by
      rw [gateCost_literal]
      exact Nat.le_add_left _ _
    exact hPath (literal word) hSize D hD
  rw [sharedPuncturedView_real_start G hk', sharedPuncturedView_ideal_start]
  intro D hD
  let A := testGame D (sharedPathHybrid G hole (sharedExpansionCircuit G R) 0)
  let B := testGame D (sharedPathHybrid G hole (sharedExpansionCircuit G R) i)
  let C := testGame D (uniformTailHybrid G hole R i)
  let E := testGame D (uniformTailHybrid G hole R 0)
  have hAB : Game.advantage A B ≤ (i : ℝ≥0) * eps := hLeft D hD
  have hBC : Game.advantage B C ≤ (expansionNodes k R : ℝ≥0) * eps := hMiddle D hD
  have hCE : Game.advantage C E ≤ (i : ℝ≥0) * eps :=
    (Game.advantage_comm C E).trans_le (hRight D hD)
  change Game.advantage A E ≤ _
  calc
    Game.advantage A E ≤ Game.advantage A B + (Game.advantage B C + Game.advantage C E) :=
      (Game.advantage_triangle A B E).trans
        (add_le_add (le_refl (Game.advantage A B)) (Game.advantage_triangle B C E))
    _ ≤ (i : ℝ≥0) * eps + ((expansionNodes k R : ℝ≥0) * eps + (i : ℝ≥0) * eps) :=
      add_le_add hAB (add_le_add hBC hCE)
    _ = (2 * (i : ℝ≥0) + (expansionNodes k R : ℝ≥0)) * eps := by
      rw [add_mul, two_mul, add_mul]
      ac_rfl

theorem sharedCiphertext_eq_symmetricCiphertext {m out h k length : ℕ} (D : SPRG.AtLength m out)
    (sampler : def_algo 0 (h * D.indexWidth)) (circ : def_circuit (h * D.indexWidth + k) (2 * k))
    (hLaw : sampler.law Fin.elim0 = (independentIndices D h).map BitString.blocksEquiv.symm)
    (hk : 0 < k) (msg : def_bits length) :
    let G : def_gen k := ⟨h * D.indexWidth, sampler, circ⟩
    sharedCiphertext G msg = symmetricCiphertext D h
      (fun indices => Generator.fixedStep G (BitString.blocksEquiv.symm indices)) msg := by
  simp only [sharedCiphertext, symmetricCiphertext, hLaw, PMF.bind_map, Function.comp_def, expand_eq_treeExpand _ hk]

theorem sharedPuncturedView_eq_puncturedExpansionView {m out h k i : ℕ} (D : SPRG.AtLength m out)
    (sampler : def_algo 0 (h * D.indexWidth)) (circ : def_circuit (h * D.indexWidth + k) (2 * k))
    (hLaw : sampler.law Fin.elim0 = (independentIndices D h).map BitString.blocksEquiv.symm)
    (hole : def_bits i) (R : ℕ) (real : Bool) :
    let G : def_gen k := ⟨h * D.indexWidth, sampler, circ⟩
    sharedPuncturedView G hole R real = puncturedExpansionView (length := R) D h
      (fun indices => Generator.fixedStep G (BitString.blocksEquiv.symm indices)) hole real := by
  simp only [sharedPuncturedView, puncturedExpansionView, hLaw, PMF.bind_map, Function.comp_def]

end Obfuscation.Theorem

end
