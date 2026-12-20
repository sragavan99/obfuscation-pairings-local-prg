module

public import Obfuscation.Lib.SPRG.GeneratorPathCircuits
import Obfuscation.Lib.CompilerTapeEvaluation
import Obfuscation.Proofs.lem_hybrid
import Obfuscation.Proofs.lem_post
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PMFSwap

/-!
Outside Lean: `CslibFrontier.Crypto.Primitives.PuncturablePRF`
(`ggmPuncture`, `puncturedPoint_ggmPuncture`),
`CslibFrontier.Crypto.Computational.GGM.Circuit` (`GGM.evalBits_succ`),
`CslibFrontier.Probability.Product` (`PMF.bind_uniformOfFintype_update`),
`CslibFrontier.Crypto.Game` (`Game.advantage_bind_le_of_support`),
`CslibFrontier.Tactic.PMFSwap` (`pmf_swap`), and Mathlib's PMF map and bind laws.
This file checks a single pass along the path in `rem:prg-from-hypothesis`.
Each hop replaces the two children at one depth using a generator challenge with the shared wiring.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Compiler Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability
open scoped NNReal

theorem genReal_eq_wiringView {k : ℕ} (G : def_gen k) : GenReal G =
    wiringView G (fun W => (uniformBits k).map fun seed => evalCircuit G.step (bitsAppend W seed)) := by
  simp only [GenReal, wiringView_eq_drawCoins, PMF.map_comp, Function.comp_def]

theorem genIdeal_eq_wiringView {k : ℕ} (G : def_gen k) :
    GenIdeal G = wiringView G (fun _ => uniformBits (2 * k)) := by
  rw [wiringView_eq_drawCoins]
  rfl

def withSharedPathSiblings {k i : ℕ} {α : Type} (law : (Fin i → def_bits k) → PMF α) : PMF α :=
  (PMF.uniformOfFintype (Fin i → def_bits k)).bind law

/-- Before `start` the sibling seeds and current path seed are independent and uniform.
The same wiring determines the remaining path and the tail. -/
def sharedPathHybrid {k i R : ℕ} (G : def_gen k) (hole : def_bits i)
    (tail : def_circuit (G.wiringWidth + k) R) (start : ℕ) : BitLaw ((G.wiringWidth + (i + i * k)) + R) :=
  withSharedPathSiblings fun siblings =>
    (G.sampleWiring.law Fin.elim0).bind fun W =>
      (uniformBits k).map fun root => pathOutput hole tail W (sharedPath G W hole start (root, siblings))

private def sharedPathHopAt {k i R : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i)
    (siblings : Fin i → def_bits k) (tail : def_circuit (G.wiringWidth + k) R)
    (law : def_bits G.wiringWidth → BitLaw (2 * k)) : BitLaw ((G.wiringWidth + (i + i * k)) + R) :=
  (G.sampleWiring.law Fin.elim0).bind fun W => (law W).map fun both =>
    pathOutput hole tail W (sharedPath G W hole (j.val + 1) (punctureRoute hole j siblings both))

private theorem sharedPathHybrid_realHop {k i R : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i)
    (tail : def_circuit (G.wiringWidth + k) R) :
    sharedPathHybrid G hole tail j.val = withSharedPathSiblings (fun siblings =>
      sharedPathHopAt G hole j siblings tail (fun W =>
        (uniformBits k).map fun root => evalCircuit G.step (bitsAppend W root))) := by
  simp only [sharedPathHybrid, sharedPathHopAt, PMF.map_comp, Function.comp_def, sharedPath,
    puncturePath_step, eval_fixedStep]

private theorem sharedPathHybrid_idealHop {k i R : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i)
    (tail : def_circuit (G.wiringWidth + k) R) :
    sharedPathHybrid G hole tail (j.val + 1) = withSharedPathSiblings (fun siblings =>
      sharedPathHopAt G hole j siblings tail (fun _ => uniformBits (2 * k))) := by
  have hSplit (W : def_bits G.wiringWidth) (siblings : Fin i → def_bits k) :
      (uniformBits (2 * k)).map (fun both => pathOutput hole tail W
        (sharedPath G W hole (j.val + 1) (punctureRoute hole j siblings both))) =
      (uniformBits k).bind (fun next => (uniformBits k).map fun sib => pathOutput hole tail W
        (sharedPath G W hole (j.val + 1) (next, Function.update siblings j sib))) := by
    let f (pair : def_bits k × def_bits k) := pathOutput hole tail W
      (sharedPath G W hole (j.val + 1) (pair.1, Function.update siblings j pair.2))
    change (uniformBits (2 * k)).map (f ∘ fun both => (child both (hole j), child both (!(hole j)))) = _
    rw [← PMF.map_comp, uniformBits_children]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, f]
  unfold sharedPathHybrid withSharedPathSiblings
  rw [PMF.bind_uniformOfFintype_update j]
  simp only [sharedPathHopAt, hSplit]
  simp only [PMF.map, Function.comp_def]
  pmf_swap

private theorem sharedPathHop_indist {k i R : ℕ} (G : def_gen k) (hole : def_bits i) (j : Fin i)
    (tail : def_circuit (G.wiringWidth + k) R) (t : ℕ) (eps : ℝ≥0)
    (secure : def_gen_secure G (t + sharedPathCharge G i R (circuitGateCost tail)) eps) :
    def_indist t eps (sharedPathHybrid G hole tail j.val) (sharedPathHybrid G hole tail (j.val + 1)) := by
  intro D hD
  rw [sharedPathHybrid_realHop, sharedPathHybrid_idealHop]
  simp only [def_adv, testGame, withSharedPathSiblings, PMF.map_bind]
  apply Game.advantage_bind_le_of_support
  intro siblings _
  obtain ⟨P, hEval, hCost⟩ := exists_sharedPathHopCircuit G hole j siblings tail
  have postLaw (law : def_bits G.wiringWidth → BitLaw (2 * k)) :
      (wiringView G law).map (evalCircuit P) = sharedPathHopAt G hole j siblings tail law := by
    simp only [wiringView, sharedPathHopAt, PMF.map_bind, PMF.map_comp, Function.comp_def, hEval]
  have hPost := lem_post P hCost secure D hD
  rwa [genReal_eq_wiringView, genIdeal_eq_wiringView, postLaw, postLaw] at hPost

theorem sharedPathChain_indist {k i R : ℕ} (G : def_gen k) (hole : def_bits i)
    (tail : def_circuit (G.wiringWidth + k) R) (t : ℕ) (eps : ℝ≥0)
    (secure : def_gen_secure G (t + sharedPathCharge G i R (circuitGateCost tail)) eps) :
    def_indist t ((i : ℝ≥0) * eps) (sharedPathHybrid G hole tail 0) (sharedPathHybrid G hole tail i) := by
  have h := lem_hybrid (fun j : Fin (i + 1) => sharedPathHybrid G hole tail j.val)
    (fun _ => eps) (fun j => sharedPathHop_indist G hole j tail t eps secure)
  simpa [nsmul_eq_mul] using h

private theorem fold_sharedPath_seed {k i : ℕ} (step : def_prg k) (root : def_bits k) (hole : def_bits i) :
    Fin.foldl i (fun seed j => child (evalCircuit step seed) (hole j)) root = def_tree step root hole := by
  induction i generalizing root with
  | zero => rfl
  | succ i ih =>
    rw [Fin.foldl_succ]
    change _ = GGM.evalBits (prgGenerator step) root hole
    rw [GGM.evalBits_succ]
    exact ih _ _

/-- The copath fold from the compiler's GGM correctness, for an arbitrary fixed step. -/
private theorem fold_sharedPath_copath {k i : ℕ} (step : def_prg k) (root : def_bits k)
    (hole : def_bits i) (siblings : Fin i → def_bits k) :
    (Fin.foldl i (fun s j => punctureRoute hole j s.2 (evalCircuit step s.1)) (root, siblings)).2 =
      (treePuncture step root hole).copath := by
  induction i generalizing root with
  | zero => exact Subsingleton.elim _ _
  | succ i ih =>
    rw [Fin.foldl_succ]
    let advance {m : ℕ} (h : def_bits m) (s : PunctureState k m) (j : Fin m) : PunctureState k m :=
      punctureRoute h j s.2 (evalCircuit step s.1)
    let first := advance hole (root, siblings) 0
    let last := Fin.foldl i (fun p j => advance hole p j.succ) first
    let keepTail (s : PunctureState k (i + 1)) : PunctureState k i := (s.1, Fin.tail s.2)
    have tail : Fin.foldl i (advance (Fin.tail hole)) (keepTail first) = keepTail last := by
      simp only [last, Fin.foldl_eq_finRange_foldl]
      apply List.foldl_hom
      intro p j
      simp only [advance, keepTail, punctureRoute, Fin.tail_update_succ]
      rfl
    let keepHead (s : PunctureState k (i + 1)) : def_bits k := s.2 0
    have head : keepHead last = keepHead first := by
      simp only [last, Fin.foldl_eq_finRange_foldl]
      refine List.foldlRecOn (motive := fun p => keepHead p = keepHead first) _ _ rfl ?_
      intro p hp j _
      simpa [keepHead, advance, punctureRoute, Ne.symm (Fin.succ_ne_zero j)] using hp
    change last.2 = (ggmPuncture (prgGenerator step) root hole).copath
    simp only [ggmPuncture]
    funext j
    refine Fin.cases ?_ (fun p => ?_) j
    · rw [Fin.cons_zero]
      change keepHead last = _
      rw [head]
      simp only [keepHead, first, advance, punctureRoute, Function.update_self, child, prgGenerator,
        PRG.Generator.coe_mk]
    · simp only [Fin.cons_succ]
      change (keepTail last).2 p = _
      rw [← tail]
      exact congrFun (ih (keepTail first).1 (Fin.tail hole) (keepTail first).2) p

theorem sharedPath_zero {k i : ℕ} (G : def_gen k) (hole : def_bits i) (W : def_bits G.wiringWidth)
    (root : def_bits k) (siblings : Fin i → def_bits k) :
    sharedPath G W hole 0 (root, siblings) =
      (def_tree (Generator.fixedStep G W) root hole, (treePuncture (Generator.fixedStep G W) root hole).copath) := by
  apply Prod.ext
  · rw [sharedPath, puncturePath_zero_seed]
    exact fold_sharedPath_seed _ root hole
  · unfold sharedPath puncturePath
    rw [foldPathSuffix_zero]
    exact fold_sharedPath_copath _ root hole siblings

theorem sharedPathHybrid_start {k i R : ℕ} (G : def_gen k) (hole : def_bits i)
    (tail : def_circuit (G.wiringWidth + k) R) :
    sharedPathHybrid G hole tail 0 =
      (G.sampleWiring.law Fin.elim0).bind fun W => (uniformBits k).map fun root =>
        let step := Generator.fixedStep G W
        let key := bitsAppend W (encodePuncturedKey (treePuncture step root hole))
        bitsAppend key (evalCircuit tail (bitsAppend W (def_tree step root hole))) := by
  simp only [sharedPathHybrid, withSharedPathSiblings, sharedPath_zero, pathOutput,
    encodePuncturedKey, puncturedPoint_ggmPuncture, PMF.bind_const]

theorem sharedPathHybrid_end {k i R : ℕ} (G : def_gen k) (hole : def_bits i)
    (tail : def_circuit (G.wiringWidth + k) R) :
    sharedPathHybrid G hole tail i =
      (PMF.uniformOfFintype (Fin i → def_bits k)).bind fun siblings =>
        (G.sampleWiring.law Fin.elim0).bind fun W =>
          (uniformBits k).map fun root => pathOutput hole tail W (root, siblings) := by
  simp only [sharedPathHybrid, withSharedPathSiblings, sharedPath, puncturePath_done]

end Obfuscation.Theorem

end
