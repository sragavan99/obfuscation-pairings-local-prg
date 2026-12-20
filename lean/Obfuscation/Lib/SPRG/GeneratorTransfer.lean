module

public import Obfuscation.Defs.Theorem.GeneratorSupply
public import Obfuscation.Lib.SPRG.GeneratorPrefixSecurity
import Obfuscation.Lib.SPRG.TapeWiringLaw
import Obfuscation.Lib.Size.Combinators
import CslibFrontier.Probability.PMF.Bind

/-!
Outside Lean: `Cslib.Computability.Circuit.Basic` (`Circuit.eval_comapOutputs`, `Circuit.eval_wiring`),
`Cslib.Computability.Circuit.Composition` (`Circuit.eval_comp`),
`CslibFrontier.Computability.Circuit.Replication` (`Circuit.eval_replicate_apply`),
`CslibFrontier.Computability.Circuit.Parallel` (`Circuit.eval_parallel`),
`CslibFrontier.Foundations.Data.BitString.Block` (`BitString.block_blocksEquiv_symm`, `BitString.blocksEquiv_symm_apply`),
`CslibFrontier.Probability.Product` (`mem_support_pi_iff`),
`CslibFrontier.Probability.PMF.Bind` (`Cslib.Probability.PMF.bind_congr_on_support`), and
`Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_comp`, `PMF.map_bind`, `PMF.bind_map`).

This file checks the compiled-wiring security transfer in `rem:prg-from-hypothesis`.
The compiled games are pushforwards of the raw bundle games. Unused seed bits
drop out by the exact marginal law of a uniform tape prefix.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib Cslib.Circuits SPRG
open Cslib.Probability.PMF (bind_congr_on_support mem_support_pi_iff)
open Trees (geometricWeight)
open scoped NNReal

private theorem castAppend {w w' a : ℕ} (hw : w = w') (x : def_bits w) (y : def_bits a) :
    bitsAppend x y ∘ Fin.cast (congrArg (· + a) hw).symm =
      bitsAppend (cast (congrArg def_bits hw) x) y := by
  subst w'
  rfl

private def bundleProcessor {h w c wiring a : ℕ} (compile : def_circuit w c)
    (hw : h * c = wiring) : def_circuit (h * w + a) (wiring + a) :=
  ((compile.replicate h).parallel (Circuit.wiring Boolean.signature (id : Fin a → Fin a))).comapOutputs
    (Fin.cast (congrArg (· + a) hw).symm)

private theorem bundleProcessor_size {h w c wiring a : ℕ} (compile : def_circuit w c)
    (hw : h * c = wiring) :
    circuitSize (bundleProcessor (a := a) compile hw) = h * circuitSize compile + 3 * a := by
  let parallel := (compile.replicate h).parallel (Circuit.wiring Boolean.signature (id : Fin a → Fin a))
  have hCast : circuitSize (bundleProcessor (a := a) compile hw) = circuitSize parallel := by
    simp only [bundleProcessor, circuitSize_eq_ports_add_gateCost, circuitGateCost_comapOutputs, parallel]
    omega
  rw [hCast, circuitSize_parallel, circuitSize_replicate, circuitSize_wiring]
  omega

private theorem eval_bundleProcessor {m out h d e a wiring : ℕ} (A : AtLength m out)
    (fit : a ≤ out) (compile : def_circuit A.indexWidth (tapeWiringLength m d e a))
    (hw : h * tapeWiringLength m d e a = wiring)
    (hCompile : ∀ I ∈ A.indexLaw.support, evalCircuit compile I = A.tapeWiring d e I fit)
    (indices : Fin h → def_bits A.indexWidth) (hi : ∀ v, indices v ∈ A.indexLaw.support)
    (y : def_bits a) :
    evalCircuit (bundleProcessor compile hw) (bitsAppend (BitString.blocksEquiv.symm indices) y) =
      bitsAppend (cast (congrArg def_bits hw) (compiledBundle A d e fit indices)) y := by
  let x := BitString.blocksEquiv.symm indices
  have hLeft : bitsAppend x y ∘ Fin.castAdd a = x := funext (Fin.append_left x y)
  have hRight : bitsAppend x y ∘ Fin.natAdd (h * A.indexWidth) = y := funext (Fin.append_right x y)
  have hCompileBundle : evalCircuit (compile.replicate h) x = compiledBundle A d e fit indices := by
    funext j
    obtain ⟨⟨v, i⟩, rfl⟩ := finProdFinEquiv.surjective j
    change (compile.replicate h).eval Boolean.interpretation x (finProdFinEquiv (v, i)) = _
    rw [Circuit.eval_replicate_apply]
    change evalCircuit compile (BitString.block x v) i = _
    rw [show BitString.block x v = indices v from
      congrFun (BitString.block_blocksEquiv_symm indices) v, hCompile _ (hi v)]
    simp only [compiledBundle, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  simp only [bundleProcessor, Circuit.eval_comapOutputs, Circuit.eval_parallel,
    Circuit.eval_wiring, Function.comp_id]
  change bitsAppend (evalCircuit (compile.replicate h) (bitsAppend x y ∘ Fin.castAdd a))
    (bitsAppend x y ∘ Fin.natAdd (h * A.indexWidth)) ∘ Fin.cast (congrArg (· + a) hw).symm = _
  rw [hLeft, hRight, hCompileBundle]
  exact castAppend hw (compiledBundle A d e fit indices) y

private theorem genReal_bind_wiring {k : ℕ} (G : def_gen k) :
    GenReal G = (G.sampleWiring.law Fin.elim0).bind fun wiring =>
      (uniformBits k).map fun seed => bitsAppend wiring (evalCircuit G.step (bitsAppend wiring seed)) := by
  rw [GenReal, def_algo.law, PMF.bind_map]
  rfl

private theorem genIdeal_bind_wiring {k : ℕ} (G : def_gen k) :
    GenIdeal G = (G.sampleWiring.law Fin.elim0).bind fun wiring =>
      (uniformBits (2 * k)).map (bitsAppend wiring) := by
  rw [GenIdeal, def_algo.law, PMF.bind_map]
  rfl

private theorem bundleProcessor_genReal {m out h d e k : ℕ} (A : AtLength m out) (G : def_gen k)
    (fit : 2 * k ≤ out) (compile : def_circuit A.indexWidth (tapeWiringLength m d e (2 * k)))
    (hCompile : ∀ I ∈ A.indexLaw.support, evalCircuit compile I = A.tapeWiring d e I fit)
    (hw : h * tapeWiringLength m d e (2 * k) = G.wiringWidth)
    (hq : A.seedSampler.coins ≤ tapeLength m e) (hUsed : h * tapeLength m e ≤ k)
    (hWiring : G.sampleWiring.law Fin.elim0 = (independentIndices A h).map (fun indices =>
      cast (congrArg def_bits hw) (compiledBundle A d e fit indices)))
    (hEval : ∀ (indices : Fin h → def_bits A.indexWidth),
      (∀ v, indices v ∈ A.indexLaw.support) → ∀ seed,
      evalCircuit G.step (bitsAppend (cast (congrArg def_bits hw) (compiledBundle A d e fit indices)) seed) =
        xorPrefix A hq fit indices (fun j => seed (Fin.castLE hUsed j))) :
    (xorReal A (h := h) hq fit).map (evalCircuit (bundleProcessor compile hw)) = GenReal G := by
  rw [genReal_bind_wiring, hWiring, PMF.bind_map, xorReal, PMF.map_bind]
  apply bind_congr_on_support
  intro indices hIndices
  have hi := (mem_support_pi_iff (fun _ : Fin h => A.indexLaw) indices).mp hIndices
  rw [← uniformBits_map_prefix hUsed]
  simp only [PMF.map_comp, Function.comp_def]
  apply congrArg ((uniformBits k).map)
  funext seed
  rw [eval_bundleProcessor A fit compile hw hCompile indices hi, hEval indices hi]

private theorem bundleProcessor_genIdeal {m out h d e k : ℕ} (A : AtLength m out) (G : def_gen k)
    (fit : 2 * k ≤ out) (compile : def_circuit A.indexWidth (tapeWiringLength m d e (2 * k)))
    (hCompile : ∀ I ∈ A.indexLaw.support, evalCircuit compile I = A.tapeWiring d e I fit)
    (hw : h * tapeWiringLength m d e (2 * k) = G.wiringWidth)
    (hWiring : G.sampleWiring.law Fin.elim0 = (independentIndices A h).map (fun indices =>
      cast (congrArg def_bits hw) (compiledBundle A d e fit indices))) :
    (xorIdeal A h (2 * k)).map (evalCircuit (bundleProcessor compile hw)) = GenIdeal G := by
  rw [genIdeal_bind_wiring, hWiring, PMF.bind_map, xorIdeal, PMF.map_bind]
  apply bind_congr_on_support
  intro indices hIndices
  have hi := (mem_support_pi_iff (fun _ : Fin h => A.indexLaw) indices).mp hIndices
  simp only [PMF.map_comp, Function.comp_def]
  apply congrArg ((uniformBits (2 * k)).map)
  funext y
  exact eval_bundleProcessor A fit compile hw hCompile indices hi y

/-- Because the compiled fields replace the raw input ports, the composed test pays
only the full size of the h compiler copies. The output itself is passed through. -/
theorem genSecure_of_xorPrefix {m out h d e k t : ℕ} {eps : ℝ≥0}
    (A : AtLength m out) (G : def_gen k)
    (fit : 2 * k ≤ out) (compile : def_circuit A.indexWidth (tapeWiringLength m d e (2 * k)))
    (hCompile : ∀ I ∈ A.indexLaw.support, evalCircuit compile I = A.tapeWiring d e I fit)
    (hw : h * tapeWiringLength m d e (2 * k) = G.wiringWidth)
    (hq : A.seedSampler.coins ≤ tapeLength m e) (hUsed : h * tapeLength m e ≤ k)
    (hWiring : G.sampleWiring.law Fin.elim0 = (independentIndices A h).map (fun indices =>
      cast (congrArg def_bits hw) (compiledBundle A d e fit indices)))
    (hEval : ∀ (indices : Fin h → def_bits A.indexWidth),
      (∀ v, indices v ∈ A.indexLaw.support) → ∀ seed,
      evalCircuit G.step (bitsAppend (cast (congrArg def_bits hw) (compiledBundle A d e fit indices)) seed) =
        xorPrefix A hq fit indices (fun j => seed (Fin.castLE hUsed j)))
    (hGap : def_indist (t + h * circuitSize compile) eps
      (xorReal A (h := h) hq fit) (xorIdeal A h (2 * k))) : def_gen_secure G t eps := by
  intro T hT
  let P := bundleProcessor (a := 2 * k) compile hw
  have hRaw : def_test (t + h * circuitSize compile) (T.comp P) := by
    have hComp := circuitSize_comp_add_ports T P
    have hSize := bundleProcessor_size (a := 2 * k) compile hw
    change circuitSize P = _ at hSize
    unfold def_test at hT ⊢
    omega
  have hReal : (xorReal A (h := h) hq fit).map (evalCircuit P) = GenReal G :=
    bundleProcessor_genReal A G fit compile hCompile hw hq hUsed hWiring hEval
  have hIdeal : (xorIdeal A h (2 * k)).map (evalCircuit P) = GenIdeal G :=
    bundleProcessor_genIdeal A G fit compile hCompile hw hWiring
  rw [← hReal, ← hIdeal]
  simpa only [def_adv, testGame, PMF.map_comp, Function.comp_def, Circuit.eval_comp] using hGap (T.comp P) hRaw

/-- At each active length, the SPRG security cap pays for the compiled public bundle
and the one-coordinate XOR test on the full source output. -/
theorem RealizesGenerator.secure_at {B : Family} {e : ℕ} {compression : ℚ} {G : GenFamily}
    (realizes : RealizesGenerator B e compression G) {k : ℕ} (hk : 2 ≤ k)
    (active : generatorIsActive B e compression k) :
    let m := generatorNativeSeed compression k
    let h := generatorTapeCount e compression k
    let A := B.atLength m
    ∀ (compile : def_circuit A.indexWidth (tapeWiringLength m B.arity e (2 * k))),
      (∀ I ∈ A.indexLaw.support, evalCircuit compile I = A.tapeWiring B.arity e I active.2) →
      ∀ (theta : unitInterval) (t : ℕ) (eps : ℝ≥0),
        A.Secure theta (t + h * circuitSize compile + 4 * k + outputLength m B.stretch) eps →
        def_gen_secure (G k) t
          (Real.toNNReal (geometricWeight h theta) * eps + MainConstruction.badMass theta h) := by
  dsimp only
  intro compile hCompile theta t eps hSecure
  obtain ⟨hw, hq, hUsed, _, hWiring, hEval⟩ := (realizes k hk).1 active
  refine genSecure_of_xorPrefix _ (G k) active.2 compile hCompile hw hq hUsed hWiring hEval ?_
  apply xorPrefix_security
  have hCap : t + generatorTapeCount e compression k * circuitSize compile +
      outputLength (generatorNativeSeed compression k) B.stretch + 2 * (2 * k) =
      t + generatorTapeCount e compression k * circuitSize compile +
        4 * k + outputLength (generatorNativeSeed compression k) B.stretch := by omega
  rw [hCap]
  exact hSecure

end Obfuscation.Theorem

end
