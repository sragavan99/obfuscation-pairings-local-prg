module

public import Obfuscation.Defs.LFN.PRGProcessing
public import Obfuscation.Statements.Assumptions.asm_lfn
public import Obfuscation.Lib.CircuitSize

/-!
Outside Lean: `Cslib.Computability.Circuit.Composition` (`Circuit.eval_comp`),
`Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_comp`).
Composition uses the original tape length and pushes its output law through the processor.
-/

@[expose] public section

namespace Obfuscation.LFN

open Cslib.Circuits

/-- A deterministic processor pushes forward the sampler's exact law. -/
theorem samplerPostLaw {w o : ℕ} (S : def_algo 0 w) (C : def_circuit w o) :
    lfnSamplerLaw (prgLFNSampler S C) = (lfnSamplerLaw S).map (evalCircuit C) := by
  change (uniformBits S.coins).map (fun r => evalCircuit (C.comp S.circuit) (bitsAppend Fin.elim0 r)) =
    ((uniformBits S.coins).map (S.run Fin.elim0)).map (evalCircuit C)
  simp only [evalCircuit, Circuit.eval_comp, PMF.map_comp, Function.comp_def, def_algo.run]

/-- The composed sampler has size at most the sum of the two circuit sizes. -/
theorem samplerPostBound {w o s : ℕ} (S : def_algo 0 w) (C : def_circuit w o)
    (hS : LFNSamplerBounded S s) :
    LFNSamplerBounded (prgLFNSampler S C) (s + circuitSize C) :=
  (circuitSize_comp_le C S.circuit).trans (by
    simpa only [Nat.add_comm] using (Nat.add_le_add_right hS (circuitSize C)))

end Obfuscation.LFN

end
