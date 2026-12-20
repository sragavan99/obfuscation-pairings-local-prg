module

public import Obfuscation.Defs.LFN.PRGProcessing
public import Obfuscation.Statements.Assumptions.asm_local_prg

/-!
Provenance: verifies-published — [RVV24] p. 21 on obtaining LFN by adding noise to a polynomial-stretch NC0 PRG, and `lem:prg-lfn`.
Lean uses the mass-one case and a fixed address-and-table description.
The circuit size of the description processor replaces the overhead of
`rem:local-prg-lfn`, which uses the index itself as the description. The indexed
evaluator already supplies the desired output width, which `rem:local-prg-lfn`
obtains by taking a prefix.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open scoped NNReal

/-- `lem:prg-lfn` derives the description circuit from the indexed evaluator by probing.
Its size is at most `prgDescBound = 256(2^d+1)^4(n^d+sE+m+1)^4`. It agrees on all sampled
indices. The exact sampler law is the pushforward through Desc and the sampler circuit size is
at most sI + |Desc|. The circuit and sampler are fixed before the noise rate, cap and gap.
PRG security at (t + ov_prg, ε) gives LFN with mass one at (t, ε) for every Bernoulli rate,
where the processor's circuit-size overhead ov_prg is at most |Desc| + 5m. -/
def lem_prg_lfn : Prop :=
  ∀ {n m d w sI sE : ℕ} (hn : 0 < n) (I : def_algo 0 w) (E : def_circuit (w + n) m),
    0 < m → 0 < d → LFNSamplerBounded I sI → circuitSize E ≤ sE → prgLocality I E d →
    ∃ Desc : def_circuit w (localDescLength n m d),
      (∀ i : def_bits w, evalCircuit Desc i = prgProbedDescription (d := d) hn E i) ∧
      (∀ i ∈ (lfnSamplerLaw I).support,
        localEval (m := m) (d := d) hn (evalCircuit Desc i) = localPRGEval E i) ∧
      circuitSize Desc ≤ prgDescBound n d sE m ∧
      ov_prg m Desc ≤ circuitSize Desc + 5 * m ∧
      LFNSamplerBounded (prgLFNSampler I Desc) (sI + circuitSize Desc) ∧
      lfnSamplerLaw (prgLFNSampler I Desc) = (lfnSamplerLaw I).map (evalCircuit Desc) ∧
      ∀ (eta : unitInterval) (t : ℕ) (eps : ℝ≥0),
        prg_secure I E (t + ov_prg m Desc) eps →
        asm_lfn (m := m) (d := d) hn (prgLFNSampler I Desc) eta 1 t eps

end Obfuscation.Statements

end
