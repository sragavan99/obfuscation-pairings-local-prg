module

public import Obfuscation.Statements.Assumptions.asm_local_prg

/-!
Provenance: new-here — `asm:noisy-local-prg`.
Lean uses a fixed indexed evaluator and a capped fair-tape sampler at one length.
It applies the mixture in [RVV24] Definition 8 to the law of the sampled indices.
-/

@[expose] public noncomputable section

namespace Obfuscation

open scoped NNReal

/-- One split of the index law into µ Good and (1−µ) Bad serves every test under the cap.
Both games reveal an index I drawn from Good. The real labels are G_I(s) ⊕ e with independent
uniform seed s and independent Bernoulli(η) noise on each of the m labels. The ideal labels are
an independent uniform m-bit word. -/
def noisy_prg_secure {n m w : ℕ} (I : def_algo 0 w) (E : def_circuit (w + n) m)
    (eta mu : unitInterval) (t : ℕ) (eps : ℝ≥0) : Prop :=
  0 < (mu : ℝ) ∧ ∃ G B : BitLaw w,
    lfnSamplerLaw I = lfnMixture mu G B ∧
      def_indist t eps (lfnPlantedView id (localPRGEval E) eta G) (lfnRandomView id m G)

/-- `asm:noisy-local-prg` requires positive seed, output and locality widths. The index sampler
and evaluator satisfy their respective circuit-size caps. At each supported index all outputs depend on
at most d seed positions, with concrete noisy security at (t, ε) on good mass µ. -/
def asm_noisy_local_prg {n m w : ℕ} (I : def_algo 0 w) (E : def_circuit (w + n) m)
    (d sI sE : ℕ) (eta mu : unitInterval) (t : ℕ) (eps : ℝ≥0) : Prop :=
  0 < n ∧ 0 < m ∧ 0 < d ∧ LFNSamplerBounded I sI ∧ circuitSize E ≤ sE ∧
    prgLocality I E d ∧ noisy_prg_secure I E eta mu t eps

end Obfuscation

end
