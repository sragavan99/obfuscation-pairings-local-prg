module

public import Obfuscation.Defs.LFN.PRGDesc
public import Obfuscation.Statements.Assumptions.asm_lfn

/-!
Provenance: published-definition — [RVV24] Definition 5 at good mass one and `asm:local-prg`.
Lean fixes one length and gives explicit circuit-size bounds for the evaluator
and the exact fair-tape index sampler.
-/

@[expose] public noncomputable section

namespace Obfuscation

open scoped NNReal

/-- Locality at every index that the sampler can output. -/
def prgLocality {n m w : ℕ} (I : def_algo 0 w) (E : def_circuit (w + n) m) (d : ℕ) : Prop :=
  ∀ i ∈ (lfnSamplerLaw I).support, IsLocal d (localPRGEval E i)

/-- The real view presents the index and the generated string on an independent uniform seed. -/
def prgReal {n m w : ℕ} (I : def_algo 0 w) (E : def_circuit (w + n) m) : BitLaw (w + m) :=
  (lfnSamplerLaw I).bind fun i =>
    (uniformBits n).map fun s => bitsAppend i (localPRGEval E i s)

/-- The random view presents the same index law and an independent uniform output. -/
def prgRand {m w : ℕ} (I : def_algo 0 w) : BitLaw (w + m) :=
  lfnRandomView id m (lfnSamplerLaw I)

/-- A concrete gap bound under the whole index law. -/
def prg_secure {n m w : ℕ} (I : def_algo 0 w) (E : def_circuit (w + n) m)
    (t : ℕ) (eps : ℝ≥0) : Prop :=
  def_indist t eps (prgReal I E) (prgRand I)

/-- `asm:local-prg` is the concrete mass-one predicate at fixed positive seed and output lengths.
Every output of the indexed evaluator depends on at most d inputs at each supported index.
The sampler and evaluator obey the stated circuit-size caps. Under the exact index law, at cap t and
gap ε the joint view of the index and a generated word is indistinguishable from that of the
same index law and a separate uniform word. The stretch and locality witnesses
belong to the family-level statement. -/
def asm_local_prg {n m w : ℕ} (I : def_algo 0 w) (E : def_circuit (w + n) m)
    (d sI sE t : ℕ) (eps : ℝ≥0) : Prop :=
  0 < n ∧ 0 < m ∧ 0 < d ∧ LFNSamplerBounded I sI ∧ circuitSize E ≤ sE ∧
    prgLocality I E d ∧ prg_secure I E t eps

end Obfuscation

end
