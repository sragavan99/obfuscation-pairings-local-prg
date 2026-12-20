module

public import Obfuscation.Defs.LFN.Processing

@[expose] public section

namespace Obfuscation

open Cslib.Circuits

/-- Re-encode the index and flip a fixed subset of label bits. -/
def prgPostCircuit {w o m : ℕ} (Desc : def_circuit w o) (z : def_bits m) :
    def_circuit (w + m) (o + m) :=
  (Desc.mapInputs (Fin.castAdd m)).append (lfnFixedNoiseLabels z)

/-- circuit size of the largest processor over fixed noise strings. -/
def ov_prg {w o : ℕ} (m : ℕ) (Desc : def_circuit w o) : ℕ :=
  Finset.univ.sup (fun z : def_bits m => circuitSize (prgPostCircuit Desc z))

/-- Evaluate the description circuit on the output of the index sampler, retaining its tape. -/
def prgLFNSampler {w o : ℕ} (I : def_algo 0 w) (Desc : def_circuit w o) : def_algo 0 o :=
  ⟨I.coins, Desc.comp I.circuit⟩

end Obfuscation

end
