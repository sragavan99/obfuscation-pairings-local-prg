module

public import Obfuscation.Defs.Indist

@[expose] public section

namespace Obfuscation.Statements

open scoped NNReal

/-- `lem:post` charges at most the processing circuit's size to a composed test. -/
def lem_post : Prop :=
  ∀ {n o t c : ℕ} {eps : ℝ≥0} {X Y : BitLaw n} (P : def_circuit n o),
    circuitSize P ≤ c → def_indist (t + c) eps X Y →
      def_indist t eps (X.map (evalCircuit P)) (Y.map (evalCircuit P))

end Obfuscation.Statements

end
