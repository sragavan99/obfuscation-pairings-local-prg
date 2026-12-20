module

public import Obfuscation.Statements.lem_layer
import Obfuscation.Lib.Bilinear.LayerMathematics
import Obfuscation.Lib.Bilinear.RoundPublicProgram
import Obfuscation.Proofs.lem_matching_partition

/-!
Outside Lean: none.

Checks all the clauses of lem:layer from the matching partition and the
public round compiler.
-/

@[expose] public section

namespace Obfuscation

theorem lem_layer : Statements.lem_layer :=
  Bilinear.layer_of_partition_uniform lem_matching_partition Bilinear.layerPublicUniform

end Obfuscation

end
