module

public import Obfuscation.Defs.FE1.Scheme

/-!
Provenance: new-here — `thm:fe-correct`.

For every bounded circuit, message and pair of prescribed tapes, native
decryption after joint issuance and encryption yields the circuit output.
There is no hypothesis about sampled indices, the ranks of the drawn
matrices, or collisions of labels. A list tape is read only at the prescribed
positions, with zero-extension on a short list. The all-tapes statement
therefore also covers the variable-width encoding of the native routines.
The setup proof uses the formula fit of `def:fe-scheme`. The level-zero
step reads emitted bits and aggregate group elements by `lem:root-decode`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1

/-- `thm:fe-correct` states native correctness for every function, input and tape. -/
def thm_fe_correct : Prop :=
  ∀ (C : Configuration) (I : Instance), C.Valid → C.ValidInstance I →
    ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o)
        (x : def_bits I.messageWidth) (setupTape encryptionTape : List Bool),
      let algorithms := feScheme C I
      let (pk, key) := algorithms.setup o (List.ofFn (def_code f)) setupTape
      let ct := algorithms.encrypt pk x encryptionTape
      algorithms.decrypt o key ct = evalCircuit f.val x

end Obfuscation.Statements

end
