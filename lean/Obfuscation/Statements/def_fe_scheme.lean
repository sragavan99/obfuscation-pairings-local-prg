module

public import Obfuscation.Defs.FE1.Scheme

/-!
Provenance: new-here — `def:fe-scheme`.
Each quadratic level uses [Wee20] Appendix A.

The native algorithms operate on bit words using the circuit codec.
Setup fixes the selected routing form of `routedNormalForm`, which uses
the one-output constant-zero dummy at requested arity zero. Setup also
fixes the public wirings, k = 6d quadratic descriptions and instructions.
The formula fit in `sharingForLayout` uses the shared bound from `lem:formula`. A setup tape issues the public key
and a single functional key. For each level, the four setup matrices are
drawn as ℓ_p-bit words reduced modulo p. `PublicPlan.orderFieldDrawCount`
includes these draws in the exact-field replacement used by `lem:order`.
Encryption spends the prescribed native tape and sends the first-group and
second-group fields at easy coordinates. Decryption recovers the emissions
and uses the aggregate group elements to open powers for the
exponent garbling. The functional key stores the requested arity with the
layout, and decryption returns the corresponding prefix.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1

/-- `def:fe-scheme` specifies native joint issuance, encryption and decryption. -/
def def_fe_scheme : Prop :=
  ∀ (C : Configuration) (I : Instance), C.Valid → C.ValidInstance I →
    let algorithms := feScheme C I
    C.shares I = I.shareCount C.generator C.compression C.constants ∧
    C.matrixSide I = I.matrixWidth C.generator C.compression C.constants ∧
    (∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o)
        (j : def_bits (C.setupPrefixWidth I)),
      ∃ S : SetupPlan C I o,
        prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn j) = some S ∧
        selectedLayout (C.gridLog I) f.val = some S.layout ∧
        ∀ tail : def_bits S.tailWidth,
          let key := S.issue (List.ofFn tail)
          let pk := key.publicKey
          algorithms.setup o (List.ofFn (def_code f)) (List.ofFn j ++ List.ofFn tail) =
            (pk.word, key.word) ∧
          ∀ (x : def_bits I.messageWidth)
              (r : def_bits (pk.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I))),
            ∃ E : EncryptionState C I, ∃ same : E.pk = pk,
              encryptionState pk x (List.ofFn r) = some E ∧
              algorithms.encrypt pk.word x (List.ofFn r) = E.ciphertext.word ∧
              ∃ output : def_bits o,
                decryptKey key (cast (congrArg (fun p : PublicKey C I => Ciphertext C I p.instructions)
                  same) E.ciphertext) = some output ∧
                algorithms.decrypt o key.word E.ciphertext.word = output)

end Obfuscation.Statements

end
