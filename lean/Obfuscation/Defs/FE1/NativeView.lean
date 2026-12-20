module

public import Obfuscation.Defs.FE1.Setup
public import Obfuscation.Defs.FE1.Encrypt

/-!
Provenance: new-here — `def:selective-game` and `lem:fe-selective`.

The function and message are fixed before drawing the fair setup prefix, the
tail selected by that prefix and the fair encryption tape selected by the
issued public key. The native view presents the public word, the functional
key and one ciphertext in `FEView` order. The functional key embeds the
public word, so serialization repeats that word. `NativeViewFits` bounds
the support lengths, and `selectiveView` zero-extends to the chosen width.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

def selectiveWords (C : Configuration) (I : Instance) {o : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth) :
    PMF (List Bool) :=
  (uniformBits (C.setupPrefixWidth I)).bind fun setupPrefix =>
    match prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn setupPrefix) with
    | none => PMF.pure []
    | some S =>
      (uniformBits S.tailWidth).bind fun tail =>
        let sk := S.issue (List.ofFn tail)
        let pk := sk.publicKey
        let ellP := C.scalarTapeWidth I
        let width := pk.instructions.tapeWidth C.pairing (C.groupIndex I) ellP
        (uniformBits width).map fun tape => pk.word ++ sk.word ++
          encrypt C I pk.word x (List.ofFn tape)

def NativeViewFits (C : Configuration) (I : Instance) (width : ℕ) : Prop :=
  ∀ {o : ℕ} (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth),
    ∀ word ∈ (selectiveWords C I f x).support, word.length ≤ width

def selectiveView (C : Configuration) (I : Instance) {o : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (width : ℕ) : BitLaw width :=
  (selectiveWords C I f x).map (Cslib.BitString.ofList width)

end Obfuscation.FE1

end
