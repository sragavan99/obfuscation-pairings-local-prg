module

public import Obfuscation.Defs.FE1.Encrypt
public import Obfuscation.Defs.FE1.Setup

/-!
Provenance: new-here — `lem:lengths`.

The lengths bound the actual native words before FE family padding.
The paper gives equalities for its fixed-width fields. The
three framing lengths are measurements of the Lean parameter word,
instruction word and layout frame. The layout frame's measured length
includes the stored requested arity. The public sampler field is part of
each compiled wiring. The tape includes three field masks per omission. The setup
prefix fixes the public plan and the tail width before the remaining setup
coins. The setup witness uses formula fit at the shared bound from `lem:formula`. All
encryption messages and tapes use the resulting widths.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1 ExpGarbling

/-- `lem:lengths` bounds the four native word and tape lengths. -/
def lem_lengths : Prop :=
  ∀ (C : Configuration) (I : Instance), C.Valid → C.ValidInstance I →
    ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o)
      (setupPrefix : def_bits (C.setupPrefixWidth I)),
      let functionWord := List.ofFn (def_code f)
      ∃ S : SetupPlan C I o,
        prepareSetup C I o functionWord (List.ofFn setupPrefix) = some S ∧
        let F := C.pairing
        let κ := C.groupIndex I
        let ellG := F.descriptionLength κ
        let ell₁ := F.elementLength .one κ
        let ell₂ := F.elementLength .two κ
        let ellP := C.scalarTapeWidth I
        let ins := S.plan.instructions
        let counts := ins.lengthChoice F κ (C.rootBlocks I) (C.rootColumns I)
        let M := C.matrixSide I
        let te := emittedTemplates (C.gridLog I) ellP (C.groupW I)
          (C.sharingIndex I) (C.formulaBound I)
        let scalars := AM (C.gridLog I) ellP
        let tapeWidth := ins.tapeWidth F κ ellP
        (∀ level : Fin C.levels, S.plan.columns level = counts.keyColumnsAt M te scalars level) ∧
        tapeWidth ≤ counts.encryptTapeBound I.messageWidth (C.padBits I) (C.shares I)
          (C.matrixTypes I) M (C.seedTapeWidth I) ellP ∧
        ∀ setupTail : def_bits S.tailWidth,
          let tailWord := List.ofFn setupTail
          let issued := setup C I o functionWord (List.ofFn setupPrefix ++ tailWord)
          issued.1.length ≤ counts.publicKeyBound I.word.length ins.word.length (C.shares I)
            (C.wiringWidth I) ellG ell₁ ell₂ ∧
          issued.2.length ≤ counts.functionalKeyBound issued.1.length
            (S.issue tailWord).layoutFrame.length ell₂ ∧
          ∀ (x : def_bits I.messageWidth) (tape : def_bits tapeWidth),
            (encrypt C I issued.1 x (List.ofFn tape)).length ≤
              counts.ciphertextBound (wB ellP) ell₁ ell₂

end Obfuscation.Statements

end
