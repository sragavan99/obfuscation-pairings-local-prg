module

public import Obfuscation.Defs.FE1.SharingParameters

/-!
Provenance: new-here — `def:fe-scheme` and the setup paragraph at the start of `sec:fe`.

One configuration supplies the family, pairing implementation and constants
before any FE instance or test is chosen. The group and tape widths use the
bounded implementations. The `h` used by connector sharing is one
less than the number of sampled indices and input shares.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

structure Configuration where
  generator : SPRG.Family
  pairing : def_pairing
  implementation : Theorem.PairingImplementation pairing
  compression : ℚ
  groupExponent : ℕ
  constants : Constants

namespace Configuration

variable (C : Configuration) (I : Instance)

abbrev levels : ℕ := levelCount C.generator
abbrev gridLog : ℕ := I.gridLog C.generator C.compression C.constants
abbrev matrixSide : ℕ := Routing.M (C.gridLog I)
abbrev nativeLength : ℕ := I.nativeLength C.generator C.compression C.constants
abbrev groupW : ℕ := I.groupW C.generator C.compression C.constants
abbrev groupIndex : ℕ :=
  I.groupParameter C.generator C.compression C.constants C.implementation C.groupExponent
abbrev orderBits : ℕ :=
  I.orderBits C.generator C.compression C.constants C.implementation C.groupExponent
abbrev scalarTapeWidth : ℕ :=
  I.drawBits C.generator C.compression C.constants C.implementation C.groupExponent
abbrev sharingIndex : ℕ := I.sharingIndex C.generator C.compression C.constants
abbrev shares : ℕ := C.sharingIndex I + 1
abbrev formulaBound : ℕ := formulaCap (C.scalarTapeWidth I) (C.groupW I)
  (I.shareCount C.generator C.compression C.constants)
abbrev matrixTypes : ℕ :=
  I.outputTypes C.generator C.compression C.constants C.implementation C.groupExponent
abbrev extendedWidth : ℕ := I.messageWidth + ExpGarbling.NB (C.scalarTapeWidth I)
abbrev nativeGenerator := C.generator.atLength (C.nativeLength I)
abbrev seedTapeWidth : ℕ := SPRG.tapeLength (C.nativeLength I) C.constants.tapeExponent
abbrev wiringWidth : ℕ :=
  SPRG.tapeWiringLength (C.nativeLength I) C.generator.arity C.constants.tapeExponent (C.matrixSide I)

def Valid (C : Configuration) : Prop :=
  C.generator.Valid ∧ C.implementation.Valid ∧ 6 ≤ C.groupExponent ∧
    C.generator.costExponent ≤ C.constants.tapeExponent

def ValidInstance (C : Configuration) (I : Instance) : Prop :=
  I.Valid C.generator C.compression C.constants

end Configuration

end Obfuscation.FE1

end
