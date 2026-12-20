module

public import Obfuscation.Defs.FE1.PublicChoices

/-!
Provenance: new-here — checks of `def:fe-scheme` and `lem:fe-selective`.
The checks cover the setup tape block order and the
boundary of the fixed prefix needed by the public wiring compiler.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

/-- An undersized generator output cannot advertise the requested wiring prefix. -/
example (C : Configuration) (I : Instance) (tape : def_bits (C.indexTapeWidth I))
    (tooShort : SPRG.outputLength (C.nativeLength I) C.generator.stretch < C.matrixSide I) :
    C.wiringsFromIndexTape I tape = none := by
  simp [Configuration.wiringsFromIndexTape, Configuration.wiringsFromIndices, Nat.not_le.mpr tooShort]

/-- The wiring compiler accepts a prefix of exactly the available width. -/
example (C : Configuration) (I : Instance) (tape : def_bits (C.indexTapeWidth I))
    (exactWidth : C.matrixSide I = SPRG.outputLength (C.nativeLength I) C.generator.stretch) :
    (C.wiringsFromIndexTape I tape).isSome = true := by
  have fits := Nat.le_of_eq exactWidth
  simp [Configuration.wiringsFromIndexTape, Configuration.wiringsFromIndices, fits]

/-- Each share consumes its own disjoint index-sampler tape block. -/
example (C : Configuration) (I : Instance) (tape : def_bits (C.indexTapeWidth I))
    (share : Fin (C.shares I)) :
    C.indicesFromTape I tape share = (C.nativeGenerator I).idSampler.run Fin.elim0
      (fun j => tape (finProdFinEquiv (share, j))) := rfl

end Obfuscation.FE1

end
