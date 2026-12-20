module

public import Obfuscation.Defs.FE1.SecurityCounts

/-!
Provenance: new-here — `def:fe-scheme` and `lem:fe-selective`.

Setup uses the prefix of its tape to draw one index per share and compiles
exactly the requested output prefix. The count lists evaluate this same
public operation at every index tape. Distinct tapes may give the same
wiring or the same counts. Multiplicity leaves each maximum unchanged.
The plans and their counts depend on the compiled wirings and dimensions,
which are fixed before the function layout, group draws and encryption.
Setup reads only its own tape. Enumeration is used for the count bounds.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.Configuration

variable (C : Configuration) (I : Instance)

theorem levels_pos (valid : C.Valid) : 0 < C.levels :=
  Nat.mul_pos (by decide) valid.1.1

abbrev indexTapeWidth : ℕ := C.shares I * (C.nativeGenerator I).idSampler.coins

def indicesFromTape (tape : def_bits (C.indexTapeWidth I)) :
    Fin (C.shares I) → def_bits (C.nativeGenerator I).indexWidth :=
  fun share => (C.nativeGenerator I).idSampler.run Fin.elim0 (Cslib.BitString.block tape share)

def wiringsFromIndices (indices : Fin (C.shares I) → def_bits (C.nativeGenerator I).indexWidth) :
    Option (C.CompiledWirings I) :=
  if fits : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch then
    some fun share => (C.nativeGenerator I).tapeWiring C.generator.arity C.constants.tapeExponent
      (indices share) fits
  else none

def wiringsFromIndexTape (tape : def_bits (C.indexTapeWidth I)) : Option (C.CompiledWirings I) :=
  C.wiringsFromIndices I (C.indicesFromTape I tape)

def publicPlans (positiveDepth : 0 < C.levels) : List (PublicPlan C I) :=
  (Finset.univ : Finset (def_bits (C.indexTapeWidth I))).toList.filterMap fun tape =>
    (C.wiringsFromIndexTape I tape).map fun wirings =>
      publicPlan C I (C.rows I wirings) positiveDepth

def publicChoices (positiveDepth : 0 < C.levels) : List Theorem.FECounts :=
  (C.publicPlans I positiveDepth).map PublicPlan.toFECounts

def securityCounts (positiveDepth : 0 < C.levels) : SecurityCounts :=
  I.securityCounts C.generator C.compression C.constants (C.publicChoices I positiveDepth)

end Obfuscation.FE1.Configuration

end
