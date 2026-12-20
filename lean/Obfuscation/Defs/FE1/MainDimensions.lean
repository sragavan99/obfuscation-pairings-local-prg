module

public import Obfuscation.Defs.FE1.Parameters

/-!
Provenance: new-here — `def:main-obfuscator` and `lem:native-lengths`.

These arithmetic projections use the paper's public shape Ξ and key-bound
polynomial. The BV15 tier circuit sizes are inputs, with inner parameter λ̃
and message width i+λ̃+1. The native length set comprises m_⊕ and the output-matrix native lengths
at k = 6d. The compiler width has gate and saving offsets. Its message
width uses the compiler seed length, and its prefix generator uses the
ceiling native root at that length.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Obfuscation.Theorem

def mainScale (C : Constants) (s : PublicShape) : ℕ :=
  s.security + s.inputs + s.size + s.outputs + (32 + C.capacityFloor)

def mainSecurityExponent (keyBound : Polynomial ℕ) : ℕ :=
  max 16 (keyBound.natDegree + Nat.clog 2 (2 + keyBound.eval 1))

def mainXorCopies (C : Constants) (s : PublicShape) : ℕ :=
  mainScale C s ^ 5

def mainXorLength (B : SPRG.Family) (c : ℚ) (C : Constants) (s : PublicShape) : ℕ :=
  (2 * mainXorCopies C s) ^ constructionExponent B c

def mainLevels (s : PublicShape) : Finset ℕ :=
  Finset.Icc 2 s.inputs

def mainLevelInstance (C : Constants) (keyBound : Polynomial ℕ) (s : PublicShape)
    (i cap : ℕ) : Instance :=
  let mu := mainScale C s ^ mainSecurityExponent keyBound
  ⟨mu, i + mu + 1, cap⟩

def mainNativeLengths (B : SPRG.Family) (c : ℚ) (C : Constants) (keyBound : Polynomial ℕ)
    (s : PublicShape) (levelCap : ℕ → ℕ) : Finset ℕ :=
  if 2 ≤ s.inputs then
    insert (mainXorLength B c C s) ((mainLevels s).image fun i =>
      (mainLevelInstance C keyBound s i (levelCap i)).nativeLength B c C)
  else ∅

end Obfuscation.FE1

end
