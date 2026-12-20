module

public import Obfuscation.Defs.SPRG.CompiledWiring

/-!
Provenance: new-here — `lem:tape-wiring`.

Every e at least the generator's cost exponent covers the public string, circuit and tape. A single
deterministic polynomial-time algorithm compiles the framed public sampler string
and the first r wire rows from the index, with the two public lengths m and r given
in unary. For every supported index, reading the compiled fields recovers the string
and rows. A second deterministic polynomial-time machine takes unary m, unary r,
the compiled word, a padded tape and an output position within the prefix. Its bit
agrees with the tape generator at that position for every supported index and tape.
Evaluation with the short sampler circuit and the indicated wire rows gives the same
bit. On a uniform padded tape the full tape generator has the original conditional
output law. That encryption uses the short implementation at the large length
is not part of this statement; it is left to the proof of the construction.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.SPRG Turing.MultiTapeTM

/-- `lem:tape-wiring` states polynomial-time compilation and exact evaluation from the compiled fields. -/
def lem_tape_wiring : Prop :=
  ∀ (B : Family), B.Valid → ∀ e, B.costExponent ≤ e →
    (∀ m, 0 < m → (B.atLength m).TapeFits e) ∧
    (∃ compile : ℕ × ℕ × List Bool → List Bool,
      ComputableInPolyTime compile (encProd encUnary (encProd encUnary encBits)) encBits ∧
      ∀ (m r : ℕ), 0 < m → ∀ (hr : r ≤ outputLength m B.stretch),
        let A := B.atLength m
        ∀ I ∈ A.indexLaw.support,
          compile (m, r, List.ofFn I) = List.ofFn (A.tapeWiring B.arity e I hr)) ∧
    (∀ m, 0 < m → let A := B.atLength m
      ∀ I (hq : A.seedSampler.coins ≤ tapeLength m e),
        A.tapeLaw hq I = (A.seedLaw I).map (A.evaluate I)) ∧
    (∃ run : ℕ × ℕ × List Bool × List Bool × ℕ → Bool,
      ComputableInPolyTime run
        (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits encNat)))) encBool ∧
      ∀ (m r : ℕ), 0 < m → ∀ (hr : r ≤ outputLength m B.stretch),
        let A := B.atLength m
        ∀ I ∈ A.indexLaw.support, ∀ (hq : A.seedSampler.coins ≤ tapeLength m e)
          (u : def_bits (tapeLength m e)) (j : Fin r),
          run (m, r, List.ofFn (A.tapeWiring B.arity e I hr), List.ofFn u, j.val) =
            A.tapeEval hq I u (Fin.castLE hr j)) ∧
    ∀ (m r : ℕ) (hm : 0 < m) (hr : r ≤ outputLength m B.stretch),
      let A := B.atLength m
      ∀ I ∈ A.indexLaw.support, ∀ (hq : A.seedSampler.coins ≤ tapeLength m e),
        let word := A.tapeWiring B.arity e I hr
        let publicField := bitsLeft (n := publicFieldLength m e) word
        let tables := bitsRight (n := publicFieldLength m e) word
        unframe publicField = A.publicString I ∧
        (∀ j : Fin r, readSlotRow (d := B.arity) hm tables j = A.wire I (Fin.castLE hr j)) ∧
        ∀ (u : def_bits (tapeLength m e)) (j : Fin r),
          (readSlotRow (d := B.arity) hm tables j).eval (A.seedFromField hq publicField u) =
            A.tapeEval hq I u (Fin.castLE hr j)

end Obfuscation.Statements

end
