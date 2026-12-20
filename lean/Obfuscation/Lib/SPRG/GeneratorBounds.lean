module

public import Obfuscation.Lib.CompilerProof.UniformPrimitives
import Obfuscation.Lib.SPRG.GeneratorUniformSupport
import Obfuscation.Lib.SPRG.TapePrefixCircuits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: `CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives`
(`fst'`, `snd'`), `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat`
(`unary_add'`, `unary_mul'`), `CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops`
(`polyBounded`), and `CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial`
(`PolyBounded.add`, `PolyBounded.exists_le`).

This file checks the uniform generator size bound in `rem:prg-from-hypothesis`.
The generator words record the widths in unary so the bound also covers the
input ports.
-/

@[expose] public section

namespace Obfuscation.Theorem

open Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-- A single polynomial-time printer for the unary widths and both codes gives
one exponent bounding the circuit resources at every generator length of at least two. -/
theorem genBounded_of_eventualWords {G : GenFamily} {onset : ℕ} {words : ℕ → Compiler.GeneratorWords}
    (hWords : ComputableInPolyTime words encUnary Compiler.generatorWordsEncoding)
    (hAgree : ∀ k ≥ onset, 2 ≤ k → words k = Compiler.defGenWords (G k)) :
    ∃ sizeExponent : ℕ, ∀ k ≥ 2, GenBounded (G k) sizeExponent := by
  have hExact : ComputableInPolyTime (fun k => Compiler.defGenWords (G k))
      encUnary Compiler.generatorWordsEncoding :=
    computable_of_eventualAgreement (max onset 2) hWords
      (fun k hk => hAgree k ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk))
  have hWiring : ComputableInPolyTime (fun k => (G k).wiringWidth) encUnary encUnary := hExact.fst'
  have hCoins : ComputableInPolyTime (fun k => (G k).sampleWiring.coins) encUnary encUnary := hExact.snd'.fst'
  have hSample : PolyBounded (fun k => (encUnary k).length) (fun k => circuitSize (G k).sampleWiring.circuit) :=
    SPRG.sizeBound_of_code (fun k => (G k).sampleWiring.circuit)
      (unary_add' (const 0) hCoins) hWiring hExact.snd'.snd'.fst'
  have hStep : PolyBounded (fun k => (encUnary k).length) (fun k => circuitSize (G k).step) :=
    SPRG.sizeBound_of_code (fun k => (G k).step)
      (unary_add' hWiring id') (unary_mul' (const 2) id') hExact.snd'.snd'.snd'
  have hSize := ((hWiring.polyBounded.add hCoins.polyBounded).add hSample).add hStep
  obtain ⟨c, d, hBound⟩ := hSize.exists_le
  refine ⟨c + 2 * d, fun k hk => ?_⟩
  have hBase : k + 1 ≤ k ^ 2 := by
    have h := Nat.mul_le_mul_left k hk
    nlinarith only [h, hk]
  have hFactor : c ≤ k ^ c :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hk _)
  have hTotal : (G k).wiringWidth + (G k).sampleWiring.coins +
      circuitSize (G k).sampleWiring.circuit + circuitSize (G k).step ≤ k ^ (c + 2 * d) := calc
    _ ≤ c * (k + 1) ^ d := by simpa only [encUnary_apply, List.length_replicate] using hBound k
    _ ≤ k ^ c * (k ^ 2) ^ d := Nat.mul_le_mul hFactor (Nat.pow_le_pow_left hBase _)
    _ = _ := by rw [← pow_mul, ← pow_add]
  exact ⟨hk, by omega, by omega, by omega, by omega⟩

end Obfuscation.Theorem

end
