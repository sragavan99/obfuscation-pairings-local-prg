module

public import Obfuscation.Defs.Theorem.GeneratorSupply
import Obfuscation.Lib.SPRG.TapeWiringCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative

/-!
Outside Lean: `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot`
(`ComputableInPolyTime.unary_ceil_rpow`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div`
(`ComputableInPolyTime.unary_div'`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime` (`id'`, `const`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives`
(`comp`, `prod`, `ite_decide`, `of_enc_eq`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative`
(`ComputableInDegree.eq`), its degree bound conversion (`ComputableInDegree.computableInPolyTime`), and
`Mathlib.Algebra.Field.Defs` (`Rat.cast_def`).

This file checks the native seed length, packed tape count and printer on the
finitely many inactive lengths in `rem:prg-from-hypothesis`. Eventual activity
leaves a fixed finite prefix,
whose prescribed circuit descriptions are stored as constants.
-/

@[expose] public section

namespace Obfuscation.Theorem

open Turing.MultiTapeTM

/-- A positive rational exponent has natural numerator and positive denominator,
so the unary rational-power machine computes the rounded native seed length. -/
theorem computable_generatorNativeSeed {compression : ℚ} (hCompression : (compression : ℝ) < 1) :
    ComputableInPolyTime (generatorNativeSeed compression) encUnary encUnary := by
  let exponent : ℚ := 1 - compression
  have hExp : 0 ≤ exponent := by
    apply sub_nonneg.mpr
    exact_mod_cast hCompression.le
  have hNum : 0 ≤ exponent.num := Rat.num_nonneg.mpr hExp
  have hRat : ((exponent.num.toNat : ℕ) : ℝ) / (exponent.den : ℝ) = 1 - (compression : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hNum, ← Rat.cast_def]
    simp only [exponent, Rat.cast_sub, Rat.cast_one]
  exact (ComputableInPolyTime.unary_ceil_rpow exponent.num.toNat exponent.den exponent.den_nz).of_enc_eq
    fun k => by simp only [generatorNativeSeed, hRat]

/-- Compute the number of whole tapes by unary division at the native width. -/
theorem computable_generatorTapeCount (e : ℕ) {compression : ℚ} (hCompression : (compression : ℝ) < 1) :
    ComputableInPolyTime (generatorTapeCount e compression) encUnary encUnary :=
  ComputableInPolyTime.unary_div' ComputableInPolyTime.id'
    ((SPRG.TapeWiring.computable_tapeLength e).comp (computable_generatorNativeSeed hCompression))

/-- A polynomial-time unary-input machine may hardcode arbitrary prescribed answers
at the finitely many lengths below a fixed onset. -/
theorem computable_of_eventualAgreement {β : Type} {encoding : β ↪ List Bool}
    {target printer : ℕ → β} (onset : ℕ)
    (hPrinter : ComputableInPolyTime printer encUnary encoding)
    (hAgree : ∀ k ≥ onset, printer k = target k) :
    ComputableInPolyTime target encUnary encoding := by
  induction onset generalizing printer with
  | zero =>
    exact hPrinter.of_enc_eq fun k => congrArg encoding (hAgree k (Nat.zero_le k)).symm
  | succ onset ih =>
    open ComputableInPolyTime in
    have hMatch : ComputableInPolyTime (fun k : ℕ => decide (k = onset)) encUnary encBool :=
      (ComputableInDegree.eq encUnary).computableInPolyTime.comp (id'.prod (const onset))
    let patched := fun k => if k = onset then target onset else printer k
    have hPatched : ComputableInPolyTime patched encUnary encoding :=
      ComputableInPolyTime.ite_decide hMatch (ComputableInPolyTime.const (target onset)) hPrinter
    apply ih hPatched
    intro k hk
    by_cases h : k = onset
    · simp [patched, h]
    · simpa only [patched, ite_eq_right h] using hAgree k (by omega)

/-- It suffices to print the prescribed circuits beyond an onset. The finite prefix
includes all inactive members, with their prescribed fallback circuits. -/
theorem genUniform_of_eventualPrinter {G : GenFamily} {onset : ℕ} {printer : ℕ → List Bool}
    (hPrinter : ComputableInPolyTime printer encUnary encBits)
    (hAgree : ∀ k ≥ onset, 2 ≤ k → printer k = GenCircuitDescriptions (G k)) : GenUniform G := by
  refine ⟨fun k => GenCircuitDescriptions (G k), ?_, fun _ _ => rfl⟩
  exact computable_of_eventualAgreement (max onset 2) hPrinter
    (fun k hk => hAgree k ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk))

end Obfuscation.Theorem

end
