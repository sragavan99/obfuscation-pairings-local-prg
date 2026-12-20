module

public import Obfuscation.Lib.SPRG.LFNSeedParameters
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Data.Nat.Log

/-!
Outside Lean: `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat`
(`unary_pow`, `unary_add'`, `unary_mul'`, `unary_le'`),
its modules `Nat.Log` (`unary_log_two`), `Nat.Div` (`unary_div_const`, `unary_div'`, `unary_mod'`),
`Nat.Binary` (`binary_two_pow`), and `PolyTime.BitString` (`binary_to_unary_bounded`).
`Mathlib.Data.Nat.Log` supplies `Nat.log2_eq_log_two`.

Polynomial-time computations of the public dimensions,
activity test and seed-address arithmetic, with the seed length in unary.
-/

@[expose] public section

namespace Obfuscation.SPRG.LFNIndex

open Turing.MultiTapeTM ComputableInPolyTime
open Obfuscation.Theorem (lfnActivityOnset lfnScaleBase lfnDimension lfnBucketWidth)
open Obfuscation.SPRG.LFNSeed (scaleLog side seedAddress bucketSize bucketOf cellCoordinate vectorAddress side_eq)

theorem computable_scaleLog (A : ℕ) :
    ComputableInPolyTime (scaleLog A) encUnary encUnary :=
  ((unary_div_const (A + 1)).comp unary_log_two).of_enc_eq
    (fun m => by simp only [scaleLog, Nat.log2_eq_log_two, Function.comp_apply])

theorem computable_scaleBase (A : ℕ) :
    ComputableInPolyTime (lfnScaleBase A) encUnary encUnary := by
  apply binary_to_unary_bounded (binary_two_pow.comp (computable_scaleLog A))
    (unary_add' id' (const 1))
  intro m
  by_cases h : m = 0
  · simp [h, scaleLog]
  · exact ((Nat.le_log2 h).mp (Nat.div_le_self _ _)).trans (Nat.le_succ _)

theorem computable_dimension (A : ℕ) :
    ComputableInPolyTime (lfnDimension A) encUnary encUnary :=
  (unary_pow A).comp (computable_scaleBase A)

theorem computable_bucketWidth (A : ℕ) :
    ComputableInPolyTime (lfnBucketWidth A) encUnary encUnary :=
  (unary_pow (A + 2)).comp (computable_scaleBase A)

theorem computable_side (A : ℕ) : ComputableInPolyTime (side A) encUnary encUnary :=
  ((unary_pow 2).comp (computable_scaleBase A)).of_enc_eq
    (fun m => congrArg encUnary (side_eq A m))

theorem computable_active (A : ℕ) :
    ComputableInPolyTime (fun m => decide (lfnActivityOnset A ≤ m)) encUnary encBool :=
  unary_le' (const (lfnActivityOnset A)) id'

theorem computable_seedAddress {α : Type} {enc : α ↪ List Bool}
    {m i hit : α → ℕ} {column : α → Bool} (A : ℕ)
    (hm : ComputableInPolyTime m enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hh : ComputableInPolyTime hit enc encUnary) (hc : ComputableInPolyTime column enc encBool) :
    ComputableInPolyTime (fun a => seedAddress A (m a) (i a) (hit a) (column a)) enc encUnary := by
  unfold seedAddress vectorAddress bucketOf bucketSize cellCoordinate
  have hside := (computable_side A).comp hm
  have bucket := unary_div' hi (unary_mul' hside hside)
  have sideRemainder := unary_mod' hi hside
  have coordinate := hc.ite sideRemainder (unary_mod' (unary_div' hi hside) hside)
  have columnNumber := ((of_finite (encIn := encBool) (encOut := encUnary) Bool.toNat).comp hc)
  have vectorNumber := unary_add' (unary_add' (unary_mul' bucket (const (2 * A)))
    (unary_mul' (const 2) hh)) columnNumber
  exact unary_add' (unary_add' ((computable_dimension A).comp hm) (unary_mul' vectorNumber hside))
    coordinate

end Obfuscation.SPRG.LFNIndex

end
