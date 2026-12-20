module

public import Obfuscation.Lib.FE1.QuadSimulatorCircuit
public import Obfuscation.Defs.FE1.OrderForward
import Obfuscation.Lib.FE1.OrderQuadCodec

/-!
Checks canonical scalar encodings of fixed public integer forms at a live group
description, with a gate bound in the public coefficient width.
Outside Lean: Mathlib's `Int.natAbs_of_nonneg`, `Int.cast_natCast` and `Int.cast_neg`,
and Lean's natural arithmetic laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

/-- Reduce the absolute value as an unsigned word, then account for the optional negation. -/
def orderFormScalarGates (F : def_pairing) (κ width : ℕ) : ℕ :=
  width + F.gateBound κ + (F.scalarLength κ + width * (22 * (F.scalarLength κ + 1) + 3)) +
    quadProcessorUnit F κ

theorem orderFormScalar_computes {α : Type} {n κ width : ℕ} {F : def_pairing}
    {src : α → def_bits n} (K : QuadProcessor F κ src) (z : ℤ) (fit : z.natAbs < 2 ^ width) :
    K.ScalarComputes (fun x => (z : K.Scalar x)) (orderFormScalarGates F κ width) := by
  let raw := pairingNatWord width z.natAbs
  have hAbs : K.ScalarComputes (fun x => (z.natAbs : K.Scalar x))
      (width + F.gateBound κ + (F.scalarLength κ + width * (22 * (F.scalarLength κ + 1) + 3))) := by
    apply (K.scalarWord (QuadComputes.const raw)).eq_output
    intro x
    simp only [raw, modPDraw, natWord_value fit]
  by_cases hz : 0 ≤ z
  · have heq : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
    have h := hAbs.eq_output (f' := fun x => F.encodeScalar κ (K.desc x) (z : K.Scalar x))
      (fun x => by
        congr 1
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : K.Scalar x)) heq)
    exact h.budget (Nat.le_add_right _ _)
  · have heq : -(z.natAbs : ℤ) = z := by
      have h := Int.natAbs_of_nonneg (show 0 ≤ -z by omega)
      rw [Int.natAbs_neg] at h
      omega
    have h := (K.scalarSub K.scalarZero hAbs).eq_output
      (f' := fun x => F.encodeScalar κ (K.desc x) (z : K.Scalar x))
      (fun x => by
        congr 1
        simpa only [zero_sub, Int.cast_neg, Int.cast_natCast] using
          congrArg (fun z : ℤ => (z : K.Scalar x)) heq)
    simpa only [orderFormScalarGates, Nat.zero_add] using h

/-- Fixed integer coefficients depend on the live description only through their residues. -/
theorem PublicPlan.orderForms_computes {C : Configuration} {I : Instance} {α : Type} {n width : ℕ}
    {src : α → def_bits n} (K : QuadProcessor C.pairing (C.groupIndex I) src)
    (P : PublicPlan C I) (rows : C.Rows I) (data : PublicPlan.SharingData (C := C) (I := I))
    (t : Fin C.levels) (fits : ∀ q i, (P.coefficient rows data t q i).natAbs < 2 ^ width) :
    ∀ q i, K.ScalarComputes (fun x => P.orderForms rows data (K.desc x) t q i)
      (orderFormScalarGates C.pairing (C.groupIndex I) width) :=
  fun q i => orderFormScalar_computes K _ (fits q i)

end Obfuscation.FE1

end
