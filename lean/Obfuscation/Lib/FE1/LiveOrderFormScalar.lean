module

public import Obfuscation.Lib.FE1.OrderFormCircuit
public import Obfuscation.Lib.FE1.RootPowerCircuit

/-!
Outside Lean: Mathlib's `Int.natAbs_of_nonneg`, `Int.natAbs_neg`,
`Int.cast_natCast`, and `Int.cast_neg`, and cslib-frontier's
`BitString.toNat_equivBitVec_eq_equivFin`.
Checks field conversion of a live signed coefficient from the sign and
magnitude bits of its bounded terminal recipe.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling

/-- The bounded reduction of the magnitude and the sign selection. -/
def liveOrderFormScalarCost (F : def_pairing) (κ width signCost magnitudeCost : ℕ) : ℕ :=
  signCost + 2 * (magnitudeCost + rootWordDrawCost F κ width) + quadProcessorUnit F κ + 4 * F.scalarLength κ

/-- A live sign and an unsigned magnitude can be reduced at any encoded group description. -/
theorem liveOrderFormScalar_computes {α : Type} {n κ width signCost magnitudeCost : ℕ} {F : def_pairing}
    {src : α → def_bits n} (K : QuadProcessor F κ src) (z : α → ℤ)
    (magnitude : α → def_bits width) (value : ∀ x, wordValue (magnitude x) = (z x).natAbs)
    (readsSign : QuadComputes src (fun x (_ : Fin 1) => decide (z x < 0)) signCost)
    (readsMagnitude : QuadComputes src magnitude magnitudeCost) :
    K.ScalarComputes (fun x => (z x : K.Scalar x)) (liveOrderFormScalarCost F κ width signCost magnitudeCost) := by
  let c := magnitudeCost + rootWordDrawCost F κ width
  have positive : K.ScalarComputes (fun x => ((z x).natAbs : K.Scalar x)) c := by
    have h := (K.scalarWord readsMagnitude).eq_output
      (f' := fun x => F.encodeScalar κ (K.desc x) ((z x).natAbs : K.Scalar x)) (fun x => by
        have hw := value x
        simp only [wordValue, wordVector, BitString.toNat_equivBitVec_eq_equivFin] at hw
        simp only [modPDraw, hw])
    simpa only [c, rootWordDrawCost, Nat.add_assoc] using h
  have negative := K.scalarSub K.scalarZero positive
  refine ((readsSign.mux negative positive).eq_output (fun x => ?_)).budget ?_
  · by_cases hx : z x < 0
    · have ha : ((z x).natAbs : ℤ) = -(z x) := by
        simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (show 0 ≤ -(z x) by omega)
      have hScalar := congrArg (fun a : ℤ => (a : K.Scalar x)) ha
      simp only [Int.cast_natCast, Int.cast_neg] at hScalar
      simp only [hx, decide_true, ite_true, zero_sub, hScalar, neg_neg]
    · have ha : ((z x).natAbs : ℤ) = z x := Int.natAbs_of_nonneg (Int.not_lt.mp hx)
      have hScalar := congrArg (fun a : ℤ => (a : K.Scalar x)) ha
      simp only [Int.cast_natCast] at hScalar
      simp only [hx, decide_false, Bool.false_eq_true, ite_false, hScalar]
  · unfold liveOrderFormScalarCost
    dsimp only [c, Nat.zero_add]
    omega

end Obfuscation.FE1

end
