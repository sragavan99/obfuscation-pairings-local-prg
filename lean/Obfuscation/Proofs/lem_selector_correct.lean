module

public import Obfuscation.Statements.lem_selector_correct
public import Obfuscation.Lib.FE1.SelectorDifferenceLaw
public import Obfuscation.Lib.FE1.SelectorReadback
public import Obfuscation.Lib.FE1.SelectorSharesLaw
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
Outside Lean: Mathlib.LinearAlgebra.Matrix.Nondegenerate (Matrix.mulVec_injective_of_det_ne_zero)
and Mathlib's no-zero-divisors law.

Checks lem:selector-correct by the unique zero difference, the repaired weights and payload readback.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Bilinear FE1

theorem lem_selector_correct : Statements.lem_selector_correct := by
  intro r M u v hrM hr F κ old next _ hnext G C tape pk coins pair j sum _
  let base := quadOmittedBase pk coins j
  let digits := privateSumDigits r sum
  let correct := tape.unshift pair digits
  let out := selectorOutput tape base coins.r₁ pair sum.val
  let hi := selectorHighShare base coins.r₁ (tape.masks pair) digits.1
  let lo := selectorLowShare coins.r₁ (tape.masks pair) digits.2
  have hbound : digitBase r ^ 2 < F.order κ next :=
    (digitBase_bounds hr).2.2.trans_lt ((Nat.mul_le_mul_left 4 hrM).trans_lt hnext)
  have hdiff (g : SelectorGuess r) : selectorDifference tape pair sum.val g = 0 ↔ g = correct := by
    rw [selectorDifference_zero_iff_digits tape pair sum g hbound]
    constructor
    · intro h
      simpa only [selectorUnshift_cancel] using congrArg (tape.unshift pair) h
    · rintro rfl
      exact selectorUnshift_cancel tape pair digits
  have flagZero (g : SelectorGuess r) : selectorPayload tape base coins.r₁ pair g (selectorFlagBit F κ) = false :=
    selectorJoinPayload_flag _ _
  have hflag (g : SelectorGuess r) : out g (selectorFlagBit F κ) = 0 ↔ g = correct := by
    let bit := selectorFlagBit F κ
    let a := tape.matrix bit pair.1 g.1
    let b := tape.column bit pair.2 g.2
    have ha := selectorMatrix_det_ne_zero tape bit pair.1 g.1
    have hb := selectorColumn_ne_zero tape bit pair.2 g.2
    have hm : a.mulVec b ≠ 0 := by
      intro hm
      apply hb
      apply Matrix.mulVec_injective_of_det_ne_zero ha
      rw [Matrix.mulVec_zero, hm]
    constructor
    · intro h
      apply (hdiff g).mp
      by_contra hn
      apply hm
      funext i
      have hi' := congrFun h i
      change a.mulVec b i * selectorDifference tape pair sum.val g +
        (if i = 0 then selectorBitValue (selectorPayload tape base coins.r₁ pair g bit) else 0) = 0 at hi'
      rw [show selectorPayload tape base coins.r₁ pair g bit = false from flagZero g] at hi'
      have hz : a.mulVec b i * selectorDifference tape pair sum.val g = 0 := by
        simpa [selectorBitValue] using hi'
      exact (mul_eq_zero.mp hz).resolve_right hn
    · rintro rfl
      funext i
      change _ * selectorDifference tape pair sum.val correct +
        (if i = 0 then selectorBitValue (selectorPayload tape base coins.r₁ pair correct bit) else 0) = 0
      rw [(hdiff correct).mpr rfl, show selectorPayload tape base coins.r₁ pair correct bit = false from
        flagZero correct]
      simp [selectorBitValue]
  have hout (bit : SelectorPayloadBit F κ) (i : Fin 2) : out correct bit i =
      if i = 0 then selectorBitValue (selectorPayload tape base coins.r₁ pair correct bit) else 0 := by
    unfold out selectorOutput selectorMaskedOutput
    rw [(hdiff correct).mpr rfl, mul_zero, zero_add]
  have hpay : selectorPayload tape base coins.r₁ pair correct =
      selectorJoinPayload (selectorWriteShare hi) (selectorWriteShare lo) := by
    have hc : tape.unshift pair correct = digits := selectorUnshift_cancel tape pair digits
    have hhi := congrArg Prod.fst hc
    have hlo := congrArg Prod.snd hc
    change xorSelectorDigit correct.1 (tape.shifts pair).1 = digits.1 at hhi
    change xorSelectorDigit correct.2 (tape.shifts pair).2 = digits.2 at hlo
    simp only [selectorPayload, selectorWrittenHigh, selectorWrittenLow, hhi, hlo, hi, lo]
  have hadd := selectorShares_add pk coins j sum (tape.masks pair)
  refine ⟨hflag, hout, hpay, hadd, ?_⟩
  have hread := selectorRecover_of_outputs next correct out hi lo hflag fun bit => by
    rw [hout bit 0, hpay, ite_eq_left rfl]
  rw [hadd] at hread
  exact hread

end Obfuscation

end
