module

public import Obfuscation.Lib.FE1.OrderRootCoefficientWidth
public import Obfuscation.Lib.FE1.OrderSelectorCoefficientWidth

/-!
Checks one public scalar coefficient width for every level of the order simulation.
Outside Lean: Lean's finite ordinal equality and natural power monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

def orderFormWidth (C : Configuration) (I : Instance) : ℕ :=
  rootOrderFormWidth C I + selectorOrderFormWidth C I

theorem PublicPlan.orderForm_fits {C : Configuration} {I : Instance} (P : PublicPlan C I)
    (rows : C.Rows I) (data : SharingData (C := C) (I := I))
    (t : Fin C.levels) (q : Fin (P.columns t)) (i : Fin (P.firstWidth t) × Fin (P.secondWidth t)) :
    (P.coefficient rows data t q i).natAbs < 2 ^ orderFormWidth C I := by
  by_cases ht : t.val = 0
  · have hk : 0 < C.levels := ht ▸ t.isLt
    have he : t = (⟨0, hk⟩ : Fin C.levels) := Fin.ext ht
    subst t
    exact (P.rootOrderForm_fits rows data hk q i).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  · rw [show P.coefficient rows data t q i = P.selectionCoefficient t q i by simp [coefficient, ht]]
    exact (P.selectionCoefficient_fits t q i).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

end Obfuscation.FE1

end
