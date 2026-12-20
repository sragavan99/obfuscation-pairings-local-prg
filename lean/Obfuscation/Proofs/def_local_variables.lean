module

public import Obfuscation.Statements.def_local_variables

/-!
Proof of `def_local_variables`.
Outside Lean: `Mathlib.Logic.Equiv.Fin.Basic` (`finProdFinEquiv_apply_val`,
`finSumFinEquiv_apply_left`, `finSumFinEquiv_apply_right`, `finSuccEquiv_symm_none`,
`finSuccEquiv_symm_some`) and Mathlib's `Equiv.apply_symm_apply`.
-/

@[expose] public section

namespace Obfuscation

open ExpGarbling LocalVariables OpenPower Routing

theorem def_local_variables : Statements.def_local_variables := by
  intro q ellP W hS P0 XLen fits matrix site X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [JLoc, wireVariableCount, wireCoinCount, wireCoinWidth, maskTypeCount, Nat.mul_assoc]
  · simp only [variableCount, wireVariableCount, wireCoinCount, wireCoinWidth, maskTypeCount,
      Nat.mul_assoc, Nat.add_assoc]
  · intro j
    exact ⟨by simp only [assignment, Equiv.apply_symm_apply], rfl⟩
  · intro off typ
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · simp only [assignment, Equiv.apply_symm_apply]
      rfl
    · have code : (offsetEquiv q off).val = (offsetCode off).val := by
        cases off <;> simp [offsetEquiv, offsetCode]
      simp only [middlePosition, Fin.val_succ, localPosition, finSumFinEquiv_apply_left,
        Fin.val_castAdd, wireVariableEquiv, Equiv.trans_apply, finProdFinEquiv_apply_val,
        Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, code]
      ac_rfl
  · intro owner typ
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · simp only [assignment, Equiv.apply_symm_apply, localValue, localShareBit, shareRead,
        ite_true, applyOffset]
    · simp only [middlePosition, Fin.val_succ, localPosition, finSumFinEquiv_apply_right,
        Fin.val_natAdd]
      ac_rfl

end Obfuscation

end
