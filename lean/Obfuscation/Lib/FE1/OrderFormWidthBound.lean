module

public import Obfuscation.Lib.FE1.OrderFormWidth
public import Obfuscation.Lib.FE1.PublicWorkUnits
import Obfuscation.Lib.FE1.PublicWorkDimensionBounds
import Mathlib.Tactic.Ring

/-!
Checks a fixed polynomial in Y for the scalar coefficient width used by
the root and suffix circuits.
Outside Lean: Mathlib's natural polynomial evaluation, addition, multiplication,
and power laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open OpenPower Polynomial

theorem orderFormWidth_le (C : Configuration) (I : Instance) :
    orderFormWidth C I ≤ 7 * publicWorkUnit C I * ((C.matrixSide I) ^ 2 + 1) +
      19 * publicWorkUnit C I + (C.matrixSide I) ^ 2 + C.matrixSide I + 23 := by
  let U := publicWorkUnit C I
  let M := C.matrixSide I
  have hArity : C.generator.arity ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hShares : C.shares I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hLevels : C.levels ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hOrder : C.orderBits I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hTape : C.scalarTapeWidth I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hGroup : C.groupW I ^ 4 ≤ C.scalarTapeWidth I := by
    change C.groupW I ^ 4 ≤ C.implementation.upperOrderCoefficient * C.groupIndex I + 2 * C.groupW I ^ 4
    omega
  have hMask : maskWidth (C.scalarTapeWidth I) (C.groupW I) ≤ 4 * U + 8 := by
    change 2 * C.scalarTapeWidth I + 2 * C.groupW I ^ 4 + 8 ≤ _
    omega
  unfold orderFormWidth rootOrderFormWidth selectorOrderFormWidth
  change (6 * C.generator.arity * (M ^ 2 + 1) + 6 * C.generator.arity + C.shares I +
      2 * maskWidth (C.scalarTapeWidth I) (C.groupW I) + 3) +
    (C.levels * (M ^ 2 + 1) + 4 * C.orderBits I + M ^ 2 + M + 4) ≤ _
  calc
    _ ≤ (6 * U * (M ^ 2 + 1) + 6 * U + U + 2 * (4 * U + 8) + 3) +
        (U * (M ^ 2 + 1) + 4 * U + M ^ 2 + M + 4) := by gcongr
    _ = _ := by dsimp only [U, M]; ring

theorem exists_orderFormWidth_poly (C : Configuration) (valid : C.Valid) :
    ∃ p : Polynomial ℕ, ∀ I, C.ValidInstance I →
      orderFormWidth C I ≤ p.eval (I.innerY C.generator C.compression C.constants) := by
  by_cases h : ∃ I, C.ValidInstance I
  · obtain ⟨I₀, shape₀⟩ := h
    have hc := shape₀.2.2.2.2.2.1
    have floor := shape₀.2.2.2.2.2.2.1
    have hH := shape₀.2.2.2.2.2.2.2
    obtain ⟨du, units⟩ := publicWork_unit_bound C.generator C.compression C.constants.capacityFloor
      C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hc floor valid.2.2.1
    obtain ⟨unit, _, hUnits⟩ := units C.constants.functionRootDegree hH
    let U := Polynomial.monomial du unit
    let M : Polynomial ℕ := Polynomial.X ^ C.constants.functionRootDegree
    refine ⟨Polynomial.C 7 * U * (M ^ 2 + 1) + Polynomial.C 19 * U +
      M ^ 2 + M + Polynomial.C 23, ?_⟩
    intro I shape
    let Y := I.innerY C.generator C.compression C.constants
    have hU : publicWorkUnit C I ≤ U.eval Y := by
      simpa only [U, Polynomial.eval_monomial] using hUnits I shape
    have hM : C.matrixSide I ≤ M.eval Y := by
      simpa only [M, Polynomial.eval_pow, Polynomial.eval_X] using publicWork_matrixSide_le C I shape
    refine (orderFormWidth_le C I).trans ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_one]
    gcongr
  · exact ⟨0, fun I shape => (h ⟨I, shape⟩).elim⟩

end Obfuscation.FE1

end
