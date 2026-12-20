module

public import Obfuscation.Lib.FE1.PublicWorkLevelProducts
import Obfuscation.Lib.FE1.PublicWorkUnits
import Mathlib.Algebra.BigOperators.Fin

/-!
Outside Lean: Mathlib's `Polynomial.eval_eq_sum`,
`Polynomial.le_natDegree_of_ne_zero`, and `Finset.sum_le_sum`,
and Lean's list and array lookup laws.
Checks that each level product job has a gate and register charge bounded
by a fixed polynomial in the common public work unit.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib.Circuits ScalarArithmetic

variable {C : Configuration} {I : Instance}

private theorem firstJobData_length (P : PublicPlan C I) (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions)
    (t : Fin C.levels) {n : ℕ} (A : ProductInput C I n) (j : ℕ) :
    (firstJobData pk t A j).1.pointers.length ≤ 4 * (C.levels + 1) ^ 2 := by
  have bound (i : ℕ) :
      ((pk.instructions.levels t).first[i]?.getD zeroProduct).pointers.length ≤ 4 * (C.levels + 1) ^ 2 := by
    rw [hIns, ← Array.getElem?_toList]
    cases h : (P.instructions.levels t).first.toList[i]? with
    | none => exact Nat.zero_le _
    | some p => exact (correct.2.1 t).2.2.1 p (List.mem_of_getElem? h)
  unfold firstJobData
  split <;> apply bound

private theorem secondJobData_length (P : PublicPlan C I) (correct : P.InstructionsCorrect)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions)
    (t : Fin C.levels) (j : ℕ) :
    (secondJobData pk t j).pointers.length ≤ 4 * (C.levels + 1) ^ 2 := by
  rw [secondJobData, hIns, ← Array.getElem?_toList]
  cases h : (P.instructions.levels t).second.toList[j]? with
  | none => exact Nat.zero_le _
  | some p =>
    cases p with
    | none => exact Nat.zero_le _
    | some data => exact (correct.2.1 t).2.2.2.1 data (List.mem_of_getElem? h)

private theorem eval_bound (p : Polynomial ℕ) (U : ℕ) (hU : 0 < U) :
    p.eval (16 * U ^ 2) ≤ p.eval 16 * U ^ (2 * p.natDegree) := by
  rw [Polynomial.eval_eq_sum (x := 16 * U ^ 2), Polynomial.eval_eq_sum (x := 16)]
  simp only [Polynomial.sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hU (Nat.mul_le_mul_left 2
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj))))

/-- Uniform cost per base product, including the conversion to a scalar word. -/
theorem gateCost_levelProducts_le (valid : C.Valid) (P : PublicPlan C I) (correct : P.InstructionsCorrect)
    (Q : ProductCircuits) (R : ScalarFamily)
    {K degree : ℕ} (hSize : ∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
      circuitSize (R a) ≤ K * (2 * (inputWidth a + outputWidth a) + w + 4) ^ degree)
    (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) (t : Fin C.levels)
    {input n : ℕ} (A : ProductInput C I n) (N : Network input n) :
    let U := publicWorkUnit C I
    (levelProducts Q R pk t A N).gateCost ≤ N.gateCost + baseJobCount pk t *
      (3 * Q.gatePolynomial.eval 16 * U ^ (2 * Q.gatePolynomial.natDegree) + K * (9 * U) ^ degree) := by
  let U := publicWorkUnit C I
  let cost := 3 * Q.gatePolynomial.eval 16 * U ^ (2 * Q.gatePolynomial.natDegree) + K * (9 * U) ^ degree
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have levelBound : C.levels ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have pointers : 4 * (C.levels + 1) ^ 2 ≤ 16 * U ^ 2 := by
    calc
      _ ≤ 4 * (2 * U) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have resource : C.implementation.resources.eval (C.groupIndex I + 1) ≤ U :=
    le_publicWorkUnit (by simp [publicWorkUnits])
  have pairing := valid.2.1.2.2.2.2.2.2.1 (C.groupIndex I)
  have scalar := pairing.2.2.2.1.trans resource
  have hReduce := hSize (powerBParameters (pk.quad t).group 1) _ (pk.quad t).group.order_fits
  change circuitSize (scalarBitCircuit R (pk.quad t).group) ≤
    K * (2 * (1 + C.pairing.scalarLength (C.groupIndex I)) +
      C.pairing.scalarLength (C.groupIndex I) + 4) ^ degree at hReduce
  have hReduce' := (circuitGateCost_le_circuitSize _).trans
    (hReduce.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) degree)) :
      _ ≤ K * (9 * U) ^ degree)
  have localCost (product : BitProduct) (active : Fin n)
      (bound : product.pointers.length ≤ 4 * (C.levels + 1) ^ 2) :
      circuitGateCost (scalarProductJob Q R (pk.quad t).group A.off A.on active A.pointer product).circuit ≤
        cost := by
    have hPoly := Nat.mul_le_mul_left 3 (eval_bound Q.gatePolynomial U hU)
    rw [← Nat.mul_assoc] at hPoly
    exact (gateCost_scalarProductJob_le Q R _ _ _ _ _ _ (bound.trans pointers)).trans
      (Nat.add_le_add hPoly hReduce')
  have jobCost (j : Fin (baseJobCount pk t)) : circuitGateCost (productJobAt Q R pk t A j).circuit ≤ cost := by
    refine Fin.addCases (m := baseFirstJobs pk t) (n := baseSecondJobs pk t) (fun i => ?_) (fun i => ?_) j
    · rw [productJobAt, Fin.addCases_left]
      exact localCost _ _ (firstJobData_length P correct pk hIns t A i.val)
    · rw [productJobAt, Fin.addCases_right]
      exact localCost _ _ (secondJobData_length P correct pk hIns t i.val)
  rw [levelProducts, Network.gateCost_batch]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j : Fin (baseJobCount pk t), cost := Finset.sum_le_sum fun j _ => jobCost j
    _ = baseJobCount pk t * cost := by simp

theorem baseJobCount_le (pk : PublicKey C I) (t : Fin C.levels) :
    baseJobCount pk t ≤ pk.instructions.firstWidth (C := C) (I := I) t +
      pk.instructions.secondWidth (C := C) (I := I) t := by
  apply Nat.add_le_add
  · by_cases h : t.val = 0
    · simp [baseFirstJobs, h]
    · simp only [baseFirstJobs, h, ite_false, InstructionList.firstCount]
      exact (Nat.le_add_right ..).trans (Nat.le_max_right ..)
  · exact (Nat.le_add_right ..).trans (Nat.le_max_right ..)

theorem registerWidth_levelProducts_le (valid : C.Valid) (pk : PublicKey C I) (t : Fin C.levels) (n : ℕ) :
    Network.batchWidth n (C.pairing.scalarLength (C.groupIndex I)) (baseJobCount pk t) ≤
      n + baseJobCount pk t * publicWorkUnit C I := by
  have resource : C.implementation.resources.eval (C.groupIndex I + 1) ≤ publicWorkUnit C I :=
    le_publicWorkUnit (by simp [publicWorkUnits])
  rw [Network.batchWidth_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((valid.2.1.2.2.2.2.2.2.1
    (C.groupIndex I)).2.2.2.1.trans resource)) _

end Obfuscation.FE1.PublicWorkNetwork

end
