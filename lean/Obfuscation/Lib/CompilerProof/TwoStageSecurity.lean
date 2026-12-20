module

public import Obfuscation.Defs.IO
public import Obfuscation.Lib.CompilerTapeEvaluation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Circuits Cslib.Crypto
open scoped NNReal

private theorem gateCost_literal {n o : ℕ} (word : def_bits o) :
    circuitGateCost (Compiler.literal (n := n) word) = o := by
  simp [Compiler.literal]

private theorem gateCost_resize (n m : ℕ) :
    circuitGateCost (Compiler.resizeCircuit n m) ≤ 1 := by
  unfold Compiler.resizeCircuit
  split
  · simp [Compiler.inputs]
  · simp [gateCost_literal, Circuit.id]

private theorem eval_resize (n m : ℕ) (word : def_bits n) :
    evalCircuit (Compiler.resizeCircuit n m) word = Cslib.BitString.ofList m (List.ofFn word) := by
  funext j
  unfold Compiler.resizeCircuit
  split
  · rename_i hm
    unfold Compiler.inputs
    simp [Cslib.BitString.ofList, List.getD_eq_getElem?_getD, show j.val < n by omega,
      evalCircuit]
  · simp only [evalCircuit, Circuit.eval_comapOutputs, Circuit.eval_append]
    change
      bitsAppend word (evalCircuit (Compiler.literal (n := n) (fun _ : Fin 1 => false)) word)
        (if h' : j.val < n then ⟨j.val, by omega⟩ else Fin.last n) = _
    rw [Compiler.eval_literal]
    simp only [Cslib.BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split
    · rename_i hj
      simp [bitsAppend, Fin.append, Fin.addCases, hj]
    · change Fin.append word (fun _ : Fin 1 => false) (Fin.natAdd n 0) = false
      exact Fin.append_right _ _ _

/-- Once the first stage has chosen a pair and state, the second-stage test can
hardwire that state and the public header, and pad the challenge by copying input
wires and using a single zero gate. -/
private def IOAdversary.fixedTest {O : IOFamily} {lambda : ℕ} (A : IOAdversary O lambda)
    (r : def_bits A.first.coins) :
    let out := A.select r
    def_circuit (codeLength (O lambda out.s out.n out.o).outSize out.n out.o) 1 :=
  let out := A.select r
  let pad := Compiler.resizeCircuit (codeLength (O lambda out.s out.n out.o).outSize out.n out.o)
    A.challengeCap
  A.second.comp ((Compiler.literal out.state).append ((Compiler.literal out.header).append pad))

private theorem IOAdversary.fixedTest_size {O : IOFamily} {lambda : ℕ} (A : IOAdversary O lambda)
    (r : def_bits A.first.coins) : circuitSize (A.fixedTest r) ≤ A.size + 1 := by
  have hfit := A.challengeFits r
  dsimp only at hfit
  have hpad := gateCost_resize
    (codeLength (O lambda (A.select r).s (A.select r).n (A.select r).o).outSize
      (A.select r).n (A.select r).o) A.challengeCap
  simp only [fixedTest, IOAdversary.size, circuitSize_eq_ports_add_gateCost,
    circuitGateCost_comp, circuitGateCost_append, gateCost_literal]
  omega

private theorem IOAdversary.testGame_view {O : IOFamily} {lambda : ℕ}
    (A : IOAdversary O lambda) (b : Bool) :
    testGame A.second (A.view b) =
      (uniformBits A.first.coins).bind fun r =>
        let out := A.select r
        testGame (A.fixedTest r) (IOView (O lambda out.s out.n out.o) (out.pair.select b)) := by
  simp only [testGame, IOAdversary.view, PMF.map_bind, PMF.map_comp, IOAdversary.fixedTest]
  congr 1
  funext r
  congr 1
  funext word
  simp only [Function.comp_apply]
  simp only [evalCircuit, Circuit.eval_comp, Circuit.eval_append]
  rw [show (Compiler.literal (A.select r).state).eval Boolean.interpretation word =
      (A.select r).state from Compiler.eval_literal _ _,
    show (Compiler.literal (A.select r).header).eval Boolean.interpretation word =
      (A.select r).header from Compiler.eval_literal _ _,
    show (Compiler.resizeCircuit _ A.challengeCap).eval Boolean.interpretation word =
      Cslib.BitString.ofList A.challengeCap (List.ofFn word) from eval_resize _ _ _]
/-- Average over the first-stage tape after applying fixed-pair security at each chosen shape. -/
theorem IOAdversary.advantage_le_of_fixedSecurity {O : IOFamily} {lambda : ℕ}
    (A : IOAdversary O lambda) (eps : ℝ≥0)
    (h : ∀ r, let out := A.select r
      IOSecure (O lambda out.s out.n out.o) (A.size + 1) eps) :
    def_adv A.second (A.view false) (A.view true) ≤ eps := by
  rw [def_adv, A.testGame_view, A.testGame_view]
  apply Game.advantage_bind_le_nnreal
  intro r
  dsimp only [IOPair.select, Bool.false_eq_true, ↓reduceIte]
  exact h r (A.select r).pair (A.fixedTest r) (A.fixedTest_size r)

open Filter Asymptotics in
/-- Every shifted natural power is eventually bounded by the exponential test budget. -/
theorem eventually_pow_succ_le_two_pow (d : ℕ) :
    ∃ onset : ℕ, ∀ lambda ≥ onset, (lambda + 1) ^ d ≤ 2 ^ lambda := by
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (isLittleO_pow_exp_pos_mul_atTop d logPos).def (c := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hN' : N ≤ (Nat.ceil N : ℝ) := Nat.le_ceil _
  refine ⟨Nat.ceil N, fun lambda hlambda => ?_⟩
  have hC : (Nat.ceil N : ℝ) ≤ (lambda : ℝ) + 1 := by
    have h0 : (Nat.ceil N : ℝ) ≤ (lambda : ℝ) := by exact_mod_cast hlambda
    linarith
  have hP := hN ((lambda : ℝ) + 1) (hN'.trans hC)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_add, Real.exp_add, mul_one, Real.exp_log (by norm_num),
    ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast] at hP
  have hP' : ((lambda : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ lambda := by
    calc
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ lambda * 2) := hP
      _ = _ := by ring
  exact_mod_cast hP'

/-- An exponential upper bound eventually implies the repository's inverse-power definition. -/
theorem negligibleGap_of_exp {gap : ℕ → ℝ≥0}
    (h : ∃ onset : ℕ, ∀ lambda ≥ onset, gap lambda ≤ (2 : ℝ≥0) ^ (-(lambda : ℝ))) :
    NegligibleGap gap := by
  obtain ⟨N, hN⟩ := h
  intro d
  obtain ⟨M, hM⟩ := eventually_pow_succ_le_two_pow d
  refine ⟨max N M, fun lambda hLambda => (hN lambda ((le_max_left _ _).trans hLambda)).trans ?_⟩
  rw [NNReal.rpow_neg, NNReal.rpow_natCast]
  have hpow : ((lambda : ℝ≥0) + 1) ^ d ≤ (2 : ℝ≥0) ^ lambda := by
    exact_mod_cast hM lambda ((le_max_right _ _).trans hLambda)
  exact inv_anti₀ (by positivity) hpow

/-- A nonnegative polynomial evaluated at a parameter at least two is bounded
by a single power, with the coefficient absorbed into the exponent. -/
theorem poly_eval_le_pow (p : Polynomial ℕ) :
    ∃ e : ℕ, ∀ x : ℕ, 2 ≤ x → p.eval x ≤ x ^ e := by
  refine ⟨p.natDegree + p.eval 1, fun x hx => ?_⟩
  have hsum : p.eval x ≤ p.eval 1 * x ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum (x := x), Polynomial.eval_eq_sum (x := 1)]
    simp only [Polynomial.sum, one_pow, mul_one, Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < x)
      (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hn)))
  have hcoeff : p.eval 1 ≤ x ^ p.eval 1 :=
    (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left hx _)
  exact hsum.trans (by rw [pow_add, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hcoeff)

end Obfuscation
