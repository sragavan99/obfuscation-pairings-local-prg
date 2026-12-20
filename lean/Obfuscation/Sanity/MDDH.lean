module

public import Obfuscation.Sanity.AsymmetricPairing
public import Obfuscation.Statements.Assumptions.asm_mddh
public import Obfuscation.Statements.Assumptions.asm_bilateral
import CslibFrontier.Computability.Circuit.Boolean.Formula
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public noncomputable section

namespace Obfuscation.Sanity

open Cslib.Circuits Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

private abbrev F := twoElementPairing

private def readBit {width : ℕ} (i : Fin width) : def_circuit width 1 :=
  Circuit.wiring Boolean.signature (fun _ => i)

private theorem uniformSupport {α : Type} [Fintype α] [Nonempty α] (a : α) :
    a ∈ (PMF.uniformOfFintype α).support := by
  simp [PMF.uniformOfFintype]

private theorem emptyInner (M : Matrix (Fin 1) (Fin 0) (ZMod 2)) : M = 0 := by
  ext _ j
  exact Fin.elim0 j

private theorem realZeroLaw (observe : MDDHChallenge F 0 0 1 1 → Bool)
    (h : ∀ M, observe ⟨(), M, 0⟩ = false) :
    ((mddhSample F 0 0 1 1 (uniformMDDHBase F 0 0 1) true).map observe) =
      PMF.pure false := by
  unfold mddhSample mddhResponse
  simp only [↓reduceIte, PMF.map_bind, PMF.map_comp]
  rw [PMF.pure_bind]
  simp [Function.comp_def, h]
  exact PMF.map_const _ false

private theorem idealCanReadOne (observe : MDDHChallenge F 0 0 1 1 → Bool)
    (h : observe ⟨(), 0, fun _ _ => 1⟩ = true) :
    true ∈ ((mddhSample F 0 0 1 1 (uniformMDDHBase F 0 0 1) false).map observe).support := by
  unfold mddhSample mddhResponse
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_bind, PMF.map_comp]
  rw [PMF.pure_bind]
  refine (PMF.mem_support_bind_iff _ _ true).mpr ⟨0, uniformSupport 0, ?_⟩
  rw [PMF.mem_support_map_iff]
  exact ⟨fun _ _ => 1, uniformSupport _, h⟩

private theorem refuteZeroGap {m t : ℕ} (D : def_circuit m 1) {X Y : BitLaw m}
    (hD : def_test t D) (real : testGame D X = PMF.pure false)
    (ideal : true ∈ (testGame D Y).support) : ¬ def_indist t 0 X Y := by
  intro secure
  have gap := secure D hD
  rw [def_adv, real, Game.advantage_comm, Game.advantage_pure_false] at gap
  have nonzero := (PMF.mem_support_iff _ _).mp ideal
  exact not_lt_of_ge gap (ENNReal.toNNReal_pos nonzero (PMF.apply_ne_top _ _))

/-- The uniform one-sided challenge has description, empty base, then a response element. -/
private def readSingleResponse : def_circuit (mddhLength F 0 .one 0 1 1) 1 :=
  readBit (width := 4) 2

private theorem realSingleResponse :
    testGame readSingleResponse (mddhLaw F 0 .one 0 1 1 true) = PMF.pure false := by
  simp only [testGame, mddhLaw, PMF.map_comp]
  apply realZeroLaw
  intro M
  rw [emptyInner M]
  decide

-- asm:mddh. Over a zero-column base the real response is zero on every tape.
example : testGame readSingleResponse (mddhLaw F 0 .one 0 1 1 true) = PMF.pure false :=
  realSingleResponse

-- The four input ports and one output incidence give the projection size six.
example : ¬ Statements.asm_mddh F 0 .one 0 1 1 6 0 := by
  apply refuteZeroGap readSingleResponse (by change circuitSize readSingleResponse ≤ 6; decide)
    realSingleResponse
  simp only [testGame, mddhLaw, PMF.map_comp]
  exact idealCanReadOne _ (by decide)

-- asm:bilateral. The second-source response represents the same scalar as the first.
example :
    encodeBilateralChallenge F 0 1 1 1 ⟨(), 0, fun _ _ => 1⟩ =
      (![false, true, false, false, true, false, false,
        true, true, false, true, true, false] : def_bits 13) := by
  funext i
  exact (show ∀ j : Fin 13,
    encodeBilateralChallenge F 0 1 1 1 ⟨(), 0, fun _ _ => 1⟩ j =
      (![false, true, false, false, true, false, false,
        true, true, false, true, true, false] : def_bits 13) j from
      by intro j; fin_cases j <;> decide) i

private def readBilateralSecond : def_circuit (bilateralLength F 0 0 1 1) 1 :=
  readBit (width := 7) 5

private theorem realBilateralResponse :
    testGame readBilateralSecond (bilateralLaw F 0 0 1 1 true) = PMF.pure false := by
  simp only [testGame, bilateralLaw, PMF.map_comp]
  apply realZeroLaw
  intro M
  rw [emptyInner M]
  decide

-- Reusing the zero base in place of the second response would erase this gap.
example : ¬ Statements.asm_bilateral F 0 0 1 1 9 0 := by
  apply refuteZeroGap readBilateralSecond (by change circuitSize readBilateralSecond ≤ 9; decide)
    realBilateralResponse
  simp only [testGame, bilateralLaw, PMF.map_comp]
  exact idealCanReadOne _ (by decide)

private def ternaryChallenge : MDDHChallenge threeElementPairing 0 1 2 1 :=
  ⟨(), fun i _ => ![1, 2] i, fun i _ => ![2, 0] i⟩

-- The response in the second source uses the seven-bit words at the end of the challenge.
example : bitsRight (n := 10) (bitsRight (n := 25)
    (encodeBilateralChallenge threeElementPairing 0 1 2 1 ternaryChallenge)) =
      bitsAppend (threeElementPairing.encode .two 0 () 2)
        (threeElementPairing.encode .two 0 () 0) := by
  funext i
  fin_cases i <;> decide

-- The one-Lin test budget includes the 49 challenge ports and the comparison on five-bit targets.
example : bilateralLength threeElementPairing 0 1 2 1 = 49 ∧
    bilateralOneLinBudget threeElementPairing 0 = 1441 := by decide

private abbrev TernaryColumn := Matrix (Fin 2) (Fin 1) (threeElementPairing.Scalar 0 ())

private abbrev ternaryElementLength (s : PairingSide) := threeElementPairing.elementLength s 0

-- Read the description, row i of the first-source base and row j of the second-source response.
private def oneLinPairInputs (i j : Fin 2) :
    Fin (threeElementPairing.descriptionLength 0 +
      (ternaryElementLength .one + ternaryElementLength .two)) →
    Fin (bilateralLength threeElementPairing 0 1 2 1) :=
  let descWidth := threeElementPairing.descriptionLength 0
  let firstMatrix := groupMatrixLength threeElementPairing 0 .one 2 1
  let secondMatrix := groupMatrixLength threeElementPairing 0 .two 2 1
  let bothMatrices := firstMatrix + secondMatrix
  Fin.append (Fin.castAdd (bothMatrices + bothMatrices)) (Fin.append
    (fun bit : Fin (ternaryElementLength .one) =>
      Fin.natAdd descWidth (Fin.castAdd bothMatrices (Fin.castAdd secondMatrix
        (finProdFinEquiv (finProdFinEquiv (i, (0 : Fin 1)), bit)))))
    (fun bit : Fin (ternaryElementLength .two) =>
      Fin.natAdd descWidth (Fin.natAdd bothMatrices (Fin.natAdd firstMatrix
        (finProdFinEquiv (finProdFinEquiv (j, (0 : Fin 1)), bit))))))

private def targetEquality :
    Formula Boolean.signature (ternaryElementLength .target + ternaryElementLength .target) :=
  let width := ternaryElementLength .target
  Formula.andList ((List.finRange width).map fun i =>
    let left := Formula.input (Fin.castAdd width i)
    let right := Formula.input (Fin.natAdd width i)
    (left.and right).or (left.not.and right.not))

-- Compare e([M₀]₁, [R₁]₂) and e([M₁]₁, [R₀]₂).
private def ternaryOneLinTest : def_circuit (bilateralLength threeElementPairing 0 1 2 1) 1 :=
  targetEquality.toCircuit.comp
    (((threeElementPairing.pairCircuit 0).mapInputs (oneLinPairInputs 0 1)).append
      ((threeElementPairing.pairCircuit 0).mapInputs (oneLinPairInputs 1 0)))

private theorem ternaryOneLinTest_size :
    circuitSize ternaryOneLinTest ≤ bilateralOneLinBudget threeElementPairing 0 := by
  decide +kernel

private theorem eval_targetEquality (u v : def_bits (ternaryElementLength .target)) :
    targetEquality.eval Boolean.interpretation (bitsAppend u v) = decide (u = v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [targetEquality, Formula.eval_andList, List.all_map, List.all_eq_true,
    Function.comp_apply, Formula.eval_or, Formula.eval_and, Formula.eval_not, Formula.eval_input,
    Fin.append_left, Fin.append_right, List.mem_finRange, true_implies, decide_eq_true_eq, funext_iff]
  exact forall_congr' fun i => by cases u i <;> cases v i <;> decide

private theorem read_oneLinPairInputs (M R : TernaryColumn) (i j : Fin 2) :
    encodeBilateralChallenge threeElementPairing 0 1 2 1 ⟨(), M, R⟩ ∘ oneLinPairInputs i j =
      bitsAppend (threeElementPairing.encodeDesc 0 ())
        (bitsAppend
          (threeElementPairing.encode .one 0 () (bracketElement threeElementPairing .one 0 () (M i 0)))
          (threeElementPairing.encode .two 0 () (bracketElement threeElementPairing .two 0 () (R j 0)))) := by
  funext port
  fin_cases i <;> fin_cases j <;> fin_cases port <;> rfl

private theorem eval_ternaryOneLinTest (M R : TernaryColumn) :
    evalCircuit ternaryOneLinTest (encodeBilateralChallenge threeElementPairing 0 1 2 1 ⟨(), M, R⟩) 0 =
      decide (M 0 0 * R 1 0 = M 1 0 * R 0 0) := by
  have pairing (a b : threeElementPairing.Scalar 0 ()) :=
    (threeElementPairing.pairCorrect 0 () (bracketElement threeElementPairing .one 0 () a)
      (bracketElement threeElementPairing .two 0 () b)).trans
      (congrArg (threeElementPairing.encode .target 0 ())
        (pair_bracketElement threeElementPairing 0 () a b))
  unfold ternaryOneLinTest evalCircuit
  rw [Circuit.eval_comp, Formula.eval_toCircuit, Circuit.eval_append,
    Circuit.eval_mapInputs, Circuit.eval_mapInputs, read_oneLinPairInputs, read_oneLinPairInputs]
  have evaluated := congrArg₂
    (fun left right => targetEquality.eval Boolean.interpretation (bitsAppend left right))
    (pairing (M 0 0) (R 1 0)) (pairing (M 1 0) (R 0 0))
  refine evaluated.trans ((eval_targetEquality _ _).trans ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ((threeElementPairing.format 0).encode_injective .target ()).eq_iff.trans
    (bracketElement_injective threeElementPairing .target 0 ()).eq_iff

private theorem eval_ternaryOneLinTest_real (M : TernaryColumn)
    (S : Matrix (Fin 1) (Fin 1) (threeElementPairing.Scalar 0 ())) :
    evalCircuit ternaryOneLinTest
      (encodeBilateralChallenge threeElementPairing 0 1 2 1 ⟨(), M, M * S⟩) 0 = true := by
  rw [eval_ternaryOneLinTest, decide_eq_true_eq]
  simp only [Matrix.mul_apply, Fin.sum_univ_one]
  exact mul_left_comm _ _ _

private theorem ternaryOneLinTest_real :
    testGame ternaryOneLinTest (bilateralLaw threeElementPairing 0 1 2 1 true) = PMF.pure true := by
  simp only [testGame, bilateralLaw, PMF.map_comp, mddhSample, PMF.map_bind]
  rw [PMF.pure_bind]
  simp only [mddhResponse, ↓reduceIte, PMF.map_comp, Function.comp_def]
  rw [← PMF.bind_const (uniformMDDHBase threeElementPairing 0 1 2 ()) (PMF.pure true)]
  congr 1
  funext M
  have evaluated := funext (eval_ternaryOneLinTest_real M)
  rw [evaluated]
  exact PMF.map_const _ _

private def equalCrossProducts (sample : TernaryColumn × TernaryColumn) : Bool :=
  decide (sample.1 0 0 * sample.2 1 0 = sample.1 1 0 * sample.2 0 0)

private theorem ternaryOneLinTest_ideal :
    testGame ternaryOneLinTest (bilateralLaw threeElementPairing 0 1 2 1 false) =
      (PMF.uniformOfFintype (TernaryColumn × TernaryColumn)).map equalCrossProducts := by
  rw [← PMF.uniformOfFintype_prod TernaryColumn TernaryColumn]
  simp only [testGame, bilateralLaw, PMF.map_comp, mddhSample, PMF.map_bind]
  rw [PMF.pure_bind]
  simp only [mddhResponse, Bool.false_eq_true, ↓reduceIte, Function.comp_def,
    eval_ternaryOneLinTest, equalCrossProducts, uniformMDDHBase]

-- There are 81 equally likely pairs of columns, of which 48 have unequal cross products.
private theorem ternaryOneLinTest_idealFailure :
    testGame ternaryOneLinTest (bilateralLaw threeElementPairing 0 1 2 1 false) false = 48 / 81 := by
  have allPairs : Fintype.card (TernaryColumn × TernaryColumn) = 81 := by decide +kernel
  have rejectedPairs :
      (Finset.univ.filter fun pair : TernaryColumn × TernaryColumn =>
        false = equalCrossProducts pair).card = 48 := by
    decide +kernel
  rw [ternaryOneLinTest_ideal, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, allPairs, rejectedPairs]
  norm_num [div_eq_mul_inv]

private theorem ternaryOneLinTest_gap :
    def_adv ternaryOneLinTest (bilateralLaw threeElementPairing 0 1 2 1 true)
      (bilateralLaw threeElementPairing 0 1 2 1 false) = 16 / 27 := by
  rw [def_adv, ternaryOneLinTest_real, Game.advantage_pure_true_left,
    Game.failProbability, ternaryOneLinTest_idealFailure]
  norm_num [ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat]

example (eps : ℝ≥0) (small : eps < 3 / 8) :
    ¬ Statements.asm_bilateral threeElementPairing 0 1 2 1
      (bilateralOneLinBudget threeElementPairing 0) eps := by
  intro secure
  have upper := secure ternaryOneLinTest ternaryOneLinTest_size
  rw [ternaryOneLinTest_gap] at upper
  have threshold : (3 / 8 : ℝ≥0) ≤ 16 / 27 := by
    change ((3 / 8 : ℝ≥0) : ℝ) ≤ ((16 / 27 : ℝ≥0) : ℝ)
    norm_num
  exact (not_lt_of_ge upper) (small.trans_le threshold)

end Obfuscation.Sanity

end
