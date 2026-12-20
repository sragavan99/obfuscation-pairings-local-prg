module

public import Obfuscation.Defs.FE1.Padded
public import Obfuscation.Lib.FE1.OrderSuffixSize
import Obfuscation.Lib.FE1.PRFSecurity
import Obfuscation.Lib.FE1.PublicWorkIssuedKey
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
Checks configuration-fixed polynomial bounds for native functional-key
length and for the scalar setup tail at every issued plan.
Outside Lean: Mathlib's polynomial evaluation laws, natural logarithm and
integer-root inequalities, `Finset.sum_le_sum`, and PMF support equations.
Cslib-frontier supplies support of the uniform law on a finite type.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem Polynomial

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- A linear majorant of the inner scale in the three public parameters. -/
def innerScaleUpper (C : Configuration) : Polynomial ℕ :=
  1 + 2 * (X + Polynomial.C (C.constants.capacityFloor + 32 + levelCount C.generator +
    powerDenominator C.compression + stretchDenominator C.generator))

theorem innerY_le_innerScaleUpper (C : Configuration) (I : Instance) (shape : C.ValidInstance I) :
    I.innerY C.generator C.compression C.constants ≤
      (innerScaleUpper C).eval (I.security + I.messageWidth + I.functionCap) := by
  have hRootDegree : 0 < C.constants.functionRootDegree := by
    have h := shape.2.2.2.2.2.2.2
    unfold minimumRootDegree feMinimumRootDegree at h
    exact lt_of_lt_of_le (by positivity : 0 < 16 * (1 + powerDenominator C.compression) *
      (1 + stretchDenominator C.generator) * (1 + depthCount C.generator)) h
  have hRoot : compilerRootCeil C.constants.functionRootDegree I.functionCap ≤ I.functionCap := by
    have ht := shape.2.2.1
    unfold compilerRootCeil
    rw [ite_eq_right ht.ne']
    have h := Nat.pow_nthRoot_le (n := C.constants.functionRootDegree) (a := I.functionCap - 1)
      (Or.inl hRootDegree.ne')
    have hn : Nat.nthRoot C.constants.functionRootDegree (I.functionCap - 1) ≤ I.functionCap - 1 := by
      by_cases zero : Nat.nthRoot C.constants.functionRootDegree (I.functionCap - 1) = 0
      · simp [zero]
      · have lePow := Nat.pow_le_pow_right (Nat.pos_of_ne_zero zero)
          (show 1 ≤ C.constants.functionRootDegree by omega)
        rw [pow_one] at lePow
        exact lePow.trans h
    omega
  let s := C.constants.capacityFloor + I.security + I.messageWidth + 32 + levelCount C.generator +
    powerDenominator C.compression + stretchDenominator C.generator +
    compilerRootCeil C.constants.functionRootDegree I.functionCap
  have hs : 1 < s := by dsimp [s]; omega
  have hk := Nat.clog_pos (by decide : 1 < (2 : ℕ)) hs
  have hPrev := Nat.pow_pred_clog_lt_self 2 hs
  have hStep : 2 ^ Nat.clog 2 s = 2 * 2 ^ (Nat.clog 2 s - 1) := by
    have he : (Nat.clog 2 s - 1).succ = Nat.clog 2 s := by omega
    rw [← Nat.pow_succ', he]
  change 2 ^ Nat.clog 2 s ≤ _
  rw [hStep]
  simp only [innerScaleUpper, eval_add, eval_mul, eval_X, eval_C, eval_ofNat]
  have hp : 2 ^ (Nat.clog 2 s - 1) < s := hPrev
  have ht : s ≤ (I.security + I.messageWidth + I.functionCap) + (C.constants.capacityFloor +
      32 + levelCount C.generator + powerDenominator C.compression + stretchDenominator C.generator) := by
    dsimp only [s]
    omega
  simp only [eval_one]
  omega

theorem SetupPlan.tailWidth_le_of_dimensions (S : SetupPlan C I o) {bound : ℕ}
    (dims : SuffixGateDimensions S 0 bound) :
    S.tailWidth ≤ C.levels * ((6 + 16 * bound) * bound) := by
  unfold SetupPlan.tailWidth
  calc
    _ ≤ ∑ _ : Fin C.levels, (6 + 16 * bound) * bound := by
      apply Finset.sum_le_sum
      intro t _
      unfold SetupPlan.levelTapeWidth
      apply Nat.mul_le_mul _ dims.tape
      have a := dims.first t
      have b := dims.second t
      dsimp only [SetupPlan.quadScalarCount, PublicPlan.quadScalarCount]
      omega
    _ = _ := by simp [Nat.mul_comm]

theorem issuedKey_length_le_nativeView (S : SetupPlan C I o)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (head : def_bits (C.setupPrefixWidth I))
    (hSetup : prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn head) = some S)
    (tail : def_bits S.tailWidth) {width : ℕ} (fits : NativeViewFits C I width) :
    (S.issue (List.ofFn tail)).word.length ≤ width := by
  let key := S.issue (List.ofFn tail)
  let x : def_bits I.messageWidth := fun _ => false
  let r : def_bits (key.publicKey.instructions.tapeWidth C.pairing (C.groupIndex I) (C.scalarTapeWidth I)) :=
    fun _ => false
  let word := key.publicKey.word ++ key.word ++ encrypt C I key.publicKey.word x (List.ofFn r)
  have member : word ∈ (selectiveWords C I f x).support := by
    unfold selectiveWords
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨head, Cslib.Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    rw [hSetup]
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨tail, Cslib.Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
    apply (PMF.mem_support_map_iff _ _ _).mpr
    exact ⟨r, Cslib.Probability.PMF.mem_support_uniformOfFintype _, rfl⟩
  have bound := fits f x word member
  simp only [word, List.length_append] at bound
  exact Nat.le_trans (by omega : key.word.length ≤ _) bound

/-- Key and setup-tail bounds use the scale of the public padded theorem. -/
theorem exists_paddedSetupBounds (C : Configuration) (valid : C.Valid) (width : Polynomial ℕ)
    (fits : ∀ I, C.ValidInstance I → NativeViewFits C I
      (width.eval (I.innerY C.generator C.compression C.constants))) :
    ∃ keyBound setupTailBound : Polynomial ℕ,
      ∀ I, C.ValidInstance I → ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o)
        (head : def_bits (C.setupPrefixWidth I)) (S : SetupPlan C I o),
        prepareSetup C I o (List.ofFn (def_code f)) (List.ofFn head) = some S →
          let scale := I.security + I.messageWidth + I.functionCap
          S.tailWidth ≤ setupTailBound.eval scale ∧
            ∀ tail : def_bits S.tailWidth, (S.issue (List.ofFn tail)).word.length ≤ keyBound.eval scale := by
  obtain ⟨dim, hDim⟩ := exists_suffixGateDimensions C valid (fun _ => 0) 0 (fun _ _ => Nat.zero_le _)
  let tailPoly : Polynomial ℕ := Polynomial.C C.levels * ((6 + 16 * dim) * dim)
  refine ⟨width.comp (innerScaleUpper C), tailPoly.comp (innerScaleUpper C), ?_⟩
  intro I shape o f head S hS scale
  have dimAt := hDim I shape S (publicWork_prepared_plan f _ hS)
    (publicWork_prepared_instructions valid shape f _ hS)
  have hScale : I.innerY C.generator C.compression C.constants ≤ (innerScaleUpper C).eval scale :=
    innerY_le_innerScaleUpper C I shape
  constructor
  · rw [Polynomial.eval_comp]
    apply le_trans _ (evalNatPolynomial_monotone tailPoly hScale)
    simpa only [tailPoly, eval_mul, eval_add, eval_C, eval_ofNat] using S.tailWidth_le_of_dimensions dimAt
  · intro tail
    rw [Polynomial.eval_comp]
    exact (issuedKey_length_le_nativeView S f head hS tail (fits I shape)).trans
      (evalNatPolynomial_monotone width hScale)

end Obfuscation.FE1

end
