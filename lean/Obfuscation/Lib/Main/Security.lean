module

public import Obfuscation.Defs.FE1.Padded
public import Obfuscation.Lib.FE1.SecurityCounts
public import Obfuscation.Statements.thm_compiler
import Obfuscation.Proofs.thm_compiler
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
Outside Lean: CslibFrontier.Crypto.Game (Game.advantage_self and Game.advantage_le_one),
Mathlib.Algebra.Polynomial.Eval.Defs (Polynomial.eval_add and Polynomial.eval_X_pow),
Mathlib.Data.Finset.Lattice.Fold (Finset.le_sup), Mathlib.Basic.NNReal.Defs
(natural casts into nonnegative reals), Mathlib.Tactic.GCongr and Mathlib.Tactic.Ring.

The security composition of the paper's Theorem 1 applies the compiler's
exact comparison counts to the padded FE guarantee at every tier and to the
generator's one-step gap. It uses the public choices of the pinned scheme.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem.MainProof

open Cslib.Crypto
open FE1
open scoped NNReal

private def tierGap (C : MainConstruction) (s : PublicShape) (B : SPRG.Family)
    (c : ℚ) (theta : unitInterval) (epsS epsP : ℝ≥0) : ℝ≥0 :=
  (((Finset.Icc 2 s.inputs).sup (C.feComparisons s B c) : ℕ) : ℝ≥0) * (epsS + epsP) +
    (Finset.Icc 2 s.inputs).sup (C.feStatistics s B c theta)

private def stepGap (C : MainConstruction) (s : PublicShape)
    (theta : unitInterval) (epsS : ℝ≥0) : ℝ≥0 :=
  (C.generatorCopies s : ℝ≥0) * epsS + MainConstruction.badMass theta (C.width s ^ 5)

private theorem compiler_gap_le_main_gap (C : MainConstruction) (s : PublicShape)
    (B : SPRG.Family) (c : ℚ) (theta : unitInterval) (epsS epsP : ℝ≥0)
    (hLoss : C.computationalLoss s B c ≤ 2 ^ (s.inputs ^ 2) * C.lossMajorant.eval (C.width s)) :
    Statements.compilerGap (C.dimensions s) s.inputs (tierGap C s B c theta epsS epsP)
      (stepGap C s theta epsS) ≤ C.gap s B c theta epsS epsP := by
  have hLossCast : (C.computationalLoss s B c : ℝ≥0) ≤
      ((2 ^ (s.inputs ^ 2) * C.lossMajorant.eval (C.width s) : ℕ) : ℝ≥0) := by
    exact_mod_cast hLoss
  have hSource : epsS ≤ epsS + epsP := le_add_of_nonneg_right zero_le
  calc
    _ ≤ Statements.compilerGap (C.dimensions s) s.inputs (tierGap C s B c theta epsS epsP)
        (stepGap C s theta (epsS + epsP)) := by
      unfold Statements.compilerGap stepGap
      gcongr
    _ = (C.computationalLoss s B c : ℝ≥0) * (epsS + epsP) + C.statistics s B c theta := by
      simp only [Statements.compilerGap, tierGap, stepGap, MainConstruction.computationalLoss,
        MainConstruction.statistics, MainConstruction.generatorComparisons, Nat.cast_add,
        Nat.cast_mul]
      ring
    _ ≤ _ := by
      unfold MainConstruction.gap
      gcongr

private theorem one_le_main_gap (C : MainConstruction) (s : PublicShape)
    (B : SPRG.Family) (c : ℚ) (theta : unitInterval) (epsS epsP : ℝ≥0)
    (hInputs : 2 ≤ s.inputs) (hWidth : 0 < C.width s)
    (hCopies : C.width s ^ 5 ≤ C.generatorCopies s)
    (hLoss : C.computationalLoss s B c ≤ 2 ^ (s.inputs ^ 2) * C.lossMajorant.eval (C.width s))
    (hEps : 1 ≤ epsS + epsP) :
    1 ≤ C.gap s B c theta epsS epsP := by
  have hTree : 1 ≤ compilerTreeCount s.inputs := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hInputs
    rw [hi, Nat.add_comm 2 i, compilerTreeCount]
    omega
  have hStep : 1 ≤ (C.dimensions s).stepLoss := by
    unfold CompilerDimensions.stepLoss
    omega
  have hCount : 1 ≤ C.generatorComparisons s :=
    Nat.mul_le_mul hStep hTree
  have hCopyCount : 1 ≤ C.generatorCopies s := (Nat.pow_pos hWidth).trans_le hCopies
  have hTerm : 1 ≤ C.generatorComparisons s * C.generatorCopies s :=
    Nat.mul_le_mul hCount hCopyCount
  have hMajorant : 1 ≤ 2 ^ (s.inputs ^ 2) * C.lossMajorant.eval (C.width s) :=
    hTerm.trans ((Nat.le_add_left _ _).trans hLoss)
  have hCoefficient : (1 : ℝ≥0) ≤
      ((2 ^ (s.inputs ^ 2) * C.lossMajorant.eval (C.width s) : ℕ) : ℝ≥0) := by
    exact_mod_cast hMajorant
  unfold MainConstruction.gap
  calc
    1 = 1 * 1 + 0 := by simp
    _ ≤ _ := add_le_add (mul_le_mul' hCoefficient hEps) zero_le

private theorem prg_secure_at_smaller_cap {m out t t' : ℕ} {A : SPRG.AtLength m out}
    {theta : unitInterval} {eps : ℝ≥0} (h : A.Secure theta t eps) (hCap : t' ≤ t) :
    A.Secure theta t' eps := by
  obtain ⟨weight, hMass, hControl⟩ := h
  exact ⟨weight, hMass, fun D hD => hControl D (hD.trans hCap)⟩

private theorem pairing_overhead_eval (C : MainConstruction) (w : ℕ) :
    C.pairingOverhead.eval w = C.scale.reductionOverhead w + C.feOverhead.eval w := by
  simp only [MainConstruction.pairingOverhead, Polynomial.eval_add, Polynomial.eval_X_pow,
    CompilerScale.reductionOverhead]

private theorem prg_overhead_eval (C : MainConstruction) (w : ℕ) :
    C.prgOverhead.eval w =
      C.scale.reductionOverhead w + C.feOverhead.eval w + C.generatorOverhead.eval w := by
  simp only [MainConstruction.prgOverhead, Polynomial.eval_add, pairing_overhead_eval]

/-- Security of the fixed compiler witness with the actual padded FE views and generator step. -/
theorem secure_from_compiler (C : MainConstruction) (B : SPRG.Family) {F : def_pairing}
    (P : PairingImplementation F) (c : ℚ) (jP : ℕ)
    (hFixed : C.FixedParameters B P c jP) (paddedReserve : Polynomial ℕ) :
    let scheme : Configuration := ⟨B, F, P, c, jP, Constants.ofMain C⟩
    ∀ (valid : scheme.Valid),
      (∀ s i, scheme.ValidInstance (Instance.ofCompiler (C.dimensions s) i)) →
      (∀ s : PublicShape,
        0 < s.security → 0 < s.size → 0 < s.outputs → 2 ≤ s.inputs →
        ∀ i ∈ Finset.Icc 2 s.inputs, C.publicChoices s i =
          scheme.publicChoices (Instance.ofCompiler (C.dimensions s) i) (scheme.levels_pos valid)) →
      PaddedSelectiveGuarantee scheme valid C.fe paddedReserve SecurityCounts.commonError →
      (∀ s : PublicShape, 0 < s.security → 0 < s.outputs → 2 ≤ s.inputs →
        ∀ i ∈ Finset.Icc 2 s.inputs,
          paddedReserve.eval (C.innerY s B c i) ≤ C.feOverhead.eval (C.width s)) →
      ∀ (theta : unitInterval), 0 < (theta : ℝ) →
      (∀ s : PublicShape, 0 < s.security → 0 < s.outputs → 2 ≤ s.inputs →
        ∀ t epsS, (B.atLength (C.generatorNativeLength s)).Secure theta
          (t + C.generatorOverhead.eval (C.width s)) epsS →
        def_gen_secure (C.generator (C.dimensions s).d) t
          ((C.generatorCopies s : ℝ≥0) * epsS + MainConstruction.badMass theta (C.width s ^ 5))) →
      C.SecureFrom B P c jP theta (fun m => (B.atLength m).Secure theta) 1 := by
  intro scheme valid hTier hChoices hPadded hFEReserve theta hMass hGenerator
  obtain ⟨_, _, _, _, _, _, _, _, _, resources, _, _, _, hShapes⟩ := hFixed
  intro s hSecurity hOutputs
  obtain ⟨_, _, _, hCompiler, hSmall⟩ := Obfuscation.thm_compiler C.scale (succinctnessSaving B)
    C.fe C.generator resources s.security s.size s.inputs s.outputs hOutputs
  let O := def_compiler_io C.scale C.fe C.generator s.security s.size s.inputs s.outputs
  have hZero (t : ℕ) (hn : s.inputs ≤ 1) :
      IOSecure (C.obfuscator s.security s.size s.inputs s.outputs) t 0 := by
    intro pair D hD
    change def_adv D (IOView O pair.left) (IOView O pair.right) ≤ 0
    have hView : IOView O pair.left = IOView O pair.right := hSmall hn pair.left pair.right pair.sameEval
    simpa only [hView, def_adv, Game.advantage_self] using (le_rfl : (0 : ℝ≥0) ≤ 0)
  refine ⟨hZero, ?_⟩
  intro t epsS epsP hSources
  rw [one_mul]
  by_cases hn : 2 ≤ s.inputs
  · obtain ⟨⟨hCopies, _⟩, _, _, _, hLoss, _⟩ := hShapes s hSecurity hOutputs hn
    have hWidth : 0 < C.width s := by
      change 0 < C.scale.width s.security s.inputs s.size s.outputs
      unfold CompilerScale.width
      omega
    by_cases hSize : 0 < s.size
    · by_cases hEps : epsS ≤ 1 ∧ epsP ≤ 1
      · let w := C.width s
        let cap := t + C.scale.reductionOverhead w
        let I := compilerInput C.scale s.security s.size s.inputs s.outputs C.fe C.generator
        have hFE : ∀ i, 2 ≤ i → i ≤ s.inputs →
            FESelective (I.feAt i) cap (tierGap C s B c theta epsS epsP) := by
          intro i hLower hUpper
          let instanceAtTier := Instance.ofCompiler (C.dimensions s) i
          have hi : i ∈ Finset.Icc 2 s.inputs := Finset.mem_Icc.mpr ⟨hLower, hUpper⟩
          have hNativeLength : C.outputNativeLength s B c i ∈ C.nativeLengths s B c := by
            simp only [MainConstruction.nativeLengths, ite_eq_left hn]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
          have hGroup : C.groupParameter s P B c jP i ∈ C.groupParameters s P B c jP :=
            Finset.mem_image_of_mem _ hi
          have hReserve := hFEReserve s hSecurity hOutputs hn i hi
          have hPairCap : cap + paddedReserve.eval (C.innerY s B c i) ≤
              t + C.pairingOverhead.eval w := by
            simpa only [pairing_overhead_eval, cap, Nat.add_assoc] using
              Nat.add_le_add_left hReserve cap
          have hPRGCap : cap + paddedReserve.eval (C.innerY s B c i) ≤
              t + C.prgOverhead.eval w := by
            refine hPairCap.trans ?_
            simp only [MainConstruction.prgOverhead, Polynomial.eval_add]
            omega
          have hPrg := prg_secure_at_smaller_cap (hSources.1 _ hNativeLength) hPRGCap
          have hPair : Statements.asm_bilateral F (C.groupParameter s P B c jP i) 2 3 1
              (cap + paddedReserve.eval (C.innerY s B c i)) epsP :=
            fun D hD => hSources.2 _ hGroup D (hD.trans hPairCap)
          have hLocal := (hPadded instanceAtTier (hTier s i)).2 cap theta epsS epsP hMass
            hEps.1 hEps.2 hPrg hPair ((C.dimensions s).levelOutput s.inputs s.outputs i)
          have hCounts := compiler_tier_security_counts C s scheme rfl i (scheme.levels_pos valid)
            (hChoices s hSecurity hSize hOutputs hn i hi)
          have hComparisons : ((C.feComparisons s B c i : ℕ) : ℝ≥0) ≤
              ((Finset.Icc 2 s.inputs).sup (C.feComparisons s B c) : ℕ) := by
            exact_mod_cast Finset.le_sup (f := C.feComparisons s B c) hi
          have hStatistics : C.feStatistics s B c theta i ≤
              (Finset.Icc 2 s.inputs).sup (C.feStatistics s B c theta) :=
            Finset.le_sup hi
          have hGap : (scheme.securityCounts instanceAtTier (scheme.levels_pos valid)).commonError
              (scheme.groupW instanceAtTier) theta epsS epsP ≤ tierGap C s B c theta epsS epsP := by
            unfold SecurityCounts.commonError
            rw [← hCounts.1, ← hCounts.2.2.2 theta]
            unfold tierGap
            gcongr
          intro f x₀ x₁ hSame D hD
          exact (hLocal f x₀ x₁ hSame D hD).trans hGap
        have hGenLength : C.generatorNativeLength s ∈ C.nativeLengths s B c := by
          simp only [MainConstruction.nativeLengths, ite_eq_left hn, Finset.mem_insert_self]
        have hGenCap : cap + C.generatorOverhead.eval w ≤ t + C.prgOverhead.eval w := by
          rw [prg_overhead_eval]
          dsimp only [cap]
          omega
        have hGen := hGenerator s hSecurity hOutputs hn cap epsS
          (prg_secure_at_smaller_cap (hSources.1 _ hGenLength) hGenCap)
        have hSecure := (hCompiler t (tierGap C s B c theta epsS epsP) (stepGap C s theta epsS)
          hFE hGen).2
        have hGap := compiler_gap_le_main_gap C s B c theta epsS epsP hLoss
        intro pair D hD
        exact (hSecure pair.left pair.right pair.sameEval D hD).trans hGap
      · have hLarge : 1 ≤ epsS + epsP := by
          rcases not_and_or.mp hEps with h | h
          · exact (le_of_lt (not_le.mp h)).trans (le_add_of_nonneg_right zero_le)
          · exact (le_of_lt (not_le.mp h)).trans (le_add_of_nonneg_left zero_le)
        have hGap := one_le_main_gap C s B c theta epsS epsP hn hWidth hCopies hLoss hLarge
        intro pair D hD
        exact (Game.advantage_le_one _ _).trans hGap
    · intro pair
      have hPorts := ports_le_circuitSize pair.left.val
      have hCap := pair.left.property
      omega
  · intro pair D hD
    exact (hZero t (by omega) pair D hD).trans zero_le

end Obfuscation.Theorem.MainProof

end
