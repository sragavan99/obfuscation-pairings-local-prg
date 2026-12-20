module

public import Obfuscation.Defs.Trees.LeafXor
public import CslibFrontier.Probability.Uniform
import Obfuscation.Lib.CompilerTapeEvaluation
import Obfuscation.Lib.SPRG.ProjectedWeight
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases

/-!
Sanity checks for the tape convention, lexicographic leaf order, shared bundle XOR,
conditional gaps, the first-good and independent-advice integrals, and node circuits.
Outside Lean: `CslibFrontier.Probability.Uniform` (`uniformOfFintype_map_add_left`),
`CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_apply`,
`uniformOfFintype_pi_map_comp_embedding`, `mem_support_uniformOfFintype`),
`CslibFrontier.Probability.PMF.Variance` (`expect`, `expect_const`),
`CslibFrontier.Probability.Product` (`pi_apply`),
`CslibFrontier.Crypto.Computational.GeneratorXor` (`GeneratorXor.generate`),
cslib's `Circuit.wiring`, and Mathlib's `ENNReal.inv_pow`, `PMF.map_id`, `PMF.mem_support_map_iff`,
`PMF.pure_apply`, `Equiv.funUnique`, `Fintype.sum_equiv`, `Fintype.sum_bool`,
`Fin.sum_univ_two`, `Fin.prod_univ_two` and `Finset.prod_filter`.
-/

@[expose] public noncomputable section

namespace Obfuscation.Trees

open Cslib Cslib.Circuits
open Cslib.Probability.PMF (expect expect_const pi_apply uniformOfFintype uniformOfFintype_apply
  uniformOfFintype_pi_map_comp_embedding mem_support_uniformOfFintype)
open scoped ENNReal

private def labelStep (root : def_bits 2) (branch : Fin 2) : def_bits 2 :=
  fun i => if i.val = 0 then root 1 else decide (branch.val = 1)

-- The first bits of the second and third leaves distinguish the branch order.
example : expand labelStep 2 (fun _ => false) ⟨2, by decide⟩ = false := by decide
example : expand labelStep 2 (fun _ => false) ⟨4, by decide⟩ = true := by decide

private abbrev toy : SPRG.AtLength 1 9 where
  indexWidth := 0
  idSampler := ⟨0, .wiring Boolean.signature Fin.elim0⟩
  wire := fun _ j => ⟨1, fun _ => 0, fun x => (decide (j.val % 2 = 1)) && x 0⟩
  evaluate := fun _ seed j => (decide (j.val % 2 = 1)) && seed 0
  publicCapacity := 0
  publicString := fun _ => []
  seedSampler := ⟨2, .wiring Boolean.signature (fun _ => 1)⟩

private theorem toyTree : TapeTree toy 2 2 :=
  ⟨⟨by simp [toy], by decide, by decide⟩, by decide, by decide⟩

private def toyRoot : def_bits (SPRG.tapeLength 1 2) :=
  fun j => decide (j.val = 1)

example : toyTree.leafStream 0 Fin.elim0 toyRoot = toyRoot := by
  funext i
  rfl

-- The root's second bit is read through the seed sampler, then interpreted in child order.
example : toyTree.children Fin.elim0 toyRoot 1 ⟨1, by decide⟩ = true := by decide
example : toyTree.children Fin.elim0 toyRoot 1 ⟨0, by decide⟩ = false := by decide

-- Two equal component streams cancel at a bit that is true for one component.
example : toyTree.xorLeafPrefix (h := 1) (a := 2) 1 (by decide)
    (fun _ => Fin.elim0) (fun _ => toyRoot) 1 = true := by decide
example : toyTree.xorLeafPrefix (h := 2) (a := 2) 1 (by decide)
    (fun _ => Fin.elim0) (fun _ => toyRoot) 1 = false := by decide

private abbrev toyWiringWidth := SPRG.tapeWiringLength 1 1 2 8

private def toyRun : def_circuit (toyWiringWidth + 4) 8 :=
  .wiring Boolean.signature fun j =>
    if j.val % 2 = 1 then Fin.natAdd toyWiringWidth (1 : Fin 4) else ⟨0, by decide⟩

private def toyCircuits : NodeCircuits toyTree 1 where
  compile := Compiler.literal (toy.tapeWiring 1 2 Fin.elim0 toyTree.childrenFit)
  run := toyRun
  compileCorrect := by
    intro I _
    have hI : (I : def_bits 0) = Fin.elim0 :=
      Subsingleton.elim (I : def_bits 0) (Fin.elim0 : def_bits 0)
    subst I
    exact Compiler.eval_literal _ _
  runCorrect := by
    intro I _ tape
    have hI : (I : def_bits 0) = Fin.elim0 :=
      Subsingleton.elim (I : def_bits 0) (Fin.elim0 : def_bits 0)
    subst I
    funext j
    fin_cases j <;> rfl

-- The literal compiled word supplies the common zero bit; the circuit reads
-- the tape's second bit on odd outputs. Only the two-copy charge pays for a node run.
example : toyCircuits.processing 0 1 = 0 ∧ toyCircuits.processing 1 1 = 110 ∧
    toyCircuits.processing 1 2 = 169 := by decide

private theorem toyIndexSupported : (Fin.elim0 : def_bits 0) ∈ toy.indexLaw.support := by
  change Fin.elim0 ∈ ((uniformBits 0).map (toy.idSampler.run Fin.elim0)).support
  exact (PMF.mem_support_map_iff _ _ _).mpr
    ⟨Fin.elim0, mem_support_uniformOfFintype _, Subsingleton.elim _ _⟩

-- Constant circuits for the wrong compiled word or the wrong node output cannot
-- inhabit the corresponding correctness fields, even with the right widths.
example : (¬ ∃ P : NodeCircuits toyTree 1, P.compile = Compiler.literal (fun _ => true)) ∧
    (¬ ∃ P : NodeCircuits toyTree 1, P.run = Compiler.literal (fun _ => false)) := by
  constructor
  · rintro ⟨P, hP⟩
    have h := P.compileCorrect Fin.elim0 toyIndexSupported
    rw [hP, Compiler.eval_literal] at h
    have hBit := congrFun h (⟨0, by decide⟩ : Fin toyWiringWidth)
    change true = false at hBit
    cases hBit
  · rintro ⟨P, hP⟩
    have h := P.runCorrect Fin.elim0 toyIndexSupported toyRoot
    rw [hP, Compiler.eval_literal] at h
    have hBit := congrFun h (1 : Fin 8)
    change false = true at hBit
    cases hBit

private theorem fairBitMean {n : ℕ} (j : Fin n) :
    expect (uniformBits n) (fun bits => BitString.bitVal ℝ (bits j)) = 1 / 2 := by
  let pick : Fin 1 ↪ Fin n := ⟨fun _ => j, by intro i k _; exact Subsingleton.elim i k⟩
  let read := Equiv.funUnique (Fin 1) Bool
  calc
    _ = expect ((uniformBits n).map (fun bits i => bits (pick i)))
        (fun bits => BitString.bitVal ℝ (bits 0)) := (SPRG.expect_pushforward _ _ _).symm
    _ = expect (uniformBits 1) (fun bits => BitString.bitVal ℝ (bits 0)) := by
      rw [uniformBits, uniformOfFintype_pi_map_comp_embedding pick]
      rfl
    _ = expect (uniformOfFintype Bool) (BitString.bitVal ℝ) := by
      simp only [expect, uniformBits, uniformOfFintype_apply]
      rw [Fintype.card_congr read]
      exact Fintype.sum_equiv read _ _ (fun _ => rfl)
    _ = _ := by norm_num [expect, uniformOfFintype_apply, Fintype.sum_bool]

private def readPrefix : def_circuit (0 + 1) 1 := .wiring Boolean.signature (fun _ => 0)

-- Height zero exposes a fair root bit. After one step this prefix is always zero,
-- yielding a negative real-minus-ideal gap.
example : toyTree.conditionalGap 0 (a := 1) (by decide) readPrefix Fin.elim0 = 0 ∧
    toyTree.conditionalGap 1 (a := 1) (by decide) readPrefix Fin.elim0 = -(1 / 2 : ℝ) := by
  constructor
  · change expect (uniformBits 4) (fun root => BitString.bitVal ℝ (root 0)) -
      expect (uniformBits 1) (fun bits => BitString.bitVal ℝ (bits 0)) = 0
    rw [fairBitMean, fairBitMean, sub_self]
  · change expect (uniformBits 4) (fun _ => (0 : ℝ)) -
      expect (uniformBits 1) (fun bits => BitString.bitVal ℝ (bits 0)) = -(1 / 2 : ℝ)
    rw [expect_const, fairBitMean, zero_sub]

private abbrev gated : SPRG.AtLength 1 9 where
  indexWidth := 1
  idSampler := ⟨1, .wiring Boolean.signature (fun _ => 0)⟩
  wire := fun I j => ⟨1, fun _ => 0, fun x => (decide (j.val % 2 = 1)) && I 0 && x 0⟩
  evaluate := fun I seed j => (decide (j.val % 2 = 1)) && I 0 && seed 0
  publicCapacity := 0
  publicString := fun _ => []
  seedSampler := toy.seedSampler

private theorem gatedTree : TapeTree gated 2 2 :=
  ⟨⟨fun _ _ => (by decide : 0 ≤ SPRG.tapeLength 1 2), by decide, by decide⟩, by decide, by decide⟩

private theorem gated_indexLaw : gated.indexLaw = uniformBits 1 := by
  change (uniformBits 1).map (gated.idSampler.run Fin.elim0) = _
  have h : gated.idSampler.run Fin.elim0 = id := by
    funext r j
    rw [Subsingleton.elim j 0]
    rfl
  rw [h, PMF.map_id]

private def selectedIndex (component : Fin 2) : Fin 2 → def_bits 1 :=
  fun j _ => j == component

private def selectedRoot (component : Fin 2) : Fin 2 → def_bits 4 :=
  fun j b => j == component && b.val == 1

-- Both mixed tuples have probability 1/4; copying one index to both coordinates
-- would remove these outcomes.
example : indexBundleLaw gated 2 (selectedIndex 0) = (1 / 4 : ℝ≥0∞) ∧
    indexBundleLaw gated 2 (selectedIndex 1) = (1 / 4 : ℝ≥0∞) := by
  norm_num [indexBundleLaw, pi_apply, Fin.prod_univ_two, gated_indexLaw, uniformBits,
    uniformOfFintype_apply, Fintype.card_fun]
  rw [← ENNReal.inv_pow]
  norm_num

-- Swapping just the active index or just its root changes the stream; swapping
-- both preserves it. Each component must use its own index and its own root.
example : gatedTree.xorLeafPrefix (a := 2) 1 (by decide) (selectedIndex 0) (selectedRoot 0) 1 = true ∧
    gatedTree.xorLeafPrefix (a := 2) 1 (by decide) (selectedIndex 1) (selectedRoot 0) 1 = false ∧
    gatedTree.xorLeafPrefix (a := 2) 1 (by decide) (selectedIndex 1) (selectedRoot 1) 1 = true := by
  decide

private def forestWord : def_bits 4 := fun b => b.val == 1

private def forestRoots : Fin 2 → Fin 1 → def_bits 4 := fun draw _ => selectedRoot 0 draw

private def bundle (b : Bool) : Fin 1 → def_bits 1 := fun _ _ => b

-- Under an active shared index, two draws can have different outputs. With an
-- inactive shared index, the same outcome is impossible for every root tuple.
example : forestWord ∈ (gatedTree.xorForestLaw (a := 2) 1 2 (by decide) (bundle true)).support ∧
    forestWord ∉ (gatedTree.xorForestLaw (a := 2) 1 2 (by decide) (bundle false)).support := by
  simp only [TapeTree.xorForestLaw, PMF.mem_support_map_iff]
  constructor
  · refine ⟨forestRoots, mem_support_uniformOfFintype _, ?_⟩
    ext j
    fin_cases j <;> rfl
  · rintro ⟨roots, _, hWord⟩
    have hBit := congrFun hWord (1 : Fin 4)
    change false = true at hBit
    cases hBit

private def readForest : def_circuit (1 * 1 + 2 * 1) 1 :=
  ⟨.gate .empty ⟨.and, fun j => .input (if j.val = 0 then 0 else 2)⟩, fun _ => .gate 0⟩

-- The test reads the public index and the first bit of the second draw. Both real
-- prefixes begin at zero, while the ideal bit contributes only at the active index.
example : gatedTree.xorForestGap (a := 1) 1 2 (by decide) readForest (bundle false) = 0 ∧
    gatedTree.xorForestGap (a := 1) 1 2 (by decide) readForest (bundle true) = -(1 / 2 : ℝ) := by
  constructor
  · change expect _ (fun _ => (0 : ℝ)) - expect (uniformBits 2) (fun _ => (0 : ℝ)) = 0
    rw [expect_const, expect_const, sub_self]
  · dsimp only [TapeTree.xorForestGap, TapeTree.xorForestLaw]
    rw [SPRG.expect_pushforward]
    change expect (uniformOfFintype (Fin 2 → Fin 1 → def_bits 4)) (fun _ => (0 : ℝ)) -
      expect (uniformBits 2) (fun bits => BitString.bitVal ℝ (bits 1)) = -(1 / 2 : ℝ)
    rw [expect_const, fairBitMean, zero_sub]

private def half : unitInterval := ⟨1 / 2, by norm_num⟩

private def coordinateTest (indices : Fin 2 → Bool) (advice : Bool) : ℝ :=
  if indices 0 && advice then if indices 1 then -4 else -2 else 4

-- Averaging coordinate 1 replaces its old false value, preserves coordinate 0,
-- and weights only the true draw. Changing the fixed coordinate reverses the gap.
example :
    coordinateGap (fun _ : Fin 2 => uniformOfFintype Bool) (fun _ b => if b then half else 0)
      coordinateTest 1 (fun j => j == 0) true = -1 ∧
    coordinateGap (fun _ : Fin 2 => uniformOfFintype Bool) (fun _ b => if b then half else 0)
      coordinateTest 1 (fun _ => false) true = 1 := by
  norm_num [coordinateGap, coordinateTest, expect, uniformOfFintype_apply, Fintype.sum_bool,
    half, Function.update]

private def adviceTest (i advice : Bool) : ℝ :=
  if advice then if i then 4 else 0 else if i then -4 else 2

-- The weighted positive and negative advice contributions cancel under the fair
-- advice law. Concentrating that law on true instead leaves the positive term.
example :
    weightedAdviceGap (uniformOfFintype Bool) (uniformOfFintype Bool)
      (fun b => if b then half else 1) adviceTest = 0 ∧
    weightedAdviceGap (uniformOfFintype Bool) (PMF.pure true)
      (fun b => if b then half else 1) adviceTest = 1 := by
  norm_num [weightedAdviceGap, adviceTest, expect, uniformOfFintype_apply, Fintype.sum_bool,
    half, PMF.pure_apply]

example {a : ℕ} (fixed : def_bits a) :
    (uniformBits a).map (fixed + ·) = uniformBits a :=
  Cslib.Probability.PMF.uniformOfFintype_map_add_left fixed

private def bothGood : Fin 2 → unitInterval := fun _ => 1

example : firstGoodWeight bothGood 0 = 1 := by
  norm_num [firstGoodWeight, bothGood, Finset.prod_filter, Fin.prod_univ_two]
example : firstGoodWeight bothGood 1 = 0 := by
  norm_num [firstGoodWeight, bothGood, Finset.prod_filter, Fin.prod_univ_two]
example : noGoodWeight bothGood = 0 := by
  norm_num [noGoodWeight, bothGood, Fin.prod_univ_two]

example : processingCost 2 0 1 9 4 6 10 = 0 := by
  simp [processingCost, internalCount]
example : processingCost 2 1 1 9 4 6 10 = 23 := by
  norm_num [processingCost, internalCount, leafWidth]
example : processingCost 2 2 2 9 4 6 10 = 97 := by
  norm_num [processingCost, internalCount, leafWidth, Fin.sum_univ_two]

-- At half mass, two indices give geometric weight 3/2 and one residual 1/4.
-- With no indices the bound consists entirely of the residual, even at full mass.
example : leafXorBound (⟨1 / 2, by norm_num⟩ : unitInterval) 2 4 (1 / 8) = 1 ∧
    leafXorBound 1 0 4 (1 / 8) = 1 := by
  norm_num [leafXorBound, geometricWeight, Fin.sum_univ_two]

end Obfuscation.Trees

end
