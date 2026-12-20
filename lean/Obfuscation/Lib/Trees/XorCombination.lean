module

public import Obfuscation.Defs.Trees.LeafXor
import Obfuscation.Proofs.lem_first_good
import Obfuscation.Lib.Trees.ProductExpect
import Obfuscation.Lib.LFNProcessing
import Obfuscation.Lib.SPRG.ProjectedWeight
import CslibFrontier.Probability.Uniform

/-!
Outside Lean: `Cslib.Computability.Circuit.Composition` (`Circuit.eval_comp`, `Circuit.eval_append`),
`Cslib.Computability.Circuit.Basic` (`Circuit.eval_wiring`),
`CslibFrontier.Computability.Circuit.Pi` (`Circuit.eval_pi`),
`CslibFrontier.Foundations.Data.BitString.Block` (`BitString.blocksEquiv_symm_apply`),
`CslibFrontier.Foundations.Data.BitString.Sign` (`BitString.bitVal`),
`CslibFrontier.Probability.Product` (`pi_uniformOfFintype`),
`CslibFrontier.Probability.Uniform` (`uniformOfFintype_map_add_right`),
`CslibFrontier.Probability.PMF.Variance` (`expect_const`, `expect_sub`), and Mathlib's
`Fintype.sum_equiv`, `Fintype.sum_prod_type`, `Finset.sum_erase_add`, `Finset.card_erase_of_mem`,
`Bool.add_eq_xor`, and `Function.update_of_ne`.

This file checks the fixed-advice XOR reduction, which also applies to the
one-node generator prefix.
-/

@[expose] public noncomputable section

namespace Obfuscation.Trees

open Cslib Cslib.Circuits Cslib.Probability.PMF
open SPRG (expect_const_mul)
open scoped NNReal

abbrev testAcceptance {w a : ℕ} (D : def_circuit (w + a) 1) (index : def_bits w)
    (output : def_bits a) : ℝ :=
  BitString.bitVal ℝ (evalCircuit D (bitsAppend index output) 0)

/-- The signed gap between one component's output and a uniform word, at a fixed index. -/
def conditionalOutputGap {w a : ℕ} {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (f : def_bits w → Seed → def_bits a) (D : def_circuit (w + a) 1) (I : def_bits w) : ℝ :=
  expect (uniformOfFintype Seed) (fun s => testAcceptance D I (f I s)) - expect (uniformBits a) (testAcceptance D I)

/-- The signed gap of a wordwise XOR with independent seeds and a fixed bundle of indices. -/
def xorBundleGap {h w a : ℕ} {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (f : def_bits w → Seed → def_bits a) (D : def_circuit (h * w + a) 1)
    (indices : Fin h → def_bits w) : ℝ :=
  let test := testAcceptance D (BitString.blocksEquiv.symm indices)
  expect (uniformOfFintype (Fin h → Seed)) (fun seeds => test (∑ u, f (indices u) (seeds u))) -
    expect (uniformBits a) test

/-- The gap is bounded by one because both acceptance probabilities are in the unit interval. -/
theorem abs_xorBundleGap_le_one {h w a : ℕ} {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (f : def_bits w → Seed → def_bits a) (D : def_circuit (h * w + a) 1)
    (indices : Fin h → def_bits w) : |xorBundleGap f D indices| ≤ 1 := by
  have hprob {X : Type} [Fintype X] (p : PMF X) (read : X → Bool) :
      0 ≤ expect p (fun x => BitString.bitVal ℝ (read x)) ∧
        expect p (fun x => BitString.bitVal ℝ (read x)) ≤ 1 := by
    constructor
    · rw [← expect_const p 0]
      exact expect_le p (fun x => by cases read x <;> simp)
    · rw [← expect_const p 1]
      exact expect_le p (fun x => by cases read x <;> simp)
  let read := fun (y : def_bits a) =>
    evalCircuit D (bitsAppend (BitString.blocksEquiv.symm indices) y) 0
  have hreal := hprob (uniformOfFintype (Fin h → Seed))
    (fun seeds => read (∑ u, f (indices u) (seeds u)))
  have hideal := hprob (uniformBits a) read
  change |expect _ (fun (seeds : Fin h → Seed) => BitString.bitVal ℝ (read (∑ u, f (indices u) (seeds u)))) -
    expect _ (fun y => BitString.bitVal ℝ (read y))| ≤ 1
  exact abs_le.mpr ⟨by linarith [hreal.1, hideal.2], by linarith [hreal.2, hideal.1]⟩

private def fixedIndexBundle {h w a : ℕ} (v : Fin h) (indices : Fin h → def_bits w) :
    def_circuit (w + a) (h * w) :=
  Circuit.pi fun j =>
    let (u, b) := finProdFinEquiv.symm j
    if u = v then
      Circuit.wiring Boolean.signature (fun _ => Fin.castAdd a b)
    else constBitCircuit (w + a) (indices u b)

private theorem eval_fixedIndexBundle {h w a : ℕ} (v : Fin h) (indices : Fin h → def_bits w)
    (I : def_bits w) (y : def_bits a) :
    evalCircuit (fixedIndexBundle v indices) (bitsAppend I y) =
      BitString.blocksEquiv.symm (Function.update indices v I) := by
  funext j
  simp only [evalCircuit, fixedIndexBundle, Circuit.eval_pi, BitString.blocksEquiv_symm_apply]
  split
  · rename_i hv
    have hread : Function.update indices v I (finProdFinEquiv.symm j).1 = I := by
      rw [hv, Function.update_self]
    rw [Circuit.eval_wiring, hread]
    exact Fin.append_left I y _
  · rename_i hv
    exact (eval_constBitCircuit _ _ 0).trans (congrFun (Function.update_of_ne hv I indices).symm _)

private theorem gateCost_fixedIndexBundle {h w a : ℕ} (v : Fin h) (indices : Fin h → def_bits w) :
    circuitGateCost (fixedIndexBundle (a := a) v indices) = (h - 1) * w := by
  rw [fixedIndexBundle, circuitGateCost_pi]
  calc
    _ = ∑ j : Fin h × Fin w, if j.1 = v then 0 else 1 := by
      apply Fintype.sum_equiv finProdFinEquiv.symm
      intro j
      dsimp
      split <;> simp_all
    _ = ∑ u : Fin h, ∑ _ : Fin w, if u = v then 0 else 1 := Fintype.sum_prod_type _
    _ = ∑ u ∈ Finset.univ.erase v, w := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
      simp only [↓reduceIte, Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr rfl
      intro u hu
      simp [(Finset.mem_erase.mp hu).1]
    _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ v)]

private def maskedBundleTest {h w a : ℕ} (D : def_circuit (h * w + a) 1) (v : Fin h)
    (indices : Fin h → def_bits w) (mask : def_bits a) : def_circuit (w + a) 1 :=
  D.comp ((fixedIndexBundle v indices).append (lfnFixedNoiseLabels mask))

private theorem maskedBundleTest_size {h w a : ℕ} (D : def_circuit (h * w + a) 1) (v : Fin h)
    (indices : Fin h → def_bits w) (mask : def_bits a) :
    circuitSize (maskedBundleTest D v indices mask) ≤ circuitSize D + 2 * a := by
  simp only [maskedBundleTest, circuitSize_eq_ports_add_gateCost, circuitGateCost_comp,
    circuitGateCost_append, gateCost_fixedIndexBundle]
  have hcost := circuitGateCost_lfnFixedNoiseLabels_le (w := w) mask
  have hpos : 1 ≤ h := Nat.zero_lt_of_lt v.isLt
  have hports := congrArg (· * w) (Nat.sub_add_cancel hpos)
  rw [Nat.add_mul, Nat.one_mul] at hports
  omega

private theorem accept_maskedBundleTest {h w a : ℕ} (D : def_circuit (h * w + a) 1)
    (v : Fin h) (indices : Fin h → def_bits w) (mask : def_bits a)
    (I : def_bits w) (y : def_bits a) :
    testAcceptance (maskedBundleTest D v indices mask) I y =
      testAcceptance D (BitString.blocksEquiv.symm (Function.update indices v I)) (y + mask) := by
  have hlabels : evalCircuit (lfnFixedNoiseLabels mask) (bitsAppend I y) = y + mask := by
    rw [eval_lfnFixedNoiseLabels]
    funext j
    simp only [lfnXor, bitsRight, bitsAppend, Fin.append_right, Pi.add_apply, Bool.add_eq_xor]
  simp only [testAcceptance, maskedBundleTest, evalCircuit, Circuit.eval_comp, Circuit.eval_append]
  have hidx := eval_fixedIndexBundle v indices I y
  change (lfnFixedNoiseLabels mask).eval Boolean.interpretation (bitsAppend I y) = _ at hlabels
  change (fixedIndexBundle v indices).eval Boolean.interpretation (bitsAppend I y) = _ at hidx
  rw [hlabels, hidx]

private theorem expect_uniform_update {h : ℕ} {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (v : Fin h) (score : (Fin h → Seed) → ℝ) :
    expect (uniformOfFintype (Fin h → Seed)) score = expect (uniformOfFintype (Fin h → Seed))
      (fun seeds => expect (uniformOfFintype Seed) (fun s => score (Function.update seeds v s))) := by
  rw [← pi_uniformOfFintype (α := fun _ : Fin h => Seed)]
  exact expect_pi_update _ v score

private theorem xorBundleGap_eq_average {h w a : ℕ} {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (f : def_bits w → Seed → def_bits a) (D : def_circuit (h * w + a) 1)
    (indices : Fin h → def_bits w) (v : Fin h) (I : def_bits w) :
    xorBundleGap f D (Function.update indices v I) =
      expect (uniformOfFintype (Fin h → Seed)) (fun seeds =>
        conditionalOutputGap f
          (maskedBundleTest D v indices (∑ u ∈ Finset.univ.erase v, f (indices u) (seeds u))) I) := by
  let mask (seeds : Fin h → Seed) := ∑ u ∈ Finset.univ.erase v, f (indices u) (seeds u)
  let test := testAcceptance D (BitString.blocksEquiv.symm (Function.update indices v I))
  have hsum (seeds : Fin h → Seed) (s : Seed) :
      (∑ u, f (Function.update indices v I u) (Function.update seeds v s u)) = f I s + mask seeds := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), Function.update_self, Function.update_self, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    rw [Function.update_of_ne (Finset.mem_erase.mp hu).1, Function.update_of_ne (Finset.mem_erase.mp hu).1]
  have hreal : expect (uniformOfFintype (Fin h → Seed))
      (fun seeds => test (∑ u, f (Function.update indices v I u) (seeds u))) =
      expect (uniformOfFintype (Fin h → Seed)) (fun seeds => expect (uniformOfFintype Seed)
        (fun s => testAcceptance (maskedBundleTest D v indices (mask seeds)) I (f I s))) := by
    rw [expect_uniform_update v]
    simp only [hsum, accept_maskedBundleTest, test]
  have hideal (seeds : Fin h → Seed) : expect (uniformBits a)
      (testAcceptance (maskedBundleTest D v indices (mask seeds)) I) = expect (uniformBits a) test := by
    calc
      _ = expect (uniformBits a) (fun y => test (y + mask seeds)) :=
        congrArg (expect (uniformBits a)) (funext (accept_maskedBundleTest D v indices (mask seeds) I))
      _ = expect ((uniformBits a).map (fun y => y + mask seeds)) test :=
        (SPRG.expect_pushforward _ _ _).symm
      _ = _ := by
        rw [show (uniformBits a).map (fun y => y + mask seeds) = uniformBits a from
          uniformOfFintype_map_add_right (mask seeds)]
  change _ - expect (uniformBits a) test = expect (uniformOfFintype (Fin h → Seed))
    (fun seeds => conditionalOutputGap f (maskedBundleTest D v indices (mask seeds)) I)
  simp only [conditionalOutputGap, hideal, expect_sub, expect_const]
  rw [hreal]

/-- Fixing the complementary indices and tapes leaves one weighted component test.
Its cost increases by at most two per output bit for the fixed XOR mask. -/
theorem xorBundleGap_weightedCoordinate {h w a : ℕ} {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (f : def_bits w → Seed → def_bits a) (D : def_circuit (h * w + a) 1)
    (law : PMF (def_bits w)) (g : def_bits w → unitInterval) (delta : ℝ≥0)
    (hsecure : ∀ test : def_circuit (w + a) 1, circuitSize test ≤ circuitSize D + 2 * a →
      |expect law (fun I => (g I : ℝ) * conditionalOutputGap f test I)| ≤ (delta : ℝ))
    (indices : Fin h → def_bits w) (v : Fin h) :
    |expect law (fun I => (g I : ℝ) * xorBundleGap f D (Function.update indices v I))| ≤ (delta : ℝ) := by
  simp only [xorBundleGap_eq_average f D indices v, ← expect_const_mul]
  rw [expect_comm]
  exact (abs_expect_le (uniformOfFintype (Fin h → Seed)) (g := fun _ => (delta : ℝ))
    (fun seeds => hsecure _ (maskedBundleTest_size D v indices
      (∑ u ∈ Finset.univ.erase v, f (indices u) (seeds u))))).trans_eq (expect_const _ _)

/-- First-good averaging converts the per-component signed bound to the full XOR gap. -/
theorem xorBundleGap_bound {h w a : ℕ} {Seed : Type} [Fintype Seed] [Nonempty Seed]
    (f : def_bits w → Seed → def_bits a) (D : def_circuit (h * w + a) 1)
    (law : PMF (def_bits w)) (g : def_bits w → unitInterval) (theta : unitInterval) (delta : ℝ≥0)
    (hmass : (theta : ℝ) ≤ expect law (fun I => (g I : ℝ)))
    (hsecure : ∀ test : def_circuit (w + a) 1, circuitSize test ≤ circuitSize D + 2 * a →
      |expect law (fun I => (g I : ℝ) * conditionalOutputGap f test I)| ≤ (delta : ℝ)) :
    |expect (pi (fun _ : Fin h => law)) (xorBundleGap f D)| ≤
      geometricWeight h theta * (delta : ℝ) + (1 - (theta : ℝ)) ^ h := by
  have firstGood := (Obfuscation.lem_first_good.1 h (fun _ => def_bits w) Unit (fun _ => law)
    (PMF.pure ()) theta (fun _ => g) (fun _ => 1) (fun _ => hmass)).2.2.1
  have hbound := (firstGood (fun indices _ => xorBundleGap f D indices) (fun _ => delta)
    (fun indices _ => abs_xorBundleGap_le_one f D indices)
    (fun v indices _ => xorBundleGap_weightedCoordinate f D law g delta hsecure indices v)).2.2
  simpa only [weightedAdviceGap, (show ((1 : unitInterval) : ℝ) = 1 from rfl), one_mul,
    expect_const, ← Finset.sum_mul, geometricWeight] using hbound

end Obfuscation.Trees

end
