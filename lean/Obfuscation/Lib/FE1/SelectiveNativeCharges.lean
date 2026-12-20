module

public import Obfuscation.Defs.FE1.PublicChoices
public import Obfuscation.Lib.FE1.OrderWordChange
public import Obfuscation.Lib.FE1.SelectiveFieldCharges
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `PMF.mem_support_pi_iff`, `PMF.mem_support_map_iff`,
and `Cslib.BitString.block_blocksEquiv_symm`, and Mathlib's finite sums
(`Finset.sum_add_distrib`, `Finset.mul_sum`) and Lean's list map and sum laws.

Checks that the native joint setup and encryption tapes fit the selective
field-operation budget for each supported public index tuple.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Theorem
open scoped Cslib.Probability.PMF

private theorem le_foldl_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) :
    x ≤ l.foldl max a := by
  have init_le : ∀ (xs : List ℕ) (init : ℕ), init ≤ xs.foldl max init := by
    intro xs
    induction xs with
    | nil => exact fun _ => le_rfl
    | cons y ys ih =>
      intro init
      exact (le_max_left init y).trans (ih _)
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact (le_max_right a x).trans (init_le ys _)
    · exact ih hy _

theorem SecurityCounts.prgComparisons_le_max (counts : SecurityCounts) (choice : FECounts)
    (hchoice : choice ∈ counts.choices) : counts.prgComparisons choice ≤ counts.maxPRGComparisons :=
  le_foldl_max_of_mem (List.mem_map_of_mem hchoice) _

theorem SecurityCounts.pairingComparisons_le_max (counts : SecurityCounts) (choice : FECounts)
    (hchoice : choice ∈ counts.choices) : counts.pairingComparisons choice ≤ counts.maxPairingComparisons :=
  le_foldl_max_of_mem (List.mem_map_of_mem hchoice) _

theorem SecurityCounts.combinedComparisons_le_max (counts : SecurityCounts) (choice : FECounts)
    (hchoice : choice ∈ counts.choices) :
    counts.prgComparisons choice + counts.pairingComparisons choice ≤ counts.maxCombinedComparisons := by
  unfold maxCombinedComparisons
  apply le_foldl_max_of_mem
  exact List.mem_map.mpr ⟨choice, hchoice, rfl⟩

theorem SecurityCounts.six_levels_le_twoSidedComparisons (counts : SecurityCounts) (choice : FECounts)
    (hchoice : choice ∈ counts.choices) : 6 * counts.levels ≤ counts.twoSidedComparisons := by
  have hpair : 3 * counts.levels ≤ counts.pairingComparisons choice := by
    unfold pairingComparisons
    omega
  have hsum := counts.combinedComparisons_le_max choice hchoice
  unfold twoSidedComparisons
  omega

theorem SecurityCounts.scaledFieldOperations_le_fieldOperationBound (counts : SecurityCounts)
    (choice : FECounts) (hchoice : choice ∈ counts.choices) {factor : ℕ} (hfactor : factor ≤ 2 ^ 12) :
    factor * counts.fieldOperations choice ≤ counts.fieldOperationBound :=
  Nat.mul_le_mul hfactor (le_foldl_max_of_mem (x := counts.fieldOperations choice) (List.mem_map_of_mem hchoice) 0)

private theorem supportedIndicesFromTape {C : Configuration} {I : Instance}
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hindices : indices ∈ (orderIndexLaw C I).support) :
    ∃ tape : def_bits (C.indexTapeWidth I), C.indicesFromTape I tape = indices := by
  have hs : ∀ i : Fin (C.shares I), ∃ tape : def_bits (C.nativeGenerator I).idSampler.coins,
      (C.nativeGenerator I).idSampler.run Fin.elim0 tape = indices i := by
    intro i
    have h := (PMF.mem_support_pi_iff _ indices).mp hindices i
    change indices i ∈ ((uniformBits _).map ((C.nativeGenerator I).idSampler.run Fin.elim0)).support at h
    obtain ⟨tape, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact ⟨tape, hEq⟩
  choose tapes htape using hs
  refine ⟨Cslib.BitString.blocksEquiv.symm tapes, ?_⟩
  funext i
  simp only [Configuration.indicesFromTape, Cslib.BitString.block_blocksEquiv_symm, htape]

/-- Supported index tuples contribute the same plan that is used by their native game. -/
theorem Configuration.planChoice_mem (C : Configuration) (I : Instance) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hindices : indices ∈ (orderIndexLaw C I).support)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings) :
    (publicPlan C I (C.rows I wirings) hasRoot).toFECounts ∈ (C.securityCounts I hasRoot).choices := by
  obtain ⟨tape, htape⟩ := supportedIndicesFromTape indices hindices
  change _ ∈ (C.publicPlans I hasRoot).map PublicPlan.toFECounts
  apply List.mem_map_of_mem
  unfold Configuration.publicPlans
  refine List.mem_filterMap.mpr ⟨tape, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  simp only [Configuration.wiringsFromIndexTape, htape, hwirings, Option.map_some]

private def selectorFieldBudget (node : SelectionCounts) : ℕ :=
  node.copies * (1 + node.products * node.depthWidth) * (3 + node.columnWidth * node.depthWidth)

/-- The three masks per omission and the independently drawn matrix and column words. -/
def SelectionInstructions.nativeFieldDrawCount (node : SelectionInstructions) (F : def_pairing) (κ : ℕ) : ℕ :=
  3 * node.triples + selectorWeightDrawCount (SelectorPayloadLength F κ)
    node.digitBase node.grids node.matchings

private theorem selectorDraws_le (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :
    node.nativeFieldDrawCount F κ ≤ 16 * selectorFieldBudget (node.counts F κ) := by
  let L := SelectorPayloadLength F κ
  let D := node.digitBase
  let G := node.grids
  let M := node.matchings
  let base := (1 + G * D) * (3 + M * D)
  have hD : 1 ≤ D := Nat.two_pow_pos _
  have hL : 1 ≤ L := by
    change 1 ≤ selectorPayloadLength _ _
    unfold selectorPayloadLength Bilinear.payloadLength
    omega
  have g_le : G ≤ 1 + G * D := by
    have h : G ≤ G * D := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left G hD
    omega
  have m_le : M ≤ 3 + M * D := by
    have h : M ≤ M * D := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left M hD
    omega
  have triples_le : G * M ≤ L * base :=
    (Nat.mul_le_mul g_le m_le).trans (by simpa using Nat.mul_le_mul_right base hL)
  have matrices_le : L * (G * D) ≤ L * base := Nat.mul_le_mul_left _ (by
    have h := Nat.mul_le_mul (Nat.le_add_left (G * D) 1) (show 1 ≤ 3 + M * D by omega)
    simpa using h)
  have columns_le : L * (M * D) ≤ L * base := Nat.mul_le_mul_left _ (by
    have h := Nat.mul_le_mul (show 1 ≤ 1 + G * D by omega) (Nat.le_add_left (M * D) 3)
    simpa using h)
  change 3 * (G * M) + L * D * (4 * G + 2 * M) ≤ 16 * (L * (1 + G * D) * (3 + M * D))
  have h₁ : L * D * (4 * G + 2 * M) = 4 * (L * (G * D)) + 2 * (L * (M * D)) := by ring
  rw [h₁, Nat.mul_assoc L]
  change 3 * (G * M) + (4 * (L * (G * D)) + 2 * (L * (M * D))) ≤ 16 * (L * base)
  omega

private theorem sum_map_mul (l : List ℕ) (k : ℕ) : (l.map (k * ·)).sum = k * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem PublicPlan.orderFieldDrawCount_le_fieldOperations {C : Configuration} {I : Instance}
    (P : PublicPlan C I) (counts : SecurityCounts) :
    P.orderFieldDrawCount ≤ 16 * counts.fieldOperations P.toFECounts := by
  let F := C.pairing
  let κ := C.groupIndex I
  let q (t : Fin C.levels) := 1 + P.firstWidth t + P.secondWidth t + P.columns t
  let mass (t : Fin C.levels) := ((P.instructions.levels t).selectors.map
    (fun node => selectorFieldBudget (node.counts F κ))).sum
  have hdraw t : P.quadScalarCount t + 6 ≤ 16 * q t := by
    simp only [PublicPlan.quadScalarCount, q]
    omega
  have hn t : (((P.instructions.levels t).selectors.map (fun node => node.nativeFieldDrawCount F κ)).sum) ≤
      16 * mass t := by
    unfold mass
    rw [← sum_map_mul, List.map_map]
    exact List.sum_le_sum fun node _ => selectorDraws_le F κ node
  have hq : (P.toFECounts.levels.map fun level => 1 + level.firstList + level.secondList + level.keyColumns).sum =
      ∑ t : Fin C.levels, q t := by
    unfold PublicPlan.toFECounts LengthChoice.toFECounts
    simp only [List.map_map]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  have hs : (P.toFECounts.selections.map selectorFieldBudget).sum =
      ∑ t : Fin C.levels, mass t := by
    unfold PublicPlan.toFECounts LengthChoice.toFECounts
    simp only [List.map_map, List.map_flatMap, sum_flatMap, InstructionList.lengthChoice,
      SelectionInstructions.lengthCounts]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  calc
    P.orderFieldDrawCount ≤ ∑ t : Fin C.levels, (16 * q t + 16 * mass t) := by
      unfold PublicPlan.orderFieldDrawCount
      exact Finset.sum_le_sum fun t _ => Nat.add_le_add (hdraw t) (hn t)
    _ = 16 * ((∑ t : Fin C.levels, q t) + (∑ t : Fin C.levels, mass t)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_add]
    _ ≤ 16 * counts.fieldOperations P.toFECounts := by
      rw [← hq, ← hs]
      apply Nat.mul_le_mul_left
      unfold SecurityCounts.fieldOperations selectorFieldBudget
      omega

theorem PublicPlan.orderFieldDrawCount_le_fieldOperationBound {C : Configuration} {I : Instance}
    (P : PublicPlan C I) (counts : SecurityCounts) (hchoice : P.toFECounts ∈ counts.choices) :
    P.orderFieldDrawCount ≤ counts.fieldOperationBound := by
  exact (P.orderFieldDrawCount_le_fieldOperations counts).trans
    (counts.scaledFieldOperations_le_fieldOperationBound P.toFECounts hchoice (by decide))

theorem orderBoundedViewGiven_fieldOperationBound {C : Configuration} {I : Instance} {o n : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (valid : C.Valid) (shape : C.ValidInstance I)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (hindices : indices ∈ (orderIndexLaw C I).support) :
    let hasRoot := C.levels_pos valid
    let counts := C.securityCounts I hasRoot
    dist (orderBoundedViewGiven (n := n) f x hasRoot indices)
      (orderExactViewGiven f x hasRoot indices) ≤
      (counts.fieldOperationBound : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  intro hasRoot counts
  obtain ⟨wirings, hwirings⟩ := C.wiringsFromIndices_some I shape indices
  refine (orderBoundedViewGiven_close_exact f x hasRoot indices wirings hwirings valid shape).trans ?_
  rw [SecurityCounts.coe_fieldErrorUnit, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (publicPlan C I (C.rows I wirings) hasRoot).orderFieldDrawCount_le_fieldOperationBound counts
    (C.planChoice_mem I hasRoot indices hindices wirings hwirings)

end Obfuscation.FE1

end
