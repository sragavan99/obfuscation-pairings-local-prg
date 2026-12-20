module

public import Obfuscation.Defs.FE1.PublicChoices
import Obfuscation.Lib.FE1.SelectivePublicBounds
import Obfuscation.Lib.FE1.SelectiveColumnWidths
import Obfuscation.Proofs.def_instruction_list
import Mathlib.Algebra.BigOperators.Ring.List

/-!
Outside Lean: Mathlib's `Polynomial.eval_monomial`, evaluation of sums and products,
`Finset.sum_le_sum`, and Lean's list sums and natural arithmetic.
Checks that the prescribed comparison and field-operation reserve floor fits one polynomial before the instance is chosen.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Theorem ExpGarbling Polynomial

variable {C : Configuration} {I : Instance}

private def comparisonBudget {R : Type*} [Semiring R] (b : R) : R :=
  b * b * b + (3 * b + (26 * b) * b + (9 * b) * b ^ 2)

private def fieldBudget {R : Type*} [Semiring R] (b : R) : R :=
  1 + b * (1 + (1 + b) * (115 * b) * b + (115 * b) * b + (b + (26 * b) * b ^ 2)) +
    (13 * b * (1 + b) * (3 + b)) * b + (1 + b + b + 9 * b) * b ^ 2

private theorem foldl_max_le (xs : List ℕ) (a b : ℕ) (ha : a ≤ b)
    (hx : ∀ x ∈ xs, x ≤ b) : xs.foldl max a ≤ b := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max a x) (max_le ha (hx x List.mem_cons_self))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))

private theorem sum_flatMap_nat {A : Type} (xs : List A) (f : A → List ℕ) :
    (xs.flatMap f).sum = (xs.map fun a => (f a).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem InstructionList.selectorMass_le {k : ℕ} (ins : InstructionList k) :
    (∑ t : Fin k, ((ins.levels t).selectors.map SelectionInstructions.publicWorkMass).sum)
      ≤ ins.publicWorkMass := by
  unfold InstructionList.publicWorkMass
  refine (Finset.sum_le_sum fun t _ => ?_).trans (Nat.le_add_left _ _)
  exact Nat.le_add_left _ _

private theorem PublicPlan.selectionSum_le (P : PublicPlan C I) (f : SelectionCounts → ℕ)
    (factor : ℕ)
    (bound : ∀ t, ∀ s ∈ (P.instructions.levels t).selectors,
      f (s.counts C.pairing (C.groupIndex I)) ≤ factor * s.publicWorkMass) :
    (P.toFECounts.selections.map f).sum ≤ factor * P.instructions.publicWorkMass := by
  let ins := P.instructions
  let q (t : Fin C.levels) := ((ins.levels t).selectors.map fun s =>
    f (s.counts C.pairing (C.groupIndex I))).sum
  have eq : (P.toFECounts.selections.map f).sum = ∑ t : Fin C.levels, q t := by
    simp only [PublicPlan.toFECounts, LengthChoice.toFECounts, List.map_map, List.map_flatMap,
      sum_flatMap_nat, InstructionList.lengthChoice, SelectionInstructions.lengthCounts, Function.comp_def]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  have step (t : Fin C.levels) : q t ≤ factor * ((ins.levels t).selectors.map SelectionInstructions.publicWorkMass).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum (bound t)
  rw [eq]
  refine (Finset.sum_le_sum fun t _ => step t).trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ ins.selectorMass_le

private theorem selectorUnits (s : SelectionInstructions) (active : 0 < s.triples) :
    s.grids * s.digitBase ≤ s.publicWorkMass ∧
      s.matchings * s.digitBase ≤ s.publicWorkMass ∧
      1 ≤ s.publicWorkMass := by
  have hG : 0 < s.grids := Nat.pos_of_mul_pos_right active
  have hM : 0 < s.matchings := Nat.pos_of_mul_pos_left active
  have grids : s.grids ≤ s.triples := by
    simpa only [Nat.mul_one, SelectionInstructions.triples] using Nat.mul_le_mul_left s.grids hM
  have matchings : s.matchings ≤ s.triples := by
    simpa only [Nat.one_mul, SelectionInstructions.triples] using Nat.mul_le_mul_right s.matchings hG
  refine ⟨?_, ?_, s.publicWorkMass_pos active⟩
  · simpa only [SelectionInstructions.publicWorkMass, Nat.mul_comm _ s.digitBase] using
      Nat.mul_le_mul_right s.digitBase grids
  · simpa only [SelectionInstructions.publicWorkMass, Nat.mul_comm _ s.digitBase] using
      Nat.mul_le_mul_right s.digitBase matchings

private theorem selectorSelectionBudget {b : ℕ} (P : PublicPlan C I) (valid : C.Valid)
    (correct : P.InstructionsCorrect) (hUnit : publicWorkUnit C I ≤ b)
    (hMass : P.instructions.publicWorkMass ≤ b) :
    (P.toFECounts.selections.map (fun n => selectorComparisonCount n.copies n.products n.depthWidth)).sum
        ≤ (26 * b) * b ∧
      (P.toFECounts.selections.map (fun n =>
        n.copies * (1 + n.products * n.depthWidth) * (3 + n.columnWidth * n.depthWidth))).sum
        ≤ (13 * b * (1 + b) * (3 + b)) * b := by
  let L := SelectorPayloadLength C.pairing (C.groupIndex I)
  have hL : L ≤ 13 * b :=
    (publicWork_payload_le_unit valid).trans (Nat.mul_le_mul_left _ hUnit)
  have perNode (t : Fin C.levels) (s : SelectionInstructions) (hs : s ∈ (P.instructions.levels t).selectors) :
      s.publicWorkMass ≤ b := by
    have h₁ := List.le_sum_of_mem (List.mem_map_of_mem (f := SelectionInstructions.publicWorkMass) hs)
    have h₂ := P.instructions.levelSize_le_publicWorkMass t
    exact (show s.publicWorkMass ≤ P.instructions.publicWorkMass by omega).trans hMass
  constructor
  · refine (P.selectionSum_le _ (26 * b) ?_).trans (Nat.mul_le_mul_left _ hMass)
    intro t s hs
    have hGrid := (selectorUnits s (correct.selectors_triples_pos t s hs)).1
    change 2 * L * s.grids * s.digitBase ≤ _
    rw [Nat.mul_assoc (2 * L)]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left 2 hL).trans_eq (by ring)) hGrid
  · refine (P.selectionSum_le _ (13 * b * (1 + b) * (3 + b)) ?_).trans (Nat.mul_le_mul_left _ hMass)
    intro t s hs
    obtain ⟨hGrid, hMatch, hPos⟩ := selectorUnits s (correct.selectors_triples_pos t s hs)
    have hNode := perNode t s hs
    change L * (1 + s.grids * s.digitBase) * (3 + s.matchings * s.digitBase) ≤ _
    refine (Nat.mul_le_mul (Nat.mul_le_mul hL (Nat.add_le_add_left (hGrid.trans hNode) _))
      (Nat.add_le_add_left (hMatch.trans hNode) _)).trans ?_
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (13 * b * (1 + b) * (3 + b)) hPos

private theorem PublicPlan.levelCountSum_le (P : PublicPlan C I) (valid : C.Valid)
    (correct : P.InstructionsCorrect) {b : ℕ}
    (hUnit : publicWorkUnit C I ≤ b) (hRoot : C.rootColumns I ≤ b)
    (hMass : P.instructions.publicWorkMass ≤ b) :
    (P.toFECounts.levels.map (fun level => 1 + level.firstList + level.secondList + level.keyColumns)).sum ≤
      b * (1 + (1 + b) * (115 * b) * b + (115 * b) * b + (b + (26 * b) * b ^ 2)) := by
  let ins := P.instructions
  let F := C.pairing
  let κ := C.groupIndex I
  let levelLimit := 1 + (1 + b) * (115 * b) * b + (115 * b) * b + (b + (26 * b) * b ^ 2)
  have hLevels : C.levels ≤ b := (le_publicWorkUnit (by simp [publicWorkUnits])).trans hUnit
  have hBlocks : C.rootBlocks I ≤ b := (le_publicWorkUnit (by simp [publicWorkUnits])).trans hUnit
  have hFactor : InstructionList.publicWorkRowFactor F κ ≤ 115 * b :=
    (publicWork_rowFactor_le_unit valid).trans (Nat.mul_le_mul_left _ hUnit)
  have hPayload : 2 * SelectorPayloadLength F κ ≤ 26 * b :=
    (Nat.mul_le_mul_left 2 ((publicWork_payload_le_unit valid).trans (Nat.mul_le_mul_left _ hUnit))).trans_eq (by ring)
  have hFirst (t : Fin C.levels) : P.firstWidth t ≤ (1 + b) * (115 * b) * b :=
    (ins.firstCount_le_publicWorkMass F κ (C.rootBlocks I) correct.selectors_triples_pos t).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_left hBlocks _) hFactor) hMass)
  have hSecond (t : Fin C.levels) : P.secondWidth t ≤ (115 * b) * b :=
    (ins.secondCount_le_publicWorkMass F κ correct.selectors_triples_pos t).trans
      (Nat.mul_le_mul hFactor hMass)
  have hColumns (t : Fin C.levels) : P.columns t ≤ b + (26 * b) * b ^ 2 :=
    (ins.columns_le_outputMass (C := C) (I := I) t).trans
      (Nat.add_le_add hRoot (Nat.mul_le_mul hPayload (Nat.pow_le_pow_left hMass 2)))
  have hSum :
      (P.toFECounts.levels.map (fun level => 1 + level.firstList + level.secondList + level.keyColumns)).sum =
        ∑ t : Fin C.levels, (1 + P.firstWidth t + P.secondWidth t + P.columns t) := by
    simp only [PublicPlan.toFECounts, LengthChoice.toFECounts, List.map_map]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    rfl
  rw [hSum]
  calc
    _ ≤ ∑ _ : Fin C.levels, levelLimit := Finset.sum_le_sum fun t _ =>
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (hFirst t) _) (hSecond t)) (hColumns t)
    _ = C.levels * levelLimit := by simp
    _ ≤ _ := Nat.mul_le_mul_right levelLimit hLevels

private theorem countsPerPlan_le {b : ℕ} (P : PublicPlan C I) (valid : C.Valid)
    (correct : P.InstructionsCorrect)
    (hUnit : publicWorkUnit C I ≤ b) (hRoot : C.rootColumns I ≤ b) (hMass : P.instructions.publicWorkMass ≤ b)
    (hM : C.matrixSide I ≤ b) (counts : SecurityCounts)
    (hShares : counts.shares = C.shares I) (hLevels : counts.levels = C.levels)
    (hTracks : counts.tracks = Routing.D (C.gridLog I)) (hMatrix : counts.matrixWidth = C.matrixSide I) :
    counts.prgComparisons P.toFECounts + counts.pairingComparisons P.toFECounts ≤ comparisonBudget b ∧
      counts.fieldOperations P.toFECounts ≤ fieldBudget b := by
  have hB : wB (C.scalarTapeWidth I) ≤ b := (le_publicWorkUnit (by simp [publicWorkUnits])).trans hUnit
  have hShare : C.shares I ≤ b := (le_publicWorkUnit (by simp [publicWorkUnits])).trans hUnit
  have hTypes : C.matrixTypes I ≤ b := (le_publicWorkUnit (by simp [publicWorkUnits])).trans hUnit
  have hK : C.levels ≤ b := (le_publicWorkUnit (by simp [publicWorkUnits])).trans hUnit
  have hA : AM (C.gridLog I) (C.scalarTapeWidth I) ≤ b := by
    apply Nat.le_trans _ hRoot
    unfold Configuration.rootColumns rootColumnCount
    have hPos : 1 ≤ C.matrixSide I * C.matrixSide I := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    exact (Nat.le_add_left ..).trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ hPos)
  have hTrack : counts.tracks ≤ 9 * b := by
    rw [hTracks]
    have hPos : 1 ≤ C.matrixSide I := Nat.two_pow_pos _
    have hLog : C.gridLog I ≤ C.matrixSide I := Nat.lt_two_pow_self.le
    change 1 + 4 * (2 * C.gridLog I) ≤ _
    omega
  obtain ⟨hCompare, hFields⟩ := selectorSelectionBudget P valid correct hUnit hMass
  constructor
  · unfold SecurityCounts.prgComparisons SecurityCounts.pairingComparisons comparisonBudget
    rw [hShares, hLevels, hMatrix]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul hShare hTypes) hM)
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hK) hCompare)
        (Nat.mul_le_mul hTrack (Nat.pow_le_pow_left hM 2)))
  · unfold SecurityCounts.fieldOperations fieldBudget
    rw [hMatrix]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (P.levelCountSum_le valid correct hUnit hRoot hMass) 1)
      hFields) (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hM 2))
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hB _) hA) hTrack

/-- The comparison and field-operation reserve floor is polynomial in the public scale. -/
theorem exists_selectiveReserveFloor (C : Configuration) (valid : C.Valid) :
    ∃ reserve : Polynomial ℕ, ∀ I, C.ValidInstance I →
      let counts := C.securityCounts I (C.levels_pos valid)
      16 * (1 + counts.twoSidedComparisons + counts.fieldOperationBound) ≤
        reserve.eval (I.innerY C.generator C.compression C.constants) := by
  by_cases h : ∃ I, C.ValidInstance I
  · obtain ⟨_, shape₀⟩ := h
    have hc := shape₀.2.2.2.2.2.1
    have floor := shape₀.2.2.2.2.2.2.1
    have hH := shape₀.2.2.2.2.2.2.2
    obtain ⟨r, dr, roots⟩ := exists_rootColumns_monomial valid hc floor hH
    obtain ⟨m, dm, masses⟩ := exists_instructionMass_monomial valid hc floor hH
    obtain ⟨du, units⟩ := publicWork_unit_bound C.generator C.compression C.constants.capacityFloor
      C.constants.tapeExponent C.implementation C.groupExponent valid.1 valid.2.1 hc floor valid.2.2.1
    obtain ⟨u, _, hUnits⟩ := units C.constants.functionRootDegree hH
    let base : Polynomial ℕ := 1 + Polynomial.monomial du u + Polynomial.monomial dr r +
      Polynomial.monomial dm m + Polynomial.X ^ C.constants.functionRootDegree
    refine ⟨16 * (1 + 2 * comparisonBudget base + 2 ^ 12 * fieldBudget base), fun I shape => ?_⟩
    let Y := I.innerY C.generator C.compression C.constants
    let b := base.eval Y
    let counts := C.securityCounts I (C.levels_pos valid)
    let hk := C.levels_pos valid
    have hUnit : publicWorkUnit C I ≤ b := by
      have h : publicWorkUnit C I ≤ u * Y ^ du := hUnits I shape
      simp only [b, base, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_monomial,
        Polynomial.eval_pow, Polynomial.eval_X]
      omega
    have hRoot : C.rootColumns I ≤ b := by
      have h : C.rootColumns I ≤ r * Y ^ dr := roots I shape
      simp only [b, base, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_monomial,
        Polynomial.eval_pow, Polynomial.eval_X]
      omega
    have hMatrix : C.matrixSide I ≤ b := by
      exact (publicWork_matrixSide_le C I shape).trans (by
        simp only [b, base, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
        exact Nat.le_add_left ..)
    have hChoice (choice : FECounts) (hChoice : choice ∈ counts.choices) :
        counts.prgComparisons choice + counts.pairingComparisons choice ≤ comparisonBudget b ∧
          counts.fieldOperations choice ≤ fieldBudget b := by
      change choice ∈ (C.publicPlans I hk).map PublicPlan.toFECounts at hChoice
      obtain ⟨plan, hPlan, rfl⟩ := List.mem_map.mp hChoice
      unfold Configuration.publicPlans at hPlan
      obtain ⟨bits, _, hPlan⟩ := List.mem_filterMap.mp hPlan
      cases hWires : C.wiringsFromIndexTape I bits with
      | none => simp [hWires] at hPlan
      | some wires =>
        simp only [hWires, Option.map_some, Option.some.injEq] at hPlan
        subst plan
        have hMass : (publicPlan C I (C.rows I wires) hk).instructions.publicWorkMass ≤ b := by
          have h : (publicPlan C I (C.rows I wires) hk).instructions.publicWorkMass ≤ m * Y ^ dm :=
            masses I shape (C.rows I wires) hk
          simp only [b, base, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_monomial,
            Polynomial.eval_pow, Polynomial.eval_X]
          omega
        exact countsPerPlan_le _ valid (def_instruction_list C I valid shape hk wires).1 hUnit hRoot hMass hMatrix
          counts (I.sharingIndex_succ C.generator C.compression C.constants).symm rfl rfl
          (I.routingWidth_eq C.generator C.compression C.constants).symm
    have hComparisons : counts.maxCombinedComparisons ≤ comparisonBudget b := by
      unfold SecurityCounts.maxCombinedComparisons
      exact foldl_max_le _ _ _ (Nat.zero_le _) (fun x hx => by
        obtain ⟨choice, h, rfl⟩ := List.mem_map.mp hx
        exact (hChoice choice h).1)
    have hFields : (counts.choices.map counts.fieldOperations).foldl max 0 ≤ fieldBudget b :=
      foldl_max_le _ _ _ (Nat.zero_le _) (fun x hx => by
        obtain ⟨choice, h, rfl⟩ := List.mem_map.mp hx
        exact (hChoice choice h).2)
    change 16 * (1 + counts.twoSidedComparisons + counts.fieldOperationBound) ≤
      (16 * (1 + 2 * comparisonBudget base + 2 ^ 12 * fieldBudget base)).eval Y
    simp only [comparisonBudget, fieldBudget, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one]
    exact Nat.mul_le_mul_left 16 (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hComparisons) 1)
      (Nat.mul_le_mul_left (2 ^ 12) hFields))
  · exact ⟨0, fun I shape => (h ⟨I, shape⟩).elim⟩

end Obfuscation.FE1

end
