module

public import Obfuscation.Defs.Bilinear.ConstructionLevels

/-!
Small checks of selector charges, list padding, node costs and direct readout.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

-- A node with no private sums must incur no draws, even with nonzero matchings.
example : (selectorCharges 5 7 1 0 1).fieldDraws = 0 := by decide

example : (selectorCharges 5 7 1 1 1).privateSlots = 2 := by decide

example : (selectorCharges 5 7 1 1 1).listEntries = 2624 := by decide

example : (selectorCharges 5 7 1 1 1).shiftBits = 2 := by decide

example : (selectorCharges 5 7 1 1 1).fieldDraws = 492 := by decide

-- Unequal grid and matching counts distinguish the field-draw coefficients.
example : (selectorCharges 5 7 1 2 3).fieldDraws = 1148 := by decide

example : (selectorCharges 5 7 1 1 1).total = 3120 := by decide

example : padListToThree [1] = [1, 0, 0] := by decide

example : padListToThree [1, 2, 3, 4] = [1, 2, 3, 4] := by decide

example : totalLengthConstant 1 = 16 ∧ totalLengthConstant 2 = 522 := by decide

-- The two encoding lengths enter the payload with distinct multiplicities.
example : listFactor 5 7 = 41 ∧ listFactor 7 5 = 45 := by decide

example : forestFactor 5 7 6 = 23624 := by decide

example : weightedInvocations 5 7 1 = 656 ∧ weightedInvocations 5 7 5 = 2624 := by decide

private def twoRound : ConstructionInputs 2 1 1 (1 / 2 : ℝ) where
  setup :=
    { rounds_pos := by decide
      rows_pos := by decide
      addresses_pos := by decide
      alpha_pos := by norm_num
      alpha_lt_one := by norm_num
      density := by simp }
  powerOfTwo := Nat.isPowerOfTwo_one
  templateCount := 1
  templateCount_pos := by decide
  encodingLength₁ := 3
  encodingLength₂ := 4
  pBits := 4
  groupOrder := fun _ => 11
  groupOrder_prime := fun _ => by decide
  groupOrder_bounds := fun _ => by decide
  groupOrder_payload_bounds := fun _ => by decide
  addresses := fun _ _ _ => 0

private def roots : twoRound.RootArrays :=
  fun root round _ _ => if root.val = round.val then 1 else 0

example : (twoRound.directLists roots 0).1 = [1, 0, 0] := by decide

example : (twoRound.directLists roots 1).2 = [0, 0, 0] := by decide

-- Four root products, a length-three first list, and two empty lists padded to three.
example : twoRound.directListTotal roots = 13 := by decide

private def fixtureShape : Shape 1 where
  historyCount := 1
  rows _ := Finset.univ
  buckets _ := 1
  disjointRows _ _ h := (h (Subsingleton.elim _ _)).elim

example : tableCount fixtureShape (0 : Fin 3) 2 4 = 24 ∧
    tableCount fixtureShape (2 : Fin 3) 2 4 = 8 := by
  decide

private def costFixture (round : Fin 2) : twoRound.Node :=
  ⟨round, ⟨⟨0, by decide⟩, []⟩,
    { shape := fixtureShape
      width_pos := twoRound.schedule.B_pos 1 round
      multiplier := fun _ _ => 1
      table := fun _ _ _ _ => 1 }⟩

-- The last round has a constant on each list, its remaining table and one multiplier.
example : twoRound.nodeListCost (costFixture 1) = 4 := by
  have hB (round : Fin 2) : twoRound.schedule.B 1 round = 1 := by simp [Schedule.B]
  have hnonfinal : ¬ (costFixture 1).round.val < 2 - 1 := by decide
  simp only [ConstructionInputs.nodeListCost, dite_eq_right hnonfinal, hB]
  decide

private def twoTemplates : ConstructionInputs 1 4 2 (1 / 2 : ℝ) where
  setup :=
    { rounds_pos := by decide
      rows_pos := by decide
      addresses_pos := by decide
      alpha_pos := by norm_num
      alpha_lt_one := by norm_num
      density := by norm_num }
  powerOfTwo := by decide
  templateCount := 2
  templateCount_pos := by decide
  encodingLength₁ := 5
  encodingLength₂ := 6
  pBits := 6
  groupOrder := fun _ => 37
  groupOrder_prime := fun _ => by decide
  groupOrder_bounds := fun _ => by decide
  groupOrder_payload_bounds := fun _ => by decide
  addresses template _ i := if template.val = 1 ∧ i.val = 2 then 1 else 0

private def addressSensitiveArrays : twoTemplates.RootArrays :=
  fun _ _ a j => if a.val = 1 ∧ j.val = 1 then 1 else 0

private def firstPatternOfSecond : Fin twoTemplates.rootCount := ⟨2, by decide⟩

-- Each template has two patterns. Only the second template reads address 1 on row 2.
example :
    (twoTemplates.directLists addressSensitiveArrays 0).2[9]? = some 0 ∧
    (twoTemplates.directLists addressSensitiveArrays 0).2[25]? = some 0 ∧
    (twoTemplates.directLists addressSensitiveArrays 0).2[41]? = some 1 ∧
    (twoTemplates.directLists addressSensitiveArrays 0).2[57]? = some 1 := by
  decide +kernel

-- The form reads the first-side constant and the root-major, row-major product slot.
example :
    let F := twoTemplates.directMatrix (n₁ := 3) (n₂ := 64) firstPatternOfSecond 2 1
    F 0 41 = 1 ∧ F 1 41 = 0 ∧ F 0 25 = 0 ∧ F 0 38 = 0 := by
  decide

private def readoutArrays : twoTemplates.RootArrays :=
  fun root _ addr col => 1 + root.val + 5 * addr.val + 7 * col.val

private def readoutRoot (root : Fin twoTemplates.rootCount) : State 4 2 (0 : Fin 1) 2 :=
  (State.root (by decide) (by decide) (readoutArrays root)).rebucket (by decide : 0 < 2)

private def readoutRootCell (root : Fin twoTemplates.rootCount) (bucket : Fin 2)
    (row : Fin 4) (col : Fin 2) : (readoutRoot root).Cell :=
  ⟨⟨⟨0, Nat.zero_lt_one⟩, bucket⟩, ⟨row, Finset.mem_univ _⟩, col⟩

private theorem readoutRootValue (root : Fin twoTemplates.rootCount) :
    (readoutRoot root).value (twoTemplates.rootAddresses root) =
      fun cell => (readoutRoot root).table ⟨0, le_rfl⟩ cell.bucket cell.column
        (twoTemplates.rootAddresses root 0 cell.row.val) := by
  funext cell
  rw [State.value, show (readoutRoot root).multiplier cell.bucket cell.row = 1 from rfl, one_mul]
  apply Finset.prod_eq_single ⟨0, le_rfl⟩
  · intro q _ hq
    exact (hq (Subsingleton.elim _ _)).elim
  · simp

private def rebucketedRead : twoTemplates.LevelReader :=
  fun t address code =>
    if t = 0 ∧ address.path = [] then
      match code with
      | [0, b, i, y] =>
        if h : b < 2 ∧ i < 4 ∧ y < 2 then
          let cell := readoutRootCell address.root ⟨b, h.1⟩ ⟨i, h.2.1⟩ ⟨y, h.2.2⟩
          (readoutRoot address.root).value (twoTemplates.rootAddresses address.root) cell
        else 0
      | _ => 0
    else 0

-- Column 3 is in bucket 1 at offset 1. Column 2 separates quotient from remainder.
example :
    (readoutRootCell firstPatternOfSecond 1 2 1).code = [0, 1, 2, 1] ∧
    rebucketedRead 0 ⟨firstPatternOfSecond, []⟩ [0, 1, 2, 1] = 29 ∧
    rebucketedRead 0 ⟨firstPatternOfSecond, []⟩ [0, 1, 2, 0] = 22 ∧
    rebucketedRead 0 ⟨firstPatternOfSecond, []⟩ [0, 0, 2, 1] ≠ 22 := by
  simp only [rebucketedRead, readoutRootValue, true_and, ite_true]
  decide +kernel

example : twoTemplates.recursiveRootDecodes readoutArrays rebucketedRead := by
  have hlog : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have hB : twoTemplates.schedule.B 4 (firstRound twoTemplates.setup.rounds_pos) = 2 := by
    norm_num [ConstructionInputs.schedule, Schedule.B, constructionSchedule, twoTemplates,
      firstRound, constructionWeight, constructionWeightTotal, Theorem.descentWeights, hlog]
  unfold ConstructionInputs.recursiveRootDecodes
  dsimp only
  rw [hB]
  simp only [rebucketedRead, readoutRootValue, true_and, ite_true, arrayProduct, Fin.prod_univ_one]
  decide +kernel

private def linkFixture : RealisationLayout 2 1 :=
  RealisationLayout.ofLevelNodes
    (constructionSchedule (by decide) (by norm_num : 0 < (1 / 2 : ℝ)))
    ([⟨0, ⟨0, []⟩, fixtureShape⟩, ⟨1, ⟨1, [.subtraction]⟩, fixtureShape⟩,
      ⟨1, ⟨0, [.subtraction]⟩, fixtureShape⟩] : List (ForestNodeShape 2 1 2 1))

-- A different root has an identical path and precedes the actual child.
example :
    linkFixture.subtraction ⟨0, by decide⟩ = some ⟨2, by decide⟩ ∧
    linkFixture.subtraction ⟨2, by decide⟩ = none := by
  decide

private def readoutFixture : ConstructionInputs 1 1 1 (1 / 2 : ℝ) where
  setup :=
    { rounds_pos := by decide
      rows_pos := by decide
      addresses_pos := by decide
      alpha_pos := by norm_num
      alpha_lt_one := by norm_num
      density := by simp }
  powerOfTwo := Nat.isPowerOfTwo_one
  templateCount := 1
  templateCount_pos := by decide
  encodingLength₁ := 3
  encodingLength₂ := 4
  pBits := 4
  groupOrder := fun _ => 11
  groupOrder_prime := fun _ => by decide
  groupOrder_bounds := fun _ => by decide
  groupOrder_payload_bounds := fun _ => by decide
  addresses := fun _ _ _ => 0

private theorem readoutAdmissible : readoutFixture.schedule.Admissible := by
  norm_num [ConstructionInputs.schedule, Schedule.Admissible, constructionSchedule,
    constructionWeight, constructionWeightTotal, Theorem.descentWeights, Fin.forall_fin_one]

private def readerLayout : RealisationLayout 1 1 where
  count := 2
  round _ := 0
  width _ := 1
  shape _ := fixtureShape
  subtraction _ := none

private def readoutStates : readerLayout.States 1 :=
  fun i => ⟨{
    shape := fixtureShape
    width_pos := Nat.zero_lt_one
    multiplier := fun _ _ => 3 + i.val
    table := fun _ _ _ _ => 2 + i.val }, rfl⟩

private def readoutMap : Fin readerLayout.count → Addresses 1 1 1 := fun _ _ _ => 0

private def readoutPlan : RealisationPlan readerLayout readoutFixture.schedule readoutMap where
  coeff i _ x y := if x.val = 1 ∧ y.val = 1 then 1 + i.val else 0
  depth _ _ := 0

private def readerCell : fixtureShape.Cell 1 :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨0, Finset.mem_univ _⟩, 0⟩

private theorem readerRows (h : fixtureShape.History) :
    (fixtureShape.rows h).sort.attach =
      [⟨0, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ _)⟩] := by
  have hlen : (fixtureShape.rows h).sort.attach.length = 1 := by
    rw [List.length_attach, Finset.length_sort]
    change (Finset.univ : Finset (Fin 1)).card = 1
    decide
  obtain ⟨⟨y, hy⟩, he⟩ := List.length_eq_one_iff.mp hlen
  have hy0 : y = 0 := Subsingleton.elim _ _
  subst y
  exact he

private theorem readerCells : fixtureShape.cells 1 = [readerCell] := by
  simp only [Shape.cells, readerRows]
  rfl

private theorem readerRowBuckets : fixtureShape.rowBuckets = [⟨readerCell.bucket, readerCell.row⟩] := by
  simp only [Shape.rowBuckets, readerRows]
  rfl

private def readerFirstSlot : Fin (readerLayout.firstCount 1) := ⟨1, by decide⟩

private def readerSecondSlot : Fin (readerLayout.secondCount readoutFixture.schedule readoutMap) :=
  ⟨1, by
    norm_num [RealisationLayout.secondCount, RealisationLayout.secondRecipes, readerLayout,
      readerRowBuckets]⟩

private theorem readerBilinear (i : Fin readerLayout.count)
    (cell : (readerLayout.shape i).Cell (readerLayout.width i)) :
    bilinearValue (readerLayout.firstValue readoutStates) (readoutPlan.coeff i cell)
      (readerLayout.secondValue readoutFixture.schedule readoutMap readoutStates) =
      2 * ((1 + (i.val : ℤ)) * 3) := by
  have hfirst : readerLayout.firstValue readoutStates readerFirstSlot = 2 := rfl
  have hsecond : readerLayout.secondValue readoutFixture.schedule readoutMap readoutStates
      readerSecondSlot = 3 := by
    let recipes := readerLayout.secondRecipes readoutFixture.schedule readoutMap
    have hget : recipes[1]?.map (fun recipe => recipe.2 readoutStates) = some 3 := by
      simp only [recipes, RealisationLayout.secondRecipes, readerLayout, readerRowBuckets]
      rfl
    have hslot : 1 < recipes.length := readerSecondSlot.isLt
    rw [List.getElem?_eq_getElem hslot] at hget
    exact Option.some.inj hget
  unfold bilinearValue dotProduct
  rw [Finset.sum_eq_single readerFirstSlot]
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single readerSecondSlot]
    · rw [hfirst, hsecond]
      rfl
    · intro y _ hy
      have hy' : y.val ≠ 1 := fun h => hy (Fin.ext h)
      simp [readoutPlan, hy']
    · simp
  · intro x _ hx
    have hx' : x.val ≠ 1 := fun h => hx (Fin.ext h)
    simp [Matrix.mulVec, dotProduct, readoutPlan, hx']
  · simp

-- Slot 1 on each side reads 2 and 3. The selected root doubles the coefficient.
example :
    let nodeAddress : Fin readerLayout.count → ForestAddress 2 1 := fun i => ⟨i, []⟩
    let read := readerLayout.readCell readoutFixture.schedule readoutMap
      nodeAddress readoutPlan readoutStates
    read ⟨0, []⟩ [0, 0, 0, 0] = 6 ∧
    read ⟨1, []⟩ [0, 0, 0, 0] = 12 ∧
    read ⟨1, []⟩ [0, 0, 0, 1] = 0 ∧
    read ⟨1, [.subtraction]⟩ [0, 0, 0, 0] = 0 := by
  have hcells (i : Fin readerLayout.count) :
      (readerLayout.shape i).cells (readerLayout.width i) = [readerCell] := readerCells
  have hread (i : Fin readerLayout.count) :
      (fun cell => bilinearValue (readerLayout.firstValue readoutStates) (readoutPlan.coeff i cell)
        (readerLayout.secondValue readoutFixture.schedule readoutMap readoutStates)) =
      (fun _ => 2 * ((1 + (i.val : ℤ)) * 3)) := funext (readerBilinear i)
  simp only [RealisationLayout.readCell, hcells, hread]
  decide +kernel

example (t : ℕ) (plan : ∀ t, RealisationPlan (readoutFixture.levelLayout readoutAdmissible t)
    readoutFixture.schedule (readoutFixture.levelAddresses readoutAdmissible t))
    (E : ∀ t, (readoutFixture.levelLayout readoutAdmissible t).States 1) :
    let address : ForestAddress readoutFixture.rootCount readoutFixture.pBits := ⟨⟨1, by decide⟩, []⟩
    readoutFixture.levelReader readoutAdmissible plan E t address [0, 0, 0, 0] =
      (readoutFixture.levelLayout readoutAdmissible t).readCell readoutFixture.schedule
        (readoutFixture.levelAddresses readoutAdmissible t)
        (fun i => ((readoutFixture.levelShapes readoutAdmissible t).get i).address)
        (plan t) (E t) address [0, 0, 0, 0] := by
  rfl

end Obfuscation.Bilinear

end
