module

public import Obfuscation.Defs.Bilinear.Forest

/-!
The edge labels separate a node's recursion depth from its level. A terminal
node has no children even when the public rule would request an invocation at
a nonfinal shape. Each root's children use the address maps of their own tree.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

private def testSchedule (k : ℕ) : Schedule k where
  beta _ := 0
  rho _ := 0
  gamma := 1
  beta_nonneg _ := le_rfl
  rho_nonneg _ := le_rfl
  gamma_pos := by norm_num

private theorem testAdmissible (k : ℕ) : (testSchedule k).Admissible := by
  constructor
  · intro _ _
    change (0 : ℝ) ≤ 1
    norm_num
  · intro _
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
    norm_num

private def address : ForestAddress 1 2 := ⟨0, []⟩

example : ((address.child (.weighted 4 0 1)).child .subtraction).level = 1 := by
  rfl

example : ((address.child (.weighted 4 0 1)).child .subtraction).level ≠ 2 := by
  change 1 ≠ 2
  decide

example : ((address.child (.weighted 4 0 1)).child .subtraction).path.length = 2 := by
  rfl

private def terminalRoot : ForestNode (testSchedule 1) 1 1 1 2 :=
  ForestNode.root (testSchedule 1) (by decide) (by decide) 0 (fun _ _ _ => 1)

private def terminalAddresses : Fin 1 → Addresses 1 1 1 := fun _ _ _ => 0

example (weights :
    ForestWeights (testSchedule 1) terminalAddresses (fun _ _ => 7) 2) :
    terminalRoot.children terminalAddresses (fun _ _ => 7) weights (by decide)
      (testAdmissible 1) = [] := by
  simp [ForestNode.children]

private def widthTwo : Schedule 2 :=
  { testSchedule 2 with
    beta := fun _ => 1
    beta_nonneg := fun _ => by norm_num }

private def oneRow : Shape 2 where
  historyCount := 1
  rows _ := {0}
  buckets _ := 1
  disjointRows _ _ h := (h (Subsingleton.elim _ _)).elim

/-- A nonempty node with one leftover row and no full grid has no weighted invocation. -/
example :
    oneRow.cellCount (widthTwo.B 2 (0 : Step 2).round) = 2 ∧
    invocationCount widthTwo (fun _ _ => (0 : Fin 1)) (fun _ _ => 7) (0 : Step 2) oneRow = 0 := by
  have hB : widthTwo.B 2 (0 : Step 2).round = 2 := by
    simp [Schedule.B, widthTwo]
  constructor
  · simp [hB, oneRow, Shape.cellCount, Shape.rowBucketCount, Shape.History]
    exact Finset.card_univ.trans (Fintype.card_fin 1)
  · have hg : gridCount widthTwo (0 : Step 2) (fun _ _ => (0 : Fin 1)) oneRow = 0 := by
      rw [gridCount, hB, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro grid _
      have h := grid.group.2.isLt
      change _ < (rowClass oneRow (fun _ => (0 : Fin 1)) grid.bucket.1 grid.group.1).card / 2 at h
      have hcard :
          (rowClass oneRow (fun _ => (0 : Fin 1)) grid.bucket.1 grid.group.1).card = 1 := by
        have had : (0 : Fin 1) = grid.group.1 := Subsingleton.elim _ _
        change (({0} : Finset (Fin 2)).filter (fun _ => (0 : Fin 1) = grid.group.1)).card = 1
        simp [had]
      omega
    simp [invocationCount, privateSumCount, hg]

private def twoRootSchedule : Schedule 2 :=
  { widthTwo with
    rho := fun _ => 1 / 2
    rho_nonneg := fun _ => by norm_num }

private theorem twoRootAdmissible : twoRootSchedule.Admissible := by
  constructor
  · intro _ _
    simp [twoRootSchedule, widthTwo]
  · intro _
    norm_num [twoRootSchedule, widthTwo]

private def secondRootChildren (a : Fin 2 → Addresses 2 4 2) (X : Arrays 2 4 2) :
    List (ForestNode twoRootSchedule 4 2 2 1) :=
  let W : ForestRule 2 4 := fun _ _ => 1
  let weights : ForestWeights twoRootSchedule a W 1 := fun _ _ _ _ =>
    ⟨fun _ => ⟨1, by decide⟩, fun _ => ⟨1, by decide⟩⟩
  let root : ForestNode twoRootSchedule 4 2 2 1 :=
    ForestNode.root twoRootSchedule (by decide) (by decide) 1 X
  root.children a W weights (by decide) twoRootAdmissible

-- Vary the first root's map while keeping the second root's map fixed.
example (selected other : Addresses 2 4 2) (X : Arrays 2 4 2) :
    secondRootChildren (fun r => if r.val = 1 then selected else other) X =
      secondRootChildren (fun _ => selected) X := by
  rfl

private abbrev forestFixtureRoot : ForestNode twoRootSchedule 4 2 2 1 :=
  ForestNode.root twoRootSchedule (by decide) (by decide) 1 (fun _ _ _ => 1)

private abbrev forestFixtureRows : Shape 4 where
  historyCount := 1
  rows _ := Finset.univ
  buckets _ := 1
  disjointRows _ _ h := (h (Subsingleton.elim _ _)).elim

private theorem reducedCellCountPositive {M w : ℕ} {sh : Shape M} (hw : 0 < w)
    (h : sh.History) (hrows : 0 < (sh.rows h).card) (hbucket : 0 < sh.buckets h) :
    0 < sh.reduce.cellCount w := by
  have hlive : h ∈ sh.liveHistories := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrows, hbucket⟩
  let i := (sh.liveHistories.orderIsoOfFin rfl).symm ⟨h, hlive⟩
  have hi : sh.liveHistory i = h :=
    congrArg Subtype.val ((sh.liveHistories.orderIsoOfFin rfl).apply_symm_apply ⟨h, hlive⟩)
  apply Nat.mul_pos hw
  unfold Shape.rowBucketCount
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  change 0 < (sh.rows (sh.liveHistory i)).card * sh.buckets (sh.liveHistory i)
  rw [hi]
  exact Nat.mul_pos hrows hbucket

private theorem forestFixtureRowZero :
    0 < (splitRows forestFixtureRows (fun _ => (0 : Fin 2)) 4 (⟨0, by decide⟩, 0)).card := by
  let h : forestFixtureRows.History := ⟨0, by decide⟩
  let i : forestFixtureRows.Row h := ⟨0, Finset.mem_univ _⟩
  let a : Fin 4 → Fin 2 := fun _ => 0
  have hclass : rowClass forestFixtureRows a h 0 = Finset.univ := by decide
  have hrank : (rowRank forestFixtureRows a h i).val = 0 := by
    rw [rowRank, Finset.orderIsoOfFin_symm_apply]
    change (rowClass forestFixtureRows a h 0).sort.idxOf 0 = 0
    rw [hclass, Fin.sort_univ]
    decide
  have hgroup : (rowGroupAt forestFixtureRows a 4 h i).map Prod.snd = some 0 := by
    simp [rowGroupAt, hrank]
    change 4 ≤ (rowClass forestFixtureRows a h 0).card
    rw [hclass]
    decide
  exact Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hgroup⟩, rfl⟩⟩

-- A grid of side four with matching cap two yields both kinds of nonempty child.
example :
    (secondRootChildren (fun _ _ _ => 0) (fun _ _ _ => 1)).map ForestNode.address =
      [⟨1, [.subtraction]⟩, ⟨1, [.weighted 0 0 0]⟩] := by
  have hlog : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have hB (ν : Fin 2) : twoRootSchedule.B 4 ν = 4 := by
    norm_num [Schedule.B, twoRootSchedule, widthTwo, hlog]
  have hr (ν : Step 2) : twoRootSchedule.r 4 ν = 2 := by
    norm_num [Schedule.r, twoRootSchedule, hlog]
  have hshape : forestFixtureRoot.state.shape = forestFixtureRows := by
    simp only [forestFixtureRoot, ForestNode.root, State.rebucket, State.rebucketShape, firstRound, hB]
    rfl
  have hn : (grids forestFixtureRoot.state.shape (fun _ => (0 : Fin 2))
        (twoRootSchedule.B 4 (0 : Step 2).round)).card *
      (partition (twoRootSchedule.B 4 (0 : Step 2).round)
        (twoRootSchedule.r 4 0)).matchings.card ≠ 0 := by
    rw [hshape, hB, hr]
    decide +kernel
  have hsub : 0 < (crossRawShape forestFixtureRoot.state.shape (fun _ => (0 : Fin 2))
      (partition (twoRootSchedule.B 4 (0 : Step 2).round) 2)
      (twoRootSchedule.B 4 (0 : Step 2).next)).reduce.cellCount
      (twoRootSchedule.B 4 (0 : Step 2).next) := by
    rw [hshape, hB, hB]
    refine reducedCellCountPositive (by decide) ⟨0, by decide⟩ forestFixtureRowZero ?_
    decide +kernel
  have hweighted : 0 < (weightedRawShape forestFixtureRoot.state.shape (fun _ => (0 : Fin 2))
      (twoRootSchedule.B 4 (0 : Step 2).round)
      (twoRootSchedule.B 4 (0 : Step 2).next)).reduce.cellCount
      (twoRootSchedule.B 4 (0 : Step 2).next) := by
    rw [hshape, hB, hB]
    exact reducedCellCountPositive (by decide) ⟨0, by decide⟩ forestFixtureRowZero (by decide)
  norm_num [secondRootChildren, ForestNode.children, ForestNode.root, firstRound]
  rw [← List.filterMap_eq_filter, List.map_filterMap]
  simp only [List.filterMap_cons, List.filterMap_flatMap, List.filterMap_map, Function.comp_apply,
    Option.guard, Option.map_ite]
  simp only [ForestNode.subtraction, ForestNode.weighted, ForestAddress.child,
    State.cellCount, crossChild, crossChildUsing, weightedChild, weightedChildUsing, State.reduce,
    invocationCount, privateSumCount, gridCount, matchingCount, roundPartition, hr]
  dsimp only [ForestNode.root, firstRound, Fin.val_mk]
  dsimp only [forestFixtureRoot, ForestNode.root, firstRound, Fin.val_mk] at hn hsub hweighted
  simp [hsub, hweighted]
  erw [ite_eq_right hn]
  decide +kernel

end Obfuscation.Bilinear

end
