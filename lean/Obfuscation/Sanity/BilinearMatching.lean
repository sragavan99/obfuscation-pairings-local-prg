module

public import Obfuscation.Defs.Bilinear.Partition

/-!
The checks cover the distance band, matching cap, class key, orientation,
greedy colouring distance, incomplete row groups, the sign of a cross term
and cross-list eligibility and padding.
-/

namespace Obfuscation.Bilinear

example :
    outsideBand 16 ((0, 127) : GridCell (2 ^ 16)) = false ∧
    outsideBand 16 ((0, 511) : GridCell (2 ^ 16)) = false ∧
    outsideBand 16 ((0, 63) : GridCell (2 ^ 16)) = true ∧
    outsideBand 16 ((0, 1023) : GridCell (2 ^ 16)) = true := by
  decide

example :
    (0, 0) ∈ (partition 4 2).exceptional ∧
    (0, 0) ∈ (partition 4 2).crossPairs ∧
    (0, 0) ∉ (partition 4 1).crossPairs := by
  decide

-- The common bits outside the XOR mask distinguish this pair from rows 1 and 3.
example : ({(0, 2), (2, 0)} : Finset (GridCell 4)) ∈ (partition 4 2).matchings := by
  decide

-- The support is {0, 2}, and the row's bits pack to 2 while the column's pack to 1.
example : orientationWord 3 ((6, 3) : GridCell 8) = 2 := by decide

example :
    (partition 1 1).exceptional = ∅ ∧
    (partition 1 1).matchings = {({(0, 0)} : Finset (GridCell 1))} := by
  decide

example : (greedyColours 4).take 2 = [0, 0] ∧ (greedyColours 5).take 2 = [0, 1] := by
  decide

private theorem partitionMatchingKey {B r : ℕ} {C : Finset (GridCell B)}
    (hC : C ∈ (partition B r).matchings) :
    ∃ key, ∀ c ∈ C,
      colouredClass (Nat.log 2 B) ((List.range (Nat.log 2 B + 1)).map greedyColours) c = key := by
  simp only [Partition.matchings, partition, List.mem_toFinset, List.mem_flatMap, List.mem_map] at hC
  obtain ⟨key, _, _, _, rfl⟩ := hC
  refine ⟨key, fun c hc => ?_⟩
  exact of_decide_eq_true
    (List.mem_filter.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hc)))).2

-- These ordinary cells have the same class but orientations at distance one in five bits.
-- Inspecting the key of a matching avoids enumerating the entire grid of side 512.
example :
    let c : GridCell 512 := (0, 31)
    let d : GridCell 512 := (1, 30)
    outsideBand 9 c = false ∧ outsideBand 9 d = false ∧ partitionClass c = partitionClass d ∧
    ∀ C ∈ (partition 512 512).matchings, c ∈ C → d ∉ C := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC hc hd
  obtain ⟨key, hkey⟩ := partitionMatchingKey hC
  have hs : Nat.log 2 512 = 9 := by decide
  rw [hs] at hkey
  have htable : ((List.range 10).map greedyColours).getD 5 [] = greedyColours 5 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by decide)]
    rfl
  have hne : colouredClass 9 ((List.range 10).map greedyColours) ((0, 31) : GridCell 512) ≠
      colouredClass 9 ((List.range 10).map greedyColours) ((1, 30) : GridCell 512) := by
    simp only [colouredClass,
      show gridDistance 9 ((0, 31) : GridCell 512) = 5 by decide,
      show gridDistance 9 ((1, 30) : GridCell 512) = 5 by decide,
      htable, show orientationWord 9 ((0, 31) : GridCell 512) = 0 by decide,
      show orientationWord 9 ((1, 30) : GridCell 512) = 1 by decide]
    decide
  exact hne ((hkey _ hc).trans (hkey _ hd).symm)

private def addressShape : Shape 5 where
  historyCount := 1
  rows _ := Finset.univ
  buckets _ := 1
  disjointRows := fun _ _ h => (h (Subsingleton.elim _ _)).elim

private def alternatingAddresses (i : Fin 5) : Fin 2 :=
  ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

private def addressHistory : addressShape.History := ⟨0, by decide⟩

private theorem evenRows :
    (rowClass addressShape alternatingAddresses addressHistory 0).sort = [0, 2, 4] := by
  have h : rowClass addressShape alternatingAddresses addressHistory 0 =
      ([0, 2, 4] : List (Fin 5)).toFinset := by decide
  rw [h]
  exact List.SortedLT.sort_toFinset (by decide)

private theorem oddRows :
    (rowClass addressShape alternatingAddresses addressHistory 1).sort = [1, 3] := by
  have h : rowClass addressShape alternatingAddresses addressHistory 1 =
      ([1, 3] : List (Fin 5)).toFinset := by decide
  rw [h]
  exact List.SortedLT.sort_toFinset (by decide)

example : leftoverRows addressShape alternatingAddresses 2 addressHistory = {4} := by
  have he : leftoverClass addressShape alternatingAddresses 2 addressHistory 0 = {4} := by
    unfold leftoverClass
    dsimp only
    rw [evenRows]
    decide
  have ho : leftoverClass addressShape alternatingAddresses 2 addressHistory 1 = ∅ := by
    unfold leftoverClass
    dsimp only
    rw [oddRows]
    decide
  ext i
  simp only [leftoverRows, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two, he, ho,
    Finset.notMem_empty, or_false]

example :
    rowGroupAt addressShape alternatingAddresses 2 addressHistory ⟨4, by decide⟩ = none := by
  have h : (rowRank addressShape alternatingAddresses addressHistory ⟨4, by decide⟩).val = 2 := by
    unfold rowRank
    rw [Finset.orderIsoOfFin_symm_apply]
    change (rowClass addressShape alternatingAddresses addressHistory 0).sort.idxOf 4 = 2
    rw [evenRows]
    decide
  unfold rowGroupAt
  rw [dite_eq_left (by decide : 0 < (2 : ℕ))]
  dsimp only
  rw [h, dite_eq_right (by decide)]

private def signRound : Step 2 := 0

private def signAddresses : Addresses 2 2 1 := fun _ _ => 0

private def signState : State 2 1 signRound.round 2 where
  shape :=
    { historyCount := 1
      rows _ := Finset.univ
      buckets _ := 1
      disjointRows := fun _ _ h => (h (Subsingleton.elim _ _)).elim }
  width_pos := by decide
  multiplier _ i := (i.val.val : ℤ) + 1
  table q _ y _ :=
    if q.val.val = 0 then
      if y.val = 0 then -3 else 5
    else
      if y.val = 0 then 2 else -4

private def signGrid : Grid signState.shape (signAddresses signRound.round) 2 :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩, ⟨0, ⟨0, by decide⟩⟩⟩

private def diagonal : Finset (GridCell 2) := {(0, 0), (1, 1)}

example :
    signState.value signAddresses (signGrid.cell 0 0) = -6 ∧
    matchingValue signState signAddresses signGrid diagonal (0, 0) = -6 ∧
    privateSum signState signAddresses signGrid diagonal = -6 := by
  have hrow (x : Fin 2) : (signGrid.group.row x).val = x := by
    change (signGrid.group.classRow x).val = x
    simp only [RowGroup.classRow, Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    have hclass : rowClass signState.shape (signAddresses signRound.round)
        signGrid.bucket.1 signGrid.group.address = Finset.univ := by decide
    have hsort : (rowClass signState.shape (signAddresses signRound.round)
        signGrid.bucket.1 signGrid.group.address).sort = List.finRange 2 := by
      rw [hclass, Fin.sort_univ]
    have hrank : (signGrid.group.rank x).val = x.val := by
      simp [RowGroup.rank, Grid.group, signGrid]
    simp [hsort, hrank]
  have hmult (x : Fin 2) :
      signState.multiplier signGrid.bucket (signGrid.group.row x) = (x.val : ℤ) + 1 := by
    change ((signGrid.group.row x).val.val : ℤ) + 1 = _
    rw [hrow]
  simp only [State.value, matchingValue, privateSum, remainder, columnFactor, Grid.cell, hmult]
  decide

private def paddingPartition : Partition 4 where
  exceptional := {(0, 0)}
  matchingOrder := [{(0, 1), (1, 0)}, {(0, 2), (2, 0)}, {(0, 3), (3, 0)}]

example : paddingPartition.crossList (0, 0) = [1, 2, 3] := by decide

example :
    paddingPartition.segmentEntry (0, 0) 2 ⟨1, by decide⟩ 1 = 3 := by decide

private def asymmetricPartition : Partition 4 where
  exceptional := {(0, 0)}
  matchingOrder := [{(0, 1), (1, 0)}, {(0, 2), (2, 3)}]

-- Both matchings meet row 0, but only the first has a cell in column 0.
example : asymmetricPartition.crossList (0, 0) = [1] := by decide

end Obfuscation.Bilinear
