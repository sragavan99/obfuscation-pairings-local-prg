module

public import Obfuscation.Defs.Bilinear.ConstructionLevels
import Obfuscation.Proofs.lem_descent_terminates
import Mathlib.Data.List.Nodup

/-!
Outside Lean: Mathlib.Data.List.Nodup (`List.nodup_flatMap`, `List.Nodup.map_on`,
`List.Nodup.injective_get`), Mathlib.Data.List.OfFn (`List.ofFn_getElem_eq_map`),
Mathlib.Data.Finset.Sort (`Finset.orderIsoOfFin`, `Finset.sort_nodup`),
Mathlib.Data.Finset.Card (`List.toFinset_card_of_nodup`),
Mathlib.Data.Fintype.Card (`Fintype.card_le_of_injective`),
Mathlib.Data.Fintype.BigOperators (`Fintype.card_sigma`, `Fintype.sum_sigma`),
Mathlib.Data.Fintype.Prod and Mathlib.Data.Fintype.Sum (`Fintype.card_prod`,
`Fintype.card_sum`), Mathlib.Algebra.Order.Floor.Div (`ceilDiv_le_iff_le_mul`),
and Mathlib.Algebra.BigOperators.Group.Finset.Piecewise (`Finset.sum_ite_eq`).

The level lists enumerate the current table entries, direct cells, private
sums and terminal multipliers. Their total is covered by the node charges
in the paper's lists paragraph in §6.8.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m B : ℕ}

private theorem chunkStart_lt {cap n i : ℕ} (hcap : 0 < cap) (hi : i < n ⌈/⌉ cap) :
    i * cap < n := by
  by_contra! h
  rw [Nat.mul_comm] at h
  exact (not_le_of_gt hi) ((ceilDiv_le_iff_le_mul hcap).2 h)

private theorem chunkStart_mem {α : Type*} [DecidableEq α] (l : List α)
    {cap i : ℕ} (hcap : 0 < cap) (hi : i * cap < l.length) :
    l[i * cap] ∈ ((l.drop (i * cap)).take cap).toFinset := by
  apply List.mem_toFinset.mpr
  have hlength : 0 < ((l.drop (i * cap)).take cap).length := by
    simp [hcap, Nat.sub_pos_of_lt hi]
  refine List.mem_iff_getElem.mpr ⟨0, hlength, ?_⟩
  simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]

private theorem chunks_nodup {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    {cap : ℕ} (hcap : 0 < cap) :
    ((List.range (l.length ⌈/⌉ cap)).map fun i => ((l.drop (i * cap)).take cap).toFinset).Nodup := by
  apply List.nodup_range.map_on
  intro i hi j _ hchunks
  have histart := chunkStart_lt hcap (List.mem_range.mp hi)
  have hmem := chunkStart_mem l hcap histart
  rw [hchunks] at hmem
  obtain ⟨offset, hoffset, helem⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem)
  have hoffset_cap := hoffset.trans_le (List.length_take_le _ _)
  simp only [List.getElem_take, List.getElem_drop] at helem
  have hindex := hl.eq_of_getElem_eq _ histart helem
  have hdiv := congrArg (· / cap) hindex
  rwa [Nat.mul_comm j cap, Nat.mul_add_div hcap, Nat.div_eq_of_lt hoffset_cap, Nat.add_zero,
    Nat.mul_div_cancel _ hcap, eq_comm] at hdiv

private theorem matchingOrder_nodup (B r : ℕ) : (partition B r).matchingOrder.Nodup := by
  let s := Nat.log 2 B
  let cap := max 1 (min r (B ^ 2))
  have hcap : 0 < cap := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let ordinary := (gridCellOrder B).filter fun c => !(outsideBand s c)
  let key := colouredClass (B := B) s ((List.range (s + 1)).map greedyColours)
  let members := fun a => ordinary.filter fun c => decide (key c = a)
  let chunks := fun a =>
    (List.range ((members a).length ⌈/⌉ cap)).map fun j =>
      (((members a).drop (j * cap)).take cap).toFinset
  have hgrid : (gridCellOrder B).Nodup :=
    (List.nodup_finRange B).product (List.nodup_finRange B)
  change ((ordinary.map key).eraseDups.flatMap chunks).Nodup
  refine List.nodup_flatMap.mpr ⟨fun a _ => chunks_nodup _ ((hgrid.filter _).filter _) hcap, ?_⟩
  have key_of_mem {a : (ℕ × ℕ) × ℕ} {C : Finset (GridCell B)} {x : GridCell B}
      (hC : C ∈ chunks a) (hx : x ∈ C) : key x = a := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC
    have hx' : x ∈ members a :=
      List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp hx').2
  refine List.nodup_eraseDups.imp ?_
  intro a b hab C ha hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have hx := chunkStart_mem (members a) hcap (chunkStart_lt hcap (List.mem_range.mp hi))
  exact hab ((key_of_mem ha hx).symm.trans (key_of_mem hb hx))

private theorem groupAt_row {sh : Shape M} {addr : Fin M → Fin m}
    {h : sh.History} {i : sh.Row h} {g : RowGroup sh addr B h} {x : Fin B}
    (hgroup : rowGroupAt sh addr B h i = some (g, x)) : g.row x = i := by
  unfold rowGroupAt at hgroup
  split at hgroup
  · dsimp only at hgroup
    split at hgroup
    · cases hgroup
      apply Subtype.ext
      let j := (rowRank sh addr h i).val
      let rows := rowClass sh addr h (addr i.val)
      have hRank : j / B * B + j % B = j := by
        rw [Nat.mul_comm (j / B), Nat.div_add_mod]
      have hLt : j / B * B + j % B < rows.card := hRank.symm ▸ (rowRank sh addr h i).isLt
      change (rows.orderIsoOfFin rfl ⟨j / B * B + j % B, hLt⟩).val = i.val
      rw [show (⟨j / B * B + j % B, hLt⟩ : Fin rows.card) = rowRank sh addr h i
        from Fin.ext hRank]
      simp [rows, rowRank]
    · contradiction
  · contradiction

private theorem leftover_of_no_group {sh : Shape M} {addr : Fin M → Fin m}
    {h : sh.History} (i : sh.Row h) (hB : 0 < B)
    (hnone : rowGroupAt sh addr B h i = none) : i.val ∈ leftoverRows sh addr B h := by
  let rows := rowClass sh addr h (addr i.val)
  let j := (rowRank sh addr h i).val
  have hstart : rows.card / B * B ≤ j := by
    apply (Nat.le_div_iff_mul_le hB).mp
    by_contra! hlt
    rw [rowGroupAt, dite_eq_left hB] at hnone
    dsimp only at hnone
    rw [dite_eq_left hlt] at hnone
    contradiction
  have hj : j < rows.sort.length := by
    rw [Finset.length_sort]
    exact (rowRank sh addr h i).isLt
  have hrow : rows.sort[j] = i.val := by
    calc
      rows.sort[j] = ((rows.orderIsoOfFin rfl (rowRank sh addr h i)).val) := rfl
      _ = i.val := by simp [rowRank, rows]
  apply Finset.mem_biUnion.mpr
  refine ⟨addr i.val, Finset.mem_univ _, ?_⟩
  rw [leftoverClass, List.mem_toFinset, List.mem_iff_getElem]
  refine ⟨j - rows.card / B * B, ?_, ?_⟩
  · change j - rows.card / B * B < (rows.sort.drop (rows.card / B * B)).length
    rw [List.length_drop]
    omega
  · rw [List.getElem_drop]
    change rows.sort[rows.card / B * B + (j - rows.card / B * B)] = i.val
    simpa only [Nat.add_sub_of_le hstart] using hrow

private theorem cells_nodup (sh : Shape M) (B : ℕ) : (sh.cells B).Nodup := by
  unfold Shape.cells
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro h _
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro b _
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro i _
        exact (List.nodup_finRange B).map (fun _ _ e => congrArg Shape.Cell.column e)
      · apply (List.nodup_attach.mpr (Finset.sort_nodup _ _)).imp
        intro i j hne
        simp only [Function.onFun, List.disjoint_left, List.mem_map]
        intro _ hi hj
        obtain ⟨x, _, rfl⟩ := hi
        obtain ⟨y, _, e⟩ := hj
        exact hne (Subtype.ext ((congrArg (fun c : sh.Cell B => c.row.val) e).symm))
    · apply (List.nodup_finRange _).imp
      intro b b' hne
      simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map]
      intro _ hi hj
      obtain ⟨i, _, x, _, rfl⟩ := hi
      obtain ⟨j, _, y, _, e⟩ := hj
      exact hne (Fin.ext ((congrArg (fun c : sh.Cell B => c.bucket.2.val) e).symm))
  · apply (List.nodup_finRange _).imp
    intro h h' hne
    simp only [Function.onFun, List.disjoint_left, List.mem_flatMap, List.mem_map]
    intro _ hi hj
    obtain ⟨b, _, i, _, x, _, rfl⟩ := hi
    obtain ⟨b', _, j, _, y, _, e⟩ := hj
    exact hne ((congrArg (fun c : sh.Cell B => c.bucket.1) e).symm)

private abbrev LeftoverPosition (sh : Shape M) (addr : Fin M → Fin m) (B : ℕ) :=
  Σ b : sh.Bucket, ↥(leftoverRows sh addr B b.1) × Fin B

private abbrev DirectPosition (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B) :=
  LeftoverPosition sh addr B ⊕ (Grid sh addr B × ↥P.exceptional)

private def directPosition (sh : Shape M) (addr : Fin M → Fin m) (P : Partition B)
    (hB : 0 < B) (c : {c : sh.Cell B // isDirectCell sh addr P c}) :
    DirectPosition sh addr P :=
  match h : rowGroupAt sh addr B c.val.bucket.1 c.val.row with
  | none =>
    .inl ⟨c.val.bucket, ⟨c.val.row.val, leftover_of_no_group c.val.row hB h⟩, c.val.column⟩
  | some (g, x) =>
    .inr (⟨c.val.bucket, g⟩, ⟨(x, c.val.column), by
      simpa [isDirectCell, gridAt, h] using c.property⟩)

private def directPositionCoordinates {sh : Shape M} {addr : Fin M → Fin m}
    {P : Partition B} : DirectPosition sh addr P → sh.Bucket × Fin M × Fin B
  | .inl ⟨b, i, y⟩ => (b, i.val, y)
  | .inr (g, p) => (g.bucket, (g.group.row p.val.1).val, p.val.2)

private theorem directPositionCoordinates_eq (sh : Shape M) (addr : Fin M → Fin m)
    (P : Partition B) (hB : 0 < B) (c : {c : sh.Cell B // isDirectCell sh addr P c}) :
    directPositionCoordinates (directPosition sh addr P hB c) =
      (c.val.bucket, c.val.row.val, c.val.column) := by
  unfold directPosition
  split
  · rfl
  · rename_i g x h
    change (c.val.bucket, (g.row x).val, c.val.column) = _
    rw [groupAt_row h]

private theorem cellCoordinates_injective (sh : Shape M) (B : ℕ) :
    Function.Injective (fun c : sh.Cell B => (c.bucket, c.row.val, c.column)) := by
  rintro ⟨b, i, y⟩ ⟨b', i', y'⟩ eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, hi, rfl⟩ := eq
  have hrow : i = i' := Subtype.ext hi
  cases hrow
  rfl

private theorem card_leftoverPosition (sh : Shape M) (addr : Fin M → Fin m) (B : ℕ) :
    Fintype.card (LeftoverPosition sh addr B) = leftoverCellCount sh addr B := by
  rw [Fintype.card_sigma, Fintype.sum_sigma, leftoverCellCount, Finset.mul_sum]
  simp [Nat.mul_comm, Nat.mul_assoc]

private theorem directCells_length_le (sh : Shape M) (addr : Fin M → Fin m)
    (P : Partition B) (hB : 0 < B) :
    (directCells sh addr P).length ≤ leftoverCellCount sh addr B +
      (grids sh addr B).card * P.exceptional.card := by
  let ds := directCells sh addr P
  have hd : ds.Nodup := (cells_nodup sh B).filter _
  let locate (i : Fin ds.length) : DirectPosition sh addr P :=
    directPosition sh addr P hB
      ⟨ds.get i, (List.mem_filter.mp (List.get_mem ds i)).2⟩
  have hloc : Function.Injective locate := by
    intro i j eq
    apply hd.injective_get
    apply cellCoordinates_injective
    have hc := congrArg directPositionCoordinates eq
    simpa only [locate, directPositionCoordinates_eq] using hc
  have hcard := Fintype.card_le_of_injective _ hloc
  simpa only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
    card_leftoverPosition, grids, Finset.card_univ] using hcard

private theorem sum_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [List.finRange, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem gridOrder_length (sh : Shape M) (addr : Fin M → Fin m) (B : ℕ) :
    (gridOrder sh addr B).length = (grids sh addr B).card := by
  simp [gridOrder, rowGroupOrder, grids, List.length_flatMap, sum_finRange, Grid, Shape.Bucket,
    RowGroup, Fintype.card_sigma, Fintype.sum_sigma]

private theorem rowBuckets_length (sh : Shape M) : sh.rowBuckets.length = sh.rowBucketCount := by
  simp [Shape.rowBuckets, List.length_flatMap, sum_finRange, Shape.rowBucketCount, Nat.mul_comm]

private theorem firstCount_eq (L : RealisationLayout k M) :
    L.firstCount m = ∑ i : Fin L.count, (1 + m * (L.shape i).bucketCount * L.width i) := by
  simp only [RealisationLayout.firstCount, RealisationLayout.firstRecipes, List.length_flatMap,
    List.length_cons, sum_finRange, List.length_map, List.length_finRange]
  simp [Shape.bucketCount, Finset.sum_mul, Finset.mul_sum, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc, Nat.add_comm]

private def secondEntries (s : Schedule k) (a : Addresses k M m)
    (i : Fin k) (B : ℕ) (sh : Shape M) : ℕ :=
  if h : i.val + 1 < k then
    let ν := RealisationLayout.asStep i h
    let P := partition B (s.r M ν)
    (directCells sh (a ν.round) P).length +
      (grids sh (a ν.round) B).card * P.matchings.card
  else sh.rowBucketCount

private theorem secondCount_eq (L : RealisationLayout k M) (s : Schedule k)
    (a : Fin L.count → Addresses k M m) :
    L.secondCount s a = ∑ i : Fin L.count, (1 + secondEntries s (a i) (L.round i) (L.width i)
      (L.shape i)) := by
  simp only [RealisationLayout.secondCount, RealisationLayout.secondRecipes, List.length_flatMap,
    sum_finRange, List.length_cons, secondEntries]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm 1]
  split
  · simp [List.length_flatMap, gridOrder_length, Partition.matchings,
      List.toFinset_card_of_nodup (matchingOrder_nodup _ _)]
  · simp [rowBuckets_length]

private theorem privateSums_le_selectorCharges (ℓ₁ ℓ₂ r gridCount matchingCount : ℕ) :
    gridCount * matchingCount ≤ (selectorCharges ℓ₁ ℓ₂ r gridCount matchingCount).total := by
  unfold selectorCharges
  dsimp only
  split
  · rename_i hz
    simp [hz, SelectorCharges.total]
  · have hD : 0 < digitBase r := by simp [digitBase]
    have hSlots := Nat.le_mul_of_pos_left (gridCount * matchingCount) hD
    simp only [SelectorCharges.total]
    omega

private theorem sum_levels_le {Node : Type*} (nodes : List Node)
    (level count : Node → ℕ) (k : ℕ) :
    (∑ t ∈ Finset.range k, ((nodes.filter fun n => decide (level n = t)).map count).sum) ≤
      (nodes.map count).sum := by
  induction nodes with
  | nil => simp
  | cons node nodes ih =>
    calc
      _ = (∑ t ∈ Finset.range k, if level node = t then count node else 0) +
          (∑ t ∈ Finset.range k, ((nodes.filter fun n => decide (level n = t)).map count).sum) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        by_cases h : level node = t <;> simp [h]
      _ ≤ _ := by
        rw [Finset.sum_ite_eq, List.map_cons, List.sum_cons]
        exact Nat.add_le_add (by split <;> simp) ih

namespace ConstructionInputs

variable {α : ℝ} (c : ConstructionInputs k M m α)

private def nodeRecipeCount (node : ForestNodeShape k M c.rootCount c.pBits) : ℕ :=
  let w := c.schedule.B M node.round
  let a := c.rootAddresses node.address.root
  (1 + m * node.shape.bucketCount * w) + (1 + secondEntries c.schedule a node.round w node.shape)

private theorem nodeRecipeCount_le (node : c.Node) :
    c.nodeRecipeCount node.publicShape ≤ c.nodeListCost node := by
  let s := c.schedule
  let sh := node.state.shape
  let w := s.B M node.round
  let a := c.rootAddresses node.address.root
  have hTables : m * sh.bucketCount * w ≤ tableCount sh node.round m w := by
    simp only [tableCount, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt node.round.isLt)
  change (1 + m * sh.bucketCount * w) + (1 + secondEntries s a node.round w sh) ≤
    c.nodeListCost node
  unfold secondEntries nodeListCost
  dsimp only
  by_cases h : node.round.val + 1 < k
  · have hstep : node.round.val < k - 1 := by omega
    let ν : Step k := ⟨node.round.val, hstep⟩
    let P := roundPartition (M := M) s ν
    have hDirect : (directCells sh (a ν.round) P).length ≤
        leftoverCount s ν a sh + exceptionalCount s ν a sh :=
      directCells_length_le sh (a ν.round) P (s.B_pos M ν.round)
    have hSums : (grids sh (a ν.round) w).card * P.matchings.card ≤
        (c.nodeSelectorCharges ν a sh).total :=
      privateSums_le_selectorCharges _ _ _ _ _
    rw [dite_eq_left h, dite_eq_left hstep]
    change (1 + m * sh.bucketCount * w) + (1 + ((directCells sh (a ν.round) P).length +
      (grids sh (a ν.round) w).card * P.matchings.card)) ≤
      2 + tableCount sh node.round m w + leftoverCount s ν a sh + exceptionalCount s ν a sh +
        (c.nodeSelectorCharges ν a sh).total
    omega
  · have hlast : ¬ node.round.val < k - 1 := by omega
    rw [dite_eq_right h, dite_eq_right hlast]
    change (1 + m * sh.bucketCount * w) + (1 + sh.rowBucketCount) ≤
      2 + tableCount sh node.round m w + sh.rowBucketCount
    omega

private theorem levelRecipeCount_le (hA : c.schedule.Admissible) {F : List c.Node}
    (hshape : forestPublicShape F = c.forestShape hA) (t : ℕ) :
    (c.levelLayout hA t).firstCount m +
      (c.levelLayout hA t).secondCount c.schedule (c.levelAddresses hA t) ≤
      ((levelNodes F t).map c.nodeListCost).sum := by
  have hnodes : c.levelShapes hA t = forestPublicShape (levelNodes F t) := by
    rw [levelShapes, ← hshape, forestPublicShape, List.filter_map]
    rfl
  rw [firstCount_eq, secondCount_eq, ← Finset.sum_add_distrib]
  change (∑ i : Fin (c.levelShapes hA t).length, c.nodeRecipeCount ((c.levelShapes hA t)[i.val])) ≤ _
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map, hnodes, forestPublicShape, List.map_map]
  clear hshape hnodes
  induction levelNodes F t with
  | nil => simp
  | cons node nodes ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    exact Nat.add_le_add (c.nodeRecipeCount_le node) ih

private theorem levelLists_le_total_of_shape (hA : c.schedule.Admissible) {F : List c.Node}
    (hshape : forestPublicShape F = c.forestShape hA) :
    (∑ t ∈ Finset.range k, ((c.levelLayout hA t).firstCount m +
      (c.levelLayout hA t).secondCount c.schedule (c.levelAddresses hA t))) ≤
      c.recursiveListTotal F := by
  calc
    _ ≤ ∑ t ∈ Finset.range k, ((levelNodes F t).map c.nodeListCost).sum :=
      Finset.sum_le_sum fun t _ => c.levelRecipeCount_le hA hshape t
    _ ≤ (F.map c.nodeListCost).sum := sum_levels_le F ForestNode.level c.nodeListCost k
    _ ≤ _ := Nat.le_add_left _ _

/-- The recipe-list lengths at the k levels of the construction's forest fit within Λ. -/
theorem levelLists_le_recursiveListTotal (hA : c.schedule.Admissible)
    (X : c.RootArrays) (weights : c.Weights) (hX : c.BitRoots X) :
    (∑ t ∈ Finset.range k, ((c.levelLayout hA t).firstCount m +
      (c.levelLayout hA t).secondCount c.schedule (c.levelAddresses hA t))) ≤
      c.recursiveListTotal (c.forest hA X weights) := by
  have hBits : 0 < c.pBits := by
    have hOrder := c.groupOrder_bounds (firstRound c.setup.rounds_pos)
    have hRows := c.setup.rows_pos
    by_contra! hb
    have he : c.pBits = 0 := by omega
    rw [he, pow_zero] at hOrder
    omega
  obtain ⟨_, _, _, hshape, _⟩ := Obfuscation.lem_descent_terminates c.setup c.schedule hA
    c.rootCount c.pBits c.rootAddresses hBits c.invocationRule weights X hX
  exact c.levelLists_le_total_of_shape hA hshape

end ConstructionInputs

end Obfuscation.Bilinear

end
