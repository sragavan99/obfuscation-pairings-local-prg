module

public import Obfuscation.Statements.cor_layer_realise
public import Obfuscation.Lib.Bilinear.RealisationInduction
public import Obfuscation.Lib.Bilinear.LayerPositions
public import Obfuscation.Lib.Bilinear.CrossCellFacts
public import Obfuscation.Lib.Bilinear.CrossListFacts

/-!
Outside Lean: Mathlib.Algebra.BigOperators.Group.Finset.Basic (`Finset.sum_erase_add`,
`Finset.sum_insert`, `Fintype.prod_eq_single`), and Mathlib.Data.Finset.Card
(`Finset.card_erase_of_mem`, `List.toFinset_card_of_nodup`).

Proof of `cor_layer_realise`, matching every local expansion term with its public list coordinates.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators
open RealisationLayout

variable {k M m : ℕ} {L : RealisationLayout k M} {s : Schedule k}
    {a : Fin L.count → Addresses k M m}

private theorem first_const_index (i : Fin L.count) :
    ∃ p : Fin (L.firstCount m), (L.firstRecipes m).get p = (L.constantKey i, fun _ => 1) := by
  apply List.get_of_mem
  unfold RealisationLayout.firstRecipes
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_self⟩

private theorem first_table_index (i : Fin L.count) (b : (L.shape i).Bucket)
    (y : Fin (L.width i)) (addr : Fin m) :
    ∃ p : Fin (L.firstCount m), (L.firstRecipes m).get p =
      (L.tableKey i b y addr, fun E => (L.state E i).table ⟨L.round i, le_rfl⟩ b y addr) := by
  apply List.get_of_mem
  unfold RealisationLayout.firstRecipes
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_of_mem _ ?_⟩
  refine List.mem_flatMap.mpr ⟨b.1, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨b.2, List.mem_finRange _, ?_⟩
  exact List.mem_flatMap.mpr ⟨y, List.mem_finRange _, List.mem_map.mpr
    ⟨addr, List.mem_finRange _, by cases b; rfl⟩⟩

private theorem second_multiplier_index (i : Fin L.count)
    (h : ¬ (L.round i).val + 1 < k) (b : (L.shape i).Bucket) (row : (L.shape i).Row b.1) :
    ∃ q : Fin (L.secondCount s a), (L.secondRecipes s a).get q =
      (L.multiplierKey i b row, fun E => (L.state E i).multiplier b row) := by
  apply List.get_of_mem
  unfold RealisationLayout.secondRecipes
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_of_mem _ ?_⟩
  rw [dite_eq_right h]
  exact List.mem_map.mpr ⟨⟨b, row⟩, Shape.rowBucket_mem_rowBuckets b row, rfl⟩

private theorem second_direct_index (i : Fin L.count) (h : (L.round i).val + 1 < k)
    (c : (L.shape i).Cell (L.width i))
    (hd : isDirectCell (L.shape i) (a i (RealisationLayout.asStep (L.round i) h).round)
      (partition (L.width i) (s.r M (RealisationLayout.asStep (L.round i) h))) c) :
    ∃ q : Fin (L.secondCount s a), (L.secondRecipes s a).get q =
      (L.directKey i c, fun E => (L.state E i).value (a i) c) := by
  apply List.get_of_mem
  unfold RealisationLayout.secondRecipes
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_of_mem _ ?_⟩
  rw [dite_eq_left h]
  dsimp only
  exact List.mem_append_left _ (List.mem_map.mpr ⟨c,
    List.mem_filter.mpr ⟨Shape.mem_cells _ c, hd⟩, rfl⟩)

private theorem second_private_index (i : Fin L.count) (h : (L.round i).val + 1 < k)
    (g : Grid (L.shape i) (a i (RealisationLayout.asStep (L.round i) h).round) (L.width i))
    (C : ↥(partition (L.width i) (s.r M (RealisationLayout.asStep (L.round i) h))).matchings) :
    ∃ q : Fin (L.secondCount s a), (L.secondRecipes s a).get q =
      (L.sumKey i g C.val, fun E =>
        privateSum (ν := RealisationLayout.asStep (L.round i) h)
          (RealisationLayout.alignRound (L.state E i) (RealisationLayout.asStep_round (L.round i) h).symm)
          (a i) g C.val) := by
  apply List.get_of_mem
  unfold RealisationLayout.secondRecipes
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_of_mem _ ?_⟩
  rw [dite_eq_left h]
  dsimp only
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, grid_mem_gridOrder g,
    List.mem_map.mpr ⟨C.val, List.mem_toFinset.mp C.property, rfl⟩⟩)

private theorem packed_cell_value {v v' : Fin k} {w w' : ℕ}
    {S : State M m v w} {S' : State M m v' w'} (a₀ : Addresses k M m)
    (hp : packState S = packState S') (c : S.Cell) (c' : S'.Cell) (hc : c.code = c'.code) :
    S.value a₀ c = S'.value a₀ c' := by
  have hv : v = v' := congrArg Sigma.fst hp
  subst v'
  have hrest : (⟨w, S⟩ : Σ w : ℕ, State M m v w) = ⟨w', S'⟩ := eq_of_heq
    ((Sigma.mk.inj_iff.mp hp).2)
  have hw : w = w' := congrArg Sigma.fst hrest
  subst w'
  have hS : S = S' := eq_of_heq (Sigma.mk.inj_iff.mp hrest).2
  subst S'
  exact congrArg (S.value a₀) (shapeCell_code_injective S.shape hc)

private theorem find_cell_by_code {sh sh' : Shape M} {B B' : ℕ}
    (hsh : sh = sh') (hB : B = B') (target : sh'.Cell B') :
    ∃ c, (sh.cells B).find? (fun z => z.code == target.code) = some c ∧ c.code = target.code := by
  subst sh' B'
  have hs : ((sh.cells B).find? (fun z => z.code == target.code)).isSome := by
    exact List.find?_isSome.mpr ⟨target, Shape.mem_cells _ target, by simp⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨c, hc, beq_iff_eq.mp (List.find?_some (p := fun z : sh.Cell B => z.code == target.code) hc)⟩

private theorem cellCount_pos_of_cell {sh : Shape M} {B : ℕ} (u : sh.Cell B) :
    0 < sh.cellCount B := by
  unfold Shape.cellCount Shape.rowBucketCount
  have hrow : 0 < (sh.rows u.bucket.1).card := Finset.card_pos.mpr ⟨_, u.row.property⟩
  exact Nat.mul_pos (Fin.pos u.column) ((Nat.mul_pos hrow (Fin.pos u.bucket.2)).trans_le
    (Finset.single_le_sum (f := fun h => (sh.rows h).card * sh.buckets h)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u.bucket.1)))

private theorem mapM_some_attach {U V : Type} (xs : List U) (f : U → Option V)
    (g : ∀ u ∈ xs, V) (hf : ∀ u (hu : u ∈ xs), f u = some (g u hu)) :
    xs.mapM f = some (xs.attach.map fun u => g u.val u.property) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    rw [List.mapM_cons, hf u List.mem_cons_self]
    simp only [List.attach_cons, List.map_cons, List.map_map]
    rw [ih (fun u hu => g u (List.mem_cons_of_mem _ hu))
      (fun u hu => hf u (List.mem_cons_of_mem _ hu))]
    rfl

private theorem sum_map_toFinset {U : Type} [DecidableEq U] (xs : List U) (hn : xs.Nodup)
    (f : U → ℤ) : (xs.map f).sum = ∑ u ∈ xs.toFinset, f u := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    have ⟨hu, hxs⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hu)]
    simp only [List.map_cons, List.sum_cons, ih hxs]

private theorem aligned_value {v v' : Fin k} {B : ℕ} (S : State M m v B)
    (hv : v = v') (a₀ : Addresses k M m) (c : S.Cell) :
    (RealisationLayout.alignRound S hv).value a₀ c = S.value a₀ c := by
  subst v'
  rfl

private theorem terminal_value (i : Fin L.count) (h : ¬ (L.round i).val + 1 < k)
    (E : L.States m) (c : (L.shape i).Cell (L.width i)) :
    (L.state E i).value (a i) c = (L.state E i).table ⟨L.round i, le_rfl⟩
      c.bucket c.column (a i (L.round i) c.row.val) * (L.state E i).multiplier c.bucket c.row := by
  let now : Remaining (L.round i) := ⟨L.round i, le_rfl⟩
  unfold State.value
  rw [Fintype.prod_eq_single now, mul_comm]
  intro r hr
  exfalso
  apply hr
  apply Subtype.ext
  apply Fin.ext
  have hx := r.val.isLt
  have hle : (L.round i).val ≤ r.val.val := r.property
  change r.val.val = (L.round i).val
  omega

private theorem expansion_terminal (i : Fin L.count) (c : (L.shape i).Cell (L.width i))
    (h : ¬ (L.round i).val + 1 < k) : Nonempty (IndexedExpansion L s a ⟨i, c⟩) := by
  obtain ⟨p, hp⟩ := first_table_index i c.bucket c.column (a i (L.round i) c.row.val)
  obtain ⟨q, hq⟩ := second_multiplier_index (s := s) (a := a) i h c.bucket c.row
  let e : L.Expansion :=
    ⟨L.tableKey i c.bucket c.column (a i (L.round i) c.row.val), L.multiplierKey i c.bucket c.row, [], 1⟩
  refine ⟨⟨e, p, q, by simp [RealisationLayout.localExpansion, h, e],
    congrArg Prod.fst hp, congrArg Prod.fst hq, ?_, by simp [e], by simp [e], ?_⟩⟩
  · intro j he
    have ht := congrArg List.length he
    simp [e, RealisationLayout.multiplierKey, RealisationLayout.constantKey] at ht
  · intro E _
    change _ = ((L.firstRecipes m).get p).2 E * ((L.secondRecipes s a).get q).2 E - _
    rw [hp, hq]
    simpa [e] using terminal_value (a := a) i h E c

private theorem expansion_direct (i : Fin L.count) (c : (L.shape i).Cell (L.width i))
    (h : (L.round i).val + 1 < k)
    (hd : isDirectCell (L.shape i) (a i (RealisationLayout.asStep (L.round i) h).round)
      (partition (L.width i) (s.r M (RealisationLayout.asStep (L.round i) h))) c) :
    Nonempty (IndexedExpansion L s a ⟨i, c⟩) := by
  obtain ⟨p, hp⟩ := first_const_index (m := m) i
  obtain ⟨q, hq⟩ := second_direct_index (s := s) i h c hd
  let e : L.Expansion :=
    ⟨L.constantKey i, L.directKey i c, [], s.r M (RealisationLayout.asStep (L.round i) h)⟩
  refine ⟨⟨e, p, q, ?_, congrArg Prod.fst hp, congrArg Prod.fst hq,
    ?_, s.r_pos _ _, by simp [e], ?_⟩⟩
  · rw [RealisationLayout.localExpansion, dite_eq_left h]
    dsimp only
    rw [ite_eq_left hd]
  · intro j he
    have ht := congrArg List.length he
    simp [e, RealisationLayout.directKey, Shape.Cell.code, RealisationLayout.constantKey] at ht
  · intro E _
    change _ = ((L.firstRecipes m).get p).2 E * ((L.secondRecipes s a).get q).2 E - _
    rw [hp, hq]
    simp [e]


private theorem expansion_matching (i : Fin L.count) (c : (L.shape i).Cell (L.width i))
    (h : (L.round i).val + 1 < k) (hWell : L.WellShaped s) (hPublic : L.PublicClosed s a)
    (hd : isDirectCell (L.shape i) (a i (asStep (L.round i) h).round)
      (partition (L.width i) (s.r M (asStep (L.round i) h))) c = false) :
    Nonempty (IndexedExpansion L s a ⟨i, c⟩) := by
  let ν := asStep (L.round i) h
  let B := L.width i
  let B' := s.B M ν.next
  let r := s.r M ν
  let addr := a i ν.round
  let P := partition B r
  have hv : L.round i = ν.round := (asStep_round (L.round i) h).symm
  have hw : B = s.B M ν.round := (hWell i).2.2 ν hv
  have hB : B = (2 : ℕ) ^ ⌊s.beta ν.round * Real.logb 2 M⌋₊ := hw
  have hCover : ∀ p ∉ P.exceptional, ∃ C ∈ P.matchings, p ∈ C := by
    intro p hp
    obtain ⟨C, hc⟩ := (partition_matching_unique hp).exists
    exact ⟨C.val, C.property, hc⟩
  obtain ⟨g, p, C, hp, hcell, hmatch⟩ := matchingAtCell_of_not_direct P hCover c hd
  have hCap : C.val.card ≤ r := partition_matching_card_le (s.r_pos M ν) C.property
  let terms := (gridCellOrder B).filter fun q => decide (q ∈ C.val.erase p)
  have hTerms (q : GridCell B) : q ∈ terms ↔ q ∈ C.val.erase p := by
    simp [terms, gridCell_mem_order]
  have hList (q : GridCell B) (hq : q ∈ terms) : q.2 ∈ P.crossList (q.1, p.2) := by
    have ⟨hne, hC⟩ := Finset.mem_erase.mp ((hTerms q).mp hq)
    exact column_mem_crossList_of_crossTerm hB
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, C.val, C.property, hp, hC⟩)
  let S₀ : State M m ν.round B := ⟨L.shape i, (hWell i).2.1, fun _ _ => 0, fun _ _ _ _ => 0⟩
  let stepChild (q : GridCell B) : Option L.Cell := do
    let target ← crossCellUsing (L.shape i) addr P B' g p q
    let j ← L.subtraction i
    let z ← ((L.shape j).cells (L.width j)).find? (fun z => z.code == target.code)
    return ⟨j, z⟩
  let localLaw (q : GridCell B) (w : L.Cell) := ∀ (E : L.States m), L.Closed s a E →
      let S := alignRound (L.state E i) hv
      (L.state E w.1).value (a w.1) w.2 =
        columnFactor S (a i) g p.2 * remainder S (a i) g q.1 q.2
  have hstep (q : GridCell B) (hq : q ∈ terms) :
      ∃ w : L.Cell, stepChild q = some w ∧ (L.round w.1).val = (L.round i).val + 1 ∧ localLaw q w := by
    obtain ⟨target, ht, _, _⟩ :=
      crossCellUsing_of_mem_list ν (a i) S₀ P (s.B_pos M ν.next) g p q (hList q hq)
    have hsize := cellCount_pos_of_cell target
    obtain ⟨j, hj, ha, hr, hwidth, hshape⟩ := hPublic i ν hv hsize
    obtain ⟨z, hz, hcode⟩ := find_cell_by_code hshape hwidth target
    refine ⟨⟨j, z⟩, ?_, ?_, ?_⟩
    · unfold stepChild
      change (crossCellUsing (L.shape i) addr P B' g p q >>= _) = _
      have ht' : crossCellUsing (L.shape i) addr P B' g p q = some target := ht
      rw [ht']
      change (L.subtraction i >>= _) = _
      rw [hj]
      change (((L.shape j).cells (L.width j)).find? (fun z => z.code == target.code) >>= _) = _
      exact congrArg (fun o : Option ((L.shape j).Cell (L.width j)) =>
        o.bind fun z => some (⟨j, z⟩ : L.Cell)) hz
    · rw [hr, hv]
      rfl
    · intro E hE
      let S := alignRound (L.state E i) hv
      have hsize' : 0 < (crossChildUsing ν (a i) S P (s.B_pos M ν.next)).cellCount := hsize
      obtain ⟨j', hj', _, hpack⟩ := hE i ν hv hsize'
      have hsame : j' = j := Option.some.inj (hj'.symm.trans hj)
      subst j'
      obtain ⟨t, ht₂, _, hval⟩ := crossCellUsing_of_mem_list ν (a i) S P
        (s.B_pos M ν.next) g p q (hList q hq)
      have hsameTarget : t = target := Option.some.inj (ht₂.symm.trans ht)
      subst t
      rw [ha]
      exact (packed_cell_value (a i) hpack z target hcode).trans hval.symm
  let child (q : {q // q ∈ terms}) : L.Cell := (hstep q.val q.property).choose
  let children := terms.attach.map child
  have hLookup : terms.mapM stepChild = some children :=
    mapM_some_attach terms stepChild (fun q hq => child ⟨q, hq⟩)
      (fun q hq => (hstep q hq).choose_spec.1)
  have hChildRound (w : L.Cell) (hw' : w ∈ children) :
      (L.round w.1).val = (L.round i).val + 1 := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw'
    exact (hstep q.val q.property).choose_spec.2.1
  have hNodup : terms.Nodup := (gridCellOrder_nodup B).filter _
  have hToFinset : terms.toFinset = C.val.erase p := by
    ext q
    exact List.mem_toFinset.trans (hTerms q)
  have hBranches : children.length + 1 ≤ r := by
    have hlen := List.toFinset_card_of_nodup hNodup
    rw [hToFinset, Finset.card_erase_of_mem hp] at hlen
    have hpos : 0 < C.val.card := Finset.card_pos.mpr ⟨p, hp⟩
    simp only [children, List.length_map, List.length_attach]
    omega
  obtain ⟨pidx, hpidx⟩ := first_table_index i g.bucket p.2 g.group.address
  obtain ⟨qidx, hqidx⟩ := second_private_index (s := s) i h g C
  let e : L.Expansion :=
    ⟨L.tableKey i g.bucket p.2 g.group.address, L.sumKey i g C.val, children, r⟩
  refine ⟨⟨e, pidx, qidx, ?_, congrArg Prod.fst hpidx, congrArg Prod.fst hqidx,
    ?_, hBranches, hChildRound, ?_⟩⟩
  · rw [RealisationLayout.localExpansion, dite_eq_left h]
    dsimp only
    rw [ite_eq_right (Bool.eq_false_iff.mp hd)]
    rw [show matchingAtCell (L.shape i) addr P c = some (g, p, C) from hmatch]
    change (terms.mapM stepChild >>= _) = some e
    rw [hLookup]
    rfl
  · intro j he
    have htag := congrArg (fun key : List ℕ => key[1]?) he
    simp [e, RealisationLayout.sumKey, RealisationLayout.constantKey] at htag
  · intro E hE
    let S := alignRound (L.state E i) hv
    let factor (q : GridCell B) := columnFactor S (a i) g p.2 * remainder S (a i) g q.1 q.2
    have hSum : (children.map fun w => (L.state E w.1).value (a w.1) w.2).sum =
        ∑ q ∈ C.val.erase p, factor q := by
      calc
        _ = (terms.attach.map fun q => factor q.val).sum := by
          apply congrArg List.sum
          rw [List.map_map]
          apply List.map_congr_left
          intro q _
          exact (hstep q.val q.property).choose_spec.2.2 E hE
        _ = (terms.map factor).sum := congrArg List.sum (List.attach_map_val (f := factor))
        _ = _ := by rw [sum_map_toFinset terms hNodup factor, hToFinset]
    have hSameTable :
        (L.state E i).table ⟨L.round i, le_rfl⟩ g.bucket p.2 g.group.address =
          columnFactor S (a i) g p.2 := by
      apply congrArg (fun t => (L.state E i).table t g.bucket p.2 g.group.address)
      exact Subtype.ext hv
    change _ = ((L.firstRecipes m).get pidx).2 E * ((L.secondRecipes s a).get qidx).2 E -
      (children.map fun w => (L.state E w.1).value (a w.1) w.2).sum
    rw [hpidx, hqidx, hSum]
    dsimp only
    rw [hSameTable, ← aligned_value (L.state E i) hv (a i) c, hcell]
    change S.value (a i) (g.cell p.1 p.2) =
      columnFactor S (a i) g p.2 * privateSum S (a i) g C.val - _
    refine (grid_value_factors S (a i) g p.1 p.2).trans ?_
    have hFactor : columnFactor S (a i) g p.2 * privateSum S (a i) g C.val =
        ∑ q ∈ C.val, factor q :=
      Finset.mul_sum C.val (fun q => remainder S (a i) g q.1 q.2) _
    change factor p = columnFactor S (a i) g p.2 * privateSum S (a i) g C.val - _
    rw [hFactor, ← Finset.sum_erase_add C.val factor hp, add_sub_cancel_left]

theorem indexed_expansion_exists (hWell : L.WellShaped s) (hPublic : L.PublicClosed s a)
    (u : L.Cell) : Nonempty (IndexedExpansion L s a u) := by
  obtain ⟨i, c⟩ := u
  by_cases h : (L.round i).val + 1 < k
  · let ν := asStep (L.round i) h
    cases hd : isDirectCell (L.shape i) (a i ν.round) (partition (L.width i) (s.r M ν)) c
    · exact expansion_matching i c h hWell hPublic hd
    · exact expansion_direct i c h hd
  · exact expansion_terminal i c h

end Obfuscation.Bilinear

namespace Obfuscation

open Bilinear

theorem cor_layer_realise : Statements.cor_layer_realise := by
  intro k M m α _ s L a hWell hPublic
  exact realisation_from_local (indexed_expansion_exists hWell hPublic)

end Obfuscation

end
