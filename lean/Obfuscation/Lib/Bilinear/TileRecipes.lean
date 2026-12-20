module

public import Obfuscation.Lib.Bilinear.TileSymbolic
public import Obfuscation.Lib.Bilinear.TileDirect
public import Obfuscation.Lib.Bilinear.LayerPositions
public import Obfuscation.Lib.Bilinear.Floors
public import Obfuscation.Defs.Bilinear.Realisation

/-!
Outside Lean: Lean's list congruences and indexing operations (`List.flatMap_congr`,
`List.map_congr_left`, `List.getElem_map`) and Mathlib's finite list sums (`List.sum_toFinset`).

Checks that the public realization recipes translate to original array ordinals and concrete
second-side products and sums.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m : ℕ}

def TileSymbolicState.align {v v' : Fin k} {B : ℕ} (S : TileSymbolicState M m v B) (h : v = v') :
    TileSymbolicState M m v' B :=
  ⟨S.shape, S.width_pos, S.multiplier, fun b i => h ▸ S.multiplierLength b i, S.column⟩

theorem TileSymbolicState.eval_align {v v' : Fin k} {B : ℕ} (S : TileSymbolicState M m v B) (h : v = v')
    (X : Arrays k M m) : (S.align h).eval X = RealisationLayout.alignRound (S.eval X) h := by
  cases h
  rfl

structure TileLayoutLabels (L : RealisationLayout k M) (m : ℕ) where
  width_pos : ∀ i, 0 < L.width i
  multiplier : ∀ (i : Fin L.count) (b : (L.shape i).Bucket),
    (L.shape i).Row b.1 → List (TileArrayIndex k M m)
  multiplierLength : ∀ i b row, (multiplier i b row).length = (L.round i).val
  column : ∀ i, (L.shape i).Bucket → Fin (L.width i) → Fin M

namespace TileLayoutLabels

variable {L : RealisationLayout k M} (T : TileLayoutLabels L m) (s : Schedule k)
    (a : Fin L.count → Addresses k M m)

def member (i : Fin L.count) : TileSymbolicState M m (L.round i) (L.width i) :=
  ⟨L.shape i, T.width_pos i, T.multiplier i, T.multiplierLength i, T.column i⟩

def states (X : Arrays k M m) : L.States m := fun i => ⟨(T.member i).eval X, rfl⟩

theorem state_eq (X : Arrays k M m) (i : Fin L.count) : L.state (T.states X) i = (T.member i).eval X := rfl

def firstOrdinals : List ℕ :=
  (List.finRange L.count).flatMap fun i =>
    0 :: (List.finRange (L.shape i).historyCount).flatMap fun h =>
      (List.finRange ((L.shape i).buckets h)).flatMap fun b =>
        (List.finRange (L.width i)).flatMap fun y =>
          (List.finRange m).map fun addr => tileArrayOrdinal (L.round i) addr (T.column i ⟨h, b⟩ y)

theorem firstOrdinals_length : T.firstOrdinals.length = L.firstCount m := by
  unfold firstOrdinals RealisationLayout.firstCount RealisationLayout.firstRecipes
  simp only [List.length_flatMap, List.length_cons, List.length_map,
    List.length_finRange]

theorem firstOrdinals_eval (X : Arrays k M m) :
    T.firstOrdinals.map (fun j => (tileFirstList X)[j]?.getD 0) =
      (L.firstRecipes m).map (fun p => p.2 (T.states X)) := by
  unfold firstOrdinals RealisationLayout.firstRecipes
  simp only [List.map_flatMap, List.map_cons, List.map_map, Function.comp_def, tileFirstList,
    List.getElem?_cons_zero, Option.getD_some]
  apply List.flatMap_congr
  intro i _
  congr 1
  apply List.flatMap_congr
  intro h _
  apply List.flatMap_congr
  intro b _
  apply List.flatMap_congr
  intro y _
  apply List.map_congr_left
  intro addr _
  change (tileFirstList X)[tileArrayOrdinal (L.round i) addr (T.column i ⟨h, b⟩ y)]?.getD 0 =
    X (L.round i) addr (T.column i ⟨h, b⟩ y)
  rw [tileFirstList_get_array, Option.getD_some]

def privateWords {B : ℕ} (ν : Step k) (S : TileSymbolicState M m ν.round B) (addr : Addresses k M m)
    (g : Grid S.shape (addr ν.round) B) (C : Finset (GridCell B)) : TileSum :=
  ((gridCellOrder B).filter fun p => decide (p ∈ C)).map fun p =>
    (S.remainderWord ν addr g p.1 p.2).map TileArrayIndex.code

def tileSumValue (X : Arrays k M m) (words : TileSum) : ℤ :=
  (words.map (fun word => (word.map (TileEntry.value X)).prod)).sum

theorem privateWords_eval {B : ℕ} (ν : Step k) (S : TileSymbolicState M m ν.round B) (addr : Addresses k M m)
    (g : Grid S.shape (addr ν.round) B) (C : Finset (GridCell B)) (X : Arrays k M m) :
    tileSumValue X (privateWords ν S addr g C) = privateSum (S.eval X) addr g C := by
  classical
  let cells := (gridCellOrder B).filter fun p => decide (p ∈ C)
  have hCells : cells.toFinset = C := by
    ext p
    simp [cells, gridCell_mem_order]
  have hNodup := (gridCellOrder_nodup B).filter fun p => decide (p ∈ C)
  let value := fun c : GridCell B => remainder (S.eval X) addr g c.1 c.2
  have hSum : C.sum value = (cells.map value).sum := hCells ▸ List.sum_toFinset value hNodup
  change _ = C.sum value
  rw [hSum]
  unfold tileSumValue privateWords
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  exact (tileWordValue_code X _).trans (TileSymbolicState.remainderWord_value ν S addr g c.1 c.2 X)

def secondDescriptions : List (List ℕ × Option TileSum) :=
  (List.finRange L.count).flatMap fun i =>
    (L.constantKey i, none) ::
      if h : (L.round i).val + 1 < k then
        let ν := RealisationLayout.asStep (L.round i) h
        let addr := a i ν.round
        let P := partition (L.width i) (s.r M ν)
        let ds := (directCells (L.shape i) addr P).map fun c =>
          (L.directKey i c, some [((T.member i).cellWord (a i) c).map TileArrayIndex.code])
        let ps := (gridOrder (L.shape i) addr (L.width i)).flatMap fun g =>
          P.matchingOrder.map fun C =>
            (L.sumKey i g C, some (privateWords ν ((T.member i).align (RealisationLayout.asStep_round (L.round i) h).symm)
              (a i) g C))
        ds ++ ps
      else
        (L.shape i).rowBuckets.map fun p =>
          (L.multiplierKey i p.1 p.2, some [(T.multiplier i p.1 p.2).map TileArrayIndex.code])

theorem secondDescriptions_eval (X : Arrays k M m) :
    (T.secondDescriptions s a).map (fun p => (p.1, p.2.elim 1 (tileSumValue X))) =
      (L.secondRecipes s a).map (fun p => (p.1, p.2 (T.states X))) := by
  unfold secondDescriptions RealisationLayout.secondRecipes
  simp only [List.map_flatMap, List.map_cons]
  apply List.flatMap_congr
  intro i _
  congr 1
  by_cases h : (L.round i).val + 1 < k
  · simp only [dite_eq_left h, List.map_append, List.map_flatMap, List.map_map, Function.comp_def, Option.elim_some]
    congr 1
    · apply List.map_congr_left
      intro c _
      simp only [tileSumValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        tileWordValue_code, state_eq]
      exact congrArg (Prod.mk (L.directKey i c)) (TileSymbolicState.cellWord_value (T.member i) (a i) c X)
    · apply List.flatMap_congr
      intro g _
      apply List.map_congr_left
      intro C _
      exact congrArg (Prod.mk (L.sumKey i g C))
        (privateWords_eval _ ((T.member i).align (RealisationLayout.asStep_round (L.round i) h).symm) (a i) g C X)
  · simp only [dite_eq_right h, List.map_map, Function.comp_def, Option.elim_some]
    apply List.map_congr_left
    intro p _
    simp only [tileSumValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      tileWordValue_code, state_eq]
    rfl

theorem firstOrdinals_bounded {n : ℕ} (hn : n ∈ T.firstOrdinals) : n < 1 + k * m * M := by
  unfold firstOrdinals at hn
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hn
  rcases List.mem_cons.mp hi with h | h
  · subst n
    omega
  obtain ⟨h₁, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨y, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨addr, _, rfl⟩ := List.mem_map.mp h
  let X : Arrays k M m := fun _ _ _ => 1
  have hp := tileFirstList_get_array X (L.round i) addr (T.column i ⟨h₁, b⟩ y)
  by_contra hOut
  have hLen := (tileFirstList_length X).trans_le (Nat.le_of_not_gt hOut)
  rw [List.getElem?_eq_none_iff.mpr hLen] at hp
  nomatch hp

theorem secondDescriptions_none {key : List ℕ} (h : (key, none) ∈ T.secondDescriptions s a) :
    ∃ i, key = L.constantKey i := by
  unfold secondDescriptions at h
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  refine ⟨i, ?_⟩
  rcases List.mem_cons.mp hi with he | he
  · exact congrArg Prod.fst he
  · split at he
    · rcases List.mem_append.mp he with hd | hp
      · obtain ⟨c, _, ho⟩ := List.mem_map.mp hd
        have ho' := congrArg Prod.snd ho
        cases ho'
      · obtain ⟨g, _, hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨C, _, ho⟩ := List.mem_map.mp hp
        have ho' := congrArg Prod.snd ho
        cases ho'
    · obtain ⟨p, _, ho⟩ := List.mem_map.mp he
      have ho' := congrArg Prod.snd ho
      cases ho'

private theorem privateWords_bounded {B : ℕ} (ν : Step k) (S : TileSymbolicState M m ν.round B)
    (addr : Addresses k M m) (g : Grid S.shape (addr ν.round) B) {r : ℕ} (hr : 0 < r)
    (C : Finset (GridCell B)) (hC : C ∈ (partition B r).matchings) (hRM : r ≤ M) :
    (privateWords ν S addr g C).length ≤ M ∧
      ∀ word ∈ privateWords ν S addr g C, word.length ≤ k ∧ ∀ p ∈ word, p.Valid k M m := by
  classical
  let cells := (gridCellOrder B).filter fun p => decide (p ∈ C)
  have hCells : cells.toFinset = C := by ext p; simp [cells, gridCell_mem_order]
  have hNodup := (gridCellOrder_nodup B).filter fun p => decide (p ∈ C)
  have hLen : cells.length = C.card := (List.toFinset_card_of_nodup hNodup).symm.trans (congrArg Finset.card hCells)
  refine ⟨?_, ?_⟩
  · change (cells.map _).length ≤ _
    rw [List.length_map, hLen]
    exact (partition_matching_card_le hr hC).trans hRM
  · intro w hw
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
    rw [List.length_map]
    refine ⟨TileSymbolicState.remainderWord_length ν S addr g p.1 p.2, ?_⟩
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact q.code_valid

theorem secondDescriptions_valid (hM : 0 < M) (hA : s.Admissible)
    {key : List ℕ} {sum : TileSum} (h : (key, some sum) ∈ T.secondDescriptions s a) :
    sum.length ≤ M ∧ ∀ word ∈ sum, word.length ≤ k ∧ ∀ p ∈ word, p.Valid k M m := by
  have hOneWord (w : List (TileArrayIndex k M m)) (hw : w.length ≤ k) :
      ([w.map TileArrayIndex.code] : TileSum).length ≤ M ∧
        ∀ word ∈ [w.map TileArrayIndex.code], word.length ≤ k ∧ ∀ p ∈ word, p.Valid k M m := by
    refine ⟨hM, ?_⟩
    intro p hp
    rw [List.mem_singleton.mp hp, List.length_map]
    refine ⟨hw, ?_⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.code_valid
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp hi with he | he
  · have ho := congrArg Prod.snd he
    cases ho
  · by_cases hRound : (L.round i).val + 1 < k
    · simp only [dite_eq_left hRound] at he
      rcases List.mem_append.mp he with hd | hp
      · obtain ⟨c, _, heq⟩ := List.mem_map.mp hd
        have hs := Option.some.inj (congrArg Prod.snd heq)
        rw [← hs]
        exact hOneWord _ (TileSymbolicState.cellWord_length (T.member i) (a i) c).le
      · obtain ⟨g, _, hp⟩ := List.mem_flatMap.mp hp
        obtain ⟨C, hC, heq⟩ := List.mem_map.mp hp
        have hs := Option.some.inj (congrArg Prod.snd heq)
        rw [← hs]
        exact privateWords_bounded _ _ _ _ (s.r_pos M _) C (List.mem_toFinset.mpr hC) (s.r_le hM hA _)
    · simp only [dite_eq_right hRound] at he
      obtain ⟨p, _, heq⟩ := List.mem_map.mp he
      have hs := Option.some.inj (congrArg Prod.snd heq)
      rw [← hs]
      exact hOneWord _ ((T.multiplierLength i p.1 p.2).trans_le (L.round i).isLt.le)

end TileLayoutLabels

end Obfuscation.Bilinear

end
