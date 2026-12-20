module

public import Obfuscation.Defs.Bilinear.Realisation

/-!
Outside Lean: Mathlib.Data.List.Nodup (List.nodup_flatMap, List.nodup_iff_injective_get) and Mathlib's
Finset list enumerations.

Checks injectivity of the cell and grid codes and distinct public keys for each list recipe.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

variable {k M m B : ℕ}

private theorem nodup_finRange_flatMap {n : ℕ} {A : Type} (f : Fin n → List A)
    (tag : A → ℕ) (hf : ∀ i, (f i).Nodup) (htag : ∀ i x, x ∈ f i → tag x = i.val) :
    ((List.finRange n).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => hf i, (List.nodup_finRange _).imp ?_⟩
  intro i j hij x hxi hxj
  exact hij (Fin.ext ((htag i x hxi).symm.trans (htag j x hxj)))

private theorem nodup_finRange_map {n : ℕ} {A : Type} (f : Fin n → A)
    (tag : A → ℕ) (htag : ∀ i, tag (f i) = i.val) :
    ((List.finRange n).map f).Nodup :=
  (List.nodup_finRange _).map (fun i j h => Fin.ext ((htag i).symm.trans ((congrArg tag h).trans (htag j))))

theorem shapeCell_code_injective (sh : Shape M) : Function.Injective (Shape.Cell.code (sh := sh) (B := B)) := by
  rintro ⟨⟨h, b⟩, i, j⟩ ⟨⟨h', b'⟩, i', j'⟩ eq
  simp only [Shape.Cell.code, List.cons.injEq, and_true] at eq
  obtain ⟨hh, hb, hi, hj⟩ := eq
  have hEq := Fin.ext hh
  subst h'
  have bEq := Fin.ext hb
  have iEq := Subtype.ext (Fin.ext hi)
  have jEq := Fin.ext hj
  subst b' i' j'
  rfl

theorem grid_code_injective (sh : Shape M) (a : Fin M → Fin m) :
    Function.Injective (Grid.code (sh := sh) (addr := a) (B := B)) := by
  rintro ⟨⟨h, b⟩, ⟨i, j⟩⟩ ⟨⟨h', b'⟩, ⟨i', j'⟩⟩ eq
  simp only [Grid.code, List.cons.injEq, and_true] at eq
  obtain ⟨hh, hb, hi, hj⟩ := eq
  have hEq : h = h' := Fin.ext hh
  subst h'
  have bEq : b = b' := Fin.ext hb
  have iEq : i = i' := Fin.ext hi
  subst b' i'
  have jEq : j = j' := Fin.ext hj
  subst j'
  rfl

theorem shapeCells_nodup (sh : Shape M) (B : ℕ) : (sh.cells B).Nodup := by
  unfold Shape.cells
  refine nodup_finRange_flatMap _ (fun c => c.bucket.1.val) ?_ ?_
  · intro h
    refine nodup_finRange_flatMap _ (fun c => c.bucket.2.val) ?_ ?_
    · intro b
      refine List.nodup_flatMap.mpr ⟨?_, (List.nodup_attach.mpr (Finset.sort_nodup _ _)).imp ?_⟩
      · intro i _
        exact nodup_finRange_map _ (fun c => c.column.val) (fun _ => rfl)
      · intro i j hij c hi hj
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
        obtain ⟨y, _, e⟩ := List.mem_map.mp hj
        exact hij (Subtype.ext ((congrArg (fun c : sh.Cell B => c.row.val) e).symm))
    · intro b c hc
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hi
      rfl
  · intro h c hc
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hc
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hb
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hi
    rfl

theorem gridOrder_nodup (sh : Shape M) (a : Fin M → Fin m) (B : ℕ) : (gridOrder sh a B).Nodup := by
  unfold gridOrder
  refine nodup_finRange_flatMap _ (fun g => g.bucket.1.val) ?_ ?_
  · intro h
    refine nodup_finRange_flatMap _ (fun g => g.bucket.2.val) ?_ ?_
    · intro b
      have hg : (rowGroupOrder sh a B h).Nodup := by
        unfold rowGroupOrder
        refine nodup_finRange_flatMap _ (fun g => g.address.val) ?_ ?_
        · intro x
          exact nodup_finRange_map _ (fun g => g.2.val) (fun _ => rfl)
        · intro x g hg
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
          rfl
      exact hg.map (fun _ _ hg => by cases hg; rfl)
    · intro b g hg
      obtain ⟨grp, _, rfl⟩ := List.mem_map.mp hg
      rfl
  · intro h g hg
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hg
    obtain ⟨grp, _, rfl⟩ := List.mem_map.mp hb
    rfl

private theorem rowBuckets_nodup (sh : Shape M) : sh.rowBuckets.Nodup := by
  unfold Shape.rowBuckets
  refine nodup_finRange_flatMap _ (fun x => x.1.1.val) ?_ ?_
  · intro h
    refine nodup_finRange_flatMap _ (fun x => x.1.2.val) ?_ ?_
    · intro b
      apply (List.nodup_attach.mpr (Finset.sort_nodup _ _)).map
      intro i j he
      exact Subtype.ext (congrArg (fun x : Σ b : sh.Bucket, sh.Row b.1 => x.2.val) he)
    · intro b c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      rfl
  · intro h c hc
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    rfl

theorem firstRecipeKeys_nodup (L : RealisationLayout k M) :
    ((L.firstRecipes m).map Prod.fst).Nodup := by
  unfold RealisationLayout.firstRecipes
  simp only [List.map_flatMap, List.map_cons, List.map_map, Function.comp_def]
  refine nodup_finRange_flatMap _ (fun key => key[0]?.getD 0) ?_ ?_
  · intro i
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hr
      obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hb
      obtain ⟨addr, _, he⟩ := List.mem_map.mp hy
      simp [RealisationLayout.tableKey, RealisationLayout.constantKey] at he
    · refine nodup_finRange_flatMap _ (fun key => key[2]?.getD 0) ?_ ?_
      · intro h
        refine nodup_finRange_flatMap _ (fun key => key[3]?.getD 0) ?_ ?_
        · intro b
          refine nodup_finRange_flatMap _ (fun key => key[4]?.getD 0) ?_ ?_
          · intro y
            exact nodup_finRange_map _ (fun key => key[5]?.getD 0) (fun _ => rfl)
          · intro y x hx
            obtain ⟨addr, _, rfl⟩ := List.mem_map.mp hx
            rfl
        · intro b x hx
          obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hx
          obtain ⟨addr, _, rfl⟩ := List.mem_map.mp hy
          rfl
      · intro h x hx
        obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hx
        obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hb
        obtain ⟨addr, _, rfl⟩ := List.mem_map.mp hy
        rfl
  · intro i x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp hx
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hh
      obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hb
      obtain ⟨addr, _, rfl⟩ := List.mem_map.mp hy
      rfl

private theorem flatMap_gridCodes_injective :
    Function.Injective (fun l : List (GridCell B) => l.flatMap (fun p => [p.1.val, p.2.val])) := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b xs => simp at h
  | cons a xs ih =>
    cases b with
    | nil => simp at h
    | cons b ys =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [show a = b from Prod.ext (Fin.ext h.1) (Fin.ext h.2.1), ih h.2.2]

private theorem matching_key_injective :
    Function.Injective (fun C : Finset (GridCell B) =>
      ((gridCellOrder B).filter fun p => decide (p ∈ C)).flatMap (fun p => [p.1.val, p.2.val])) := by
  intro C C' eq
  have he := flatMap_gridCodes_injective eq
  apply Finset.ext
  intro p
  have hp : p ∈ gridCellOrder B := by
    rcases p with ⟨x, y⟩
    simp [gridCellOrder]
  have h := congrArg (fun l : List (GridCell B) => p ∈ l) he
  simpa only [List.mem_filter, hp, true_and, decide_eq_true_eq] using (iff_of_eq h)

theorem sumKey_pair_eq {L : RealisationLayout k M} {i : Fin L.count} {addr : Fin M → Fin m}
    {g z : Grid (L.shape i) addr (L.width i)} {C D : Finset (GridCell (L.width i))}
    (eq : L.sumKey i g C = L.sumKey i z D) : g = z ∧ C = D := by
  simp only [RealisationLayout.sumKey, Grid.code, List.cons_append, List.nil_append,
    List.cons.injEq, true_and] at eq
  obtain ⟨h₀, h₁, h₂, h₃, hC⟩ := eq
  refine ⟨grid_code_injective _ _ ?_, matching_key_injective hC⟩
  simp only [Grid.code, h₀, h₁, h₂, h₃]

private theorem multiplierKey_injective (L : RealisationLayout k M) (i : Fin L.count) :
    Function.Injective (fun p : Σ b : (L.shape i).Bucket, (L.shape i).Row b.1 => L.multiplierKey i p.1 p.2) := by
  rintro ⟨⟨h, b⟩, r⟩ ⟨⟨h', b'⟩, r'⟩ eq
  simp only [RealisationLayout.multiplierKey, List.cons.injEq, true_and, and_true] at eq
  have hh : h = h' := Fin.ext eq.1
  subst h'
  have hb : b = b' := Fin.ext eq.2.1
  have hr : r = r' := Subtype.ext (Fin.ext eq.2.2)
  subst b' r'
  rfl

theorem secondRecipeKeys_nodup (L : RealisationLayout k M) (s : Schedule k)
    (a : Fin L.count → Addresses k M m)
    (hmatching : ∀ i : Fin L.count, ∀ h : (L.round i).val + 1 < k,
      (partition (L.width i) (s.r M (RealisationLayout.asStep (L.round i) h))).matchingOrder.Nodup) :
    ((L.secondRecipes s a).map Prod.fst).Nodup := by
  unfold RealisationLayout.secondRecipes
  simp only [List.map_flatMap, List.map_cons]
  refine nodup_finRange_flatMap _ (fun key => key[0]?.getD 0) ?_ ?_
  · intro i
    apply List.nodup_cons.mpr
    split
    · rename_i hi
      simp only [List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
      constructor
      · intro hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨c, _, hc⟩ := List.mem_map.mp hc
          simp [RealisationLayout.directKey, RealisationLayout.constantKey] at hc
        · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hc
          obtain ⟨C, _, hc⟩ := List.mem_map.mp hg
          simp [RealisationLayout.sumKey, RealisationLayout.constantKey] at hc
      · refine List.Nodup.append ?_ ?_ ?_
        · apply ((shapeCells_nodup (L.shape i) (L.width i)).filter _).map
          intro x y he
          apply shapeCell_code_injective (L.shape i)
          simpa only [RealisationLayout.directKey, List.cons_append, List.nil_append,
            List.cons.injEq, true_and] using he
        · refine List.nodup_flatMap.mpr ⟨?_, (gridOrder_nodup _ _ _).imp ?_⟩
          · intro g _
            exact (hmatching i hi).map (fun C D h => (sumKey_pair_eq h).2)
          · intro g z hn key hg hz
            obtain ⟨C, _, hC⟩ := List.mem_map.mp hg
            obtain ⟨D, _, hD⟩ := List.mem_map.mp hz
            exact hn (sumKey_pair_eq (hC.trans hD.symm)).1
        · intro key hc hg
          obtain ⟨c, _, hC⟩ := List.mem_map.mp hc
          obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hg
          obtain ⟨C, _, hD⟩ := List.mem_map.mp hg
          have he := hC.trans hD.symm
          simp [RealisationLayout.directKey, RealisationLayout.sumKey] at he
    · simp only [List.map_map, Function.comp_def]
      constructor
      · intro h
        obtain ⟨⟨b, r⟩, _, he⟩ := List.mem_map.mp h
        simp [RealisationLayout.multiplierKey, RealisationLayout.constantKey] at he
      · exact (rowBuckets_nodup _).map (multiplierKey_injective L i)
  · intro i key h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · split at h
      · simp only [List.map_append, List.map_map, List.map_flatMap, Function.comp_def] at h
        rcases List.mem_append.mp h with hc | hg
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc
          rfl
        · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hg
          obtain ⟨C, _, rfl⟩ := List.mem_map.mp hg
          rfl
      · simp only [List.map_map, Function.comp_def] at h
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
        rfl

end Obfuscation.Bilinear

end
