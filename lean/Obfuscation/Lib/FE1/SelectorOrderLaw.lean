module

public import Obfuscation.Defs.FE1.SelectorForest
public import Obfuscation.Lib.Bilinear.LayerPositions
public import Obfuscation.Lib.Bilinear.PartitionStructure
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's list and finite-set cardinality laws (`List.nodup_flatMap`,
`List.toFinset_card_of_nodup`, `List.Nodup.product`, `List.nodup_finRange`).

Checks membership, uniqueness and length of the selector's public slot orders.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {k M m : ℕ} {G C : Type}

theorem selectorNodeGridOrder_mem (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (sh : Shape M) (g : SelectorNodeGrid s ν a sh) : g ∈ selectorNodeGridOrder s ν a sh :=
  grid_mem_gridOrder g

theorem selectorNodeMatchingOrder_mem (M : ℕ) (s : Schedule k) (ν : Step k)
    (c : SelectorNodeMatching M s ν) : c ∈ selectorNodeMatchingOrder M s ν := by
  unfold selectorNodeMatchingOrder
  have hc := List.mem_toFinset.mp c.property
  exact List.mem_map.mpr ⟨⟨c.val, hc⟩, List.mem_attach _ _, Subtype.ext rfl⟩

theorem selectorNodeGridOrder_nodup (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (sh : Shape M) : (selectorNodeGridOrder s ν a sh).Nodup := gridOrder_nodup _ _ _

theorem selectorNodeMatchingOrder_nodup (M : ℕ) (s : Schedule k) (ν : Step k) :
    (selectorNodeMatchingOrder M s ν).Nodup := by
  unfold selectorNodeMatchingOrder
  exact (partition_matchingOrder_nodup _ _).attach.map fun x y h => Subtype.ext (congrArg (fun z : SelectorNodeMatching M s ν => z.val) h)

theorem selectorNodeGridOrder_length (s : Schedule k) (ν : Step k) (a : Addresses k M m)
    (sh : Shape M) : (selectorNodeGridOrder s ν a sh).length = gridCount s ν a sh := by
  classical
  rw [← List.toFinset_card_of_nodup (selectorNodeGridOrder_nodup s ν a sh)]
  have huniv : (selectorNodeGridOrder s ν a sh).toFinset = Finset.univ := by
    ext g
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact selectorNodeGridOrder_mem s ν a sh g
  rw [huniv]
  rfl

theorem selectorNodeMatchingOrder_length (M : ℕ) (s : Schedule k) (ν : Step k) :
    (selectorNodeMatchingOrder M s ν).length = matchingCount s ν M := by
  simp only [selectorNodeMatchingOrder, List.length_map, List.length_attach, matchingCount]
  exact (List.toFinset_card_of_nodup (partition_matchingOrder_nodup _ _)).symm

theorem selectorGuessOrder_length (r : ℕ) : (selectorGuessOrder r).length = digitBase r ^ 2 := by
  simp [selectorGuessOrder, List.length_flatMap, List.map_const', List.sum_replicate, pow_two]

theorem selectorOrder_lengths (F : def_pairing) (κ r : ℕ) (grids : List G) (matchings : List C) :
    let Z := grids.length * matchings.length
    let L := SelectorPayloadLength F κ
    let D := digitBase r
    (selectorLeftOrder F κ r grids matchings).length = 1 + Z * D * (8 * L + SelectorPayWidth F κ) ∧
      (selectorRightOrder F κ r grids matchings).length = 1 + Z * D * (4 * L + SelectorPayWidth F κ) ∧
      (selectorOutputOrder F κ r grids matchings).length = selectorKeyColumnCount L D Z := by
  simp only [selectorLeftOrder, selectorRightOrder, selectorOutputOrder, selectorKeyColumnCount,
    selectorTripleOrder, selectorGuessOrder_length, List.length_cons, List.length_append, List.length_flatMap,
    List.length_map, List.length_finRange, List.length_nil, List.map_const', List.sum_replicate]
  constructor
  · ring
  constructor <;> ring

theorem selectorOrder_length_bound (F : def_pairing) (κ r : ℕ) (grids : List G) (matchings : List C)
    (hZ : 0 < grids.length * matchings.length) :
    (selectorLeftOrder F κ r grids matchings).length + (selectorRightOrder F κ r grids matchings).length ≤
      32 * SelectorPayloadLength F κ * digitBase r * (grids.length * matchings.length) := by
  let Z := grids.length * matchings.length
  let L := SelectorPayloadLength F κ
  let D := digitBase r
  let W := SelectorPayWidth F κ
  obtain ⟨hLeft, hRight, _⟩ := selectorOrder_lengths F κ r grids matchings
  rw [hLeft, hRight]
  change 1 + Z * D * (8 * L + W) + (1 + Z * D * (4 * L + W)) ≤ 32 * L * D * Z
  have hL : L = 1 + 2 * W := rfl
  have hP : 0 < Z * D := Nat.mul_pos hZ (pow_pos (by decide) _)
  calc
    _ = 2 + (Z * D) * (12 * L + 2 * W) := by ring
    _ ≤ (Z * D) * (2 + (12 * L + 2 * W)) := by
      have hTwo : 2 ≤ Z * D * 2 := by omega
      simpa only [Nat.mul_add] using Nat.add_le_add_right hTwo ((Z * D) * (12 * L + 2 * W))
    _ ≤ (Z * D) * (32 * L) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem nodup_flatMap_key {A B : Type} {xs : List A} {f : A → List B}
    (hxs : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup) (key : B → Option A)
    (hKey : ∀ a b, b ∈ f a → key b = some a) : (xs.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨hf, hxs.imp ?_⟩
  intro a a' hne b hb hb'
  exact hne (Option.some.inj ((hKey a b hb).symm.trans (hKey a' b hb')))

private theorem tripleOrder_nodup {grids : List G} {matchings : List C}
    (hg : grids.Nodup) (hc : matchings.Nodup) : (selectorTripleOrder grids matchings).Nodup :=
  hg.product hc

private theorem leftDigit_nodup (F : def_pairing) (κ r : ℕ) (pair : G × C) (digit : SelectorDigit r) :
    (((List.finRange (SelectorPayloadLength F κ)).flatMap fun bit =>
        (List.finRange 2).flatMap fun out => (List.finRange 2).flatMap fun inner =>
          [SelectorLeftSlot.matrix pair digit bit out inner false, .matrix pair digit bit out inner true]) ++
      (List.finRange (SelectorPayWidth F κ)).map fun i => SelectorLeftSlot.payload pair digit i).Nodup := by
  refine List.Nodup.append ?_ ((List.nodup_finRange _).map (by intro i j h; injection h)) ?_
  · refine nodup_flatMap_key (List.nodup_finRange _) ?_ (fun x : SelectorLeftSlot F κ r G C => match x with
      | .matrix _ _ bit _ _ _ => some bit | _ => none) ?_
    · intro bit _
      refine nodup_flatMap_key (List.nodup_finRange _) ?_ (fun x : SelectorLeftSlot F κ r G C => match x with
        | .matrix _ _ _ out _ _ => some out | _ => none) ?_
      · intro out _
        refine nodup_flatMap_key (List.nodup_finRange _) ?_ (fun x : SelectorLeftSlot F κ r G C => match x with
          | .matrix _ _ _ _ inner _ => some inner | _ => none) ?_
        · simp
        · intro inner x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> rfl
      · intro out x hx
        obtain ⟨inner, _, hx⟩ := List.mem_flatMap.mp hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl
    · intro bit x hx
      obtain ⟨out, _, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨inner, _, hx⟩ := List.mem_flatMap.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
  · intro x hx hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    simp at hx

private theorem rightDigit_nodup (F : def_pairing) (κ r : ℕ) (pair : G × C) (digit : SelectorDigit r) :
    (((List.finRange (SelectorPayloadLength F κ)).flatMap fun bit =>
        (List.finRange 2).flatMap fun inner =>
          [SelectorRightSlot.column pair digit bit inner false, .column pair digit bit inner true]) ++
      (List.finRange (SelectorPayWidth F κ)).map fun i => SelectorRightSlot.payload pair digit i).Nodup := by
  refine List.Nodup.append ?_ ((List.nodup_finRange _).map (by intro i j h; injection h)) ?_
  · refine nodup_flatMap_key (List.nodup_finRange _) ?_ (fun x : SelectorRightSlot F κ r G C => match x with
      | .column _ _ bit _ _ => some bit | _ => none) ?_
    · intro bit _
      refine nodup_flatMap_key (List.nodup_finRange _) ?_ (fun x : SelectorRightSlot F κ r G C => match x with
        | .column _ _ _ inner _ => some inner | _ => none) ?_
      · simp
      · intro inner x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl
    · intro bit x hx
      obtain ⟨inner, _, hx⟩ := List.mem_flatMap.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
  · intro x hx hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    simp at hx

theorem selectorLeftOrder_nodup (F : def_pairing) (κ r : ℕ) {grids : List G} {matchings : List C}
    (hg : grids.Nodup) (hc : matchings.Nodup) : (selectorLeftOrder F κ r grids matchings).Nodup := by
  unfold selectorLeftOrder
  rw [List.nodup_cons]
  refine ⟨by simp, ?_⟩
  refine nodup_flatMap_key (tripleOrder_nodup hg hc) ?_ (fun x : SelectorLeftSlot F κ r G C => match x with
    | .matrix p _ _ _ _ _ | .payload p _ _ => some p | .one => none) ?_
  · intro pair _
    refine nodup_flatMap_key (List.nodup_finRange _) ?_ (fun x : SelectorLeftSlot F κ r G C => match x with
      | .matrix _ d _ _ _ _ | .payload _ d _ => some d | .one => none) ?_
    · exact fun d _ => leftDigit_nodup F κ r pair d
    · intro d x hx
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
      rcases hx with ⟨b, o, i, rfl | rfl⟩ | ⟨i, rfl⟩ <;> rfl
  · intro p x hx
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
    rcases hx with ⟨d, ⟨b, o, i, rfl | rfl⟩ | ⟨i, rfl⟩⟩ <;> rfl

theorem selectorRightOrder_nodup (F : def_pairing) (κ r : ℕ) {grids : List G} {matchings : List C}
    (hg : grids.Nodup) (hc : matchings.Nodup) : (selectorRightOrder F κ r grids matchings).Nodup := by
  unfold selectorRightOrder
  rw [List.nodup_cons]
  refine ⟨by simp, ?_⟩
  refine nodup_flatMap_key (tripleOrder_nodup hg hc) ?_ (fun x : SelectorRightSlot F κ r G C => match x with
    | .column p _ _ _ _ | .payload p _ _ => some p | .one => none) ?_
  · intro pair _
    refine nodup_flatMap_key (List.nodup_finRange _) ?_ (fun x : SelectorRightSlot F κ r G C => match x with
      | .column _ d _ _ _ | .payload _ d _ => some d | .one => none) ?_
    · exact fun d _ => rightDigit_nodup F κ r pair d
    · intro d x hx
      simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
      rcases hx with ⟨b, i, rfl | rfl⟩ | ⟨i, rfl⟩ <;> rfl
  · intro p x hx
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx
    rcases hx with ⟨d, ⟨b, i, rfl | rfl⟩ | ⟨i, rfl⟩⟩ <;> rfl

theorem selectorLeftOrder_mem (F : def_pairing) (κ r : ℕ) {grids : List G} {matchings : List C}
    (hg : ∀ g : G, g ∈ grids) (hc : ∀ c : C, c ∈ matchings) (slot : SelectorLeftSlot F κ r G C) :
    slot ∈ selectorLeftOrder F κ r grids matchings := by
  have pair_mem (p : G × C) : p ∈ selectorTripleOrder grids matchings :=
    List.mem_flatMap.mpr ⟨p.1, hg _, List.mem_map.mpr ⟨p.2, hc _, rfl⟩⟩
  cases slot with
  | one => exact List.mem_cons_self
  | matrix p d b o i sh =>
    apply List.mem_cons_of_mem
    refine List.mem_flatMap.mpr ⟨p, pair_mem p, List.mem_flatMap.mpr ⟨d, List.mem_finRange _, ?_⟩⟩
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨o, List.mem_finRange _, List.mem_flatMap.mpr ⟨i, List.mem_finRange _, by cases sh <;> simp⟩⟩⟩)
  | payload p d i =>
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨p, pair_mem p, List.mem_flatMap.mpr ⟨d, List.mem_finRange _,
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)⟩⟩

theorem selectorRightOrder_mem (F : def_pairing) (κ r : ℕ) {grids : List G} {matchings : List C}
    (hg : ∀ g : G, g ∈ grids) (hc : ∀ c : C, c ∈ matchings) (slot : SelectorRightSlot F κ r G C) :
    slot ∈ selectorRightOrder F κ r grids matchings := by
  have pair_mem (p : G × C) : p ∈ selectorTripleOrder grids matchings :=
    List.mem_flatMap.mpr ⟨p.1, hg _, List.mem_map.mpr ⟨p.2, hc _, rfl⟩⟩
  cases slot with
  | one => exact List.mem_cons_self
  | column p d b i sh =>
    apply List.mem_cons_of_mem
    refine List.mem_flatMap.mpr ⟨p, pair_mem p, List.mem_flatMap.mpr ⟨d, List.mem_finRange _, ?_⟩⟩
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨i, List.mem_finRange _, by cases sh <;> simp⟩⟩)
  | payload p d i =>
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨p, pair_mem p, List.mem_flatMap.mpr ⟨d, List.mem_finRange _,
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)⟩⟩

end Obfuscation.FE1

end
