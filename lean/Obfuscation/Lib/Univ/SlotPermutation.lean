module

public import Obfuscation.Lib.Univ.Ports
import Mathlib.Data.List.Nodup

@[expose] public section

namespace Obfuscation.Universal

/-- The three properties checked by the frozen root demand validator. -/
theorem validDemands_iff (depth : ℕ) (demands : Array WireDemand) :
    validDemands depth demands = true ↔
      (∀ w ∈ demands, w.source / 2 < w.target / 2 ∧ w.target < 2 ^ (depth + 1)) ∧
      (demands.toList.map WireDemand.source).Nodup ∧ (demands.toList.map WireDemand.target).Nodup := by
  have hDups (xs : List ℕ) : xs.eraseDups.length = xs.length ↔ xs.Nodup := by
    refine ⟨fun h => (List.eraseDups_sublist.eq_of_length h) ▸ List.nodup_eraseDups,
      fun hs => ((List.perm_ext_iff_of_nodup List.nodup_eraseDups hs).mpr
        (fun _ => List.mem_eraseDups)).length_eq⟩
  simp only [validDemands, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Array.toList_map, beq_iff_eq]
  have hSources : (demands.toList.map WireDemand.source).length = demands.size := by simp
  have hTargets : (demands.toList.map WireDemand.target).length = demands.size := by simp
  have hS := hSources ▸ hDups (demands.toList.map WireDemand.source)
  have hT := hTargets ▸ hDups (demands.toList.map WireDemand.target)
  simp only [hS, hT, Array.mem_toList_iff, and_assoc]

/-- Match logical slot numbering to the order of the pinned Beneš circuit. -/
def slotIndex (order p : ℕ) : Fin (2 ^ order) :=
  ⟨reversePort order p % 2 ^ order, Nat.mod_lt _ (Nat.two_pow_pos order)⟩

theorem slotIndex_val (order p : ℕ) : (slotIndex order p).val = reversePort order p :=
  Nat.mod_eq_of_lt (reversePort_lt _ _)

private theorem slotIndex_inj {order p q : ℕ} (hp : p < 2 ^ order) (hq : q < 2 ^ order)
    (h : slotIndex order p = slotIndex order q) : p = q := by
  apply reversePort_inj hp hq
  simpa only [slotIndex_val] using congrArg Fin.val h

private theorem complement_perm {n : ℕ} {xs : List ℕ} (hNodup : xs.Nodup)
    (hWithin : ∀ i ∈ xs, i < n) :
    List.Perm (xs ++ (List.range n).filter (fun i => !(xs.any (· == i)))) (List.range n) := by
  have hFilter (i : ℕ) : i ∈ (List.range n).filter (fun j => !(xs.any (· == j))) ↔
      i < n ∧ i ∉ xs := by
    simp
    intro _
    exact ⟨fun h hm => h i hm rfl, fun h j hj he => h (he ▸ hj)⟩
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr ?_
  · rw [List.nodup_append]
    refine ⟨hNodup, List.nodup_range.filter _, ?_⟩
    intro i hi j hj hej
    subst j
    exact (hFilter i |>.mp hj).2 hi
  · intro i
    rw [List.mem_append, hFilter, List.mem_range]
    constructor
    · exact fun h => h.elim (hWithin i) And.left
    · intro hi
      by_cases h : i ∈ xs
      · exact .inl h
      · exact .inr ⟨hi, h⟩

private theorem vectorSet_preserve {n : ℕ} (v : Vector (Fin n) n)
    (ps : List (Fin n × Fin n)) (i : Fin n) (h : i ∉ ps.map Prod.fst) :
    (ps.foldl (fun v p => v.set p.1 p.2) v).get i = v.get i := by
  induction ps generalizing v with
  | nil => rfl
  | cons p rest ih =>
    have hNe : i ≠ p.1 := by
      intro he
      apply h
      rw [he]
      exact List.mem_cons_self
    have hTail : i ∉ rest.map Prod.fst := fun hi =>
      h (List.mem_cons_of_mem _ hi)
    simp only [List.foldl_cons, ih _ hTail]
    change (v.set p.1 p.2)[i.val] = v[i.val]
    rw [Vector.getElem_set]
    have hVal : p.1.val ≠ i.val := fun hv => hNe (Fin.ext hv.symm)
    simp [hVal]

private theorem vectorSet_matches {n : ℕ} (v : Vector (Fin n) n)
    (ps : List (Fin n × Fin n)) (hNodup : (ps.map Prod.fst).Nodup)
    (pair : Fin n × Fin n) (hp : pair ∈ ps) :
    (ps.foldl (fun v p => v.set p.1 p.2) v).get pair.1 = pair.2 := by
  induction ps generalizing v with
  | nil => contradiction
  | cons p rest ih =>
    obtain ⟨hHead, hTail⟩ := List.nodup_cons.mp hNodup
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [vectorSet_preserve _ _ _ hHead]
      change (v.set pair.1 pair.2)[pair.1.val] = pair.2
      simp
    · exact ih _ hTail hp

private theorem completeFold_fst {n : ℕ} (ps : List (Fin n × Fin n))
    (vs : Vector (Fin n) n × Vector (Fin n) n) :
    (ps.foldl (fun (a, b) (i, j) => (a.set i j, b.set j i)) vs).1 =
      ps.foldl (fun a (i, j) => a.set i j) vs.1 := by
  induction ps generalizing vs with
  | nil => rfl
  | cons p ps ih => simpa only [List.foldl_cons] using ih (vs.1.set p.1 p.2, vs.2.set p.2 p.1)

private theorem completeFold_snd {n : ℕ} (ps : List (Fin n × Fin n))
    (vs : Vector (Fin n) n × Vector (Fin n) n) :
    (ps.foldl (fun (a, b) (i, j) => (a.set i j, b.set j i)) vs).2 =
      (ps.map Prod.swap).foldl (fun a (i, j) => a.set i j) vs.2 := by
  induction ps generalizing vs with
  | nil => rfl
  | cons p ps ih =>
    simpa only [List.map_cons, List.foldl_cons, Prod.swap] using ih (vs.1.set p.1 p.2, vs.2.set p.2 p.1)

private theorem indices_nodup {order : ℕ} {xs : List ℕ} (h : xs.Nodup)
    (hWithin : ∀ x ∈ xs, x < 2 ^ order) : (xs.map (slotIndex order)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs fun i hi => hWithin _ (List.mem_cons_of_mem _ hi)⟩
    intro hMem
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hMem
    have eq := slotIndex_inj (hWithin _ (List.mem_cons_of_mem _ hq))
      (hWithin _ List.mem_cons_self) he
    exact hx (eq ▸ hq)

set_option maxHeartbeats 1000000 in
/-- Completing valid root demands succeeds and the pinned indexing sends each target to its source. -/
theorem completePermutation_spec {depth : ℕ} {demands : Array WireDemand}
    (h : validDemands depth demands = true) :
    ∃ π, completePermutation (depth + 1) demands = some π ∧
      ∀ w ∈ demands, π (slotIndex (depth + 1) w.target) = slotIndex (depth + 1) w.source := by
  obtain ⟨hWires, hSource, hTarget⟩ := (validDemands_iff _ _).mp h
  let k := depth + 1
  let n := 2 ^ k
  let assigned := demands.toList.map fun w => (w.target, w.source)
  let freeOut := (List.range n).filter fun i => !(assigned.any fun pair => pair.1 == i)
  let freeIn := (List.range n).filter fun i => !(assigned.any fun pair => pair.2 == i)
  let pairs := assigned ++ freeOut.zip freeIn
  have hFirstNat : assigned.map Prod.fst = demands.toList.map WireDemand.target := by
    simp only [assigned, List.map_map]; rfl
  have hSecondNat : assigned.map Prod.snd = demands.toList.map WireDemand.source := by
    simp only [assigned, List.map_map]; rfl
  have hFst (i : ℕ) (hi : i ∈ assigned.map Prod.fst) : i < n := by
    rw [hFirstNat] at hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
    exact (hWires _ (Array.mem_toList_iff.mp hw)).2
  have hSnd (i : ℕ) (hi : i ∈ assigned.map Prod.snd) : i < n := by
    rw [hSecondNat] at hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hOrder, hCap⟩ := hWires _ (Array.mem_toList_iff.mp hw)
    change w.source < 2 ^ (depth + 1)
    omega
  have hOut : List.Perm (assigned.map Prod.fst ++ freeOut) (List.range n) := by
    simpa only [freeOut, List.any_map, Function.comp_def] using
      complement_perm (hFirstNat.symm ▸ hTarget) hFst
  have hIn : List.Perm (assigned.map Prod.snd ++ freeIn) (List.range n) := by
    simpa only [freeIn, List.any_map, Function.comp_def] using
      complement_perm (hSecondNat.symm ▸ hSource) hSnd
  have hFree : freeOut.length = freeIn.length := by
    have ho := hOut.length_eq
    have hi := hIn.length_eq
    simp only [List.length_append, List.length_map, List.length_range] at ho hi
    omega
  have hPairsFst : List.Perm (pairs.map Prod.fst) (List.range n) := by
    simpa only [pairs, List.map_append, List.map_fst_zip hFree.le] using hOut
  have hPairsSnd : List.Perm (pairs.map Prod.snd) (List.range n) := by
    simpa only [pairs, List.map_append, List.map_snd_zip hFree.ge] using hIn
  let ps := pairs.map fun (i, j) => (slotIndex k i, slotIndex k j)
  have hr (i : Fin n) : i ∈ (List.range n).map (slotIndex k) := by
    let p := (reversePortEquiv k).symm i
    have hp : slotIndex k p.val = i := by
      apply Fin.ext
      rw [slotIndex_val]
      exact reversePort_unreverse k i.val i.isLt
    exact List.mem_map.mpr ⟨p.val, List.mem_range.mpr p.isLt, hp⟩
  have hPsFst : List.Perm (ps.map Prod.fst) ((List.range n).map (slotIndex k)) := by
    simpa only [ps, List.map_map, Function.comp_def] using hPairsFst.map (slotIndex k)
  have hPsSnd : List.Perm (ps.map Prod.snd) ((List.range n).map (slotIndex k)) := by
    simpa only [ps, List.map_map, Function.comp_def] using hPairsSnd.map (slotIndex k)
  have hNodup : ((List.range n).map (slotIndex k)).Nodup :=
    indices_nodup List.nodup_range fun _ => List.mem_range.mp
  let init := Vector.ofFn fun i : Fin n => i
  let tables := ps.foldl (fun (img, inv) (i, j) => (img.set i j, inv.set j i)) (init, init)
  have hImg (pair : Fin n × Fin n) (hp : pair ∈ ps) : tables.1.get pair.1 = pair.2 := by
    dsimp only [tables]
    rw [completeFold_fst]
    exact vectorSet_matches _ _ (hPsFst.nodup_iff.mpr hNodup) pair hp
  have hInv (pair : Fin n × Fin n) (hp : pair ∈ ps) : tables.2.get pair.2 = pair.1 := by
    dsimp only [tables]
    rw [completeFold_snd]
    have hd : ((ps.map Prod.swap).map Prod.fst).Nodup := by
      simpa only [List.map_map, Function.comp_def, Prod.swap] using hPsSnd.nodup_iff.mpr hNodup
    exact vectorSet_matches _ _ hd pair.swap (List.mem_map_of_mem hp)
  have hLeft (i : Fin n) : tables.2.get (tables.1.get i) = i := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hPsFst.mem_iff.mpr (hr i))
    rw [hImg p hp, hInv p hp]
  have hRight (i : Fin n) : tables.1.get (tables.2.get i) = i := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hPsSnd.mem_iff.mpr (hr i))
    rw [hInv p hp, hImg p hp]
  let π : Equiv.Perm (Fin n) := ⟨tables.1.get, tables.2.get, hLeft, hRight⟩
  have hCheck : checkedPermutation tables.1 tables.2 = some π := by
    simp only [checkedPermutation, dite_eq_left (And.intro hLeft hRight)]
    rfl
  have hFrozen : completePermutation k demands = checkedPermutation tables.1 tables.2 := by
    unfold completePermutation
    have hMap : demands.map (fun w => (w.target, w.source)) = assigned.toArray := by
      apply Array.toList_inj.mp
      simp [assigned]
    rw [hMap]
    have hAny (i : ℕ) (fld : ℕ × ℕ → ℕ) :
        (assigned.toArray.any fun pair => fld pair == i) =
          (assigned.any fun pair => fld pair == i) := by simp
    simp only [hAny]
    have hAppend : assigned.toArray ++ (freeOut.zip freeIn).toArray = pairs.toArray := by
      apply Array.toList_inj.mp
      simp [pairs]
    change checkedPermutation
      (Array.foldl _ (init, init) (assigned.toArray ++ (freeOut.zip freeIn).toArray)).1
      (Array.foldl _ (init, init) (assigned.toArray ++ (freeOut.zip freeIn).toArray)).2 = _
    rw [hAppend]
    change checkedPermutation
      ((assigned ++ freeOut.zip freeIn).toArray.foldl _ (init, init)).1
      ((assigned ++ freeOut.zip freeIn).toArray.foldl _ (init, init)).2 = _
    simp only [← Array.foldl_toList, tables, ps, List.foldl_map]
    rfl
  refine ⟨π, hFrozen.trans hCheck, fun w hw => ?_⟩
  have hAssigned : (w.target, w.source) ∈ assigned :=
    List.mem_map_of_mem (Array.mem_toList_iff.mpr hw)
  exact hImg _ (List.mem_map_of_mem (List.mem_append_left _ hAssigned))

end Obfuscation.Universal

end
