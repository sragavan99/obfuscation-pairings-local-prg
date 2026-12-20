module

public import Obfuscation.Lib.FE1.PublicWorkLevelBudget
public import Obfuscation.Lib.FE1.PublicWorkWeightNetwork

/-!
Checks the gate and register increments of the preliminary weight pass
using the common work unit and the total instruction mass.
Outside Lean: Lean's list and finite sums and natural product inequalities.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open SelectorNetwork

variable {C : Configuration} {I : Instance}

private theorem weightLocation_active (pk : PublicKey C I)
    (active : ∀ t, ∀ S ∈ (pk.instructions.levels t).selectors, 0 < S.triples)
    (L : WeightLocation C) (hL : L ∈ weightLocations pk) : 0 < L.selector.triples := by
  rw [weightLocations, List.mem_flatMap] at hL
  obtain ⟨t, _, ht⟩ := hL
  split at ht
  · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
    exact active t S hS
  · simp at ht

private def weightMass (xs : List (WeightLocation C)) : ℕ :=
  (xs.map fun L => L.selector.publicWorkMass).sum

private theorem weightMass_cons (L : WeightLocation C) (xs : List (WeightLocation C)) :
    weightMass (L :: xs) = L.selector.publicWorkMass + weightMass xs := by
  simp only [weightMass, List.map_cons, List.sum_cons]

private theorem sum_flatMap {A : Type} (xs : List A) (f : A → List ℕ) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, List.sum_append, List.sum_cons, ih]

private theorem weightMass_le (pk : PublicKey C I) :
    weightMass (weightLocations pk) ≤ pk.instructions.publicWorkMass := by
  unfold weightMass weightLocations
  rw [List.map_flatMap, sum_flatMap]
  let mass (t : Fin C.levels) :=
    1 + (pk.instructions.levels t).first.size + (pk.instructions.levels t).second.size +
      ((pk.instructions.levels t).selectors.map SelectionInstructions.publicWorkMass).sum
  have localMass (t : Fin C.levels) :
      ((if h : t.val + 1 < C.levels then ((pk.instructions.levels t).selectors).map (WeightLocation.mk t h)
        else []).map fun L => L.selector.publicWorkMass).sum ≤ mass t := by
    split
    · simp only [List.map_map, Function.comp_def]
      change ((pk.instructions.levels t).selectors.map SelectionInstructions.publicWorkMass).sum ≤ mass t
      dsimp [mass]
      omega
    · simp
  calc
    _ ≤ ((List.finRange C.levels).map mass).sum := List.sum_le_sum fun t _ => localMass t
    _ ≤ _ := by
      rw [← List.ofFn_eq_map, List.sum_ofFn, InstructionList.publicWorkMass]
      exact Nat.le_add_left (∑ t, mass t) 1

private theorem WeightLocation.advance_le_publicWork (valid : C.Valid) (L : WeightLocation C)
    (active : 0 < L.selector.triples) (n : ℕ) :
    L.advance I n ≤ n + 81 * publicWorkUnit C I ^ 2 * L.selector.publicWorkMass := by
  let U := publicWorkUnit C I
  let S := L.selector
  let w := C.pairing.scalarLength (C.groupIndex I)
  let ℓ := SelectorPayloadLength C.pairing (C.groupIndex I)
  have hu : 1 ≤ U := publicWorkUnit_pos C I
  have hw : w ≤ U := (selectorGroupWidths_le_unit (I := I) valid).1
  have hℓ : ℓ ≤ 13 * U := publicWork_payload_le_unit (I := I) valid
  have hBase : 3 + 6 * ℓ ≤ 81 * U := by omega
  have hMass : shareCount S = S.publicWorkMass := by
    rw [shareCount, SelectionInstructions.publicWorkMass, Nat.mul_comm]
  calc
    _ ≤ n + shareCount S * (3 + 6 * ℓ) * w := weightsWidth_le S active
    _ ≤ n + S.publicWorkMass * (81 * U) * U := by
      rw [← hMass]
      exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hBase) hw) _
    _ = _ := by change _ = n + 81 * U ^ 2 * S.publicWorkMass; ring

private theorem weightsEnd_le_mass (valid : C.Valid) (xs : List (WeightLocation C)) (n : ℕ)
    (active : ∀ L ∈ xs, 0 < L.selector.triples) :
    weightsEnd I xs n ≤ n + 81 * publicWorkUnit C I ^ 2 * weightMass xs := by
  let B := 81 * publicWorkUnit C I ^ 2
  change _ ≤ n + B * weightMass xs
  induction xs generalizing n with
  | nil => simp [weightsEnd, weightMass]
  | cons L xs ih =>
    change weightsEnd I xs (L.advance I n) ≤ _
    have hL := L.advance_le_publicWork (I := I) valid (active L List.mem_cons_self) n
    have hTail := ih (L.advance I n) (fun T hT => active T (List.mem_cons_of_mem _ hT))
    refine hTail.trans ((Nat.add_le_add_right hL _).trans_eq ?_)
    change n + B * L.selector.publicWorkMass + B * weightMass xs = _
    rw [weightMass_cons, Nat.mul_add, Nat.add_assoc]

theorem weightsEnd_le_publicWork (valid : C.Valid) (pk : PublicKey C I)
    (active : ∀ t, ∀ S ∈ (pk.instructions.levels t).selectors, 0 < S.triples) (n : ℕ) :
    weightsEnd I (weightLocations pk) n ≤ n + (81 * publicWorkUnit C I ^ 2) * pk.instructions.publicWorkMass :=
  (weightsEnd_le_mass valid _ n (weightLocation_active pk active)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (weightMass_le pk)) _)

private theorem weightNetwork_cost_mass (valid : C.Valid) {P : Primitives} {K E : ℕ}
    (hP : P.SizeBounds K E) (pk : PublicKey C I) (xs : List (WeightLocation C))
    (active : ∀ L ∈ xs, 0 < L.selector.triples) {input n : ℕ}
    (N : Network input n) (tape : ℕ → Fin n) :
    let U := publicWorkUnit C I
    (weightNetwork P pk xs N tape).gateCost ≤ N.gateCost + (110 * U * primitiveBudget K E U) * weightMass xs := by
  let U := publicWorkUnit C I
  let B := 110 * U * primitiveBudget K E U
  change _ ≤ N.gateCost + B * weightMass xs
  induction xs generalizing n with
  | nil =>
    simp [weightNetwork, weightMass]
    exact le_rfl
  | cons L xs ih =>
    let next := L.jobs P pk N tape
    let refs (j : ℕ) := (tape j).castLE (L.le_advance I n)
    change (weightNetwork P pk xs next refs).gateCost ≤ _
    have hL := weightsNetwork_cost_publicWork hP valid L.selector (active L List.mem_cons_self)
      (pk.quad L.level).group (pk.quad L.next).group N tape
    change next.gateCost ≤ N.gateCost + B * L.selector.publicWorkMass at hL
    have hTail := ih (fun T hT => active T (List.mem_cons_of_mem _ hT)) next refs
    exact hTail.trans ((Nat.add_le_add_right hL _).trans_eq (by rw [weightMass_cons, Nat.mul_add, Nat.add_assoc]))

theorem weightNetwork_cost_publicWork (valid : C.Valid) {P : Primitives} {K E : ℕ} (hP : P.SizeBounds K E)
    (pk : PublicKey C I) (active : ∀ t, ∀ S ∈ (pk.instructions.levels t).selectors, 0 < S.triples)
    {input n : ℕ} (N : Network input n) (tape : ℕ → Fin n) :
    let U := publicWorkUnit C I
    (weightNetwork P pk (weightLocations pk) N tape).gateCost ≤
      N.gateCost + (110 * U * primitiveBudget K E U) * pk.instructions.publicWorkMass :=
  (weightNetwork_cost_mass valid hP pk _ (weightLocation_active pk active) N tape).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (weightMass_le pk)) _)

end Obfuscation.FE1.PublicWorkNetwork

end
