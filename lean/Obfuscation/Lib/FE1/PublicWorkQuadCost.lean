module

public import Obfuscation.Lib.FE1.PublicWorkQuadEvaluation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's `Finset.sum_le_sum`, `Finset.sum_const` and
`Fin.append` equations, and Lean's `List.idxOf_lt_length_of_mem`,
`List.getElem_idxOf`, `List.length_filterMap_le`, and `List.length_filter_le`.
Checks linear register and gate charges for one quadratic level, and the
lookup of the retained base by its original omitted coordinate.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.Quadratic.Input

open Cslib.Circuits Network

variable {F : def_pairing} {κ u v n m : ℕ} (Q : Input F κ u v n)

def omittedIndex (j : Fin v) (hj : j ∈ Q.omissions) : Fin Q.omitted.length :=
  ⟨Q.omitted.idxOf j, List.idxOf_lt_length_of_mem (by simp [omitted, hj])⟩

theorem get_omittedIndex (j : Fin v) (hj : j ∈ Q.omissions) :
    Q.omitted.get (Q.omittedIndex j hj) = j := by
  exact List.getElem_idxOf (Q.omittedIndex j hj).isLt

abbrev baseOneAt (i : Fin 2) (j : Fin v) (hj : j ∈ Q.omissions) := Q.baseOneOut i (Q.omittedIndex j hj)
abbrev baseTwoAt (j : Fin v) (hj : j ∈ Q.omissions) := Q.baseTwoOut (Q.omittedIndex j hj)

private theorem easyLength_le : Q.easy.length ≤ v := by
  unfold easy PartialQuadWords.easyOrder
  exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

private theorem omittedLength_le : Q.omitted.length ≤ v := by
  unfold omitted
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

/-- Three constant jobs, three jobs per first-list coordinate, and at most
six jobs per second-list coordinate, including omitted bases. -/
theorem jobsCount_le : u + Q.oneJobsCount + Q.twoJobsCount ≤ 3 + 3 * u + 6 * v := by
  have he := Q.easyLength_le
  have ho := Q.omittedLength_le
  unfold oneJobsCount twoJobsCount
  omega

def localGateCap : ℕ := 5 * F.gateBound κ + 16 + circuitGateCost Q.mul

private theorem y1Jobs_cost (i : Fin u) : circuitGateCost (Q.y1Jobs i).circuit ≤ Q.localGateCap := by
  exact (Q.key.gateCost_y1Circuit_le i).trans (Nat.le_add_right _ _)

private theorem oneJobs_cost (i : Fin Q.oneJobsCount) : circuitGateCost (Q.oneJobs i).circuit ≤ Q.localGateCap := by
  refine Fin.addCases ?_ (fun i => Fin.addCases ?_ (fun i => Fin.addCases ?_ ?_ i) i) i
  · intro i
    change circuitGateCost (Q.oneJobs (Q.c0Index i)).circuit ≤ _
    rw [show Q.oneJobs (Q.c0Index i) = Q.c0Job i by simp only [oneJobs, c0Index, Fin.append_left]]
    have cost := Q.key.gateCost_c0Circuit_le i
    change circuitGateCost (Q.key.c0Circuit i) ≤ _
    unfold localGateCap
    omega
  · intro j
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
    change circuitGateCost (Q.oneJobs (Q.y0LeftIndex i j)).circuit ≤ _
    rw [show Q.oneJobs (Q.y0LeftIndex i j) = Q.y0LeftJob i j by
      simp only [oneJobs, y0LeftIndex, Fin.append_right, Fin.append_left, Equiv.symm_apply_apply]]
    exact Q.key.gateCost_y0LeftCircuit_le Q.mul i (Q.easy.get j).val
  · intro i
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective i
    change circuitGateCost (Q.oneJobs (Q.y0RightIndex j i)).circuit ≤ _
    rw [show Q.oneJobs (Q.y0RightIndex j i) = Q.y0RightJob j i by
      simp only [oneJobs, y0RightIndex, Fin.append_right, Fin.append_left, Equiv.symm_apply_apply]]
    have cost := Q.key.gateCost_y0RightCircuit_le j i
    change circuitGateCost (Q.key.y0RightCircuit j i) ≤ _
    unfold localGateCap
    omega
  · intro j
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
    change circuitGateCost (Q.oneJobs (Q.baseOneIndex i j)).circuit ≤ _
    rw [show Q.oneJobs (Q.baseOneIndex i j) = Q.baseOneJob i j by
      simp only [oneJobs, baseOneIndex, Fin.append_right, Equiv.symm_apply_apply]]
    have cost := gateCost_quadWordRowCircuit_le Q.key.group .one
      (fun a => Q.key.a₀w₀ a (.inl (i, Q.omitted.get j)))
    change circuitGateCost (quadWordRowCircuit Q.key.group .one (fun a => Q.key.a₀w₀ a (.inl (i, Q.omitted.get j)))) ≤ _
    unfold localGateCap
    omega

private theorem twoJobs_cost (i : Fin Q.twoJobsCount) : circuitGateCost (Q.twoJobs i).circuit ≤ Q.localGateCap := by
  refine Fin.addCases ?_ ?_ i
  · intro i
    rw [show Q.twoJobs (Fin.castAdd Q.omitted.length i) = Q.y2Job i by simp only [twoJobs, Fin.append_left]]
    exact (Q.key.gateCost_y2Circuit_le (Q.easy.get i).val).trans (Nat.le_add_right _ _)
  · intro i
    rw [show Q.twoJobs (Fin.natAdd Q.easy.length i) = Q.baseTwoJob i by simp only [twoJobs, Fin.append_right]]
    have cost := gateCost_quadWordRowCircuit_le Q.key.group .two (fun a => Q.key.a₂ a (Q.omitted.get i))
    change circuitGateCost (quadWordRowCircuit Q.key.group .two (fun a => Q.key.a₂ a (Q.omitted.get i))) ≤ _
    unfold localGateCap
    omega

private theorem jobsCost_le {a k o cap : ℕ} (jobs : Fin k → Step a o)
    (each : ∀ i, circuitGateCost (jobs i).circuit ≤ cap) :
    (∑ i, circuitGateCost (jobs i).circuit) ≤ k * cap := by
  calc
    _ ≤ ∑ _ : Fin k, cap := Finset.sum_le_sum (fun i _ => each i)
    _ = _ := by simp

theorem gateCost_network_le (N : Network m n) :
    (Q.network N).gateCost ≤ N.gateCost + (3 + 3 * u + 6 * v) * Q.localGateCap := by
  unfold network oneNetwork y1Network
  rw [gateCost_batch, gateCost_batch, gateCost_batch]
  calc
    _ ≤ N.gateCost + u * Q.localGateCap + Q.oneJobsCount * Q.localGateCap + Q.twoJobsCount * Q.localGateCap :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (jobsCost_le Q.y1Jobs Q.y1Jobs_cost) _) (jobsCost_le Q.oneJobs Q.oneJobs_cost))
        (jobsCost_le Q.twoJobs Q.twoJobs_cost)
    _ = N.gateCost + (u + Q.oneJobsCount + Q.twoJobsCount) * Q.localGateCap := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ Q.jobsCount_le) _

theorem registerWidth_le : Q.width ≤ n + (3 + 3 * u + 6 * v) * (F.elementLength .one κ + F.elementLength .two κ) := by
  unfold width oneWidth y1Width
  rw [batchWidth_eq, batchWidth_eq, batchWidth_eq]
  let l₁ := F.elementLength .one κ
  let l₂ := F.elementLength .two κ
  change n + u * l₁ + Q.oneJobsCount * l₁ + Q.twoJobsCount * l₂ ≤ _
  calc
    _ ≤ n + u * (l₁ + l₂) + Q.oneJobsCount * (l₁ + l₂) + Q.twoJobsCount * (l₁ + l₂) := by
      gcongr <;> omega
    _ = n + (u + Q.oneJobsCount + Q.twoJobsCount) * (l₁ + l₂) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ Q.jobsCount_le) _

private theorem flatMapLength {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (h : ∀ i, (f i).length = k) : (xs.flatMap f).length = xs.length * k := by
  rw [List.length_flatMap]
  have eq : (fun i => (f i).length) = fun _ => k := funext h
  rw [eq]
  rw [List.map_const', List.sum_replicate_nat]

theorem length_wordWires : Q.wordWires.length = PartialQuadWords.wordWidth F κ u Q.omissions := by
  unfold wordWires PartialQuadWords.wordWidth
  simp only [List.length_append]
  rw [flatMapLength (List.finRange 3) (List.ofFn ∘ Q.c0Out) (one (F := F) (κ := κ)) (fun _ => List.length_ofFn),
    flatMapLength (List.finRange u) (List.ofFn ∘ Q.firstOut) (one (F := F) (κ := κ)) (fun _ => List.length_ofFn),
    flatMapLength _ _ (Q.easy.length * one (F := F) (κ := κ)) (fun i => by
      rw [flatMapLength (List.finRange Q.easy.length) (List.ofFn ∘ Q.y0LeftOut i)
        (one (F := F) (κ := κ)) (fun _ => List.length_ofFn), List.length_finRange]),
    flatMapLength _ _ (2 * one (F := F) (κ := κ)) (fun i => by
      rw [flatMapLength (List.finRange 2) (List.ofFn ∘ Q.y0RightOut i)
        (one (F := F) (κ := κ)) (fun _ => List.length_ofFn), List.length_finRange]),
    flatMapLength (List.finRange Q.easy.length) (List.ofFn ∘ Q.y2Out) (two (F := F) (κ := κ)) (fun _ => List.length_ofFn)]
  simp only [List.length_finRange, easy, one, two]
  ring

end Obfuscation.FE1.PublicWorkNetwork.Quadratic.Input

end
