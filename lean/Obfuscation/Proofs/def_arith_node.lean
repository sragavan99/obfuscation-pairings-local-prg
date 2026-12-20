module

public import Obfuscation.Statements.def_arith_node
public import Obfuscation.Lib.Bilinear.StateReduction

/-!
Outside Lean: Mathlib.Data.Int.Cast.Basic and Mathlib.Algebra.BigOperators.Group.Finset.Basic
(`push_cast` through finite sums and products of naturals).

Checks `def_arith_node` and its reduction and integer population clauses.
-/

@[expose] public section

namespace Obfuscation

open Bilinear
open scoped BigOperators

theorem def_arith_node : Statements.def_arith_node := by
  intro k M m w ν S a s
  refine ⟨S.width_pos, S.shape.disjointRows, rfl, fun _ => rfl, ?_, Iff.rfl,
    fun _ => ⟨Iff.rfl, Iff.rfl⟩, ?_, S.shape.reduced_reduce, S.liftCell_bijective,
    fun _ => rfl⟩
  · change (∀ h : S.shape.History, 0 < (S.shape.rows h).card ∧ 0 < S.shape.buckets h) ↔ _
    simp only [Finset.card_pos]
  · unfold State.Pop
    apply forall_congr'
    intro h
    rw [Nat.sub_le_iff_le_add, sub_le_iff_le_add]
    have hLoss : (s.populationLoss M m ν : ℤ) =
        ∑ u ∈ Finset.univ.filter (fun u : Step k => u.round < ν),
          (m : ℤ) * (s.pi M u.next : ℤ) := by
      simp [Schedule.populationLoss]
    rw [← hLoss]
    exact_mod_cast (Iff.rfl :
      M ≤ (S.shape.rows h).card * s.pi M ν + s.populationLoss M m ν ↔
      M ≤ (S.shape.rows h).card * s.pi M ν + s.populationLoss M m ν)

end Obfuscation

end
