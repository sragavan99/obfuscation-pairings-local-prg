module

public import Obfuscation.Lib.FE1.GarblingPadAccess
import Obfuscation.Lib.ExpGarbling.ExponentIdentities

/-!
Outside Lean: Lean's `List.any_eq_true` and `List.take_succ_eq_append_getElem`,
and Mathlib's `Finset.sum_erase_add`, `Finset.sum_congr`, and additive group laws.

Checks the coordinate identities advancing a garbling prefix by one wire.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling Routing
open scoped BigOperators

private theorem inactiveArg_iff {q ellP : ℕ} (coins : WireCoins q ellP)
    (values : Position q → Bool) (w : Position q) (colour : Bool) :
    (colour ^^ wireMask coins w) ≠ values w ↔ colour ≠ labelColour (label coins w (values w)) := by
  rw [labelColour_label]
  cases colour <;> cases values w <;> cases wireMask coins w <;> decide

private theorem processed_append {q : ℕ} {v : Position q} (gate : Gate v)
    (active : Position q → Bool) (prefixPositions : List (Position q))
    (live : Position q) (colours : def_bits gate.arity) :
    usesProcessedInactive gate active (prefixPositions ++ [live]) colours = true ↔
      usesProcessedInactive gate active prefixPositions colours = true ∨
        ∃ j : Fin gate.arity, (gate.input j).position = live ∧
          colours j ≠ active (gate.input j).position := by
  simp only [usesProcessedInactive, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, List.contains_iff_mem, List.mem_append, List.mem_singleton, bne_iff_ne]
  constructor
  · rintro ⟨j, hj | hj, ne⟩
    · exact Or.inl ⟨j, hj, ne⟩
    · exact Or.inr ⟨j, hj, ne⟩
  · rintro (⟨j, hj, ne⟩ | ⟨j, hj, ne⟩)
    · exact ⟨j, Or.inl hj, ne⟩
    · exact ⟨j, Or.inr hj, ne⟩

/-- With no access witness the challenge does not affect this coordinate. -/
theorem hybridScalar_next_of_noAccess {F : def_pairing} {κ q n o ellP : ℕ} {d : F.Desc κ}
    (layout : Layout q n o) (x : def_bits n) (coins : WireCoins q ellP)
    (matrix : MatrixPower F κ d ellP) (prefixPositions : List (Position q)) (live : Position q)
    (rowPower : Fin (wB ellP) → F.Carrier .two κ d)
    (fresh next : Sharing.OpeningIndex q ellP → F.Scalar κ d) (i : Sharing.OpeningIndex q ellP)
    (noAccess : ¬ Nonempty (GarblingPadAccess layout x coins prefixPositions live i))
    (same : fresh i = next i) :
    hybridScalar layout x coins matrix prefixPositions (some (live, rowPower)) fresh i =
      hybridScalar layout x coins matrix (prefixPositions ++ [live]) none next i := by
  let v := garblingOpeningPosition i
  cases band : scalarBand i.2 with
  | source k => simp only [hybridScalar, band]
  | mask => simp only [hybridScalar, band]
  | gate r k =>
    simp only [hybridScalar, band]
    change (match layout.cell v with | .gate g => _ | _ => _) =
      (match layout.cell v with | .gate g => _ | _ => _)
    cases cell : layout.cell v with
    | zero => rfl
    | const b => rfl
    | input p => rfl
    | gate gate =>
      by_cases valid : r.val < 2 ^ gate.arity
      · simp only [valid, ↓reduceIte]
        let active := fun w => labelColour (label coins w (layout.values x w))
        let colours := colourWord gate.arity r.val
        by_cases hidden : usesProcessedInactive gate active prefixPositions colours = true
        · have hiddenNext := (processed_append gate active prefixPositions live colours).2 (Or.inl hidden)
          rw [hidden, hiddenNext, same]
          rfl
        · have visible := Bool.eq_false_of_not_eq_true hidden
          have unchanged (j : Fin gate.arity) : ¬ ((gate.input j).position = live ∧
              colours j ≠ active (gate.input j).position) := by
            rintro ⟨source, inactive⟩
            apply noAccess
            exact ⟨⟨gate, r, k, j, cell, band, valid, visible, source, by rwa [← source]⟩⟩
          have stillVisible : usesProcessedInactive gate active (prefixPositions ++ [live]) colours = false := by
            apply Bool.eq_false_of_not_eq_true
            intro h
            rcases (processed_append gate active prefixPositions live colours).1 h with old | ⟨j, hj⟩
            · exact hidden old
            · exact unchanged j hj
          rw [visible, stillVisible]
          simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          simp only [garblingPadAt]
          apply ite_eq_right
          exact fun h => (unchanged j ⟨h.1, (inactiveArg_iff coins (layout.values x) _ _).mp h.2⟩).elim
      · simp only [valid, ↓reduceIte]

/-- New hidden coordinates read the supplied pad exactly once, along with a fixed offset. -/
theorem hybridScalar_next_of_access {F : def_pairing} {κ q n o ellP : ℕ} {d : F.Desc κ}
    (layout : Layout q n o) (x : def_bits n) (coins : WireCoins q ellP)
    (matrix : MatrixPower F κ d ellP) (prefixPositions : List (Position q)) (live : Position q)
    (rowPower : Fin (wB ellP) → F.Carrier .two κ d)
    (fresh next : Sharing.OpeningIndex q ellP → F.Scalar κ d) (i : Sharing.OpeningIndex q ellP)
    (a : GarblingPadAccess layout x coins prefixPositions live i) :
    hybridScalar layout x coins matrix prefixPositions (some (live, rowPower)) fresh i =
      hybridScalar layout x coins matrix prefixPositions (some (live, fun _ => 0)) (fun _ => 0) i +
        rowPower a.column ∧
    hybridScalar layout x coins matrix (prefixPositions ++ [live]) none next i =
      bracketElement F .two κ d (next i) := by
  classical
  let gate := a.gate
  let colours := colourWord gate.arity a.row.val
  let active := fun w => labelColour (label coins w (layout.values x w))
  let args := fun j => colours j ^^ wireMask coins (gate.input j).position
  let column := fun j => padColumn (gate.input j).useIndex (otherColourCode colours j) a.bit
  have hiddenNext : usesProcessedInactive gate active (prefixPositions ++ [live]) colours = true := by
    apply (processed_append gate active prefixPositions live colours).2
    right
    exact ⟨a.port, a.source, by rw [a.source]; exact a.inactive⟩
  have atPort : (gate.input a.port).position = live ∧
      args a.port ≠ layout.values x (gate.input a.port).position := by
    refine ⟨a.source, (inactiveArg_iff coins (layout.values x) _ _).2 ?_⟩
    rw [a.source]
    exact a.inactive
  have otherPort (j : Fin gate.arity) (different : j ≠ a.port) : (gate.input j).position ≠ live := by
    intro eq
    exact different (gateInput_position_injective gate (eq.trans a.source.symm))
  have sumEq :
      (∑ j, garblingPadAt matrix coins (layout.values x) (some (live, rowPower))
        (gate.input j).position (args j) (column j)) =
      (∑ j, garblingPadAt matrix coins (layout.values x) (some (live, fun _ => 0))
        (gate.input j).position (args j) (column j)) + rowPower (column a.port) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a.port),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ a.port)]
    have otherEq :
        (∑ j ∈ Finset.univ.erase a.port,
          garblingPadAt matrix coins (layout.values x) (some (live, rowPower))
            (gate.input j).position (args j) (column j)) =
        (∑ j ∈ Finset.univ.erase a.port,
          garblingPadAt matrix coins (layout.values x) (some (live, fun _ => 0))
            (gate.input j).position (args j) (column j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have noPad := otherPort j (Finset.mem_erase.mp hj).1
      simp [garblingPadAt, noPad]
    rw [otherEq]
    simp only [garblingPadAt, ite_eq_left atPort, add_zero]
  have cell := a.isGate
  dsimp only [garblingOpeningPosition] at cell
  dsimp only [gate, active, colours] at hiddenNext
  simp only [hybridScalar, a.isBand, cell, a.validRow, a.visible, hiddenNext,
    Bool.false_eq_true, ↓reduceIte, and_true]
  rw [sumEq, add_assoc]
  rfl

end Obfuscation.FE1

end
