module

public import Obfuscation.Lib.Routing.Incidence
public import CslibFrontier.Computability.Circuit.Local
public import Mathlib.Data.List.NodupEquivFin

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Local` (`IsLocal.eq_of_isFixed`),
`CslibFrontier.Computability.Circuit.WireNumber` (`Wire.equivFin`, `Wire.toNat`),
`Mathlib.Data.List.NodupEquivFin` (`List.Nodup.getEquivOfForallMemList`),
and Lean's `List.pairwise_iff_getElem`, `List.Nodup.idxOf_getElem` and
`Array.getElem?_setIfInBounds`.

The clear and exponent evaluators share the ordered array pass. The pass
satisfies the local equations, and the rank equivalence with the library's
wires gives uniqueness for all rounds that use only earlier positions.
-/

@[expose] public section

namespace Obfuscation.Routing

/-- A round at position v depends only on labels at earlier positions in the order. -/
def DependsOnEarlier {q : ℕ} {α : Type} (round : (Position q → α) → Position q → α) : Prop :=
  ∀ a b v, (∀ u, (orderedPositions q).idxOf u < (orderedPositions q).idxOf v → a u = b u) →
    round a v = round b v

end Obfuscation.Routing

end

public section

namespace Obfuscation.Routing

open Cslib.Circuits

private def readLabels {q : ℕ} {α : Type} (fallback : α) (buffer : Array α) (v : Position q) : α :=
  buffer.getD v.number.val fallback

private def writeLabel {q : ℕ} {α : Type} (fallback : α)
    (round : (Position q → α) → Position q → α) (buffer : Array α) (v : Position q) : Array α :=
  buffer.setIfInBounds v.number.val (round (readLabels fallback buffer) v)

private theorem read_write_self {q : ℕ} {α : Type} (fallback : α)
    (round : (Position q → α) → Position q → α) {buffer : Array α}
    (size : buffer.size = D q * siteCount q) (v : Position q) :
    readLabels fallback (writeLabel fallback round buffer v) v = round (readLabels fallback buffer) v := by
  have bound : v.number.val < buffer.size := by
    rw [size]
    exact v.number.isLt
  simp [readLabels, writeLabel, Array.getD_eq_getD_getElem?, bound]

private theorem read_write_other {q : ℕ} {α : Type} (fallback : α)
    (round : (Position q → α) → Position q → α) (buffer : Array α) {v u : Position q}
    (distinct : v ≠ u) : readLabels fallback (writeLabel fallback round buffer v) u =
      readLabels fallback buffer u := by
  have indices : v.number.val ≠ u.number.val := fun h => distinct (Position.number_injective (Fin.ext h))
  simp [readLabels, writeLabel, Array.getD_eq_getD_getElem?, indices]

private theorem fold_preserves_read {q : ℕ} {α : Type} (fallback : α)
    (round : (Position q → α) → Position q → α) (schedule : List (Position q))
    (buffer : Array α) (v : Position q) (untouched : v ∉ schedule) :
    readLabels fallback (schedule.foldl (writeLabel fallback round) buffer) v =
      readLabels fallback buffer v := by
  induction schedule generalizing buffer with
  | nil => rfl
  | cons w later ih =>
    have head : w ≠ v := fun h => untouched (h ▸ List.mem_cons_self)
    have tail : v ∉ later := fun h => untouched (List.mem_cons_of_mem w h)
    rw [List.foldl_cons, ih _ tail]
    exact read_write_other fallback round buffer head

private theorem fold_fixed_at {q : ℕ} {α : Type} (fallback : α)
    (round : (Position q → α) → Position q → α) (locality : DependsOnEarlier round)
    (schedule : List (Position q))
    (increasing : schedule.Pairwise (fun u v => (orderedPositions q).idxOf u < (orderedPositions q).idxOf v))
    (buffer : Array α) (size : buffer.size = D q * siteCount q) (v : Position q) (member : v ∈ schedule) :
    let result := readLabels fallback (schedule.foldl (writeLabel fallback round) buffer)
    round result v = result v := by
  induction schedule generalizing buffer v with
  | nil => simp at member
  | cons w later ih =>
    let next := writeLabel fallback round buffer w
    have sizeNext : next.size = D q * siteCount q := by simpa [next, writeLabel] using size
    have orderTail := List.pairwise_cons.mp increasing
    rcases List.mem_cons.mp member with same | other
    · subst v
      let result : Position q → α := readLabels fallback (later.foldl (writeLabel fallback round) next)
      have preserved (u : Position q) (hu : (orderedPositions q).idxOf u ≤ (orderedPositions q).idxOf w) :
          result u = readLabels fallback next u :=
        fold_preserves_read fallback round later next u (fun h => (not_lt_of_ge hu) (orderTail.1 u h))
      change round result w = result w
      rw [preserved w le_rfl, read_write_self fallback round size w]
      refine locality result (readLabels fallback buffer) w fun u hu => ?_
      rw [preserved u hu.le]
      exact read_write_other fallback round buffer (fun h => (Nat.lt_irrefl _) (h ▸ hu))
    · exact ih orderTail.2 next sizeNext v other

theorem evaluatePositions_fixed {q : ℕ} {α : Type} (order : OrderedCandidateGraph q) (fallback : α)
    (round : (Position q → α) → Position q → α) (locality : DependsOnEarlier round) :
    round (evaluatePositions fallback round) = evaluatePositions fallback round := by
  have increasing : (orderedPositions q).Pairwise
      (fun u v => (orderedPositions q).idxOf u < (orderedPositions q).idxOf v) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hlt
    simpa only [order.nodup.idxOf_getElem i hi, order.nodup.idxOf_getElem j hj] using hlt
  exact funext fun v => fold_fixed_at fallback round locality (orderedPositions q) increasing _
    Array.size_replicate v (order.enumerates v)

/-- The clear step reads only earlier entries, as prescribed by the public order. -/
theorem cellValue_dependsOnEarlier {q n o : ℕ} (order : OrderedCandidateGraph q)
    (layout : Layout q n o) (x : def_bits n) :
    DependsOnEarlier (fun known w => (layout.cell w).value x known) := by
  intro a b w h
  dsimp only [Cell.value]
  split
  · rfl
  · rfl
  · rfl
  · rename_i g _
    apply congrArg g.table
    funext j
    exact h _ (order.earlier w (g.input j) (List.get_mem _ _))

/-- Clear evaluation satisfies the source-or-gate equation at every position. -/
theorem layoutValues_fixed {q n o : ℕ} (order : OrderedCandidateGraph q)
    (layout : Layout q n o) (x : def_bits n) (v : Position q) :
    layout.values x v = (layout.cell v).value x (layout.values x) :=
  (congrFun (evaluatePositions_fixed order false _ (cellValue_dependsOnEarlier order layout x)) v).symm

private def orderWireEquiv {q : ℕ} (order : OrderedCandidateGraph q) :
    Wire (orderedPositions q).length 0 ≃ Position q :=
  (Wire.equivFin _ 0).trans (List.Nodup.getEquivOfForallMemList _ order.nodup order.enumerates)

private theorem orderWireEquiv_number {q : ℕ} (order : OrderedCandidateGraph q)
    (w : Wire (orderedPositions q).length 0) :
    (orderedPositions q).idxOf (orderWireEquiv order w) = w.toNat :=
  List.get_idxOf order.nodup (Wire.equivFin _ 0 w)

/-- Two fixed labellings of an earlier-dependent round must coincide. -/
theorem orderedRound_fixed_unique {q : ℕ} {α : Type} (order : OrderedCandidateGraph q)
    (round : (Position q → α) → Position q → α) (locality : DependsOnEarlier round)
    {a b : Position q → α} (fixedA : round a = a) (fixedB : round b = b) : a = b := by
  let position := orderWireEquiv order
  let step := fun (values : Wire (orderedPositions q).length 0 → α) w =>
    round (values ∘ position.symm) (position w)
  have localStep : IsLocal step := by
    intro x y w earlier
    refine locality _ _ _ fun u hu => earlier (position.symm u) ?_
    rw [← orderWireEquiv_number order (position.symm u), ← orderWireEquiv_number order w]
    change (orderedPositions q).idxOf (position (position.symm u)) < (orderedPositions q).idxOf (position w)
    simpa only [Equiv.apply_symm_apply] using hu
  have wireFixed (values : Position q → α) (fixed : round values = values) :
      step (values ∘ position) = values ∘ position := by
    have transported : (values ∘ position) ∘ position.symm = values := by
      funext u
      simp [Function.comp_def]
    funext w
    change round ((values ∘ position) ∘ position.symm) (position w) = values (position w)
    rw [transported, fixed]
  have eq := localStep.eq_of_isFixed (wireFixed a fixedA) (wireFixed b fixedB)
  funext v
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun eq (position.symm v)

end Obfuscation.Routing

end
