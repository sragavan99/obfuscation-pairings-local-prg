module

public import Obfuscation.Defs.Sharing.Simulation
public import Obfuscation.Lib.TrackC.ConnectorIncidence
public import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
Outside Lean: `CslibFrontier.Foundations.Data.BitString.ZModTwo` (`BitString.bitEquiv`),
`Cslib.Probability.PMF` (`uniformOfFintype_map_equiv`),
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`Finset.sum_subset`),
`Mathlib.Algebra.BigOperators.Group.Finset.Piecewise` (`Finset.sum_ite_eq'`),
and `Mathlib.Algebra.BigOperators.Group.Finset.Defs` (`Finset.sum_map`).

Fixing the unselected edge tapes and the initial term values, a translation of
the selected edge tapes changes the base vertex assignment to the simulator's
chosen anchor assignment. The translation preserves the joint tape law.
-/

public section

namespace Obfuscation.Sharing

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
open scoped BigOperators

theorem connectorIncidence_off {n h j : ℕ} (u : Fin (h + 1))
    (pads : TreeEdge (connectorLeafCount n h j) → ZMod 2) (v : ScalarVertex n h j)
    (off : inTree u v = false) : connectorIncidence u pads v = 0 := by
  have missing (i : TreeVertex (connectorLeafCount n h j)) : treeVertex u i ≠ v := by
    intro eq
    have mem := (treeVertex_range u v).mp ⟨i, eq⟩
    rw [off] at mem
    contradiction
  unfold connectorIncidence incidence
  exact Finset.sum_eq_zero fun e _ => by simp [connectorEdgeEnds, missing]

private theorem connectorIncidence_at_tree {n h j : ℕ} (u : Fin (h + 1))
    (pads : TreeEdge (connectorLeafCount n h j) → ZMod 2)
    (v : TreeVertex (connectorLeafCount n h j)) :
    connectorIncidence u pads (treeVertex u v) = treeIncidence pads v := by
  simp [connectorIncidence, treeIncidence, incidence, connectorEdgeEnds, (treeVertex_injective u).eq_iff]

private theorem connectorIncidence_add {n h j : ℕ} (u : Fin (h + 1))
    (p r : TreeEdge (connectorLeafCount n h j) → ZMod 2) (v : ScalarVertex n h j) :
    connectorIncidence u (p + r) v = connectorIncidence u p v + connectorIncidence u r v := by
  unfold connectorIncidence incidence
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases left : (connectorEdgeEnds u e).1 = v <;>
    by_cases right : (connectorEdgeEnds u e).2 = v <;> simp [left, right]
  ac_rfl

private theorem connectorIncidence_range {n h j : ℕ} (u : Fin (h + 1))
    (bits : ScalarVertex n h j → ZMod 2) (even : ∑ v, bits v = 0)
    (supported : ∀ v, inTree u v = false → bits v = 0) :
    ∃ pads, connectorIncidence u pads = bits := by
  let embed : TreeVertex (connectorLeafCount n h j) ↪ ScalarVertex n h j :=
    ⟨treeVertex u, treeVertex_injective u⟩
  have parity : ∑ v, bits (embed v) = 0 := by
    rw [← Finset.sum_map, ← even]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ absent
    apply supported
    apply Bool.eq_false_iff.mpr
    intro mem
    obtain ⟨w, equal⟩ := (treeVertex_range u v).mpr mem
    exact absent (Finset.mem_map.mpr ⟨w, Finset.mem_univ _, equal⟩)
  obtain ⟨pads, matchTree⟩ := (treeIncidence_range _ _).mpr parity
  refine ⟨pads, funext fun v => ?_⟩
  by_cases off : inTree u v = false
  · rw [connectorIncidence_off u pads v off, supported v off]
  · have mem : inTree u v = true := by cases h : inTree u v <;> simp_all
    obtain ⟨w, rfl⟩ := (treeVertex_range u v).mpr mem
    rw [connectorIncidence_at_tree]
    exact congrFun matchTree w

private theorem treeCenter_sum {n h j : ℕ} (u : Fin (h + 1)) (scalar : ZMod 2)
    (outside : ScalarVertex n h j → ZMod 2) : ∑ v, treeCenter u scalar outside v = scalar := by
  simp [treeCenter, Finset.sum_add_distrib]

private theorem treeCenter_off {n h j : ℕ} (u : Fin (h + 1)) (scalar : ZMod 2)
    (outside : ScalarVertex n h j → ZMod 2) (v : ScalarVertex n h j) (off : inTree u v = false) :
    treeCenter u scalar outside v = outside v := by
  have ne : v ≠ treeAnchor n j u := by
    rintro rfl
    simp [treeAnchor, inTree, mentions] at off
  simp [treeCenter, off, ne]

private theorem treeCenter_shift {n h j : ℕ} (u : Fin (h + 1)) (scalar : ZMod 2)
    (outside base : ScalarVertex n h j → ZMod 2)
    (same : ∀ v, inTree u v = false → base v = outside v)
    (total : ∑ v, base v = scalar) :
    ∃ shift, ∀ v, base v = treeCenter u scalar outside v + connectorIncidence u shift v := by
  let difference := fun v => base v - treeCenter u scalar outside v
  have even : ∑ v, difference v = 0 := by
    rw [Finset.sum_sub_distrib, total, treeCenter_sum, sub_self]
  obtain ⟨shift, proceeds⟩ := connectorIncidence_range u difference even fun v off => by
    simp [difference, same v off, treeCenter_off u scalar outside v off]
  refine ⟨shift, fun v => ?_⟩
  rw [congrFun proceeds v]
  exact (add_sub_cancel _ _).symm

theorem bitValue_eq_bitEquiv (b : Bool) : bitValue b = Cslib.BitString.bitEquiv.symm b := by
  cases b <;> rfl

private def bitTranslation (c : ZMod 2) : Equiv.Perm Bool :=
  Cslib.BitString.bitEquiv.symm.toEquiv.trans
    ((Equiv.addRight c).trans Cslib.BitString.bitEquiv.toEquiv)

private theorem bitValue_translation (c : ZMod 2) (b : Bool) :
    bitValue (bitTranslation c b) = bitValue b + c := by
  rw [bitValue_eq_bitEquiv, bitValue_eq_bitEquiv]
  exact Cslib.BitString.bitEquiv.symm_apply_apply (Cslib.BitString.bitEquiv.symm b + c)

/-- Use a separate translation of the selected tree-edge bits at each cell, formula and scalar. -/
theorem treeGrid_law {M a n h j : ℕ} (u : Fin (h + 1))
    (systems : SharingCell M → Fin a → FormulaSystem n)
    (outside base : SharingView M a n h j)
    (same : ∀ cell f p v, inTree u v = false → base cell f p v = outside cell f p v)
    (total : ∀ cell f p, ∑ v, base cell f p v = systems cell f p.1 p.2) :
    (uniformOfFintype (TreeCoinGrid M a n h j)).map
      (fun tape : TreeCoinGrid M a n h j => fun cell f p v =>
        base cell f p v + connectorIncidence u (fun e => bitValue (tape f p e cell.2 cell.1)) v) =
    (uniformOfFintype (TreeCoinGrid M a n h j)).map
      (fun tape => fun cell f p v =>
        sharingFillTree u (systems cell f p.1 p.2) (outside cell f p)
          (fun e => bitValue (tape f p e cell.2 cell.1)) v) := by
  classical
  choose shift shift_eq using fun cell f p => treeCenter_shift u (systems cell f p.1 p.2)
    (outside cell f p) (base cell f p) (same cell f p) (total cell f p)
  let translation : Equiv.Perm (TreeCoinGrid M a n h j) :=
    Equiv.piCongrRight fun f => Equiv.piCongrRight fun p => Equiv.piCongrRight fun e =>
      Equiv.piCongrRight fun col => Equiv.piCongrRight fun row => bitTranslation (shift (row, col) f p e)
  conv_rhs => rw [← uniformOfFintype_map_equiv translation, PMF.map_comp]
  congr 1
  funext tape cell f p v
  have relabel (e : TreeEdge (connectorLeafCount n h j)) :
      bitValue (translation tape f p e cell.2 cell.1) =
        bitValue (tape f p e cell.2 cell.1) + shift cell f p e :=
    bitValue_translation _ _
  simp only [Function.comp_apply, sharingFillTree, relabel]
  rw [show (fun e => bitValue (tape f p e cell.2 cell.1) + shift cell f p e) =
    (fun e => bitValue (tape f p e cell.2 cell.1)) + shift cell f p from rfl,
    connectorIncidence_add, shift_eq cell f p v]
  ac_rfl

end Obfuscation.Sharing

end
