module

public import Obfuscation.Defs.LFN.PRGDesc
public import Obfuscation.Defs.LFN.SparseMat
public import CslibFrontier.Computability.Circuit.Boolean.Formula

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Boolean.Formula` (`Formula.toCircuit`).
-/

namespace Obfuscation

open Cslib.Circuits

-- Replacing exact weight by a cap would admit this all-zero row.
example : ¬ ∃ row : SparseRow 2 1, row.val = (fun _ => false) := by
  rintro ⟨row, hrow⟩
  have h := row.property
  rw [hrow] at h
  simp [sparseRowSupport] at h

-- A weight floor would admit this all-one row.
example : ¬ ∃ row : SparseRow 2 1, row.val = (fun _ => true) := by
  rintro ⟨row, hrow⟩
  have h := row.property
  rw [hrow] at h
  simp [sparseRowSupport] at h

private def sampleSparseMatrix : SparseMat 3 1 2 :=
  fun _ => ⟨(fun i => i == 0 || i == 2), by decide⟩

-- The high address participates in the binary matrix product.
example : sparseMatEval sampleSparseMatrix (fun i => i == 2) 0 = true := by
  decide

-- Both participating bits are one, which yields parity zero and OR one.
example : sparseMatEval sampleSparseMatrix (fun i => i == 0 || i == 2) 0 = false := by
  decide

private def reverseTwo : def_circuit (0 + 2) 2 := Circuit.wiring Boolean.signature Fin.rev

-- The first one-local output responds to the second seed position.
example : (1 : Fin 2) ∈ prgProbeAddresses reverseTwo Fin.elim0 1 0 := by
  unfold prgProbeAddresses
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, {1}, ?_, by simp, ?_⟩
  · decide
  · decide

example : (0 : Fin 2) ∉ prgProbeAddresses reverseTwo Fin.elim0 1 0 := by
  decide

private def andThree : def_circuit (0 + 3) 1 :=
  (((Formula.input 0).and (Formula.input 1)).and (Formula.input 2)).toCircuit

-- Three-input AND is invisible on the weight-at-most-two probes.
example : prgProbeAddresses andThree Fin.elim0 2 0 = ∅ := by
  decide

end Obfuscation
