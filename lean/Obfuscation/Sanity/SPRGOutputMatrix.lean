module

public import Obfuscation.Defs.OutputMatrix.Offsets
public import Obfuscation.Defs.OutputMatrix.OutputMatrix
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: cslib `Cslib.Circuits.Circuit.wiring` for the finite sampler,
`CslibFrontier.Probability.Product` (`pi`, `mem_support_pi_iff`),
`CslibFrontier.Probability.PMF.Uniform` (`mem_support_uniformOfFintype`), and
Mathlib's `PMF.map_bind`, `map_comp`, `bind_pure`, `map_const`, `map_id`,
`mem_support_bind_iff` and `mem_support_map_iff`.
-/

namespace Obfuscation.OutputMatrix

open Obfuscation.SPRG Cslib.Circuits
open Cslib.Probability.PMF (pi mem_support_pi_iff mem_support_uniformOfFintype)

-- At q=2, code 2 flips the highest column bit and code 3 flips the lowest row bit.
example : (rowPermutation 2 2 1).val = 1 ∧ (columnPermutation 2 2 1).val = 3 ∧
    (rowPermutation 2 3 1).val = 0 ∧ (columnPermutation 2 3 1).val = 1 := by
  decide

-- The largest movement code still acts on only one bit, and code zero preserves the site.
example : ∀ (code : Fin 5) (i j : Fin 4),
    (rowPermutation 2 code i).val * 4 + (columnPermutation 2 code j).val =
      (i.val * 4 + j.val) ^^^ movementMask (q := 2) code := by
  decide

private abbrev sample : AtLength 2 4 where
  indexWidth := 1
  idSampler := ⟨1, Circuit.wiring Boolean.signature (fun _ => 0)⟩
  wire := fun _ i => ⟨1, fun _ => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩,
    fun x => if i.val < 2 then x 0 else !x 0⟩
  evaluate := fun _ s i =>
    let x := s ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
    if i.val < 2 then x else !x
  publicCapacity := 1
  publicString := fun I => [I 0]
  seedSampler := ⟨1, Circuit.wiring Boolean.signature Fin.succ⟩

private def indices (u : Fin 2) : def_bits sample.indexWidth := fun _ => u == 1

private def tapes : Fin 2 → Fin 2 → Fin 4 → def_bits (tapeLength 2 0) :=
  fun _ a j b => b.val == 0 && a.val == j.val

private def matrix : Fin 2 → Fin 2 → Fin 4 → Fin 4 → Bool :=
  def_output_matrix sample (e := 0) (by decide) (by decide) indices tapes

private def framedSeeds : Fin 2 → Fin 2 → Fin 4 → def_bits 2 :=
  columnSeedsFromFields sample (e := 0) (by decide)
    (fun u => frame (tapeLength 2 0) (sample.publicString (indices u))) tapes

private def rows : def_bits (slotWiringLength 2 1 4) :=
  sample.slotWiring 1 (indices 0) (by decide)

-- A share change can change the public-string seed bit at the same type and column.
example : framedSeeds 0 0 0 0 = false ∧ framedSeeds 1 0 0 0 = true ∧
    matrix 0 0 0 0 = false ∧ matrix 1 0 0 0 = true := by
  decide

-- A type or column change can change the tape-sourced bit. Reading the row as a
-- column or reading the unused tape suffix would fail this check.
example : matrix 0 0 0 1 = true ∧ matrix 0 1 0 1 = false ∧ matrix 0 0 1 1 = false := by
  decide

-- Compare the outputs after moving only the column and only the row.
example : matrix 0 0 (columnPermutation 2 1 0) (rowPermutation 2 1 1) = false ∧
    matrix 0 0 (columnPermutation 2 3 0) (rowPermutation 2 3 0) = true := by
  decide

-- The first row-bit flip reads row 1's seed address from the shared compiled word.
example :
    (readSlotRow (m := 2) (d := 1) (by decide) rows
      (rowPermutation 2 3 0)).addresses (0 : Fin 1) = 1 := by
  decide

-- The power-of-two boundaries distinguish the two ceiling logarithms and
-- the length prefix from rounding without the extra one.
example : logLength 2 = 2 ∧ logLength 3 = 3 ∧ logLength 6 = 3 ∧
    addressWidth 2 = 2 ∧ addressWidth 4 = 3 := by decide

example : tapeLength 6 2 = 54 ∧ publicFieldLength 6 2 = 60 ∧ publicFieldLength 2 0 = 4 ∧
    rowWidth 4 2 = 10 ∧ slotWiringLength 4 2 3 = 30 ∧ slotWiringLength 4 2 0 = 0 ∧
    tapeWiringLength 6 2 2 3 = 90 ∧ tapeWiringLength 6 2 2 0 = 60 := by decide

private def compiled (u : Fin 2) : def_bits (tapeWiringLength 2 1 0 4) :=
  sample.tapeWiring 1 0 (indices u) (by decide)

-- Decoding the public field retains a true bit and distinguishes a present false
-- bit from an empty string. The remaining word contains the four ordered rows.
example : unframe (bitsLeft (n := publicFieldLength 2 0) (compiled 0)) = [false] ∧
    unframe (bitsLeft (n := publicFieldLength 2 0) (compiled 1)) = [true] ∧
    (∀ j : Fin (slotWiringLength 2 1 4), bitsRight (n := publicFieldLength 2 0) (compiled 0) j = rows j) := by
  decide

-- Rows 0 and 1 have identity tables and rows 2 and 3 have NOT tables. Checking
-- both inputs at every row detects reversal of the stored or decoded table.
example : ∀ (j : Fin 4) (a : Fin 2),
    (readSlotRow (m := 2) (d := 1) (by decide) rows j).table (binaryField 1 a.val) =
      (sample.wire (indices 0) j).table (binaryField 1 a.val) := by decide

example : ∀ (u : Fin 2) (j : Fin 4) (tape : def_bits (tapeLength 2 0)),
    (readSlotRow (m := 2) (d := 1) (by decide)
      (bitsRight (n := publicFieldLength 2 0) (compiled u)) j).eval
        (sample.seedFromField (by decide) (bitsLeft (n := publicFieldLength 2 0) (compiled u)) tape) =
      sample.tapeEval (by decide) (indices u) tape j := by decide

private theorem sample_indexLaw : sample.indexLaw = uniformBits 1 := by
  change (uniformBits 1).map (sample.idSampler.run Fin.elim0) = _
  have hRun : sample.idSampler.run Fin.elim0 = id := by
    funext tape j
    rw [Subsingleton.elim j 0]
    rfl
  rw [hRun, PMF.map_id]

private noncomputable def twoColumnLaw :
    PMF ((Fin 2 → def_bits 1) × (Fin 2 → Fin 1 → Fin 2 → Fin 2 → Bool)) :=
  outputMatrixLaw sample (e := 0) (by decide) (by decide)

-- Both indices in the first marginal are independent draws from the index sampler.
example : twoColumnLaw.map Prod.fst = pi (fun _ : Fin 2 => uniformBits 1) := by
  rw [twoColumnLaw, outputMatrixLaw, PMF.map_bind, ← sample_indexLaw]
  refine Eq.trans ?_ (PMF.bind_pure _)
  apply congrArg ((pi fun _ : Fin 2 => sample.indexLaw).bind)
  funext I
  rw [PMF.map_comp]
  exact PMF.map_const _ _

private def twoColumnTapes : Fin 2 → Fin 1 → Fin 2 → def_bits (tapeLength 2 0) :=
  fun _ _ j b => j.val == 1 && b.val == 0

private def twoColumnMatrix : Fin 2 → Fin 1 → Fin 2 → Fin 2 → Bool :=
  def_output_matrix sample (e := 0) (by decide) (by decide) indices twoColumnTapes

-- The mixed index tuple can occur with column tapes giving different bits in
-- the two columns of the same share. All-zero or shared column tapes rule it out.
example : (indices, twoColumnMatrix) ∈ twoColumnLaw.support ∧
    twoColumnMatrix 0 0 0 1 = false ∧ twoColumnMatrix 0 0 1 1 = true := by
  refine ⟨?_, by decide, by decide⟩
  rw [twoColumnLaw, outputMatrixLaw, PMF.mem_support_bind_iff]
  refine ⟨indices, ?_, ?_⟩
  · apply (mem_support_pi_iff _ _).mpr
    intro u
    rw [sample_indexLaw]
    exact mem_support_uniformOfFintype (indices u)
  · rw [PMF.mem_support_map_iff]
    refine ⟨twoColumnTapes, ?_, rfl⟩
    simp only [mem_support_pi_iff]
    intro u a j
    exact mem_support_uniformOfFintype (twoColumnTapes u a j)

end Obfuscation.OutputMatrix
