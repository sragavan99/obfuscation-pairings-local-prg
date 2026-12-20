module

public import Obfuscation.Statements.cor_tile
public import Obfuscation.Lib.Bilinear.TileLength
public import Obfuscation.Lib.Bilinear.TileProgramBranch
public import Obfuscation.Lib.Bilinear.TileProgramCoefficient
public import Obfuscation.Lib.Bilinear.TileOutputAssembly

/-!
Outside Lean: Lean's conditional case split and order laws (`le_of_lt`, `lt_of_not_ge`).

Checks cor:tile by joining the direct and recursive printers at the integer density threshold.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Bilinear Turing.MultiTapeTM

theorem cor_tile : Statements.cor_tile := by
  intro k _
  let recursive := tileProgramOutput k (tileNaturalCoefficient k)
  have hPoly : ComputableInPolyTime recursive TileNaturalInputEncoding tileOutputEncoding :=
    tileProgramOutput_polyTime k (tileNaturalCoefficient_polyTime k)
  refine ⟨tileProgram k recursive, tileProgram_polyTime k hPoly, ?_⟩
  intro M m α H a
  dsimp only
  rw [tileProgram_on_input H a]
  refine ⟨tileInput_length H a, ?_⟩
  by_cases hTest : (2 * k) ^ 4 * m ^ 3 ≤ M ^ 3
  · let β := tileEndpoint M m
    have hβ := tileEndpoint_pos H
    have hβOne := (tileEndpoint_spec H).2.1
    have hDensity := (tileEndpoint_spec H).2.2.ge
    have hRec := (tileRecursive_iff H).mp hTest
    have hA := (Obfuscation.lem_tile_schedule k M m β H.rounds_pos hβ H.rows_pos H.addresses_pos
      hβOne hDensity).2.1.1
    let s := tileSchedule H.rounds_pos hβ
    let L := tileLayout s H.rounds_pos H.rows_pos a
    let target (i j : Fin M) := FE1.descentCellCoefficient s (fun _ => a) k
      (⟨firstRound H.rounds_pos, tileRootCell s H.rounds_pos H.rows_pos a i j⟩ : L.Cell)
    have hMatch : recursive (tileInput a) = tileRecursiveOutput s H.rounds_pos H.rows_pos a :=
      tileProgramOutput_eq H a (tileNaturalCoefficient k) target (tileNaturalCoefficient_eq H a)
    rw [ite_eq_left hTest, hMatch]
    refine ⟨tileRecursiveOutput_valid _ _ _ _ hA, ?_⟩
    intro X
    exact ⟨tileEndpoint_length_transfer H (tileRecursiveOutput_length H hβ hβOne hDensity hRec a X),
      tileRecursiveOutput_decodes _ _ _ _ H X⟩
  · have hDirect := le_of_lt (lt_of_not_ge (fun hr => hTest ((tileRecursive_iff H).mpr hr)))
    rw [ite_eq_right hTest]
    refine ⟨tileDirectOutput_valid H.rows_pos a, ?_⟩
    intro X
    exact ⟨tileLength_direct H X (tileDirectOutput_length k (tileInput a)).le hDirect,
      tileDirectOutput_decodes a X⟩

end Obfuscation

end
