module

public import Obfuscation.Statements.lem_local_randomness
import Obfuscation.Lib.SPRG.CompiledWiringLaw

/-!
This file proves `lem:local-randomness`.

Outside Lean: `Init.Data.Nat.Bitwise.Lemmas` (`Nat.eq_of_testBit_eq`,
`Nat.testBit_two_pow_mul_add`, `Nat.testBit_xor`, `Nat.testBit_two_pow`),
`Init.Data.Nat.Lemmas` (`Nat.pow_lt_pow_right`),
`Mathlib.Data.Fintype.Prod` (`Fintype.card_prod`), and
`Mathlib.Data.Fintype.Card` (`Fintype.card_fin`).
-/

@[expose] public section

namespace Obfuscation

open Obfuscation.SPRG Obfuscation.OutputMatrix

/-- Flipping a low bit commutes with adjoining the unchanged high field. -/
private theorem flatten_column_xor {j q p : ℕ} (i : ℕ) (hj : j < 2 ^ q) (hp : p < q) :
    i * 2 ^ q + (j ^^^ 2 ^ p) = (i * 2 ^ q + j) ^^^ 2 ^ p := by
  have hflip := Nat.xor_lt_two_pow hj (Nat.pow_lt_pow_right (by decide) hp)
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.mul_comm i, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hflip,
    Nat.testBit_two_pow_mul_add _ hj, Nat.testBit_two_pow]
  by_cases hb : b < q
  · simp [hb]
  · simp [hb, show p ≠ b by omega]

/-- Flipping a high bit moves its mask by the width of the low field. -/
private theorem flatten_row_xor {j q : ℕ} (i p : ℕ) (hj : j < 2 ^ q) :
    (i ^^^ 2 ^ p) * 2 ^ q + j = (i * 2 ^ q + j) ^^^ 2 ^ (q + p) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.mul_comm (i ^^^ 2 ^ p), Nat.mul_comm i]
  simp only [Nat.testBit_two_pow_mul_add _ hj, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hb : b < q
  · simp [hb, show q + p ≠ b by omega]
  · simp [hb, show q + p = b ↔ p = b - q by omega]

private theorem movement_flatten {q : ℕ} (code : Fin (1 + 2 * q)) (i j : Fin (2 ^ q)) :
    (rowPermutation q code i).val * 2 ^ q + (columnPermutation q code j).val =
      (i.val * 2 ^ q + j.val) ^^^ movementMask code := by
  by_cases hz : code.val = 0
  · simp [rowPermutation, columnPermutation, movementMask, hz]
  · by_cases hq : code.val ≤ q
    · have hp : code.val - 1 < q := by omega
      have hh : 0 < code.val ∧ code.val ≤ q := ⟨Nat.pos_of_ne_zero hz, hq⟩
      simpa [rowPermutation, columnPermutation, movementMask, flipCoordinate, hh, hz,
        Nat.not_lt_of_ge hq] using flatten_column_xor i.val j.isLt hp
    · have hh : q < code.val := Nat.lt_of_not_ge hq
      have hmask : q + (code.val - q - 1) = code.val - 1 := by omega
      simpa [rowPermutation, columnPermutation, movementMask, flipCoordinate, hq, hh, hz,
        hmask] using flatten_row_xor i.val (code.val - q - 1) j.isLt

private theorem movementMask_injective {q : ℕ} : Function.Injective (@movementMask q) := by
  intro a b h
  apply Fin.ext
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
  · exact ha.trans hb.symm
  · simp only [movementMask, ha, hb, ite_true, ite_false] at h
    exact (Nat.ne_of_gt (Nat.two_pow_pos _) h.symm).elim
  · simp only [movementMask, ha, hb, ite_true, ite_false] at h
    exact (Nat.ne_of_gt (Nat.two_pow_pos _) h).elim
  · have hp : (2 : ℕ) ^ (a.val - 1) = 2 ^ (b.val - 1) := by
      simpa [movementMask, ha, hb] using h
    have mono : StrictMono (fun n : ℕ => (2 : ℕ) ^ n) :=
      fun _ _ hlt => Nat.pow_lt_pow_right (by decide) hlt
    have he := mono.injective hp
    omega

private theorem movement_permutations_injective (q : ℕ) :
    Function.Injective (fun code : Fin (1 + 2 * q) =>
      (rowPermutation q code, columnPermutation q code)) := by
  intro a b h
  let z : Fin (2 ^ q) := ⟨0, Nat.two_pow_pos q⟩
  have equal := congrArg (fun pair : Equiv.Perm (Fin (2 ^ q)) × Equiv.Perm (Fin (2 ^ q)) =>
    (pair.1 z).val * 2 ^ q + (pair.2 z).val) h
  change (rowPermutation q a z).val * 2 ^ q + (columnPermutation q a z).val =
    (rowPermutation q b z).val * 2 ^ q + (columnPermutation q b z).val at equal
  rw [movement_flatten, movement_flatten] at equal
  apply movementMask_injective
  simpa [z] using equal

theorem lem_local_randomness : Statements.lem_local_randomness := by
  intro nG out shares types e B d q hn _ _ hArity hExact M hM fits indices tapes supported
  have hSeeds : columnSeedsFromFields B fits.2.1
        (fun u => frame (tapeLength nG e) (B.publicString (indices u))) tapes =
      columnSeeds B fits.2.1 indices tapes := by
    funext u a j
    exact B.seedFromField_frame fits.2.1 (indices u) (fits.1 _ (supported u)) (tapes u a j)
  refine ⟨by simp, movement_permutations_injective q, movement_flatten, hSeeds, ?_, ?_⟩
  · intro u a code i j
    change B.evaluate (indices u) (columnSeeds B fits.2.1 indices tapes u a
      (columnPermutation q code j)) (Fin.castLE hM (rowPermutation q code i)) =
      (readSlotRow (d := d) hn (B.slotWiring d (indices u) hM) (rowPermutation q code i)).eval
        (columnSeedsFromFields B fits.2.1
          (fun u => frame (tapeLength nG e) (B.publicString (indices u))) tapes u a
            (columnPermutation q code j))
    rw [hSeeds, B.readSlotRow_slotWiring hn hArity _ (supported u), hExact _ (supported u)]
  · intro u a code code' j j' h
    change (fun b => (columnSeedsFromFields B fits.2.1 _ tapes u a (columnPermutation q code j)) b) =
      (fun b => (columnSeedsFromFields B fits.2.1 _ tapes u a (columnPermutation q code' j')) b)
    rw [h]

end Obfuscation

end
