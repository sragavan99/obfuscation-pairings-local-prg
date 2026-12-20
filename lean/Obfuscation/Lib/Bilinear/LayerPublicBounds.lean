module

public import Obfuscation.Defs.Bilinear.Layer
public import Obfuscation.Lib.Bilinear.Floors
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

/-!
Outside Lean: Mathlib.Analysis.SpecialFunctions.Pow.Real (`Real.rpow_le_rpow_of_exponent_le`),
Cslib.Computability.Encoding.Basic (`length_encProd`, `length_delimit`), and
CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
(`length_encList_le_mul`).

Checks the encoding length and address-independent bucket recipes in lem:layer (vi).
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open Cslib.Encoding Turing.MultiTapeTM
open scoped BigOperators

theorem layerBucketRecipes_public : LayerBucketRecipesPublic := by
  intro M m B B' sh addr addr' P hdiv
  refine ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro n W W' h c
  unfold Weights.cellWeight
  rw [h]

private theorem Schedule.beta_le_one {k : ℕ} (s : Schedule k) (hA : s.Admissible) (ν : Fin k) :
    s.beta ν ≤ 1 := by
  obtain ⟨ν, hν⟩ := ν
  induction ν with
  | zero => exact hA.1 ⟨0, hν⟩ rfl
  | succ j ih =>
    let u : Step k := ⟨j, by omega⟩
    exact (hA.2 u).1.trans (ih (by omega))

private theorem Schedule.B_le_rows {k M : ℕ} (s : Schedule k) (hM : 0 < M)
    (hA : s.Admissible) (ν : Fin k) : s.B M ν ≤ M := by
  have hBase : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hBound := (s.B_bounds hM ν).2.trans
    (Real.rpow_le_rpow_of_exponent_le hBase (s.beta_le_one hA ν))
  rw [Real.rpow_one] at hBound
  exact_mod_cast hBound

theorem Setup.addresses_le_rows {k M m : ℕ} {α : ℝ} (H : Setup k M m α) : m ≤ M := by
  have hBase : (1 : ℝ) ≤ M := by exact_mod_cast H.rows_pos
  have hBound := H.density.trans (Real.rpow_le_rpow_of_exponent_le hBase
    (show 1 - α ≤ 1 by linarith only [H.alpha_pos]))
  rw [Real.rpow_one] at hBound
  exact_mod_cast hBound

private abbrev PublicRowEncoding := encProd encUnary encUnary
private abbrev PublicHistoryEncoding := encProd encUnary (encList PublicRowEncoding)

private theorem roundPublicHistory_len {M m : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (hm : m ≤ M) (h : sh.History) :
    (PublicHistoryEncoding (sh.buckets h, (sh.rows h).sort.map fun i => (i.val, (addr i).val))).length ≤
      2 * sh.buckets h + 1 + (sh.rows h).card * (6 * M + 3) := by
  rw [length_encProd]
  simp only [encUnary_apply, List.length_replicate]
  apply Nat.add_le_add_left
  have hRows : (((sh.rows h).sort (· ≤ ·)).map fun i => (i.val, (addr i).val)).length =
      (sh.rows h).card := by simp
  rw [show 6 * M + 3 = 2 * (3 * M + 1) + 1 by omega]
  exact length_encList_le_mul (b := 3 * M + 1) PublicRowEncoding hRows.le
    (fun p hp => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      have hi := i.isLt
      have ha := (addr i).isLt.trans_le hm
      simp only [PublicRowEncoding, length_encProd, encUnary_apply, List.length_replicate]
      omega)

private theorem roundPublicLayout_len {M m : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (hm : m ≤ M) (hReduced : sh.Reduced) :
    ((encList PublicHistoryEncoding) ((List.finRange sh.historyCount).map fun h =>
      (sh.buckets h, (sh.rows h).sort.map fun i => (i.val, (addr i).val)))).length ≤
      (12 * M + 13) * sh.rowBucketCount := by
  have sum_bound (l : List sh.History) :
      ((encList PublicHistoryEncoding) (l.map fun h =>
        (sh.buckets h, (sh.rows h).sort.map fun i => (i.val, (addr i).val)))).length ≤
        (12 * M + 13) * (l.map fun h => (sh.rows h).card * sh.buckets h).sum := by
    induction l with
    | nil => simp
    | cons h l ih =>
      simp only [List.map_cons, encList_cons, List.length_append, length_delimit, List.sum_cons, Nat.mul_add]
      have hA := roundPublicHistory_len sh addr hm h
      have hRows := Nat.le_mul_of_pos_right (sh.rows h).card (hReduced h).2
      have hBuckets := Nat.le_mul_of_pos_left (sh.buckets h) (hReduced h).1
      have hOne : 1 ≤ (sh.rows h).card * sh.buckets h := Nat.mul_pos (hReduced h).1 (hReduced h).2
      have hRowsBound := Nat.mul_le_mul_right (6 * M + 3) hRows
      have hOneBound := Nat.mul_le_mul_right 3 hOne
      have hBucketsBound := Nat.mul_le_mul_right 4 hBuckets
      nlinarith only [ih, hA, hRowsBound, hOneBound, hBucketsBound]
  refine (sum_bound _).trans_eq ?_
  congr 1

theorem roundPublicInput_len {k M m : ℕ} {α : ℝ} (H : Setup k M m α)
    (s : Schedule k) (ν : Step k) (addr : Fin M → Fin m) (sh : Shape M)
    (hA : s.Admissible) (hReduced : sh.Reduced) :
    (roundPublicInputEncoding (roundPublicInput sh addr (s.B M ν.round)
        (s.B M ν.next) (s.r M ν))).length ≤
      20 * (1 + sh.cellCount (s.B M ν.round) + M) ^ 2 := by
  have hm := H.addresses_le_rows
  have hB := s.B_le_rows H.rows_pos hA ν.round
  have hB' := s.B_le_rows H.rows_pos hA ν.next
  have hr := s.r_le H.rows_pos hA ν
  have hLay := roundPublicLayout_len sh addr hm hReduced
  dsimp only [PublicHistoryEncoding, PublicRowEncoding] at hLay
  have hWrapped : (roundPublicInputEncoding (roundPublicInput sh addr (s.B M ν.round)
      (s.B M ν.next) (s.r M ν))).length ≤ 10 * M + 5 + (12 * M + 13) * sh.rowBucketCount := by
    simp only [roundPublicInputEncoding, roundPublicInput, length_encProd, encUnary_apply,
      List.length_replicate]
    omega
  refine hWrapped.trans ?_
  have hCells' := Nat.le_mul_of_pos_left sh.rowBucketCount (s.B_pos M ν.round)
  have hCells : sh.rowBucketCount ≤ sh.cellCount (s.B M ν.round) := hCells'
  have hprod := Nat.mul_le_mul_left (12 * M + 13) hCells
  nlinarith only [hprod]

end Obfuscation.Bilinear

end
