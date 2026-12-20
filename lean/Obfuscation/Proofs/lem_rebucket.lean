module

public import Obfuscation.Statements.lem_rebucket
public import Obfuscation.Lib.Bilinear.RebucketFacts

/-!
Outside Lean: Mathlib.Algebra.Order.Floor.Div (`ceilDiv_le_iff_le_mul`),
Mathlib.Algebra.BigOperators.Group.Finset.Basic (`Finset.prod_eq_one`),
and Mathlib tactics `push_cast` and `field_simp`.

Checks `lem_rebucket`, including preservation of the labels and the exact count at a power of two.
-/

@[expose] public section

namespace Obfuscation

open Bilinear
open scoped BigOperators

private theorem rebucket_at_most_double {k M m w B : ℕ} {ν : Fin k}
    (S : State M m ν w) (hB : 0 < B) (hBw : B ≤ w) :
    (S.rebucket hB).cellCount ≤ 2 * S.cellCount := by
  have hh : B * (w ⌈/⌉ B) ≤ 2 * w := by
    have := ceilDiv_mul_le_add_pred w B
    rw [Nat.mul_comm] at this
    omega
  rw [S.rebucket_count hB]
  change _ ≤ 2 * (w * S.shape.rowBucketCount)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hh

private theorem rebucket_columnLabelled {k M m w B : ℕ} {ν : Fin k}
    (S : State M m ν w) (hB : 0 < B) (X : Arrays k M m) (hX : S.ColumnLabelled X) :
    (S.rebucket hB).ColumnLabelled X := by
  obtain ⟨J, hJ⟩ := hX
  exact ⟨fun b y => J ⟨b.1, b.2.divNat⟩ (rebucketColumn hB b.2.modNat y),
    fun _ _ _ _ => hJ _ _ _ _⟩

private theorem powerOfTwo_eq {n : ℕ} (h : n.isPowerOfTwo) : n = 2 ^ n.log2 := by
  obtain ⟨hn, hzero⟩ := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mpr h
  obtain ⟨hlo, hhi⟩ := (Nat.log2_eq_iff hn).mp (rfl : n.log2 = n.log2)
  by_contra hne
  have hp : 0 < 2 ^ n.log2 := Nat.pow_pos (by decide)
  have hn' : n - 1 ≠ 0 := by omega
  have hlog : (n - 1).log2 = n.log2 := (Nat.log2_eq_iff hn').mpr ⟨by omega, by omega⟩
  have hbit₁ := Nat.testBit_log2 hn
  have hbit₂ := Nat.testBit_log2 hn'
  rw [hlog] at hbit₂
  have he := congrArg (fun x : ℕ => x.testBit n.log2) hzero
  simp [Nat.testBit_and, hbit₁, hbit₂] at he

theorem lem_rebucket : Statements.lem_rebucket := by
  constructor
  · intro k M m w B ν S a s hB hBw X
    dsimp only
    refine ⟨S.rebucket_value hB a, S.rebucketCell_bijective hB, ?_,
      rebucket_at_most_double S hB hBw, ?_, ?_, rebucket_columnLabelled S hB X, ?_, ?_⟩
    · rw [S.rebucket_count hB]
      change (_ : ℝ) = _ * _ * ↑(w * S.shape.rowBucketCount)
      push_cast
      have hw : (w : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.width_pos)
      field_simp
    · intro hS h
      have hceil : 0 < w ⌈/⌉ B := by
        by_contra! hh
        have hzero := (ceilDiv_le_iff_le_mul hB).mp hh
        simp at hzero
        omega
      exact ⟨(hS h).1, Nat.mul_pos (hS h).2 hceil⟩
    · intro hS
      exact ⟨fun _ _ => hS.1 _ _, fun _ _ _ _ => hS.2 _ _ _ _⟩
    · intro hS
      exact ⟨rebucket_columnLabelled S hB X hS.1, fun _ _ => hS.2 _ _⟩
    · intro hS h
      exact hS h
  · intro k M m hk hM a s X
    dsimp only
    let S := State.root hk hM X
    have labels : S.ColumnLabelled X := ⟨fun _ y => y, fun _ _ _ _ => rfl⟩
    refine ⟨State.root_value hk hM X a, ?_, labels, ⟨labels, ?_⟩,
      fun hX => ⟨fun _ _ => Or.inr rfl, fun _ _ _ _ => hX _ _ _⟩, ?_⟩
    · intro h
      change M - s.populationLoss M m (firstRound hk) ≤
        (Finset.univ : Finset (Fin M)).card * s.pi M (firstRound hk)
      simp [Schedule.pi, firstRound, Fin.lt_def]
    · intro b i
      have empty : IsEmpty (Past (firstRound hk)) := ⟨fun q => Nat.not_lt_zero _ q.property⟩
      exact ⟨fun q => (empty.false q).elim, by simp [State.root]⟩
    · intro hA
      let B := s.B M (firstRound hk)
      have hB : 0 < B := s.B_pos M (firstRound hk)
      have hBM : B ≤ M := s.B_first_le M hM hA hk
      refine ⟨(rebucket_at_most_double S hB hBM).trans_eq
        (congrArg (2 * ·) (State.root_count hk hM X)), ?_⟩
      intro hPow
      have hdvd : B ∣ M := by
        have hn := powerOfTwo_eq hPow
        obtain ⟨b, hb⟩ : ∃ b, B = 2 ^ b := ⟨_, rfl⟩
        simpa only [← hb, ← hn] using
          (Nat.pow_dvd_pow_iff_pow_le_pow (x := 2) (k := b) (l := M.log2) (by decide)).mpr
            (by simpa only [← hb, ← hn] using hBM)
      obtain ⟨d, hd⟩ := hdvd
      have hceil : M ⌈/⌉ B = d := by
        apply Nat.le_antisymm
        · exact (ceilDiv_le_iff_le_mul hB).mpr (le_of_eq hd)
        · have hh : B * d ≤ B * (M ⌈/⌉ B) :=
            hd ▸ (ceilDiv_le_iff_le_mul hB).mp (show M ⌈/⌉ B ≤ M ⌈/⌉ B from le_rfl)
          exact Nat.le_of_mul_le_mul_left hh hB
      have hRows : S.shape.rowBucketCount = M := by
        change (∑ _ : Fin 1, (Finset.univ : Finset (Fin M)).card * 1) = M
        simp [Finset.card_univ, Fintype.card_fin]
      rw [S.rebucket_count hB, hceil, hRows, ← hd, pow_two]

end Obfuscation

end
