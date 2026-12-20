module

public import Obfuscation.Statements.lem_history_rows
public import Obfuscation.Proofs.lem_schedule
public import Obfuscation.Lib.Bilinear.ChildShapeFacts
public import Obfuscation.Lib.Bilinear.ForestStateLaw
public import Obfuscation.Lib.Bilinear.ForestStructure
public import Obfuscation.Lib.Bilinear.LayerCounting

/-!
Outside Lean: Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
(`mul_le_mul_of_nonneg_right`), Mathlib.Algebra.Order.Field.Basic (`div_le_iff₀`).

Checks `lem_history_rows` by taking the rows from the actual split histories,
and bounding population, storage and constant charges at each retained node.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

private theorem splitShape_historyRows {M m B : ℕ} (sh : Shape M) (addr : Fin M → Fin m)
    (buckets : sh.History × Fin B → ℕ) (hB : 0 < B) :
    let raw := splitShape sh addr B buckets
    ChildHistoryRows sh addr raw.reduce (fun h => finProdFinEquiv.symm (raw.liveHistory h)) := by
  intro raw h
  let p := finProdFinEquiv.symm (raw.liveHistory h)
  change splitRows sh addr B p = (rowGroups sh addr B p.1).image (fun g => (g.row p.2).val) ∧
    (splitRows sh addr B p).card = (rowGroups sh addr B p.1).card ∧ _
  refine ⟨splitRows_eq_image sh addr p.1 p.2, splitRows_card sh addr p.1 p.2, ?_⟩
  have hlo := rowGroups_card_lower sh addr hB p.1
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hR : ((sh.rows p.1).card : ℝ) ≤
      ((rowGroups sh addr B p.1).card + (m : ℝ)) * (B : ℝ) := by exact_mod_cast hlo
  linarith only [(div_le_iff₀ hB').mpr hR]

end Obfuscation.Bilinear

namespace Obfuscation

open Bilinear

theorem lem_history_rows : Statements.lem_history_rows := by
  intro k M m α c hd
  have hSchedule := lem_schedule k M m α c.setup
  let s := c.schedule
  let hA : s.Admissible := hSchedule.2.2.1.1
  have hR : s.Populated M m c.setup.rounds_pos := hSchedule.2.2.2.2.2 hd
  refine ⟨hA, fun X weights hX node hn => ?_⟩
  let sh := node.state.shape
  let ν := node.round
  let B := s.B M ν
  let N : ℝ := node.state.cellCount
  let a := c.rootAddresses node.address.root
  have hPop := (descentForest_state_invariants c.rootAddresses c.invocationRule weights
    c.setup.rounds_pos c.setup.rows_pos hA X hX node hn).2.2
  have hhalf := s.populationHalf c.setup.rounds_pos hR ν
  have hloss : s.populationLoss M m ν ≤ M := by
    exact_mod_cast (show (s.populationLoss M m ν : ℝ) ≤ M by
      linarith only [hhalf, Nat.cast_nonneg (α := ℝ) M])
  refine ⟨⟨?_, hhalf, s.pi_le c.setup.rows_pos ν⟩, ?_, ?_, ?_⟩
  · intro h
    have hh : ((M - s.populationLoss M m ν : ℕ) : ℝ) ≤
        ((sh.rows h).card : ℝ) * (s.pi M ν : ℝ) := by exact_mod_cast hPop h
    simpa only [Nat.cast_sub hloss] using hh
  · intro v hv
    have hgroups : ∀ h : sh.History, (rowGroups sh (a ν) B h).Nonempty := by
      cases node
      cases hv
      exact populationRowGroups s c.setup.rounds_pos c.setup.addresses_pos a v _ hPop hR
    have hLeft : (leftoverCount s v a sh : ℝ) ≤
        2 * (M : ℝ) ^ (-(α - s.betaBefore v.next)) * N := by
      cases node
      cases hv
      exact leftoverCount_density c.setup s a v _ hPop hR
    exact ⟨hgroups, splitShape_historyRows sh (a v.round) _ (s.B_pos M v.round),
      fun _ => splitShape_historyRows sh (a v.round) _ (s.B_pos M v.round), hLeft⟩
  · refine ⟨tableCount_density c.setup s node.state hPop hR, ?_⟩
    have hk : ((k - ν.val : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k ν.val
    have hh : 2 * ((k - ν.val : ℕ) : ℝ) ≤ 2 * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hk (by norm_num)
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  · have hnpos : 0 < node.state.cellCount := descentForest_cells_pos
      c.rootAddresses c.invocationRule weights c.setup.rounds_pos c.setup.rows_pos hA X hn
    have hb : (0 : ℝ) < B := by exact_mod_cast s.B_pos M ν
    have hpc : B ≤ node.state.cellCount := cells_pos_width_le sh hnpos
    have hpc' : (B : ℝ) ≤ (node.state.cellCount : ℝ) := by exact_mod_cast hpc
    have hOne : (1 : ℝ) ≤ N / (B : ℝ) :=
      (le_div_iff₀ hb).mpr (by simpa only [one_mul] using hpc')
    have hDiv : N / (B : ℝ) = (sh.rowBucketCount : ℝ) := by
      change ((B * sh.rowBucketCount : ℕ) : ℝ) / B = _
      rw [Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ hb.ne']
    change (2 : ℝ) + ↑(if ν = lastRound c.setup.rounds_pos then sh.rowBucketCount else 0 : ℕ) ≤
      3 * N / (B : ℝ)
    rw [mul_div_assoc]
    split
    · rw [← hDiv]
      linarith only [hOne]
    · rw [Nat.cast_zero]
      linarith only [hOne]

end Obfuscation

end
