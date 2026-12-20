module

public import Obfuscation.Lib.FE1.SelectiveNativeCharges
public import Obfuscation.Defs.FE1.SelectorOrderHybrid
import Obfuscation.Lib.FE1.HybridAverages
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `Game.advantage_eq_nnDist`,
`Game.advantage_triangle`, `PMF.dist_map_le`, `PMF.tsum_toReal`, and
`PMF.tsum_toReal_mul_mono_support`, and Mathlib's finite-sum laws.

Checks the selector repair charge and the telescoping across the rows and
nodes of a selection block in lem:fe-selective.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Crypto Cslib.Probability
open scoped Cslib.Probability.PMF NNReal

theorem testAdvantage_le_of_dist {n : ℕ} (D : def_circuit n 1) {X Y : BitLaw n} {ε : ℝ≥0}
    (h : dist X Y ≤ (ε : ℝ)) : def_adv D X Y ≤ ε := by
  apply NNReal.coe_le_coe.mp
  rw [def_adv, Game.advantage_eq_nnDist, coe_nnDist]
  exact (PMF.dist_map_le X Y _).trans h

theorem testAdvantage_chain_le {n : ℕ} (D : def_circuit n 1) (laws : ℕ → BitLaw n)
    (budget : ℕ → ℝ≥0) (length : ℕ)
    (steps : ∀ j < length, def_adv D (laws j) (laws (j + 1)) ≤ budget j) :
    def_adv D (laws 0) (laws length) ≤ ∑ j ∈ Finset.range length, budget j := by
  induction length with
  | zero => simp [def_adv]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    exact (Game.advantage_triangle _ (testGame D (laws j)) _).trans
      (add_le_add (ih fun i hi => steps i (Nat.lt_succ_of_lt hi)) (steps j (Nat.lt_succ_self _)))

def SelectionInstructions.rowComparisonCount (node : SelectionInstructions)
    (F : def_pairing) (κ : ℕ) : ℕ :=
  selectorComparisonCount (SelectorPayloadLength F κ) node.grids node.digitBase

private theorem repairCharge_numerator_le (node : SelectionInstructions) (F : def_pairing) (κ : ℕ) :
    SelectorPayloadLength F κ * (2 * node.grids + node.matchings) * node.digitBase ≤
      node.nativeFieldDrawCount F κ := by
  let L := SelectorPayloadLength F κ
  let G := node.grids
  let M := node.matchings
  let D := node.digitBase
  calc
    L * (2 * G + M) * D ≤ L * (4 * G + 2 * M) * D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = L * D * (4 * G + 2 * M) := by ac_rfl
    _ ≤ node.nativeFieldDrawCount F κ := Nat.le_add_left _ _

theorem Configuration.selectorRepairCharge_le (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I) (node : SelectionInstructions) :
    groupAverage C.pairing (C.groupIndex I) (fun d =>
      (selectorRepairCharge (SelectorPayloadLength C.pairing (C.groupIndex I)) node.grids node.matchings
        node.digitBase (C.pairing.order (C.groupIndex I) d) : ℝ)) ≤
      (node.nativeFieldDrawCount C.pairing (C.groupIndex I) : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  let F := C.pairing
  let κ := C.groupIndex I
  let law := F.setup κ
  let numerator := (SelectorPayloadLength F κ * (2 * node.grids + node.matchings) * node.digitBase : ℕ)
  let charge (d : F.Desc κ) := (numerator : ℝ) * (1 / (F.order κ d : ℝ))
  let cap := (node.nativeFieldDrawCount F κ : ℝ)
  let δ := (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ)
  have nonnegative : 0 ≤ (numerator : ℝ) := Nat.cast_nonneg _
  have orderGe d : (2 : ℝ) ≤ F.order κ d := by
    exact_mod_cast (F.orderFloor_ge_two κ).trans (F.orderFloor_le κ d)
  have num_le : (numerator : ℝ) ≤ cap := by
    unfold numerator cap
    exact_mod_cast repairCharge_numerator_le node F κ
  have charge_eq (d : F.Desc κ) :
      (selectorRepairCharge (SelectorPayloadLength F κ) node.grids node.matchings
        node.digitBase (F.order κ d) : ℝ) = charge d := by
    rw [selectorRepairCharge, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    exact (mul_one_div _ _).symm
  change (∑' d, (law d).toReal *
    (selectorRepairCharge (SelectorPayloadLength F κ) node.grids node.matchings
      node.digitBase (F.order κ d) : ℝ)) ≤ cap * δ
  simp only [charge_eq]
  calc
    _ ≤ ∑' d, (law d).toReal * (cap * δ) := by
      apply PMF.tsum_toReal_mul_mono_support law
      · apply summable_pmf_score law charge
        · intro d
          exact mul_nonneg nonnegative (one_div_nonneg.mpr (by linarith [orderGe d]))
        · intro d
          exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith [orderGe d])).mpr
            (by linarith [orderGe d])) nonnegative).trans_eq (mul_one _)
      · exact (PMF.summable_toReal law).mul_right (cap * δ)
      · intro d hd
        have hprime := C.one_div_order_sub_one_le_fieldErrorUnit I valid shape hd
        have hpos : 0 < (F.order κ d : ℝ) - 1 := by linarith [orderGe d]
        have hi := one_div_le_one_div_of_le hpos (show (F.order κ d : ℝ) - 1 ≤ F.order κ d by linarith)
        have hδ₀ : 0 ≤ δ := NNReal.coe_nonneg _
        have hinv : 1 / (F.order κ d : ℝ) ≤ δ := hi.trans (hprime.trans (by linarith))
        exact mul_le_mul num_le hinv (one_div_nonneg.mpr (by linarith [orderGe d])) (Nat.cast_nonneg _)
    _ = _ := by rw [tsum_mul_right, PMF.tsum_toReal, one_mul]

private theorem selectorNodeAdv_le {n : ℕ} (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I) (D : def_circuit n 1)
    (node : SelectionInstructions) (view : SelectorOrderPhase → BitLaw n) (rowError : ℝ≥0)
    (links : SelectorOrderLinks C.pairing (C.groupIndex I) node view)
    (rowBound : ∀ j < node.rowComparisonCount C.pairing (C.groupIndex I),
      def_adv D (view (.rows j)) (view (.rows (j + 1))) ≤ rowError) :
    def_adv D (view .repaired) (view .placed) ≤
      (node.rowComparisonCount C.pairing (C.groupIndex I) : ℝ≥0) * rowError +
      (node.nativeFieldDrawCount C.pairing (C.groupIndex I) : ℝ≥0) *
        SecurityCounts.fieldErrorUnit (C.groupW I) := by
  have hrepair : def_adv D (view .repaired) (view (.rows 0)) ≤
      (node.nativeFieldDrawCount C.pairing (C.groupIndex I) : ℝ≥0) *
        SecurityCounts.fieldErrorUnit (C.groupW I) := by
    apply testAdvantage_le_of_dist D
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
      links.repair.trans (C.selectorRepairCharge_le I valid shape node)
  have hrows := testAdvantage_chain_le D (fun j => view (.rows j)) (fun _ => rowError) _ rowBound
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hrows
  rw [← links.placed]
  exact (Game.advantage_triangle _ (testGame D (view (.rows 0))) _).trans
    ((add_le_add hrepair hrows).trans_eq (add_comm _ _))

/-- Cross the selector block once each row comparison has its reduction bound. -/
theorem selectorOrderBlockAdv_le {n : ℕ} (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I) (D : def_circuit n 1)
    (nodes : List SelectionInstructions) (view : ℕ → SelectorOrderPhase → BitLaw n) (rowError : ℝ≥0)
    (links : ∀ i : Fin nodes.length,
      SelectorOrderLinks C.pairing (C.groupIndex I) (nodes.get i) (view i.val) ∧
      view i.val .placed = view (i.val + 1) .repaired)
    (rowBound : ∀ (i : Fin nodes.length) (j : ℕ),
      j < (nodes.get i).rowComparisonCount C.pairing (C.groupIndex I) →
      def_adv D (view i.val (.rows j)) (view i.val (.rows (j + 1))) ≤ rowError) :
    def_adv D (view 0 .repaired) (view nodes.length .repaired) ≤
      ((nodes.map (fun node => node.rowComparisonCount C.pairing (C.groupIndex I))).sum : ℝ≥0) * rowError +
      ((nodes.map (fun node => node.nativeFieldDrawCount C.pairing (C.groupIndex I))).sum : ℝ≥0) *
        SecurityCounts.fieldErrorUnit (C.groupW I) := by
  let comparisons (node : SelectionInstructions) := node.rowComparisonCount C.pairing (C.groupIndex I)
  let draws (node : SelectionInstructions) := node.nativeFieldDrawCount C.pairing (C.groupIndex I)
  let δ := SecurityCounts.fieldErrorUnit (C.groupW I)
  let budget (j : ℕ) := if hj : j < nodes.length then
    (comparisons (nodes.get ⟨j, hj⟩) : ℝ≥0) * rowError + (draws (nodes.get ⟨j, hj⟩) : ℝ≥0) * δ else 0
  have h := testAdvantage_chain_le D (fun j => view j .repaired) budget nodes.length (fun j hj => by
    simp only [budget, dite_eq_left hj]
    rw [← (links ⟨j, hj⟩).2]
    exact selectorNodeAdv_le C I valid shape D _ (view j) rowError (links ⟨j, hj⟩).1
      (rowBound ⟨j, hj⟩))
  refine h.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (f := budget)]
  simp only [budget, Fin.isLt, dite_true, Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [← List.sum_ofFn, ← List.sum_ofFn]
  simp only [List.get_eq_getElem, Nat.cast_list_sum, List.ofFn_getElem_eq_map nodes comparisons,
    List.ofFn_getElem_eq_map nodes draws, List.map_map, Function.comp_def, comparisons, draws, δ]

end Obfuscation.FE1

end
