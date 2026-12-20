module

public import Obfuscation.Defs.FE1.SelectorHybrid
import Obfuscation.Lib.FE1.HybridAverages
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Uniform`
(`uniformOfFintype_pi_map_eval`, `toOuterMeasure_uniformOfFintype_toReal`), its
`Union` module (`toOuterMeasure_toReal_le_card_mul`), the `CloseTo` bind rules,
and Mathlib's `Matrix.card_GL_field` and outer-measure union bound.
Checks the selector's conditional and averaged statistical repair charges.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Probability
open scoped ENNReal NNReal Cslib.Probability.PMF

private theorem selector_singular_matrix_probability (K : Type) [Field K] [Fintype K] :
    ((PMF.uniformOfFintype (Matrix (Fin 2) (Fin 2) K)).toOuterMeasure
      {mat | mat.det = 0}).toReal ≤ 2 / (Fintype.card K : ℝ) := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hmat : Fintype.card (Matrix (Fin 2) (Fin 2) K) = q ^ 4 := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_matrix]
    simp [q, Nat.card_eq_fintype_card]
  let invertibleEquiv : {mat : Matrix (Fin 2) (Fin 2) K // mat.det ≠ 0} ≃ GL (Fin 2) K :=
    { toFun := fun mat => Matrix.GeneralLinearGroup.mkOfDetNeZero mat.val mat.property
      invFun := fun mat => ⟨mat.val, (Matrix.isUnit_det_of_invertible mat.val).ne_zero⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Units.ext rfl }
  have hg : Nat.card {mat : Matrix (Fin 2) (Fin 2) K // mat.det ≠ 0} =
      (q ^ 2 - 1) * (q ^ 2 - q) := by
    rw [Nat.card_congr invertibleEquiv, Matrix.card_GL_field, Fin.prod_univ_two]
    simp [q]
  let bad := (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) K)).filter (fun m => m.det = 0)
  have hcount : bad.card + (q ^ 2 - 1) * (q ^ 2 - q) = q ^ 4 := by
    rw [← hmat, ← hg, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not (fun m : Matrix (Fin 2) (Fin 2) K => m.det = 0)
  have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : q ≤ q ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left q (by omega)
  have hcountR := congrArg (fun n : ℕ => (n : ℝ)) hcount
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hcountR
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hformula : (bad.card : ℝ) = (q : ℝ) ^ 3 + (q : ℝ) ^ 2 - q := by nlinarith only [hcountR]
  have hqnonneg : (0 : ℝ) ≤ q := by positivity
  have hbad : (bad.card : ℝ) ≤ 2 * (q : ℝ) ^ 3 :=
    calc
      _ = (q : ℝ) ^ 3 + (q : ℝ) ^ 2 - q := hformula
      _ ≤ 2 * (q : ℝ) ^ 3 := by
        nlinarith only [hqnonneg, mul_nonneg (sq_nonneg (q : ℝ)) (sub_nonneg.mpr hqR)]
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  change (bad.card : ℝ) / Fintype.card (Matrix (Fin 2) (Fin 2) K) ≤ 2 / (q : ℝ)
  rw [hmat, Nat.cast_pow]
  refine (div_le_div_of_nonneg_right hbad (by positivity)).trans_eq ?_
  field_simp

private theorem selector_zero_column_probability (K : Type) [Field K] [Fintype K] :
    ((PMF.uniformOfFintype (Fin 2 → K)).toOuterMeasure {col | col = 0}).toReal ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  rw [show {col : Fin 2 → K | col = 0} = ({0} : Set (Fin 2 → K)) by rfl,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private theorem uniform_three_coordinates {α β γ K : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype K] [Nonempty K]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (i : α) (j : β) (k : γ) :
    (PMF.uniformOfFintype (α → β → γ → K)).map (fun f => f i j k) = PMF.uniformOfFintype K := by
  classical
  calc
    _ = (((PMF.uniformOfFintype (α → β → γ → K)).map (fun f => f i)).map (fun f => f j)).map
        (fun f => f k) := by simp only [PMF.map_comp, Function.comp_def]
    _ = _ := by rw [PMF.uniformOfFintype_pi_map_eval, PMF.uniformOfFintype_pi_map_eval,
        PMF.uniformOfFintype_pi_map_eval]

/-- The raw products, with the same shifts and written payload as in the repaired law. -/
def selectorRawPowersOnTape {F : def_pairing} {κ r : ℕ} {G C A : Type}
    (next : F.Desc κ) (data : SelectorData F κ r G C A)
    (tape : SelectorCoins F κ data.old next r G C) : SelectorPowers F κ next r G C :=
  fun pair guess bit entry =>
    let product := (tape.rawMatrix bit pair.1 guess.1).mulVec (tape.rawColumn bit pair.2 guess.2) entry
    let delta := selectorDifference tape pair (data.sum pair).val guess
    let payload := selectorPayload tape (data.base pair) data.row pair guess bit
    bracketElement F .two κ next (product * delta + if entry = 0 then selectorBitValue payload else 0)

theorem selectorRowsPowers_zero {F : def_pairing} {κ r : ℕ} {G C A : Type} [Fintype G] [Fintype C]
    (next : F.Desc κ) (data : SelectorData F κ r G C A) :
    selectorRowsPowers next data 0 =
      (selectorConditionalCoins next data).map (selectorRawPowersOnTape next data) := by
  classical
  unfold selectorRowsPowers selectorRawPowersOnTape
  simp only [Nat.not_lt_zero, ite_false, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]

private theorem closeTo_maps_of_agree {α β : Type*} (p : PMF α) (f g : α → β) (bad : Set α)
    (agree : ∀ a ∉ bad, f a = g a) :
    CloseTo (p.map f) (p.map g) (p.toOuterMeasure bad) := by
  intro event
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine (p.toOuterMeasure.mono (s₂ := g ⁻¹' event ∪ bad) ?_).trans (MeasureTheory.measure_union_le (μ := p.toOuterMeasure) _ _)
  intro a ha
  by_cases h : a ∈ bad
  · exact Or.inr h
  · exact Or.inl (show g a ∈ event from agree a h ▸ ha)

variable {F : def_pairing} {κ r n : ℕ} {G C A : Type} [Fintype G] [Fintype C]

private theorem selectorRepair_closeTo (next : F.Desc κ) (data : SelectorData F κ r G C A) :
    CloseTo (selectorRepairedPowers next data) (selectorRowsPowers next data 0)
      (selectorRepairCharge (SelectorPayloadLength F κ) (Fintype.card G) (Fintype.card C)
        (digitBase r) (F.order κ next)) := by
  classical
  let : Fact (F.order κ next).Prime := ⟨F.family.G₀.prime_order (F.publicDesc κ next)⟩
  let K := F.Scalar κ next
  let Tape := SelectorCoins F κ data.old next r G C
  let Mat := SelectorPayloadBit F κ × G × SelectorDigit r
  let Col := SelectorPayloadBit F κ × C × SelectorDigit r
  let μ := selectorConditionalCoins next data
  let matrixEvent : Mat → Set Tape := fun i => {tape | (tape.rawMatrix i.1 i.2.1 i.2.2).det = 0}
  let columnEvent : Col → Set Tape := fun i => {tape | tape.rawColumn i.1 i.2.1 i.2.2 = 0}
  let badM : Set Tape := ⋃ i, matrixEvent i
  let badC : Set Tape := ⋃ i, columnEvent i
  have matrixMarginal (i : Mat) :
      μ.map (fun tape => tape.rawMatrix i.1 i.2.1 i.2.2) = PMF.uniformOfFintype _ := by
    unfold μ selectorConditionalCoins
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    simpa only [← PMF.bind_pure_comp, PMF.bind_const, Function.comp_def] using
      uniform_three_coordinates (K := Matrix (Fin 2) (Fin 2) K) i.1 i.2.1 i.2.2
  have columnMarginal (i : Col) :
      μ.map (fun tape => tape.rawColumn i.1 i.2.1 i.2.2) = PMF.uniformOfFintype _ := by
    unfold μ selectorConditionalCoins
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, uniform_three_coordinates,
      PMF.bind_const]
  have pM : (μ.toOuterMeasure badM).toReal ≤ (Fintype.card Mat : ℝ) * (2 / F.order κ next) := by
    rw [← Finset.card_univ]
    refine PMF.toOuterMeasure_toReal_le_card_mul μ Finset.univ matrixEvent ?_ ?_
    · intro tape ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i, Finset.mem_univ _, hi⟩
    · intro i _
      change (μ.toOuterMeasure ((fun tape => SelectorCoins.rawMatrix tape i.1 i.2.1 i.2.2) ⁻¹'
        {mat | mat.det = 0})).toReal ≤ _
      rw [← PMF.toOuterMeasure_map_apply, matrixMarginal]
      simpa only [K, ZMod.card] using selector_singular_matrix_probability K
  have pC : (μ.toOuterMeasure badC).toReal ≤ (Fintype.card Col : ℝ) * (1 / F.order κ next) := by
    rw [← Finset.card_univ]
    refine PMF.toOuterMeasure_toReal_le_card_mul μ Finset.univ columnEvent ?_ ?_
    · intro tape ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i, Finset.mem_univ _, hi⟩
    · intro i _
      change (μ.toOuterMeasure ((fun tape => SelectorCoins.rawColumn tape i.1 i.2.1 i.2.2) ⁻¹'
        {col | col = 0})).toReal ≤ _
      rw [← PMF.toOuterMeasure_map_apply, columnMarginal]
      simpa only [K, ZMod.card] using selector_zero_column_probability K
  let charge := selectorRepairCharge (SelectorPayloadLength F κ) (Fintype.card G) (Fintype.card C)
    (digitBase r) (F.order κ next)
  rw [selectorRowsPowers_zero]
  refine (closeTo_maps_of_agree μ (selectorPowersOnTape next data) (selectorRawPowersOnTape next data)
    (badM ∪ badC) ?_).mono ?_
  · intro tape hgood
    funext pair guess bit entry
    have hm : (tape.rawMatrix bit pair.1 guess.1).det ≠ 0 := fun h =>
      hgood (Or.inl (Set.mem_iUnion.mpr ⟨(bit, pair.1, guess.1), h⟩))
    have hc : tape.rawColumn bit pair.2 guess.2 ≠ 0 := fun h =>
      hgood (Or.inr (Set.mem_iUnion.mpr ⟨(bit, pair.2, guess.2), h⟩))
    simp only [selectorPowersOnTape, selectorOutput, selectorMaskedOutput, SelectorCoins.matrix,
      SelectorCoins.column, repairSelectorMatrix, repairSelectorColumn, ite_eq_right hm,
      ite_eq_right hc, selectorRawPowersOnTape]
  · change μ.toOuterMeasure (badM ∪ badC) ≤ (charge : ℝ≥0∞)
    have hu : (μ.toOuterMeasure (badM ∪ badC)).toReal ≤
        (μ.toOuterMeasure badM).toReal + (μ.toOuterMeasure badC).toReal := by
      rw [← ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩) (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) _ _)
    have hsum : (μ.toOuterMeasure (badM ∪ badC)).toReal ≤ (charge : ℝ) :=
      hu.trans ((add_le_add pM pC).trans_eq (by
        simp only [charge, selectorRepairCharge, NNReal.coe_div, NNReal.coe_natCast,
          Mat, Col, SelectorPayloadBit, SelectorDigit, Fintype.card_prod, Fintype.card_fin]
        push_cast
        ring))
    simpa only [ENNReal.ofReal_coe_nnreal] using
      (ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top μ _) charge.coe_nonneg).mpr hsum

theorem selectorRepair_conditional (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A) (next : F.Desc κ) :
    dist (selectorGivenGroup aux run selectorRepairedPowers next)
        (selectorGivenGroup aux run (fun d data => selectorRowsPowers d data 0) next) ≤
      (selectorRepairCharge (SelectorPayloadLength F κ) (Fintype.card G) (Fintype.card C)
        (digitBase r) (F.order κ next) : ℝ) := by
  apply closeTo_coe_iff_dist_le.mp
  exact CloseTo.bind_right (aux next) fun data _ => (selectorRepair_closeTo next data).bind_left (run next data)

theorem selectorRepair_average (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A) :
    dist (selectorRepairedView aux run) (selectorRowsView aux run 0) ≤ groupAverage F κ
      (fun d => (selectorRepairCharge (SelectorPayloadLength F κ) (Fintype.card G) (Fintype.card C)
        (digitBase r) (F.order κ d) : ℝ)) := by
  apply bind_dist_le_average
  · apply summable_pmf_score
    · intro d
      exact NNReal.coe_nonneg _
    · intro d
      unfold selectorRepairCharge
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      exact div_le_self (by positivity)
        (by
          have hp : 1 ≤ F.order κ d := (by decide : 1 ≤ (2 : ℕ)).trans
            ((F.orderFloor_ge_two κ).trans (F.orderFloor_le κ d))
          exact_mod_cast hp)
  · exact fun d _ => selectorRepair_conditional aux run d

end Obfuscation.FE1

end
