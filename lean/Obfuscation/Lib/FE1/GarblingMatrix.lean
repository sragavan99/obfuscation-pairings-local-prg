module

public import Obfuscation.Statements.lem_exp_garbling_hybrid
public import Obfuscation.Defs.FE1.ModPDraw
import Obfuscation.Proofs.lem_modp_draw
import Obfuscation.Lib.FE1.HybridAverages
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
Outside Lean: `CslibFrontier.Foundations.Data.BitString.BitVec`
(`Cslib.BitString.toNat_equivBitVec_eq_equivFin`), `CslibFrontier.Probability.PMF.Uniform`
(`uniformOfFintype_map_equiv`), `CslibFrontier.Probability.StatisticalDistance.Product`
(`dist_pi_le_sum`), `CslibFrontier.Probability.StatisticalDistance` (`dist_bind_le`),
and Mathlib's `PMF.map_comp`, `PMF.bind_map`, `Finset.sum_le_sum`, and module arithmetic.

Checks the initial bounded-matrix change in lem:exp-garbling-hybrid.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Cslib.Probability.PMF ExpGarbling Routing
open scoped Cslib.Probability.PMF

/-- A uniform constant bound survives taking a mixture over an arbitrary description law. -/
theorem bind_dist_le_const {α β : Type*} [Fintype β] (p : PMF α) (f g : α → PMF β)
    (δ : ℝ) (h : ∀ a ∈ p.support, dist (f a) (g a) ≤ δ) :
    dist (p.bind f) (p.bind g) ≤ δ := by
  have summable := (Cslib.Probability.PMF.summable_toReal p).mul_right δ
  refine (bind_dist_le_average p f g (fun _ => δ) summable h).trans_eq ?_
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a),
    PMF.tsum_coe, ENNReal.toReal_one, one_mul]

private theorem uniform_product_bound {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (p : PMF α) (δ : ℝ) (h : dist p (uniformOfFintype α) ≤ δ) :
    dist (pi fun _ : ι => p) (uniformOfFintype (ι → α)) ≤ (Fintype.card ι : ℝ) * δ := by
  rw [← pi_uniformOfFintype]
  exact (dist_pi_le_sum _ _).trans ((Finset.sum_le_sum (fun _ _ => h)).trans_eq (by simp))

/-- Independent bounded draws in a finite product add their individual statistical charges. -/
theorem modPProduct_dist {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [NeZero p]
    (ellP : ℕ) (δ : ℝ) (h : dist (modPDrawLaw ellP p) (uniformOfFintype (ZMod p)) ≤ δ) :
    dist (pi fun _ : ι => modPDrawLaw ellP p) (uniformOfFintype (ι → ZMod p)) ≤
      (Fintype.card ι : ℝ) * δ := uniform_product_bound _ _ h

private def matrixWordEquiv (ellP : ℕ) :
    def_bits (NB ellP) ≃ (Fin 2 → Fin (wB ellP) → def_bits ellP) where
  toFun raw i j k := raw (rawBBitIndex i j k)
  invFun words k :=
    let parts := finProdFinEquiv.symm k
    let cell := finProdFinEquiv.symm parts.1
    words cell.1 cell.2 parts.2
  left_inv raw := by
    funext k
    simp only [rawBBitIndex, finProdFinEquiv.apply_symm_apply]
  right_inv words := by
    funext i j k
    simp only [rawBBitIndex, finProdFinEquiv.symm_apply_apply]

private theorem matrixB_draw (ellP p : ℕ) [NeZero p] :
    (uniformBits (NB ellP)).map (fun raw i j => (matrixB raw i j : ZMod p)) =
      pi (fun _i : Fin 2 => pi fun _j : Fin (wB ellP) => modPDrawLaw ellP p) := by
  have readout : (fun raw i j => (matrixB raw i j : ZMod p)) =
      (fun (words : Fin 2 → Fin (wB ellP) → def_bits ellP) i j => modPDraw (words i j)) ∘
      matrixWordEquiv ellP := by
    funext raw i j
    simp only [matrixB, wordValue, wordVector, Cslib.BitString.toNat_equivBitVec_eq_equivFin]
    rfl
  rw [readout, ← PMF.map_comp]
  change ((uniformOfFintype (def_bits (NB ellP))).map (matrixWordEquiv ellP)).map _ = _
  rw [uniformOfFintype_map_equiv, ← pi_uniformOfFintype, ← pi_map
    (fun _ : Fin 2 => uniformOfFintype (Fin (wB ellP) → def_bits ellP))
    (fun (_ : Fin 2) words (j : Fin (wB ellP)) => (modPDraw (words j) : ZMod p))]
  congr 1
  funext i
  rw [← pi_uniformOfFintype, ← pi_map]
  rfl

private theorem garblingScalar_raw {F : def_pairing} {κ q n o ellP : ℕ} {d : F.Desc κ}
    (layout : Layout q n o) (x : def_bits n) (coins : WireCoins q ellP)
    (raw : def_bits (NB ellP)) (fresh : Sharing.OpeningIndex q ellP → F.Scalar κ d)
    (index : Sharing.OpeningIndex q ellP) :
    hybridScalar layout x coins (sentB F κ d raw) [] none fresh index =
      OpenPower.maskPower F .two κ d (scalarExponent layout coins x raw (gridSite index.1.1 index.1.2) index.2) := by
  have pad_eq (lab : Label ellP) (column : Fin (wB ellP)) :
      sourceTwoPad (sentB F κ d raw) lab column =
        bracketElement F .two κ d (pad lab (matrixB raw) column : F.Scalar κ d) := by
    simp only [sourceTwoPad, sentB, def_bracket, bracketElement, pad, Nat.cast_sum, Nat.cast_mul,
      Finset.sum_smul, mul_smul]
  cases band : scalarBand index.2 with
  | source j => simp [hybridScalar, OpenPower.maskPower, scalarExponent, scalarExponentAt, band]
  | mask =>
    simp only [hybridScalar, OpenPower.maskPower, scalarExponent, scalarExponentAt, band]
    split <;> simp_all [bracketElement]
  | gate row j =>
    simp only [hybridScalar, OpenPower.maskPower, scalarExponent, scalarExponentAt, band]
    split
    · rename_i gate hgate
      by_cases hrow : row.val < 2 ^ gate.arity
      · simp [hgate, hrow, usesProcessedInactive, garblingPadAt, pad_eq, gateRowExponent,
          bracketElement, Nat.cast_add, Nat.cast_sum, add_smul, Finset.sum_smul]
      · simp [hgate, hrow, bracketElement]
    · simp [bracketElement]

/-- The honest readout is the zero-prefix readout with the original bounded matrix. -/
theorem garblingHonestLaw_matrix (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (x : def_bits n) :
    garblingHonestLaw F κ ellP layout x =
      (F.setup κ).bind (fun d =>
        ((uniformBits (NB ellP)).map (fun raw i j => (matrixB raw i j : F.Scalar κ d))).bind
          fun matrix => (garblingLayerLaw layout x (def_bracket F .two κ d matrix) [] none).map
            (fun powers => ⟨d, powers⟩)) := by
  simp only [garblingHonestLaw, PMF.bind_map, Function.comp_def]
  refine congrArg ((F.setup κ).bind) (funext fun d => ?_)
  refine congrArg ((uniformBits (NB ellP)).bind) (funext fun raw => ?_)
  unfold garblingLayerLaw
  rw [PMF.map_bind]
  conv_lhs => rw [← PMF.bind_pure_comp]
  refine congrArg ((garblingWordLaw q (wireCoinWidth ellP)).bind) (funext fun coins => ?_)
  rw [PMF.map_comp]
  unfold Function.comp
  refine (PMF.map_const (uniformOfFintype (Sharing.OpeningIndex q ellP → F.Scalar κ d)) _).symm.trans ?_
  refine congrArg (fun f => (uniformOfFintype (Sharing.OpeningIndex q ellP → F.Scalar κ d)).map f)
    (funext fun fresh => ?_)
  exact congrArg (fun scalar => (⟨d, ⟨scalar, sentB F κ d raw⟩⟩ : GarblingView F κ q ellP))
      (funext fun i => (garblingScalar_raw layout x coins raw fresh i).symm)

/-- Replacing the bounded entries of the published matrix costs two draws per column. -/
theorem garbling_matrixChange_le {F : def_pairing} (P : Theorem.PairingImplementation F)
    (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance) (jP : ℕ)
    (valid : P.Valid) (instanceValid : I.Valid B c C) (hj : 6 ≤ jP)
    {q n o m : ℕ} (layout : Layout q n o) (x : def_bits n)
    (readout : GarblingView F (I.groupParameter B c C P jP) q (I.drawBits B c C P jP) → BitLaw m) :
    let κ := I.groupParameter B c C P jP
    let ellP := I.drawBits B c C P jP
    let δ : ℝ := 1 / (2 : ℝ) ^ (2 * (I.groupW B c C) ^ 4)
    dist ((garblingHonestLaw F κ ellP layout x).bind readout)
      ((garblingPrefixLaw F κ ellP layout x 0).bind readout) ≤ (2 * wB ellP : ℕ) * δ := by
  dsimp only
  rw [garblingHonestLaw_matrix]
  unfold garblingPrefixLaw
  simp only [List.take_zero, PMF.bind_bind]
  refine bind_dist_le_const _ _ _ _ (fun d hd => ?_)
  refine (dist_bind_le _ _ _).trans ?_
  let κ := I.groupParameter B c C P jP
  let ellP := I.drawBits B c C P jP
  let δ : ℝ := 1 / (2 : ℝ) ^ (2 * (I.groupW B c C) ^ 4)
  let p := F.order κ d
  let : NeZero p := ⟨ne_of_gt ((Nat.zero_lt_two.trans_le (F.orderFloor_ge_two κ)).trans_le
    (F.orderFloor_le κ d))⟩
  change dist ((uniformBits (NB ellP)).map (fun raw i j => (matrixB raw i j : ZMod p)))
      (uniformOfFintype (Matrix (Fin 2) (Fin (wB ellP)) (ZMod p))) ≤ _
  rw [matrixB_draw]
  have draw : dist (modPDrawLaw ellP p) (uniformOfFintype (ZMod p)) ≤ δ :=
    (lem_modp_draw P B c C I jP valid instanceValid hj d hd).1.trans
      (lem_modp_draw P B c C I jP valid instanceValid hj d hd).2
  have row : dist (pi fun _ : Fin (wB ellP) => modPDrawLaw ellP p)
      (uniformOfFintype (Fin (wB ellP) → ZMod p)) ≤ (wB ellP : ℝ) * δ := by
    simpa only [Fintype.card_fin] using modPProduct_dist (ι := Fin (wB ellP)) ellP δ draw
  have matrix := uniform_product_bound (ι := Fin 2) _ _ row
  rw [Fintype.card_fin] at matrix
  change _ ≤ (2 * wB ellP : ℕ) * δ
  rw [Nat.cast_mul, mul_assoc]
  exact matrix

end Obfuscation.FE1

end
