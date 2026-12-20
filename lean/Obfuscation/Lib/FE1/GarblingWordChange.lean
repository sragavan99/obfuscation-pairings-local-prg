module

public import Obfuscation.Lib.FE1.GarblingInactive
public import Obfuscation.Lib.FE1.GarblingMatrix
public import Obfuscation.Defs.QuadHybrid
import Obfuscation.Proofs.lem_modp_draw
import Obfuscation.Lib.TrackC.QuadHybridLaws
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance

/-!
Outside Lean: `CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_map_equiv`),
`CslibFrontier.Probability.Product` (`pi_map`, `pi_uniformOfFintype`),
`CslibFrontier.Probability.StatisticalDistance` (`dist_bind_le`),
`CslibFrontier.Foundations.Data.BitString.BitVec` (`toNat_equivBitVec_eq_equivFin`),
and Mathlib's `Matrix.vecMul_apply_eq_sum`, `Finset.sum_smul`, `mul_smul` and PMF bind and map laws.

Checks the statistical replacement of the two raw inactive words at each wire
in lem:exp-garbling-hybrid.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Cslib.Probability.PMF ExpGarbling Routing
open scoped BigOperators Cslib.Probability.PMF

/-- The group pad contributed by a pair of scalar coefficients. -/
def coefficientPad {F : def_pairing} {κ ellP : ℕ} {d : F.Desc κ}
    (matrix : MatrixPower F κ d ellP) (v : Fin 2 → F.Scalar κ d) (j : Fin (wB ellP)) :
    F.Carrier .two κ d := ∑ i, v i • matrix i j

private theorem garblingPadAt_insert {F : def_pairing} {κ q ellP : ℕ} {d : F.Desc κ}
    (matrix : MatrixPower F κ d ellP) (coins : WireCoins q ellP) (values : Position q → Bool)
    (live w : Position q) (bit : Bool) (column : Fin (wB ellP)) :
    garblingPadAt matrix coins values none w bit column =
      garblingPadAt matrix coins values (some (live, sourceTwoPad matrix (label coins live (!values live))))
        w bit column := by
  simp only [garblingPadAt]
  split
  · rename_i h
    obtain ⟨rfl, h⟩ := h
    have hb : bit = !values w := by
      cases hVal : values w <;> cases bit <;> simp_all
    rw [hb]
  · rfl

private theorem hybridScalar_insert {F : def_pairing} {κ q n o ellP : ℕ} {d : F.Desc κ}
    (layout : Layout q n o) (x : def_bits n) (coins : WireCoins q ellP)
    (matrix : MatrixPower F κ d ellP) (processed : List (Position q)) (live : Position q)
    (fresh : Sharing.OpeningIndex q ellP → F.Scalar κ d) (index : Sharing.OpeningIndex q ellP) :
    hybridScalar layout x coins matrix processed none fresh index =
      hybridScalar layout x coins matrix processed
        (some (live, sourceTwoPad matrix (label coins live (!(layout.values x live))))) fresh index := by
  have pad (w : Position q) (bit : Bool) (column : Fin (wB ellP)) :=
    garblingPadAt_insert matrix coins (layout.values x) live w bit column
  simp only [hybridScalar, pad]

/-- Parameterize the current inactive vector by an independently drawn coefficient law. -/
def garblingCoefficientLaw (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length)
    (coefficients : (d : F.Desc κ) → PMF (Fin 2 → F.Scalar κ d)) : PMF (GarblingView F κ q ellP) :=
  (F.setup κ).bind fun d =>
    (uniformOfFintype (Matrix (Fin 2) (Fin (wB ellP)) (F.Scalar κ d))).bind fun matrix =>
      (coefficients d).bind fun coeff =>
        let powers := def_bracket F .two κ d matrix
        (garblingLayerLaw layout x powers ((orderedPositions q).take step.val)
          (some ((orderedPositions q).get step, coefficientPad powers coeff))).map (fun view => ⟨d, view⟩)

private theorem coefficientBitLaw {F : def_pairing} {κ ellP : ℕ} {d : F.Desc κ} :
    (uniformOfFintype (Fin 2 → def_bits ellP)).map
      (fun words i => (wordValue (words i) : F.Scalar κ d)) =
        pi (fun _ : Fin 2 => modPDrawLaw ellP (F.order κ d)) := by
  rw [← pi_uniformOfFintype]
  rw [← pi_map (fun _ : Fin 2 => uniformOfFintype (def_bits ellP))
    (fun _ word => (wordValue word : F.Scalar κ d))]
  congr 1
  funext i
  simp only [modPDrawLaw, wordValue, wordVector, Cslib.BitString.toNat_equivBitVec_eq_equivFin]
  rfl

/-- The current prefix can draw the inactive words separately with their original bounded law. -/
theorem garblingPrefixLaw_coefficients (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length) :
    garblingPrefixLaw F κ ellP layout x step.val = garblingCoefficientLaw F κ ellP layout x step
      (fun d => pi fun _ : Fin 2 => modPDrawLaw ellP (F.order κ d)) := by
  simp only [garblingPrefixLaw, garblingCoefficientLaw]
  refine congrArg ((F.setup κ).bind) (funext fun d => ?_)
  refine congrArg ((uniformOfFintype (Matrix (Fin 2) (Fin (wB ellP)) (F.Scalar κ d))).bind)
    (funext fun matrix => ?_)
  let powers := def_bracket F .two κ d matrix
  let live := (orderedPositions q).get step
  let run := fun (coins : WireCoins q ellP) (words : Fin 2 → def_bits ellP) =>
    (uniformOfFintype (Sharing.OpeningIndex q ellP → F.Scalar κ d)).map fun fresh =>
      (⟨d, ⟨hybridScalar layout x coins powers ((orderedPositions q).take step.val)
        (some (live, coefficientPad powers (fun i => wordValue (words i)))) fresh, powers⟩⟩ :
        GarblingView F κ q ellP)
  have ignores (a b : WireCoins q ellP) (h : AgreeOutsideInactive live (layout.values x live) a b)
      (words : Fin 2 → def_bits ellP) : run a words = run b words := by
    apply congrArg (fun f => (uniformOfFintype (Sharing.OpeningIndex q ellP → F.Scalar κ d)).map f)
    funext fresh
    apply congrArg (fun sc => (⟨d, ⟨sc, powers⟩⟩ : GarblingView F κ q ellP))
    exact funext (hybridScalar_inactive_congr layout x step powers _ fresh h)
  have before : (garblingLayerLaw layout x powers ((orderedPositions q).take step.val) none).map
      (fun view => (⟨d, view⟩ : GarblingView F κ q ellP)) =
      (garblingWordLaw q (wireCoinWidth ellP)).bind fun coins =>
        run coins (fun i k => coins live (inactiveTapeIndex (layout.values x live) i k)) := by
    rw [garblingLayerLaw, PMF.map_bind]
    refine congrArg ((garblingWordLaw q (wireCoinWidth ellP)).bind) (funext fun coins => ?_)
    rw [PMF.map_comp]
    refine congrArg (fun f => (uniformOfFintype (Sharing.OpeningIndex q ellP → F.Scalar κ d)).map f)
      (funext fun fresh => ?_)
    apply congrArg (fun sc => (⟨d, ⟨sc, powers⟩⟩ : GarblingView F κ q ellP))
    funext index
    have rawWord (i : Fin 2) : labelWord (label coins live (!(layout.values x live))) i =
        fun k => coins live (inactiveTapeIndex (layout.values x live) i k) :=
      funext (labelWord_label coins live _ i)
    let words := fun i k => coins live (inactiveTapeIndex (layout.values x live) i k)
    have asPad : sourceTwoPad powers (label coins live (!(layout.values x live))) =
        coefficientPad powers (fun i => wordValue (words i)) := by
      funext col
      simp only [sourceTwoPad, coefficientPad, rawWord, words]
    exact (hybridScalar_insert layout x coins powers ((orderedPositions q).take step.val) live fresh index).trans
      (by rw [asPad])
  change (garblingLayerLaw layout x powers ((orderedPositions q).take step.val) none).map _ = _
  rw [before, garblingWordLaw_redrawInactive live (layout.values x live) run ignores, PMF.bind_comm]
  rw [← coefficientBitLaw (F := F) (κ := κ) (d := d), PMF.bind_map]
  refine congrArg ((uniformOfFintype (Fin 2 → def_bits ellP)).bind) (funext fun words => ?_)
  simp only [Function.comp_def, garblingLayerLaw, PMF.map_bind, PMF.map_comp]
  rfl

/-- View the width challenge as its two-row base matrix and the single response row. -/
theorem garblingChallengeLaw_row (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length) (real : Bool) :
    garblingChallengeLaw F κ ellP layout x step real = (F.setup κ).bind (fun d =>
      (quadRowSample (F.Scalar κ d) (wB ellP) real).bind fun sample =>
        (garblingLayerLaw layout x (def_bracket F .two κ d sample.1) ((orderedPositions q).take step.val)
          (some ((orderedPositions q).get step, fun j => bracketElement F .two κ d (sample.2 j)))).map
          (fun view => ⟨d, view⟩)) := by
  unfold garblingChallengeLaw
  exact quadBind_mddhRows F κ (wB ellP) real (fun d matrix row =>
    (garblingLayerLaw layout x (def_bracket F .two κ d matrix) ((orderedPositions q).take step.val)
      (some ((orderedPositions q).get step, fun j => bracketElement F .two κ d (row j)))).map
      (fun view => (⟨d, view⟩ : GarblingView F κ q ellP)))

/-- A real response is a pair of uniform field coefficients acting on the base matrix. -/
theorem garblingChallengeLaw_coefficients (F : def_pairing) (κ ellP : ℕ) {q n o : ℕ}
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length) :
    garblingChallengeLaw F κ ellP layout x step true = garblingCoefficientLaw F κ ellP layout x step
      (fun d => uniformOfFintype (Fin 2 → F.Scalar κ d)) := by
  simp only [garblingChallengeLaw_row, garblingCoefficientLaw, quadRowSample, ↓reduceIte,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg ((F.setup κ).bind) (funext fun d => ?_)
  refine congrArg ((uniformOfFintype (Matrix (Fin 2) (Fin (wB ellP)) (F.Scalar κ d))).bind)
    (funext fun matrix => ?_)
  refine congrArg ((uniformOfFintype (Fin 2 → F.Scalar κ d)).bind) (funext fun v => ?_)
  have row (j : Fin (wB ellP)) : bracketElement F .two κ d ((Matrix.vecMul v matrix) j) =
        coefficientPad (def_bracket F .two κ d matrix) v j := by
    simp only [Matrix.vecMul_apply_eq_sum, coefficientPad, def_bracket, bracketElement, Finset.sum_smul, mul_smul]
  simp only [row]

/-- Changing the live inactive vector costs two bounded field draws after every common readout. -/
theorem garbling_wordChange_le {F : def_pairing} (P : Theorem.PairingImplementation F)
    (B : SPRG.Family) (c : ℚ) (C : Constants) (I : Instance) (jP : ℕ)
    (valid : P.Valid) (instanceValid : I.Valid B c C) (hj : 6 ≤ jP)
    {q n o m : ℕ} (layout : Layout q n o) (x : def_bits n)
    (step : Fin (orderedPositions q).length)
    (readout : GarblingView F (I.groupParameter B c C P jP) q (I.drawBits B c C P jP) → BitLaw m) :
    let κ := I.groupParameter B c C P jP
    let ellP := I.drawBits B c C P jP
    let δ : ℝ := 1 / (2 : ℝ) ^ (2 * (I.groupW B c C) ^ 4)
    dist ((garblingPrefixLaw F κ ellP layout x step.val).bind readout)
      ((garblingChallengeLaw F κ ellP layout x step true).bind readout) ≤ 2 * δ := by
  dsimp only
  rw [garblingPrefixLaw_coefficients F _ _ layout x step, garblingChallengeLaw_coefficients]
  simp only [garblingCoefficientLaw, PMF.bind_bind]
  refine bind_dist_le_const _ _ _ _ (fun d hd => ?_)
  refine bind_dist_le_const _ _ _ _ (fun matrix _ => ?_)
  refine (dist_bind_le _ _ _).trans ?_
  let κ := I.groupParameter B c C P jP
  let ellP := I.drawBits B c C P jP
  let δ : ℝ := 1 / (2 : ℝ) ^ (2 * (I.groupW B c C) ^ 4)
  let p := F.order κ d
  let : NeZero p := ⟨ne_of_gt ((Nat.zero_lt_two.trans_le (F.orderFloor_ge_two κ)).trans_le
    (F.orderFloor_le κ d))⟩
  have draw : dist (modPDrawLaw ellP p) (uniformOfFintype (ZMod p)) ≤ δ :=
    (lem_modp_draw P B c C I jP valid instanceValid hj d hd).1.trans
      (lem_modp_draw P B c C I jP valid instanceValid hj d hd).2
  have bound := modPProduct_dist (ι := Fin 2) ellP δ draw
  rw [Fintype.card_fin] at bound
  exact bound

end Obfuscation.FE1

end
