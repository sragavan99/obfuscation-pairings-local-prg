module

public import Obfuscation.Lib.FE1.SelectiveSelectorRowLaw
public import Obfuscation.Lib.FE1.SelectiveFieldCharges
import Obfuscation.Lib.FE1.HybridAverages
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Ring

/-!
Checks the bounded field-draw charge for both selector row challenge endpoints.
Outside Lean: Mathlib's `Fintype.card_sum`, `Fintype.card_prod`, `ring`, and PMF map and bind laws,
and cslib-frontier's `PMF.pi_map`, `PMF.pi_uniformOfFintype`, and `PMF.dist_bind_le`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Probability
open scoped Cslib.Probability.PMF

variable {F : def_pairing} {κ r n : ℕ} {G M A : Type} [Fintype G] [Fintype M]

abbrev SelectorRowDrawIndex (F : def_pairing) (κ r : ℕ) (G M : Type) :=
  (SelectorRowIndex F κ r G × Fin 2) ⊕
    ((SelectorPayloadBit F κ × (M × SelectorDigit r) × Fin 2) ⊕ SelectorProductIndex F κ r G M)

/-- Partition the coordinates into auxiliary matrix rows, column stacks and replaced products. -/
def selectorRowWeightEquiv (R : Type) :
    (SelectorRowDrawIndex F κ r G M → R) ≃ SelectorRowWeights F κ r G M R where
  toFun f := (fun row a => f (.inl (row, a)), fun bit col a => f (.inr (.inl (bit, col, a))),
    fun entry => f (.inr (.inr entry)))
  invFun w := Sum.elim (fun (row, a) => w.1 row a) (Sum.elim (fun (bit, col, a) => w.2.1 bit col a) w.2.2)
  left_inv _ := by
    funext i
    rcases i with ⟨_, _⟩ | ⟨_, _, _⟩ | _ <;> rfl
  right_inv _ := rfl

/-- The independent fair words used for the selector row's auxiliary draw coordinates. -/
def selectorRowTapeLaw (F : def_pairing) (κ r : ℕ) (G M : Type) [Fintype G] [Fintype M] (ell : ℕ) :
    PMF (SelectorRowWeights F κ r G M (def_bits ell)) := by
  classical
  exact (PMF.uniformOfFintype (SelectorRowDrawIndex F κ r G M → def_bits ell)).map (selectorRowWeightEquiv _)

/-- Every fresh row entry and every unused auxiliary coordinate is charged. -/
def selectorRowDrawCount (F : def_pairing) (κ r : ℕ) (G M : Type) [Fintype G] [Fintype M] : ℕ :=
  Fintype.card (SelectorRowDrawIndex F κ r G M)

theorem selectorRowDrawCount_eq : selectorRowDrawCount F κ r G M =
    SelectorPayloadLength F κ * digitBase r * (4 * Fintype.card G + 2 * Fintype.card M) +
      2 * SelectorPayloadLength F κ * Fintype.card G * Fintype.card M * digitBase r ^ 2 := by
  simp only [selectorRowDrawCount, SelectorRowDrawIndex, SelectorProductIndex, SelectorRowIndex,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private theorem challengeDesc_mem_support {real : Bool} {X : SelectorRowChallenge F κ r M}
    (h : X ∈ (selectorChallengeSample F κ r M real).support) : X.desc ∈ (F.setup κ).support := by
  obtain ⟨d, hd, hX⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨mat, _, hMat⟩ := (PMF.mem_support_bind_iff _ _ _).mp hX
  obtain ⟨v, _, hV⟩ := (PMF.mem_support_map_iff _ _ _).mp hMat
  exact hV ▸ hd

/-- Core kernel with each auxiliary field draw made from its own bounded fair word. -/
def selectorInjectedWithTapeLaw {ell : ℕ} (aux : F.Desc κ → PMF (SelectorData F κ r G M A))
    (run : SelectorProcessor F κ r n G M A) (active : SelectorActiveRow F κ r G) (real : Bool) : BitLaw n :=
  (selectorChallengeSample F κ r M real).bind fun X => (aux X.desc).bind fun data =>
    (selectorShiftLaw r G M).bind fun shifts => (selectorRowTapeLaw F κ r G M ell).bind fun tape =>
      run X.desc data (selectorInjectedPowers active X (selectorRowWeightsOnTape X.desc tape) data shifts)

private theorem selectorRowTape_draws {ell : ℕ} (d : F.Desc κ) :
    letI : DecidableEq G := Classical.decEq G
    letI : DecidableEq M := Classical.decEq M
    (selectorRowTapeLaw F κ r G M ell).map (selectorRowWeightsOnTape d) =
        (PMF.pi fun _ : SelectorRowDrawIndex F κ r G M => modPDrawLaw ell (F.order κ d)).map
          (selectorRowWeightEquiv (F.Scalar κ d)) := by
  classical
  let Idx := SelectorRowDrawIndex F κ r G M
  let sample := PMF.uniformOfFintype (Idx → def_bits ell)
  have hm := PMF.pi_map (fun _ : Idx => PMF.uniformOfFintype (def_bits ell))
    (fun _ (tape : def_bits ell) => modPDraw (p := F.order κ d) tape)
  rw [PMF.pi_uniformOfFintype] at hm
  change ((sample.map (selectorRowWeightEquiv (def_bits ell))).map (selectorRowWeightsOnTape d)) =
    ((PMF.pi fun _ : Idx => modPDrawLaw ell (F.order κ d)).map (selectorRowWeightEquiv (F.Scalar κ d)))
  have hLaw : (PMF.pi fun _ : Idx => modPDrawLaw ell (F.order κ d)) =
      sample.map (fun (tape : Idx → def_bits ell) i => modPDraw (p := F.order κ d) (tape i)) := hm
  rw [hLaw, PMF.map_comp, PMF.map_comp]
  rfl

/-- Conditionally on a supported receiving description, the whole bounded tape has one
charge per auxiliary field coordinate. -/
theorem Configuration.selectorRowTape_dist (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I) {d : C.pairing.Desc (C.groupIndex I)}
    (support : d ∈ (C.pairing.setup (C.groupIndex I)).support) :
    letI : DecidableEq G := Classical.decEq G
    letI : DecidableEq M := Classical.decEq M
    dist ((selectorRowTapeLaw C.pairing (C.groupIndex I) r G M (C.scalarTapeWidth I)).map (selectorRowWeightsOnTape d))
      (selectorExactRowWeightsLaw d) ≤
        (selectorRowDrawCount C.pairing (C.groupIndex I) r G M : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  classical
  let F := C.pairing
  let κ := C.groupIndex I
  let Idx := SelectorRowDrawIndex F κ r G M
  let e : (Idx → F.Scalar κ d) ≃ SelectorRowWeights F κ r G M (F.Scalar κ d) := selectorRowWeightEquiv _
  have exactMap : (PMF.uniformOfFintype _).map e = selectorExactRowWeightsLaw d := PMF.uniformOfFintype_map_equiv e
  rw [selectorRowTape_draws, ← exactMap]
  exact (PMF.dist_map_le _ _ e).trans (C.boundedFieldDraws_dist I valid shape (fun _ : Idx => d) (fun _ => support))

/-- Both exact selector-row laws are within the auxiliary draw charge of their bounded versions. -/
theorem Configuration.selectorInjectedWithTapeLaw_dist (C : Configuration) (I : Instance)
    (valid : C.Valid) (shape : C.ValidInstance I)
    (aux : C.pairing.Desc (C.groupIndex I) → PMF (SelectorData C.pairing (C.groupIndex I) r G M A))
    (run : SelectorProcessor C.pairing (C.groupIndex I) r n G M A)
    (active : SelectorActiveRow C.pairing (C.groupIndex I) r G) (real : Bool) :
    dist (selectorInjectedWithTapeLaw (ell := C.scalarTapeWidth I) aux run active real)
      (selectorRowsView aux run (active.val + if real then 0 else 1)) ≤
      (selectorRowDrawCount C.pairing (C.groupIndex I) r G M : ℝ) * SecurityCounts.fieldErrorUnit (C.groupW I) := by
  classical
  rw [← selectorInjectedLaw_eq_rows aux run active real]
  unfold selectorInjectedWithTapeLaw selectorInjectedLaw
  apply bind_dist_le_const
  intro X hX
  apply bind_dist_le_const
  intro data _
  apply bind_dist_le_const
  intro shifts _
  let f := fun w => run X.desc data (selectorInjectedPowers active X w data shifts)
  change dist ((selectorRowTapeLaw C.pairing (C.groupIndex I) r G M (C.scalarTapeWidth I)).bind
    (f ∘ selectorRowWeightsOnTape X.desc)) ((selectorExactRowWeightsLaw X.desc).bind f) ≤ _
  rw [← PMF.bind_map]
  exact (PMF.dist_bind_le _ _ f).trans
    (C.selectorRowTape_dist (r := r) (G := G) (M := M) I valid shape (challengeDesc_mem_support hX))

end Obfuscation.FE1

end
