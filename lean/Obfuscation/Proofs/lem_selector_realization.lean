module

public import Obfuscation.Statements.lem_selector_realization
public import Obfuscation.Lib.FE1.SelectorWeightedLaw
public import Obfuscation.Lib.FE1.SelectorCorrectionLaw
public import Obfuscation.Lib.FE1.SelectorDigitsLaw
public import Obfuscation.Lib.Bilinear.PrivateSumBounds
public import Obfuscation.Proofs.cor_layer_realise
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's finite cardinalities (`Fintype.card_prod`, `Fintype.card_fin`,
`Fintype.card_coe`), residue cast (`ZMod.natCast_zmod_val`), and integer nonnegative casts
(`Int.toNat_of_nonneg`).

Proof of `lem_selector_realization`, checking the public counts, bounds, and selector column evaluations.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Bilinear FE1

theorem lem_selector_realization : Statements.lem_selector_realization := by
  classical
  intro k M m roots pBits α params _ F κ desc groupBounds a s ℓ₁ ℓ₂ W hA shapes ν address sh _ active t nextLevel _ _
  let A := a address.root
  let r := s.r M ν
  let e := digitExponent r
  let D := digitBase r
  let L := SelectorPayloadLength F κ
  let G := SelectorNodeGrid s ν A sh
  let C := SelectorNodeMatching M s ν
  let nG := gridCount s ν A sh
  let nC := matchingCount s ν M
  let Z := privateSumCount s ν A sh
  let grids := selectorNodeGridOrder s ν A sh
  let matchings := selectorNodeMatchingOrder M s ν
  have hGrids : grids.length = nG := selectorNodeGridOrder_length s ν A sh
  have hMatchings : matchings.length = nC := selectorNodeMatchingOrder_length M s ν
  have hCardG : Fintype.card G = nG := by simp only [G, nG, gridCount, Bilinear.grids, Finset.card_univ]
  have hCardC : Fintype.card C = nC := Fintype.card_coe _
  have hZ : 0 < grids.length * matchings.length := by
    rw [hGrids, hMatchings]
    exact active
  have hOutput : (selectorOutputOrder F κ r grids matchings).length = selectorKeyColumnCount L D Z := by
    have h := (selectorOrder_lengths F κ r grids matchings).2.2
    simp only [hGrids, hMatchings] at h
    exact h
  refine ⟨?_, ?_, ?_, hOutput, ?_⟩
  · exact ⟨(digitExponent_spec r).1, (digitExponent_spec r).2, rfl,
      selectorGuessOrder_length r, Fintype.card_fin L, rfl⟩
  · refine ⟨by simp, ?_, ?_⟩
    · change invocationCount s A W ν sh = 4 * L * D ^ 2
      have hActive : privateSumCount s ν A sh ≠ 0 := Nat.ne_of_gt active
      simp only [invocationCount, hActive, ite_false]
      rfl
    · intro tape invocation
      rcases invocation with ⟨guess, bit, out, inner⟩
      exact ⟨fun grid => ⟨rfl, (selectorWeightInvocation s ν A sh tape (groupBounds nextLevel).2
        (guess, bit, out, inner) |>.grid grid).isLt⟩,
        fun matching => ⟨rfl, (selectorWeightInvocation s ν A sh tape (groupBounds nextLevel).2
          (guess, bit, out, inner) |>.matching matching).isLt⟩⟩
  · refine ⟨hGrids, hMatchings, rfl, ?_, ?_, ?_, ?_⟩
    · change Fintype.card ((G × C) × Fin 2 × Fin e) = 2 * e * Z
      simp only [Fintype.card_prod, Fintype.card_fin, hCardG, hCardC]
      change nG * nC * (2 * e) = 2 * e * (nG * nC)
      ac_rfl
    · change Fintype.card ((G × C) × Fin 3) = 3 * Z
      simp only [Fintype.card_prod, Fintype.card_fin, hCardG, hCardC]
      exact Nat.mul_comm _ _
    · change Fintype.card (SelectorPayloadBit F κ × G × SelectorDigit r × Fin 2 × Fin 2) +
        Fintype.card (SelectorPayloadBit F κ × C × SelectorDigit r × Fin 2) = selectorWeightDrawCount L D nG nC
      simp only [Fintype.card_prod, Fintype.card_fin, hCardG, hCardC, selectorFieldDrawCount]
      change L * (nG * (D * (2 * 2))) + L * (nC * (D * 2)) = L * D * (4 * nG + 2 * nC)
      ring
    · have h := selectorOrder_length_bound F κ r grids matchings hZ
      simp only [hGrids, hMatchings] at h
      exact h
  intro earlier₁ later₁ earlier₂ later₂
  refine ⟨?_, ?_⟩
  · intro msk
    exact (List.length_map ..).trans hOutput
  intro X weights hX tape base row hw
  let forest := descentForest s a W weights params.rounds_pos params.rows_pos hA X
  have same : forestPublicShape forest = shapes :=
    descentForest_shape_eq a W weights params.rounds_pos params.rows_pos hA X
  refine ⟨same, ?_⟩
  intro E S hShape hParent
  subst sh
  let level := address.level + 1
  let lay := descentLevelLayout s shapes level
  let maps := descentLevelAddresses s a shapes level
  have hStates := descentForest_state_invariants a W weights params.rounds_pos params.rows_pos hA X hX
  have hNodup := descentForest_address_nodup a W weights params.rounds_pos params.rows_pos hA X
  have hSub := descentForest_levelClosed a W weights params.rounds_pos params.rows_pos hA X level
  have hWell : lay.WellShaped s := descentLevel_wellShaped same level fun node hn => (hStates node hn).1
  have hClosed : lay.Closed s maps E := descentLevel_closed same level a hSub hNodup
  have hPublic : lay.PublicClosed s maps := descentLevel_publicClosed same level a hClosed
  obtain ⟨P, hValid, hRealises⟩ := cor_layer_realise k M m α params s lay maps hWell hPublic
  have hBit : S.Bit := (hStates ⟨ν.round, address, S⟩ hParent).2.1
  intro firstEarlier firstLater secondEarlier secondLater _ _ slot
  rcases slot with ⟨pair, guess, bit, out⟩
  let sum := privateSum (ν := ν) S A pair.1 pair.2.val
  have hBounds : 0 ≤ sum ∧ sum ≤ (r : ℤ) := privateSum_matching_bounds (s.r_pos _ _) S hBit A pair.1 pair.2
  have hNat : (sum.toNat : ℤ) = sum := Int.toNat_of_nonneg hBounds.1
  have hLe : sum.toNat ≤ r := Int.ofNat_le.mp (hNat ▸ hBounds.2)
  have hDigits := hLe.trans_lt (digitBase_bounds (s.r_pos M ν)).2.1
  refine ⟨hBounds.1, hBounds.2, ⟨hDigits, privateSumDigits_spec ⟨sum.toNat, hDigits⟩⟩, ?_⟩
  let l : Fin (lay.firstCount m) → F.Scalar κ (desc nextLevel) := fun i => lay.firstValue E i
  let l' : Fin (lay.secondCount s maps) → F.Scalar κ (desc nextLevel) := fun i => lay.secondValue s maps E i
  let u := lay.firstCount m + (earlier₁ + ((selectorLeftOrder F κ r grids matchings).length + later₁))
  let v := lay.secondCount s maps + (earlier₂ + ((selectorRightOrder F κ r grids matchings).length + later₂))
  let hdiv := s.B_dvd_of_admissible M params.rows_pos hA ν
  let slot : SelectorOutputSlot F κ r G C := (pair, guess, bit, out)
  let Q := selectorWeightedCoefficient F κ s ν A S.shape address hdiv (descentLevelCoefficient s a shapes level) slot
  let child : Fin 2 → Matrix (Fin u) (Fin v) ℤ := selectorWeightedCoefficient F κ s ν A S.shape address hdiv
    (fun addr code => selectorExtendCoefficient (descentLevelCoefficient s a shapes level addr code)) slot
  refine selectorColumn_eval grids matchings (selectorNodeGridOrder_nodup s ν A S.shape)
    (selectorNodeMatchingOrder_nodup M s ν) (selectorNodeGridOrder_mem s ν A S.shape)
    (selectorNodeMatchingOrder_mem M s ν) tape base row l firstEarlier firstLater l' secondEarlier secondLater
    pair guess bit out sum.toNat child ?_
  let left := selectorAppendValues l firstEarlier (selectorLeftOrder F κ r grids matchings)
    (selectorLeftValue tape base row) firstLater
  let right := selectorAppendValues l' secondEarlier (selectorRightOrder F κ r grids matchings)
    (selectorRightValue tape row) secondLater
  have hu : lay.firstCount m ≤ u := Nat.le_add_right ..
  have hv : lay.secondCount s maps ≤ v := Nat.le_add_right ..
  intro _ _ inner
  have hChild : child inner = selectorExtendCoefficient (Q inner) :=
    selectorWeightedCoefficient_extend F κ s ν A S.shape address hdiv _ slot inner
  change quadValue left right (fun ij => (child inner ij.1 ij.2 : F.Scalar κ (desc nextLevel))) = _
  rw [hChild, quadValue_extendCoefficient hu hv]
  have hLeft (i : Fin (lay.firstCount m)) : left (Fin.castLE hu i) = l i := by
    exact Fin.append_left ..
  have hRight (j : Fin (lay.secondCount s maps)) : right (Fin.castLE hv j) = l' j := by
    exact Fin.append_left ..
  simp only [hLeft, hRight, l, l', quadValue_cast_int]
  have hWeighted := selectorWeightedCoefficient_eval s ν a address S params.rounds_pos params.rows_pos hA
    active X weights tape (groupBounds nextLevel).2 hw shapes same hParent P hValid (hRealises E hClosed)
    pair guess bit out inner
  change quadValue (lay.firstValue E) (lay.secondValue s maps E) (fun ij => Q inner ij.1 ij.2) = _ at hWeighted
  rw [hWeighted]
  let R := F.Scalar κ (desc nextLevel)
  change ((↑(tape.matrix bit pair.1 guess.1 out inner).val * ↑(tape.column bit pair.2 guess.2 inner).val * sum : ℤ) : R) = _
  have hCast : (sum : R) = (sum.toNat : R) := by
    exact (congrArg (fun x : ℤ => (x : R)) hNat.symm).trans (Int.cast_natCast _)
  simp only [Int.cast_mul, Int.cast_natCast, hCast]
  exact congrArg₂ (fun x y : R => x * y * (sum.toNat : R))
    (ZMod.natCast_zmod_val (tape.matrix bit pair.1 guess.1 out inner))
    (ZMod.natCast_zmod_val (tape.column bit pair.2 guess.2 inner))

end Obfuscation

end
