module

public import Obfuscation.Lib.FE1.PublicWorkLevelSelectorPrinter
public import Obfuscation.Lib.FE1.SelectorNetworkSize
public import Obfuscation.Lib.FE1.PublicWorkWidthRates
import Obfuscation.Lib.Bilinear.Floors

/-!
Checks the selector fold's gate and register charges at the public-work
parameters, bounded by the sum of the selectors' public work masses.
Also checks exact recovery of the native selectors from a correct plan.
Outside Lean: Mathlib's `Nat.clog_mono` and natural exponent monotonicity.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.SelectorNetwork

open Bilinear PublicWorkNetwork Network

variable {C : Configuration} {I : Instance}

theorem selectors_matchCap_le {Q : PublicPlan C I} (hQ : Q.InstructionsCorrect)
    (t : Fin C.levels) (S : SelectionInstructions) (hS : S ∈ (Q.instructions.levels t).selectors) :
    S.matchingCap ≤ C.matrixSide I := by
  obtain ⟨node, _, _, hCap, _, _, _⟩ := (hQ.2.1 t).2.2.2.2.2.2.2.2.2.2 S hS
  exact hCap.le.trans (Q.descent.schedule.r_le Q.descent.rowsPos Q.descent.admissible node.2)

theorem selectorsFromRaw_eq_native {Q : PublicPlan C I} (hQ : Q.InstructionsCorrect) (t : Fin C.levels) :
    selectorsFromRaw (C.matrixSide I) ((Q.instructions.levels t).selectors.map SelectionInstructions.raw) =
      (Q.instructions.levels t).selectors :=
  selectorsFromRaw_eq _ _ (selectors_matchCap_le hQ t)
    (fun S hS => ((hQ.2.1 t).2.2.2.2.2.2.1 S hS).1) (hQ.selectors_triples_pos t)

theorem digitWidth_le_scalarTapeWidth (S : SelectionInstructions) (hS : S.matchingCap ≤ C.matrixSide I) :
    S.digitWidth ≤ C.scalarTapeWidth I := by
  have hm : S.matchingCap + 1 ≤ 2 * I.matrixWidth C.generator C.compression C.constants + 2 := by
    have h := I.routingWidth_eq C.generator C.compression C.constants
    change C.matrixSide I = _ at h
    rw [h] at hS
    omega
  have h := Nat.clog_mono (by decide : 1 < 2) (by decide : 2 ≤ 4) hm
  have hg : 0 < C.groupW I := by
    change 0 < I.innerY C.generator C.compression C.constants +
      Nat.clog 2 (2 * I.matrixWidth C.generator C.compression C.constants + 2)
    exact Nat.lt_of_lt_of_le (I.innerY_pos C.generator C.compression C.constants) (Nat.le_add_right _ _)
  have hpow : C.groupW I ≤ C.groupW I ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hg (by decide : 1 ≤ 4)
  exact h.trans (by
    change Nat.clog 2 (2 * I.matrixWidth C.generator C.compression C.constants + 2) ≤
      C.implementation.upperOrderCoefficient * C.groupIndex I + 2 * C.groupW I ^ 4
    have hW : Nat.clog 2 (2 * I.matrixWidth C.generator C.compression C.constants + 2) ≤ C.groupW I :=
      Nat.le_add_left _ _
    omega)

theorem selectorGroupWidths_le_unit (valid : C.Valid) :
    C.pairing.scalarLength (C.groupIndex I) ≤ publicWorkUnit C I ∧
      C.pairing.gateBound (C.groupIndex I) ≤ publicWorkUnit C I := by
  have hP := valid.2.1.2.2.2.2.2.2.1 (C.groupIndex I)
  have hRes : C.implementation.resources.eval (C.groupIndex I + 1) ≤ publicWorkUnit C I :=
    le_publicWorkUnit (by simp [publicWorkUnits])
  exact ⟨hP.2.2.2.1.trans hRes, hP.2.1.trans hRes⟩

private theorem shareCount_eq_mass (S : SelectionInstructions) : shareCount S = S.publicWorkMass := by
  unfold shareCount SelectionInstructions.publicWorkMass
  rw [Nat.mul_comm]

theorem weightsNetwork_cost_publicWork {P : Primitives} {K E n input : ℕ} (hP : P.SizeBounds K E)
    (valid : C.Valid) (S : SelectionInstructions) (active : 0 < S.triples)
    (old next : EncodedGroup C.pairing (C.groupIndex I)) (N : Network input n) (tape : ℕ → Fin n) :
    let U := publicWorkUnit C I
    (weightsNetwork (F := C.pairing) (κ := C.groupIndex I) S
      (P.weights old next (C.scalarTapeWidth I)) N tape).gateCost ≤
      N.gateCost + (110 * U * primitiveBudget K E U) * S.publicWorkMass := by
  let U := publicWorkUnit C I
  change _ ≤ N.gateCost + (110 * U * primitiveBudget K E U) * S.publicWorkMass
  have hL := publicWork_payload_le_unit (I := I) valid
  have hU := publicWorkUnit_pos C I
  have hs : C.scalarTapeWidth I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have h := weightsNetwork_primitiveCost_le S hP old next N tape (selectorGroupWidths_le_unit (I := I) valid).1 hs active
  calc
    _ ≤ N.gateCost + shareCount S * (3 + 8 * SelectorPayloadLength C.pairing (C.groupIndex I)) *
        primitiveBudget K E U := h
    _ ≤ N.gateCost + (110 * U * primitiveBudget K E U) * S.publicWorkMass := by
      rw [← shareCount_eq_mass S, show 110 * U * primitiveBudget K E U * shareCount S =
        shareCount S * (110 * U) * primitiveBudget K E U by ring]
      apply Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)) _
      change _ ≤ 110 * publicWorkUnit C I
      omega

theorem selectorBlock_cost_publicWork {P : Primitives} {K E n input : ℕ} (hP : P.SizeBounds K E)
    (valid : C.Valid) (S : SelectionInstructions) (active : 0 < S.triples) (hS : S.matchingCap ≤ C.matrixSide I)
    (old next : EncodedGroup C.pairing (C.groupIndex I)) (N : Network input n)
    (W : ShareInputs C.pairing (C.groupIndex I) S n) :
    let U := publicWorkUnit C I
    (selectorBlock (C.scalarTapeWidth I) S P old next N W).gateCost ≤
      N.gateCost + (2000 * U * primitiveBudget K E U) * S.publicWorkMass := by
  let U := publicWorkUnit C I
  change _ ≤ N.gateCost + (2000 * U * primitiveBudget K E U) * S.publicWorkMass
  have hL := publicWork_payload_le_unit (I := I) valid
  have hU := publicWorkUnit_pos C I
  have hs : C.scalarTapeWidth I ≤ U := le_publicWorkUnit (by simp [publicWorkUnits])
  have hWidths := selectorGroupWidths_le_unit (I := I) valid
  have h := selectorNetwork_primitiveCost_le S hP old next N W hWidths.1 hs
    ((digitWidth_le_scalarTapeWidth S hS).trans hs) (publicWork_groupResource_le (I := I) valid).2 hWidths.2 active
  calc
    _ ≤ N.gateCost + shareCount S * (64 + 136 * SelectorPayloadLength C.pairing (C.groupIndex I)) *
        primitiveBudget K E U := h
    _ ≤ N.gateCost + (2000 * U * primitiveBudget K E U) * S.publicWorkMass := by
      rw [← shareCount_eq_mass S, show 2000 * U * primitiveBudget K E U * shareCount S =
        shareCount S * (2000 * U) * primitiveBudget K E U by ring]
      apply Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)) _
      change _ ≤ 2000 * publicWorkUnit C I
      omega

theorem selectorFold_cost_publicWork {P : Primitives} {K E n input : ℕ} (hP : P.SizeBounds K E)
    (valid : C.Valid) (old next : EncodedGroup C.pairing (C.groupIndex I))
    (Ss : List SelectionInstructions) (N : Network input n)
    (W : (S : SelectionInstructions) → ShareInputs C.pairing (C.groupIndex I) S n)
    (active : ∀ S ∈ Ss, 0 < S.triples) (hS : ∀ S ∈ Ss, S.matchingCap ≤ C.matrixSide I) :
    let U := publicWorkUnit C I
    (selectorFold (C.scalarTapeWidth I) P old next Ss N W).gateCost ≤
      N.gateCost + (2000 * U * primitiveBudget K E U) * (Ss.map SelectionInstructions.publicWorkMass).sum := by
  let U := publicWorkUnit C I
  let factor := 2000 * U * primitiveBudget K E U
  change _ ≤ N.gateCost + factor * (Ss.map SelectionInstructions.publicWorkMass).sum
  induction Ss generalizing n with
  | nil =>
    simp [selectorFold]
    exact le_rfl
  | cons S Ss ih =>
    let Q := selectorBlock (C.scalarTapeWidth I) S P old next N (W S)
    let R (T : SelectionInstructions) := (W T).widen (le_entryRegisters (F := C.pairing) (κ := C.groupIndex I) S n)
    change (selectorFold (C.scalarTapeWidth I) P old next Ss Q R).gateCost ≤ _
    have hQ := selectorBlock_cost_publicWork hP valid S (active S List.mem_cons_self) (hS S List.mem_cons_self)
      old next N (W S)
    have tail := ih Q R (fun T hT => active T (List.mem_cons_of_mem _ hT)) (fun T hT => hS T (List.mem_cons_of_mem _ hT))
    exact tail.trans ((Nat.add_le_add_right hQ _).trans_eq (by
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_assoc, factor, U]))

theorem selectorAddedWidth_publicWork (valid : C.Valid) (S : SelectionInstructions) (active : 0 < S.triples) :
    let U := publicWorkUnit C I
    selectorAddedWidth C.pairing (C.groupIndex I) S ≤ (512 * U ^ 2) * S.publicWorkMass := by
  let U := publicWorkUnit C I
  let L := SelectorPayloadLength C.pairing (C.groupIndex I)
  let w := C.pairing.scalarLength (C.groupIndex I)
  let p := SelectorPayWidth C.pairing (C.groupIndex I)
  have hU : 1 ≤ U := publicWorkUnit_pos C I
  have hL : L ≤ 13 * U := publicWork_payload_le_unit (I := I) valid
  have hw : w ≤ U := (selectorGroupWidths_le_unit (I := I) valid).1
  obtain ⟨_, groupWidths⟩ := publicWork_groupResource_le (I := I) valid
  have hp : p ≤ 6 * U := by
    have h₁ := groupWidths .one
    have h₂ := groupWidths .two
    change C.pairing.elementLength .two (C.groupIndex I) + 2 * C.pairing.elementLength .one (C.groupIndex I) + 3 ≤ _
    change 1 ≤ publicWorkUnit C I at hU
    change _ ≤ 6 * publicWorkUnit C I
    omega
  have hBase : 3 + 38 * L ≤ 497 * U := by omega
  have hU2 : U ≤ U ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right hU (by decide : 1 ≤ 2)
  have localSize := entryRegisters_le (F := C.pairing) (κ := C.groupIndex I) (n := 0) S active
  simp only [entryRegisters_eq_add, Nat.zero_add] at localSize
  calc
    _ ≤ shareCount S * ((3 + 38 * L) * w + 2 * p) := localSize
    _ ≤ shareCount S * (497 * U * U + 2 * (6 * U)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hBase hw) (Nat.mul_le_mul_left _ hp))
    _ ≤ (512 * U ^ 2) * S.publicWorkMass := by
      rw [← shareCount_eq_mass S, Nat.mul_comm (512 * U ^ 2)]
      apply Nat.mul_le_mul_left
      rw [show 497 * U * U = 497 * U ^ 2 by ring]
      omega

theorem selectorFoldWidth_publicWork (valid : C.Valid) (Ss : List SelectionInstructions) (n : ℕ)
    (active : ∀ S ∈ Ss, 0 < S.triples) :
    let U := publicWorkUnit C I
    selectorFoldWidth C.pairing (C.groupIndex I) n Ss ≤
      n + (512 * U ^ 2) * (Ss.map SelectionInstructions.publicWorkMass).sum := by
  let B := 512 * (publicWorkUnit C I) ^ 2
  change _ ≤ n + B * (Ss.map SelectionInstructions.publicWorkMass).sum
  induction Ss generalizing n with
  | nil => simp [selectorFoldWidth]
  | cons S Ss ih =>
    rw [selectorFoldWidth]
    have hHead : selectorAddedWidth C.pairing (C.groupIndex I) S ≤ B * S.publicWorkMass :=
      selectorAddedWidth_publicWork (I := I) valid S (active S List.mem_cons_self)
    have hTail := ih (EntryRegisters S C.pairing (C.groupIndex I) n)
      (fun T hT => active T (List.mem_cons_of_mem _ hT))
    rw [entryRegisters_eq_add]
    rw [entryRegisters_eq_add] at hTail
    calc
      _ ≤ _ := hTail
      _ ≤ n + B * S.publicWorkMass + B * (Ss.map SelectionInstructions.publicWorkMass).sum :=
        Nat.add_le_add_right (Nat.add_le_add_left hHead n) _
      _ = n + B * ((S :: Ss).map SelectionInstructions.publicWorkMass).sum := by
        simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_assoc]

end Obfuscation.FE1.SelectorNetwork

end
