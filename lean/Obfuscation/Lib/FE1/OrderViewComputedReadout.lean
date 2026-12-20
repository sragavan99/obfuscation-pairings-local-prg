module

public import Obfuscation.Lib.FE1.OrderViewReadout
import Mathlib.Data.Fintype.Sigma

/-!
Checks compositional terminal readout after the circuits supplying the root
matrix, completed level words, and the single abort bit.
Outside Lean: Mathlib's `Fintype.equivFin`, `Fintype.card_sigma` and
sum and product cardinalities.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.BitString ExpGarbling

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o n w : ℕ} (S : SetupPlan C I o)

abbrev OrderViewInputWire :=
  Fin (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))) ⊕
    ((t : Fin C.levels) × S.LevelViewAddress t)

def orderViewInputWidth : ℕ :=
  Fintype.card S.OrderViewInputWire

theorem orderViewInputWidth_eq :
    S.orderViewInputWidth =
      groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I)) +
        ∑ t : Fin C.levels, quadViewLength C.pairing (C.groupIndex I)
          (S.plan.firstWidth t) (S.plan.secondWidth t) (S.plan.columns t) := by
  simp only [orderViewInputWidth, OrderViewInputWire, LevelViewAddress, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_fin]

set_option maxHeartbeats 800000 in
/-- Connect the exact readout to computed words, retaining an explicit Boolean gate charge. -/
theorem orderViewComputedReadout_computes {α : Type} {src : α → def_bits n}
    {matrix : α → MatrixBWord C I} {levels : α → S.plan.CompleteLevelWords}
    {cost : ℕ}
    (hMatrix : QuadComputes src matrix cost)
    (hLevel : ∀ t, QuadComputes src (fun x => levels x t) cost) :
    QuadComputes src (fun x => ofList w (S.orderViewWord (matrix x) (levels x)))
      (S.orderViewInputWidth * cost + 3) := by
  let ordinal := Fintype.equivFin S.OrderViewInputWire
  let inputBit : S.OrderViewInputWire → α → def_bits 1 := fun coord x _ =>
    match coord with
    | .inl i => matrix x i
    | .inr ⟨t, i⟩ => levels x t i
  have hInputBit (coord : S.OrderViewInputWire) : QuadComputes src (inputBit coord) cost := by
    rcases coord with i | ⟨t, i⟩
    · exact hMatrix.select (fun _ => i)
    · exact (hLevel t).select (fun _ => i)
  let packed := fun x (i : Fin S.orderViewInputWidth) => inputBit (ordinal.symm i) x 0
  have hPacked : QuadComputes src packed (S.orderViewInputWidth * cost) :=
    QuadComputes.family_uniform inputBit (fun i => (ordinal.symm i, 0)) hInputBit
  have hFinal := S.orderViewReadout_computes (w := w) (src := packed)
    (fun i => ordinal (.inl i))
    (fun t i => ordinal (.inr ⟨t, i⟩))
  obtain ⟨readout, hCost, hEval⟩ := hFinal.exists_circuit
  apply hPacked.via_bounded readout hCost
  intro x
  have hMat : packed x ∘ (fun i => ordinal (.inl i)) = matrix x := by
    funext i
    change inputBit (ordinal.symm (ordinal (.inl i))) x 0 = _
    rw [ordinal.symm_apply_apply]
  have hWords : (fun t => packed x ∘ (fun i => ordinal (.inr ⟨t, i⟩))) = levels x := by
    funext t i
    change inputBit (ordinal.symm (ordinal (.inr ⟨t, i⟩))) x 0 = _
    rw [ordinal.symm_apply_apply]
  rw [hEval x, hMat, hWords]

theorem packOrderViewComputedReadout_computes {α : Type} {src : α → def_bits n}
    {matrix : α → MatrixBWord C I} {levels : α → S.plan.CompleteLevelWords}
    {ok : α → Bool} {cost okCost : ℕ}
    (hMatrix : QuadComputes src matrix cost)
    (hLevel : ∀ t, QuadComputes src (fun x => levels x t) cost)
    (hOk : QuadComputes src (fun x (_ : Fin 1) => ok x) okCost) :
    QuadComputes src (fun x => S.packOrderView (n := w) (matrix x)
      (if ok x then some (levels x) else none))
      (okCost + (S.orderViewInputWidth * cost + 3) + 4 * w) := by
  have h := hOk.mux (S.orderViewComputedReadout_computes (w := w) hMatrix hLevel) QuadComputes.zero
  have he := h.eq_output (f' := fun x => S.packOrderView (n := w) (matrix x)
    (if ok x then some (levels x) else none)) fun x => by cases ok x <;> rfl
  simpa only [Nat.add_zero] using he

end SetupPlan

end Obfuscation.FE1

end
