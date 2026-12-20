module

public import Obfuscation.Lib.FE1.OrderQuadInputsCircuit
public import Obfuscation.Lib.FE1.OrderFormCircuit

/-!
Checks the encoded active-level quadratic auxiliary calculation by assembling
both private operands and the public forms over the live group description.
Outside Lean: Mathlib's `finProdFinEquiv`, `Fintype.card_fin`, and finite append wiring.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Sharing

variable {α : Type} {n κ u v Q a : ℕ} {F : def_pairing} {src : α → def_bits n}

namespace QuadProcessor

private theorem scalarVector_computes (K : QuadProcessor F κ src) {width cost : ℕ}
    (values : (x : α) → Fin width → K.Scalar x)
    (h : ∀ i, K.ScalarComputes (fun x => values x i) cost) :
    QuadComputes src (fun x => quadEncodeVector (F.encodeScalar κ (K.desc x)) (values x)) (width * cost) := by
  have hv := QuadComputes.family_uniform
    (fun i x => F.encodeScalar κ (K.desc x) (values x i)) finProdFinEquiv.symm h
  simpa only [Fintype.card_fin] using hv.eq_output
    (f' := fun x => quadEncodeVector (F.encodeScalar κ (K.desc x)) (values x)) (fun x => by
      funext j
      rfl)

/-- Assemble an auxiliary word from the provided operand, coefficient, and payload circuits. -/
theorem quadAuxData_computes (K : QuadProcessor F κ src)
    (out : (x : α) → QuadAuxData (K.Scalar x) u v Q a) {left right forms data : ℕ}
    (hLeft : ∀ i, K.ScalarComputes (fun x => (out x).z₁ i) left)
    (hRight : ∀ i, K.ScalarComputes (fun x => (out x).z₂ i) right)
    (hForms : ∀ q i, K.ScalarComputes (fun x => (out x).forms q i) forms)
    (hData : QuadComputes src (fun x => (out x).data) data) :
    QuadComputes src (fun x => quadEncodeAuxData (out x)) (data + (u * left + (v * right + (Q * (u * v)) * forms))) := by
  have hv := scalarVector_computes K (fun x => (out x).z₁) hLeft
  have hw := scalarVector_computes K (fun x => (out x).z₂) hRight
  have hf := scalarVector_computes K
    (fun x j => (out x).forms (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm (finProdFinEquiv.symm j).2))
    (fun j => hForms (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm (finProdFinEquiv.symm j).2))
  exact hData.append (hv.append (hw.append hf))

end QuadProcessor

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- The gate bound for the active auxiliary word at a level. -/
def quadAuxGateBound (S : SetupPlan C I o) (t : Fin C.levels) (readCost coefficientWidth : ℕ) : ℕ :=
  let cap := quadInputEntryGates S t readCost
  S.plan.firstWidth t * cap + (S.plan.secondWidth t * cap +
    (S.plan.columns t * (S.plan.firstWidth t * S.plan.secondWidth t)) *
      orderFormScalarGates C.pairing (C.groupIndex I) coefficientWidth)

set_option maxHeartbeats 1000000 in
/-- Compile the active-level honest ingredients with descriptions supplied on wires. -/
theorem quadData_computes (S : SetupPlan C I o)
    (K : Fin C.levels → QuadProcessor C.pairing (C.groupIndex I) src)
    (H : (x : α) → OrderHonestState { S with groups := fun t => (K t).desc x }) (t : Fin C.levels)
    {readCost coefficientWidth : ℕ}
    (hRead : ∀ q, QuadComputes src (fun x (_ : Fin 1) => (H x).encryption.readPointer q) readCost)
    (shares : SharingInputShares (C.extendedWidth I) (C.shares I)) (hShares : ∀ x, (H x).encryption.inputShares = shares)
    (advice : ∀ node, SelectorHonestAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) node)
    (hAdvice : ∀ x old, InstructionList.previousLevel t = some old →
      ∀ node ∈ (S.plan.instructions.levels old).selectors, (H x).selectorHonestAdvice old t node = advice node)
    (hInstructions : S.plan.InstructionsCorrect)
    (hFits : ∀ q i, (S.plan.coefficient (C.rows I S.wirings) S.sharing t q i).natAbs < 2 ^ coefficientWidth) :
    QuadComputes src (fun x => quadEncodeAuxData (P := C.pairing) (κ := C.groupIndex I)
      (u := S.plan.firstWidth t) (v := S.plan.secondWidth t) (Q := S.plan.columns t)
      (a := 0) (d := (K t).desc x) ((H x).quadData t))
      (quadAuxGateBound S t readCost coefficientWidth) := by
  let out (x : α) : QuadAuxData ((K t).Scalar x) (S.plan.firstWidth t) (S.plan.secondWidth t)
      (S.plan.columns t) 0 := (H x).quadData t
  have hf : ∀ q i, (K t).ScalarComputes (fun x => (out x).forms q i)
      (orderFormScalarGates C.pairing (C.groupIndex I) coefficientWidth) :=
    S.plan.orderForms_computes (K t) (C.rows I S.wirings) S.sharing t hFits
  have hd : QuadComputes src (fun x => (out x).data) 0 := by
    apply QuadComputes.zero.eq_output
    intro x
    funext i
    exact Fin.elim0 i
  let cap := quadInputEntryGates S t readCost
  have hl (i : Fin (S.plan.firstWidth t)) : (K t).ScalarComputes (fun x => (out x).z₁ i) cap :=
    quadLeft_computes S K H t hRead shares hShares advice hAdvice hInstructions i
  have hr (i : Fin (S.plan.secondWidth t)) : (K t).ScalarComputes (fun x => (out x).z₂ i) cap :=
    quadRight_computes S K H t hRead advice hAdvice hInstructions i
  have h := QuadProcessor.quadAuxData_computes (K t) out hl hr hf hd
  rw [Nat.zero_add] at h
  exact h

end OrderHonestState

end Obfuscation.FE1
