module

public import Obfuscation.Lib.FE1.OrderSelectorWeights
public import Obfuscation.Lib.FE1.OrderSelectorSlots
public import Obfuscation.Lib.FE1.SelectorCorrectionLaw
import Obfuscation.Lib.FE1.QuadraticValueLaw

/-!
Outside Lean: Mathlib's `Fin.append_castAdd_natAdd`, `Fin.append_left`,
`Fin.val_natAdd`, and `Equiv.symm_apply_apply`.

Checks the finite-index transports for evaluating a native selector column
with the forest's grid and matching coordinates.
-/

public noncomputable section

namespace Obfuscation.FE1

open Bilinear

theorem selectorAppendValues_read {A R : Type} {n before after u : ℕ}
    (slots : List A) (base : Fin n → R) (value : A → R) (z : Fin u → R)
    (hWidth : u = n + (before + (slots.length + after)))
    (hBase : ∀ (i : Fin u) (j : Fin n), i.val = j.val → z i = base j)
    (hSlot : ∀ (i : Fin u) (j : Fin slots.length), i.val = n + before + j.val → z i = value (slots.get j)) :
    ∃ earlier : Fin before → R, ∃ later : Fin after → R,
      ∀ i, z i = selectorAppendValues base earlier slots value later (Fin.cast hWidth i) := by
  subst u
  let afterBase := fun i : Fin (before + (slots.length + after)) => z (Fin.natAdd n i)
  let afterEarlier := fun i : Fin (slots.length + after) => afterBase (Fin.natAdd before i)
  let earlier := fun i : Fin before => afterBase (Fin.castAdd (slots.length + after) i)
  let later := fun i : Fin after => afterEarlier (Fin.natAdd slots.length i)
  have hb : (fun i : Fin n => z (Fin.castAdd _ i)) = base := funext fun i => hBase _ _ rfl
  have hs : (fun i : Fin slots.length => afterEarlier (Fin.castAdd after i)) = value ∘ slots.get := by
    funext i
    apply hSlot
    simp only [Fin.val_natAdd, Fin.val_castAdd, Nat.add_assoc]
  have hTail : Fin.append (value ∘ slots.get) later = afterEarlier := by
    rw [← hs]
    exact Fin.append_castAdd_natAdd
  have hExtra : Fin.append earlier afterEarlier = afterBase := Fin.append_castAdd_natAdd
  have hAll : Fin.append base afterBase = z := by
    rw [← hb]
    exact Fin.append_castAdd_natAdd
  refine ⟨earlier, later, fun i => ?_⟩
  unfold selectorAppendValues
  rw [hTail, hExtra, hAll]
  rfl

theorem quadValue_transport {R : Type} [Ring R] {a b a' b' : ℕ} (h₁ : a = a') (h₂ : b = b')
    (left : Fin a' → R) (right : Fin b' → R) (form : QuadForm R a' b') :
    quadValue (fun i => left (Fin.cast h₁ i)) (fun j => right (Fin.cast h₂ j))
      (fun (i, j) => form (Fin.cast h₁ i, Fin.cast h₂ j)) = quadValue left right form := by
  subst a b
  rfl

namespace DescentPlan

variable {k M m roots pBits : ℕ} {F : def_pairing} {κ t : ℕ} {old next : F.Desc κ}
    (D : DescentPlan k M m roots pBits) (sel : D.SelectionNode) (offsets : Offsets)
    (tape : SelectorCoins F κ old next (D.schedule.r M sel.2) (Fin (D.grids sel).length)
      (Fin (D.matchings sel).length))
    (base : Fin (D.grids sel).length × Fin (D.matchings sel).length → QuadOmitted F κ old)
    (row : Fin 2 → F.Scalar κ old)

@[expose] def nodeSelectorBase
    (pair : SelectorNodeGrid D.schedule sel.2 (D.nodeAddresses sel) (D.nodeAt sel).shape ×
      SelectorNodeMatching M D.schedule sel.2) : QuadOmitted F κ old :=
  base ((D.selectionGridEquiv sel).symm pair.1, (D.selectionMatchingEquiv sel).symm pair.2)

theorem selectorLeftValue_map_node
    (slot : SelectorLeftSlot F κ (D.schedule.r M sel.2) (Fin (D.grids sel).length) (Fin (D.matchings sel).length)) :
    selectorLeftValue (D.nodeSelectorTape (t := t) sel offsets tape) (D.nodeSelectorBase sel base) row
      (selectorMapLeft (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) slot) =
    selectorLeftValue tape base row slot := by
  cases slot <;> simp only [selectorLeftValue, selectorMapLeft, selectorLeftSlotValue,
    SelectorCoins.matrix, selectorWrittenHigh, nodeSelectorTape, nodeSelectorBase, Equiv.symm_apply_apply]

theorem selectorRightValue_map_node
    (slot : SelectorRightSlot F κ (D.schedule.r M sel.2) (Fin (D.grids sel).length) (Fin (D.matchings sel).length)) :
    selectorRightValue (D.nodeSelectorTape (t := t) sel offsets tape) row
      (selectorMapRight (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) slot) =
    selectorRightValue tape row slot := by
  cases slot <;> simp only [selectorRightValue, selectorMapRight, selectorRightSlotValue,
    SelectorCoins.column, selectorWrittenLow, nodeSelectorTape, Equiv.symm_apply_apply]

theorem selectorOutput_map_node
    (slot : SelectorOutputSlot F κ (D.schedule.r M sel.2) (Fin (D.grids sel).length) (Fin (D.matchings sel).length))
    (sum : ℕ) :
    let target := selectorMapOutput (D.selectionGridEquiv sel) (D.selectionMatchingEquiv sel) slot
    selectorOutput (D.nodeSelectorTape (t := t) sel offsets tape) (D.nodeSelectorBase sel base target.1)
      row target.1 sum target.2.1 target.2.2.1 target.2.2.2 =
    selectorOutput tape (base slot.1) row slot.1 sum slot.2.1 slot.2.2.1 slot.2.2.2 := by
  rcases slot with ⟨pair, guess, bit, out⟩
  simp only [selectorMapOutput, selectorOutput, selectorMaskedOutput, SelectorCoins.matrix,
    SelectorCoins.column, selectorDifference, SelectorCoins.unshift, selectorPayload,
    selectorWrittenHigh, selectorWrittenLow, nodeSelectorTape, nodeSelectorBase, Equiv.symm_apply_apply]

end DescentPlan

end Obfuscation.FE1

end
