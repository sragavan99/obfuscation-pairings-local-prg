module

public import Obfuscation.Lib.FE1.OrderSelectorSlots
public import Obfuscation.Lib.FE1.OrderSelectorEntries
public import Obfuscation.Lib.FE1.OrderRootColumns

/-!
Outside Lean: Mathlib's `ZMod.val_one` and integer casts, and Lean's
`Array.getElem?_eq_getElem`, `List.getElem?_map`, and `Option.getD_some`.

Checks the native positive-level input lists of lem:order. The base segment
reads the numerical forest recipes, and each compiled append slot reads its
typed selector value.
-/

public noncomputable section

namespace Obfuscation.FE1.OrderHonestState

open Bilinear

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}

private theorem order_gt_one (H : OrderHonestState S) (t : Fin C.levels) :
    1 < (H.encryption.pk.quad t).group.order := by
  rw [H.encodedGroup_eq t, EncodedGroup.ofDescription_order]
  exact lt_of_lt_of_le
    (show 1 < C.pairing.orderFloor (C.groupIndex I) from C.pairing.orderFloor_ge_two _)
    (C.pairing.orderFloor_le _ _)

theorem quadData_first_base (H : OrderHonestState S) (hInstructions : S.plan.InstructionsCorrect)
    (t : Fin C.levels) (ht : t.val ≠ 0) (j : Fin (S.plan.firstWidth t))
    (hj : j.val < S.plan.descent.rawFirstCount t.val) :
    let D := S.plan.descent
    let arrays := rootArrays H.encryption.seeds
    let forest := D.numericalForest (D.probeWeights H.encryption.readPointer) arrays
    (H.quadData t).z₁ j = (D.numericalFirst forest t.val ⟨j.val, hj⟩ : ℤ) := by
  let D := S.plan.descent
  let E := H.encryption
  let level := S.plan.instructions.levels t
  let arrays := rootArrays (arity := C.generator.arity) E.seeds
  let forest := D.numericalForest (D.probeWeights E.readPointer) arrays
  let G := (E.pk.quad t).group
  let inst : Fact (1 < G.order) := ⟨order_gt_one H t⟩
  have hSame : E.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  have hLevel : E.pk.instructions.levels t = level := congrArg (fun p => p.levels t) hSame
  have hSize : level.first.size = D.rawFirstCount t.val := (hInstructions.2.1 t).1
  have hj' : j.val < level.first.size := hSize.symm ▸ hj
  have hRead := (hInstructions.2.2.1 E.readPointer t).1 ⟨j.val, hj⟩
  change D.numericalFirst (D.numericalForest (D.probeWeights E.readPointer)
    (DescentPlan.probeArrays _ E.readPointer)) t.val ⟨j.val, hj⟩ = _ at hRead
  erw [H.rootProbeArrays] at hRead
  change D.numericalFirst forest t.val ⟨j.val, hj⟩ =
    if (level.first[j.val]?.getD ⟨false, []⟩).value E.readPointer then 1 else 0 at hRead
  rw [Array.getElem?_eq_getElem hj', Option.getD_some] at hRead
  dsimp only [quadData, EncryptionState.firstList, Fin.val_cast]
  erw [hLevel]
  rw [ite_eq_right ht, Array.getElem?_eq_getElem hj', hRead]
  by_cases h : (level.first[j.val]'hj').value H.encryption.readPointer
  · have he : (level.first[j.val]'hj').value E.readPointer = true := h
    simp only [h, he, ite_true, ZMod.val_one, Nat.cast_one, Int.cast_one]
  · have he : ¬(level.first[j.val]'hj').value E.readPointer = true := h
    simp only [h, he, Bool.false_eq_true, ite_false, ZMod.val_zero, Nat.cast_zero, Int.cast_zero]

theorem quadData_second_base (H : OrderHonestState S) (hInstructions : S.plan.InstructionsCorrect)
    (t : Fin C.levels) (j : Fin (S.plan.secondWidth t))
    (hj : j.val < S.plan.descent.rawSecondCount t.val) :
    let D := S.plan.descent
    let arrays := rootArrays H.encryption.seeds
    let forest := D.numericalForest (D.probeWeights H.encryption.readPointer) arrays
    (H.quadData t).z₂ j = (D.numericalSecond arrays forest t.val true ⟨j.val, hj⟩ : ℤ) := by
  let D := S.plan.descent
  let E := H.encryption
  let level := S.plan.instructions.levels t
  let arrays := rootArrays (arity := C.generator.arity) E.seeds
  let forest := D.numericalForest (D.probeWeights E.readPointer) arrays
  let G := (E.pk.quad t).group
  let inst : Fact (1 < G.order) := ⟨order_gt_one H t⟩
  have hSame : E.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  have hLevel : E.pk.instructions.levels t = level := congrArg (fun p => p.levels t) hSame
  have hSize : level.second.size = D.rawSecondCount t.val := (hInstructions.2.1 t).2.1
  have hj' : j.val < level.second.size := hSize.symm ▸ hj
  dsimp only [quadData, EncryptionState.secondList, Fin.val_cast]
  erw [hLevel]
  cases hOpt : level.second[j.val] with
  | none =>
    rw [Array.getElem?_eq_getElem hj', hOpt]
    change (H.privateSums t j : C.pairing.Scalar (C.groupIndex I) (S.groups t)) = _
    unfold privateSums
    rw [dite_eq_left hj]
  | some product =>
    rw [Array.getElem?_eq_getElem hj', hOpt]
    have hEasy : S.plan.instructions.isOmitted t j.val = false := by
      unfold InstructionList.isOmitted
      change (match level.second[j.val]? with | some none => true | _ => false) = false
      rw [Array.getElem?_eq_getElem hj', hOpt]
    have hKey := (hInstructions.2.1 t).2.2.2.2.1 ⟨j.val, hj⟩
    change S.plan.instructions.isOmitted t j.val = DescentPlan.omissionKey (D.secondKey t.val ⟨j.val, hj⟩) at hKey
    have hRead := (hInstructions.2.2.1 E.readPointer t).2 ⟨j.val, hj⟩ hEasy
    change D.numericalSecond (DescentPlan.probeArrays _ E.readPointer)
      (D.numericalForest (D.probeWeights E.readPointer) (DescentPlan.probeArrays _ E.readPointer))
      t.val false ⟨j.val, hj⟩ = _ at hRead
    erw [H.rootProbeArrays] at hRead
    change D.numericalSecond arrays forest t.val false ⟨j.val, hj⟩ =
      if ((level.second[j.val]?.join).getD ⟨false, []⟩).value E.readPointer then 1 else 0 at hRead
    rw [Array.getElem?_eq_getElem hj', hOpt] at hRead
    change _ = if product.value H.encryption.readPointer then 1 else 0 at hRead
    have hEq : D.numericalSecond arrays forest t.val true ⟨j.val, hj⟩ =
        D.numericalSecond arrays forest t.val false ⟨j.val, hj⟩ := by
      unfold DescentPlan.numericalSecond
      split
      · rfl
      · simp only [hKey.symm.trans hEasy, Bool.not_false, Bool.or_true, ite_true]
    rw [hEq, hRead]
    simp only [Option.map_some]
    by_cases h : product.value H.encryption.readPointer
    · simp only [h, ite_true, ZMod.val_one, Nat.cast_one, Int.cast_one]
    · simp only [h, Bool.false_eq_true, ite_false, ZMod.val_zero, Nat.cast_zero, Int.cast_zero]

private theorem incoming_native (H : OrderHonestState S) {old t : Fin C.levels}
    (hp : InstructionList.previousLevel t = some old) :
    let nodes := S.plan.instructions.incoming t
    let entries := H.encryption.selectorEntriesAt old t
    H.encryption.incoming t = (nodes.flatMap (Prod.fst ∘ entries), nodes.flatMap (Prod.snd ∘ entries)) := by
  have hSame : H.encryption.pk.instructions = S.plan.instructions :=
    congrArg PublicKey.instructions H.publicKey_eq
  simp only [EncryptionState.incoming, hp, Option.elim_some, hSame, List.flatMap_map,
    PublicPlan.incoming_eq_of_prev hp]
  rfl

theorem quadData_first_selector (H : OrderHonestState S) (hInstructions : S.plan.InstructionsCorrect)
    {old t : Fin C.levels} (hp : InstructionList.previousLevel t = some old)
    (nodeIndex : Fin (S.plan.instructions.incoming t).length) (j : Fin (S.plan.firstWidth t))
    (pos : ℕ) (hj : j.val = ((S.plan.instructions.incoming t).get nodeIndex).firstStart + pos)
    (hpos : pos < (((S.plan.instructions.incoming t).get nodeIndex).leftOrder C.pairing (C.groupIndex I)).length) :
    let node := (S.plan.instructions.incoming t).get nodeIndex
    let data := H.selectorData old t node
    let own := selectorEntries (H.selectorTape old t node) data.base data.row
      (List.finRange node.grids) (List.finRange node.matchings)
    (H.quadData t).z₁ j = own.1[pos]?.getD 0 := by
  let F := C.pairing
  let κ := C.groupIndex I
  let D := S.plan.descent
  let E := H.encryption
  let nodes := S.plan.instructions.incoming t
  let node := nodes.get nodeIndex
  let level := S.plan.instructions.levels t
  let values := fun node : SelectionInstructions => (E.selectorEntriesAt old t node).1
  let caster := fun a : (E.pk.quad t).group.Scalar => (a.val : F.Scalar κ (S.groups t))
  let own := (selectorEntries (H.selectorTape old t node) (H.selectorData old t node).base
    (H.selectorData old t node).row (List.finRange node.grids) (List.finRange node.matchings)).1
  let hEntries (n : SelectionInstructions) := congrArg Prod.fst (H.selectorEntriesAt_toCoins old t n)
  have hLen (n : SelectionInstructions) : (values n).length = n.leftCount F κ := by
    have h := congrArg List.length (hEntries n)
    simpa only [List.length_map, selectorEntries, SelectionInstructions.leftOrder,
      ← (n.order_lengths F κ).1] using h
  have hSize : level.first.size = D.rawFirstCount t.val := (hInstructions.2.1 t).1
  have hOff := (PublicPlan.incoming_offsets hInstructions hp nodeIndex).1
  have ht : t.val ≠ 0 := by have := previousLevel_some hp; omega
  have hAbove : level.first.size ≤ j.val := by rw [hj, hOff, hSize]; exact Nat.le_add_right .. |>.trans (Nat.le_add_right ..)
  have hSame : E.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  have hLevel : E.pk.instructions.levels t = level := congrArg (fun p => p.levels t) hSame
  have hPos' : pos < (values node).length := by
    rw [hLen node, ← (node.order_lengths F κ).1]
    exact hpos
  have hRead := selectorBlock_get nodes values nodeIndex pos hPos'
  have hSplit : j.val - level.first.size = ((nodes.take nodeIndex.val).map fun n => (values n).length).sum + pos := by
    simp only [hLen]
    rw [hj, hOff, hSize, Nat.add_assoc, Nat.add_sub_cancel_left]
  dsimp only [quadData, EncryptionState.firstList, Fin.val_cast]
  erw [hLevel]
  rw [ite_eq_right ht, Array.getElem?_eq_none hAbove, List.getElem?_toArray, incoming_native H hp]
  change caster ((nodes.flatMap values)[j.val - level.first.size]?.getD 0) = own[pos]?.getD 0
  rw [hSplit, hRead, ← show (values node).map caster = own from hEntries node,
    List.getElem?_map, List.getElem?_eq_getElem hPos']
  rfl

theorem quadData_second_selector (H : OrderHonestState S) (hInstructions : S.plan.InstructionsCorrect)
    {old t : Fin C.levels} (hp : InstructionList.previousLevel t = some old)
    (nodeIndex : Fin (S.plan.instructions.incoming t).length) (j : Fin (S.plan.secondWidth t))
    (pos : ℕ) (hj : j.val = ((S.plan.instructions.incoming t).get nodeIndex).secondStart + pos)
    (hpos : pos < (((S.plan.instructions.incoming t).get nodeIndex).rightOrder C.pairing (C.groupIndex I)).length) :
    let node := (S.plan.instructions.incoming t).get nodeIndex
    let data := H.selectorData old t node
    let own := selectorEntries (H.selectorTape old t node) data.base data.row
      (List.finRange node.grids) (List.finRange node.matchings)
    (H.quadData t).z₂ j = own.2[pos]?.getD 0 := by
  let F := C.pairing
  let κ := C.groupIndex I
  let D := S.plan.descent
  let E := H.encryption
  let nodes := S.plan.instructions.incoming t
  let node := nodes.get nodeIndex
  let level := S.plan.instructions.levels t
  let values := fun node : SelectionInstructions => (E.selectorEntriesAt old t node).2
  let caster := fun a : (E.pk.quad t).group.Scalar => (a.val : F.Scalar κ (S.groups t))
  let own := (selectorEntries (H.selectorTape old t node) (H.selectorData old t node).base
    (H.selectorData old t node).row (List.finRange node.grids) (List.finRange node.matchings)).2
  let hEntries (n : SelectionInstructions) := congrArg Prod.snd (H.selectorEntriesAt_toCoins old t n)
  have hLen (n : SelectionInstructions) : (values n).length = n.rightCount F κ := by
    have h := congrArg List.length (hEntries n)
    simpa only [List.length_map, selectorEntries, SelectionInstructions.rightOrder,
      ← (n.order_lengths F κ).2.1] using h
  have hSize : level.second.size = D.rawSecondCount t.val := (hInstructions.2.1 t).2.1
  have hOff := (PublicPlan.incoming_offsets hInstructions hp nodeIndex).2.1
  have hAbove : level.second.size ≤ j.val := by rw [hj, hOff, hSize]; exact Nat.le_add_right .. |>.trans (Nat.le_add_right ..)
  have hSame : E.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  have hLevel : E.pk.instructions.levels t = level := congrArg (fun p => p.levels t) hSame
  have hPos' : pos < (values node).length := by
    rw [hLen node, ← (node.order_lengths F κ).2.1]
    exact hpos
  have hRead := selectorBlock_get nodes values nodeIndex pos hPos'
  have hSplit : j.val - level.second.size = ((nodes.take nodeIndex.val).map fun n => (values n).length).sum + pos := by
    simp only [hLen]
    rw [hj, hOff, hSize, Nat.add_assoc, Nat.add_sub_cancel_left]
  dsimp only [quadData, EncryptionState.secondList, Fin.val_cast]
  erw [hLevel]
  rw [Array.getElem?_eq_none hAbove, List.getElem?_toArray, incoming_native H hp]
  change caster ((nodes.flatMap values)[j.val - level.second.size]?.getD 0) = own[pos]?.getD 0
  rw [hSplit, hRead, ← show (values node).map caster = own from hEntries node,
    List.getElem?_map, List.getElem?_eq_getElem hPos']
  rfl

end Obfuscation.FE1.OrderHonestState

end
