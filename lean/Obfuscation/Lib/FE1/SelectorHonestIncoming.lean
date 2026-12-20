module

public import Obfuscation.Lib.FE1.SelectorHonestCircuit
import Obfuscation.Lib.FE1.OrderQuadCodec

/-!
Checks that the live repaired selector circuits compute the native incoming scalar lists,
including the public concatenation order and the zero default for an out-of-range index.
Outside Lean: Lean's `List.map_flatMap`, `List.map_map`, and `List.getElem?_map`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {α : Type} {n κ ell : ℕ} {F : def_pairing} {src : α → def_bits n}

/-- Everything in the incoming selector lists that may be fixed before the receiving description. -/
structure SelectorHonestAdvice (F : def_pairing) (κ ell : ℕ) (node : SelectionInstructions) where
  old : F.Desc κ
  words : SelectorDrawWords F κ node.matchingCap ell (Fin node.grids) (Fin node.matchings)
  base : node.Omission → QuadOmitted F κ old
  row : Fin 2 → F.Scalar κ old

namespace SelectorHonestAdvice

variable {node : SelectionInstructions} (advice : SelectorHonestAdvice F κ ell node)

/-- Read this node's scalar list entries at the receiving description. -/
def entries (next : F.Desc κ) : List (F.Scalar κ next) × List (F.Scalar κ next) :=
  selectorEntries (advice.words.toCoins advice.old next) advice.base advice.row
    (List.finRange node.grids) (List.finRange node.matchings)

private abbrev LeftSlot (F : def_pairing) (κ : ℕ) :=
  Σ node : SelectionInstructions, SelectorLeftSlot F κ node.matchingCap (Fin node.grids) (Fin node.matchings)

private abbrev RightSlot (F : def_pairing) (κ : ℕ) :=
  Σ node : SelectionInstructions, SelectorRightSlot F κ node.matchingCap (Fin node.grids) (Fin node.matchings)

private def leftSlots (F : def_pairing) (κ : ℕ) (nodes : List SelectionInstructions) : List (LeftSlot F κ) :=
  nodes.flatMap fun node => (node.leftOrder F κ).map (Sigma.mk node)

private def rightSlots (F : def_pairing) (κ : ℕ) (nodes : List SelectionInstructions) : List (RightSlot F κ) :=
  nodes.flatMap fun node => (node.rightOrder F κ).map (Sigma.mk node)

/-- Assemble the two lists in the native instruction order. -/
def incoming (next : F.Desc κ) (nodes : List SelectionInstructions) (advice : ∀ node, SelectorHonestAdvice F κ ell node) :
    List (F.Scalar κ next) × List (F.Scalar κ next) :=
  (nodes.flatMap (fun node => ((advice node).entries next).1),
    nodes.flatMap (fun node => ((advice node).entries next).2))

private def leftValue (next : F.Desc κ) (advice : ∀ node, SelectorHonestAdvice F κ ell node)
    (slot : LeftSlot F κ) : F.Scalar κ next :=
  let data := advice slot.1
  selectorLeftValue (data.words.toCoins data.old next) data.base data.row slot.2

private def rightValue (next : F.Desc κ) (advice : ∀ node, SelectorHonestAdvice F κ ell node)
    (slot : RightSlot F κ) : F.Scalar κ next :=
  let data := advice slot.1
  selectorRightValue (data.words.toCoins data.old next) data.row slot.2

private theorem incomingLeft_eq_map (next : F.Desc κ) (nodes : List SelectionInstructions)
    (advice : ∀ node, SelectorHonestAdvice F κ ell node) :
    (incoming next nodes advice).1 = (leftSlots F κ nodes).map (leftValue next advice) := by
  simp only [incoming, leftSlots, List.map_flatMap, List.map_map]
  rfl

private theorem incomingRight_eq_map (next : F.Desc κ) (nodes : List SelectionInstructions)
    (advice : ∀ node, SelectorHonestAdvice F κ ell node) :
    (incoming next nodes advice).2 = (rightSlots F κ nodes).map (rightValue next advice) := by
  simp only [incoming, rightSlots, List.map_flatMap, List.map_map]
  rfl

/-- A common width budget for all selector entries in a receiving level. -/
def incomingEntryCost (F : def_pairing) (κ ell : ℕ) (nodes : List SelectionInstructions) : ℕ :=
  (nodes.map (fun node => SelectorHonestCircuit.listEntryCost F κ node.matchingCap ell)).sum

private theorem leftMem {nodes : List SelectionInstructions} {slot : LeftSlot F κ}
    (h : slot ∈ leftSlots F κ nodes) : slot.1 ∈ nodes := by
  obtain ⟨node, hnode, hslot⟩ := List.mem_flatMap.mp h
  obtain ⟨raw, _, he⟩ := List.mem_map.mp hslot
  exact congrArg Sigma.fst he ▸ hnode

private theorem rightMem {nodes : List SelectionInstructions} {slot : RightSlot F κ}
    (h : slot ∈ rightSlots F κ nodes) : slot.1 ∈ nodes := by
  obtain ⟨node, hnode, hslot⟩ := List.mem_flatMap.mp h
  obtain ⟨raw, _, he⟩ := List.mem_map.mp hslot
  exact congrArg Sigma.fst he ▸ hnode

/-- Read an arbitrary left position, using zero when it is outside the concatenation. -/
theorem incomingLeft_computes (K : QuadProcessor F κ src) (nodes : List SelectionInstructions)
    (advice : ∀ node, SelectorHonestAdvice F κ ell node) (j : ℕ) :
    K.ScalarComputes (fun x => (incoming (K.desc x) nodes advice).1[j]?.getD 0) (incomingEntryCost F κ ell nodes) := by
  cases h : (leftSlots F κ nodes)[j]? with
  | none =>
    refine (K.scalarZero.budget (Nat.zero_le (incomingEntryCost F κ ell nodes))).eq_output ?_
    intro x
    dsimp only
    rw [incomingLeft_eq_map, List.getElem?_map, h]
    rfl
  | some slot =>
    let d := advice slot.1
    have hMem : slot.1 ∈ nodes := leftMem (List.mem_of_getElem? h)
    have hCost : SelectorHonestCircuit.listEntryCost F κ slot.1.matchingCap ell ≤ incomingEntryCost F κ ell nodes :=
      List.le_sum_of_mem (List.mem_map_of_mem hMem)
    refine ((SelectorHonestCircuit.left K d.old d.words d.base d.row slot.2).budget hCost).eq_output ?_
    intro x
    dsimp only
    rw [incomingLeft_eq_map, List.getElem?_map, h]
    rfl

/-- Read an arbitrary right position, using zero when it is outside the concatenation. -/
theorem incomingRight_computes (K : QuadProcessor F κ src) (nodes : List SelectionInstructions)
    (advice : ∀ node, SelectorHonestAdvice F κ ell node) (j : ℕ) :
    K.ScalarComputes (fun x => (incoming (K.desc x) nodes advice).2[j]?.getD 0) (incomingEntryCost F κ ell nodes) := by
  cases h : (rightSlots F κ nodes)[j]? with
  | none =>
    refine (K.scalarZero.budget (Nat.zero_le (incomingEntryCost F κ ell nodes))).eq_output ?_
    intro x
    dsimp only
    rw [incomingRight_eq_map, List.getElem?_map, h]
    rfl
  | some slot =>
    let d := advice slot.1
    have hMem : slot.1 ∈ nodes := rightMem (List.mem_of_getElem? h)
    have hCost : SelectorHonestCircuit.listEntryCost F κ slot.1.matchingCap ell ≤ incomingEntryCost F κ ell nodes :=
      List.le_sum_of_mem (List.mem_map_of_mem hMem)
    refine ((SelectorHonestCircuit.right K d.old d.words d.row slot.2).budget hCost).eq_output ?_
    intro x
    dsimp only
    rw [incomingRight_eq_map, List.getElem?_map, h]
    rfl

end SelectorHonestAdvice

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}

/-- The native state supplies the earlier description, fixed tape words, and the old row and shares. -/
def selectorHonestAdvice (H : OrderHonestState S) (old next : Fin C.levels) (node : SelectionInstructions) :
    SelectorHonestAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) node :=
  let data := H.selectorData old next node
  ⟨data.old, node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape,
    data.base, data.row⟩

/-- The fixed-data circuits read precisely the selector extras of native encryption. -/
theorem incoming_toCoins (H : OrderHonestState S) (old next : Fin C.levels)
    (previous : InstructionList.previousLevel next = some old) :
    let entries := H.encryption.incoming next
    (entries.1.map fun a => (a.val : C.pairing.Scalar (C.groupIndex I) (S.groups next)),
      entries.2.map fun a => (a.val : C.pairing.Scalar (C.groupIndex I) (S.groups next))) =
    SelectorHonestAdvice.incoming (S.groups next) (S.plan.instructions.levels old).selectors
      (H.selectorHonestAdvice old next) := by
  let castScalar := fun a : (H.encryption.pk.quad next).group.Scalar =>
    (a.val : C.pairing.Scalar (C.groupIndex I) (S.groups next))
  let nodes := (S.plan.instructions.levels old).selectors
  have same : H.encryption.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  have localEq (node : SelectionInstructions) :
      let e := H.encryption.selectorEntriesAt old next node
      (e.1.map castScalar, e.2.map castScalar) = (H.selectorHonestAdvice old next node).entries (S.groups next) :=
    H.selectorEntriesAt_toCoins old next node
  dsimp only
  unfold EncryptionState.incoming
  rw [previous, Option.elim_some]
  change (((H.encryption.pk.instructions.levels old).selectors.map (H.encryption.selectorEntriesAt old next))
      |>.flatMap Prod.fst |>.map castScalar,
    ((H.encryption.pk.instructions.levels old).selectors.map (H.encryption.selectorEntriesAt old next))
      |>.flatMap Prod.snd |>.map castScalar) = _
  have hnodes : (H.encryption.pk.instructions.levels old).selectors = nodes :=
    congrArg (fun instructions => (instructions.levels old).selectors) same
  rw [hnodes]
  simp only [List.flatMap_map, List.map_flatMap, SelectorHonestAdvice.incoming]
  exact Prod.ext (congrArg (fun f => nodes.flatMap f) (funext fun node => congrArg Prod.fst (localEq node)))
    (congrArg (fun f => nodes.flatMap f) (funext fun node => congrArg Prod.snd (localEq node)))

private theorem nativeScalarBit_cast (H : OrderHonestState S) (t : Fin C.levels) (bit : Bool) :
    (((if bit then 1 else 0 : (H.encryption.pk.quad t).group.Scalar).val : ℕ) :
      C.pairing.Scalar (C.groupIndex I) (S.groups t)) = selectorBitValue bit := by
  have hOrder : (H.encryption.pk.quad t).group.order ≠ 1 := by
    rw [H.encodedGroup_eq t, EncodedGroup.ofDescription_order]
    exact Nat.ne_of_gt ((C.pairing.orderFloor_ge_two _).trans (C.pairing.orderFloor_le _ _))
  cases bit
  · simp [selectorBitValue]
  · simp [selectorBitValue, ZMod.val_one'' hOrder]

private theorem mapLookupScalar {m : ℕ} (xs : List (ZMod m)) (j : ℕ) (d : C.pairing.Desc (C.groupIndex I)) :
    ((xs[j]?.getD 0).val : C.pairing.Scalar (C.groupIndex I) d) =
      (xs.map fun a => (a.val : C.pairing.Scalar (C.groupIndex I) d))[j]?.getD 0 := by
  rw [List.getElem?_map]
  cases xs[j]? <;> simp

/-- At a positive level, the first quadratic input reads a public product or the incoming scalar. -/
theorem positiveQuadDataLeft (H : OrderHonestState S) (old next : Fin C.levels)
    (previous : InstructionList.previousLevel next = some old) (i : Fin (S.plan.firstWidth next)) :
    let base := (S.plan.instructions.levels next).first
    let extras := SelectorHonestAdvice.incoming (S.groups next) (S.plan.instructions.levels old).selectors
      (H.selectorHonestAdvice old next)
    (H.quadData next).z₁ i = match base[i.val]? with
      | some product => selectorBitValue (product.value H.encryption.readPointer)
      | none => extras.1[i.val - base.size]?.getD 0 := by
  have positive : next.val ≠ 0 := by
    intro h
    simp [InstructionList.previousLevel, h] at previous
  let base := (S.plan.instructions.levels next).first
  let nativeExtras := (H.encryption.incoming next).1
  have instructions : H.encryption.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  have e₁ := congrArg Prod.fst (H.incoming_toCoins old next previous)
  change _ = match base[i.val]? with | some p => _ | none => _
  unfold quadData EncryptionState.firstList
  dsimp only
  simp only [Fin.val_cast, positive, ite_false, instructions]
  change ((match base[i.val]? with
    | some product => if product.value H.encryption.readPointer then 1 else 0
    | none => nativeExtras.toArray[i.val - base.size]?.getD 0).val : C.pairing.Scalar (C.groupIndex I) (S.groups next)) = _
  cases h : base[i.val]? with
  | none =>
    change ((nativeExtras.toArray[i.val - base.size]?.getD 0).val : C.pairing.Scalar (C.groupIndex I) (S.groups next)) = _
    rw [List.getElem?_toArray, mapLookupScalar]
    exact congrArg (fun xs : List (C.pairing.Scalar (C.groupIndex I) (S.groups next)) =>
      xs[i.val - base.size]?.getD 0) e₁
  | some product => exact nativeScalarBit_cast H next (product.value H.encryption.readPointer)

/-- The second quadratic input also allows private-sum slots that are omitted from the ciphertext. -/
theorem quadDataRight_withIncoming (H : OrderHonestState S) (old next : Fin C.levels)
    (previous : InstructionList.previousLevel next = some old) (i : Fin (S.plan.secondWidth next)) :
    let base := (S.plan.instructions.levels next).second
    let extras := SelectorHonestAdvice.incoming (S.groups next) (S.plan.instructions.levels old).selectors
      (H.selectorHonestAdvice old next)
    (H.quadData next).z₂ i = match base[i.val]? with
      | some (some product) => selectorBitValue (product.value H.encryption.readPointer)
      | some none => (H.privateSums next i : C.pairing.Scalar (C.groupIndex I) (S.groups next))
      | none => extras.2[i.val - base.size]?.getD 0 := by
  let base := (S.plan.instructions.levels next).second
  let nativeExtras := (H.encryption.incoming next).2
  have instructions : H.encryption.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  have e₂ := congrArg Prod.snd (H.incoming_toCoins old next previous)
  change _ = match base[i.val]? with | some (some p) => _ | some none => _ | none => _
  unfold quadData EncryptionState.secondList
  dsimp only
  simp only [Fin.val_cast, instructions]
  change (match (match base[i.val]? with
    | some entry => entry.map fun (product : BitProduct) => if product.value H.encryption.readPointer then 1 else 0
    | none => some (nativeExtras.toArray[i.val - base.size]?.getD 0) : Option (H.encryption.pk.quad next).group.Scalar) with
    | some z => (z.val : C.pairing.Scalar (C.groupIndex I) (S.groups next))
    | none => H.privateSums next i) = _
  cases h : base[i.val]? with
  | none =>
    change ((nativeExtras.toArray[i.val - base.size]?.getD 0).val : C.pairing.Scalar (C.groupIndex I) (S.groups next)) = _
    rw [List.getElem?_toArray, mapLookupScalar]
    exact congrArg (fun xs : List (C.pairing.Scalar (C.groupIndex I) (S.groups next)) =>
      xs[i.val - base.size]?.getD 0) e₂
  | some entry =>
    cases entry with
    | none => rfl
    | some product => exact nativeScalarBit_cast H next (product.value H.encryption.readPointer)

end OrderHonestState

end Obfuscation.FE1

end
