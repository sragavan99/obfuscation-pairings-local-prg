module

public import Obfuscation.Lib.FE1.InstructionStates
import Obfuscation.Lib.Bilinear.LayerPositions
import Obfuscation.Lib.Bilinear.ForestStructure
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
Checks the pointer enumeration for the root literals and weighted children
of def:instruction-list.
Outside Lean: Mathlib.Data.List.Nodup (List.nodup_flatMap),
Lean's List.findIdx_getElem and List.mem_range, and
CslibFrontier.Foundations.Data.BitString.Binary (BitString.testBit_equivFin).
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib

private theorem nodup_flatMap_of_tag {A B : Type} {xs : List A} {f : A → List B}
    (hx : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup) (tag : B → A)
    (ht : ∀ a ∈ xs, ∀ b ∈ f a, tag b = a) : (xs.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨hf, hx.imp_of_mem ?_⟩
  intro a b ha hb hne x hxa hxb
  exact hne ((ht a ha x hxa).symm.trans (ht b hb x hxb))

private theorem seedPointer_mem {q shares types nG u a j i : ℕ} (hu : u < shares)
    (ha : a < types) (hj : j < Routing.M q) (hi : i < nG) (sign : Bool) :
    BitPointer.seed u a j i sign ∈ seedPointers q shares types nG := by
  unfold seedPointers
  refine List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, List.mem_flatMap.mpr
    ⟨a, List.mem_range.mpr ha, List.mem_flatMap.mpr
      ⟨j, List.mem_range.mpr hj, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩⟩⟩⟩
  cases sign <;> simp

theorem rootLiterals_mem_seedPointers (q ellP W h S₀ arity nG : ℕ)
    (root : Fin (rootCount q ellP W h S₀ arity)) (i : Fin (6 * arity)) (bit : Fin nG)
    (column : Fin (Routing.M q)) :
    rootLiterals q ellP W h S₀ arity nG root i bit column ∈
      seedPointers q (h + 1) (Sharing.outputTypeCount q ellP W h S₀) nG := by
  unfold rootLiterals
  exact seedPointer_mem (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) bit.isLt _

private def pointerDigits : BitPointer → ℕ × ℕ × ℕ × ℕ
  | .seed a b c d _ => (a, b, c, d)
  | .gridWeight a b c d => (a, b, c, d)
  | .matchingWeight a b c d => (a, b, c, d)

private def seedTag : BitPointer → Bool
  | .seed .. => true
  | _ => false

theorem seedPointers_nodup (q shares types nG : ℕ) : (seedPointers q shares types nG).Nodup := by
  unfold seedPointers
  refine nodup_flatMap_of_tag List.nodup_range ?_ (fun p => (pointerDigits p).1) ?_
  · intro u _
    refine nodup_flatMap_of_tag List.nodup_range ?_ (fun p => (pointerDigits p).2.1) ?_
    · intro a _
      refine nodup_flatMap_of_tag List.nodup_range ?_ (fun p => (pointerDigits p).2.2.1) ?_
      · intro j _
        refine nodup_flatMap_of_tag List.nodup_range ?_ (fun p => (pointerDigits p).2.2.2) ?_
        · intro i _
          simp
        · intro i _ p hp
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl <;> rfl
      · intro j _ p hp
        obtain ⟨i, _, hp⟩ := List.mem_flatMap.mp hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> rfl
    · intro a _ p hp
      obtain ⟨j, _, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨i, _, hp⟩ := List.mem_flatMap.mp hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
  · intro u _ p hp
    obtain ⟨a, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, _, hp⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> rfl


namespace DescentPlan

variable {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)

theorem selectionNode_data {t : ℕ} {node : D.SelectionNode} (hn : node ∈ D.selectionNodes t) :
    (D.nodeAt node).address.level = t ∧ (D.nodeAt node).round = node.2.round ∧
      0 < privateSumCount D.schedule node.2 (D.nodeAddresses node) (D.nodeAt node).shape := by
  unfold selectionNodes at hn
  obtain ⟨i, _, hn⟩ := List.mem_filterMap.mp hn
  dsimp only at hn
  split at hn
  · rename_i hr
    split at hn
    · rename_i hSelect
      cases hn
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hSelect
      exact ⟨hSelect.1, Fin.ext rfl, Nat.pos_of_ne_zero hSelect.2⟩
    · cases hn
  · cases hn

theorem selectionNodes_nodup_indices (t : ℕ) :
    ((D.selectionNodes t).map Prod.fst).Nodup := by
  rw [selectionNodes, List.map_filterMap]
  refine (List.nodup_finRange _).filterMap ?_
  intro i j x hi hj
  have hIndex (l : Fin D.forestShapes.length) (hl : x ∈
      (if hr : (D.forestShapes.get l).round.val < k - 1 then
        let ν : Step k := ⟨_, hr⟩
        if (D.forestShapes.get l).address.level == t &&
          privateSumCount D.schedule ν (D.addresses (D.forestShapes.get l).address.root)
            (D.forestShapes.get l).shape != 0 then some (l, ν) else none
        else none).map Prod.fst) : x = l := by
    split at hl
    · dsimp only at hl
      split at hl
      · simpa only [Option.map_some, Option.mem_def, Option.some.injEq] using hl.symm
      · simp at hl
    · simp at hl
  exact (hIndex i hi).symm.trans (hIndex j hj)

theorem selectionNodes_nodup (t : ℕ) : (D.selectionNodes t).Nodup :=
  (D.selectionNodes_nodup_indices t).of_map _

private theorem mem_selectionNodes {t : ℕ} (i : Fin D.forestShapes.length)
    (hRound : (D.forestShapes.get i).round.val < k - 1)
    (hLevel : (D.forestShapes.get i).address.level = t)
    (hActive : 0 < privateSumCount D.schedule ⟨_, hRound⟩
      (D.addresses (D.forestShapes.get i).address.root) (D.forestShapes.get i).shape) :
    (i, ⟨_, hRound⟩) ∈ D.selectionNodes t := by
  apply List.mem_filterMap.mpr
  refine ⟨i, List.mem_finRange _, ?_⟩
  simp only [dite_eq_left hRound, hLevel, beq_self_eq_true, bne_iff_ne, Bool.true_and]
  exact ite_eq_left (Nat.ne_of_gt hActive)

private theorem mem_nodeGrid (node : D.SelectionNode) (g : SelectorNodeGrid D.schedule node.2
    (D.nodeAddresses node) (D.nodeAt node).shape) : g ∈ D.grids node :=
  grid_mem_gridOrder _

private theorem mem_nodeMatching (node : D.SelectionNode)
    (c : SelectorNodeMatching M D.schedule node.2) : c ∈ D.matchings node := by
  unfold matchings selectorNodeMatchingOrder
  have hc : c.val ∈ (roundPartition (M := M) D.schedule node.2).matchingOrder :=
    List.mem_toFinset.mp c.property
  exact List.mem_map.mpr ⟨⟨c.val, hc⟩, List.mem_attach _ _, Subtype.ext rfl⟩

private theorem probeWeights_parent {parent : ForestNodeShape k M roots pBits}
    (hParent : parent ∈ D.forestShapes)
    (hUnique : (D.forestShapes.map ForestNodeShape.address).Nodup)
    (hr : parent.round.val < k - 1)
    (index : Fin (invocationCount D.schedule (D.addresses parent.address.root) D.rule
      ⟨parent.round.val, hr⟩ parent.shape)) :
    ∃ i : Fin D.forestShapes.length, D.forestShapes.get i = parent ∧
      i.val = D.forestShapes.findIdx (fun node => decide (node.address = parent.address)) ∧
      (i, ⟨parent.round.val, hr⟩) ∈ D.selectionNodes parent.address.level := by
  let pred := fun node : ForestNodeShape k M roots pBits => decide (node.address = parent.address)
  let ordinal := D.forestShapes.findIdx pred
  have hOrd : ordinal < D.forestShapes.length :=
    List.findIdx_lt_length_of_exists ⟨parent, hParent, decide_eq_true rfl⟩
  let i : Fin D.forestShapes.length := ⟨ordinal, hOrd⟩
  have hAddress : (D.forestShapes.get i).address = parent.address := by
    have he := List.findIdx_getElem (p := pred) (w := hOrd)
    exact of_decide_eq_true he
  have hFound : D.forestShapes.get i = parent :=
    (List.inj_on_of_nodup_map hUnique) (List.get_mem ..) hParent hAddress
  have hActive : 0 < privateSumCount D.schedule ⟨parent.round.val, hr⟩
      (D.addresses parent.address.root) parent.shape := by
    by_contra! h
    have hb := index.isLt
    simp [invocationCount, Nat.eq_zero_of_le_zero h] at hb
  have hSelected : (i, ⟨parent.round.val, hr⟩) ∈ D.selectionNodes parent.address.level := by
    have hR : (D.forestShapes.get i).round.val < k - 1 := hFound.symm ▸ hr
    have hL : (D.forestShapes.get i).address.level = parent.address.level :=
      congrArg (fun p => p.address.level) hFound
    have hA : 0 < privateSumCount D.schedule ⟨_, hR⟩
        (D.addresses (D.forestShapes.get i).address.root) (D.forestShapes.get i).shape := by
      simpa only [hFound] using hActive
    have h := D.mem_selectionNodes i hR hL hA
    simpa only [hFound] using h
  exact ⟨i, hFound, rfl, hSelected⟩

theorem probeWeight_bits {parent : ForestNodeShape k M roots pBits}
    (hParent : parent ∈ D.forestShapes)
    (hUnique : (D.forestShapes.map ForestNodeShape.address).Nodup)
    (hr : parent.round.val < k - 1) (ht : parent.address.level < k)
    (index : Fin (invocationCount D.schedule (D.addresses parent.address.root) D.rule
      ⟨parent.round.val, hr⟩ parent.shape)) (gridBit matchingBit : Fin pBits)
    (seeds : List BitPointer) :
    let ν : Step k := ⟨parent.round.val, hr⟩
    let W := fun read => D.probeWeights read parent.address ν parent.shape index
    (∀ g, ProbeProduct (seeds ++ D.weightPointers) 1
      (fun read => intBit ((W read).grid g).val gridBit)) ∧
    (∀ c, ProbeProduct (seeds ++ D.weightPointers) 1
      (fun read => intBit ((W read).matching c).val matchingBit)) := by
  obtain ⟨i, hFound, hOrd, hNode⟩ := D.probeWeights_parent hParent hUnique hr index
  let ν : Step k := ⟨parent.round.val, hr⟩
  let node : D.SelectionNode := (i, ν)
  have hFound' : D.nodeAt node = parent := hFound
  have hAddresses : D.nodeAddresses node = D.addresses parent.address.root := by
    unfold nodeAddresses
    rw [hFound']
  have hInvocation : index.val < invocationCount D.schedule (D.nodeAddresses node) D.rule node.2
      (D.nodeAt node).shape := by simpa only [hAddresses, hFound'] using index.isLt
  constructor
  · intro g
    let rowGrids := selectorNodeGridOrder D.schedule ν (D.addresses parent.address.root) parent.shape
    let p := rowGrids.findIdx fun x => x.code == g.code
    have hGrids : (D.grids node).length = rowGrids.length := by
      unfold rowGrids DescentPlan.grids
      rw [hAddresses, hFound']
    have hGrid : g ∈ rowGrids := grid_mem_gridOrder _
    have hp : p < rowGrids.length := List.findIdx_lt_length_of_exists ⟨g, hGrid, beq_self_eq_true _⟩
    have hMem : BitPointer.gridWeight i.val index.val p gridBit.val ∈ D.weightPointers := by
      unfold weightPointers
      refine List.mem_flatMap.mpr ⟨_, List.mem_range.mpr ht, List.mem_flatMap.mpr
        ⟨node, hNode, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hInvocation, ?_⟩⟩⟩
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (hp.trans_eq hGrids.symm), List.mem_map.mpr
        ⟨gridBit.val, List.mem_range.mpr gridBit.isLt, rfl⟩⟩
    have he : ∀ read, intBit ((D.probeWeights read parent.address ν parent.shape index).grid g).val gridBit =
        if read (.gridWeight i.val index.val p gridBit.val) then 1 else 0 := by
      intro read
      unfold probeWeights intBit
      change (if (BitString.equivFin _ (fun j => read (.gridWeight _ index.val p j.val))).val.testBit
        gridBit.val then (1 : ℤ) else 0) = _
      rw [BitString.testBit_equivFin, hOrd]
    change ProbeProduct _ 1 (fun read => intBit ((D.probeWeights read parent.address ν parent.shape index).grid g).val gridBit)
    rw [show (fun read => intBit ((D.probeWeights read parent.address ν parent.shape index).grid g).val gridBit) = _ from funext he]
    exact ProbeProduct.bit (List.mem_append_right seeds hMem)
  · intro c
    let matchings := selectorNodeMatchingOrder M D.schedule ν
    let p := matchings.findIdx fun x => decide (x = c)
    have hC : c ∈ matchings := D.mem_nodeMatching node c
    have hp : p < matchings.length := List.findIdx_lt_length_of_exists ⟨c, hC, decide_eq_true rfl⟩
    have hMem : BitPointer.matchingWeight i.val index.val p matchingBit.val ∈ D.weightPointers := by
      unfold weightPointers
      refine List.mem_flatMap.mpr ⟨_, List.mem_range.mpr ht, List.mem_flatMap.mpr
        ⟨node, hNode, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hInvocation, ?_⟩⟩⟩
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, List.mem_map.mpr
        ⟨matchingBit.val, List.mem_range.mpr matchingBit.isLt, rfl⟩⟩
    have he : ∀ read, intBit ((D.probeWeights read parent.address ν parent.shape index).matching c).val matchingBit =
        if read (.matchingWeight i.val index.val p matchingBit.val) then 1 else 0 := by
      intro read
      unfold probeWeights intBit
      change (if (BitString.equivFin _ (fun j => read (.matchingWeight _ index.val p j.val))).val.testBit
        matchingBit.val then (1 : ℤ) else 0) = _
      rw [BitString.testBit_equivFin, hOrd]
    change ProbeProduct _ 1 (fun read => intBit ((D.probeWeights read parent.address ν parent.shape index).matching c).val matchingBit)
    rw [show (fun read => intBit ((D.probeWeights read parent.address ν parent.shape index).matching c).val matchingBit) = _ from funext he]
    exact ProbeProduct.bit (List.mem_append_right seeds hMem)

private def invocationPointers (node : D.SelectionNode) (i : ℕ) : List BitPointer :=
  ((List.range (D.grids node).length).flatMap fun g =>
    (List.range pBits).map fun b => .gridWeight node.1.val i g b) ++
  ((List.range (D.matchings node).length).flatMap fun m =>
    (List.range pBits).map fun b => .matchingWeight node.1.val i m b)

private def nodePointers (node : D.SelectionNode) : List BitPointer :=
  (List.range (invocationCount D.schedule (D.nodeAddresses node) D.rule node.2 (D.nodeAt node).shape)).flatMap
    (D.invocationPointers node)

private theorem invocationPointers_data {node : D.SelectionNode} {i : ℕ} {p : BitPointer}
    (hp : p ∈ D.invocationPointers node i) :
    (pointerDigits p).1 = node.1.val ∧ (pointerDigits p).2.1 = i ∧ seedTag p = false := by
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl, rfl, rfl⟩

private theorem nodePointers_data {node : D.SelectionNode} {p : BitPointer}
    (hp : p ∈ D.nodePointers node) : (pointerDigits p).1 = node.1.val ∧ seedTag p = false := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
  have h := D.invocationPointers_data hi
  exact ⟨h.1, h.2.2⟩

private theorem invocationPointers_nodup (node : D.SelectionNode) (i : ℕ) :
    (D.invocationPointers node i).Nodup := by
  unfold invocationPointers
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine nodup_flatMap_of_tag List.nodup_range ?_ (fun p => (pointerDigits p).2.2.1) ?_
    · intro g _
      exact List.nodup_range.map fun _ _ h => BitPointer.gridWeight.inj h |>.2.2.2
    · intro g _ p hp
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
      rfl
  · refine nodup_flatMap_of_tag List.nodup_range ?_ (fun p => (pointerDigits p).2.2.1) ?_
    · intro m _
      exact List.nodup_range.map fun _ _ h => BitPointer.matchingWeight.inj h |>.2.2.2
    · intro m _ p hp
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
      rfl
  · intro p hp q hq he
    subst q
    obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hq
    obtain ⟨j, _, he⟩ := List.mem_map.mp hm
    cases he

private theorem nodePointers_nodup (node : D.SelectionNode) : (D.nodePointers node).Nodup := by
  unfold nodePointers
  exact nodup_flatMap_of_tag List.nodup_range (fun i _ => D.invocationPointers_nodup node i)
    (fun p => (pointerDigits p).2.1) (fun _ _ _ hp => (D.invocationPointers_data hp).2.1)

private theorem levelPointers_nodup (t : ℕ) :
    ((D.selectionNodes t).flatMap D.nodePointers).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun node _ => D.nodePointers_nodup node, ?_⟩
  have hNodup := List.pairwise_map.mp (D.selectionNodes_nodup_indices t)
  refine hNodup.imp ?_
  intro a b hne x ha hb
  exact hne (Fin.ext ((D.nodePointers_data ha).1.symm.trans (D.nodePointers_data hb).1))

theorem weightPointers_nodup : D.weightPointers.Nodup := by
  change ((List.range k).flatMap fun t => (D.selectionNodes t).flatMap D.nodePointers).Nodup
  refine List.nodup_flatMap.mpr ⟨fun t _ => D.levelPointers_nodup t, List.nodup_range.imp ?_⟩
  intro a b hne p ha hb
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.mp ha
  obtain ⟨n', hn', hp'⟩ := List.mem_flatMap.mp hb
  have hNode := Fin.ext ((D.nodePointers_data hp).1.symm.trans (D.nodePointers_data hp').1)
  have hLevel : (D.nodeAt n).address.level = (D.nodeAt n').address.level :=
    congrArg (fun i => (D.forestShapes.get i).address.level) hNode
  exact hne ((D.selectionNode_data hn).1.symm.trans (hLevel.trans (D.selectionNode_data hn').1))

theorem candidates_nodup (q shares types nG : ℕ) :
    (seedPointers q shares types nG ++ D.weightPointers).Nodup := by
  refine List.nodup_append.mpr ⟨seedPointers_nodup .., D.weightPointers_nodup, ?_⟩
  intro p hp q hq he
  subst q
  have hSeed : seedTag p = true := by
    obtain ⟨u, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨a, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, _, hp⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  change p ∈ (List.range k).flatMap (fun t => (D.selectionNodes t).flatMap D.nodePointers) at hq
  obtain ⟨t, _, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨node, _, hq⟩ := List.mem_flatMap.mp hq
  exact Bool.noConfusion (hSeed.symm.trans (D.nodePointers_data hq).2)


end DescentPlan

end Obfuscation.FE1

end
