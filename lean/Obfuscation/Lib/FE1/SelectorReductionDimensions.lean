module

public import Obfuscation.Lib.FE1.SelectorContinuationCircuit
public import Obfuscation.Lib.FE1.PublicWorkSizes
import Mathlib.Tactic.Ring

/-!
Checks that the public key column count bounds the dimensions of all
incoming selectors and their serialized row challenges.
Outside Lean: Mathlib's finite cardinalities and natural arithmetic,
and Lean's list sums and membership equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {C : Configuration} {I : Instance} {o : ℕ}

theorem selectorNodeSlot_card (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) :
    Fintype.card (SelectorNodeSlot F κ node) = node.outputCount F κ := by
  simp only [SelectorNodeSlot, SelectorOutputSlot, SelectorGuess, SelectorDigit, SelectorPayloadBit,
    Fintype.card_prod, Fintype.card_fin, SelectionInstructions.outputCount, selectorKeyColumnCount,
    SelectionInstructions.triples]
  ring

private theorem selectorPayloadLength_pos (F : def_pairing) (κ : ℕ) :
    0 < SelectorPayloadLength F κ := by
  change 0 < selectorPayloadLength (F.elementLength .one κ) (F.elementLength .two κ)
  unfold selectorPayloadLength Bilinear.payloadLength
  omega

private theorem incomingOutputSum_le (S : SetupPlan C I o) (t : Fin C.levels) :
    ((S.plan.instructions.incoming t).map (fun node => node.outputCount C.pairing (C.groupIndex I))).sum ≤
      S.plan.columns t := by
  by_cases ht : t.val = 0
  · simp [InstructionList.incoming, InstructionList.previousLevel, ht]
  · exact Nat.le_of_eq (by simp only [PublicPlan.columns, InstructionList.columns,
      InstructionList.keyColumnCount, ht, ite_false])

private theorem outputCount_pos (F : def_pairing) (κ : ℕ) (node : SelectionInstructions)
    (active : 0 < node.triples) : 0 < node.outputCount F κ := by
  unfold SelectionInstructions.outputCount selectorKeyColumnCount
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (selectorPayloadLength_pos F κ)) active)
    (Nat.pow_pos (Nat.two_pow_pos _))

private theorem rowWidth_le_outputCount (F : def_pairing) (κ : ℕ) (node : SelectionInstructions)
    (active : 0 < node.triples) :
    SelectorRowWidth node.matchingCap (Fin node.matchings) ≤ node.outputCount F κ := by
  have hg : 1 ≤ node.grids := Nat.pos_of_mul_pos_right active
  have hm : node.matchings ≤ node.triples := by
    simpa only [SelectionInstructions.triples, Nat.one_mul] using Nat.mul_le_mul_right node.matchings hg
  have hd : 1 ≤ node.digitBase := Nat.two_pow_pos _
  have hdd : node.digitBase ≤ node.digitBase ^ 2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left node.digitBase hd
  have hp : 1 ≤ 2 * SelectorPayloadLength F κ := Nat.mul_pos (by decide) (selectorPayloadLength_pos F κ)
  have hz : node.triples ≤ 2 * SelectorPayloadLength F κ * node.triples := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right node.triples hp
  simpa only [SelectorRowWidth, Fintype.card_fin, SelectionInstructions.outputCount, selectorKeyColumnCount] using
    Nat.mul_le_mul (hm.trans hz) hdd

private theorem digitWidth_le_rowWidth (node : SelectionInstructions) (active : 0 < node.triples) :
    node.digitWidth ≤ SelectorRowWidth node.matchingCap (Fin node.matchings) := by
  have hm : 1 ≤ node.matchings := Nat.pos_of_mul_pos_left active
  have hd : node.digitWidth ≤ node.digitBase := Nat.le_of_lt Nat.lt_two_pow_self
  exact hd.trans (by
    simpa only [SelectorRowWidth, Fintype.card_fin, Nat.one_mul] using
      Nat.mul_le_mul_right node.digitBase hm)

/-- The number of incoming selector nodes and each relevant node dimension are bounded
by the number of public key columns at that level. -/
theorem SetupPlan.selectorDimensions_le_columns (S : SetupPlan C I o)
    (correct : S.plan.InstructionsCorrect) (t : Fin C.levels) :
    let nodes := S.plan.instructions.incoming t
    nodes.length ≤ S.plan.columns t ∧ ∀ node ∈ nodes,
      Fintype.card (SelectorNodeSlot C.pairing (C.groupIndex I) node) ≤ S.plan.columns t ∧
      SelectorRowWidth node.matchingCap (Fin node.matchings) ≤ S.plan.columns t ∧
      node.digitWidth ≤ S.plan.columns t := by
  intro nodes
  let F := C.pairing
  let κ := C.groupIndex I
  have active (node : SelectionInstructions) (h : node ∈ nodes) : 0 < node.triples :=
    S.plan.instructions.incoming_triples_pos correct.selectors_triples_pos t node h
  have cap := incomingOutputSum_le S t
  constructor
  · calc
      nodes.length = (nodes.map fun _ => (1 : ℕ)).sum := by simp
      _ ≤ (nodes.map fun node => node.outputCount F κ).sum :=
        List.sum_le_sum fun node h => outputCount_pos F κ node (active node h)
      _ ≤ _ := cap
  · intro node hNode
    have count : node.outputCount F κ ≤ S.plan.columns t :=
      (List.le_sum_of_mem (List.mem_map_of_mem hNode)).trans cap
    have row := (rowWidth_le_outputCount F κ node (active node hNode)).trans count
    exact ⟨(selectorNodeSlot_card F κ node).le.trans count, row,
      (digitWidth_le_rowWidth node (active node hNode)).trans row⟩

end Obfuscation.FE1

end
