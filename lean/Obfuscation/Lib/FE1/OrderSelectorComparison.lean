module

public import Obfuscation.Lib.FE1.OrderSelectorAuxiliary
import Obfuscation.Lib.FE1.OrderSelectorSums
import Obfuscation.Lib.FE1.SelectorDigitsLaw
import Obfuscation.Proofs.def_instruction_list
import Obfuscation.Proofs.lem_group_params

/-!
Outside Lean: Lean's `List.get_mem` and monotonicity of natural multiplication.
Checks the bounds on the digit base and private sum for every node
in the selector comparisons of lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o n : ℕ}

theorem orderSelector_links (f : BoundedCircuit I.functionCap I.messageWidth o)
    (x : def_bits I.messageWidth) (hasRoot : 0 < C.levels)
    (indices : MatrixIndices (C.shares I) (C.nativeGenerator I).indexWidth)
    (valid : C.Valid) (shape : C.ValidInstance I)
    (wirings : C.CompiledWirings I) (hwirings : C.wiringsFromIndices I indices = some wirings)
    (old t : Fin C.levels) (hprev : InstructionList.previousLevel t = some old)
    (i : Fin ((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).length) :
    SelectorOrderLinks C.pairing (C.groupIndex I)
      (((publicPlan C I (C.rows I wirings) hasRoot).instructions.incoming t).get i)
      (orderSelectorViewGiven (n := n) f x hasRoot indices t i.val) := by
  let P := publicPlan C I (C.rows I wirings) hasRoot
  let node := (P.instructions.incoming t).get i
  have hP : P.InstructionsCorrect := (def_instruction_list C I valid shape hasRoot wirings).1
  have hincoming : P.instructions.incoming t = (P.instructions.levels old).selectors := by
    simp only [InstructionList.incoming, hprev, Option.elim_some]
  have hnode : node ∈ (P.instructions.levels old).selectors := by
    rw [← hincoming]
    exact List.get_mem _ _
  obtain ⟨src, _, _, hcap, _⟩ := (hP.2.1 old).2.2.2.2.2.2.2.2.2.2 node hnode
  have fits (d : C.pairing.Desc (C.groupIndex I)) (hd : d ∈ (C.pairing.setup (C.groupIndex I)).support) :
      node.digitBase ^ 2 < C.pairing.order (C.groupIndex I) d := by
    have hGroup := (lem_group_params C.implementation C.generator C.compression C.constants I C.groupExponent
      valid.2.1 shape valid.2.2.1).2.2 d hd |>.2.2.1
    rw [← I.routingWidth_eq C.generator C.compression C.constants] at hGroup
    have pos : 0 < node.matchingCap := by
      rw [hcap]
      exact P.descent.schedule.r_pos _ src.2
    have cap : node.matchingCap ≤ C.matrixSide I := by
      rw [hcap]
      exact P.descent.schedule.r_le P.descent.rowsPos P.descent.admissible src.2
    exact (digitBase_bounds pos).2.2.trans_lt ((Nat.mul_le_mul_left 4 cap).trans_lt hGroup)
  refine orderSelectorViewGiven_links f x hasRoot indices wirings hwirings old t hprev i fits ?_
  intro S hPlan hS H sel hs pair
  have hSplan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk := by
    rw [hS]
    exact hPlan
  have hSinstructions : S.plan.InstructionsCorrect := hPlan.symm ▸ hP
  have hin : sel ∈ (S.plan.instructions.levels old).selectors := by
    simpa only [InstructionList.incoming, hprev, Option.elim_some] using hs
  exact H.selectorData_sum_le old t hSplan hSinstructions hin pair

end Obfuscation.FE1

end

