module

public import Obfuscation.Statements.rem_prg_from_hypothesis
import Obfuscation.Lib.SPRG.GeneratorConcrete
import Obfuscation.Lib.SPRG.GeneratorFamily
import Obfuscation.Lib.SPRG.GeneratorStep

/-!
Outside Lean: none.

This file proves `rem:prg-from-hypothesis`.
The three conjuncts supply the concrete XOR comparison, the doubling-step
primitives and the uniformly generated family at every seed length.
-/

@[expose] public section

namespace Obfuscation

theorem rem_prg_from_hypothesis : Statements.rem_prg_from_hypothesis := by
  intro B hB
  refine ⟨?_, ?_, ?_⟩
  · intro e _
    obtain ⟨C⟩ := SPRG.exists_tapePrefixCircuits B hB e
    exact C.concreteXorSupply hB.2.2.2.1
  · intro e he
    obtain ⟨stepBound, processing, hSupply⟩ := Theorem.exists_doublingStep B hB e he
    refine ⟨stepBound, processing, ?_⟩
    intro m h hm hh
    dsimp only
    intro hq hL
    obtain ⟨step, hSize, hEval, hNodes, _, hPunc, hSec⟩ := hSupply m h hm hh hq hL
    refine ⟨step, hSize, hEval, hNodes, ?_, hPunc, hSec⟩
    intro indices root length message j
    let pad := treeExpand (step indices) root length j
    change ((message j ^^ pad) ^^ pad) = message j
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · intro e cS cG he hS hG hRange
    exact Theorem.exists_generatorFamily B hB e cS cG he hS hG hRange

end Obfuscation

end
