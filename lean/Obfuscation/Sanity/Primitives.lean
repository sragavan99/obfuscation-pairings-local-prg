module

public import Obfuscation.Defs.Primitives

namespace Obfuscation.Sanity

open Cslib.Circuits Cslib.Crypto
open scoped ENNReal NNReal

private def twoChildren : def_prg 1 :=
  (constBitCircuit 1 false).append (constBitCircuit 1 true)

-- def:prg. One seed produces its two ordered output bits.
example : List.ofFn (prgGenerator twoChildren (fun _ => true)) = [false, true] := by decide

-- The same public generator output with either seed cannot match uniform.
private def leftTest : def_circuit (2 * 1) 1 :=
  Circuit.wiring Boolean.signature (fun _ => 0)

example : ¬PRGSecure twoChildren 4 0 := by
  intro h
  have gap := h leftTest (by change circuitSize leftTest ≤ 4; decide)
  have hnonzero : def_adv leftTest
      ((uniformBits 1).map (evalCircuit twoChildren)) (uniformBits (2 * 1)) ≠ 0 := by
    unfold def_adv
    rw [Game.advantage_comm]
    have hz : testGame leftTest ((uniformBits 1).map (evalCircuit twoChildren)) = PMF.pure false := by
      rw [testGame, PMF.map_comp]
      exact PMF.map_const _ _
    rw [hz, Game.advantage_pure_false]
    intro hzero
    have htop : true ∈ (testGame leftTest (uniformBits (2 * 1))).support := by
      apply (PMF.mem_support_map_iff _ _ _).mpr
      refine ⟨(fun _ => true), ?_, rfl⟩
      simp [uniformBits, PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
    have hmass := (PMF.mem_support_iff _ _).mp htop
    apply hmass
    have hfinite := (testGame leftTest (uniformBits (2 * 1))).apply_ne_top true
    have hcoe := congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) hzero
    simpa only [Game.succProbability, ENNReal.coe_toNNReal hfinite, ENNReal.coe_zero] using hcoe
  exact hnonzero (le_antisymm gap zero_le)

private def hole : def_bits 1 := fun _ => true
private def other : def_bits 1 := fun _ => false
private def root : def_bits 1 := fun _ => true

-- def:tree. The right branch yields the second half, and expansion lists the left half first.
example : def_tree twoChildren root hole 0 = true ∧
    List.ofFn (treeExpand twoChildren root 2) = [false, true] := by decide

-- Three requested bits require four leaves. A floor depth would pad the third bit with zero.
private def ones : def_prg 1 :=
  (constBitCircuit 1 true).append (constBitCircuit 1 true)

example : treeExpansionDepth 1 3 = 2 ∧
    List.ofFn (treeExpand ones root 3) = [true, true, true] := by decide

-- A punctured evaluator still recovers the sibling, while the hole returns none.
example : treeEvalPunc twoChildren (treePuncture twoChildren root hole) other =
    some (def_tree twoChildren root other) := by decide

example : treeEvalPunc twoChildren (treePuncture twoChildren root hole) hole = none := by decide

end Obfuscation.Sanity
