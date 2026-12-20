module

public import Obfuscation.Defs.Compiler.Circuits

namespace Obfuscation.CompilerSanity

open Cslib.Circuits Cslib.Crypto Compiler

private abbrev wiredGenerator : def_gen 2 where
  wiringWidth := 1
  sampleWiring := ⟨1, Circuit.id Boolean.signature 1⟩
  step := Circuit.wiring Boolean.signature ![1, 2, 0, 1]

example : GenBounded wiredGenerator 4 ∧ ¬ GenBounded wiredGenerator 3 := by
  unfold GenBounded
  decide

example : wiredGenerator.sampleWiring.run Fin.elim0 ![true] ⟨0, by decide⟩ = true := by decide

private def wiringTest : def_circuit 5 1 :=
  ((Formula.input 0).xor (Formula.input 3)).toCircuit

private theorem wiringTest_real_eval :
    ∀ (r : def_bits 1) (z : def_bits 2),
      let wiring := wiredGenerator.sampleWiring.run Fin.elim0 r
      evalCircuit wiringTest
        (bitsAppend wiring (evalCircuit wiredGenerator.step (bitsAppend wiring z))) 0 = false := by
  decide

/-- The output copies the wiring at a fixed position on every real draw. An independent
uniform output can disagree with the sampled wiring at that position. -/
example : ¬ def_gen_secure wiredGenerator (circuitSize wiringTest) 0 := by
  intro h
  have hgap : def_adv wiringTest (GenReal wiredGenerator) (GenIdeal wiredGenerator) ≤ 0 :=
    h wiringTest (le_refl _)
  have hreal : testGame wiringTest (GenReal wiredGenerator) = PMF.pure false := by
    unfold testGame GenReal
    rw [PMF.map_bind]
    calc
      _ = (uniformBits 1).bind (fun _ => PMF.pure false) := by
        apply congrArg ((uniformBits 1).bind)
        funext r
        rw [PMF.map_comp]
        simp only [Function.comp_def]
        have hmap : _ = Function.const (def_bits 2) false := funext (wiringTest_real_eval r)
        rw [hmap, PMF.map_const]
      _ = _ := PMF.bind_const _ _
  have hideal : true ∈ (testGame wiringTest (GenIdeal wiredGenerator)).support := by
    unfold testGame GenIdeal
    rw [PMF.map_bind, PMF.mem_support_bind_iff]
    refine ⟨![false], ?_, ?_⟩
    · simp [uniformBits, Cslib.Probability.PMF.uniformOfFintype]
    rw [PMF.map_comp, PMF.mem_support_map_iff]
    refine ⟨![false, false, true, false], ?_, by decide⟩
    simp [uniformBits, Cslib.Probability.PMF.uniformOfFintype]
  unfold def_adv at hgap
  rw [hreal, Game.advantage_pure_false_left] at hgap
  have hz := (ENNReal.toNNReal_eq_zero_iff _).mp (le_antisymm hgap zero_le)
  exact ((PMF.mem_support_iff _ _).mp hideal) (hz.resolve_right (PMF.apply_ne_top _ _))

private def wiredTree : TapeKey 2 1 2 :=
  TapeKey.regular ![true, false] ![![true], ![false], ![true]]

private def wiredPuncture : TapeKey 2 1 2 :=
  wiredTree.puncture wiredGenerator ![false, false] rfl

-- At depth one, the first disagreement must use the second saved sibling and then the
-- final sampled wiring. The first and second siblings are distinct.
set_option maxRecDepth 4096 in
example : ∀ j : Fin 4,
    evalCircuit (wiredPuncture.circuit wiredGenerator 4) ![false, true] j =
      ![false, true, true, false] j ∧
    evalCircuit (wiredTree.circuit wiredGenerator 4) ![false, true] j =
      ![false, true, true, false] j := by
  decide

set_option maxRecDepth 4096 in
example : wiredPuncture.root = (fun _ => false) ∧
    (∀ j : Fin 4, evalCircuit (wiredPuncture.circuit wiredGenerator 4) ![false, false] j = false) := by
  decide

end Obfuscation.CompilerSanity
