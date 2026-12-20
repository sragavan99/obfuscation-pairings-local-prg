module

public import Obfuscation.Statements.lem_two_stage
public import Obfuscation.Lib.CircuitSize

@[expose] public section

namespace Obfuscation

open Cslib.Circuits Cslib.Crypto
open scoped NNReal

theorem lem_two_stage : Statements.lem_two_stage := by
  intro AdmissiblePair a m t stage view D hD
  have mixtureBound (eps : ℝ≥0)
      (h : ∀ output : AdmissiblePair × def_bits a, def_adv D (fixedStageView view output.1 output.2 false)
        (fixedStageView view output.1 output.2 true) ≤ eps) :
      def_adv D (twoStageView stage view false) (twoStageView stage view true) ≤ eps := by
    unfold def_adv testGame twoStageView
    rw [PMF.map_bind, PMF.map_bind]
    exact Game.advantage_bind_le_of_support stage _ _ (fun output _ => h output)
  constructor
  · apply mixtureBound
    have bounded : BddAbove (Set.range fun output : AdmissiblePair × def_bits a =>
        def_adv D (fixedStageView view output.1 output.2 false)
          (fixedStageView view output.1 output.2 true)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨output, rfl⟩
      exact Game.advantage_le_one _ _
    exact fun output => le_csSup bounded (Set.mem_range_self output)
  · intro eps h
    apply mixtureBound
    rintro ⟨pair, state⟩
    let hardwire : def_circuit m (a + m) :=
      (Circuit.pi fun j => constBitCircuit m (state j)).append (Circuit.id Boolean.signature m)
    have cost : def_test t (D.comp hardwire) := by
      unfold def_test at hD ⊢
      have hcost : circuitGateCost hardwire = a := by simp [hardwire]
      simp only [circuitSize_eq_ports_add_gateCost, circuitGateCost_comp, hcost] at hD ⊢
      omega
    have evalHardwire (x : def_bits m) : evalCircuit hardwire x = bitsAppend state x := by
      simp [hardwire]
    have games (X : BitLaw m) :
        testGame D (X.map (bitsAppend state)) = testGame (D.comp hardwire) X := by
      simp only [testGame, PMF.map_comp, Function.comp_def, Circuit.eval_comp]
      congr 1
      funext x
      exact congrArg (fun word => evalCircuit D word 0) (evalHardwire x).symm
    simpa only [def_adv, fixedStageView, games] using h pair (D.comp hardwire) cost

end Obfuscation

end
