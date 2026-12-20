module

public import Obfuscation.Lib.FE1.SchemeSetupFacts
import Obfuscation.Lib.FE1.OrderSelectorJoins
import Obfuscation.Lib.FE1.OrderNativeEndpoint
import Obfuscation.Lib.FE1.OrderRootInput
import Obfuscation.Lib.FE1.OrderRootLaw
import Obfuscation.Lib.FE1.PublicWorkSetup
import Obfuscation.Lib.FE1.RoutedLayout
import Obfuscation.Proofs.lem_group_params
import Obfuscation.Proofs.lem_dims

/-!
Outside Lean: cslib-frontier's `Circuit.ofCode_code`, `PMF.mem_support_pi_iff`, and
`PMF.mem_support_uniformOfFintype`; Mathlib's `PMF.mem_support_map_iff`, `Real.sq_sqrt`,
and `pow_le_pow_left₀`.
Checks that every setup tape yields the required wiring arity and group-order bounds, and that the selected layout evaluates the source circuit.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Cslib.Circuits

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem indicesFromTape_supported (bits : def_bits (C.indexTapeWidth I)) :
    C.indicesFromTape I bits ∈ (orderIndexLaw C I).support := by
  unfold orderIndexLaw
  apply (PMF.mem_support_pi_iff _ _).mpr
  intro u
  unfold Configuration.indicesFromTape SPRG.AtLength.indexLaw
  change _ ∈ ((uniformBits (C.nativeGenerator I).idSampler.coins).map
    ((C.nativeGenerator I).idSampler.run Fin.elim0)).support
  apply (PMF.mem_support_map_iff _ _ _).mpr
  exact ⟨Cslib.BitString.block bits u, PMF.mem_support_uniformOfFintype _, rfl⟩

private theorem groupsOnTape_supported (valid : C.Valid)
    (bits : Fin C.levels → def_bits (C.groupTapeWidth I)) (t : Fin C.levels) :
    groupsOnTape C.implementation C.levels (C.groupIndex I) bits t ∈
      (C.pairing.setup (C.groupIndex I)).support := by
  rw [← valid.2.1.2.2.2.1 (C.groupIndex I)]
  apply (PMF.mem_support_map_iff _ _ _).mpr
  exact ⟨bits t, PMF.mem_support_uniformOfFintype _, rfl⟩

theorem prepared_rows_and_groups (valid : C.Valid) (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool) {S : SetupPlan C I o}
    (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S) :
    (∀ u i, (C.rows I S.wirings u i).arity = C.generator.arity) ∧
      ∀ t, 4 * C.matrixSide I < C.pairing.order (C.groupIndex I) (S.groups t) ∧
        C.pairing.order (C.groupIndex I) (S.groups t) < 2 ^ C.orderBits I := by
  let indices := C.indicesFromTape I (tapeWord (C.indexTapeWidth I) 0 tape)
  let groupBits := fun t : Fin C.levels => tapeWord (C.groupTapeWidth I)
    (C.indexTapeWidth I + t.val * C.groupTapeWidth I) tape
  let groups := groupsOnTape C.implementation C.levels (C.groupIndex I) groupBits
  obtain ⟨wirings, wired⟩ := C.wiringsFromIndices_some I shape indices
  have hk := C.levels_pos valid
  have core : prepareSetupFromPublic C I o f hk wirings groups = some S := by
    simp only [prepareSetup, Universal.readProgramCode_def_code, Circuit.ofCode_code,
      bind, Option.bind_some, dite_eq_left f.property, dite_eq_left hk,
      Configuration.wiringsFromIndexTape] at prepared
    change ((C.wiringsFromIndices I indices).bind fun w =>
      prepareSetupFromPublic C I o f hk w groups) = some S at prepared
    simpa only [wired, Option.bind_some] using prepared
  have hWirings := prepareSetupFromPublic_wirings f hk wirings groups S core
  have hGroups := (prepareSetupFromPublic_plan_groups f hk wirings groups S core).2
  constructor
  · rw [hWirings]
    exact rowsArity_of_indices indices (indicesFromTape_supported _) wirings wired
      (C.matrixFits I shape) valid
  · intro t
    rw [hGroups, show C.matrixSide I = I.matrixWidth C.generator C.compression C.constants
      from I.routingWidth_eq C.generator C.compression C.constants]
    exact (lem_group_params C.implementation C.generator C.compression C.constants I C.groupExponent
      valid.2.1 shape valid.2.2.1).2.2 _ (groupsOnTape_supported valid groupBits t) |>.2.2

private theorem matrixSide_sq_ge_sixteen_mul_cap (shape : C.ValidInstance I) :
    16 * I.functionCap ≤ (C.matrixSide I) ^ 2 := by
  have hWidth := (lem_dims C.generator C.compression C.constants I shape).1
  rw [← I.routingWidth_eq] at hWidth
  have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 * Real.sqrt I.functionCap by positivity) hWidth 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h
  norm_num at h
  exact_mod_cast h

theorem gridLog_pos_of_shape (shape : C.ValidInstance I) : 0 < C.gridLog I := by
  have hCapacity := matrixSide_sq_ge_sixteen_mul_cap shape
  by_contra! h
  have hz : C.gridLog I = 0 := Nat.eq_zero_of_le_zero h
  change 16 * I.functionCap ≤ (Routing.M (C.gridLog I)) ^ 2 at hCapacity
  rw [hz] at hCapacity
  have hCap := shape.2.2.1
  change 16 * I.functionCap ≤ 1 at hCapacity
  omega

theorem prepared_layout_eval (shape : C.ValidInstance I)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool) {S : SetupPlan C I o}
    (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S) (x : def_bits I.messageWidth) :
    truncateOutputs (o := o) (S.layout.eval x) = evalCircuit f.val x := by
  obtain ⟨layout, hLayout, _, hEval⟩ := selectedLayout_correct (gridLog_pos_of_shape shape)
    shape.2.2.1 (matrixSide_sq_ge_sixteen_mul_cap shape) f
  rw [Option.some.inj ((prepared_layout_sharing_eq f tape prepared).1.symm.trans hLayout)]
  exact hEval x

end Obfuscation.FE1

end
