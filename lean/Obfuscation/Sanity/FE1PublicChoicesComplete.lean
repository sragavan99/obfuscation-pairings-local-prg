module

public import Obfuscation.Defs.FE1.PublicChoices
public import Obfuscation.Defs.FE1.Setup

/-!
Outside Lean: Mathlib.Data.Finset.Dedup (Finset.mem_toList), Mathlib.Data.Finset.Card
(Finset.length_toList), and Mathlib.Data.Fintype.Defs (Finset.mem_univ).
This checks that the count list keeps one record per public plan and includes every plan setup produces.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

example (C : Configuration) (I : Instance) (depthPos : 0 < C.levels) :
    (C.publicChoices I depthPos).length = (C.publicPlans I depthPos).length ∧
    ∀ plan ∈ C.publicPlans I depthPos, plan.toFECounts ∈ C.publicChoices I depthPos := by
  constructor
  · exact List.length_map _
  · intro plan member
    exact List.mem_map.mpr ⟨plan, member, rfl⟩

/-- If the public compiler fits the prefix, every index tape contributes a record. -/
example (C : Configuration) (I : Instance) (depthPos : 0 < C.levels)
    (fits : C.matrixSide I ≤ SPRG.outputLength (C.nativeLength I) C.generator.stretch) :
    (C.publicChoices I depthPos).length =
      (Finset.univ : Finset (def_bits (C.indexTapeWidth I))).card := by
  simp only [Configuration.publicChoices, Configuration.publicPlans,
    Configuration.wiringsFromIndexTape, Configuration.wiringsFromIndices, dite_eq_left fits,
    Option.map_some, List.filterMap_eq_map', List.length_map, Finset.length_toList]

example {C : Configuration} {I : Instance} {o : ℕ}
    (functionWord tape : List Bool) (setup : SetupPlan C I o)
    (success : prepareSetup C I o functionWord tape = some setup) :
    setup.plan.toFECounts ∈ C.publicChoices I setup.hk := by
  unfold prepareSetup at success
  simp only [bind, Option.bind_eq_some_iff] at success
  obtain ⟨code, _, f, _, success⟩ := success
  split at success
  · split at success
    · rename_i depthPos
      simp only [Option.bind_eq_some_iff] at success
      obtain ⟨wirings, wiringEq, success⟩ := success
      unfold prepareSetupFromPublic at success
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at success
      obtain ⟨layout, _, sharing, _, rfl⟩ := success
      refine List.mem_map.mpr ⟨publicPlan C I (C.rows I wirings) depthPos, ?_, rfl⟩
      refine List.mem_filterMap.mpr ⟨tapeWord (C.indexTapeWidth I) 0 tape,
        Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      rw [wiringEq]
      rfl
    · cases success
  · cases success

end Obfuscation.FE1

end
