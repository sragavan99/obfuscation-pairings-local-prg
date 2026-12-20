module

public import Obfuscation.Statements.def_instruction_list
import Obfuscation.Lib.FE1.InstructionOffsets
import Obfuscation.Lib.FE1.InstructionOmissions
import Obfuscation.Lib.FE1.InstructionReadout

/-!
Checks the bounded products, omission positions, selector offsets, row offsets,
and root pointers in def:instruction-list.
Outside Lean: none.
-/

public noncomputable section

namespace Obfuscation

open FE1

theorem def_instruction_list : Statements.def_instruction_list := by
  intro C I _valid _instanceValid hk wirings
  let D := C.descentPlan I (C.rows I wirings) hk
  let F := C.pairing
  let κ := C.groupIndex I
  let ellP := C.scalarTapeWidth I
  let baseWidth := C.encryptionPrefixWidth I
  let literals := rootLiterals (C.gridLog I) ellP (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity (C.nativeLength I)
  let seeds := seedPointers (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I)
  let ins := D.instructionList F κ ellP baseWidth literals seeds
  have hLiterals : ∀ i q a j, literals i q a j ∈ seeds := by
    intro i q a j
    exact rootLiterals_mem_seedPointers (C.gridLog I) ellP (C.groupW I) (C.sharingIndex I)
      (C.formulaBound I) C.generator.arity (C.nativeLength I) i q a j
  have hSeeds : (seeds ++ D.weightPointers).Nodup := D.candidates_nodup ..
  change (PublicPlan.mk D ins).InstructionsCorrect ∧ _
  refine ⟨?_, fun block => rootInputPointer_spec block⟩
  unfold PublicPlan.InstructionsCorrect
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro t
    have hOmissions := D.instructionOmissions F κ ellP baseWidth literals seeds t
    refine ⟨D.firstProducts_size literals _ t, D.secondProducts_size literals _ t, ?_, ?_,
      hOmissions.1, hOmissions.2.1, ?_, ?_, ?_, hOmissions.2.2.2, ?_⟩
    · exact D.firstProducts_mem_length literals seeds hLiterals hSeeds t
    · exact D.secondProducts_mem_length literals seeds hLiterals hSeeds t
    · intro S hS
      have hBounds := D.instructionList_draw_le F κ ellP baseWidth literals seeds t S hS
      exact ⟨hOmissions.2.2.1 S hS, hBounds.1, hBounds.2⟩
    · exact D.instructionList_selector_get F κ ellP baseWidth literals seeds t
    · exact D.instructionList_draw_end F κ ellP baseWidth literals seeds t
    · intro S hS
      have hSelectors := D.level_selectors F κ ellP baseWidth literals seeds t
      have hMembership : S ∈ (D.selectorInstructions F κ ellP t
          ((ins.levels t).rowStart + 6 * ellP)).1 := hSelectors ▸ hS
      obtain ⟨node, hNode, offsets, rfl⟩ := D.selectorInstructions_mem F κ ellP t _ S hMembership
      exact ⟨node, hNode, rfl, rfl, rfl, rfl, rfl⟩
  · intro read t
    constructor
    · intro j
      exact (D.firstProducts_spec literals seeds hLiterals hSeeds t j).2 read
    · intro j hEasy
      have hOmissions := D.instructionOmissions F κ ellP baseWidth literals seeds t
      have hKey : DescentPlan.omissionKey (D.secondKey t j) = false :=
        (hOmissions.1 j).symm.trans hEasy
      exact (D.secondProducts_spec literals seeds hLiterals hSeeds t j hKey).2 read
  · exact D.instructionList_rowStart F κ ellP baseWidth literals seeds

end Obfuscation

end
