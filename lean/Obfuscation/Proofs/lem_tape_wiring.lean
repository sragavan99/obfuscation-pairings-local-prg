module

public import Obfuscation.Statements.lem_tape_wiring
import Obfuscation.Lib.SPRG.TapeWiringEvaluator
import Obfuscation.Lib.SPRG.TapeWiringLaw

/-!
Outside Lean: `Mathlib.Data.Fin.Tuple.Basic` (`Fin.append_left`, `Fin.append_right`).

This file proves `lem:tape-wiring`.
The compiler and evaluator use the family's supplied machines. The field identities
also give exact evaluation when using its short sampler circuit directly.
-/

@[expose] public section

namespace Obfuscation

open SPRG

theorem lem_tape_wiring : Statements.lem_tape_wiring := by
  intro B hB e he
  have hShape := hB.2.2.1
  have ⟨_, hWire, hPublic, _, _⟩ := hB.2.2.2
  have hFits (m : ℕ) (hm : 0 < m) : (B.atLength m).TapeFits e :=
    (B.atLength m).tapeFits_of_seedCosts (hShape m hm).2.2 he
  refine ⟨hFits, TapeWiring.exists_compileTapeWiring B e (fun m hm => (hShape m hm).1)
    hPublic hWire, ?_, ?_, ?_⟩
  · intro m hm
    dsimp only
    exact fun I hq => (B.atLength m).tapeLaw_eq hq I
  · obtain ⟨run, hTime, hRun⟩ := TapeWiring.exists_evalTapeWiring B hB e
    refine ⟨run, hTime, ?_⟩
    intro m r hm hr
    dsimp only
    intro I hI hq u j
    exact hRun m r hm hr I hI ((hFits m hm).1 I hI) hq u j
  · intro m r hm hr
    dsimp only
    intro I hI hq
    let A := B.atLength m
    let field := frame (tapeLength m e) (A.publicString I)
    let rows := A.slotWiring B.arity I hr
    have hField : bitsLeft (n := publicFieldLength m e) (A.tapeWiring B.arity e I hr) = field :=
      funext (Fin.append_left field rows)
    have hRows : bitsRight (n := publicFieldLength m e) (A.tapeWiring B.arity e I hr) = rows :=
      funext (Fin.append_right field rows)
    have hp := (hFits m hm).1 I hI
    have hRow (j : Fin r) :
        readSlotRow (d := B.arity) hm rows j = A.wire I (Fin.castLE hr j) :=
      A.readSlotRow_slotWiring hm (hShape m hm).1 I hI hr j
    rw [hField, hRows]
    refine ⟨unframe_frame _ hp, hRow, ?_⟩
    intro u j
    rw [hRow j, A.seedFromField_frame hq I hp u]
    exact ((hShape m hm).2.1 I hI (A.seedFromTape hq I u) (Fin.castLE hr j)).symm

end Obfuscation

end
