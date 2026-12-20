module

public import Obfuscation.Statements.def_schedule_general

/-!
Outside Lean: none.

Proof of `def_schedule_general`.
-/

@[expose] public section

namespace Obfuscation

open Bilinear

theorem def_schedule_general : Statements.def_schedule_general := by
  intro k M m α h s
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    ?_, Iff.rfl, ?_⟩
  · constructor
    · rintro ⟨hfirst, hsteps⟩
      exact ⟨hfirst _ rfl, hsteps⟩
    · rintro ⟨hfirst, hsteps⟩
      refine ⟨fun ν hν => ?_, hsteps⟩
      have hround : ν = firstRound h.rounds_pos := Fin.ext hν
      rw [hround]
      exact hfirst
  · unfold Schedule.ChargeBound
    simp only [le_min_iff]

end Obfuscation

end
