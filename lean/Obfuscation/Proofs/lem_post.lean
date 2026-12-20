module

public import Obfuscation.Statements.lem_post
public import Obfuscation.Lib.CircuitSize

@[expose] public section

namespace Obfuscation

theorem lem_post : Statements.lem_post := by
  intro n o t c eps X Y P hP h D hD
  have hcomp : def_test (t + c) (D.comp P) :=
    (circuitSize_comp_le D P).trans (Nat.add_le_add hD hP)
  simpa only [def_adv, testGame, PMF.map_comp, Function.comp_def,
    Cslib.Circuits.Circuit.eval_comp] using h (D.comp P) hcomp

end Obfuscation

end
