module

public import Obfuscation.Lib.FE1.PublicWorkPrefixEvaluation
public import Obfuscation.Lib.FE1.PublicWorkLevelLoop
import Mathlib.Algebra.BigOperators.Fin

/-!
Checks the complete typed encryption network and its output ports in the
frozen ciphertext field order.
Outside Lean: Mathlib's `Fin.sum_ofFn` and Lean's `List.length_flatMap`,
`List.map_map`, and finite list enumeration laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.PrefixFits

open Cslib

variable {C : Configuration} {I : Instance} {pk : PublicKey C I} (h : PrefixFits pk)
variable (Q : InputParity) (P : LevelPrograms)

def allLevels : LevelLoop (inputs pk) (width pk) (h.network Q P) :=
  LevelLoop.run P pk C.levels 0 (Nat.zero_add _).le (h.network Q P) h.levelInput

def outputWires : List (Fin (h.allLevels Q P).width) :=
  (powerWires (pk := pk)).map (fun i => i.castLE (h.allLevels Q P).preserves.bound) ++
    (h.allLevels Q P).wires

theorem outputWires_length : (h.outputWires Q P).length = Ciphertext.wordWidth C I pk.instructions := by
  rw [outputWires, List.length_append, List.length_map, powerWires, List.length_ofFn, allLevels,
    LevelLoop.wires_length, LevelLoop.indices_all, List.finRange, List.map_ofFn, Fin.sum_ofFn]
  rfl

theorem outputWires_eval (eval : P.Evaluates)
    (x : def_bits I.messageWidth) (r : def_bits (nativeTapeWidth pk))
    {E : EncryptionState C I} (hE : encryptionState pk x (List.ofFn r) = some E) (hpk : E.pk = pk)
    (positive : ∀ t, 0 < (pk.quad t).group.order)
    {plan : PublicPlan C I} (correct : plan.InstructionsCorrect) (hIns : pk.instructions = plan.instructions) :
    (h.outputWires Q P).map ((h.allLevels Q P).network.registers (bitsAppend x r)) = E.ciphertext.word := by
  subst pk
  let L := h.allLevels Q P
  have keep : L.network.registers (bitsAppend x r) ∘ (fun i => i.castLE L.preserves.bound) =
      (h.network Q P).registers (bitsAppend x r) := funext (L.preserves.registers (bitsAppend x r))
  have read (ht : 0 < C.levels) : h.levelInput.Reads ((h.network Q P).registers (bitsAppend x r)) E ⟨0, ht⟩ :=
    h.levelInput_reads Q P x r hE eval rfl positive
  have levels := LevelLoop.wires_eval P eval E positive correct hIns (bitsAppend x r) C.levels 0
    (Nat.zero_add _).le (h.network Q P) h.levelInput read
  change ((powerWires (pk := E.pk)).map (fun i => i.castLE L.preserves.bound) ++ L.wires).map
    (L.network.registers (bitsAppend x r)) = _
  rw [List.map_append, List.map_map, keep, h.registers_powerWires Q P x r hE eval]
  dsimp only at levels
  rw [LevelLoop.indices_all] at levels
  rw [show L.wires.map (L.network.registers (bitsAppend x r)) = _ from levels]
  rfl

end Obfuscation.FE1.PublicWorkNetwork.PrefixFits

end
