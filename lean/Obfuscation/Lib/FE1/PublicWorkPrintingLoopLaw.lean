module

public import Obfuscation.Lib.FE1.PublicWorkPrintingLoop
public import Obfuscation.Lib.FE1.PublicWorkLevelPrinterLaw

/-!
Checks agreement of the raw and typed encryption loops on the complete
job list and ciphertext output ports, preserving the earlier addresses
when advancing to a subsequent level.
Outside Lean: Lean's list map and append laws and `Fin.val_castLE`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

open Cslib

variable {α : Type} {C : Configuration} {I : Instance} {Q : PublicPlan C I} {pk : PublicKey C I}
  {input n : ℕ} {N : Network input n} {A : LevelInput C I n}
  {S : RawLevelSource α} {a : α}

theorem Matches.advance (h : S.Matches a pk A) (correct : Q.InstructionsCorrect)
    (hIns : pk.instructions = Q.instructions) (P : LevelPrograms) (t : Fin C.levels) :
    (S.advance C t.val).Matches a pk (A.advance P N pk t) :=
  ⟨h.instructions, h.word, h.endWidth_eq correct hIns P t, h.off, h.on, h.tape,
    h.shares, h.pointer, h.outgoingFirst_eq correct hIns P t, h.outgoingSecond_eq correct hIns P t⟩

theorem loop_eq (P : LevelPrograms) (correct : Q.InstructionsCorrect) (hIns : pk.instructions = Q.instructions)
    (count t : ℕ) (fits : t + count ≤ C.levels) (N : Network input n) (A : LevelInput C I n)
    (S : RawLevelSource α) (a : α) (positive : ∀ a, 0 < S.width a) (h : S.Matches a pk A)
    (rowTape : ∀ pos : Fin C.levels, ∀ i, i < 6 * C.scalarTapeWidth I →
      (A.tape ((pk.instructions.levels pos).rowStart + i)).val =
        I.messageWidth + ((pk.instructions.levels pos).rowStart + i)) :
    let L := LevelLoop.run P pk count t fits N A
    L.network.rawSteps = N.rawSteps ++ loopJobs C P count t S positive a ∧
      L.wires.map Fin.val = loopOutputs C count t S a := by
  induction count generalizing t n S with
  | zero => simp [LevelLoop.run, loopJobs, loopOutputs]
  | succ count ih =>
    let pos : Fin C.levels := ⟨t, by omega⟩
    let M := A.network P pk pos N
    let B := A.advance P N pk pos
    let T := S.advance C t
    let nextPositive := S.advance_pos C t positive
    let tail := LevelLoop.run P pk count (t + 1) (by omega) M B
    have hRowNext : ∀ pos : Fin C.levels, ∀ i, i < 6 * C.scalarTapeWidth I →
        (B.tape ((pk.instructions.levels pos).rowStart + i)).val =
          I.messageWidth + ((pk.instructions.levels pos).rowStart + i) := rowTape
    obtain ⟨hJobs, hPorts⟩ := ih (t + 1) (by omega) M B T nextPositive
      (h.advance (N := N) correct hIns P pos) hRowNext
    constructor
    · change tail.network.rawSteps = N.rawSteps ++ (S.steps C t P positive a ++ loopJobs C P count (t + 1) T nextPositive a)
      change tail.network.rawSteps = M.rawSteps ++ loopJobs C P count (t + 1) T nextPositive a at hJobs
      rw [hJobs, h.steps_eq correct hIns P pos N positive (rowTape pos), List.append_assoc]
    · change ((A.ciphertextWires P pk pos).map (fun i => i.castLE tail.preserves.bound) ++ tail.wires).map Fin.val =
        S.ciphertext C t a ++ loopOutputs C count (t + 1) T a
      change tail.wires.map Fin.val = loopOutputs C count (t + 1) T a at hPorts
      rw [List.map_append, List.map_map, hPorts, h.ciphertext_eq correct hIns P pos]
      exact congrArg (· ++ loopOutputs C count (t + 1) T a) (List.map_congr_left (fun _ _ => rfl))

end Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

end
