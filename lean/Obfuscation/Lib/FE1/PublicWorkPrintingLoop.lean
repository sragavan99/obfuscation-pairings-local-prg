module

public import Obfuscation.Lib.FE1.PublicWorkLevelPrinter
public import Obfuscation.Lib.FE1.PublicWorkLevelLoop

/-!
Checks polynomial-time printing of the ordered level sequence by composing
one-level printers for the configuration's fixed number of levels.
Outside Lean: cslib-frontier's `ComputableInPolyTime.listAppend'`, and Lean's
naturally indexed recursion and list append and map laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

open Cslib SelectorNetwork Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {C : Configuration} {I : Instance}

def advance (S : RawLevelSource α) (C : Configuration) (t : ℕ) : RawLevelSource α :=
  { S with width := S.endWidth C t, first := S.outgoingFirst C t, second := S.outgoingSecond C t }

theorem advance_pos (S : RawLevelSource α) (C : Configuration) (t : ℕ)
    (h : ∀ a, 0 < S.width a) (a : α) : 0 < (S.advance C t).width a :=
  (h a).trans_le ((S.width_le_quadWidth C t a).trans (le_selectorFoldWidth _ _))

theorem advance_uniform (S : RawLevelSource α) (C : Configuration) (t : ℕ) (valid : C.Valid)
    (h : S.Uniform (enc := enc)) : (S.advance C t).Uniform (enc := enc) := by
  obtain ⟨left, right, width⟩ := S.computable_selectorOutputs (C := C) (t := t) valid h
  exact ⟨h.instructions, h.word, width, h.off, h.on, h.tape, h.shares, h.pointer, left, right⟩

def loopJobs (C : Configuration) (P : LevelPrograms) :
    (count t : ℕ) → (S : RawLevelSource α) → (∀ a, 0 < S.width a) → α → List RawStep
  | 0, _, _, _, _ => []
  | count + 1, t, S, positive, a =>
    S.steps C t P positive a ++ loopJobs C P count (t + 1) (S.advance C t) (S.advance_pos C t positive) a

def loopOutputs (C : Configuration) : (count t : ℕ) → RawLevelSource α → α → List ℕ
  | 0, _, _, _ => []
  | count + 1, t, S, a => S.ciphertext C t a ++ loopOutputs C count (t + 1) (S.advance C t) a

theorem computable_loopJobs (C : Configuration) (valid : C.Valid) (P : LevelPrograms)
    (uniform : LevelProgramsUniform P) (count t : ℕ) (S : RawLevelSource α)
    (positive : ∀ a, 0 < S.width a) (h : S.Uniform (enc := enc)) :
    ComputableInPolyTime (loopJobs C P count t S positive) enc (encList rawStepEncoding) := by
  induction count generalizing t S with
  | zero => exact const []
  | succ count ih =>
    exact listAppend' (S.computable_steps (C := C) (t := t) valid h P uniform positive)
      (ih (t + 1) (S.advance C t) (S.advance_pos C t positive) (S.advance_uniform C t valid h))

theorem computable_loopOutputs (C : Configuration) (valid : C.Valid) (count t : ℕ)
    (S : RawLevelSource α) (h : S.Uniform (enc := enc)) :
    ComputableInPolyTime (loopOutputs C count t S) enc (encList encNat) := by
  induction count generalizing t S with
  | zero => exact const []
  | succ count ih =>
    exact listAppend' (S.computable_ciphertext (C := C) (t := t) valid h)
      (ih (t + 1) (S.advance C t) (S.advance_uniform C t valid h))

end Obfuscation.FE1.PublicWorkNetwork.RawLevelSource

end
