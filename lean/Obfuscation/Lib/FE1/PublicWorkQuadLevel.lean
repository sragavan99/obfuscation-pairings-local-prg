module

public import Obfuscation.Lib.FE1.PublicWorkOmissions
public import Obfuscation.Lib.FE1.PublicWorkQuadOutput

/-!
Checks how the decoded public-key records supply the dimensions and
omission order of the quadratic printer for a native level.
Outside Lean: cslib-frontier's polynomial-time composition and product rules.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime

/-- Inputs to the local circuit printers from the level key and its decoded dimensions. -/
def rawQuadKeyInput (C : Configuration) (p : InstructionInput) (t : ℕ) (word : List Bool) : QuadKeyInput :=
  ((p.1, word), rawFirstWidth C p t, rawSecondWidth C p t)

theorem computable_rawQuadKeyInput {α : Type} {enc : α ↪ List Bool} {p : α → InstructionInput} {word : α → List Bool}
    (C : Configuration) (valid : C.Valid) (t : ℕ) (hp : ComputableInPolyTime p enc instructionInputEncoding)
    (hWord : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun a => rawQuadKeyInput C (p a) t (word a)) enc quadKeyEncoding :=
  (hp.fst'.prod hWord).prod (((computable_rawFirstWidth C valid t).comp hp).prod
    ((computable_rawSecondWidth C valid t).comp hp))

/-- Inputs to one level of raw quadratic job scheduling. -/
def rawQuadLevelInput (C : Configuration) (p : InstructionInput) (t : ℕ) (word : List Bool)
    (registers : QuadRegisters) : QuadJobInput :=
  (rawQuadKeyInput C p t word, registers, rawSecondIndices C p t false, rawSecondIndices C p t true)

theorem computable_rawQuadLevelInput {α : Type} {enc : α ↪ List Bool} {p : α → InstructionInput} {word : α → List Bool}
    {regs : α → QuadRegisters} (C : Configuration) (valid : C.Valid) (t : ℕ)
    (hp : ComputableInPolyTime p enc instructionInputEncoding) (hWord : ComputableInPolyTime word enc encBits)
    (hRegs : ComputableInPolyTime regs enc quadRegistersEncoding) :
    ComputableInPolyTime (fun a => rawQuadLevelInput C (p a) t (word a) (regs a)) enc quadJobEncoding :=
  (computable_rawQuadKeyInput C valid t hp hWord).prod (hRegs.prod
    (((computable_rawSecondIndices C valid t false).comp hp).prod ((computable_rawSecondIndices C valid t true).comp hp)))

abbrev nativeQuadKeyInput {C : Configuration} {I : Instance} (pk : PublicKey C I) (t : Fin C.levels) : QuadKeyInput :=
  (((I.security, I.messageWidth, I.functionCap), List.ofFn (pk.levels t)),
    pk.instructions.firstWidth (C := C) (I := I) t, pk.instructions.secondWidth (C := C) (I := I) t)

theorem rawQuadLevelInput_eq_native {C : Configuration} {I : Instance} {P : PublicPlan C I}
    (correct : P.InstructionsCorrect) (pk : PublicKey C I) (hIns : pk.instructions = P.instructions) (t : Fin C.levels)
    {n : ℕ} (Q : Quadratic.Input C.pairing (C.groupIndex I)
      (pk.instructions.firstWidth (C := C) (I := I) t) (pk.instructions.secondWidth (C := C) (I := I) t) n)
    (hOmitted : Q.omissions = pk.instructions.omitted (F := C.pairing) (κ := C.groupIndex I) t) :
    rawQuadLevelInput C ((I.security, I.messageWidth, I.functionCap), P.instructions.raw) t.val
      (List.ofFn (pk.levels t)) Q.rawRegisters = Q.rawJobInput (nativeQuadKeyInput pk t) := by
  rcases pk with ⟨wirings, instructions, levels⟩
  change instructions = P.instructions at hIns
  subst instructions
  simp only [rawQuadLevelInput, rawQuadKeyInput, Quadratic.Input.rawJobInput, nativeQuadKeyInput,
    rawFirstWidth_eq_native correct t, rawSecondWidth_eq_native correct t, rawEasyIndices_eq_native correct t,
    rawOmittedIndices_eq_native correct t, Quadratic.Input.easy, Quadratic.Input.omitted, hOmitted]
  rw [hOmitted]

end Obfuscation.FE1.PublicWorkNetwork

end
