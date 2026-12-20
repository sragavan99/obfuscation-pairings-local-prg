module

public import Obfuscation.Lib.FE1.PublicWorkPrefixPrinter
public import Obfuscation.Lib.FE1.PublicWorkPrintingLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
Checks polynomial-time encryption circuit printing from the serialized public key.
Outside Lean: cslib-frontier's polynomial-time option, list and composition
rules.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib SelectorNetwork Turing.MultiTapeTM ComputableInPolyTime

def printParsedEncryption (C : Configuration) (Q : InputParity) (P : LevelPrograms)
    (a : WeightKeyInput) : List Bool :=
  let S := rawPrefixSource C
  printSteps (rawPrefixInputs C a)
    (rawPrefixSteps C Q P a ++ RawLevelSource.loopJobs C P C.levels 0 S (rawPrefixWidth_pos C) a)
    (rawPrefixPowerWires C a ++ RawLevelSource.loopOutputs C C.levels 0 S a)

def printEncryption (C : Configuration) (Q : InputParity) (P : LevelPrograms) (p : PrinterInput) : List Bool :=
  ((readRawPublicKey C p).map (fun key => printParsedEncryption C Q P (p.1, key))).getD []

theorem computable_printParsedEncryption (C : Configuration) (valid : C.Valid)
    (Q : InputParity) (P : LevelPrograms) (uniform : RawLevelSource.LevelProgramsUniform P) :
    ComputableInPolyTime (printParsedEncryption C Q P) weightKeyEncoding encBits := by
  let S := rawPrefixSource C
  have hS := computable_rawPrefixSource C valid
  have hJobs := RawLevelSource.computable_loopJobs C valid P uniform C.levels 0 S (rawPrefixWidth_pos C) hS
  have hOut := RawLevelSource.computable_loopOutputs C valid C.levels 0 S hS
  exact computable_printSteps (computable_rawPrefixInputs C valid)
    (listAppend' (computable_rawPrefixSteps C valid Q P uniform.reduce uniform.selectors) hJobs)
    (listAppend' (computable_rawPrefixPowerWires C valid) hOut)

theorem computable_printEncryption (C : Configuration) (valid : C.Valid)
    (Q : InputParity) (P : LevelPrograms) (uniform : RawLevelSource.LevelProgramsUniform P) :
    ComputableInPolyTime (printEncryption C Q P) printerEncoding encBits := by
  have callback := (computable_printParsedEncryption C valid Q P uniform).comp
    ((fst printerEncoding rawPublicKeyEncoding).fst'.prod (snd printerEncoding rawPublicKeyEncoding))
  exact optionGetDWithInput (optionMapWithInput (computable_readRawPublicKey C valid) callback) (const [])

end Obfuscation.FE1.PublicWorkNetwork

end
