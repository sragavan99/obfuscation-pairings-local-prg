module

public import Obfuscation.Lib.FE1.TerminalRootBasis
public import Obfuscation.Lib.FE1.TerminalAddressMachine
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
Outside Lean: cslib-frontier's fixed-width binary reading, polynomial-time
list lookup, and signed integer encodings.
Checks the six live truth-table bits used by a root pattern and evaluates
its exact sharing template from a fixed 64-entry table.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Sharing ExpGarbling Cslib Cslib.Encoding Turing.MultiTapeTM

variable {C : Configuration} {I : Instance}

abbrev TerminalTemplate (C : Configuration) (I : Instance) :=
  Template (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I)

abbrev TerminalPatternAdvice := List ℕ × List ℤ
abbrev TerminalPatternAdviceEncoding := encProd (encList encUnary) (encList encIntBin)

def terminalPatternValueOnBits {q ellP W h S₀ XLen : ℕ}
    (sharing : SharingPublic q ellP W h S₀ XLen) (cell : SharingCell (Routing.M q))
    (template : Template q ellP W h S₀) (beta : Bool) (bits : def_bits 6) : ℤ :=
  let input := templateInputRead sharing cell template
  let xs : SharingInputShares XLen (h + 1) := fun u x =>
    if input = some (u, x) then bitValue beta else 0
  let output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q) :=
    fun u typ j i =>
      let r := (List.finRange 6).find? fun r => templateSlotAt cell (paddedTemplateSlot template r) == (u, typ, i, j)
      r.elim false bits
  (templateValue sharing xs output cell template).val

theorem terminalPatternValueOnBits_eq (sharing : PublicPlan.SharingData (C := C) (I := I))
    (data : TerminalWiringData C I) (cell : SharingCell (C.matrixSide I)) (template : TerminalTemplate C I)
    (pattern : RootPattern C.generator.arity) (beta : Bool) :
    terminalPatternValueOnBits sharing cell template beta
      (terminalWiringSource data ∘ terminalPatternWire C I template pattern cell.1) =
      patternValue sharing (C.rows I data.1) cell template pattern beta := by
  rw [show terminalWiringSource data ∘ terminalPatternWire C I template pattern cell.1 =
    fun p => patternSlotBit (C.rows I data.1) cell template pattern p from
      funext (terminalPatternWire_read data cell template pattern)]
  rfl

/-- Fix only the wire locations and the sharing template's table of six-bit inputs. -/
def terminalPatternAdvice (sharing : PublicPlan.SharingData (C := C) (I := I))
    (cell : SharingCell (C.matrixSide I)) (template : TerminalTemplate C I)
    (pattern : RootPattern C.generator.arity) (beta : Bool) : TerminalPatternAdvice :=
  (List.ofFn fun p => (terminalPatternWire C I template pattern cell.1 p).val,
    List.ofFn fun i : Fin (2 ^ 6) =>
      terminalPatternValueOnBits sharing cell template beta ((BitString.equivFin 6).symm i))

/-- Evaluate one fixed root pattern on a live wiring word. -/
def terminalReadPattern (word : List Bool) (advice : TerminalPatternAdvice) : ℤ :=
  advice.2.getD (terminalReadAddress 63 word advice.1) 0

theorem terminalReadPattern_polyTime :
    ComputableInPolyTime (fun p : List Bool × TerminalPatternAdvice => terminalReadPattern p.1 p.2)
      (encProd Turing.MultiTapeTM.encBits TerminalPatternAdviceEncoding) encIntBin := by
  let h := ComputableInPolyTime.id' (encIn := encProd Turing.MultiTapeTM.encBits TerminalPatternAdviceEncoding)
  have read := terminalReadAddress_polyTime.comp ((ComputableInPolyTime.const 63).prod (h.fst'.prod h.snd'.fst'))
  exact ComputableInPolyTime.listGetDWithInput h.snd'.snd' read 0

theorem terminalReadPattern_eq (sharing : PublicPlan.SharingData (C := C) (I := I))
    (data : TerminalWiringData C I) (cell : SharingCell (C.matrixSide I)) (template : TerminalTemplate C I)
    (pattern : RootPattern C.generator.arity) (beta : Bool) :
    terminalReadPattern (List.ofFn (terminalWiringSource data)) (terminalPatternAdvice sharing cell template pattern beta) =
      patternValue sharing (C.rows I data.1) cell template pattern beta := by
  let wires := terminalPatternWire C I template pattern cell.1
  let index := BitString.equivFin 6 (terminalWiringSource data ∘ wires)
  unfold terminalReadPattern terminalPatternAdvice
  dsimp only
  rw [show terminalReadAddress 63 (List.ofFn (terminalWiringSource data)) (List.ofFn fun p => (wires p).val) =
      index.val % 64 from terminalReadAddress_ofPorts (cap := 64) (by decide) _ wires,
    Nat.mod_eq_of_lt (show index.val < 64 from index.isLt), List.getD_ofFn, Equiv.symm_apply_apply]
  exact terminalPatternValueOnBits_eq sharing data cell template pattern beta

theorem terminalPatternAdvice_arity (sharing : PublicPlan.SharingData (C := C) (I := I))
    (cell : SharingCell (C.matrixSide I)) (template : TerminalTemplate C I)
    (pattern : RootPattern C.generator.arity) (beta : Bool) :
    (terminalPatternAdvice sharing cell template pattern beta).1.length = 6 ∧
      (terminalPatternAdvice sharing cell template pattern beta).2.length = 64 := by
  simp [terminalPatternAdvice]

end Obfuscation.FE1

end
