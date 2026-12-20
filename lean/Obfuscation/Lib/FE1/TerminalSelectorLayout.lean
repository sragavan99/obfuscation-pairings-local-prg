module

public import Obfuscation.Lib.FE1.TerminalSelectorLive
public import Obfuscation.Lib.FE1.TerminalLevelOffsets

/-!
Checks that live layout metadata picks the previous ciphertext dimensions,
incoming selector records, and fair suffix tape offset for the output column.
Outside Lean: cslib-frontier's `ComputableInPolyTime` composition laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Bilinear PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

/-- The four natural fields are matrix side, column, and the two group word widths. -/
abbrev TerminalSelectorLayoutInput := TerminalLayoutInput × (ℕ × ℕ × ℕ × ℕ) × TerminalSelectorReadTape

abbrev terminalSelectorLayoutInputEncoding := encProd TerminalLayoutInputEncoding
  (encProd (encProd encUnary (encProd encUnary (encProd encUnary encUnary))) terminalSelectorReadTapeEncoding)

/-- A selector for `previous + 1` reads the completed ciphertext at `previous`. -/
def terminalSelectorLayoutReadInput (previous : ℕ) (p : TerminalSelectorLayoutInput) :
    TerminalSelectorLevelReadInput :=
  let (layout, (side, column, one, two), (ct, fair, zero₁, zero₂)) := p
  let shape := terminalLevelShape layout previous
  terminalSelectorLevelReadInput side (terminalFairLevelStart layout (previous + 1)) column
    (terminalLevelRawSelectors layout previous) shape.1 shape.2.1 one two layout.1.2.2 layout.1.1
    ct fair zero₁ zero₂

theorem terminalSelectorLayoutReadInput_polyTime (previous : ℕ) :
    ComputableInPolyTime (terminalSelectorLayoutReadInput previous)
      terminalSelectorLayoutInputEncoding terminalSelectorLevelReadInputEncoding := by
  let input := id' (encIn := terminalSelectorLayoutInputEncoding)
  let layout := input.fst'
  let fixed := input.snd'.fst'
  let shape := (terminalLevelShape_polyTime previous).comp layout
  let start := (terminalFairLevelStart_polyTime (previous + 1)).comp layout
  let raw := (terminalLevelRawSelectors_polyTime previous).comp layout
  let param := fixed.fst'.prod (shape.snd'.fst'.prod (layout.fst'.fst'.prod layout.fst'.snd'.snd'))
  let loc := start.prod (fixed.snd'.fst'.prod shape.fst')
  exact (param.prod (loc.prod fixed.snd'.snd')).prod (raw.prod input.snd'.snd')

/-- The selector reads the same padded quadratic ciphertext as the native terminal step. -/
theorem terminalSelectorLayoutReadInput_eq {k M m roots pBits : ℕ}
    (D : DescentPlan k M m roots pBits) {F : def_pairing} {κ ell prefixWidth rootBlocks rootColumns : ℕ}
    (literals : RootLiterals k M m roots) (candidates : List BitPointer)
    (previous : Fin k) (next : previous.val + 1 < k) (column : ℕ)
    (ct fair zero₁ zero₂ : List Bool) :
    let ins := D.instructionList F κ ell prefixWidth literals candidates
    let layout := terminalLayoutOf F κ ell rootBlocks rootColumns ins
    terminalSelectorLayoutReadInput previous.val
      (layout, (M, column, F.elementLength .one κ, F.elementLength .two κ), ct, fair, zero₁, zero₂) =
      terminalSelectorLevelReadInput M (terminalFairLevelStart layout (previous.val + 1)) column
        ((ins.incoming ⟨previous.val + 1, next⟩).map SelectionInstructions.raw)
        (ins.firstCount F κ rootBlocks previous) (ins.secondCount F κ previous)
        (F.elementLength .one κ) (F.elementLength .two κ) ell (SelectorPayloadLength F κ)
        ct fair zero₁ zero₂ := by
  intro ins layout
  have hShape := terminalLevelShape_eq_native F κ ell rootBlocks rootColumns ins previous
  have hRaw := terminalLevelRawSelectors_eq D F κ ell prefixWidth rootBlocks rootColumns literals candidates previous next
  have hIncoming : ins.incoming ⟨previous.val + 1, next⟩ = (ins.levels previous).selectors := by
    unfold InstructionList.incoming InstructionList.previousLevel
    simp only [Nat.zero_lt_succ, dite_true, Option.elim_some, Nat.add_sub_cancel]
  change terminalSelectorLayoutReadInput previous.val _ = _
  unfold terminalSelectorLayoutReadInput
  dsimp only
  change terminalLevelShape layout previous.val = _ at hShape
  change terminalLevelRawSelectors layout previous.val = _ at hRaw
  rw [hShape, hRaw, hIncoming]
  rfl

end Obfuscation.FE1

end
