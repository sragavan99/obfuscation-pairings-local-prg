module

public import Obfuscation.Lib.FE1.TerminalSelectorReadLaw
public import Obfuscation.Lib.FE1.TerminalMachineCircuits
import CslibFrontier.Foundations.Data.List.Lookup

/-!
Checks a polynomial-time reader for one live suffix selector column and
composes the reader's Boolean circuit with the bounded group computation.
Outside Lean: cslib-frontier's `ComputableInPolyTime.listGetDWithInput`,
`encProd`, `BitString.ofList`, and `List.getD_ofFn`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

/-- The live level metadata and the ciphertext, tape and identity words. The
three extra natural fields are the fair tape offset, column and left width. -/
abbrev TerminalSelectorLevelReadInput :=
  (TerminalSelectorParameters × (ℕ × ℕ × ℕ) × (ℕ × ℕ)) × List RawSelector × TerminalSelectorReadTape

abbrev terminalSelectorLevelReadInputEncoding :=
  encProd (encProd terminalSelectorParametersEncoding
    (encProd (encProd encUnary (encProd encUnary encUnary)) (encProd encUnary encUnary)))
    (encProd (encList rawSelectorEncoding) terminalSelectorReadTapeEncoding)

abbrev terminalSelectorLevelReadInput (side start j : ℕ) (nodes : List RawSelector)
    (u v one two ell payload : ℕ) (ct fair zero₁ zero₂ : List Bool) : TerminalSelectorLevelReadInput :=
  (((side, v, payload, ell), (start, j, u), (one, two)), nodes, ct, fair, zero₁, zero₂)

/-- Print the omitted triple and bounded tape words for one live column. -/
def terminalReadSelectorLevel (p : TerminalSelectorLevelReadInput) : List Bool :=
  terminalReadSelectorLevelWords p.1.1.1 p.1.2.1.1 p.1.2.1.2.1 p.2.1
    p.1.2.1.2.2 p.1.1.2.1 p.1.2.2.1 p.1.2.2.2 p.1.1.2.2.2 p.1.1.2.2.1
    p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

theorem terminalReadSelectorLevel_polyTime :
    ComputableInPolyTime terminalReadSelectorLevel terminalSelectorLevelReadInputEncoding encBits := by
  let input := id' (encIn := terminalSelectorLevelReadInputEncoding)
  let param := input.fst'.fst'
  let loc := input.fst'.snd'.fst'
  let widths := input.fst'.snd'.snd'
  let jobs := terminalSelectorLevelJobs_polyTime.comp (param.prod (input.snd'.fst'.prod loc.fst'))
  let job := listGetDWithInput jobs loc.snd'.fst' []
  exact terminalReadSelectorWords_polyTime.comp
    (((loc.snd'.snd'.prod param.snd'.fst').prod (widths.prod
      (param.snd'.snd'.snd'.prod param.snd'.snd'.fst'))).prod (job.prod input.snd'.snd'))

private theorem terminalSelectorBits_ofFn {w : ℕ} (word : def_bits w) :
    BitString.ofList w (List.ofFn word) = word := by
  funext i
  exact List.getD_ofFn word i false

/-- Decode the raw input of a column to the corresponding packed native data. -/
theorem terminalReadSelectorLevel_eq {F : def_pairing} {κ ell u v W : ℕ} (side start j : ℕ)
    (nodes : List SelectionInstructions)
    (good : ∀ node ∈ nodes, node.matchingCap ≤ side ∧ node.omissions.size = node.triples ∧ 0 < node.triples)
    (old : F.Desc κ) (ct : def_bits (quadCiphertextLength F κ u v))
    (ctFits : quadCiphertextLength F κ u v ≤ W) (fair : List Bool) :
    let codec := terminalSelectorsCodec F κ ell nodes
    BitString.ofList (terminalSelectorWordWidth F κ ell)
      (terminalReadSelectorLevel (terminalSelectorLevelReadInput side start j (nodes.map SelectionInstructions.raw)
        u v (F.elementLength .one κ) (F.elementLength .two κ) ell (SelectorPayloadLength F κ)
        (List.ofFn (terminalPadWord (m := W) ct)) fair (List.ofFn (F.encode .one κ old 0))
        (List.ofFn (F.encode .two κ old 0)))) =
      terminalSelectorColumnWord
        (terminalSelectorColumnRead old ct nodes (codec.read (tapeWord codec.width start fair)) j) := by
  intro codec
  unfold terminalReadSelectorLevel
  dsimp only
  rw [terminalReadSelectorLevelWords_eq side nodes good old ct ctFits fair start j, terminalSelectorBits_ofFn]

/-- Once the packed reader is compiled, the bounded group processor returns
one live suffix power. The ciphertext dimensions and ordinal can vary with the input. -/
theorem terminalSelectorLevelColumn_computes {α : Type} {n κ ell cost : ℕ}
    {F : def_pairing} {src : α → def_bits n} (K L : QuadProcessor F κ src)
    (u v j : α → ℕ) (nodes : α → List SelectionInstructions)
    (ct : (x : α) → def_bits (quadCiphertextLength F κ (u x) (v x)))
    (tapes : (x : α) → SelectorSuffixTapes F κ ell (nodes x))
    (word : QuadComputes src (fun x => terminalSelectorColumnWord
      (terminalSelectorColumnRead (K.desc x) (ct x) (nodes x) (tapes x) (j x))) cost) :
    L.GroupComputes .two (fun x =>
      (selectorSuffixLevelOnTapes (K.desc x) (L.desc x) (ct x) (nodes x) (tapes x))[j x]?.getD 0)
      (terminalSelectorColumnCost F κ ell cost cost cost) :=
  (terminalSelectorColumn_computes K L _ (terminalSelectorColumnComputes_of_word word)).eq_output
    (fun x => congrArg (F.encode .two κ (L.desc x))
      (terminalSelectorColumnRead_eval (K.desc x) (L.desc x) (ct x) (nodes x) (tapes x) (j x)))

/-- The same polynomial compiles the live selector reader for all widths,
advice and group parameters. Metadata projections may parse any input format. -/
theorem exists_terminalSelectorReaderCircuits {A : Type} {enc : A ↪ List Bool}
    {input : A × List Bool → TerminalSelectorLevelReadInput}
    (readInput : ComputableInPolyTime input (encProd enc encBits) terminalSelectorLevelReadInputEncoding) :
    ∃ c d : ℕ, ∀ (advice : A) (n m : ℕ), ∃ circ : def_circuit n m,
      circ.size ≤ m * (c * (4 * (enc advice).length + 2 * m + n + 4) ^ d + 2) ∧
      ∀ x, evalCircuit circ x = BitString.ofList m (terminalReadSelectorLevel (input (advice, List.ofFn x))) :=
  exists_terminalMachineCircuits (terminalReadSelectorLevel_polyTime.comp readInput)

end Obfuscation.FE1

end
