module

public import Obfuscation.Lib.FE1.TerminalSelectorJobs
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Obfuscation.Lib.FE1.PublicWorkQuadFields

/-!
Checks the packed Boolean inputs to a live suffix-selector column and the
polynomial-time reader for its ciphertext, mask and placement fields.
Outside Lean: cslib-frontier's `bitsTakeWithInput`, `bitsDropWithInput`,
`bitsBinaryValue`, `mapToBitsWithInput`, `listGetDWithInput`, `unary_le'`,
`BitString.ofFn_ofList_eq_take` and circuit composition laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- Native group-word widths, and the five blocks of the live-read output. -/
abbrev terminalSelectorWordWidth (F : def_pairing) (κ ell : ℕ) :=
  (F.elementLength .two κ + (F.elementLength .one κ + F.elementLength .one κ)) +
    ((ell + (ell + (ell + ell))) + (1 + (1 + SelectorPayloadLength F κ)))

def terminalSelectorColumnWord {F : def_pairing} {κ ell : ℕ} (data : TerminalSelectorColumnInput F κ ell) :
    def_bits (terminalSelectorWordWidth F κ ell) :=
  bitsAppend (bitsAppend data.omitted.1 (bitsAppend (data.omitted.2 0) (data.omitted.2 1)))
    (bitsAppend (bitsAppend data.masks.1
      (bitsAppend (data.masks.2 0) (bitsAppend (data.masks.2 1) data.fresh)))
      (bitsAppend (fun _ : Fin 1 => data.takeFresh)
        (bitsAppend (fun _ : Fin 1 => data.writePayload) (fun b => decide (data.bit = b)))))

set_option maxHeartbeats 900000 in
/-- The full packed reader supplies every operation wire and predicate wire of a selector column. -/
theorem terminalSelectorColumnComputes_of_word {F : def_pairing} {κ ell n cost : ℕ} {α : Type}
    {src : α → def_bits n} {data : α → TerminalSelectorColumnInput F κ ell}
    (h : QuadComputes src (fun x => terminalSelectorColumnWord (data x)) cost) :
    TerminalSelectorColumnComputes src data cost cost cost := by
  let ct₂ := F.elementLength .two κ
  let ct₁ := F.elementLength .one κ
  let ct := ct₂ + (ct₁ + ct₁)
  let tape := ell + (ell + (ell + ell))
  let flag := 1 + (1 + SelectorPayloadLength F κ)
  let asCt (i : Fin ct) : Fin (terminalSelectorWordWidth F κ ell) := Fin.castAdd (tape + flag) i
  let asTape (i : Fin tape) : Fin (terminalSelectorWordWidth F κ ell) :=
    Fin.natAdd ct (Fin.castAdd flag i)
  let asFlag (i : Fin flag) : Fin (terminalSelectorWordWidth F κ ell) := Fin.natAdd ct (Fin.natAdd tape i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h.select (fun i => asCt (Fin.castAdd (ct₁ + ct₁) i))).eq_output ?_
    intro x
    funext i
    simp only [terminalSelectorColumnWord, asCt, bitsAppend, ct₂, ct₁, ct, tape, flag, Fin.append_left]
  · intro i
    fin_cases i
    · refine (h.select (fun i => asCt (Fin.natAdd ct₂ (Fin.castAdd ct₁ i)))).eq_output ?_
      intro x
      funext i
      simp only [terminalSelectorColumnWord, asCt, bitsAppend, ct₂, ct₁, ct, tape, flag, Fin.append_left, Fin.append_right]
      rfl
    · refine (h.select (fun i => asCt (Fin.natAdd ct₂ (Fin.natAdd ct₁ i)))).eq_output ?_
      intro x
      funext i
      simp only [terminalSelectorColumnWord, asCt, bitsAppend, ct₂, ct₁, ct, tape, flag, Fin.append_left, Fin.append_right]
      rfl
  · refine (h.select (fun i => asTape (Fin.castAdd (ell + (ell + ell)) i))).eq_output ?_
    intro x
    funext i
    simp only [terminalSelectorColumnWord, asTape, bitsAppend, ct₂, ct₁, ct, tape, flag, Fin.append_left, Fin.append_right]
  · intro i
    fin_cases i
    · refine (h.select (fun i => asTape (Fin.natAdd ell (Fin.castAdd (ell + ell) i)))).eq_output ?_
      intro x
      funext i
      simp only [terminalSelectorColumnWord, asTape, bitsAppend, ct₂, ct₁, ct, tape, flag, Fin.append_left, Fin.append_right]
      rfl
    · refine (h.select (fun i => asTape (Fin.natAdd ell (Fin.natAdd ell (Fin.castAdd ell i))))).eq_output ?_
      intro x
      funext i
      simp only [terminalSelectorColumnWord, asTape, bitsAppend, ct₂, ct₁, ct, tape, flag, Fin.append_left, Fin.append_right]
      rfl
  · refine (h.select (fun i => asTape (Fin.natAdd ell (Fin.natAdd ell (Fin.natAdd ell i))))).eq_output ?_
    intro x
    funext i
    simp only [terminalSelectorColumnWord, asTape, bitsAppend, ct₂, ct₁, ct, tape, flag, Fin.append_left, Fin.append_right]
  · refine (h.select (fun i => asFlag (Fin.castAdd (1 + SelectorPayloadLength F κ) i))).eq_output ?_
    intro x
    funext i
    simp only [terminalSelectorColumnWord, asFlag, bitsAppend, ct₂, ct₁, ct, tape, flag, Fin.append_left, Fin.append_right]
  · refine (h.select (fun i => asFlag (Fin.natAdd 1 (Fin.castAdd (SelectorPayloadLength F κ) i)))).eq_output ?_
    intro x
    funext i
    simp only [terminalSelectorColumnWord, asFlag, bitsAppend, ct₂, ct₁, ct, tape, flag, Fin.append_left, Fin.append_right]
  · intro b
    refine (h.select (fun _ : Fin 1 => asFlag (Fin.natAdd 1 (Fin.natAdd 1 b)))).eq_output ?_
    intro x
    funext i
    simp only [terminalSelectorColumnWord, asFlag, bitsAppend, ct₂, ct₁, ct, tape, flag, Fin.append_right]

/-- The previous row widths, group word widths, field word width and payload width. -/
abbrev TerminalSelectorReadParameters := (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ
abbrev terminalSelectorReadParametersEncoding :=
  encProd (encProd encUnary encUnary) (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))

/-- Ciphertext and fair tape, then encoded identities for both old group sides. -/
abbrev TerminalSelectorReadTape := List Bool × List Bool × List Bool × List Bool
abbrev terminalSelectorReadTapeEncoding :=
  encProd encBits (encProd encBits (encProd encBits encBits))

abbrev TerminalSelectorReadInput := TerminalSelectorReadParameters × TerminalSelectorJob × TerminalSelectorReadTape
abbrev terminalSelectorReadInputEncoding :=
  encProd terminalSelectorReadParametersEncoding (encProd terminalSelectorJobEncoding terminalSelectorReadTapeEncoding)

def terminalReadWord (width offset : ℕ) (word : List Bool) : List Bool :=
  List.ofFn (tapeWord width offset word)

theorem terminalReadWord_polyTime {α : Type} {enc : α ↪ List Bool}
    {width offset : α → ℕ} {word : α → List Bool}
    (hWidth : ComputableInPolyTime width enc encUnary) (hOffset : ComputableInPolyTime offset enc encUnary)
    (hWord : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => terminalReadWord (width x) (offset x) (word x)) enc encBits := by
  have padded := ComputableInPolyTime.bitsAppend (bitsDropWithInput hWord hOffset)
    ((bitsReplicate false).comp hWidth)
  exact (bitsTakeWithInput padded hWidth).of_enc_eq fun x =>
    congrArg encBits (BitString.ofFn_ofList_eq_take (width x) ((word x).drop (offset x)))

/-- The raw selector column word, from padded preceding ciphertext and a shared fair tape. -/
def terminalReadSelectorNonemptyWords (p : TerminalSelectorReadInput) : List Bool :=
  let u := p.1.1.1
  let v := p.1.1.2
  let one := p.1.2.1.1
  let two := p.1.2.1.2
  let ell := p.1.2.2.1
  let payload := p.1.2.2.2
  let job := p.2.1
  let raw := p.2.2
  let q := job.getD 0 0
  let takeCt := decide (q < v)
  let x₀ := (3 + u) * one
  let y₂ := x₀ + (2 * v + 2 * u) * one
  let omittedTwo := if takeCt then terminalReadWord two (y₂ + q * two) raw.1 else raw.2.2.2
  let omittedOne (i : ℕ) := if takeCt then terminalReadWord one (x₀ + (i * v + q) * one) raw.1 else raw.2.2.1
  let digit := job.getD 5 0
  let shift := job.getD 6 0
  let masks := job.getD 7 0
  let fresh := job.getD 8 0
  let high := BitString.binaryValue (terminalReadWord digit shift raw.2.1).reverse
  let low := BitString.binaryValue (terminalReadWord digit (shift + digit) raw.2.1).reverse
  let placed := decide (high = job.getD 3 0) && decide (low = job.getD 4 0)
  let suffix := [!placed, decide (job.getD 2 0 = 0)] ++
    (List.range payload).map fun b => decide (job.getD 1 0 = b)
  omittedTwo ++ (omittedOne 0 ++ omittedOne 1) ++
    ((terminalReadWord ell masks raw.2.1 ++ (terminalReadWord ell (masks + ell) raw.2.1 ++
      (terminalReadWord ell (masks + 2 * ell) raw.2.1 ++ terminalReadWord ell fresh raw.2.1))) ++ suffix)

set_option maxHeartbeats 1000000 in
private theorem terminalReadSelectorNonemptyWords_polyTime :
    ComputableInPolyTime terminalReadSelectorNonemptyWords terminalSelectorReadInputEncoding encBits := by
  let env := terminalSelectorReadInputEncoding
  let input := ComputableInPolyTime.id' (encIn := env)
  let param := input.fst'
  let job := input.snd'.fst'
  let raw := input.snd'.snd'
  let u := param.fst'.fst'
  let v := param.fst'.snd'
  let one := param.snd'.fst'.fst'
  let two := param.snd'.fst'.snd'
  let ell := param.snd'.snd'.fst'
  let payload := param.snd'.snd'.snd'
  let field (i : ℕ) := listGetDWithInput job (const i) 0
  have q := field 0
  have takeCt := bool_not.comp (unary_le' v q)
  have x₀ := unary_mul' (unary_add' (const 3) u) one
  have y₂ := unary_add' x₀ (unary_mul' (unary_add' (unary_mul' (const 2) v) (unary_mul' (const 2) u)) one)
  have omittedTwo := takeCt.ite'
    (terminalReadWord_polyTime two (unary_add' y₂ (unary_mul' q two)) raw.fst') raw.snd'.snd'.snd'
  have omittedOne (i : ℕ) := takeCt.ite'
    (terminalReadWord_polyTime one (unary_add' x₀ (unary_mul' (unary_add' (unary_mul' (const i) v) q) one))
      raw.fst') raw.snd'.snd'.fst'
  have digit := field 5
  have shift := field 6
  have masks := field 7
  have fresh := field 8
  have low := bitsBinaryValue.comp (bitsReverse.comp
    (terminalReadWord_polyTime digit (unary_add' shift digit) raw.snd'.fst'))
  have high := bitsBinaryValue.comp (bitsReverse.comp (terminalReadWord_polyTime digit shift raw.snd'.fst'))
  have highEq := ComputableInPolyTime.decide_eq' high (unary_to_binary.comp (field 3))
  have lowEq := ComputableInPolyTime.decide_eq' low (unary_to_binary.comp (field 4))
  have placed := bool_and.comp (highEq.prod lowEq)
  have first := (field 2).decide_eq' (const 0)
  have takeFresh := bool_not.comp placed
  have writePayload := first
  have singleton {value : TerminalSelectorReadInput → Bool} (h : ComputableInPolyTime value env encBool) :
      ComputableInPolyTime (fun p => [value p]) env encBits :=
    (h.ite' (const ([true] : List Bool) (encOut := encBits)) (const [false])).of_enc_eq fun p => by
      cases value p <;> rfl
  have guards := ComputableInPolyTime.bitsAppend (singleton takeFresh) (singleton writePayload)
  have bits := mapToBitsWithInput (f := fun p : TerminalSelectorReadInput => fun b => decide (p.2.1.getD 1 0 = b))
    (range.comp payload)
    (ComputableInPolyTime.decide_eq' ((field 1).comp (fst env encUnary)) (snd env encUnary))
  have mask₀ := terminalReadWord_polyTime ell masks raw.snd'.fst'
  have mask₁ := terminalReadWord_polyTime ell (unary_add' masks ell) raw.snd'.fst'
  have mask₂ := terminalReadWord_polyTime ell (unary_add' masks (unary_mul' (const 2) ell)) raw.snd'.fst'
  have freshWord := terminalReadWord_polyTime ell fresh raw.snd'.fst'
  have core := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend omittedTwo (ComputableInPolyTime.bitsAppend (omittedOne 0) (omittedOne 1)))
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend mask₀ (ComputableInPolyTime.bitsAppend mask₁ (ComputableInPolyTime.bitsAppend mask₂ freshWord)))
      (ComputableInPolyTime.bitsAppend guards bits))
  apply core.of_enc_eq
  intro p
  apply congrArg encBits
  simp only [terminalReadSelectorNonemptyWords]
  congr 1
  · congr 1 <;> congr 1 <;> simp

/-- Read a packed selector column, with two zero controls when the column is absent. -/
def terminalReadSelectorWords (p : TerminalSelectorReadInput) : List Bool :=
  if decide (p.2.1.length = 0) then
    let one := p.1.2.1.1
    let two := p.1.2.1.2
    let ell := p.1.2.2.1
    let payload := p.1.2.2.2
    List.replicate ((two + (one + one)) + ((ell + (ell + (ell + ell))) + 2)) false ++
      (List.range payload).map fun b => decide (0 = b)
  else terminalReadSelectorNonemptyWords p

theorem terminalReadSelectorWords_polyTime :
    ComputableInPolyTime terminalReadSelectorWords terminalSelectorReadInputEncoding encBits := by
  let env := terminalSelectorReadInputEncoding
  let input := ComputableInPolyTime.id' (encIn := env)
  let param := input.fst'.snd'
  let one := param.fst'.fst'
  let two := param.fst'.snd'
  let ell := param.snd'.fst'
  let payload := param.snd'.snd'
  let n := (length_list encUnary).comp input.snd'.fst'
  have ct := unary_add' two (unary_add' one one)
  have tape := unary_add' ell (unary_add' ell (unary_add' ell ell))
  have zeroes := (bitsReplicate false).comp (unary_add' ct (unary_add' tape (const 2)))
  have bits := mapToBitsWithInput (f := fun (_ : TerminalSelectorReadInput) (b : ℕ) => decide (0 = b))
    (range.comp payload) (ComputableInPolyTime.decide_eq' (const 0) (snd env encUnary))
  exact (n.decide_eq' (const 0)).ite' (ComputableInPolyTime.bitsAppend zeroes bits)
    terminalReadSelectorNonemptyWords_polyTime

end Obfuscation.FE1

end
