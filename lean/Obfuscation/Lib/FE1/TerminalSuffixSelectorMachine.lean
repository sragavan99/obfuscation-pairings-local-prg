module

public import Obfuscation.Lib.FE1.TerminalSuffixTransition
public import Obfuscation.Lib.FE1.TerminalLayoutMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
Checks the suffix selector's polynomial-time reader from the live wired
input and the padded complete result of the previous level.
Outside Lean: cslib-frontier's `ComputableInPolyTime` bitstring and unary
arithmetic composition, and Lean's finite append and list slicing laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-- The width triple is (description, source one, source two). -/
abbrev TerminalGroupWidths := ℕ × ℕ × ℕ
abbrev TerminalGroupWidthsEncoding := encProd encUnary (encProd encUnary encUnary)

/-- The start of the ciphertext within an unframed quadratic result. -/
def terminalNativeCiphertextStart (g dims : ℕ × ℕ × ℕ) : ℕ :=
  let (desc, one, two) := g
  let (u, v, q) := dims
  (desc + (2 * 3 * one + (2 * (2 * v + 2 * u) * one +
    (2 * u * one + (2 * u * two + 2 * v * two))))) + q * 3 * two

theorem terminalNativeCiphertextStart_polyTime :
    ComputableInPolyTime (fun p : TerminalGroupWidths × (ℕ × ℕ × ℕ) => terminalNativeCiphertextStart p.1 p.2)
      (encProd TerminalGroupWidthsEncoding (encProd encUnary (encProd encUnary encUnary))) encUnary := by
  let enc := encProd TerminalGroupWidthsEncoding (encProd encUnary (encProd encUnary encUnary))
  let h := id' (encIn := enc)
  let g := h.fst'
  let u := h.snd'.fst'
  let v := h.snd'.snd'.fst'
  let q := h.snd'.snd'.snd'
  let mulTwo {f : TerminalGroupWidths × (ℕ × ℕ × ℕ) → ℕ} (t : ComputableInPolyTime f enc encUnary) :=
    unary_mul' (const 2) t
  let prodOne {f : TerminalGroupWidths × (ℕ × ℕ × ℕ) → ℕ} (t : ComputableInPolyTime f enc encUnary) :=
    unary_mul' t g.snd'.fst'
  let prodTwo {f : TerminalGroupWidths × (ℕ × ℕ × ℕ) → ℕ} (t : ComputableInPolyTime f enc encUnary) :=
    unary_mul' t g.snd'.snd'
  let out := unary_add' g.fst' (unary_add' (prodOne (const (2 * 3)))
    (unary_add' (prodOne (mulTwo (unary_add' (mulTwo v) (mulTwo u))))
      (unary_add' (prodOne (mulTwo u)) (unary_add' (prodTwo (mulTwo u)) (prodTwo (mulTwo v))))))
  exact unary_add' out (prodTwo (unary_mul' q (const 3)))

/-- The ciphertext width from the two row counts and source word lengths. -/
def terminalNativeCiphertextWidth (g dims : ℕ × ℕ × ℕ) : ℕ :=
  let (_, one, two) := g
  let (u, v, _) := dims
  3 * one + (u * one + ((2 * v + 2 * u) * one + v * two))

theorem terminalNativeCiphertextWidth_polyTime :
    ComputableInPolyTime (fun p : TerminalGroupWidths × (ℕ × ℕ × ℕ) => terminalNativeCiphertextWidth p.1 p.2)
      (encProd TerminalGroupWidthsEncoding (encProd encUnary (encProd encUnary encUnary))) encUnary := by
  let enc := encProd TerminalGroupWidthsEncoding (encProd encUnary (encProd encUnary encUnary))
  let h := id' (encIn := enc)
  let g := h.fst'
  let u := h.snd'.fst'
  let v := h.snd'.snd'.fst'
  let one {f : TerminalGroupWidths × (ℕ × ℕ × ℕ) → ℕ} (t : ComputableInPolyTime f enc encUnary) :=
    unary_mul' t g.snd'.fst'
  exact unary_add' (one (const 3)) (unary_add' (one u)
    (unary_add' (one (unary_add' (unary_mul' (const 2) v) (unary_mul' (const 2) u))) (unary_mul' v g.snd'.snd')))

/-- The two widths delimit the wired prefix and the whole common input.
The remaining data are the matrix side, column, group widths, and fixed tape and identities. -/
abbrev TerminalSuffixSelectorAdvice := TerminalLayoutAdvice × (ℕ × ℕ) × (ℕ × ℕ × TerminalGroupWidths) ×
  (List Bool × List Bool × List Bool)

abbrev TerminalSuffixSelectorAdviceEncoding := encProd TerminalLayoutAdviceEncoding
  (encProd (encProd encUnary encUnary) (encProd (encProd encUnary (encProd encUnary TerminalGroupWidthsEncoding))
    (encProd encBits (encProd encBits encBits))))

def terminalSuffixSelectorReadInput (levels previous : ℕ) (p : TerminalSuffixSelectorAdvice × List Bool) :
    TerminalSelectorLevelReadInput :=
  let (layoutAdvice, (wiredWidth, commonWidth), (side, column, group), (fair, zero₁, zero₂)) := p.1
  let layout := terminalLayoutMachine levels (layoutAdvice, p.2.take wiredWidth)
  let shape := terminalLevelShape layout previous
  let ct := terminalReadWord (terminalNativeCiphertextWidth group shape) (terminalNativeCiphertextStart group shape)
    (p.2.drop commonWidth)
  terminalSelectorLayoutReadInput previous (layout, (side, column, group.2.1, group.2.2), ct, fair, zero₁, zero₂)

theorem terminalSuffixSelectorReadInput_polyTime (levels previous : ℕ) :
    ComputableInPolyTime (terminalSuffixSelectorReadInput levels previous)
      (encProd TerminalSuffixSelectorAdviceEncoding encBits) terminalSelectorLevelReadInputEncoding := by
  let h := id' (encIn := encProd TerminalSuffixSelectorAdviceEncoding encBits)
  let par := h.fst'
  let widths := par.snd'.fst'
  let group := par.snd'.snd'.fst'.snd'.snd'
  let loc := par.snd'.snd'.fst'
  let fair := par.snd'.snd'.snd'
  let layout := (terminalLayoutMachine_polyTime levels).comp
    (par.fst'.prod (bitsTakeWithInput h.snd' widths.fst'))
  let shape := (terminalLevelShape_polyTime previous).comp layout
  let pair := group.prod shape
  let ct := terminalReadWord_polyTime (terminalNativeCiphertextWidth_polyTime.comp pair)
    (terminalNativeCiphertextStart_polyTime.comp pair) (bitsDropWithInput h.snd' widths.snd')
  exact (terminalSelectorLayoutReadInput_polyTime previous).comp
    (layout.prod ((loc.fst'.prod (loc.snd'.fst'.prod group.snd')).prod (ct.prod fair)))

section Native

variable {C : Configuration} {I : Instance} {o : ℕ}

/-- Preserve wired data and expose each fixed description as input ports for its processor. -/
def terminalSuffixCommonSource (groups : C.LevelDescriptions I) (data : TerminalWiringData C I) :
    def_bits (C.terminalWiringInputWidth I + C.levels * C.pairing.descriptionLength (C.groupIndex I)) :=
  bitsAppend (terminalWiringSource data) (quadEncodeVector (C.pairing.encodeDesc (C.groupIndex I)) groups)

def terminalSuffixSelectorAdviceFor (C : Configuration) (I : Instance) (hk : 0 < C.levels)
    (d : C.pairing.Desc (C.groupIndex I)) (column : ℕ) (fair : List Bool) : TerminalSuffixSelectorAdvice :=
  let F := C.pairing
  let κ := C.groupIndex I
  (terminalLayoutAdvice C I hk,
    (C.terminalWiringInputWidth I, C.terminalWiringInputWidth I + C.levels * F.descriptionLength κ),
    (C.matrixSide I, column, F.descriptionLength κ, F.elementLength .one κ, F.elementLength .two κ),
    (fair, List.ofFn (F.encode .one κ d 0), List.ofFn (F.encode .two κ d 0)))

private theorem terminalNativeCiphertext_read {F : def_pairing} {κ u v q w : ℕ}
    (word : def_bits (quadViewLength F κ u v q)) (fits : quadViewLength F κ u v q ≤ w) :
    terminalReadWord (quadCiphertextLength F κ u v)
      (quadPublicKeyLength F κ u v + groupMatrixLength F κ .two q 3)
      (List.ofFn (terminalPadWord (m := w) word)) = List.ofFn (quadSplitView word).ciphertext := by
  unfold terminalReadWord
  rw [← terminalReadWordAt_eq_tapeWord]
  apply congrArg (List.ofFn (n := quadCiphertextLength F κ u v))
  funext j
  let k := Fin.natAdd (quadPublicKeyLength F κ u v) (Fin.natAdd (groupMatrixLength F κ .two q 3) j)
  have pos : k.val = (quadPublicKeyLength F κ u v + groupMatrixLength F κ .two q 3) + j.val := by
    simp only [k, Fin.val_natAdd, Nat.add_assoc]
  have fit := k.isLt.trans_le fits
  change (if h : (quadPublicKeyLength F κ u v + groupMatrixLength F κ .two q 3) + j.val < w then
    terminalPadWord (m := w) word ⟨(quadPublicKeyLength F κ u v + groupMatrixLength F κ .two q 3) + j.val, h⟩
    else false) = word k
  rw [← pos, dite_eq_left fit]
  exact congrFun (terminalPadWord_prefix fits word) k

private theorem terminalPadWord_same {w : ℕ} (word : def_bits w) : terminalPadWord (m := w) word = word := by
  funext j
  simp only [terminalPadWord, dite_eq_left j.isLt]

set_option maxHeartbeats 1000000 in
/-- The compiled reader on an actual preceding word gives the native selector input. -/
theorem terminalSuffixSelectorMachine_eq {cap capacity : ℕ}
    (S : SetupPlan C I o) (data : TerminalWiringData C I) (groups : C.LevelDescriptions I)
    (hw : S.wirings = data.1) (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (correct : S.plan.InstructionsCorrect) (i : TerminalSuffixIndex C) (column : ℕ)
    (previous : S.TerminalPreviousWord i)
    (fitPrev : quadViewLength C.pairing (C.groupIndex I) (S.plan.firstWidth (S.terminalPrevious i))
      (S.plan.secondWidth (S.terminalPrevious i)) (S.plan.columns (S.terminalPrevious i)) ≤ cap)
    (fitFair : S.terminalTapeCodec.width ≤ capacity) (fair : def_bits capacity) :
    let F := C.pairing
    let κ := C.groupIndex I
    let ell := C.scalarTapeWidth I
    let old := S.groups (S.terminalPrevious i)
    let advice := terminalSuffixSelectorAdviceFor C I S.hk old column (List.ofFn fair)
    let bits := bitsAppend (terminalSuffixCommonSource groups data) (terminalPadWord (m := cap) previous)
    BitString.ofList (terminalSelectorWordWidth F κ ell)
      (terminalReadSelectorLevel (terminalSuffixSelectorReadInput C.levels i.val (advice, List.ofFn bits))) =
      terminalSelectorColumnWord (terminalSelectorColumnRead old (S.terminalPreviousCiphertext i previous)
        (S.plan.instructions.incoming S.orderLaterLevels[i.val])
        (S.orderSuffixTapeAt S.orderLaterLevels i ((S.terminalTapeCodec.readPrefix fitFair fair).2)).1 column) := by
  intro F κ ell old advice bits
  have hWired : (List.ofFn bits).take (C.terminalWiringInputWidth I) = List.ofFn (terminalWiringSource data) := by
    simp only [bits, terminalSuffixCommonSource, bitsAppend, List.ofFn_fin_append, List.append_assoc]
    rw (occs := .pos [1]) [← List.length_ofFn (f := terminalWiringSource data), List.take_left]
  have hPrev : (List.ofFn bits).drop (C.terminalWiringInputWidth I + C.levels * F.descriptionLength κ) =
      List.ofFn (terminalPadWord (m := cap) previous) := by
    simp only [bits, bitsAppend, List.ofFn_fin_append, F]
    rw (occs := .pos [1]) [← List.length_ofFn (f := terminalSuffixCommonSource groups data), List.drop_left]
  have hLayout := terminalLayoutMachine_eq_native S.hk data
  dsimp only at hLayout
  have hPublic : publicPlan C I (C.rows I data.1) S.hk = S.plan := by rw [← hw, hPlan]
  rw [hPublic] at hLayout
  have hShape := terminalLevelShape_eq_native F κ ell (C.rootBlocks I) (C.rootColumns I) S.plan.instructions
    (S.terminalPrevious i)
  change terminalLevelShape S.terminalNativeLayout i.val = _ at hShape
  have hCt := terminalNativeCiphertext_read previous fitPrev
  have hEq := S.terminalSelectorLayoutRead_eq hPlan correct i column fitFair fair
    (S.terminalPreviousCiphertext i previous) (Nat.le_refl _)
  dsimp only at hEq
  rw [terminalPadWord_same] at hEq
  unfold terminalSuffixSelectorReadInput
  dsimp only [advice, terminalSuffixSelectorAdviceFor]
  rw [hWired, hPrev]
  change BitString.ofList _ (terminalReadSelectorLevel (terminalSelectorLayoutReadInput i.val
    (terminalLayoutMachine C.levels (terminalLayoutAdvice C I S.hk, List.ofFn (terminalWiringSource data)),
      _, _, _, _, _))) = _
  rw [hLayout]
  change BitString.ofList _ (terminalReadSelectorLevel (terminalSelectorLayoutReadInput i.val
    (S.terminalNativeLayout, _, terminalReadWord _ _ _, _, _, _))) = _
  rw [hShape]
  exact hCt ▸ hEq

end Native

end Obfuscation.FE1

end
