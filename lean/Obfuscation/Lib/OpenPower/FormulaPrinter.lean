module

public import Obfuscation.Lib.OpenPower.FormulaPrinterAssembly
public import Obfuscation.Lib.OpenPower.FormulaPrinterLeaves
public import Obfuscation.Lib.OpenPower.FormulaPrinterTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
The deterministic bit-string printer of `lem_formula`, with exact agreement on every typed request.
Outside Lean: the MultiTape polynomial-time composition, Boolean comparison, branching and list
laws (`ComputableInPolyTime.comp`, `ComputableInPolyTime.beq`, `ite'`, `cons'`, `listAppend'`),
and `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary`
(`binary_mul'`).
-/

public section

namespace Obfuscation.OpenPower.FormulaPrinter

open Cslib.Circuits Cslib.Circuits.Boolean ExpGarbling Routing
open Turing.MultiTapeTM ComputableInPolyTime

private def sourceConstantCode (p : Request) : Code :=
  if operand p 3 == 1 then constantCode (numArity p) true else constantCode (numArity p) false

private def outputMaskCode (p : Request) : Code :=
  inputCode (wireIndex p 0 (operand p 3) (4 * dimension p 1))

private def lowBitCode (p : Request) : Code :=
  let tag := operand p 2
  if tag == 1 then selectedLabelCode p (operand p 4) (sourceConstantCode p) (operand p 5)
  else if tag == 2 then selectedLabelCode p (operand p 4) (inputCode (operand p 3)) (operand p 5)
  else if tag == 3 then selectedLabelCode p (operand p 3) (tableCode p (semanticCodes p)) (operand p 4)
  else if tag == 4 then outputMaskCode p
  else constantCode (numArity p) false

private def gatePadCodes (p : Request) : List Code :=
  if operand p 2 == 3 then padCodes p else []

private def renderMaskedCode (p : Request) : Code :=
  renderWordSum p (scalarWordCode p (lowBitCode p) :: gatePadCodes p ++ maskCodes p)

private theorem sourceConstantCode_polyTime :
    ComputableInPolyTime sourceConstantCode encRequest encCode := by
  have hn := unary_to_binary.comp numArity_polyTime
  exact ite' ((operand_polyTime 3).beq (const 1))
    (constantCode_polyTime hn true) (constantCode_polyTime hn false)

private theorem outputMaskCode_polyTime :
    ComputableInPolyTime outputMaskCode encRequest encCode :=
  inputCode_polyTime (wireIndex_polyTime id' (const 0) (operand_polyTime 3)
    (binary_mul' (const 4) (dimensionBinary_polyTime id' 1)))

private theorem lowBitCode_polyTime :
    ComputableInPolyTime lowBitCode encRequest encCode := by
  have ha (t : ℕ) := (operand_polyTime 2).beq (const t)
  have htable := tableCode_polyTime.comp (id'.prod semanticCodes_polyTime)
  have hgate := selectedLabelCode_polyTime id' (operand_polyTime 3) htable (operand_polyTime 4)
  have hsourceConst := selectedLabelCode_polyTime id' (operand_polyTime 4) sourceConstantCode_polyTime
    (operand_polyTime 5)
  have hsourceInput := selectedLabelCode_polyTime id' (operand_polyTime 4)
    (inputCode_polyTime (operand_polyTime 3)) (operand_polyTime 5)
  have hzero := constantCode_polyTime (unary_to_binary.comp numArity_polyTime) false
  exact ite' (ha 1) hsourceConst (ite' (ha 2) hsourceInput
    (ite' (ha 3) hgate (ite' (ha 4) outputMaskCode_polyTime hzero)))

private theorem gatePadCodes_polyTime : ComputableInPolyTime gatePadCodes encRequest (encList encCode) :=
  ite' ((operand_polyTime 2).beq (const 3)) padCodes_polyTime (const [])

private theorem renderMaskedCode_polyTime : ComputableInPolyTime renderMaskedCode encRequest encCode :=
  renderWordSum_polyTime (cons' (scalarWordCode_polyTime id' lowBitCode_polyTime)
    (listAppend' gatePadCodes_polyTime maskCodes_polyTime))

private theorem lowBitCode_eq {q ellP W hS n : ℕ} (s output : ℕ)
    (d : ScalarDescription q ellP n) :
    lowBitCode ([q, ellP, W, hS, n], s :: output :: d.code) =
      (scalarTerms (W := W) (hS := hS) d).1.toCircuit.code := by
  cases d with
  | zero =>
    exact constantCode_eq false
  | source value track k =>
    cases value with
    | inl b =>
      let ops := s :: output :: (ScalarDescription.source (Sum.inl b) track k :
        ScalarDescription q ellP n).code
      have hb : sourceConstantCode ([q, ellP, W, hS, n], ops) =
          (Formula.const (n := FormulaArity q ellP W hS n) b).toCircuit.code := by
        cases b <;> rfl
      change selectedLabelCode ([q, ellP, W, hS, n], ops) track.number.val
        (sourceConstantCode ([q, ellP, W, hS, n], ops)) k.val = _
      rw [hb]
      exact selectedLabelCode_eq ops track (Formula.const b) k
    | inr i =>
      let ops := s :: output :: (ScalarDescription.source (Sum.inr i) track k).code
      change selectedLabelCode ([q, ellP, W, hS, n], ops) track.number.val (inputCode i.val) k.val = _
      rw [globalIndex_eq (q := q) (ellP := ellP) (W := W) (hS := hS) i]
      exact selectedLabelCode_eq ops track _ k
  | gate row track k =>
    let p := gateRequest (n := n) W hS s output row track k
    change selectedLabelCode p track.number.val (tableCode p (semanticCodes p)) k.val = _
    rw [semanticCodes_eq row track k s output, tableCode_eq row track k s output]
    exact selectedLabelCode_eq p.2 track (tableFormula row) k
  | mask track =>
    exact wireIndex_eq (s :: output :: (ScalarDescription.mask track : ScalarDescription q ellP n).code)
      none track (maskCoinIndex ellP)

private theorem gatePadCodes_eq {q ellP W hS n : ℕ} (s output : ℕ)
    (d : ScalarDescription q ellP n) :
    gatePadCodes ([q, ellP, W, hS, n], s :: output :: d.code) =
      ((scalarTerms (W := W) (hS := hS) d).2.map Circuit.code) := by
  cases d with
  | zero => rfl
  | source a track k => cases a <;> rfl
  | gate row track k => exact padCodes_eq row track k s output
  | mask track => rfl

private theorem renderMaskedCode_eq {q ellP W hS n : ℕ} (s : Scalar q ellP)
    (d : ScalarDescription q ellP n) (out : Fin (openedWidth ellP W hS)) :
    renderMaskedCode ([q, ellP, W, hS, n], s.val :: out.val :: d.code) =
      (maskedCircuit (W := W) (hS := hS) s d).code := by
  let ops := s.val :: out.val :: d.code
  let p : Request := ([q, ellP, W, hS, n], ops)
  let terms := scalarTerms (W := W) (hS := hS) d
  let single := wordCircuit fun i : Fin (openedWidth ellP W hS) =>
    if i.val = 0 then terms.1 else Formula.const false
  let words := single :: terms.2 ++ maskWords (W := W) (hS := hS) (n := n) s
  have hl : lowBitCode p = terms.1.toCircuit.code := lowBitCode_eq s.val out.val d
  have hs : scalarWordCode p (lowBitCode p) = single.code := by
    rw [hl]
    exact scalarWordCode_eq ops terms.1
  have hp : gatePadCodes p = terms.2.map Circuit.code := gatePadCodes_eq s.val out.val d
  have hm : maskCodes p = (maskWords (W := W) (hS := hS) (n := n) s).map Circuit.code :=
    maskCodes_eq s (out.val :: d.code)
  change renderWordSum p (scalarWordCode p (lowBitCode p) :: gatePadCodes p ++ maskCodes p) = _
  rw [hs, hp, hm]
  change _ = (sumPairs _ _ (words.map pairWithZero)).code
  simpa only [words, List.map_append, List.map_cons] using renderWordSum_eq ops words

/-- The deterministic printer reads only the public framed request. -/
def formulaPrinter : List Bool → List Bool := emitFormulaWord renderMaskedCode

theorem formulaPrinter_polyTime : ComputableInPolyTime formulaPrinter encBits encBits :=
  emitFormulaWord_polyTime renderMaskedCode_polyTime

/-- On every typed request the machine prints the exact frozen formula word. -/
theorem formulaPrinter_eq {q ellP W hS n : ℕ} (s : Scalar q ellP)
    (d : ScalarDescription q ellP n) (out : Fin (openedWidth ellP W hS)) :
    formulaPrinter (formulaRequest s d out) = formulaWord (cellFormula s d out) :=
  emitFormulaWord_eq renderMaskedCode s d out (renderMaskedCode_eq s d out)

end Obfuscation.OpenPower.FormulaPrinter

end
