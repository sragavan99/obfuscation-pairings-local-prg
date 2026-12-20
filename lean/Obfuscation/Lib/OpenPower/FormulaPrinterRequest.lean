module

public import Obfuscation.Defs.OpenPower.Formula
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
Outside Lean: `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder`
(`Decoder.pair`, `Decoder.list`, `Decoder.unary`, `Decoder.nat`, `Decoder.computableInPolyTime`,
`Decoder.decode_enc`), MultiTape unary and binary arithmetic and length laws
(`unary_clog_const`, `unary_pow_clog_const`, `binary_two_pow`, `length_encList_le_mul`,
`length_encNat_le_log2`), and `CslibFrontier.Computability.Complexity.Problems.FormulaValue`
(`Formula.tokens`, `encFormula_apply`, and `encFormulaToken`).

This file checks the request decoder, dimensions, and the polynomial storage
budget used by the `lem:formula` printer.
-/

@[expose] public section

namespace Obfuscation.OpenPower.FormulaPrinter

open Cslib.Circuits Cslib.Complexity LocalVariables ExpGarbling Routing
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Request := List ℕ × List ℕ

abbrev encRequest : Request ↪ List Bool := encProd (encList encUnary) (encList encNat)

def requestDecoder : Decoder encRequest :=
  Decoder.pair (Decoder.list Decoder.unary) (Decoder.list Decoder.nat)

/-- Decode both framed fields. All values in the dimension list are measured in unary. -/
def requestData (input : List Bool) : Request := requestDecoder.decode input

theorem requestData_polyTime : ComputableInPolyTime requestData encBits encRequest :=
  requestDecoder.computableInPolyTime

theorem requestData_formulaRequest {q ellP W hS n : ℕ} (s : Scalar q ellP)
    (desc : ScalarDescription q ellP n) (k : Fin (openedWidth ellP W hS)) :
    requestData (formulaRequest s desc k) = ([q, ellP, W, hS, n], s.val :: k.val :: desc.code) :=
  requestDecoder.decode_enc _

def dimension (p : Request) (i : ℕ) : ℕ := p.1.getD i 0

def operand (p : Request) (i : ℕ) : ℕ := p.2.getD i 0

def numArity (p : Request) : ℕ :=
  FormulaArity (dimension p 0) (dimension p 1) (dimension p 2) (dimension p 3) (dimension p 4)

def wordWidth (p : Request) : ℕ := openedWidth (dimension p 1) (dimension p 2) (dimension p 3)

theorem dimension_polyTime (i : ℕ) :
    ComputableInPolyTime (fun p => dimension p i) encRequest encUnary :=
  listGetD_binary 0 (fst _ _) (const i)

theorem operand_polyTime (i : ℕ) :
    ComputableInPolyTime (fun p => operand p i) encRequest encNat :=
  listGetD_binary 0 (snd _ _) (const i)

theorem numArity_polyTime : ComputableInPolyTime numArity encRequest encUnary := by
  let hd := dimension_polyTime
  let hp := hd 1
  let hn := hd 4
  let hm := unary_add' (unary_mul' (const 2) hp) (const 1)
  let hD := unary_add' (const 1) (unary_mul' (const 4) (unary_mul' (const 2) (hd 0)))
  let hWidth := unary_add' (unary_add' (unary_mul' (const 2) hp)
    (unary_mul' (const 2) ((unary_pow 4).comp (hd 2)))) (const 8)
  exact unary_add'
    (unary_add' hn (unary_mul' (unary_mul' (const 2) (unary_mul' (const (6 * 32)) hm)) hp))
    (unary_add'
      (unary_mul' (unary_add' (const 1) (unary_mul' (const 2) (hd 0)))
        (unary_mul' hD (unary_add' (unary_mul' (const 4) hp) (const 1))))
      (unary_mul' (hd 3)
        (unary_mul' (unary_mul' hD (unary_add' (unary_mul' (const 65) hm) (const 1))) hWidth)))

theorem wordWidth_polyTime : ComputableInPolyTime wordWidth encRequest encUnary := by
  have hd := dimension_polyTime
  polytime [wordWidth, openedWidth, maskWidth]

private def auxWidth (p : Request) : ℕ :=
  formulaAuxLength (dimension p 1) (dimension p 2) (dimension p 3)

private theorem auxWidth_polyTime : ComputableInPolyTime auxWidth encRequest encUnary := by
  have hd := dimension_polyTime
  have hw := wordWidth_polyTime
  change ComputableInPolyTime
    (fun p => 2 ^ 16 * (1 + wordWidth p + dimension p 3 + dimension p 1)) encRequest encUnary
  exact unary_mul' (const (2 ^ 16)) (unary_add' (unary_add' (unary_add' (const 1) hw) (hd 3)) (hd 1))

def storageFactor (p : Request) : ℕ := 2 * (numArity p + 3) + 1

private theorem storageFactor_polyTime : ComputableInPolyTime storageFactor encRequest encUnary :=
  unary_add' (unary_mul' (const 2) (unary_add' numArity_polyTime (const 3))) (const 1)

/-- A budget for the exact prefix word, with a separate factor for each framed variable name. -/
def storageCap (p : Request) : ℕ :=
  formulaSizeBound (dimension p 1) (dimension p 2) (dimension p 3) * storageFactor p

theorem storageCap_binary_polyTime : ComputableInPolyTime storageCap encRequest encNat := by
  have hclog := (unary_clog_const 2).comp auxWidth_polyTime
  have hexp := unary_add' (unary_add' (const 384) (unary_mul' (const 128) hclog)) (const 1)
  exact binary_mul' (binary_two_pow.comp hexp) (unary_to_binary.comp storageFactor_polyTime)

theorem storageCap_unary_polyTime : ComputableInPolyTime storageCap encRequest encUnary := by
  have hpow := unary_pow_clog_const auxWidth_polyTime (2 ^ 128) 2
  have h := unary_mul' (unary_mul' (const (2 ^ (384 + 1))) hpow) storageFactor_polyTime
  exact h.of_enc_eq fun p => congrArg encUnary (by
    simp only [storageCap, formulaSizeBound, formulaDepthBound, auxWidth, ← pow_mul, ← pow_add]
    congr 2
    omega)

private theorem tokens_length {n : ℕ} (f : def_formula n) :
    (formulaSyntax f).tokens.length = f.size := by
  induction f with
  | leaf a => cases a <;> rfl
  | and p q hp hq =>
    simpa [formulaSyntax, Formula.and, Formula.tokens, def_formula.size] using congrArg₂ (· + ·) hp hq
  | not p hp =>
    simp [formulaSyntax, Formula.not, Formula.tokens, def_formula.size, hp]

private theorem token_length {n : ℕ} (f : def_formula n) {t : FormulaToken}
    (ht : t ∈ (formulaSyntax f).tokens) : (encFormulaToken t).length ≤ n + 3 := by
  induction f with
  | leaf a =>
    cases a with
    | constant b =>
      have ht' : t = .const (b == 1) := by simpa [formulaSyntax, Formula.const, Formula.tokens] using ht
      subst t
      simp [encFormulaToken]
    | «variable» i =>
      have ht' : t = .input i.val := by simpa [formulaSyntax, Formula.tokens] using ht
      subst t
      have h := (length_encNat_le_log2 (Nat.le_of_lt i.isLt)).trans
        (Nat.add_le_add_right (Nat.log2_le_self n) 1)
      change (encNat i.val).length + 2 ≤ n + 3
      omega
  | and p q hp hq =>
    simp only [formulaSyntax, Formula.and, Formula.tokens, Matrix.cons_val_zero,
      Matrix.cons_val_one, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht | ht
    · simp [encFormulaToken]
    · exact hp ht
    · exact hq ht
  | not p hp =>
    simp only [formulaSyntax, Formula.not, Formula.tokens, Matrix.cons_val_zero, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp [encFormulaToken]
    · exact hp ht

theorem formulaWord_length_le {n : ℕ} (f : def_formula n) :
    (formulaWord f).length ≤ f.size * (2 * (n + 3) + 1) := by
  rw [formulaWord, encFormula_apply]
  exact length_encList_le_mul encFormulaToken (le_of_eq (tokens_length f)) (fun _ => token_length f)

end Obfuscation.OpenPower.FormulaPrinter

end
