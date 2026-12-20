module

public import Obfuscation.Defs.OpenPower.Formula
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Unfolding` (`Circuit.eval_toFormula`),
`CslibFrontier.Computability.Circuit.Encoding.Evaluation` (`evalCode`,
`evalCodeStep`, `Circuit.eval_eq_getD`, `length_evalCode`),
`CslibFrontier.Computability.Complexity.Problems.FormulaValue` (`Formula.tokens`,
`encFormulaToken`, `encFormula_apply`), and the MultiTape polynomial-time
composition, bounded fold, list lookup and list length laws (`foldlWith`,
`listGetD_binary`, `binary_min_unary'`, `length_encList_le_mul`).

This file checks the unfolding stage of `lem:formula`. It traverses the raw
gate list in program order and retains a bounded prefix of the AND/NOT
expansion for each wire.
-/

@[expose] public section

namespace Obfuscation.OpenPower.FormulaPrinter

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (delimit)

/-- The same raw circuit code as the frontier Boolean circuit printers use. -/
abbrev Code := List (Op × List ℕ) × List ℕ

def token (t : FormulaToken) : List Bool := delimit (encFormulaToken t)

def expandGate : Interpretation signature (List Bool)
  | .const b, _ => token (.const b)
  | .not, args => token .not ++ args 0
  | .and, args => token .and ++ args 0 ++ args 1
  | .or, args => token .not ++ token .and ++ token .not ++ args 0 ++ token .not ++ args 1

def prefixGate (cap : ℕ) : Interpretation signature (List Bool) :=
  fun op args => (expandGate op args).take cap

private theorem take_append_left (cap : ℕ) (a b : List Bool) :
    (a.take cap ++ b).take cap = (a ++ b).take cap := by
  have hsub : cap - min cap a.length = cap - a.length := by omega
  rw [List.take_append (l₁ := a.take cap), List.take_append (l₁ := a), List.take_take,
    List.length_take, Nat.min_self, hsub]

private theorem take_append_right (cap : ℕ) (a b : List Bool) :
    (a ++ b.take cap).take cap = (a ++ b).take cap := by
  rw [List.take_append (l₁ := a), List.take_append (l₁ := a), List.take_take,
    Nat.min_eq_left (Nat.sub_le _ _)]

private theorem take_append_congr (cap : ℕ) {a a' : List Bool} (b : List Bool)
    (h : a.take cap = a'.take cap) : (a ++ b).take cap = (a' ++ b).take cap :=
  (take_append_left cap a b).symm.trans
    ((congrArg (fun w => (w ++ b).take cap) h).trans (take_append_left cap a' b))

private theorem prefixGate_expand (cap : ℕ) (op : Op)
    (args : Fin (signature.Arity op) → List Bool) :
    prefixGate cap op (fun j => (args j).take cap) = (expandGate op args).take cap := by
  cases op with
  | const b => rfl
  | not => exact take_append_right cap _ _
  | and =>
    simp only [prefixGate, expandGate]
    rw [take_append_right]
    exact take_append_congr cap _ (take_append_right cap _ _)
  | or =>
    simp only [prefixGate, expandGate]
    rw [take_append_right]
    exact take_append_congr cap _ (take_append_congr cap _ (take_append_right cap _ _))

private theorem encoding_eq_eval {n : ℕ} (f : Formula signature n) :
    formulaWord (toAndNot f) = f.eval expandGate (fun i => token (.input i.val)) := by
  induction f with
  | input i =>
    simp [formulaWord, toAndNot, formulaSyntax, Formula.eval, Formula.tokens,
      encFormula_apply, token, encList_cons, encList_nil]
  | gate op args ih =>
    cases op with
    | const b =>
      cases b <;>
        simp [formulaWord, toAndNot, formulaSyntax, Formula.const, Formula.eval, expandGate,
          Formula.tokens, encFormula_apply, token, encList_cons, encList_nil]
    | not =>
      simpa [formulaWord, toAndNot, formulaSyntax, Formula.not, Formula.eval, expandGate,
        Formula.tokens, encFormula_apply, token, encList_cons] using
          congrArg (fun w => token .not ++ w) (ih 0)
    | and =>
      simpa [formulaWord, toAndNot, formulaSyntax, Formula.and, Formula.eval, expandGate,
        Formula.tokens, encFormula_apply, token, encList_cons, encList_append,
        List.append_assoc] using
          congrArg₂ (fun a b => token .and ++ a ++ b) (ih 0) (ih 1)
    | or =>
      simpa [formulaWord, toAndNot, formulaSyntax, Formula.not, Formula.and, Formula.eval,
        expandGate, Formula.tokens, encFormula_apply, token, encList_cons, encList_append,
        List.append_assoc] using
          congrArg₂ (fun a b => token .not ++ token .and ++ token .not ++ a ++ token .not ++ b)
            (ih 0) (ih 1)

private theorem eval_prefixGate {n : ℕ} (cap : ℕ) (f : Formula signature n) :
    f.eval (prefixGate cap) (fun i => (token (.input i.val)).take cap) =
      (f.eval expandGate (fun i => token (.input i.val))).take cap := by
  induction f with
  | input _ => rfl
  | gate op args ih =>
    simp only [Formula.eval_gate]
    exact (congrArg (prefixGate cap op) (funext ih)).trans (prefixGate_expand _ _ _)

/-- Read one output in the prefix encoding, expanding gates in the order in which they occur. -/
def unfoldCode (n cap : ℕ) (code : Code) (out : ℕ) : List Bool :=
  let inputs := (List.range n).map fun i => (token (.input i)).take cap
  let trace := evalCode (prefixGate cap) [] inputs code.1
  trace.getD (code.2.getD out 0) []

theorem unfoldCode_eq_take {n m : ℕ} (c : Circuit signature n m) (j : Fin m) (cap : ℕ) :
    unfoldCode n cap c.code j.val = (formulaWord (toAndNot (c.toFormula j))).take cap := by
  have hrange : List.range n = List.ofFn (fun i : Fin n => i.val) := by
    apply List.ext_getElem <;> simp
  unfold unfoldCode
  simp only [hrange, List.map_ofFn]
  have hout : c.code.2.getD j.val 0 = (c.outputs j).toNat := by
    simp [Circuit.code, List.getD_eq_getElem?_getD, j.isLt]
  rw [hout, ← Circuit.eval_eq_getD, ← Circuit.eval_toFormula]
  simp only [Function.comp_def, eval_prefixGate, encoding_eq_eval]

private theorem takeBits_polyTime {α : Type} {enc : α ↪ List Bool}
    {word : α → List Bool} {cap : α → ℕ}
    (hw : ComputableInPolyTime word enc encBits) (hc : ComputableInPolyTime cap enc encNat) :
    ComputableInPolyTime (fun a => (word a).take (cap a)) enc encBits := by
  have h := bitsTakeWithInput hw (binary_min_unary' (length_bits.comp hw) hc)
  exact h.of_enc_eq fun a => by
    simpa only [encBits_apply, Nat.min_comm, Function.comp_def] using
      List.take_eq_take_min (l := word a) (i := cap a)

private theorem inputToken_polyTime :
    ComputableInPolyTime (fun i => token (.input i)) encNat encBits := by
  have hn : ComputableInPolyTime (fun i => encNat i) encNat encBits :=
    id'.of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.delimit.comp
    (ComputableInPolyTime.bitsAppend (const [false, true]) hn)).of_enc_eq (fun _ => rfl)

private abbrev StepInput := (ℕ × List (List Bool)) × (Op × List ℕ)

private abbrev encStepInput : StepInput ↪ List Bool :=
  encProd (encProd encNat (encList encBits)) encGate

private theorem prefixStep_polyTime :
    ComputableInPolyTime (fun p : StepInput => evalCodeStep (prefixGate p.1.1) [] (p.1.2, p.2))
      encStepInput (encList encBits) := by
  let hstate := fst (encProd encNat (encList encBits)) encGate
  let hgate := snd (encProd encNat (encList encBits)) encGate
  have harg (i : ℕ) : ComputableInPolyTime
      (fun p : StepInput => p.2.2[i]?.elim [] (p.1.2.getD · [])) encStepInput encBits :=
    optionElimWithInput (getElem? hgate.snd' (const i)) (const [])
      (listGetD_binary [] ((fst encStepInput encNat).fst'.snd') (snd _ _))
  have hword : ComputableInPolyTime (fun p : StepInput =>
      expandGate p.2.1 fun i => p.2.2[i.val]?.elim [] (p.1.2.getD · [])) encStepInput encBits := by
    apply finite_cases (tagEncoding := encOp) (branch := fun op (p : StepInput) =>
      expandGate op fun i => p.2.2[i.val]?.elim [] (p.1.2.getD · [])) hgate.fst'
    intro op
    cases op with
    | const b => exact const (token (.const b))
    | not => exact ComputableInPolyTime.bitsAppend (const (token .not)) (harg 0)
    | and =>
      exact ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend (const (token .and)) (harg 0)) (harg 1)
    | or =>
      exact ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsAppend (const (token .not ++ token .and ++ token .not)) (harg 0))
          (const (token .not))) (harg 1)
  exact listAppend' hstate.snd' (cons' (takeBits_polyTime hword hstate.fst') (const []))

/-- A polynomial unary upper bound on the binary cap suffices to certify expansion. -/
theorem unfoldCode_polyTime {α : Type} {enc : α ↪ List Bool}
    {n cap bound out : α → ℕ} {code : α → Code}
    (hn : ComputableInPolyTime n enc encUnary)
    (hcap : ComputableInPolyTime cap enc encNat)
    (hbound : ComputableInPolyTime bound enc encUnary) (hle : ∀ a, cap a ≤ bound a)
    (hcode : ComputableInPolyTime code enc encCode)
    (hout : ComputableInPolyTime out enc encNat) :
    ComputableInPolyTime (fun a => unfoldCode (n a) (cap a) (code a) (out a)) enc encBits := by
  let input := fun a => (List.range (n a)).map fun i => (token (.input i)).take (cap a)
  have hin : ComputableInPolyTime input enc (encList encBits) :=
    mapWith (takeBits_polyTime (inputToken_polyTime.comp (unary_to_binary.comp (snd _ _))) (fst _ _))
      hcap (range.comp hn)
  let gates := hcode.fst'
  let count := unary_add' hn ((length_list encGate).comp gates)
  let budget := unary_mul' count (unary_add' (unary_mul' (const 2) hbound) (const 1))
  have htrace : ComputableInPolyTime
      (fun a => evalCode (prefixGate (cap a)) [] (input a) (code a).1)
      enc (encList encBits) := by
    refine foldlWith (encA := encGate)
      (step := fun cap vs g => evalCodeStep (prefixGate cap) [] (vs, g))
      hcap gates hin prefixStep_polyTime budget.polyBounded ?_
    intro a i hi
    refine length_encList_le_mul encBits (n := n a + (code a).1.length) (b := bound a) ?_ ?_
    · change (evalCode (prefixGate (cap a)) [] (input a) ((code a).1.take i)).length ≤ _
      simp [input, List.length_take, hi]
    · intro w hw
      refine (show w.length ≤ cap a from ?_).trans (hle a)
      have hinit : ∀ x ∈ input a, x.length ≤ cap a := by
        intro x hx
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        exact List.length_take_le _ _
      let gs := (code a).1.take i
      change w ∈ gs.foldl (fun vs g => evalCodeStep (prefixGate (cap a)) [] (vs, g)) (input a) at hw
      revert w hw
      generalize input a = init at hinit
      induction gs generalizing init with
      | nil => exact hinit
      | cons g gs ih =>
        apply ih
        intro w hw
        rcases List.mem_append.mp hw with h | h
        · exact hinit _ h
        · obtain rfl := List.mem_singleton.mp h
          exact List.length_take_le _ _
  exact listGetD_binary [] htrace (listGetD_binary 0 hcode.snd' hout)

end Obfuscation.OpenPower.FormulaPrinter

end
