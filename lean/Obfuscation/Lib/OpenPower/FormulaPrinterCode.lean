module

public import Obfuscation.Lib.OpenPower.FormulaPrinterUnfold
public import CslibFrontier.Computability.Circuit.Boolean.BalancedCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.OfFn

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Boolean.CodeComposition`
(`compCode`, `appendCodes`, `computableInPolyTime_compCode`, `computableInPolyTime_appendCodes`),
`CslibFrontier.Computability.Circuit.Boolean.BalancedCode` (`balancedCode_eq_code`,
`computableInPolyTime_balancedCode`), and the circuit encoding combinators
(`Circuit.code_pi`, `Circuit.code_comp`, `Circuit.code_oneGate`). The balanced-tree
comparison uses `List.balancedFold_hom` and `List.balancedFold_of_two_le` from
`CslibFrontier.Foundations.Data.List.BalancedFold`.

This file checks raw circuit code constructors for the `lem:formula` inputs and
the exact parenthesization of its balanced truth-table formulas.
-/

@[expose] public section

namespace Obfuscation.OpenPower.FormulaPrinter

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

def inputCode (i : ℕ) : Code := ([], [i])

def constantCode (n : ℕ) (b : Bool) : Code := ([(.const b, [])], [n])

def gateTemplate (op : Op) : Code := (Circuit.oneGate (σ := signature) op id).code

def applyGateCode (n : ℕ) (op : Op) (children : List Code) : Code :=
  Boolean.compCode n (gateTemplate op) (Boolean.appendCodes n children)

def notCode (n : ℕ) (a : Code) : Code := applyGateCode n .not [a]

def andCode (n : ℕ) (a b : Code) : Code := applyGateCode n .and [a, b]

def orCode (n : ℕ) (a b : Code) : Code := applyGateCode n .or [a, b]

def xorCode (n : ℕ) (a b : Code) : Code :=
  orCode n (andCode n a (notCode n b)) (andCode n (notCode n a) b)

def balancedFormulaCode (n : ℕ) (conj : Bool) (children : List Code) : Code :=
  Boolean.balancedCode n (gateTemplate (if conj then .and else .or)) (constantCode n conj) children

theorem inputCode_eq {n : ℕ} (i : Fin n) :
    inputCode i.val = (Formula.input (σ := signature) i).toCircuit.code := rfl

theorem constantCode_eq {n : ℕ} (b : Bool) :
    constantCode n b = (Formula.const (n := n) b).toCircuit.code := rfl

private theorem applyGateCode_eq {n : ℕ} (op : Op)
    (args : Fin (signature.Arity op) → Formula signature n) :
    applyGateCode n op (List.ofFn fun j => (args j).toCircuit.code) =
      (Formula.gate (σ := signature) op args).toCircuit.code := by
  rw [applyGateCode, Boolean.appendCodes_code, gateTemplate, Boolean.compCode_code, Formula.toCircuit]

theorem notCode_eq {n : ℕ} (a : Formula signature n) :
    notCode n a.toCircuit.code = a.not.toCircuit.code := by
  simpa [notCode, Formula.not] using applyGateCode_eq .not ![a]

theorem andCode_eq {n : ℕ} (a b : Formula signature n) :
    andCode n a.toCircuit.code b.toCircuit.code = (a.and b).toCircuit.code := by
  simpa [andCode, Formula.and] using applyGateCode_eq .and ![a, b]

theorem orCode_eq {n : ℕ} (a b : Formula signature n) :
    orCode n a.toCircuit.code b.toCircuit.code = (a.or b).toCircuit.code := by
  simpa [orCode, Formula.or] using applyGateCode_eq .or ![a, b]

theorem xorCode_eq {n : ℕ} (a b : Formula signature n) :
    xorCode n a.toCircuit.code b.toCircuit.code = (a.xor b).toCircuit.code := by
  simp [xorCode, Formula.xor, andCode_eq, orCode_eq, notCode_eq]

theorem balancedFold_map {α β γ : Type} (g : α → β) (op : γ → γ → γ) (unit : γ)
    (f : β → γ) (l : List α) : (l.map g).balancedFold op unit f = l.balancedFold op unit (f ∘ g) := by
  induction l using List.balancedFold.induct with
  | case1 => simp
  | case2 a => simp
  | case3 a b l hl hr =>
    rw [List.balancedFold_of_two_le (l := (a :: b :: l).map g) (by simp),
      List.balancedFold_of_two_le (l := a :: b :: l) (by simp),
      List.length_map, ← List.map_take, ← List.map_drop, hl, hr]

private theorem code_merge {n : ℕ} (op : Op) (hop : signature.Arity op = 2)
    (a b : Formula signature n) :
    (Formula.gate₂ op hop a b).toCircuit.code =
      Boolean.compCode n (gateTemplate op) (Boolean.appendCode n a.toCircuit.code b.toCircuit.code) := by
  have h : (List.ofFn (fun j => (![a, b] (j.cast hop)).toCircuit.code)) =
      [a.toCircuit.code, b.toCircuit.code] := by
    cases op <;> first | rfl | contradiction
  have hzero : Circuit.shiftCodeWire n 0 = id := by
    funext i
    simp [Circuit.shiftCodeWire]
  have hfirst : Boolean.appendCodes n [a.toCircuit.code] = a.toCircuit.code := by
    rw [show [a.toCircuit.code] = [] ++ [a.toCircuit.code] from rfl,
      Boolean.appendCodes_append_singleton, Boolean.appendCodes_nil]
    simp [Circuit.appendCode, hzero]
  rw [Formula.gate₂, ← applyGateCode_eq, h, applyGateCode,
    show [a.toCircuit.code, b.toCircuit.code] = [a.toCircuit.code] ++ [b.toCircuit.code] from rfl,
    Boolean.appendCodes_append_singleton, hfirst]

theorem balancedFormulaCode_eq {n : ℕ} (conj : Bool) (fs : List (Formula signature n)) :
    balancedFormulaCode n conj (fs.map fun f => f.toCircuit.code) =
      (if conj then Formula.andList fs else Formula.orList fs).toCircuit.code := by
  let op := if conj then Op.and else Op.or
  have hop : signature.Arity op = 2 := by cases conj <;> rfl
  have htemp : gateTemplate op = (Circuit.oneGate (σ := signature) (n := 2) op (Fin.cast hop)).code := by
    cases conj <;> rfl
  let merge := fun c d => Boolean.compCode n (gateTemplate op) (Boolean.appendCode n c d)
  have hformula : (if conj then Formula.andList fs else Formula.orList fs) =
      Formula.balanced op hop (Formula.const conj) fs := by cases conj <;> rfl
  have hfold := List.balancedFold_hom (op := Formula.gate₂ op hop)
    (e := Formula.const conj) (f := id) (fun f : Formula signature n => f.toCircuit.code)
    (op' := merge) (code_merge op hop) fs
  rw [hformula, Formula.balanced, hfold]
  change Boolean.balancedCode n (gateTemplate op) (constantCode n conj) _ = _
  let gate := Circuit.oneGate (σ := signature) (n := 2) op (Fin.cast hop)
  have hmerge (a b : Circuit signature n 1) :
      (gate.comp (a.append b)).code = merge a.code b.code := by
    simp only [merge, htemp, Boolean.compCode_code, Boolean.appendCode_code, gate]
  have hc := List.balancedFold_hom (op := fun a b : Circuit signature n 1 => gate.comp (a.append b))
    (e := (Formula.const conj).toCircuit) (f := id) Circuit.code hmerge (fs.map Formula.toCircuit)
  have hmap : (fs.map fun f => f.toCircuit.code) = (fs.map Formula.toCircuit).map Circuit.code := by
    simp only [List.map_map, Function.comp_def]
  rw [htemp, constantCode_eq, hmap, Boolean.balancedCode_eq_code, Circuit.balanced]
  change ((fs.map Formula.toCircuit).balancedFold (fun a b => gate.comp (a.append b))
    (Formula.const conj).toCircuit id).code = _
  rw [hc, balancedFold_map]
  rfl

theorem wordCode_eq {n w : ℕ} (f : Fin w → Formula signature n) :
    Boolean.appendCodes n ((List.finRange w).map fun i => (f i).toCircuit.code) = (wordCircuit f).code := by
  rw [wordCircuit, ← Boolean.appendCodes_code]
  simp [List.finRange, List.map_ofFn, Function.comp_def]

theorem range_eq_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

theorem inputCode_polyTime {α : Type} {enc : α ↪ List Bool} {i : α → ℕ}
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun a => inputCode (i a)) enc encCode :=
  (const (encOut := encList encGate) []).prod (hi.cons' (const []))

theorem constantCode_polyTime {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n enc encNat) (b : Bool) :
    ComputableInPolyTime (fun a => constantCode (n a) b) enc encCode :=
  (const (encOut := encList encGate) [(Op.const b, [])]).prod (hn.cons' (const []))

theorem notCode_polyTime {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {f : α → Code}
    (hn : ComputableInPolyTime n enc encNat) (hf : ComputableInPolyTime f enc encCode) :
    ComputableInPolyTime (fun a => notCode (n a) (f a)) enc encCode :=
  computableInPolyTime_compCode hn (const (gateTemplate .not))
    (computableInPolyTime_appendCodes hn (hf.cons' (const [])))

theorem andCode_polyTime {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {f g : α → Code}
    (hn : ComputableInPolyTime n enc encNat)
    (hf : ComputableInPolyTime f enc encCode) (hg : ComputableInPolyTime g enc encCode) :
    ComputableInPolyTime (fun a => andCode (n a) (f a) (g a)) enc encCode :=
  computableInPolyTime_compCode hn (const (gateTemplate .and))
    (computableInPolyTime_appendCodes hn (hf.cons' (hg.cons' (const []))))

theorem orCode_polyTime {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {f g : α → Code}
    (hn : ComputableInPolyTime n enc encNat)
    (hf : ComputableInPolyTime f enc encCode) (hg : ComputableInPolyTime g enc encCode) :
    ComputableInPolyTime (fun a => orCode (n a) (f a) (g a)) enc encCode :=
  computableInPolyTime_compCode hn (const (gateTemplate .or))
    (computableInPolyTime_appendCodes hn (hf.cons' (hg.cons' (const []))))

theorem xorCode_polyTime {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {f g : α → Code}
    (hn : ComputableInPolyTime n enc encNat)
    (hf : ComputableInPolyTime f enc encCode) (hg : ComputableInPolyTime g enc encCode) :
    ComputableInPolyTime (fun a => xorCode (n a) (f a) (g a)) enc encCode :=
  orCode_polyTime hn (andCode_polyTime hn hf (notCode_polyTime hn hg))
    (andCode_polyTime hn (notCode_polyTime hn hf) hg)

theorem balancedFormulaCode_polyTime {α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    {children : α → List Code} (hn : ComputableInPolyTime n enc encNat) (conj : Bool)
    (hc : ComputableInPolyTime children enc (encList encCode)) :
    ComputableInPolyTime (fun a => balancedFormulaCode (n a) conj (children a)) enc encCode :=
  computableInPolyTime_balancedCode hn (const (gateTemplate (if conj then .and else .or)))
    (constantCode_polyTime hn conj) hc

end Obfuscation.OpenPower.FormulaPrinter

end
