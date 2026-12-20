module

public import Obfuscation.Lib.CircuitSize
public import Obfuscation.Defs.Sharing
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.CompilerProof.SizeCircuits
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
import Mathlib.Algebra.BigOperators.Fin

/-!
Outside Lean: cslib circuit wiring and composition (`Circuit.eval_wiring`, `Circuit.oneGate`,
`Circuit.eval_append`, `Circuit.eval_comp`), cslib-frontier `BitString.bitEquiv`, and Mathlib
`Fin.sum_univ_succ` and `Equiv.sum_comp`.
Checks the bit encodings, combinators and gate charges used by the one-share simulator.
-/

public noncomputable section

namespace Obfuscation.Sharing.SimulationBits

open Cslib Cslib.Circuits

abbrev BitCircuit (n : ℕ) := def_circuit n 1

@[expose] def value {n : ℕ} (C : BitCircuit n) (word : def_bits n) : ZMod 2 :=
  bitValue (evalCircuit C word 0)

theorem bitValue_equiv (b : Bool) : bitValue b = BitString.bitEquiv.symm b := by
  cases b <;> rfl

theorem value_toBit {n : ℕ} (C : BitCircuit n) (word : def_bits n) :
    evalCircuit C word 0 = BitString.bitEquiv (value C word) := by
  rw [value, bitValue_equiv]
  exact (BitString.bitEquiv.apply_symm_apply _).symm

@[expose] def wire {n : ℕ} (read : Fin n) : BitCircuit n :=
  Circuit.wiring Boolean.signature (fun _ => read)

@[simp] theorem wire_value {n : ℕ} (read : Fin n) (word : def_bits n) :
    value (wire read) word = bitValue (word read) := rfl

@[simp] theorem wire_cost {n : ℕ} (read : Fin n) : circuitGateCost (wire read) = 0 := rfl

def constant (n : ℕ) (b : ZMod 2) : BitCircuit n :=
  constBitCircuit n (BitString.bitEquiv b)

@[simp] theorem constant_value {n : ℕ} (b : ZMod 2) (word : def_bits n) :
    value (constant n b) word = b := by
  simp only [value, constant, eval_constBitCircuit, bitValue_equiv]
  exact BitString.bitEquiv.symm_apply_apply b

@[simp] theorem constant_cost (n : ℕ) (b : ZMod 2) : circuitGateCost (constant n b) = 1 := by
  simp [constant]

def plus {n : ℕ} (left right : BitCircuit n) : BitCircuit n :=
  (Compiler.xorCircuit 1).comp (left.append right)

@[simp] theorem plus_value {n : ℕ} (left right : BitCircuit n) (word : def_bits n) :
    value (plus left right) word = value left word + value right word := by
  have h := congrFun (Compiler.eval_xorCircuit_append (evalCircuit left word) (evalCircuit right word)) 0
  simp only [value, plus, Circuit.eval_comp, Circuit.eval_append]
  exact (congrArg bitValue h).trans (by
    cases evalCircuit left word 0 <;> cases evalCircuit right word 0 <;> decide)

theorem plus_cost {n : ℕ} (left right : BitCircuit n) :
    circuitGateCost (plus left right) ≤ circuitGateCost left + circuitGateCost right + 15 := by
  simpa only [plus, circuitGateCost_comp, circuitGateCost_append] using
    Nat.add_le_add_left (Compiler.gateCost_xorCircuit_le 1) (circuitGateCost left + circuitGateCost right)

private def fieldMul : def_circuit 2 1 := Circuit.oneGate Boolean.Op.and id

def times {n : ℕ} (left right : BitCircuit n) : BitCircuit n :=
  fieldMul.comp (left.append right)

@[simp] theorem times_value {n : ℕ} (left right : BitCircuit n) (word : def_bits n) :
    value (times left right) word = value left word * value right word := by
  simp only [value, times, Circuit.eval_comp, Circuit.eval_append]
  change bitValue (evalCircuit left word 0 && evalCircuit right word 0) = _
  cases evalCircuit left word 0 <;> cases evalCircuit right word 0 <;> decide

theorem times_cost {n : ℕ} (left right : BitCircuit n) :
    circuitGateCost (times left right) = circuitGateCost left + circuitGateCost right + 3 := by
  simp only [times, circuitGateCost_comp, circuitGateCost_append]
  rfl

/-- Since the two branches are hardwired, a one-bit read realizes any specified unary map. -/
def readUnary {n : ℕ} (read : BitCircuit n) (f : ZMod 2 → ZMod 2) : BitCircuit n :=
  Compiler.select read (constant n (f 0)) (constant n (f 1))

theorem readUnary_value {n : ℕ} (read : BitCircuit n) (f : ZMod 2 → ZMod 2) (word : def_bits n) :
    value (readUnary read f) word = f (value read word) := by
  have h := congrFun (Compiler.eval_select_bits read (constant n (f 0)) (constant n (f 1)) word) 0
  unfold value
  rw [show evalCircuit (readUnary read f) word 0 = _ from h]
  cases hb : evalCircuit read word 0
  · change value (constant n (f 0)) word = f 0
    exact constant_value _ _
  · change value (constant n (f 1)) word = f 1
    exact constant_value _ _

theorem readUnary_cost {n : ℕ} (read : BitCircuit n) (f : ZMod 2 → ZMod 2) :
    circuitGateCost (readUnary read f) ≤ circuitGateCost read + 14 := by
  have h := Compiler.gateCost_muxCircuit_le 1
  simp only [readUnary, Compiler.select, circuitGateCost_comp, circuitGateCost_append, constant_cost]
  omega

private def sumFin {n : ℕ} : {m : ℕ} → (Fin m → BitCircuit n) → BitCircuit n
  | 0, _ => constant n 0
  | m + 1, C => plus (C 0) (sumFin (fun i : Fin m => C i.succ))

private theorem sumFin_value {n m : ℕ} (C : Fin m → BitCircuit n) (word : def_bits n) :
    value (sumFin C) word = ∑ i, value (C i) word := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => rw [sumFin, plus_value, ih, Fin.sum_univ_succ]

private theorem sumFin_cost {n m : ℕ} (C : Fin m → BitCircuit n) (cap : ℕ)
    (hcap : ∀ i, circuitGateCost (C i) ≤ cap) : circuitGateCost (sumFin C) ≤ 1 + m * (cap + 15) := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have h := ih (fun i : Fin m => C i.succ) (fun i => hcap i.succ)
    have hhead := hcap 0
    unfold sumFin
    exact (plus_cost _ _).trans ((Nat.add_le_add_right (Nat.add_le_add hhead h) 15).trans_eq (by ring))

/-- Sum in the coordinate order fixed by a finite index type. -/
def sum {n : ℕ} {α : Type} [Fintype α] (C : α → BitCircuit n) : BitCircuit n :=
  sumFin (C ∘ (Fintype.equivFin α).symm)

@[simp] theorem sum_value {n : ℕ} {α : Type} [Fintype α] (C : α → BitCircuit n) (word : def_bits n) :
    value (sum C) word = ∑ i, value (C i) word := by
  rw [sum, sumFin_value]
  exact (Fintype.equivFin α).symm.sum_comp (fun i => value (C i) word)

theorem sum_cost {n : ℕ} {α : Type} [Fintype α] (C : α → BitCircuit n) (cap : ℕ)
    (hcap : ∀ i, circuitGateCost (C i) ≤ cap) : circuitGateCost (sum C) ≤ 1 + Fintype.card α * (cap + 15) :=
  sumFin_cost _ cap (fun i => hcap ((Fintype.equivFin α).symm i))

end Obfuscation.Sharing.SimulationBits

end
