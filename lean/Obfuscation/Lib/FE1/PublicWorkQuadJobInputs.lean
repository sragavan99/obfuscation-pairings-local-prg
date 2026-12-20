module

public import Obfuscation.Lib.FE1.PublicWorkQuadCodes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Checks polynomial-time access to the row and scalar registers consumed by
the quadratic encryption jobs and to the contiguous y₁ output block.
Outside Lean: cslib-frontier's `listGetDWithInput`, `range`, `mapWith`, and
unary and binary arithmetic composition rules.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Turing.MultiTapeTM ComputableInPolyTime

/-- Register count, three rows of word references, and the two lists of scalar references. -/
abbrev QuadRegisters := ℕ × List (List (List ℕ)) × List (List ℕ) × List (List ℕ)

abbrev wireEncoding : List ℕ ↪ List Bool := encList encNat
abbrev wordWiresEncoding : List (List ℕ) ↪ List Bool := encList wireEncoding
abbrev quadRegistersEncoding : QuadRegisters ↪ List Bool :=
  encProd encNat (encProd (encList wordWiresEncoding) (encProd wordWiresEncoding wordWiresEncoding))

/-- The scalar registers, key, and transmitted and omitted second-list indices. -/
abbrev QuadJobInput := QuadKeyInput × QuadRegisters × List ℕ × List ℕ
abbrev quadJobEncoding : QuadJobInput ↪ List Bool :=
  encProd quadKeyEncoding (encProd quadRegistersEncoding (encProd (encList encUnary) (encList encUnary)))

/-- Every position in a register word from its first position and fixed width. -/
def registerRun (start width : ℕ) : List ℕ := (List.range width).map (start + ·)

theorem computable_registerRun {α : Type} {enc : α ↪ List Bool} {start width : α → ℕ}
    (hStart : ComputableInPolyTime start enc encNat) (hWidth : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime (fun a => registerRun (start a) (width a)) enc wireEncoding :=
  mapWith (binary_add' (fst encNat encUnary) (unary_to_binary.comp (snd encNat encUnary)))
    hStart (range.comp hWidth)

def quadRowRegisters (regs : QuadRegisters) (r i : ℕ) : List ℕ :=
  (regs.2.1.getD r []).getD i []

def quadFirstRegisters (regs : QuadRegisters) (j : ℕ) : List ℕ := regs.2.2.1.getD j []
def quadSecondRegisters (regs : QuadRegisters) (j : ℕ) : List ℕ := regs.2.2.2.getD j []

theorem computable_quadRowRegisters {α : Type} {enc : α ↪ List Bool} {regs : α → QuadRegisters} {r i : α → ℕ}
    (hRegs : ComputableInPolyTime regs enc quadRegistersEncoding)
    (hRow : ComputableInPolyTime r enc encUnary) (hIndex : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a => quadRowRegisters (regs a) (r a) (i a)) enc wireEncoding :=
  listGetDWithInput (listGetDWithInput hRegs.snd'.fst' hRow []) hIndex []

theorem computable_quadFirstRegisters {α : Type} {enc : α ↪ List Bool} {regs : α → QuadRegisters} {j : α → ℕ}
    (hRegs : ComputableInPolyTime regs enc quadRegistersEncoding) (hIndex : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => quadFirstRegisters (regs a) (j a)) enc wireEncoding :=
  listGetDWithInput hRegs.snd'.snd'.fst' hIndex []

theorem computable_quadSecondRegisters {α : Type} {enc : α ↪ List Bool} {regs : α → QuadRegisters} {j : α → ℕ}
    (hRegs : ComputableInPolyTime regs enc quadRegistersEncoding) (hIndex : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => quadSecondRegisters (regs a) (j a)) enc wireEncoding :=
  listGetDWithInput hRegs.snd'.snd'.snd' hIndex []

def quadRowInput (regs : QuadRegisters) (r : ℕ) : List ℕ :=
  quadRowRegisters regs r 0 ++ quadRowRegisters regs r 1

theorem computable_quadRowInput {α : Type} {enc : α ↪ List Bool} {regs : α → QuadRegisters} {r : α → ℕ}
    (hRegs : ComputableInPolyTime regs enc quadRegistersEncoding) (hRow : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => quadRowInput (regs a) (r a)) enc wireEncoding :=
  listAppend' (computable_quadRowRegisters hRegs hRow (const 0)) (computable_quadRowRegisters hRegs hRow (const 1))

def quadY1Registers (C : Configuration) (p : QuadKeyInput) (n j : ℕ) : List ℕ :=
  registerRun (n + j * quadElement C p .one) (quadElement C p .one)

theorem computable_quadY1Registers {α : Type} {enc : α ↪ List Bool} {p : α → QuadKeyInput} {n j : α → ℕ}
    (C : Configuration) (valid : C.Valid) (hp : ComputableInPolyTime p enc quadKeyEncoding)
    (hN : ComputableInPolyTime n enc encNat) (hIndex : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => quadY1Registers C (p a) (n a) (j a)) enc wireEncoding := by
  have one := (computable_quadElement C valid .one).comp hp
  exact computable_registerRun (binary_add' hN (unary_to_binary.comp (unary_mul' hIndex one))) one

end Obfuscation.FE1.PublicWorkNetwork

end
