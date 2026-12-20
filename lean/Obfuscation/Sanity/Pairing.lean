module

public import Obfuscation.Defs.Pairing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace Obfuscation.Sanity

open Cslib.Circuits Cslib.Crypto Turing.MultiTapeTM

def toyDescription : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => Subsingleton.elim _ _⟩

def toyElement (a : ZMod 2) : List Bool := [a.val.testBit 0]

def toyAdd (x : Unit × List Bool × List Bool) : List Bool :=
  [x.2.1.headD false ^^ x.2.2.headD false]

def toySMul (x : Unit × ℕ × List Bool) : List Bool :=
  [x.2.1.testBit 0 && x.2.2.headD false]

def toyPair (x : Unit × List Bool × List Bool) : List Bool :=
  [x.2.1.headD false && x.2.2.headD false]

theorem toyElement_injective : Function.Injective toyElement := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction

theorem toyBaseAddCorrect (a b : ZMod 2) :
    toyAdd ((), toyElement a, toyElement b) = toyElement (a + b) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem toyBaseSMulCorrect (a : ℕ) (b : ZMod 2) :
    toySMul ((), a, toyElement b) = toyElement ((a : ZMod 2) • b) := by
  fin_cases b
  · change [a.testBit 0 && false] = toyElement ((a : ZMod 2) * 0)
    rw [mul_zero]
    exact congrArg (fun x => [x]) (Bool.and_false _)
  · change [a.testBit 0 && true] = toyElement ((a : ZMod 2) * 1)
    simp [toyElement, ZMod.val_natCast, Nat.testBit_zero]

abbrev toyBase : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := toyDescription
  order := fun _ => 2
  prime_order := fun _ => Nat.prime_two
  Carrier := fun _ => ZMod 2
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  generator := fun _ => 1
  card_carrier := fun _ => Nat.card_zmod 2
  generator_ne_zero := fun _ => by decide
  encode := fun _ => toyElement
  encode_injective := fun _ => toyElement_injective
  add := toyAdd
  add_encode := fun _ => toyBaseAddCorrect
  smul := toySMul
  smul_encode := fun _ => toyBaseSMulCorrect
  computableInPolyTime_order := .const 2
  computableInPolyTime_generator := .const [true]
  computableInPolyTime_add := by
    unfold toyAdd
    apply ComputableInPolyTime.bitsCons _ (.const [])
    have left : ComputableInPolyTime (fun x : Unit × List Bool × List Bool => x.2.1.headD false)
        (encDescBitsPair toyDescription) encBool := by fun_prop
    have right : ComputableInPolyTime (fun x : Unit × List Bool × List Bool => x.2.2.headD false)
        (encDescBitsPair toyDescription) encBool := by fun_prop
    exact ComputableInPolyTime.bool_xor.comp (left.prod right)
  computableInPolyTime_smul := by
    unfold toySMul
    apply ComputableInPolyTime.bitsCons _ (.const [])
    apply ComputableInPolyTime.bool_and'
    · exact ComputableInPolyTime.binary_testBit (by fun_prop) (.const 0)
    · fun_prop

abbrev toyFamily : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator toyBase toyBase.self toyBase.self
    (fun _ a b => a * b)
    (fun _ a b => by change (a * 1) * (b * 1) = (a * b) * 1; simp)
    toyPair
    (fun _ a b =>
      (show ∀ a b : ZMod 2, toyPair ((), toyElement a, toyElement b) = toyElement (a * b)
        from by decide) a b)
    (by
      unfold toyPair
      apply ComputableInPolyTime.bitsCons _ (.const [])
      apply ComputableInPolyTime.bool_and' <;> fun_prop)

abbrev toyFormat : PairingFormat toyFamily Unit where
  publicDesc := Equiv.refl Unit |>.toEmbedding
  descriptionCap := 0
  scalarLength := 2
  elementCap := fun _ => 1
  descriptionFits := fun _ => by change 0 ≤ 0; decide
  elementFits := by
    intro s _ _
    cases s <;> change 1 ≤ 1 <;> decide
  orderFits := fun _ => by change 2 < 2 ^ 2; decide
  orderFloor := 2
  orderFloor_ge_two := by decide
  orderFloor_le := fun _ => by change 2 ≤ 2; decide

def framedBit {n k : ℕ} (P : Program Boolean.signature n k)
    (bit : Wire n k) : def_circuit n 3 :=
  let withTag := P.gate ⟨.const true, Fin.elim0⟩
  let withEnd := withTag.gate ⟨.const false, Fin.elim0⟩
  ⟨withEnd, ![.gate (Fin.last k).castSucc, bit.castAdd 2, .gate (Fin.last (k + 1))]⟩

def framedAnd {n : ℕ} (i j : Fin n) : def_circuit n 3 :=
  let P : Program Boolean.signature n 1 := .gate .empty ⟨.and, ![.input i, .input j]⟩
  framedBit P (.gate 0)

def framedXor {n : ℕ} (i j : Fin n) : def_circuit n 3 :=
  let P : Program Boolean.signature n 1 := .gate .empty ⟨.or, ![.input i, .input j]⟩
  let P := P.gate ⟨.and, ![.input i, .input j]⟩
  let P := P.gate ⟨.not, fun _ => .gate 1⟩
  let P := P.gate ⟨.and, ![.gate 0, .gate 2]⟩
  framedBit P (.gate 3)

def toyOperations (s : PairingSide) : PairingGroupCircuits toyFormat s 26 where
  zero := framedBit (.gate .empty ⟨.const false, Fin.elim0⟩) (.gate 0)
  generator := framedBit (.gate .empty ⟨.const true, Fin.elim0⟩) (.gate 0)
  add := framedXor 2 5
  neg := framedBit .empty (.input 2)
  smul := framedAnd 1 4
  zeroCorrect := by cases s <;> rintro ⟨⟩ <;> decide
  generatorCorrect := by cases s <;> rintro ⟨⟩ <;> decide
  addCorrect := by
    cases s <;> rintro ⟨⟩ a b <;> fin_cases a <;> fin_cases b <;> decide
  negCorrect := by
    cases s <;> rintro ⟨⟩ a <;> fin_cases a <;> decide
  smulCorrect := by
    cases s <;> rintro ⟨⟩ a b <;> fin_cases a <;> fin_cases b <;> decide
  zeroSize := by change 10 ≤ 26; decide
  generatorSize := by change 10 ≤ 26; decide
  addSize := by change 26 ≤ 26; decide
  negSize := by change 12 ≤ 26; decide
  smulSize := by change 17 ≤ 26; decide

/-- A two-element pairing with a one-point setup law and hand-written gate circuits. -/
abbrev twoElementPairing : def_pairing where
  family := toyFamily
  Desc := fun _ => Unit
  format := fun _ => toyFormat
  setup := fun _ => PMF.pure ()
  gateBound := fun _ => 26
  operations := fun _ => toyOperations
  orderCircuit _ :=
    let P : Program Boolean.signature 1 1 := .gate .empty ⟨.const false, Fin.elim0⟩
    ⟨P.gate ⟨.const true, Fin.elim0⟩, ![.gate 0, .gate 1]⟩
  orderCorrect := by rintro _ ⟨⟩; decide
  orderSize := by intro _; decide
  pairCircuit := fun _ => framedAnd 2 5
  pairCorrect := by
    rintro _ ⟨⟩ a b
    simp only [bilinearOfSmulGenerator_apply]
    fin_cases a <;> fin_cases b <;> decide
  pairSize := by intro _; decide

-- def:pairing. On the two generators the circuit returns the encoded target generator.
example :
    evalCircuit (twoElementPairing.pairCircuit 0)
      (bitsAppend (twoElementPairing.encodeDesc 0 ())
        (bitsAppend (twoElementPairing.encode .one 0 () 1)
          (twoElementPairing.encode .two 0 () 1))) = ![true, true, false] := by
  decide

-- A pairing that ignores its second input would identify these two outputs.
example :
    twoElementPairing.encode .target 0 () (twoElementPairing.pairing 0 () 1 0) ≠
      twoElementPairing.encode .target 0 () (twoElementPairing.pairing 0 () 1 1) := by
  simp only [def_pairing.pairing, bilinearOfSmulGenerator_apply]
  decide

-- def:bracket. Bracket the two entries separately.
example :
    (def_bracket twoElementPairing .two 0 () (fun _ : Fin 1 => ![0, 1]) 0) = ![0, 1] := by
  decide

-- A constant or transposed encoding cannot preserve the two distinct entries in this row.
example :
    def_bracket twoElementPairing .one 0 () (fun _ : Fin 1 => ![0, 1]) 0 1 ≠
      def_bracket twoElementPairing .one 0 () (fun _ : Fin 1 => ![0, 1]) 0 0 := by
  decide

-- The two ones cancel in the inner product over the order-two field.
example :
    pairMatrix twoElementPairing 0 ()
      (def_bracket twoElementPairing .one 0 () (fun _ : Fin 1 => ![1, 1]))
      (def_bracket twoElementPairing .two 0 () (fun _ : Fin 2 => ![1])) 0 0 = 0 := by
  simp only [pairMatrix, def_bracket, bracketElement, def_pairing.pairing, bilinearOfSmulGenerator_apply,
    Fin.sum_univ_two]
  decide

end Obfuscation.Sanity

end
