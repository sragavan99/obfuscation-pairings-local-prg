module

public import Obfuscation.Sanity.Pairing
public import CslibFrontier.Computability.Circuit.Boolean.ShannonConstruction
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace Obfuscation.Sanity

open Cslib.Circuits Cslib.Crypto Turing.MultiTapeTM

/-- Compile a finite bit table by disjoining its selected assignment indicators at each output. -/
def lookupCircuit {n o : ℕ} (table : def_bits n → def_bits o) : def_circuit n o :=
  (Circuit.pi fun j =>
    (Boolean.ShannonSynthesis.columnFormula
      (fun a => table ((Cslib.BitString.equivFin n).symm a) j)).toCircuit).comp
    (Boolean.mintermCircuit n)

theorem eval_lookupCircuit {n o : ℕ} (table : def_bits n → def_bits o) (x : def_bits n) :
    evalCircuit (lookupCircuit table) x = table x := by
  funext j
  simp only [lookupCircuit, Circuit.eval_comp, Circuit.eval_pi, Formula.eval_toCircuit,
    Boolean.ShannonSynthesis.eval_columnFormula, Boolean.eval_mintermCircuit]
  apply Bool.eq_iff_iff.mpr
  simp

/-- A table can read designated ports of a wider word. The size includes all those wider ports. -/
theorem lookupCircuit_size {n m o : ℕ} (table : def_bits n → def_bits o) (read : Fin n → Fin m) :
    circuitSize ((lookupCircuit table).mapInputs read) ≤ m + 2 * o + 3 * ((4 + o) * 2 ^ n) := by
  apply circuitSize_le_of_gateCount
  have indicators : (Boolean.mintermCircuit n).size ≤ 4 * 2 ^ n :=
    (Nat.le_add_right _ 3).trans (Boolean.size_mintermCircuit_add_three_le n)
  simp only [lookupCircuit, Circuit.mapInputs, Circuit.size_comp, Circuit.size_pi,
    Formula.size_toCircuit, Nat.add_mul]
  apply Nat.add_le_add indicators
  calc
    _ ≤ ∑ _ : Fin o, 2 ^ n := Finset.sum_le_sum (fun _ _ =>
      Boolean.ShannonSynthesis.size_columnFormula_le (Nat.two_pow_pos n) _)
    _ = o * 2 ^ n := by simp

def ternaryWord (tagged : Bool) (a : ℕ) : List Bool :=
  (if tagged then [true] else []) ++ [a.testBit 0, a.testBit 1]

def ternaryEncode (tagged : Bool) (a : ZMod 3) : List Bool :=
  ternaryWord tagged a.val

def ternaryRead (tagged : Bool) (w : List Bool) : ℕ :=
  ofBits (w.drop (if tagged then 1 else 0))

private theorem ternaryRead_encode (tagged : Bool) (a : ZMod 3) :
    ternaryRead tagged (ternaryEncode tagged a) = a.val := by
  cases tagged <;> fin_cases a <;> decide

theorem poly_ternaryWord {α : Type} {input : α ↪ List Bool} {a : α → ℕ}
    (ha : ComputableInPolyTime a input encNat) (tagged : Bool) :
    ComputableInPolyTime (fun x => ternaryWord tagged (a x)) input encBits := by
  unfold ternaryWord
  exact .bitsAppend (.const _) (.bitsCons (.binary_testBit ha (.const 0))
    (.bitsCons (.binary_testBit ha (.const 1)) (.const [])))

theorem poly_ternaryRead {α : Type} {input : α ↪ List Bool} {w : α → List Bool}
    (hw : ComputableInPolyTime w input encBits) (tagged : Bool) :
    ComputableInPolyTime (fun x => ternaryRead tagged (w x)) input encNat :=
  ComputableInPolyTime.bitsToNat.comp (.bitsDropWithInput hw (.const _))

abbrev ternaryBase (tagged : Bool) : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := toyDescription
  order := fun _ => 3
  prime_order := fun _ => Nat.prime_three
  Carrier := fun _ => ZMod 3
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  generator := fun _ => 1
  card_carrier := fun _ => Nat.card_zmod 3
  generator_ne_zero := fun _ => by decide
  encode := fun _ => ternaryEncode tagged
  encode_injective := by
    intro _ a b h
    apply ZMod.val_injective 3
    simpa only [ternaryRead_encode] using congrArg (ternaryRead tagged) h
  add := fun x => ternaryWord tagged ((ternaryRead tagged x.2.1 + ternaryRead tagged x.2.2) % 3)
  add_encode := by
    intro _ a b
    change ternaryWord tagged ((ternaryRead tagged (ternaryEncode tagged a) +
      ternaryRead tagged (ternaryEncode tagged b)) % 3) = ternaryWord tagged (a + b).val
    simp only [ternaryRead_encode, ZMod.val_add]
  smul := fun x => ternaryWord tagged ((x.2.1 * ternaryRead tagged x.2.2) % 3)
  smul_encode := by
    intro _ a x
    change ternaryWord tagged ((a * ternaryRead tagged (ternaryEncode tagged x)) % 3) =
      ternaryWord tagged (((a : ZMod 3) * x).val)
    have h : (a : ZMod 3) * x = (↑(a * x.val) : ZMod 3) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [ternaryRead_encode, h, ZMod.val_natCast]
  computableInPolyTime_order := .const 3
  computableInPolyTime_generator := .const _
  computableInPolyTime_add :=
    poly_ternaryWord (.binary_mod' (.binary_add'
      (poly_ternaryRead (by fun_prop) tagged) (poly_ternaryRead (by fun_prop) tagged)) (.const 3)) tagged
  computableInPolyTime_smul :=
    poly_ternaryWord (.binary_mod' (.binary_mul'
      (by fun_prop) (poly_ternaryRead (by fun_prop) tagged)) (.const 3)) tagged

abbrev ternarySecond : (ternaryBase false).Companion where
  Carrier := (ternaryBase true).Carrier
  addCommGroup := (ternaryBase true).addCommGroup
  module := (ternaryBase true).module
  generator := (ternaryBase true).generator
  card_carrier := (ternaryBase true).card_carrier
  generator_ne_zero := (ternaryBase true).generator_ne_zero
  encode := (ternaryBase true).encode
  encode_injective := (ternaryBase true).encode_injective
  add := (ternaryBase true).add
  add_encode := (ternaryBase true).add_encode
  smul := (ternaryBase true).smul
  smul_encode := (ternaryBase true).smul_encode
  computableInPolyTime_generator := (ternaryBase true).computableInPolyTime_generator
  computableInPolyTime_add := (ternaryBase true).computableInPolyTime_add
  computableInPolyTime_smul := (ternaryBase true).computableInPolyTime_smul

abbrev ternaryFamily : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator (ternaryBase false) ternarySecond (ternaryBase false).self
    (fun _ a b => a * b)
    (fun _ a b => by change (a * 1) * (b * 1) = (a * b) * 1; simp)
    (fun x => ternaryWord false ((ternaryRead false x.2.1 * ternaryRead true x.2.2) % 3))
    (fun _ (a b : ZMod 3) => by
      change ternaryWord false ((ternaryRead false (ternaryEncode false a) *
        ternaryRead true (ternaryEncode true b)) % 3) = ternaryWord false (a * b).val
      simp only [ternaryRead_encode, ZMod.val_mul])
    (poly_ternaryWord (.binary_mod' (.binary_mul'
      (poly_ternaryRead (by fun_prop) false) (poly_ternaryRead (by fun_prop) true)) (.const 3)) false)

abbrev ternaryFormat : PairingFormat ternaryFamily Unit where
  publicDesc := (Equiv.refl Unit).toEmbedding
  descriptionCap := 0
  scalarLength := 2
  elementCap := fun s => if s = .two then 3 else 2
  descriptionFits := fun _ => by change 0 ≤ 0; decide
  elementFits := by
    intro s d a
    cases s <;> first | change 2 ≤ 2 | change 3 ≤ 3
    all_goals decide
  orderFits := fun _ => by change 3 < 2 ^ 2; decide
  orderFloor := 3
  orderFloor_ge_two := by decide
  orderFloor_le := fun _ => by change 3 ≤ 3; decide

/-- Read a two-bit little-endian residue, reducing the unused word for three modulo three. -/
def ternaryScalar (bits : def_bits 2) : ZMod 3 :=
  ↑((bits 0).toNat + 2 * (bits 1).toNat)

abbrev ternaryFramed (s : PairingSide) (a : ZMod 3) :
    def_bits (ternaryFormat.elementLength s) :=
  match s with
  | .one => ternaryFormat.encode .one () a
  | .two => ternaryFormat.encode .two () a
  | .target => ternaryFormat.encode .target () a

/-- The second group has an extra leading payload bit, so the residue fields occur later. -/
def ternaryPayload (s : PairingSide) : Fin 2 → Fin (ternaryFormat.elementLength s) :=
  match s with
  | .one => ![1, 3]
  | .two => ![3, 5]
  | .target => ![1, 3]

def ternaryConstant {n o : ℕ} (word : def_bits o) : def_circuit n o :=
  (lookupCircuit (fun _ : def_bits 0 => word)).mapInputs Fin.elim0

def ternaryBinary (s : PairingSide) {n m : ℕ} (left : Fin 2 → Fin n)
    (right : Fin 2 → Fin m) (op : ZMod 3 → ZMod 3 → ZMod 3) :
    def_circuit (1 + (n + m)) (ternaryFormat.elementLength s) :=
  (lookupCircuit fun bits : def_bits (2 + 2) =>
    ternaryFramed s (op (ternaryScalar (bitsLeft bits)) (ternaryScalar (bitsRight bits)))).mapInputs
      (Fin.natAdd 1 ∘ Fin.append (Fin.castAdd m ∘ left) (Fin.natAdd n ∘ right))

abbrev ternaryOperations (s : PairingSide) :
    PairingGroupCircuits ternaryFormat s 600 where
  zero := ternaryConstant (ternaryFramed s 0)
  generator := ternaryConstant (ternaryFramed s 1)
  add := ternaryBinary s (ternaryPayload s) (ternaryPayload s) (· + ·)
  neg := (lookupCircuit fun bits => ternaryFramed s (-ternaryScalar bits)).mapInputs
    (Fin.natAdd 1 ∘ ternaryPayload s)
  smul := ternaryBinary s id (ternaryPayload s) (· * ·)
  zeroCorrect := by
    cases s <;> rintro ⟨⟩ <;> simp [ternaryConstant, eval_lookupCircuit]
  generatorCorrect := by
    cases s <;> rintro ⟨⟩ <;> simp [ternaryConstant, eval_lookupCircuit] <;> rfl
  addCorrect := by
    cases s <;> rintro ⟨⟩ a b <;>
      simp only [ternaryBinary, Circuit.eval_mapInputs, eval_lookupCircuit] <;>
      fin_cases a <;> fin_cases b <;> decide
  negCorrect := by
    cases s <;> rintro ⟨⟩ a <;>
      simp only [Circuit.eval_mapInputs, eval_lookupCircuit] <;> fin_cases a <;> decide
  smulCorrect := by
    cases s <;> rintro ⟨⟩ a b <;>
      simp only [ternaryBinary, Circuit.eval_mapInputs, eval_lookupCircuit] <;>
      fin_cases a <;> fin_cases b <;> decide
  zeroSize := (lookupCircuit_size _ _).trans (by cases s <;> decide)
  generatorSize := (lookupCircuit_size _ _).trans (by cases s <;> decide)
  addSize := (lookupCircuit_size _ _).trans (by cases s <;> decide)
  negSize := (lookupCircuit_size _ _).trans (by cases s <;> decide)
  smulSize := (lookupCircuit_size _ _).trans (by cases s <;> decide)

/-- The order-three test pairing has five-bit first-source and seven-bit second-source words. -/
abbrev threeElementPairing : def_pairing where
  family := ternaryFamily
  Desc := fun _ => Unit
  format := fun _ => ternaryFormat
  setup := fun _ => PMF.pure ()
  gateBound := fun _ => 600
  operations := fun _ => ternaryOperations
  orderCircuit := fun _ => ternaryConstant (pairingNatWord 2 3)
  orderCorrect := by rintro _ ⟨⟩; simp [ternaryConstant, eval_lookupCircuit]
  orderSize := fun _ => (lookupCircuit_size _ _).trans (by decide)
  pairCircuit := fun _ => ternaryBinary .target (ternaryPayload .one) (ternaryPayload .two) (· * ·)
  pairCorrect := by
    rintro _ ⟨⟩ a b
    simp only [ternaryBinary, Circuit.eval_mapInputs, eval_lookupCircuit, bilinearOfSmulGenerator_apply]
    fin_cases a <;> fin_cases b <;> decide
  pairSize := fun _ => (lookupCircuit_size _ _).trans (by decide)

example : ConstantOrder threeElementPairing 0 := ⟨3, fun _ _ => rfl⟩

-- At scalar two the second-source residue occupies a different position in the framed word.
example : threeElementPairing.encode .one 0 () 2 = ![true, false, true, true, false] ∧
    threeElementPairing.encode .two 0 () 2 = ![true, true, true, false, true, true, false] := by
  constructor <;> funext i <;> fin_cases i <;> decide

-- The encoded pairing reads the high residue bit in the second source and reduces modulo three.
example : evalCircuit (threeElementPairing.pairCircuit 0)
      (bitsAppend (threeElementPairing.encodeDesc 0 ())
        (bitsAppend (threeElementPairing.encode .one 0 () 2)
          (threeElementPairing.encode .two 0 () 2))) =
    threeElementPairing.encode .target 0 () 1 := by
  rw [threeElementPairing.pairCorrect]
  simp only [bilinearOfSmulGenerator_apply]
  decide

end Obfuscation.Sanity

end
