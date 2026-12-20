module

public import Obfuscation.Defs.Circuits
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace Obfuscation

/-- The two source groups and the target of an asymmetric pairing. -/
inductive PairingSide where
  | one
  | two
  | target
  deriving DecidableEq

namespace PairingSide

open Cslib.Crypto

/-- The group on the specified side of the pairing. -/
abbrev Carrier (P : PairingGroupFamily) (s : PairingSide) (d : P.G₀.Desc) : Type :=
  match s with
  | .one => P.G₀.Carrier d
  | .two => P.G₁.Carrier d
  | .target => P.GT.Carrier d

instance (P : PairingGroupFamily) (s : PairingSide) (d : P.G₀.Desc) :
    AddCommGroup (s.Carrier P d) := by
  cases s
  · exact P.G₀.addCommGroup d
  · exact P.G₁.addCommGroup d
  · exact P.GT.addCommGroup d

instance (P : PairingGroupFamily) (s : PairingSide) (d : P.G₀.Desc) :
    Module (ZMod (P.G₀.order d)) (s.Carrier P d) := by
  cases s
  · exact P.G₀.module d
  · exact P.G₁.module d
  · exact P.GT.module d

/-- The distinguished nonzero generator on one side of the pairing. -/
def generator (P : PairingGroupFamily) (s : PairingSide) (d : P.G₀.Desc) :
    s.Carrier P d :=
  match s with
  | .one => P.G₀.generator d
  | .two => P.G₁.generator d
  | .target => P.GT.generator d

/-- The underlying cslib encoding before fixed-width padding. -/
def word (P : PairingGroupFamily) (s : PairingSide) (d : P.G₀.Desc) :
    s.Carrier P d → List Bool :=
  match s with
  | .one => P.G₀.encode d
  | .two => P.G₁.encode d
  | .target => P.GT.encode d

theorem word_injective (P : PairingGroupFamily) (s : PairingSide) (d : P.G₀.Desc) :
    Function.Injective (s.word P d) := by
  cases s
  · exact P.G₀.encode_injective d
  · exact P.G₁.encode_injective d
  · exact P.GT.encode_injective d

end PairingSide

/-- A fixed-width little-endian unsigned integer word. -/
def pairingNatWord (width value : ℕ) : def_bits width :=
  fun i => value.testBit i.val

theorem pairingNatWord_injective {width a b : ℕ} (ha : a < 2 ^ width)
    (hb : b < 2 ^ width) (h : pairingNatWord width a = pairingNatWord width b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · exact congrFun h (⟨i, hi⟩ : Fin width)
  · have hpow : 2 ^ width ≤ (2 : ℕ) ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow), Nat.testBit_lt_two_pow (hb.trans_le hpow)]

open Cslib.Crypto in
/-- The parameters and fixed-width representations shared by all group operations at one index. -/
structure PairingFormat (P : PairingGroupFamily) (Desc : Type) where
  publicDesc : Desc ↪ P.G₀.Desc
  descriptionCap : ℕ
  scalarLength : ℕ
  elementCap : PairingSide → ℕ
  descriptionFits : ∀ d, (P.G₀.encDesc (publicDesc d)).length ≤ descriptionCap
  elementFits : ∀ s d x, (s.word P (publicDesc d) x).length ≤ elementCap s
  orderFits : ∀ d, P.G₀.order (publicDesc d) < 2 ^ scalarLength
  orderFloor : ℕ
  orderFloor_ge_two : 2 ≤ orderFloor
  orderFloor_le : ∀ d, orderFloor ≤ P.G₀.order (publicDesc d)

namespace PairingFormat

open Cslib.Crypto

variable {P : PairingGroupFamily} {Desc : Type} (F : PairingFormat P Desc)

/-- The prime order fixed by a public description. -/
abbrev order (d : Desc) : ℕ := P.G₀.order (F.publicDesc d)

/-- The scalar ring for the public description. -/
abbrev Scalar (d : Desc) : Type := ZMod (F.order d)

/-- The elements of the chosen group for this description. -/
abbrev Carrier (s : PairingSide) (d : Desc) : Type := s.Carrier P (F.publicDesc d)

/-- The framed description width, including padding. -/
abbrev descriptionLength : ℕ := 2 * F.descriptionCap + 1

/-- The framed element width on the given side, including padding. -/
abbrev elementLength (s : PairingSide) : ℕ := 2 * F.elementCap s + 1

/-- The encoded public description. -/
def encodeDesc (d : Desc) : def_bits F.descriptionLength :=
  Cslib.BitString.ofList _ (Cslib.BitString.padWord F.descriptionCap (P.G₀.encDesc (F.publicDesc d)))

/-- The encoded group element, with padding fixed by the public index and side. -/
def encode (s : PairingSide) (d : Desc) (x : F.Carrier s d) : def_bits (F.elementLength s) :=
  Cslib.BitString.ofList _ (Cslib.BitString.padWord (F.elementCap s) (s.word P (F.publicDesc d) x))

/-- The canonical residue encoded in the same width as the group order. -/
def encodeScalar (d : Desc) (a : F.Scalar d) : def_bits F.scalarLength :=
  pairingNatWord _ a.val

theorem encodeDesc_injective : Function.Injective F.encodeDesc :=
  fun d d' h => F.publicDesc.injective (P.G₀.encDesc.injective
    (Cslib.BitString.word_eq_of_paddedBits_eq (F.descriptionFits d) (F.descriptionFits d') h))

theorem encode_injective (s : PairingSide) (d : Desc) : Function.Injective (F.encode s d) :=
  fun x y h => s.word_injective P (F.publicDesc d)
    (Cslib.BitString.word_eq_of_paddedBits_eq (F.elementFits s d x) (F.elementFits s d y) h)

theorem encodeScalar_injective (d : Desc) : Function.Injective (F.encodeScalar d) := by
  intro a b h
  apply ZMod.val_injective _
  exact pairingNatWord_injective (a.val_lt.trans (F.orderFits d))
    (b.val_lt.trans (F.orderFits d)) h

end PairingFormat

/-- All group operations needed by the reductions, on their fixed-width input and output words. -/
structure PairingGroupCircuits {P : Cslib.Crypto.PairingGroupFamily} {Desc : Type}
    (F : PairingFormat P Desc) (s : PairingSide) (g : ℕ) where
  zero : def_circuit F.descriptionLength (F.elementLength s)
  generator : def_circuit F.descriptionLength (F.elementLength s)
  add : def_circuit (F.descriptionLength + (F.elementLength s + F.elementLength s))
    (F.elementLength s)
  neg : def_circuit (F.descriptionLength + F.elementLength s) (F.elementLength s)
  smul : def_circuit (F.descriptionLength + (F.scalarLength + F.elementLength s))
    (F.elementLength s)
  zeroCorrect : ∀ d, evalCircuit zero (F.encodeDesc d) = F.encode s d 0
  generatorCorrect : ∀ d, evalCircuit generator (F.encodeDesc d) =
    F.encode s d (PairingSide.generator P s (F.publicDesc d))
  addCorrect : ∀ d x y, evalCircuit add
    (bitsAppend (F.encodeDesc d) (bitsAppend (F.encode s d x) (F.encode s d y))) =
      F.encode s d (x + y)
  negCorrect : ∀ d x, evalCircuit neg (bitsAppend (F.encodeDesc d) (F.encode s d x)) =
    F.encode s d (-x)
  smulCorrect : ∀ d a x, evalCircuit smul
    (bitsAppend (F.encodeDesc d) (bitsAppend (F.encodeScalar d a) (F.encode s d x))) =
      F.encode s d (a • x)
  zeroSize : circuitSize zero ≤ g
  generatorSize : circuitSize generator ≤ g
  addSize : circuitSize add ≤ g
  negSize : circuitSize neg ≤ g
  smulSize : circuitSize smul ≤ g

/-- `def:pairing` packages sampled asymmetric prime-order groups, their fixed-width encodings,
and circuits for the operations on those encodings. -/
structure def_pairing where
  family : Cslib.Crypto.PairingGroupFamily
  Desc : ℕ → Type
  format : ∀ κ, PairingFormat family (Desc κ)
  setup : ∀ κ, PMF (Desc κ)
  /-- A common circuit size bound for the encoded operations. -/
  gateBound : ℕ → ℕ
  operations : ∀ κ s, PairingGroupCircuits (format κ) s (gateBound κ)
  orderCircuit : ∀ κ, def_circuit (format κ).descriptionLength (format κ).scalarLength
  orderCorrect : ∀ κ d, evalCircuit (orderCircuit κ) ((format κ).encodeDesc d) =
    pairingNatWord (format κ).scalarLength ((format κ).order d)
  orderSize : ∀ κ, circuitSize (orderCircuit κ) ≤ gateBound κ
  pairCircuit : ∀ κ, def_circuit
    ((format κ).descriptionLength + ((format κ).elementLength .one + (format κ).elementLength .two))
    ((format κ).elementLength .target)
  pairCorrect : ∀ κ d x y, evalCircuit (pairCircuit κ) (bitsAppend ((format κ).encodeDesc d)
      (bitsAppend ((format κ).encode .one d x) ((format κ).encode .two d y))) =
    (format κ).encode .target d (family.pair ((format κ).publicDesc d) x y)
  pairSize : ∀ κ, circuitSize (pairCircuit κ) ≤ gateBound κ

namespace def_pairing

variable (F : def_pairing)

/-- The unpadded description selected from the underlying family. -/
abbrev publicDesc (κ : ℕ) : F.Desc κ ↪ F.family.G₀.Desc := (F.format κ).publicDesc

abbrev descriptionLength (κ : ℕ) : ℕ := (F.format κ).descriptionLength
abbrev scalarLength (κ : ℕ) : ℕ := (F.format κ).scalarLength
abbrev elementLength (s : PairingSide) (κ : ℕ) : ℕ := (F.format κ).elementLength s
abbrev orderFloor (κ : ℕ) : ℕ := (F.format κ).orderFloor

theorem orderFloor_ge_two (κ : ℕ) : 2 ≤ F.orderFloor κ := (F.format κ).orderFloor_ge_two

abbrev order (κ : ℕ) (d : F.Desc κ) : ℕ := (F.format κ).order d

theorem orderFloor_le (κ : ℕ) (d : F.Desc κ) : F.orderFloor κ ≤ F.order κ d :=
  (F.format κ).orderFloor_le d

abbrev Scalar (κ : ℕ) (d : F.Desc κ) : Type := (F.format κ).Scalar d
abbrev Carrier (s : PairingSide) (κ : ℕ) (d : F.Desc κ) : Type := (F.format κ).Carrier s d

/-- The fixed-width public description supplied to a test or a circuit. -/
abbrev encodeDesc (κ : ℕ) : F.Desc κ → def_bits (F.descriptionLength κ) :=
  (F.format κ).encodeDesc

/-- The fixed-width encoded element on the given side. -/
abbrev encode (s : PairingSide) (κ : ℕ) (d : F.Desc κ) :
    F.Carrier s κ d → def_bits (F.elementLength s κ) :=
  (F.format κ).encode s d

/-- The fixed-width encoded canonical residue. -/
abbrev encodeScalar (κ : ℕ) (d : F.Desc κ) : F.Scalar κ d → def_bits (F.scalarLength κ) :=
  (F.format κ).encodeScalar d

/-- The distinguished generator on the given side. -/
abbrev generator (s : PairingSide) (κ : ℕ) (d : F.Desc κ) : F.Carrier s κ d :=
  PairingSide.generator F.family s (F.publicDesc κ d)

/-- The bilinear pairing between the two source groups. -/
abbrev pairing (κ : ℕ) (d : F.Desc κ) (u : F.Carrier .one κ d) (v : F.Carrier .two κ d) :
    F.Carrier .target κ d :=
  F.family.pair (F.publicDesc κ d) u v

end def_pairing

/-- All group descriptions that can occur at this index have the same prime order. -/
def ConstantOrder (F : def_pairing) (κ : ℕ) : Prop :=
  ∃ q, ∀ d ∈ (F.setup κ).support, F.order κ d = q

/-- A scalar in brackets denotes its multiple of the generator on the specified side. -/
def bracketElement (F : def_pairing) (s : PairingSide) (κ : ℕ) (d : F.Desc κ)
    (a : F.Scalar κ d) : F.Carrier s κ d :=
  a • F.generator s κ d

/-- `def:bracket` applies the generator embedding entrywise to a scalar matrix. -/
def def_bracket (F : def_pairing) (s : PairingSide) (κ : ℕ) (d : F.Desc κ)
    {ι ι' : Type} (A : Matrix ι ι' (F.Scalar κ d)) : Matrix ι ι' (F.Carrier s κ d) :=
  fun i j => bracketElement F s κ d (A i j)

/-- Pair two matrices by taking the sum of the entrywise pairings over the inner index. -/
def pairMatrix (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {ι ι' ι'' : Type} [Fintype ι']
    (A : Matrix ι ι' (F.Carrier .one κ d)) (B : Matrix ι' ι'' (F.Carrier .two κ d)) :
    Matrix ι ι'' (F.Carrier .target κ d) :=
  fun i j => ∑ a, F.pairing κ d (A i a) (B a j)

theorem pair_bracketElement (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (a b : F.Scalar κ d) :
    F.pairing κ d (bracketElement F .one κ d a) (bracketElement F .two κ d b) =
      bracketElement F .target κ d (a * b) :=
  F.family.pair_smul_generator_smul_generator a b

/-- The matrix pairing computes the bracket of the scalar matrix product. -/
theorem pairMatrix_bracket (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    {ι ι' ι'' : Type} [Fintype ι'] (A : Matrix ι ι' (F.Scalar κ d))
    (B : Matrix ι' ι'' (F.Scalar κ d)) :
    pairMatrix F κ d (def_bracket F .one κ d A) (def_bracket F .two κ d B) =
      def_bracket F .target κ d (A * B) := by
  funext i j
  unfold pairMatrix def_bracket
  simp only [pair_bracketElement]
  simp only [Matrix.mul_apply, bracketElement, Finset.sum_smul]

end Obfuscation

end
