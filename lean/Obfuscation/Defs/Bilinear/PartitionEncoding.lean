module

public import Obfuscation.Defs.Bilinear.Partition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Cslib.Computability.Encoding.Basic

/-!
Provenance: new-here — `lem:matching-partition` (P4), adapted from [AMS12, Sec. 2.2].

The input is the delimited unary side followed by the unary cap. The machine
can determine the normalized cap by stopping at the first blank or after B²
cap symbols. It returns the exceptional cells and each matching as explicit
lists of binary row and column indices.
-/

@[expose] public section

namespace Obfuscation.Bilinear

open Cslib Cslib.Encoding
open Turing.MultiTapeTM

/-- Power-of-two sides and positive caps. -/
def PartitionInput :=
  { p : ℕ × ℕ // (∃ s : ℕ, p.1 = 2 ^ s) ∧ 0 < p.2 }

def partitionInputEncoding : PartitionInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans (Cslib.Encoding.encProd encUnary encUnary)

abbrev PartitionDescription := List (ℕ × ℕ) × List (List (ℕ × ℕ))

def partitionDescription {B : ℕ} (P : Partition B) : PartitionDescription :=
  let describe := fun cells : Finset (GridCell B) =>
    ((gridCellOrder B).filter fun c => decide (c ∈ cells)).map fun c => (c.1.val, c.2.val)
  (describe P.exceptional, P.matchingOrder.map describe)

def partitionOutputEncoding : PartitionDescription ↪ List Bool :=
  let cell := Cslib.Encoding.encProd Cslib.Encoding.encNat Cslib.Encoding.encNat
  Cslib.Encoding.encProd (encList cell) (encList (encList cell))

def partitionProcedure (p : PartitionInput) : PartitionDescription :=
  partitionDescription (partition p.val.1 p.val.2)

/-- Cap normalization commutes with the mathematical construction. -/
theorem partition_cap_normalization (B r : ℕ) :
    partition B r = partition B (min r (B ^ 2)) := by
  simp only [partition, min_assoc, min_self]

/-- (P4) in the library model, with resource bounds polynomial in the side itself. -/
def PartitionPolynomialTime : Prop :=
  ComputableInPolyTime partitionProcedure partitionInputEncoding partitionOutputEncoding ∧
  ∃ time space : ℕ → ℕ, PolynomiallyBounded time ∧ PolynomiallyBounded space ∧
    ComputableInTimeAndSpace partitionProcedure partitionInputEncoding partitionOutputEncoding
      (fun p => time p.val.1) (fun p => space p.val.1)

end Obfuscation.Bilinear

end
