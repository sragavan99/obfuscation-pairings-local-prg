module

public import Obfuscation.Defs.Circuits
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Obfuscation

/-!
Provenance: published-definition — [RVV24] LocalFunction(t, n, m) (p. 20) and the description remark (p. 21).

Lean encodes each address most significant bit first and reads it modulo n.
Each block ends with a 2^d-bit truth table.
-/

open Cslib

/-- Width of one address, including the zero-width address of the unique element of `Fin 1`. -/
def lfnAddressWidth (n : ℕ) : ℕ := Nat.clog 2 n

/-- Width of one output block: its address fields followed by its truth table. -/
def localBlockLength (n d : ℕ) : ℕ := d * lfnAddressWidth n + 2 ^ d

/-- Total description width for `m` output blocks. -/
def localDescLength (n m d : ℕ) : ℕ := m * localBlockLength n d

/-- `def:local-desc` uses an unrestricted string of the specified width. -/
abbrev LocalDesc (n m d : ℕ) := def_bits (localDescLength n m d)

/-- Read a string as a binary numeral, most significant bit first. -/
def lfnBinaryIndex {w : ℕ} (x : def_bits w) : Fin (2 ^ w) :=
  BitString.equivFin w (fun i => x i.rev)

/-- Read an address modulo the positive seed length. -/
def lfnDecodeAddress {n : ℕ} (hn : 0 < n) (x : def_bits (lfnAddressWidth n)) : Fin n :=
  ⟨(lfnBinaryIndex x).val % n, Nat.mod_lt _ hn⟩

/-- Encode a zero-based address in canonical binary, most significant bit first. -/
def lfnEncodeAddress {n : ℕ} (a : Fin n) : def_bits (lfnAddressWidth n) :=
  let k : Fin (2 ^ lfnAddressWidth n) :=
    ⟨a.val, a.isLt.trans_le (Nat.le_pow_clog (by decide) n)⟩
  fun i => (BitString.equivFin (lfnAddressWidth n)).symm k i.rev

@[simp] theorem lfnDecodeAddress_encode {n : ℕ} (hn : 0 < n) (a : Fin n) :
    lfnDecodeAddress hn (lfnEncodeAddress a) = a := by
  apply Fin.ext
  simp [lfnDecodeAddress, lfnBinaryIndex, lfnEncodeAddress, Nat.mod_eq_of_lt a.isLt]

/-- Look up a table entry using the input bits in address order. -/
def lfnTableEval {d : ℕ} (P : def_bits (2 ^ d)) (x : def_bits d) : Bool :=
  P (lfnBinaryIndex x)

/-- Put address fields and a truth table in each output block. -/
def localDescEncode {n m d : ℕ} (addresses : Fin m → Fin d → Fin n)
    (tables : Fin m → def_bits (2 ^ d)) : LocalDesc n m d :=
  BitString.blocksEquiv.symm fun j =>
    bitsAppend (BitString.blocksEquiv.symm fun i => lfnEncodeAddress (addresses j i)) (tables j)

/-- The addresses of an output in the fixed-width description. -/
def localAddresses {n m d : ℕ} (hn : 0 < n) (F : LocalDesc n m d) (j : Fin m) :
    Fin d → Fin n := fun i =>
  lfnDecodeAddress hn (BitString.block (bitsLeft (BitString.block F j)) i)

/-- Evaluate the described function on a seed. -/
def localEval {n m d : ℕ} (hn : 0 < n) (F : LocalDesc n m d) (s : def_bits n) : def_bits m :=
  fun j => lfnTableEval (bitsRight (BitString.block F j)) (fun i => s (localAddresses hn F j i))

@[simp] theorem localEval_encode {n m d : ℕ} (hn : 0 < n)
    (addresses : Fin m → Fin d → Fin n) (tables : Fin m → def_bits (2 ^ d))
    (s : def_bits n) (j : Fin m) :
    localEval hn (localDescEncode addresses tables) s j =
      lfnTableEval (tables j) (fun i => s (addresses j i)) := by
  let addr : Fin m → def_bits (d * lfnAddressWidth n) := fun j =>
    BitString.blocksEquiv.symm (fun i => lfnEncodeAddress (addresses j i))
  let block : Fin m → def_bits (d * lfnAddressWidth n + 2 ^ d) := fun j =>
    bitsAppend (addr j) (tables j)
  have hblock := congrFun (BitString.block_blocksEquiv_symm block) j
  have hleft : bitsLeft (block j) = addr j := by
    funext i
    exact Fin.append_left _ _ _
  have hright : bitsRight (block j) = tables j := by
    funext i
    exact Fin.append_right _ _ _
  change lfnTableEval (bitsRight (BitString.block (BitString.blocksEquiv.symm block) j))
    (fun i => s (lfnDecodeAddress hn
      (BitString.block (bitsLeft (BitString.block (BitString.blocksEquiv.symm block) j)) i))) = _
  rw [hblock, hleft, hright]
  simp only [addr, BitString.block_blocksEquiv_symm, lfnDecodeAddress_encode]

/-- Each output depends on some set of at most `d` seed coordinates. -/
def IsLocal {n m : ℕ} (d : ℕ) (f : def_bits n → def_bits m) : Prop :=
  ∀ j : Fin m, ∃ S : Finset (Fin n), S.card ≤ d ∧
    ∀ x y : def_bits n, (∀ i ∈ S, x i = y i) → f x j = f y j

end Obfuscation

end
