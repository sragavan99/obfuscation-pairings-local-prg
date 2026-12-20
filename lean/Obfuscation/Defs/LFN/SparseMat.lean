module

public import Obfuscation.Defs.LFN.Laws
public import CslibFrontier.Computability.Circuit.Parallel
public import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Obfuscation

open Cslib Cslib.Circuits

/-- The support of a binary row is the set of positions containing a one. -/
def sparseRowSupport {n : ℕ} (row : def_bits n) : Finset (Fin n) :=
  Finset.univ.filter fun i => row i = true

/-- A binary row with exactly `k` ones. -/
abbrev SparseRow (n k : ℕ) := {row : def_bits n // (sparseRowSupport row).card = k}

/-- `def:sparsemat` consists of `m` rows, each of exact weight `k`. -/
abbrev SparseMat (n m k : ℕ) := Fin m → SparseRow n k

/-- Encode the matrix row-major, using all `m * n` bits. -/
def sparseMatEncode {n m k : ℕ} (A : SparseMat n m k) : def_bits (m * n) :=
  BitString.blocksEquiv.symm fun j => (A j).val

/-- Sample the rows independently and uniformly at exact weight `k`. -/
noncomputable def sparseUniform {n m k : ℕ} (hkn : k ≤ n) : PMF (SparseMat n m k) := by
  letI : Nonempty (SparseRow n k) := by
    let support : Finset (Fin n) := Finset.univ.map ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩
    let row : def_bits n := fun i => decide (i ∈ support)
    have hs : sparseRowSupport row = support := by
      ext i
      simp [sparseRowSupport, row]
    exact ⟨⟨row, by simp [hs, support]⟩⟩
  exact Cslib.Probability.PMF.pi fun _ : Fin m =>
    Cslib.Probability.PMF.uniformOfFintype (SparseRow n k)

/-- Matrix multiplication over the Boolean ring `𝔽₂`. -/
def sparseMatEval {n m k : ℕ} (A : SparseMat n m k) (s : def_bits n) : def_bits m :=
  fun j => dotProduct s (A j).val

/-- The `k`-input parity table in most-significant-bit-first order. -/
def lfnParityTable (k : ℕ) : def_bits (2 ^ k) :=
  fun i => Cslib.parity k (fun j => (BitString.equivFin k).symm i j.rev)

/-- The LFN description lists each row's support in increasing order, with a parity table. -/
def sparseDescription {n m k : ℕ} (A : SparseMat n m k) : LocalDesc n m k :=
  localDescEncode
    (fun j => (sparseRowSupport (A j).val).orderEmbOfFin (A j).property)
    (fun _ => lfnParityTable k)

/-- The planted sparse LPN view reveals the row-major matrix followed by the noisy product. -/
noncomputable def dslpnPlanted {n m k : ℕ} (eta : unitInterval) (G : PMF (SparseMat n m k)) :
    BitLaw (m * n + m) :=
  lfnPlantedView sparseMatEncode sparseMatEval eta G

/-- The random sparse LPN view reveals the matrix with independent uniform labels. -/
noncomputable def dslpnRand {n m k : ℕ} (G : PMF (SparseMat n m k)) : BitLaw (m * n + m) :=
  lfnRandomView sparseMatEncode m G

/-- Re-encode the matrix while passing the label field through. -/
def sparsePostCircuit {n m k : ℕ}
    (Desc : def_circuit (m * n) (localDescLength n m k)) :
    def_circuit (m * n + m) (localDescLength n m k + m) :=
  Desc.parallel (Circuit.wiring Boolean.signature (id : Fin m → Fin m))

/-- circuit size charged to the sparse LPN test cap. -/
def ov_sp {n m k : ℕ} (Desc : def_circuit (m * n) (localDescLength n m k)) : ℕ :=
  circuitSize (sparsePostCircuit (n := n) (m := m) (k := k) Desc)

/-- The prefix-count and selection cap with absolute constant 64. -/
def sparsePostBound (n m k : ℕ) : ℕ :=
  64 * m * (n * k * (lfnAddressWidth n + 1) + 2 ^ k)

end Obfuscation

end
