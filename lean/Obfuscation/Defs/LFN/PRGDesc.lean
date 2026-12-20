module

public import Obfuscation.Defs.LFN.LocalDesc
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Obfuscation

open Cslib

/-- Evaluate the indexed generator on the supplied private seed. -/
def localPRGEval {n m w : ℕ} (E : def_circuit (w + n) m) (I : def_bits w)
    (s : def_bits n) : def_bits m :=
  evalCircuit E (bitsAppend I s)

/-- The probes for constructing the wiring, represented by their supports. -/
def prgProbeSets (n d : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.range (d + 1)).biUnion fun r => (Finset.univ : Finset (Fin n)).powersetCard r

/-- For each output, collect addresses with a witness pair among the probes. -/
def prgProbeAddresses {n m w : ℕ} (E : def_circuit (w + n) m) (I : def_bits w)
    (d : ℕ) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    ∃ S ∈ prgProbeSets n d, i ∈ S ∧
      localPRGEval E I (fun a => decide (a ∈ S)) j ≠
      localPRGEval E I (fun a => decide (a ∈ S.erase i)) j

/-- Use the detected addresses in increasing order, keeping the first `d` addresses. -/
def prgAddressList {n m w : ℕ} (E : def_circuit (w + n) m) (d : ℕ) (j : Fin m)
    (I : def_bits w) : List (Fin n) :=
  (prgProbeAddresses E I d j).sort.take d

/-- Interpret a truth-table index on the selected addresses, with every other seed bit zero. -/
def prgTableSeed {n d : ℕ} (addresses : List (Fin n)) (entry : Fin (2 ^ d)) : def_bits n :=
  fun a => (List.ofFn fun i : Fin d => (addresses[i.val]? == some a) &&
    (BitString.equivFin d).symm entry i.rev).any id

/-- `def:prg-desc` uses probing to produce the LFN description.
Unused address slots are filled with zero and ignored by the table. Taking the first `d`
detected addresses extends the definition to unsupported indices with more essential addresses. -/
def prgProbedDescription {n m d w : ℕ} (hn : 0 < n)
    (E : def_circuit (w + n) m) (I : def_bits w) : LocalDesc n m d :=
  localDescEncode
    (fun j i => (prgAddressList E d j I).getD i.val ⟨0, hn⟩)
    (fun j entry => localPRGEval E I (prgTableSeed (d := d) (prgAddressList E d j I) entry) j)

/-- A size cap for the probing and address-and-table encoder.
The factor depending on `d` covers the explicit truth tables, including at `n = 1`. -/
def prgDescBound (n d sE m : ℕ) : ℕ :=
  256 * (2 ^ d + 1) ^ 4 * (n ^ d + sE + m + 1) ^ 4

end Obfuscation

end
