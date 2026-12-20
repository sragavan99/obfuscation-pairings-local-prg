module

public import Obfuscation.Statements.Assumptions.asm_dslpn
public import Obfuscation.Defs.LFN.PRGProcessing

/-!
Provenance: verifies-published — [RVV24] p. 21 on LFN generalizing sparse LPN over F₂, and `lem:dslpn-lfn`.
The paper uses the matrix itself as the description, with no overhead
(`cor:decision-sparse-lpn` (i)). Lean uses the fixed address-and-table format
instead and charges the circuit size of a matrix re-encoding processor to the
source test cap.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open scoped NNReal

/-- `lem:dslpn-lfn` derives a circuit Desc from the matrix shape. It encodes the increasing
support of each row and the parity table, with re-encoding cost at most 64m(nk(L+1)+2^k),
where L = ⌈log₂ n⌉. Law-level decision sparse LPN at (t + ov_sp, ε) pushes forward to LFN at
(t, ε) with the same noise and mass. When S exactly samples the encoded matrix law at size
sS, Desc ∘ S has size at most sS + |Desc|, its exact law is the description pushforward,
and it meets `asm_lfn` at the same parameters. Desc is fixed before all these inputs. -/
def lem_dslpn_lfn : Prop :=
  ∀ {n m k : ℕ} (hn : 0 < n), 0 < m → 0 < k → k ≤ n →
    ∃ Desc : def_circuit (m * n) (localDescLength n m k),
      (∀ A : SparseMat n m k, evalCircuit Desc (sparseMatEncode A) = sparseDescription A) ∧
      ov_sp (n := n) (m := m) (k := k) Desc ≤ sparsePostBound n m k ∧
      (∀ (Λ : PMF (SparseMat n m k)) (eta mu : unitInterval) (t : ℕ) (eps : ℝ≥0),
        dslpn_secure Λ eta mu (t + ov_sp (n := n) (m := m) (k := k) Desc) eps →
        lfn_secure (m := m) (d := k) hn (Λ.map sparseDescription) eta mu t eps) ∧
      ∀ (S : def_algo 0 (m * n)) (Λ : PMF (SparseMat n m k)) (sS : ℕ)
        (eta mu : unitInterval) (t : ℕ) (eps : ℝ≥0),
        asm_dslpn S Λ sS eta mu (t + ov_sp (n := n) (m := m) (k := k) Desc) eps →
        LFNSamplerBounded (prgLFNSampler S Desc) (sS + circuitSize Desc) ∧
        lfnSamplerLaw (prgLFNSampler S Desc) = Λ.map sparseDescription ∧
        asm_lfn (d := k) (m := m) hn (prgLFNSampler S Desc) eta mu t eps

end Obfuscation.Statements

end
