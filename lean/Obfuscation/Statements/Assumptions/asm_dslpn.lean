module

public import Obfuscation.Defs.LFN.SparseMat
public import Obfuscation.Statements.Assumptions.asm_lfn

/-!
Provenance: published-definition — [RVV24] Definition 7 for q = 2 and `asm:decision-sparse-lpn`.
Lean uses the exact law of a circuit on bounded fair coins and bounds its circuit size.
The predicate takes the dimensions, Bernoulli rate, good mass, test cap and gap as inputs.
-/

@[expose] public noncomputable section

namespace Obfuscation

open scoped NNReal

/-- The law-level decision sparse LPN predicate. All three matrix laws have exact weight k in
every row, with 0 < m, 0 < k ≤ n and positive µ. One Good/Bad split of mass µ works for
all size-t tests at gap ε. Both views reveal
the row-major matrix from Good. The labels are As plus independent Bernoulli noise in the
planted view and independent uniform bits in the random view. -/
def dslpn_secure {n m k : ℕ} (Λ : PMF (SparseMat n m k)) (eta mu : unitInterval)
    (t : ℕ) (eps : ℝ≥0) : Prop :=
  0 < m ∧ 0 < k ∧ k ≤ n ∧ 0 < (mu : ℝ) ∧
    ∃ G B : PMF (SparseMat n m k), Λ = lfnMixture mu G B ∧
      def_indist t eps (dslpnPlanted eta G) (dslpnRand G)

/-- `asm:decision-sparse-lpn` adds a sampler S producing the row-major encoding of law Λ
exactly with a circuit-size bound sS, and requires `dslpn_secure` of Λ. The family-level stretch,
noise schedule and constant lower bound on good mass belong to the instance corollary. -/
def asm_dslpn {n m k : ℕ} (S : def_algo 0 (m * n)) (Λ : PMF (SparseMat n m k))
    (sS : ℕ) (eta mu : unitInterval) (t : ℕ) (eps : ℝ≥0) : Prop :=
  lfnSamplerLaw S = Λ.map sparseMatEncode ∧ LFNSamplerBounded S sS ∧
    dslpn_secure Λ eta mu t eps

/-- The law-level security predicate for independent uniform exact-weight rows.
The family witnesses impose the stretch and additional restrictions on k and m.
A bounded-coin realization can use pointwise domination. -/
def dslpn_uniform_secure {n m k : ℕ} (hkn : k ≤ n) (eta mu : unitInterval)
    (t : ℕ) (eps : ℝ≥0) : Prop :=
  dslpn_secure (sparseUniform (m := m) hkn) eta mu t eps

end Obfuscation

end
