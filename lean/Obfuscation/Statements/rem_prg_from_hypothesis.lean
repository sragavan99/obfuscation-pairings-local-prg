module

public import Obfuscation.Defs.Theorem.GeneratorSupply
public import Obfuscation.Defs.Theorem.MainConstruction
public import Obfuscation.Defs.Trees.FirstGood

/-!
Provenance: new-here — `rem:prg-from-hypothesis`.

At a native length m, h independent indices and an h-tuple of q(m)-bit tapes
produce the XOR of r h q(m) output bits if r h ≥ 2 and the prefix fits.
At any positive mass threshold θ, with the index tuple given to the test, the full gap is
σ_h(θ) ε + (1−θ)^h, where σ_h is the geometric sum. The source circuit-size cap includes
one index compilation, the full challenge ports and three times the requested
output length. At fixed padded tape exponent the index compiler has one polynomial
size bound for all native lengths and prefix choices. At r = 2 an iterated doubling
step gives one-time encryption and a
puncturable PRF with respective gaps 2 J_S ε_G and (2i + J_R) ε_G, with extra
polynomial processing at test size t. One polynomial bounds the doubling step for
all native lengths and component counts and one bounds processing across the
native lengths, component counts, input and output widths. A positive-length
expansion to ℓ bits uses at most 2⌈ℓ/(h q(m))⌉−1 nodes. The real punctured marginal
is the same on both sides. See `lem:xor-generator` for the raw-index reserve and
the bound σ_h(θ) ≤ min(h, 1/θ). See `lem:sym-from-prg` and `lem:prf-from-prg`
for the word interfaces used in the paper's main proof.

The generator at every length uses a prefix form with an inactive branch.
It meets the `def_gen`, `GenBounded` and `GenUniform` interfaces,
and the hardness power c_G can be any positive rational below ν/(1+ν),
ν = min(c,τ). The polynomial regime puts the hardness power before the cap.
The family supplies actual compiled-wiring laws and tape use, with the inactive
zero-valued step specified. At each active k it turns the concrete SPRG bound at
cap t + h C_idx#(m,2k) + 4k + floor(m^(1+τ)) into def_gen security at cap t with
gap σ_h(θ) ε + (1−θ)^h. Here C_idx# is the circuit size of the chosen index compiler,
bounded by one polynomial in k.

The construction witnesses are fixed before θ. The paper's obfuscator uses
the member at the one length that the shape fixes (`def:main-obfuscator`). The
Lean main construction instead takes the whole every-length family as its
generator input; its compiler uses the member at its exact seed length. The
additive reserve in the signed test pays for every compiled description and for
prefix processing.

The one-time pad and puncturable PRF use standard constructions [GGM86, BW13,
BGI14, KPTZ13]. The concrete losses allow two passes along the puncture path
and use an unrevealed encryption key.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.Theorem
open scoped NNReal

/-- `rem:prg-from-hypothesis` supplies the fully secure XOR generator and its compiler family. -/
def rem_prg_from_hypothesis : Prop :=
  ∀ (B : SPRG.Family), B.Valid →
    (∀ e, B.costExponent ≤ e → ∃ compilationBound : Polynomial ℕ,
      ∀ (m h r : ℕ), 0 < m → 0 < h → 0 < r → 2 ≤ r * h →
      let q := SPRG.tapeLength m e
      let D := B.atLength m
      let ell := r * h * q
      ∀ (hq : D.seedSampler.coins ≤ q) (hL : ell ≤ SPRG.outputLength m B.stretch),
        ∃ compile : def_circuit D.indexWidth (SPRG.tapeWiringLength m B.arity e ell),
          (∀ I ∈ D.indexLaw.support, evalCircuit compile I = D.tapeWiring B.arity e I hL) ∧
          circuitSize compile ≤ compilationBound.eval (m + h + r + 1) ∧
          ∀ (theta : unitInterval), 0 < (theta : ℝ) → ∀ (t : ℕ) (eps : ℝ≥0), D.Secure theta
              (t + circuitSize compile + SPRG.outputLength m B.stretch + 3 * ell) eps →
            def_indist t
              (Real.toNNReal (Obfuscation.Trees.geometricWeight h theta) * eps +
                MainConstruction.badMass theta h)
              (xorReal D (h := h) hq hL) (xorIdeal D h ell)) ∧
    (∀ e, B.costExponent ≤ e → ∃ stepBound processing : Polynomial ℕ,
      ∀ (m h : ℕ), 0 < m → 0 < h →
      let q := SPRG.tapeLength m e
      let k := h * q
      let D := B.atLength m
      ∀ (hq : D.seedSampler.coins ≤ q) (hL : 2 * k ≤ SPRG.outputLength m B.stretch),
        ∃ step : (Fin h → def_bits D.indexWidth) → def_prg k,
          (∀ indices, circuitSize (step indices) ≤ stepBound.eval (m + h + 1)) ∧
          (∀ indices, (∀ v, indices v ∈ D.indexLaw.support) →
            ∀ seed, evalCircuit (step indices) seed = xorPrefix D hq hL indices seed) ∧
          (∀ length, 0 < length → expansionNodes k length ≤ 2 * ((length + k - 1) / k) - 1) ∧
          (∀ indices (root : def_bits k) (length : ℕ) (message : def_bits length) (j : Fin length),
            ((message + treeExpand (step indices) root length) j ^^
              treeExpand (step indices) root length j) = message j) ∧
          (∀ indices (root : def_bits k) (i length : ℕ) (hole x : def_bits i), x ≠ hole →
            (treeEvalPunc (step indices) (treePuncture (step indices) root hole) x).map
              (fun leaf => treeExpand (step indices) leaf length) =
              some (treeExpand (step indices) (def_tree (step indices) root x) length)) ∧
          ∀ (t i symLength prfLength : ℕ) (eps : ℝ≥0), 0 < symLength → 0 < prfLength →
            def_indist (t + processing.eval (m + h + i + symLength + prfLength + 1)) eps
              (xorReal D (h := h) hq hL) (xorIdeal D h (2 * k)) →
            (∀ x y : def_bits symLength, def_indist t (2 * expansionNodes k symLength * eps)
              (symmetricCiphertext D h step x) (symmetricCiphertext D h step y)) ∧
            (∀ hole : def_bits i, def_indist t ((2 * i + expansionNodes k prfLength) * eps)
              (puncturedExpansionView (length := prfLength) D h step hole true)
              (puncturedExpansionView (length := prfLength) D h step hole false))) ∧
    ∀ (e : ℕ) (cS : ℝ) (cG : ℚ), B.costExponent ≤ e → 0 < cS → 0 < cG →
      (cG : ℝ) < min cS B.stretch / (1 + min cS B.stretch) →
      ∃ (compression : ℚ) (G : GenFamily) (sizeExponent activityOnset : ℕ)
        (indexBound : Polynomial ℕ),
        0 < compression ∧ (compression : ℝ) < B.stretch / (1 + B.stretch) ∧
        (cG : ℝ) < min (compression : ℝ) (cS * (1 - (compression : ℝ))) ∧
        (∀ k ≥ 2, GenBounded (G k) sizeExponent) ∧ GenUniform G ∧
        RealizesGenerator B e compression G ∧
        (∀ k ≥ 2, ∀ active : generatorIsActive B e compression k,
          let m := generatorNativeSeed compression k
          let h := generatorTapeCount e compression k
          let D := B.atLength m
          ∃ compile : def_circuit D.indexWidth (SPRG.tapeWiringLength m B.arity e (2 * k)),
            (∀ I ∈ D.indexLaw.support, evalCircuit compile I = D.tapeWiring B.arity e I active.2) ∧
            circuitSize compile ≤ indexBound.eval (k + 1) ∧
            ∀ (theta : unitInterval), 0 < (theta : ℝ) → ∀ (t : ℕ) (eps : ℝ≥0),
              D.Secure theta (t + h * circuitSize compile + 4 * k + SPRG.outputLength m B.stretch) eps →
              def_gen_secure (G k) t
                (Real.toNNReal (Obfuscation.Trees.geometricWeight h theta) * eps +
                  MainConstruction.badMass theta h)) ∧
        (∀ k ≥ activityOnset, 2 ≤ k → generatorIsActive B e compression k) ∧
        (∀ (theta : unitInterval), 0 < (theta : ℝ) → ∀ onsetS, PRGSubexp B theta cS onsetS →
          ∃ onsetG, ∀ k ≥ onsetG, 2 ≤ k →
            def_gen_secure (G k) (subexponentialTestSize k (cG : ℝ))
              (subexponentialGap k (cG : ℝ) 1)) ∧
        (∀ (theta : unitInterval), 0 < (theta : ℝ) → PRGPoly B theta cS →
          ∀ b : ℕ, ∃ (rate : ℝ) (onsetG : ℕ), 0 < rate ∧ rate ≤ 1 ∧
            ∀ k ≥ onsetG, 2 ≤ k → def_gen_secure (G k) ((k + 1) ^ b)
              (subexponentialGap k (cG : ℝ) rate))

end Obfuscation.Statements

end
