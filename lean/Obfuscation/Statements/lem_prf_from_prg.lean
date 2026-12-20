module

public import Obfuscation.Defs.FE1.MainPrimitives

/-!
Provenance: new-here — `lem:prf-from-prg` and `rem:prg-from-hypothesis`.
The tree is from [GGM86], and puncturing follows [BW13], [BGI14] and [KPTZ13].
The single-key-width syntax is from [BV15] Definition 2.3 and Remark 2.4.

One circuit receives the full encoded key and input, with the same topology
in both modes. The real and ideal views each contain a genuine punctured
key and differ only in the value paired with it. `puncturedExpansionView`
projects away the constant mode and zero root. The compiler's `TapeKey`
also has per-depth wirings and returns zero at the puncture. This statement
uses one raw index tuple and the paper's total evaluator.
The raw-index implementation witness realizes the same doubling generator
on sampled indices. The tape-fit proof is supplied by the valid family
and e ≥ e₀.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.FE1 Obfuscation.Theorem
open scoped NNReal

/-- `lem:prf-from-prg` states the common evaluator and the punctured-key gap. -/
def lem_prf_from_prg : Prop :=
  ∀ (B : SPRG.Family) (e : ℕ), B.Valid → B.costExponent ≤ e →
    ∃ (steps : XorDoublingFamily B e) (stepBound securityReserve : Polynomial ℕ),
      RealizesXorDoubling B e steps ∧
      ∀ (m h : ℕ), 0 < m → 0 < h →
        let k := h * SPRG.tapeLength m e
        let D := B.atLength m
        ∀ (hq : D.seedSampler.coins ≤ SPRG.tapeLength m e)
          (fit : 2 * k ≤ SPRG.outputLength m B.stretch),
          let w := h * D.indexWidth
          let step : def_bits w → def_prg k := Compiler.fixPrefix (steps m h)
          ∀ (i R : ℕ), 0 < i → 0 < R →
            let JR := expansionNodes k R
            JR ≤ 2 * ((R + k - 1) / k) - 1 ∧
            (∃ C : def_circuit (prfKeyWidth w k i + i) R,
              circuitSize C ≤ (i + JR + 1) * stepBound.eval (m + h + 1) ∧
              ∀ (key : PRFKey w k i) (x : def_bits i),
                evalCircuit C (bitsAppend (encodePRFKey key) x) = prfEval step key x R) ∧
            (∀ (key : PRFKey w k i) (hole x : def_bits i),
              key.punctured = false → x ≠ hole →
                prfEval step (prfPuncture step key hole) x R = prfEval step key x R) ∧
            ∀ (t : ℕ) (epsG : ℝ≥0),
              XorSecure (h := h) D hq fit (t + securityReserve.eval (m + h + i + R + 1)) epsG →
                ∀ hole : def_bits i, def_indist t ((2 * i + JR) * epsG)
                  (prfView D (h := h) step hole R true) (prfView D (h := h) step hole R false)

end Obfuscation.Statements

end
