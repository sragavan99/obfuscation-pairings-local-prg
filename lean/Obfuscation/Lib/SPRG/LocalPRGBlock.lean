module

public import Obfuscation.Defs.Theorem.LocalPRGInstance
public import Obfuscation.Lib.SPRG.IdentitySeed
public import Obfuscation.Lib.SPRG.ProbeUniform
public import Obfuscation.Lib.CompilerTapeEvaluation
public import Obfuscation.Proofs.lem_prg_lfn

/-!
Outside Lean: `Cslib.Computability.Circuit.Composition` (`Circuit.eval_append`),
`Mathlib.Probability.ProbabilityMassFunction.Constructions`
(`PMF.mem_support_map_iff`, `PMF.map_comp`, `PMF.map_id`),
`Mathlib.Analysis.SpecialFunctions.Pow.Real` (`Real.rpow_le_rpow_of_exponent_le`), and
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives`
(`ComputableInPolyTime.const`, `ComputableInPolyTime.snd`, `ComputableInPolyTime.snd'`).

The construction in `cor:local-prg` keeps the sampled index and generator,
with a unary length header and an output prefix. The canonical probing
description supplies exact rows. The sampler identity uses the same circuit
model as the size bound.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Cslib.Circuits Turing.MultiTapeTM
open Obfuscation.Theorem (LocalPRGFamily headerIndex)

/-- The public header contains n ones and one zero. -/
def localPRGHeader (n : ℕ) : def_bits (n + 1) := fun j => decide (j.val < n)

/-- Prepend a fixed header, leaving the source sampler's random tape unchanged. -/
def localIndexSampler (L : LocalPRGFamily) (n : ℕ) : def_algo 0 (n + 1 + L.indexWidth n) :=
  ⟨(L.sampler n).coins, (Compiler.literal (localPRGHeader n)).append (L.sampler n).circuit⟩

theorem localIndexSampler_law (L : LocalPRGFamily) (n : ℕ) :
    lfnSamplerLaw (localIndexSampler L n) = (lfnSamplerLaw (L.sampler n)).map (headerIndex n) := by
  unfold lfnSamplerLaw def_algo.law
  rw [PMF.map_comp]
  apply congrArg ((uniformBits (L.sampler n).coins).map)
  funext tape
  simp only [def_algo.run, localIndexSampler, Circuit.eval_append, Compiler.eval_literal]
  rfl

theorem localPRG_prefix_fits (L : LocalPRGFamily) {d b : ℕ} {tauPrime : ℝ} {tau : ℚ}
    (hL : L.Valid d tauPrime b) (htau : (tau : ℝ) ≤ tauPrime) (n : ℕ) (hn : 0 < n) :
    outputLength n (tau : ℝ) ≤ L.outputWidth n := by
  refine Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le ?_ ?_) |>.trans (hL.2.2.2 n hn).1
  · exact_mod_cast hn
  · linarith

/-- The direct block with the first floor(n^(1+τ)) source outputs. -/
def localPRGBlock (L : LocalPRGFamily) (d : ℕ) (tau : ℚ)
    (fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n) : Family where
  arity := d
  stretch := (tau : ℝ)
  costExponent := 3
  atLength n := {
    indexWidth := n + 1 + L.indexWidth n
    idSampler := localIndexSampler L n
    wire := fun publicIndex j => if hn : 0 < n then
      probedRow hn (prgProbedDescription (d := d) hn (L.evaluator n) (bitsRight publicIndex))
        (Fin.castLE (fit n hn) j)
      else ⟨0, Fin.elim0, fun _ => false⟩
    evaluate := fun publicIndex seed j => if hn : 0 < n then
      localPRGEval (L.evaluator n) (bitsRight publicIndex) seed (Fin.castLE (fit n hn) j)
      else false
    publicCapacity := 0
    publicString := fun _ => []
    seedSampler := copySeed n }

theorem localPRGBlock_law (L : LocalPRGFamily) (d : ℕ) (tau : ℚ)
    (fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n) (n : ℕ) :
    ((localPRGBlock L d tau fit).atLength n).indexLaw =
      (lfnSamplerLaw (L.sampler n)).map (headerIndex n) := localIndexSampler_law L n

theorem localPRGBlock_support (L : LocalPRGFamily) (d : ℕ) (tau : ℚ)
    (fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n) (n : ℕ)
    (publicIndex : def_bits (n + 1 + L.indexWidth n)) :
    publicIndex ∈ ((localPRGBlock L d tau fit).atLength n).indexLaw.support ↔
      ∃ I ∈ (lfnSamplerLaw (L.sampler n)).support, headerIndex n I = publicIndex := by
  refine Iff.trans (Iff.of_eq ?_)
    (PMF.mem_support_map_iff (headerIndex n) (lfnSamplerLaw (L.sampler n)) publicIndex)
  exact congrArg (fun p : BitLaw (n + 1 + L.indexWidth n) => publicIndex ∈ p.support)
    (localPRGBlock_law L d tau fit n)

theorem localPRGBlock_seedLaw (L : LocalPRGFamily) (d : ℕ) (tau : ℚ)
    (fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n) (n : ℕ)
    (I : def_bits (n + 1 + L.indexWidth n)) :
    ((localPRGBlock L d tau fit).atLength n).seedLaw I = uniformBits n := by
  change (uniformBits n).map ((copySeed n).run (frame 0 [])) = uniformBits n
  rw [show (copySeed n).run (frame 0 []) = id from funext (copySeed_run n _)]
  exact PMF.map_id _

theorem localPRGBlock_evaluate (L : LocalPRGFamily) (d : ℕ) (tau : ℚ)
    (fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n) (n : ℕ) (hn : 0 < n)
    (I : def_bits (L.indexWidth n)) (seed : def_bits n) (j : Fin (outputLength n (tau : ℝ))) :
    ((localPRGBlock L d tau fit).atLength n).evaluate (headerIndex n I) seed j =
      localPRGEval (L.evaluator n) I seed (Fin.castLE (fit n hn) j) := by
  simp [localPRGBlock, headerIndex, hn, bitsAppend]

theorem localPRGBlock_wire (L : LocalPRGFamily) (d : ℕ) (tau : ℚ)
    (fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n) (n : ℕ) (hn : 0 < n)
    (I : def_bits (L.indexWidth n)) (j : Fin (outputLength n (tau : ℝ))) :
    ((localPRGBlock L d tau fit).atLength n).wire (headerIndex n I) j =
      probedRow hn (prgProbedDescription (d := d) hn (L.evaluator n) I) (Fin.castLE (fit n hn) j) := by
  simp [localPRGBlock, headerIndex, hn, bitsAppend]

theorem localPRGBlock_direct {L : LocalPRGFamily} {d b : ℕ} {tauPrime : ℝ} {tau : ℚ}
    (hL : L.Valid d tauPrime b) (htau : 0 < tau)
    {fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n}
    (hId : (localPRGBlock L d tau fit).IdUniform)
    (hWire : (localPRGBlock L d tau fit).WireUniform) :
    L.DirectInstance d tau (localPRGBlock L d tau fit) := by
  let B := localPRGBlock L d tau fit
  have hValid : B.Valid := by
    refine ⟨hL.1, by change 0 < (tau : ℝ); exact_mod_cast htau, ?_, hId, hWire,
      ⟨fun _ => [], ComputableInPolyTime.const [], fun _ _ _ _ => rfl⟩, ?_, ?_⟩
    · intro n hn
      have hlog := copySeed_log_bound n hn
      have hBudget := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ n)
      refine ⟨?_, ?_, ?_⟩
      · intro publicIndex hI j
        simp [B, localPRGBlock, hn, probedRow]
      · change ∀ publicIndex : def_bits (n + 1 + L.indexWidth n),
          publicIndex ∈ ((localPRGBlock L d tau fit).atLength n).indexLaw.support →
          ∀ (seed : def_bits n) (j : Fin (outputLength n (tau : ℝ))), _
        intro publicIndex hI seed j
        obtain ⟨I, hSource, rfl⟩ := (localPRGBlock_support L d tau fit n publicIndex).mp hI
        calc
          _ = localPRGEval (L.evaluator n) I seed (Fin.castLE (fit n hn) j) :=
            localPRGBlock_evaluate L d tau fit n hn I seed j
          _ = localEval (m := L.outputWidth n) (d := d) hn
              (prgProbedDescription hn (L.evaluator n) I) seed (Fin.castLE (fit n hn) j) :=
            congrFun (congrFun
              (prgProbed_eval hn (L.evaluator n) I ((hL.2.2.2 n hn).2.2.2 I hSource)).symm seed) _
          _ = _ := congrArg (fun row : Row n => row.eval seed)
            (localPRGBlock_wire L d tau fit n hn I j).symm
      · simp only [AtLength.SeedCosts, B, localPRGBlock, List.length_nil, Nat.cast_zero]
        change (∀ I ∈ (B.atLength n).indexLaw.support, 0 ≤ (0 : ℕ) ∧
          0 ≤ (n : ℝ) * Real.logb 2 ((n : ℝ) + 2) ^ 3) ∧
          (n : ℝ) ≤ (n : ℝ) * Real.logb 2 ((n : ℝ) + 2) ^ 3 ∧
          (circuitSize (copySeed n).circuit : ℝ) ≤ (n : ℝ) * Real.logb 2 ((n : ℝ) + 2) ^ 3
        rw [copySeed_size, Nat.cast_mul, Nat.cast_ofNat, mul_comm (3 : ℝ)]
        exact ⟨fun _ _ => ⟨le_rfl, by linarith⟩, by linarith, hBudget⟩
    · refine ⟨fun p => p.2.2, (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).snd', ?_⟩
      intro n hn
      dsimp only
      intro p hp tape
      exact congrArg List.ofFn (copySeed_run n _ tape).symm
    · exact ⟨_, copySeed_printer, fun _ _ => rfl⟩
  refine ⟨hValid, rfl, rfl, rfl, ?_⟩
  intro n hn
  exact ⟨rfl, fun _ => rfl, copySeed_size n, ⟨rfl, fun _ seed => copySeed_run n _ seed⟩,
    rfl, fit n hn, rfl, localPRGBlock_law L d tau fit n,
    fun I _ => localPRGBlock_evaluate L d tau fit n hn I⟩

end Obfuscation.SPRG

end
