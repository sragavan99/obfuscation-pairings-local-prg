module

public import Obfuscation.Statements.rem_prg_from_hypothesis
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.SPRG.BundleXorCircuit
import Obfuscation.Lib.SPRG.GeneratorBounds
import Obfuscation.Lib.SPRG.GeneratorRegimes
import Obfuscation.Lib.SPRG.GeneratorSampler
import Obfuscation.Lib.SPRG.GeneratorUniformSupport
import Obfuscation.Lib.SPRG.GeneratorTransfer
import Obfuscation.Lib.SPRG.TapeWiringLaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
This file checks the generator family at every length in `rem:prg-from-hypothesis`.

Outside Lean: `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime`
(`ComputableInPolyTime.id'`, `const`), `CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives`
(`comp`, `prod`, `of_enc_eq`), `CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives`
(`cons'`), `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List`
(`bitsAppend`), `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat`
(`unary_mul'`), `CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends`
(`unary_to_binary`), `Init.Data.Nat.Basic` (`Nat.pow_le_pow_left`, `Nat.mul_pow`), and
`Mathlib.Algebra.Polynomial.Eval.Defs` (`Polynomial.eval_C`, `eval_X`, `eval_mul`, `eval_pow`).
-/

public noncomputable section

namespace Obfuscation.Theorem

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime Obfuscation.SPRG
open Obfuscation.Statements (subexponentialGap subexponentialTestSize)
open scoped Classical NNReal

private def activeGenerator {B : Family} {e : ℕ} (C : TapePrefixCircuits B e)
    (compression : ℚ) (k : ℕ) : def_gen k :=
  let m := generatorNativeSeed compression k
  let h := generatorTapeCount e compression k
  let width := tapeWiringLength m B.arity e (2 * k)
  { wiringWidth := h * width
    sampleWiring := compiledIndexSampler h (B.atLength m).idSampler (C.compile m (2 * k))
    step := bundleXorStep (generatorTapeCount_mul_le e compression k) (C.run m (2 * k)) }

private def inactiveGenerator (k : ℕ) : def_gen k :=
  def_gen.unindexed (Compiler.literal (fun _ => false))

private def everyLengthGenerator {B : Family} {e : ℕ} (C : TapePrefixCircuits B e)
    (compression : ℚ) : GenFamily :=
  fun k => if generatorIsActive B e compression k then activeGenerator C compression k
    else inactiveGenerator k

private theorem activeGenerator_computable {B : Family} {e : ℕ} (C : TapePrefixCircuits B e)
    (hId : B.IdUniform) {compression : ℚ} (hComp : (compression : ℝ) < 1) :
    let G := activeGenerator C compression
    ComputableInPolyTime (fun k => (G k).wiringWidth) encUnary encUnary ∧
    ComputableInPolyTime (fun k => (G k).sampleWiring.coins) encUnary encUnary ∧
    ComputableInPolyTime (fun k => (G k).sampleWiring.circuit.code) encUnary Boolean.encCode ∧
    ComputableInPolyTime (fun k => (G k).step.code) encUnary Boolean.encCode := by
  have hm := computable_generatorNativeSeed hComp
  have hh := computable_generatorTapeCount e hComp
  have hr : ComputableInPolyTime (fun k : ℕ => 2 * k) encUnary encUnary := unary_mul' (const 2) id'
  have hq := (TapeWiring.computable_tapeLength e).comp hm
  have hw := (computable_tapeWiringLength B.arity e).comp (hm.prod hr)
  have hCoins := (computable_idSampler_coins hId).comp hm
  have hSamp := (computable_idSampler_code hId).comp hm
  have hCompile := C.compileCode.comp (hm.prod hr)
  have hRun := C.runCode.comp (hm.prod hr)
  dsimp only [activeGenerator]
  refine ⟨unary_mul' hh hw, unary_mul' hh hCoins, ?_, ?_⟩
  · exact computable_compiledIndexSampler_code (A := fun k =>
      (B.atLength (generatorNativeSeed compression k)).idSampler) hh hCoins hSamp hCompile
  · exact computable_bundleXorStep_code (generatorTapeCount_mul_le e compression)
      (fun k => C.run (generatorNativeSeed compression k) (2 * k)) hh hw hq hr id' hRun

private theorem everyLengthGenerator_resources {B : Family} {e : ℕ} (C : TapePrefixCircuits B e)
    (hId : B.IdUniform) {compression : ℚ} (hComp : (compression : ℝ) < 1) {onset : ℕ}
    (hActive : ∀ k ≥ onset, 2 ≤ k → generatorIsActive B e compression k) :
    (∃ sizeExponent, ∀ k ≥ 2, GenBounded (everyLengthGenerator C compression k) sizeExponent) ∧
      GenUniform (everyLengthGenerator C compression) := by
  obtain ⟨hWidth, hCoins, hSample, hStep⟩ := activeGenerator_computable C hId hComp
  have hAgree (k : ℕ) (hk : onset ≤ k) (hk2 : 2 ≤ k) :
      activeGenerator C compression k = everyLengthGenerator C compression k := by
    simp only [everyLengthGenerator, ite_eq_left (hActive k hk hk2)]
  constructor
  · exact genBounded_of_eventualWords (G := everyLengthGenerator C compression) (onset := onset)
      (hWidth.prod (hCoins.prod (hSample.prod hStep)))
      (fun k hk hk2 => congrArg Compiler.defGenWords (hAgree k hk hk2))
  · have hWidths := cons' (unary_to_binary.comp hWidth) (cons' (unary_to_binary.comp hCoins)
      (const ([] : List ℕ)))
    have hCodes := cons' (Compiler.computable_projectCodeWord.comp hSample)
      (cons' (Compiler.computable_projectCodeWord.comp hStep) (const ([] : List (List Bool))))
    have hPrint : ComputableInPolyTime (fun k => GenCircuitDescriptions (activeGenerator C compression k))
        encUnary encBits :=
      ComputableInPolyTime.bitsAppend (hWidths.of_enc_eq (encD := encBits) fun _ => rfl)
        (hCodes.of_enc_eq (encD := encBits) fun _ => rfl)
    exact genUniform_of_eventualPrinter (onset := onset) hPrint
      (fun k hk hk2 => congrArg GenCircuitDescriptions (hAgree k hk hk2))

private theorem everyLengthGenerator_realizes {B : Family} {e : ℕ} (C : TapePrefixCircuits B e)
    (hB : B.Valid) (he : B.costExponent ≤ e) (compression : ℚ) :
    RealizesGenerator B e compression (everyLengthGenerator C compression) := by
  intro k hk
  dsimp only
  constructor
  · intro active
    let m := generatorNativeSeed compression k
    let h := generatorTapeCount e compression k
    let q := tapeLength m e
    let A := B.atLength m
    have hm : 0 < m := generatorNativeSeed_pos compression (show 0 < k by omega)
    have fits : A.TapeFits e := A.tapeFits_of_seedCosts (hB.2.2.1 m hm).2.2 he
    let realizes (g : def_gen k) : Prop :=
      ∃ (hw : h * tapeWiringLength m B.arity e (2 * k) = g.wiringWidth)
        (hq : A.seedSampler.coins ≤ q) (hUsed : h * q ≤ k),
        g.sampleWiring.coins = h * A.idSampler.coins ∧
        g.sampleWiring.law Fin.elim0 = (independentIndices A h).map
          (fun indices => cast (congrArg def_bits hw) (compiledBundle A B.arity e active.2 indices)) ∧
        ∀ (indices : Fin h → def_bits A.indexWidth),
          (∀ v, indices v ∈ A.indexLaw.support) → ∀ seed,
          evalCircuit g.step (bitsAppend
            (cast (congrArg def_bits hw) (compiledBundle A B.arity e active.2 indices)) seed) =
            xorPrefix A hq active.2 indices (fun j => seed (Fin.castLE hUsed j))
    change realizes (everyLengthGenerator C compression k)
    rw [everyLengthGenerator, ite_eq_left active]
    refine ⟨rfl, fits.2.1, generatorTapeCount_mul_le e compression k, rfl, ?_, ?_⟩
    · exact compiledIndexSampler_law_bundle C hm active.2
    · intro indices hIndices seed
      exact eval_bundleXorStep_xorPrefix A fits.2.1 active.2
        (generatorTapeCount_mul_le e compression k) (C.run m (2 * k))
        (fun v => A.tapeWiring B.arity e (indices v) active.2) indices seed
        (fun v tape => C.runCorrect m (2 * k) hm active.2 fits (indices v) (hIndices v) tape)
  · intro inactive
    rw [everyLengthGenerator, ite_eq_right inactive]
    refine ⟨rfl, rfl, fun x => ?_⟩
    exact (Compiler.eval_mapInputs (Compiler.literal (fun _ : Fin (2 * k) => false))
      (Fin.natAdd 0) x).trans (Compiler.eval_literal _ _)

/-- The uniformly printed generator family, its concrete transfer and both security regimes. -/
theorem exists_generatorFamily (B : Family) (hB : B.Valid) (e : ℕ) (cS : ℝ) (cG : ℚ)
    (he : B.costExponent ≤ e) (hcS : 0 < cS) (hcG : 0 < cG)
    (hRange : (cG : ℝ) < min cS B.stretch / (1 + min cS B.stretch)) :
    ∃ (compression : ℚ) (G : GenFamily) (sizeExponent activityOnset : ℕ) (indexBound : Polynomial ℕ),
      0 < compression ∧ (compression : ℝ) < B.stretch / (1 + B.stretch) ∧
      (cG : ℝ) < min (compression : ℝ) (cS * (1 - (compression : ℝ))) ∧
      (∀ k ≥ 2, GenBounded (G k) sizeExponent) ∧ GenUniform G ∧ RealizesGenerator B e compression G ∧
      (∀ k ≥ 2, ∀ active : generatorIsActive B e compression k,
        let m := generatorNativeSeed compression k
        let h := generatorTapeCount e compression k
        let D := B.atLength m
        ∃ compile : def_circuit D.indexWidth (tapeWiringLength m B.arity e (2 * k)),
          (∀ I ∈ D.indexLaw.support, evalCircuit compile I = D.tapeWiring B.arity e I active.2) ∧
          circuitSize compile ≤ indexBound.eval (k + 1) ∧
          ∀ (theta : unitInterval), 0 < (theta : ℝ) → ∀ (t : ℕ) (eps : ℝ≥0),
            D.Secure theta (t + h * circuitSize compile + 4 * k + outputLength m B.stretch) eps →
            def_gen_secure (G k) t
              (Real.toNNReal (Trees.geometricWeight h theta) * eps + MainConstruction.badMass theta h)) ∧
      (∀ k ≥ activityOnset, 2 ≤ k → generatorIsActive B e compression k) ∧
      (∀ (theta : unitInterval), 0 < (theta : ℝ) → ∀ onsetS, PRGSubexp B theta cS onsetS →
        ∃ onsetG, ∀ k ≥ onsetG, 2 ≤ k →
          def_gen_secure (G k) (subexponentialTestSize k (cG : ℝ))
            (subexponentialGap k (cG : ℝ) 1)) ∧
      (∀ (theta : unitInterval), 0 < (theta : ℝ) → PRGPoly B theta cS →
        ∀ b : ℕ, ∃ (rate : ℝ) (onsetG : ℕ), 0 < rate ∧ rate ≤ 1 ∧
          ∀ k ≥ onsetG, 2 ≤ k → def_gen_secure (G k) ((k + 1) ^ b)
            (subexponentialGap k (cG : ℝ) rate)) := by
  obtain ⟨compression, hComp, hCompLt, hGap⟩ := exists_generatorCompression hcS hB.2.1 hcG hRange
  obtain ⟨onset, hActive⟩ := eventual_generatorIsActive hB.2.1 e hComp hCompLt
  obtain ⟨C⟩ := exists_tapePrefixCircuits B hB e
  let G := everyLengthGenerator C compression
  have hCompOne := generatorCompression_lt_one hB.2.1 hCompLt
  have hId := hB.2.2.2.1
  obtain ⟨⟨sizeExponent, hBounded⟩, hUniform⟩ := everyLengthGenerator_resources C hId hCompOne hActive
  have hRealizes := everyLengthGenerator_realizes C hB he compression
  obtain ⟨c, d, hCompile⟩ := C.compile_sizeBound hId
  let indexBound : Polynomial ℕ := Polynomial.C (c * 3 ^ d) * Polynomial.X ^ d
  have hConcrete (k : ℕ) (hk : 2 ≤ k) (active : generatorIsActive B e compression k) :
      let m := generatorNativeSeed compression k
      let h := generatorTapeCount e compression k
      let D := B.atLength m
      ∃ compile : def_circuit D.indexWidth (tapeWiringLength m B.arity e (2 * k)),
        (∀ I ∈ D.indexLaw.support, evalCircuit compile I = D.tapeWiring B.arity e I active.2) ∧
        circuitSize compile ≤ indexBound.eval (k + 1) ∧
        ∀ (theta : unitInterval), 0 < (theta : ℝ) → ∀ (t : ℕ) (eps : ℝ≥0),
          D.Secure theta (t + h * circuitSize compile + 4 * k + outputLength m B.stretch) eps →
          def_gen_secure (G k) t
            (Real.toNNReal (Trees.geometricWeight h theta) * eps + MainConstruction.badMass theta h) := by
    let m := generatorNativeSeed compression k
    have hm := generatorNativeSeed_pos compression (show 0 < k by omega)
    have hLe := generatorNativeSeed_le (by exact_mod_cast hComp.le) (show 0 < k by omega)
    have hOk := C.compileCorrect m (2 * k) hm active.2
    refine ⟨C.compile m (2 * k), hOk, ?_, ?_⟩
    · have hDim : m + 2 * k + 1 ≤ 3 * (k + 1) := by dsimp only [m]; omega
      have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hDim d)
      simpa only [indexBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow, Nat.mul_pow, Nat.mul_assoc] using (hCompile m (2 * k)).trans this
    · intro theta _ t eps hSecure
      exact hRealizes.secure_at hk active (C.compile m (2 * k)) hOk theta t eps hSecure
  exact ⟨compression, G, sizeExponent, onset, indexBound, hComp, hCompLt, hGap, hBounded,
    hUniform, hRealizes, hConcrete, hActive,
    generatorRegimeTransfer hB.2.1 hcS hcG hComp hCompLt hGap hConcrete hActive⟩

end Obfuscation.Theorem

end
