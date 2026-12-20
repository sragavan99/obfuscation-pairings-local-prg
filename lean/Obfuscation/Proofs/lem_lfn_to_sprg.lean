module

public import Obfuscation.Statements.lem_lfn_to_sprg
import Obfuscation.Lib.SPRG.LFNIndexWireUniform
import Obfuscation.Lib.SPRG.LFNNoiseKernel
import Obfuscation.Lib.SPRG.LFNSeedLaw
import Obfuscation.Lib.SPRG.LFNSeedUniform
import Obfuscation.Lib.SPRG.LFNTransfer

/-!
Outside Lean: `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime`
(`ComputableInPolyTime.const`), `Mathlib.Data.Rat.Cast.Order` (`Rat.cast_pos`),
and `Init.Data.Nat.Lemmas` (`Nat.le_mul_of_pos_right`).
The construction and probability estimates use the canonical index, the
seed circuit and tape law, the
signed bucket correction, and the capped test transfer.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Obfuscation.Theorem Turing.MultiTapeTM

private def lfnBlock {A k : ℕ} {rho : ℝ} (S : LFNSamplerFamily k rho)
    (Q : LFNIndex.IndexCompiler A k rho) (hA : 14 ≤ A) : Family where
  arity := k + 2 * A
  stretch := (lfnGeneratorStretch A : ℝ)
  costExponent := 4
  atLength m :=
    { indexWidth := LFNIndex.indexWidth A k m
      idSampler := Q.sampler S m
      wire := fun I j => LFNIndex.wire A k I j.val
      evaluate := fun I seed j => (LFNIndex.wire A k I j.val).eval seed
      publicCapacity := 0
      publicString := fun _ => []
      seedSampler := LFNSeed.sampler A hA m }

private def lfnReduction {A k : ℕ} {rho : ℝ} (S : LFNSamplerFamily k rho)
    (Q : LFNIndex.IndexCompiler A k rho) (hA : 14 ≤ A) : LFNReduction A S where
  block := lfnBlock S Q hA
  indexCompiler := fun m _ => Q.circuit m
  overheadMajorant := Q.overheadMajorant

private theorem lfnBlock_valid {A k : ℕ} {rho : ℝ} (S : LFNSamplerFamily k rho)
    (Q : LFNIndex.IndexCompiler A k rho) (hA : 14 ≤ A)
    (hUniform : LFNUniform S) : (lfnBlock S Q hA).Valid := by
  have hArity : 0 < k + 2 * A := by omega
  have hStretchRat : 0 < lfnGeneratorStretch A := by unfold lfnGeneratorStretch; positivity
  have hStretch : 0 < (lfnGeneratorStretch A : ℝ) := by exact_mod_cast hStretchRat
  refine ⟨hArity, hStretch, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    refine ⟨fun I _ j => LFNIndex.wire_arity A k hm I j.val, fun _ _ _ _ => rfl, ?_⟩
    obtain ⟨hTape, hSize⟩ := LFNSeed.sampler_cost A hA hm
    refine ⟨?_, hTape, hSize⟩
    intro I _
    simp only [lfnBlock, List.length_nil, Nat.cast_zero]
    exact ⟨le_rfl, (Nat.cast_nonneg m).trans hTape⟩
  · obtain ⟨print, hPrint, hEq⟩ := Q.samplerUniform S hUniform
    exact ⟨print, hPrint, fun m _ => hEq m⟩
  · obtain ⟨run, hRun, hEq⟩ := Q.wireUniform S
    refine ⟨run, hRun, ?_⟩
    intro m hm I hI j
    exact hEq m hm I hI j.val (fun ha => j.isLt.trans_le (LFNSeed.outputLength_le_bucketWidth ha))
  · exact ⟨fun _ => [], ComputableInPolyTime.const [], fun _ _ _ _ => rfl⟩
  · refine ⟨LFNSeed.runWord A, LFNSeed.runWord_poly A, ?_⟩
    intro m _
    dsimp only
    intro p _ tape
    exact LFNSeed.runWord_eq A hA m p (frame 0 p) tape
  · exact ⟨_, LFNSeed.sampler_printer A hA, fun _ _ => rfl⟩

private theorem lfnReduction_valid {A k : ℕ} {rho : ℝ} (S : LFNSamplerFamily k rho)
    (Q : LFNIndex.IndexCompiler A k rho) (hA : 14 ≤ A)
    (hBlock : (lfnBlock S Q hA).Valid) (hrho : 0 < rho) (hAρ : Nat.ceil (2 / rho) ≤ A) :
    (lfnReduction S Q hA).Valid := by
  refine ⟨hBlock, rfl, rfl, rfl, ?_, ?_⟩
  · intro m hm
    refine ⟨rfl, fun _ => rfl, rfl, LFNSeed.sampler_size A hA m, ?_⟩
    intro ha I seed j
    exact LFNIndex.wire_inactive A k hm ha I j.val seed
  · intro m ha
    have hOut := LFNSeed.outputLength_le_bucketWidth ha
    have hFit := LFNSeed.bucketWidth_le_lfnStretch (m := m) hAρ hrho
    refine ⟨hOut, hFit, Q.sampler_law S m ha, ?_⟩
    have hM : lfnStretch (lfnDimension A m) rho ≤ LFNIndex.sourceWidth A k rho m := by
      unfold LFNIndex.sourceWidth localDescLength
      exact Nat.le_mul_of_pos_right _ (by unfold localBlockLength; positivity)
    have hOverhead := Q.overhead_le m
    change circuitSize (Q.circuit m) + LFNIndex.sourceWidth A k rho m +
      lfnStretch (lfnDimension A m) rho + 2 * outputLength m (lfnGeneratorStretch A : ℝ) ≤
        Q.overheadMajorant.eval m
    omega

private theorem lfnReduction_transfers {A k : ℕ} {rho : ℝ} (S : LFNSamplerFamily k rho)
    (Q : LFNIndex.IndexCompiler A k rho) (hA : 14 ≤ A)
    (delta : Set.Ioo (0 : ℝ) 1) (hk : 0 < k) (hrho : 0 < rho)
    (hAδ : Nat.ceil (13 / (delta : ℝ)) ≤ A) (hAρ : Nat.ceil (2 / rho) ≤ A) :
    (lfnReduction S Q hA).Transfers delta := by
  intro m ha t eps mu
  dsimp only
  intro G Bad hMix hHard
  let D := (lfnBlock S Q hA).atLength m
  let n := lfnDimension A m
  let M := lfnStretch n rho
  let hn := lfnDimension_pos A m
  let eta := lfnNoiseRate n hn delta
  let P := lfnSamplerLaw (S n hn)
  let hA2 : 2 ≤ A := by omega
  have hEll := LFNSeed.outputLength_le_bucketWidth ha
  have hLM := LFNSeed.bucketWidth_le_lfnStretch (m := m) hAρ hrho
  obtain ⟨kernel, hMass, hNorm, hKernel⟩ := lfnBucketNoiseKernel (A := A) (m := m) delta hAδ ha
  obtain ⟨shift, hShiftMass, hShiftNorm, hShift⟩ := lfnBucketProduct_signed hA2 eta kernel hMass hNorm hKernel
  have hReal (F : LocalDesc n M k) (_ : F ∈ P.support) :
      (D.seedLaw (evalCircuit (Q.circuit m) F)).map (D.evaluate (evalCircuit (Q.circuit m) F)) =
        (uniformBits n).bind (fun s => (lfnBucketProductLaw A m hA2).map (fun e =>
          lfnXor (fun j => localEval hn F s (Fin.castLE (hEll.trans hLM) j))
            (fun j => e (Fin.castLE hEll j)))) := by
    apply lfnSeed_outputLaw hA ha
    intro seed
    funext j
    exact Q.eval_wire hk hA2 ha hEll hLM F seed j
  exact signedLFNTransfer D hn hEll hLM (Q.circuit m) P G Bad eta mu t eps
    (lfnBucketProductLaw A m hA2) shift (Q.sampler_law S m ha) hMix hReal
    hShiftMass hShiftNorm hShift hHard

end Obfuscation.SPRG

namespace Obfuscation

open Obfuscation.SPRG

theorem lem_lfn_to_sprg : Statements.lem_lfn_to_sprg := by
  intro k rho S delta A _ hk hrho hAδ hAρ hUniform _
  have hA := LFNSeed.exponent_ge delta hAδ
  obtain ⟨Q⟩ := LFNIndex.exists_indexCompiler A hUniform
  exact ⟨lfnReduction S Q hA,
    lfnReduction_valid S Q hA (lfnBlock_valid S Q hA hUniform) hrho hAρ,
    lfnReduction_transfers S Q hA delta hk hrho hAδ hAρ⟩

end Obfuscation

end
