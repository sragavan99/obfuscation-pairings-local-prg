module

public import Obfuscation.Lib.SPRG.TapePrefixCircuits
public import Obfuscation.Defs.Theorem.GeneratorSupply
import CslibFrontier.Computability.Circuit.Replication
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Map

/-!
This file checks the independent index and compiled wiring samplers in
`rem:prg-from-hypothesis`.

Outside Lean: `CslibFrontier.Computability.Circuit.Replication`
(`Circuit.eval_replicate`, `Circuit.size_replicate`, `block_blockMap`),
`CslibFrontier.Computability.Circuit.Encoding.Combinators`
(`Circuit.computableInPolyTime_code_replicate`, `Circuit.computableInPolyTime_code_comp`),
`CslibFrontier.Probability.Product` (`pi_map`, `pi_uniformOfFintype`, `mem_support_pi_iff`),
`Cslib.Probability.PMF` (`uniformOfFintype_map_equiv`), and
`Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_comp`).
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime Obfuscation.SPRG
open Cslib.Probability.PMF (pi pi_map pi_uniformOfFintype uniformOfFintype_map_equiv)

/-- Reindex equal input widths without adding gates or incidences. -/
def castCircuitInput {n n' w : ℕ} (h : n = n') (C : def_circuit n w) : def_circuit n' w :=
  h ▸ C

private theorem eval_castCircuitInput {n n' w : ℕ} (h : n = n') (C : def_circuit n w)
    (input : def_bits n') : evalCircuit (castCircuitInput h C) input =
      evalCircuit C (fun j => input (Fin.cast h j)) := by
  subst n'
  rfl

private theorem castCircuitInput_code {n n' w : ℕ} (h : n = n') (C : def_circuit n w) :
    (castCircuitInput h C).code = C.code := by
  subst n'
  rfl

/-- Repeat the sampler on disjoint blocks of fair tape. -/
def packIndexSampler {w : ℕ} (h : ℕ) (A : def_algo 0 w) : def_algo 0 (h * w) :=
  ⟨h * A.coins, castCircuitInput (by simp) (A.circuit.replicate h)⟩

private theorem packIndexSampler_run {w : ℕ} (h : ℕ) (A : def_algo 0 w)
    (tape : def_bits (h * A.coins)) :
    (packIndexSampler h A).run Fin.elim0 tape =
      BitString.blocksEquiv.symm (fun j => A.run Fin.elim0 (BitString.block tape j)) := by
  have block (j : Fin h) :
      BitString.block (fun b : Fin (h * (0 + A.coins)) =>
        bitsAppend Fin.elim0 tape (Fin.cast (by simp) b)) j =
        bitsAppend Fin.elim0 (BitString.block tape j) := by
    funext i
    refine Fin.addCases (fun z => Fin.elim0 z) (fun a => ?_) i
    have hi : Fin.cast (by simp : h * (0 + A.coins) = 0 + h * A.coins)
        (finProdFinEquiv (j, Fin.natAdd 0 a)) = Fin.natAdd 0 (finProdFinEquiv (j, a)) := by
      apply Fin.ext
      simp [finProdFinEquiv_apply_val]
    simp only [BitString.block_apply, hi, bitsAppend, Fin.append_right]
  apply (BitString.blocksEquiv (m := h) (k := w)).injective
  simp only [def_algo.run, packIndexSampler, eval_castCircuitInput, Circuit.eval_replicate,
    BitString.blocksEquiv_apply, block_blockMap, BitString.block_blocksEquiv_symm, block]

/-- The packed outputs are independent samples from the original sampler law. -/
theorem packIndexSampler_law {w : ℕ} (h : ℕ) (A : def_algo 0 w) :
    (packIndexSampler h A).law Fin.elim0 =
      (pi fun _ : Fin h => A.law Fin.elim0).map BitString.blocksEquiv.symm := by
  classical
  simp only [def_algo.law]
  rw [show (packIndexSampler h A).run Fin.elim0 = _ from funext (packIndexSampler_run h A)]
  rw [pi_map, show (pi fun _ : Fin h => uniformBits A.coins) = _ from pi_uniformOfFintype]
  rw [PMF.map_comp]
  symm
  let e : def_bits (h * A.coins) ≃ (Fin h → def_bits A.coins) := BitString.blocksEquiv
  rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
  rfl

/-- Replication multiplies the gate count and the widths by the copy count. -/
theorem packIndexSampler_size {w : ℕ} (h : ℕ) (A : def_algo 0 w) :
    (packIndexSampler h A).circuit.size = h * A.circuit.size := by
  simp only [packIndexSampler, ← Circuit.length_code_fst, castCircuitInput_code]
  rw [Circuit.length_code_fst, Circuit.size_replicate, Circuit.length_code_fst]

/-- Apply the compiler after sampling one index, then copy this sampler on independent tapes. -/
def compiledIndexSampler {w width : ℕ} (h : ℕ) (A : def_algo 0 w)
    (compile : def_circuit w width) : def_algo 0 (h * width) :=
  packIndexSampler h ⟨A.coins, compile.comp A.circuit⟩

/-- Each compiled sampler output is the corresponding compiler evaluation in the index bundle. -/
theorem compiledIndexSampler_law {w width : ℕ} (h : ℕ) (A : def_algo 0 w)
    (compile : def_circuit w width) :
    (compiledIndexSampler h A compile).law Fin.elim0 =
      (pi fun _ : Fin h => A.law Fin.elim0).map
        (fun indices => BitString.blocksEquiv.symm (fun i => evalCircuit compile (indices i))) := by
  classical
  have hOne : (⟨A.coins, compile.comp A.circuit⟩ : def_algo 0 width).law Fin.elim0 =
      (A.law Fin.elim0).map (evalCircuit compile) := by
    simp only [def_algo.law, PMF.map_comp]
    congr 1
    funext tape
    exact Circuit.eval_comp _ _ _
  rw [compiledIndexSampler, packIndexSampler_law]
  simp only [hOne, pi_map, PMF.map_comp, Function.comp_def]

/-- On supported indices, the packed sampler law equals the compiled bundle law. -/
theorem compiledIndexSampler_law_bundle {B : Family} {e m r h : ℕ}
    (C : TapePrefixCircuits B e) (hm : 0 < m) (hr : r ≤ outputLength m B.stretch) :
    (compiledIndexSampler h (B.atLength m).idSampler (C.compile m r)).law Fin.elim0 =
      (independentIndices (B.atLength m) h).map (compiledBundle (B.atLength m) B.arity e hr) := by
  classical
  rw [compiledIndexSampler_law]
  change (independentIndices (B.atLength m) h).map _ = _
  apply Cslib.Probability.PMF.map_congr_on_support
  intro I hI
  change I ∈ (pi (fun _ : Fin h => (B.atLength m).indexLaw)).support at hI
  have hSupport := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hI
  unfold compiledBundle
  apply congrArg BitString.blocksEquiv.symm
  funext v
  exact C.compileCorrect m r hm hr (I v) (hSupport v)

/-- The raw index bundle uses the same packed law. -/
theorem packIndexSampler_law_independent {m out : ℕ} (B : AtLength m out) (h : ℕ) :
    (packIndexSampler h B.idSampler).law Fin.elim0 =
      (independentIndices B h).map BitString.blocksEquiv.symm :=
  packIndexSampler_law h B.idSampler

/-- The packed sampler's code is computed by the disjoint replication constructor. -/
theorem computable_packIndexSampler_code {α : Type} {input : α ↪ List Bool}
    {w h : α → ℕ} {A : (a : α) → def_algo 0 (w a)}
    (hCopies : ComputableInPolyTime h input encUnary)
    (hCoins : ComputableInPolyTime (fun a => (A a).coins) input encUnary)
    (hCode : ComputableInPolyTime (fun a => (A a).circuit.code) input Boolean.encCode) :
    ComputableInPolyTime (fun a => (packIndexSampler (h a) (A a)).circuit.code)
      input Boolean.encCode := by
  have hWidth : ComputableInPolyTime (fun a => 0 + (A a).coins) input encNat := by
    simpa only [Nat.zero_add, Function.comp_def] using unary_to_binary.comp hCoins
  exact (Circuit.computableInPolyTime_code_replicate hWidth hCopies hCode).of_enc_eq fun a =>
    congrArg Boolean.encCode (castCircuitInput_code _ _)

/-- Code emission for sampling and then compiling each independent index. -/
theorem computable_compiledIndexSampler_code {α : Type} {input : α ↪ List Bool}
    {w width h : α → ℕ} {A : (a : α) → def_algo 0 (w a)}
    {C : (a : α) → def_circuit (w a) (width a)}
    (hCopies : ComputableInPolyTime h input encUnary)
    (hCoins : ComputableInPolyTime (fun a => (A a).coins) input encUnary)
    (hSamp : ComputableInPolyTime (fun a => (A a).circuit.code) input Boolean.encCode)
    (hCompile : ComputableInPolyTime (fun a => (C a).code) input Boolean.encCode) :
    ComputableInPolyTime (fun a => (compiledIndexSampler (h a) (A a) (C a)).circuit.code)
      input Boolean.encCode := by
  unfold compiledIndexSampler
  apply computable_packIndexSampler_code (A := fun a => ⟨(A a).coins, (C a).comp (A a).circuit⟩)
    hCopies hCoins
  have hWidth : ComputableInPolyTime (fun a => 0 + (A a).coins) input encNat := by
    simpa only [Nat.zero_add, Function.comp_def] using unary_to_binary.comp hCoins
  exact Circuit.computableInPolyTime_code_comp hWidth hCompile hSamp

end Obfuscation.Theorem

end
