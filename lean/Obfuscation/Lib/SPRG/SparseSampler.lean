module

public import Obfuscation.Defs.Theorem.SparseLPNInstance
public import Obfuscation.Lib.CompilerProof.UniformCircuitCode
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
public import CslibFrontier.Computability.GenericRAM.Native.SubsetPairFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.List.GetD

/-!
Outside Lean: `CslibFrontier.Computability.GenericRAM.Native.SubsetPairFold`
(`SubsetPairFold.unrankCombination_polyTime`),
`CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation`
(`CircuitValue.exists_uniformCircuitFamily_exact`),
`CslibFrontier.Computability.Circuit.Boolean.EvaluationTime` (`Complexity.evalCircuitOutputs_code`),
`CslibFrontier.Computability.Circuit.Encoding.Combinators`
(`Circuit.computableInPolyTime_code_replicate`, `Circuit.computableInPolyTime_code_comp`,
`Circuit.computableInPolyTime_code_wiring`), and the cslib-frontier polynomial-time binary value,
remainder, and binomial coefficient computations. The row circuit takes exactly 2n bits.
The replicated circuit consumes one separate block per row.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Cslib Cslib.Circuits Turing.MultiTapeTM

/-- A uniformly generated row circuit reduces its tape modulo the number of
weight-k rows and then uses the library's combination unranker. -/
theorem strictSparseRowCircuit (k : ℕ) :
    ∃ (C : ∀ n, def_circuit (2 * n) n) (p : Polynomial ℕ),
      ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode ∧
      (∀ n, (C n).size ≤ p.eval n) ∧
      ∀ n (tape : def_bits (2 * n)) (i : Fin n),
        evalCircuit (C n) tape i = (BitString.unrankCombination n k
          (BitString.binaryValue (List.ofFn tape) % n.choose k)).getD i.val false := by
  open ComputableInPolyTime in
  let row : ℕ × List Bool → List Bool := fun p =>
    BitString.unrankCombination p.1 k (BitString.binaryValue p.2 % p.1.choose k)
  have hWidth : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary :=
    unary_mul' (const 2) id'
  have hN := fst encUnary encBits
  have hTape := snd encUnary encBits
  have hRank := binary_mod' (bitsBinaryValue.comp hTape) (binary_choose' hN (const k))
  have hRow : ComputableInPolyTime row (encProd encUnary encBits) encBits :=
    GenericRAM.SubsetPairFold.unrankCombination_polyTime.comp ((hN.prod (const k)).prod hRank)
  obtain ⟨C, p, hCode, hSize, hEval⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact
    hWidth (id' (encIn := encUnary)) hRow (fun n u _ => BitString.length_unrankCombination n k _)
  refine ⟨C, p, hCode, fun n => ?_, fun n tape i => ?_⟩
  · simpa using hSize n
  · have h := hEval n (List.ofFn tape) List.length_ofFn
    rw [Complexity.evalCircuitOutputs_code] at h
    change List.ofFn (evalCircuit (C n) tape) = row (n, List.ofFn tape) at h
    change evalCircuit (C n) tape i = (row (n, List.ofFn tape)).getD i.val false
    rw [← h, List.getD_eq_getElem _ _ (by simp)]
    simp

/-- The sampler has no data input. Each replicated row circuit reads one independent
block of the sampler tape. -/
def strictSparseMatrixSampler {n : ℕ} (C : def_circuit (2 * n) n) (m : ℕ) :
    def_algo 0 (m * n) :=
  ⟨m * (2 * n), (C.replicate m).comp (Circuit.wiring Boolean.signature (Fin.natAdd 0))⟩

theorem strictSparseMatrixSampler_law {n : ℕ} (C : def_circuit (2 * n) n) (m : ℕ) :
    lfnSamplerLaw (strictSparseMatrixSampler C m) =
      (uniformBits (m * (2 * n))).map (evalCircuit (C.replicate m)) := by
  change (uniformBits (m * (2 * n))).map ((strictSparseMatrixSampler C m).run Fin.elim0) = _
  apply congrArg ((uniformBits (m * (2 * n))).map)
  funext tape
  rw [def_algo.run]
  change evalCircuit ((C.replicate m).comp (Circuit.wiring Boolean.signature (Fin.natAdd 0)))
    (bitsAppend Fin.elim0 tape) = _
  simp only [evalCircuit, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_def]
  apply congrArg ((C.replicate m).eval Boolean.interpretation)
  funext i
  exact Fin.append_right Fin.elim0 tape i

theorem strictSparseMatrixSampler_size {n : ℕ} (C : def_circuit (2 * n) n) (m : ℕ) :
    (strictSparseMatrixSampler C m).circuit.size = m * C.size := by
  simp [strictSparseMatrixSampler, Circuit.size_comp, Circuit.replicate, Circuit.size_parallelFamily]

theorem strictSparseMatrixSampler_printer {C : ∀ n, def_circuit (2 * n) n} {m : ℕ → ℕ}
    (hC : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun n => SPRG.samplerWord (strictSparseMatrixSampler (C n) (m n)))
      encUnary encBits := by
  open ComputableInPolyTime in
  have hWidth : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary :=
    unary_mul' (const 2) id'
  have hCoins := unary_mul' hm hWidth
  have hCoinsBinary := unary_to_binary.comp hCoins
  have hInputWidth : ComputableInPolyTime (fun n => 0 + m n * (2 * n)) encUnary encNat := by
    simpa only [Nat.zero_add, Function.comp_def] using hCoinsBinary
  have hWiring : ComputableInPolyTime
      (fun n => (Circuit.wiring Boolean.signature (Fin.natAdd 0 : Fin (m n * (2 * n)) → _)).code)
      encUnary Boolean.encCode := by
    apply Circuit.computableInPolyTime_code_wiring hCoins
    simpa only [Fin.val_natAdd, Nat.zero_add] using
      Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := Circuit.encWithFinUnary encUnary
        (fun n => m n * (2 * n))))
  have hRep := Circuit.computableInPolyTime_code_replicate (unary_to_binary.comp hWidth) hm hC
  have hCode := Circuit.computableInPolyTime_code_comp hInputWidth hRep hWiring
  have hWord := Compiler.computable_projectCodeWord.comp hCode
  have hUnaryWord : ComputableInPolyTime (fun n => encUnary n) encUnary encBits := of_eq fun _ => rfl
  have hCoinsWord := hUnaryWord.comp hCoins
  exact (cons' (const (encUnary 0)) (cons' hCoinsWord (cons' hWord (const [])))).of_enc_eq (fun _ => rfl)

end Obfuscation.Theorem

end
