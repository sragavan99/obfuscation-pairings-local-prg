module

public import Obfuscation.Lib.SPRG.TapeWiringCompiler
public import Obfuscation.Lib.SPRG.TapeWiringEvaluator
public import Obfuscation.Lib.CompilerProof.UniformCircuitCode
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
This file checks the circuits for arbitrary prefixes used in `rem:prg-from-hypothesis`.

Outside Lean: `CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation`
(`CircuitValue.exists_uniformCircuitFamily`), the cslib-frontier multi-tape closures
(`ite_decide`, `listGetDWithInput`, `mapWithInput`, `polyBounded`, `PolyBounded.exists_le`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder`
(`computableInPolyTime_frames`, `frames_encList`),
`CslibFrontier.Computability.Circuit.Encoding.Basic` (`Circuit.length_code_fst`, `Circuit.code`),
and Mathlib's list operations and polynomial evaluation.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

private theorem computable_samplerWord {B : Family} (h : B.IdUniform) :
    ComputableInPolyTime (fun m => samplerWord (B.atLength m).idSampler) encUnary encBits := by
  obtain ⟨print, hPrint, hEq⟩ := h
  refine (ite_decide (unary_le' (const 1) id') hPrint
    (const (samplerWord (B.atLength 0).idSampler))).of_enc_eq (fun m => ?_)
  cases m with
  | zero => rfl
  | succ m =>
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, ite_true]
    exact congrArg encBits (hEq _ (Nat.succ_pos _)).symm

private theorem computable_samplerField {B : Family} (h : B.IdUniform) (i : ℕ) :
    ComputableInPolyTime (fun m => (frames (samplerWord (B.atLength m).idSampler)).getD i [])
      encUnary encBits :=
  listGetDWithInput (computableInPolyTime_frames.comp (computable_samplerWord h)) (const i) []

/-- The unary tape width is one of the sampler printer's fields. -/
theorem computable_idSampler_coins {B : Family} (h : B.IdUniform) :
    ComputableInPolyTime (fun m => (B.atLength m).idSampler.coins) encUnary encUnary := by
  refine (length_bits.comp (computable_samplerField h 1)).of_enc_eq (fun m => ?_)
  simp only [Function.comp_apply, samplerWord]
  rw [frames_encList]
  simp [encUnary_apply]

/-- Decode the sampler's circuit from the code field of the printer's output. -/
theorem computable_idSampler_code {B : Family} (h : B.IdUniform) :
    ComputableInPolyTime (fun m => (B.atLength m).idSampler.circuit.code) encUnary Boolean.encCode := by
  refine (Compiler.computable_projectCodeDecoder.comp (computable_samplerField h 2)).of_enc_eq
    (fun m => ?_)
  simp only [Function.comp_apply, samplerWord]
  rw [frames_encList]
  change Boolean.encCode (B.atLength m).idSampler.circuit.code = Boolean.encCode
    (Compiler.projectCodeDecoder.decode (circuitWord (B.atLength m).idSampler.circuit))
  rw [circuitWord, Compiler.projectCodeDecoder.decode_enc]

/-- The number of designated outputs in the index sampler's code is its index width. -/
theorem computable_indexWidth {B : Family} (h : B.IdUniform) :
    ComputableInPolyTime (fun m => (B.atLength m).indexWidth) encUnary encUnary := by
  refine (length_list' (computable_idSampler_code h).snd').of_enc_eq (fun m => ?_)
  simp [Circuit.code]

/-- Unary width of the compiled fields at the requested prefix length. -/
theorem computable_tapeWiringLength (d e : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => tapeWiringLength p.1 d e p.2)
      (encProd encUnary encUnary) encUnary := by
  have hTape := (TapeWiring.computable_tapeLength e).comp (fst encUnary encUnary)
  have hAddress := TapeWiring.computable_addressWidth.comp (fst encUnary encUnary)
  exact unary_add' (unary_add' (TapeWiring.computable_frameHeaderWidth.comp hTape) hTape)
    (unary_mul' (snd encUnary encUnary) (unary_add' (unary_mul' (const d) hAddress) (const (2 ^ d))))

/-- A single uniform printer supplies both circuits, at arbitrary prefix widths. -/
structure TapePrefixCircuits (B : Family) (e : ℕ) where
  compile (m r : ℕ) : def_circuit (B.atLength m).indexWidth (tapeWiringLength m B.arity e r)
  run (m r : ℕ) : def_circuit (tapeWiringLength m B.arity e r + tapeLength m e) r
  compileCode : ComputableInPolyTime (fun p : ℕ × ℕ => (compile p.1 p.2).code)
    (encProd encUnary encUnary) Boolean.encCode
  runCode : ComputableInPolyTime (fun p : ℕ × ℕ => (run p.1 p.2).code)
    (encProd encUnary encUnary) Boolean.encCode
  compileCorrect : ∀ (m r : ℕ), 0 < m → ∀ (hr : r ≤ outputLength m B.stretch),
    ∀ I ∈ (B.atLength m).indexLaw.support,
      evalCircuit (compile m r) I = (B.atLength m).tapeWiring B.arity e I hr
  runCorrect : ∀ (m r : ℕ), 0 < m → ∀ (hr : r ≤ outputLength m B.stretch)
    (fits : (B.atLength m).TapeFits e),
    ∀ I ∈ (B.atLength m).indexLaw.support, ∀ u,
      evalCircuit (run m r) (bitsAppend ((B.atLength m).tapeWiring B.arity e I hr) u) =
        fun j => (B.atLength m).tapeEval fits.2.1 I u (Fin.castLE hr j)

private theorem computable_compileOnPair {f : ℕ × ℕ × List Bool → List Bool}
    (hf : ComputableInPolyTime f (encProd encUnary (encProd encUnary encBits)) encBits) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => f (p.1.1, p.1.2, p.2))
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  exact hf.comp (((fst (encProd encUnary encUnary) encBits).fst').prod
    (((fst (encProd encUnary encUnary) encBits).snd').prod (snd _ _)))

private def runOnPair (d e : ℕ) (f : ℕ × ℕ × List Bool × List Bool × ℕ → Bool)
    (p : (ℕ × ℕ) × List Bool) : List Bool :=
  let w := tapeWiringLength p.1.1 d e p.1.2
  (List.range p.1.2).map fun j => f (p.1.1, p.1.2, p.2.take w, p.2.drop w, j)

private theorem computable_runOnPair (d e : ℕ) {f : ℕ × ℕ × List Bool × List Bool × ℕ → Bool}
    (hf : ComputableInPolyTime f
      (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits encNat)))) encBool) :
    ComputableInPolyTime (runOnPair d e f)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  let input := encProd (encProd encUnary encUnary) encBits
  have hPair : ComputableInPolyTime Prod.fst input (encProd encUnary encUnary) := fst _ _
  have hWidth := (computable_tapeWiringLength d e).comp (hPair.comp (fst input encUnary))
  have hWord := (snd (encProd encUnary encUnary) encBits).comp (fst input encUnary)
  have hDims := hPair.comp (fst input encUnary)
  have hBit := hf.comp (hDims.fst'.prod (hDims.snd'.prod ((bitsTakeWithInput hWord hWidth).prod
    ((bitsDropWithInput hWord hWidth).prod (unary_to_binary.comp (snd input encUnary))))))
  exact (mapToBitsWithInput (range.comp hPair.snd') hBit).of_enc_eq fun _ => rfl

/-- The compiled-wiring machine and its one-bit evaluator give one family of circuit codes. -/
theorem exists_tapePrefixCircuits (B : Family) (hB : B.Valid) (e : ℕ) :
    Nonempty (TapePrefixCircuits B e) := by
  obtain ⟨c, hc, hcEq⟩ := TapeWiring.exists_compileTapeWiring B e
    (fun m hm => (hB.2.2.1 m hm).1) hB.2.2.2.2.2.1 hB.2.2.2.2.1
  obtain ⟨f, hf, hfEq⟩ := TapeWiring.exists_evalTapeWiring B hB e
  have hIndex := (computable_indexWidth hB.2.2.2.1).comp (fst encUnary encUnary)
  have hTape := (TapeWiring.computable_tapeLength e).comp (fst encUnary encUnary)
  have hField := computable_tapeWiringLength B.arity e
  obtain ⟨C, hC, hCEq⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily hIndex hField
    (computable_compileOnPair hc)
  obtain ⟨E, hE, hEEq⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily
    (unary_add' hField hTape) (snd encUnary encUnary) (computable_runOnPair B.arity e hf)
  refine ⟨⟨fun m r => C (m, r), fun m r => E (m, r), hC, hE, ?_, ?_⟩⟩
  · intro m r hm hr I hI
    funext j
    change (C (m, r)).eval Boolean.interpretation I j = _
    rw [hCEq (m, r) I j]
    change (c (m, r, List.ofFn I)).getD j.val false = _
    rw [hcEq m r hm hr I hI]
    simp [j.isLt]
  · intro m r hm hr fits I hI u
    funext j
    change (E (m, r)).eval Boolean.interpretation
      (bitsAppend ((B.atLength m).tapeWiring B.arity e I hr) u) j = _
    rw [hEEq (m, r) _ j]
    simp only [runOnPair, bitsAppend, List.ofFn_fin_append]
    rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using j.isLt),
      List.getElem_map, List.getElem_range]
    exact hfEq m r hm hr I hI (fits.1 I hI) fits.2.1 u j

/-- A uniform circuit-code printer yields a bound for circuit size including its ports. -/
theorem sizeBound_of_code {α : Type} {enc : α ↪ List Bool} {n o : α → ℕ}
    (C : (p : α) → def_circuit (n p) (o p))
    (hn : ComputableInPolyTime n enc encUnary) (ho : ComputableInPolyTime o enc encUnary)
    (hc : ComputableInPolyTime (fun a => (C a).code) enc Boolean.encCode) :
    PolyBounded (fun p => (enc p).length) (fun p => circuitSize (C p)) := by
  have hGates : ComputableInPolyTime (fun p => (C p).size) enc encUnary :=
    (length_list' hc.fst').of_enc_eq (fun p => congrArg encUnary (Circuit.length_code_fst (C p)).symm)
  have hSize := unary_add' (unary_add' hn (unary_mul' (const 2) ho)) (unary_mul' (const 3) hGates)
  exact hSize.polyBounded.mono (fun p => circuitSize_le_of_gateCount (C p) le_rfl)

private theorem sizeBound_pair {f : ℕ × ℕ → ℕ}
    (hf : PolyBounded (fun p => (encProd encUnary encUnary p).length) f) :
    ∃ c d : ℕ, ∀ m r, f (m, r) ≤ c * (m + r + 1) ^ d := by
  obtain ⟨c, d, hc⟩ := hf.exists_le
  refine ⟨c * 2 ^ d, d, fun m r => (hc (m, r)).trans ?_⟩
  have h : (encProd encUnary encUnary (m, r)).length + 1 ≤ 2 * (m + r + 1) := by
    simp only [Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate]
    omega
  simpa only [Nat.mul_pow, Nat.mul_assoc] using
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

/-- One monomial in the native seed and requested prefix sizes bounds compilation. -/
theorem TapePrefixCircuits.compile_sizeBound {B : Family} {e : ℕ}
    (C : TapePrefixCircuits B e) (h : B.IdUniform) :
    ∃ c d : ℕ, ∀ m r, circuitSize (C.compile m r) ≤ c * (m + r + 1) ^ d :=
  sizeBound_pair (sizeBound_of_code (fun p : ℕ × ℕ => C.compile p.1 p.2)
    ((computable_indexWidth h).comp (fst encUnary encUnary))
    (computable_tapeWiringLength B.arity e) C.compileCode)

/-- One monomial in the native seed and requested prefix sizes bounds evaluation. -/
theorem TapePrefixCircuits.run_sizeBound {B : Family} {e : ℕ} (C : TapePrefixCircuits B e) :
    ∃ c d : ℕ, ∀ m r, circuitSize (C.run m r) ≤ c * (m + r + 1) ^ d :=
  sizeBound_pair (sizeBound_of_code (fun p : ℕ × ℕ => C.run p.1 p.2)
    (unary_add' (computable_tapeWiringLength B.arity e)
      ((TapeWiring.computable_tapeLength e).comp (fst encUnary encUnary)))
    (snd encUnary encUnary) C.runCode)

end Obfuscation.SPRG

end
