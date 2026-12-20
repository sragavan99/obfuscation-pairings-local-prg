module

public import Obfuscation.Defs.FE1.MainPrimitives
public import Obfuscation.Lib.SPRG.GeneratorRawStep
import Obfuscation.Lib.CompilerProof.UniformExpansion
import Obfuscation.Lib.CompilerProof.LevelEvaluation
import Obfuscation.Lib.SPRG.GeneratorExpansion
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Replication
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Obfuscation.Lib.CompilerProof.SizeCircuits
import Obfuscation.Lib.SPRG.TapeWiringLaw
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Checks polynomial-time code emission for the raw-index doubling step and the
padded independent index sampler used in lem:sym-from-prg.
Outside Lean: CslibFrontier.Computability.Circuit.Encoding.Combinators
(Circuit.code_comp, Circuit.code_append, Circuit.computableInPolyTime_compCode,
Circuit.computableInPolyTime_appendCode),
CslibFrontier.Computability.Circuit.Replication (Circuit.eval_replicate, block_blockMap),
CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
(evalCircuitOutputs_code, computableInPolyTime_evalCircuitOutputs),
CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
(unary_add', unary_mul', unary_pow, bitsTakeWithInput, bitsDropWithInput),
and Mathlib (Polynomial.induction_on', List.ofFn_fin_append, PMF.map_comp).
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Obfuscation.SPRG
open Theorem Compiler

private theorem code_mapInputs_eq_comp_wiring {n m o : ℕ} (C : def_circuit n o)
    (f : Fin n → Fin m) : (C.mapInputs f).code = (C.comp (Circuit.wiring Boolean.signature f)).code := by
  have hWire {g : ℕ} (w : Wire n g) :
      (w.mapInputs f).toNat = (Program.appendedWire (g₁ := 0) (Wire.input ∘ f) w).toNat := by
    cases w <;> simp [Wire.toNat, Program.appendedWire, Fin.natAdd]
  have hProgram {g : ℕ} (P : Program Boolean.signature n g) :
      (P.mapInputs f).code = ((Program.empty : Program Boolean.signature m 0).append (Wire.input ∘ f) P).code := by
    induction P with
    | empty => rfl
    | gate P line ih =>
      simp only [Program.mapInputs_gate, Program.append, Program.code_gate, ih, Line.code,
        Line.mapInputs, Line.mapWires, Function.comp_apply, hWire]
  simp only [Circuit.code, Circuit.mapInputs_program, Circuit.mapInputs_outputs, Circuit.program_comp,
    Circuit.outputs_comp, Circuit.program_wiring, Circuit.outputs_wiring, Function.comp_apply, hProgram, hWire]
  rfl

/-- The raw-index step from the tape-prefix compiler has a uniform code printer. -/
theorem computable_rawIndexedStep {B : Family} {e : ℕ} (C : TapePrefixCircuits B e) (hId : B.IdUniform) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (rawIndexedGenerator B e C p.1 p.2).step.code)
      (encProd encUnary encUnary) Boolean.encCode := by
  let input := encProd encUnary encUnary
  have hm : ComputableInPolyTime Prod.fst input encUnary := fst _ _
  have hh : ComputableInPolyTime Prod.snd input encUnary := snd _ _
  have hq := (TapeWiring.computable_tapeLength e).comp hm
  have hw := (computable_indexWidth hId).comp hm
  have hk := unary_mul' hh hq
  have hLength := unary_mul' (const 2) hk
  have hInputs := unary_to_binary.comp (unary_add' hw hq)
  have hArgs := hm.prod hLength
  have hCompile := C.compileCode.comp hArgs
  have hRun := C.runCode.comp hArgs
  have hLeft := Circuit.computableInPolyTime_compCode hInputs hCompile (computable_wiresCode (const 0) hw)
  have hRight := computable_wiresCode (unary_to_binary.comp hw) hq
  have hRunner := Circuit.computableInPolyTime_compCode hInputs hRun
    (Circuit.computableInPolyTime_appendCode hInputs hLeft hRight)
  have hRunnerCode : ComputableInPolyTime
      (fun p : ℕ × ℕ => (rawRunner C p.1 (2 * (p.2 * tapeLength p.1 e))).code) input Boolean.encCode :=
    hRunner.of_enc_eq fun p => congrArg Boolean.encCode (by
      simp only [rawRunner, code_mapInputs_eq_comp_wiring, Circuit.code_comp, Circuit.code_append,
        Compiler.inputs_code, Circuit.code_wiring_castAdd, wiresCode, Function.comp_apply, Nat.zero_add, List.map_id'])
  exact computable_bundleXorStep_code (fun _ => le_rfl)
    (fun p : ℕ × ℕ => rawRunner C p.1 (2 * (p.2 * tapeLength p.1 e))) hh hw hq hLength hk hRunnerCode

theorem computable_natPolynomial (P : Polynomial ℕ) :
    ComputableInPolyTime P.eval encUnary encUnary := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [Polynomial.eval_add] using unary_add' hP hQ
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using unary_mul' (const c) (unary_pow n)

/-- A sampler on the full declared tape block. Only its actual coin prefix is used. -/
@[expose] def padIndexSampler {w : ℕ} (A : def_algo 0 w) (width : ℕ) : def_algo 0 w :=
  ⟨width, A.circuit.comp (resizeCircuit (0 + width) (0 + A.coins))⟩

private theorem run_padIndexSampler {w width : ℕ} (A : def_algo 0 w)
    (fits : A.coins ≤ width) (tape : def_bits width) :
    (padIndexSampler A width).run Fin.elim0 tape =
      A.run Fin.elim0 (fun j => tape (Fin.castLE fits j)) := by
  unfold padIndexSampler def_algo.run
  simp only [Compiler.eval_comp, eval_resizeCircuit]
  congr 1
  funext j
  refine Fin.addCases (fun i => Fin.elim0 i) (fun j => ?_) j
  have hFits : (Fin.natAdd 0 j).val < 0 + width := by
    simpa only [Fin.val_natAdd, Nat.zero_add] using j.isLt.trans_le fits
  simp only [resize, hFits, dite_eq_left, bitsAppend, Fin.append_right]
  exact (congrArg (Fin.append Fin.elim0 tape) (Fin.ext (by simp))).trans
    (Fin.append_right Fin.elim0 tape (Fin.castLE fits j))

private theorem computable_paddedIndexCode {B : Family} (hId : B.IdUniform) (qId : Polynomial ℕ) :
    ComputableInPolyTime
      (fun m => (padIndexSampler (B.atLength m).idSampler (qId.eval m)).circuit.code)
      encUnary Boolean.encCode := by
  have width := computable_natPolynomial qId
  have coins := computable_idSampler_coins hId
  exact (Circuit.computableInPolyTime_compCode (unary_to_binary.comp width)
    (computable_idSampler_code hId) (computable_resizeCode width coins)).of_enc_eq (fun m =>
      congrArg Boolean.encCode (by simp only [padIndexSampler, Circuit.code_comp,
        resizeCircuit_code, Nat.zero_add, Function.comp_apply]))

theorem computable_packedPaddedIndexCode {B : Family} (hId : B.IdUniform) (qId : Polynomial ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ => (packIndexSampler p.2
        (padIndexSampler (B.atLength p.1).idSampler (qId.eval p.1))).circuit.code)
      (encProd encUnary encUnary) Boolean.encCode := by
  exact computable_packIndexSampler_code (snd _ _)
    ((computable_natPolynomial qId).comp (fst _ _))
    ((computable_paddedIndexCode hId qId).comp (fst _ _))

theorem eval_symmetricCastCircuitInput {n n' w : ℕ} (h : n = n') (C : def_circuit n w)
    (input : def_bits n') : evalCircuit (castCircuitInput h C) input =
      evalCircuit C (fun j => input (Fin.cast h j)) := by
  subst n'
  rfl

private theorem run_packedIndexSampler {w : ℕ} (h : ℕ) (A : def_algo 0 w)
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
  simp only [def_algo.run, packIndexSampler, eval_symmetricCastCircuitInput, Circuit.eval_replicate,
    BitString.blocksEquiv_apply, block_blockMap, BitString.block_blocksEquiv_symm, block]

/-- The packed sampler on padded coins returns the index prefix of the symmetric key. -/
theorem run_packedPaddedIndexSampler {m out qId h k : ℕ} (D : AtLength m out)
    (coinsFit : D.idSampler.coins ≤ qId) (coins : def_bits (h * qId)) (root : def_bits k) :
    (packIndexSampler h (padIndexSampler D.idSampler qId)).run Fin.elim0 coins =
      (symKeyMaterial D coinsFit le_rfl (bitsAppend coins root)).1 := by
  refine (run_packedIndexSampler h (padIndexSampler D.idSampler qId) coins).trans ?_
  apply congrArg BitString.blocksEquiv.symm
  funext v
  refine (run_padIndexSampler D.idSampler coinsFit (BitString.block coins v)).trans ?_
  have hCoins : bitsLeft (bitsAppend coins root) = coins := funext (Fin.append_left coins root)
  change D.idSampler.run Fin.elim0 (fun j => BitString.block coins v (Fin.castLE coinsFit j)) =
    D.idSampler.run Fin.elim0 (fun j =>
      BitString.block (bitsLeft (bitsAppend coins root)) v (Fin.castLE coinsFit j))
  rw [hCoins]

/-- Evaluate the tree pad from the list-encoded prefix of a symmetric key. -/
def symmetricPad {B : Family} {e : ℕ} (C : TapePrefixCircuits B e) (qId : Polynomial ℕ)
    (m h length : ℕ) (key : List Bool) : List Bool :=
  let G := rawIndexedGenerator B e C m h
  let A := packIndexSampler h (padIndexSampler (B.atLength m).idSampler (qId.eval m))
  let coins := h * qId.eval m
  let indices := evalCircuitOutputs A.circuit.code (key.take coins)
  evalCircuitOutputs (expandCode (h * tapeLength m e) length indices G.step.code) (key.drop coins)

theorem computable_symmetricPad {α : Type} {input : α ↪ List Bool}
    {B : Family} {e : ℕ} (C : TapePrefixCircuits B e) (hId : B.IdUniform) (qId : Polynomial ℕ)
    {m h length : α → ℕ} {key : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hh : ComputableInPolyTime h input encUnary)
    (hlength : ComputableInPolyTime length input encUnary)
    (hKey : ComputableInPolyTime key input encBits) :
    ComputableInPolyTime (fun p => symmetricPad C qId (m p) (h p) (length p) (key p))
      input encBits := by
  have hk := unary_mul' hh ((TapeWiring.computable_tapeLength e).comp hm)
  have hCoins := unary_mul' hh ((computable_natPolynomial qId).comp hm)
  have hCode := (computable_packedPaddedIndexCode hId qId).comp (hm.prod hh)
  have hIndex := computableInPolyTime_evalCircuitOutputs hCode (bitsTakeWithInput hKey hCoins)
  have hExp := computable_expandCode hk hlength hIndex ((computable_rawIndexedStep C hId).comp (hm.prod hh))
  exact computableInPolyTime_evalCircuitOutputs hExp (bitsDropWithInput hKey hCoins)

theorem symmetricPad_eq {B : Family} {e m h length : ℕ} (C : TapePrefixCircuits B e)
    (qId : Polynomial ℕ) (hk : 0 < h * tapeLength m e)
    (coinsFit : (B.atLength m).idSampler.coins ≤ qId.eval m)
    (key : def_bits (symKeyWidth (qId.eval m) h (h * tapeLength m e))) :
    let G := rawIndexedGenerator B e C m h
    let material := symKeyMaterial (B.atLength m) coinsFit le_rfl key
    symmetricPad C qId m h length (List.ofFn key) =
      List.ofFn (treeExpand (Generator.fixedStep G material.1) material.2 length) := by
  let k := h * tapeLength m e
  let coins : def_bits (h * qId.eval m) := bitsLeft key
  let root : def_bits k := bitsRight key
  have hKey : key = bitsAppend coins root := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact (Fin.append_left coins root i).symm
    · exact (Fin.append_right coins root i).symm
  let D := B.atLength m
  let G := rawIndexedGenerator B e C m h
  let material := symKeyMaterial D coinsFit le_rfl key
  let A := packIndexSampler h (padIndexSampler D.idSampler (qId.eval m))
  have hList : List.ofFn key = List.ofFn coins ++ List.ofFn root := by
    calc
      _ = List.ofFn (bitsAppend coins root) := congrArg List.ofFn hKey
      _ = _ := List.ofFn_fin_append coins root
  have hA : evalCircuitOutputs A.circuit.code (List.ofFn coins) = List.ofFn material.1 := by
    have hInput : List.ofFn (bitsAppend Fin.elim0 coins) = List.ofFn coins := by
      rw [show List.ofFn (bitsAppend Fin.elim0 coins) =
        List.ofFn (Fin.elim0 : Fin 0 → Bool) ++ List.ofFn coins from List.ofFn_fin_append Fin.elim0 coins]
      rfl
    calc
      _ = evalCircuitOutputs A.circuit.code (List.ofFn (bitsAppend Fin.elim0 coins)) :=
        congrArg (evalCircuitOutputs A.circuit.code) hInput.symm
      _ = List.ofFn (A.run Fin.elim0 coins) := evalCircuitOutputs_code A.circuit _
      _ = List.ofFn (symKeyMaterial D coinsFit le_rfl (bitsAppend coins root)).1 :=
        congrArg List.ofFn (run_packedPaddedIndexSampler D coinsFit coins root)
      _ = _ := congrArg (fun word => List.ofFn (symKeyMaterial D coinsFit le_rfl word).1) hKey.symm
  change evalCircuitOutputs (expandCode k length
    (evalCircuitOutputs A.circuit.code ((List.ofFn key).take (h * qId.eval m))) G.step.code)
    ((List.ofFn key).drop (h * qId.eval m)) =
    List.ofFn (treeExpand (Generator.fixedStep G material.1) material.2 length)
  rw [hList, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, hA]
  calc
    _ = evalCircuitOutputs (expandCircuit G material.1 length).code (List.ofFn root) :=
      congrArg (fun code => evalCircuitOutputs code (List.ofFn root))
        (expandCircuit_code G material.1 length).symm
    _ = List.ofFn (expand G material.1 length root) := evalCircuitOutputs_code _ _
    _ = _ := congrArg List.ofFn (expand_eq_treeExpand G hk material.1 length root)

theorem paddedIndexSampler_law {w qId : ℕ} (A : def_algo 0 w) (fits : A.coins ≤ qId) :
    (padIndexSampler A qId).law Fin.elim0 = A.law Fin.elim0 := by
  have hPrefix := uniformBits_map_prefix fits
  unfold def_algo.law
  calc
    _ = ((uniformBits qId).map (fun (word : def_bits qId) j => word (Fin.castLE fits j))).map
        (A.run Fin.elim0) := by
      rw [PMF.map_comp]
      apply congrArg ((uniformBits qId).map)
      funext tape
      exact run_padIndexSampler A fits tape
    _ = _ := congrArg (fun law => law.map (A.run Fin.elim0)) hPrefix

end Obfuscation.FE1

end
