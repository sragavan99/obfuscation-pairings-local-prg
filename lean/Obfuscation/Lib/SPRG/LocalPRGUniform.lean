module

public import Obfuscation.Lib.SPRG.LocalPRGBlock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Encoding.Combinators`
(`Circuit.code_append`, `Circuit.computableInPolyTime_appendCode`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder`
(`Decoder.list`, `Decoder.bits`, `Decoder.decode_enc`, `Decoder.computableInPolyTime`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List`
(`bitsAppend`, `bitsDropWithInput`, `length_bits`, `length_list'`, `listGetDWithInput`, `cons'`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat` (`unary_add'`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary`
(`binary_min_unary'`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends` (`unary_to_binary`), and
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives`
(`of_enc_eq`, `fst'`, `snd'`, `prod`).

The source family printer allows IdSamp to prepend the fixed unary header
with the original coin count. Wire takes the unary length, skips the fixed header,
obtains the evaluator word and runs the canonical probing procedure for the requested row.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Obfuscation.Theorem (LocalPRGFamily headerIndex)

private def headerWord (n : ℕ) : List Bool := encUnary n ++ [false]

private theorem localPRGHeader_list (n : ℕ) : List.ofFn (localPRGHeader n) = headerWord n := by
  rw [List.ofFn_succ_last]
  unfold headerWord
  congr 1
  · change List.ofFn (fun j : Fin n => decide (j.val < n)) = List.replicate n true
    simp only [Fin.isLt, decide_true, List.ofFn_const]
  · simp [localPRGHeader]

private theorem headerIndex_list {width : ℕ} (n : ℕ) (I : def_bits width) :
    List.ofFn (headerIndex n I) = headerWord n ++ List.ofFn I := by
  rw [← localPRGHeader_list]
  exact List.ofFn_fin_append _ _

private theorem computable_headerWord : ComputableInPolyTime headerWord encUnary encBits :=
  ComputableInPolyTime.bitsAppend (of_eq (fun _ => rfl)) (const [false])

private def sourceFields (L : LocalPRGFamily) (n : ℕ) : List (List Bool) :=
  (Decoder.list Decoder.bits).decode (L.circuitWords n)

private theorem computable_sourceFields {L : LocalPRGFamily}
    (hL : ComputableInPolyTime L.circuitWords encUnary encBits) :
    ComputableInPolyTime (sourceFields L) encUnary (encList encBits) :=
  (Decoder.list Decoder.bits).computableInPolyTime.comp hL

private def samplerFields (L : LocalPRGFamily) (n : ℕ) : List (List Bool) :=
  (Decoder.list Decoder.bits).decode ((sourceFields L n).getD 0 [])

private theorem computable_samplerFields {L : LocalPRGFamily}
    (hL : ComputableInPolyTime L.circuitWords encUnary encBits) :
    ComputableInPolyTime (samplerFields L) encUnary (encList encBits) :=
  (Decoder.list Decoder.bits).computableInPolyTime.comp
    (listGetDWithInput (computable_sourceFields hL) (const 0) [])

private def printLocalIndex (L : LocalPRGFamily) (n : ℕ) : List Bool :=
  let fields := samplerFields L n
  let coins := fields.getD 1 []
  let original := Compiler.projectCodeDecoder.decode (fields.getD 2 [])
  let code := Circuit.appendCode coins.length (Compiler.literalCode coins.length (headerWord n)) original
  encList encBits [encUnary 0, coins, Circuit.encCode circuitGateEncoding code]

private theorem computable_printLocalIndex {L : LocalPRGFamily}
    (hL : ComputableInPolyTime L.circuitWords encUnary encBits) :
    ComputableInPolyTime (printLocalIndex L) encUnary encBits := by
  have fields := computable_samplerFields hL
  have tapes := listGetDWithInput fields (const 1) []
  have coins := unary_to_binary.comp (length_bits.comp tapes)
  have original := Compiler.computable_projectCodeDecoder.comp (listGetDWithInput fields (const 2) [])
  have code := Compiler.computable_projectCodeWord.comp
    (Circuit.computableInPolyTime_appendCode coins (Compiler.computable_literalCode coins computable_headerWord) original)
  exact (cons' (const (encUnary 0)) (cons' tapes (cons' code (const ([] : List (List Bool)))))).of_enc_eq
    (fun _ => rfl)

theorem localPRGBlock_idUniform {L : LocalPRGFamily} {d : ℕ} {tau : ℚ}
    {fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n}
    (hL : ComputableInPolyTime L.circuitWords encUnary encBits) : (localPRGBlock L d tau fit).IdUniform := by
  refine ⟨printLocalIndex L, computable_printLocalIndex hL, fun n _ => ?_⟩
  simp only [printLocalIndex, samplerFields, sourceFields, LocalPRGFamily.circuitWords,
    Decoder.decode_enc, samplerWord, List.getD_cons_zero, List.getD_cons_succ, circuitWord,
    encUnary_apply, List.length_replicate, localPRGBlock, localIndexSampler, Circuit.code_append,
    Compiler.literal_code, localPRGHeader_list, Nat.zero_add]

private def sourceEvaluator (L : LocalPRGFamily) (n : ℕ) : CircuitCode :=
  Compiler.projectCodeDecoder.decode ((sourceFields L n).getD 1 [])

private theorem computable_sourceEvaluator {L : LocalPRGFamily}
    (hL : ComputableInPolyTime L.circuitWords encUnary encBits) :
    ComputableInPolyTime (sourceEvaluator L) encUnary Boolean.encCode :=
  Compiler.computable_projectCodeDecoder.comp (listGetDWithInput (computable_sourceFields hL) (const 1) [])

private def wireInput (L : LocalPRGFamily) (p : ℕ × List Bool × ℕ) : ℕ × CircuitCode × List Bool × ℕ :=
  let n := p.1
  let code := sourceEvaluator L n
  (n, code, p.2.1.drop (n + 1), min code.2.length p.2.2)

private theorem computable_wireInput {L : LocalPRGFamily}
    (hL : ComputableInPolyTime L.circuitWords encUnary encBits) :
    ComputableInPolyTime (wireInput L) (encProd encUnary (encProd encBits encNat))
      (encProd encUnary (encProd Boolean.encCode (encProd encBits encUnary))) := by
  let h := id' (encIn := encProd encUnary (encProd encBits encNat))
  have n := h.fst'
  have code := (computable_sourceEvaluator hL).comp n
  have index := bitsDropWithInput h.snd'.fst' (unary_add' n (const 1))
  have pos := binary_min_unary' (length_list' code.snd') h.snd'.snd'
  exact n.prod (code.prod (index.prod pos))

private theorem wireInput_code (L : LocalPRGFamily) (n j : ℕ) (I : def_bits (L.indexWidth n))
    (hj : j < L.outputWidth n) :
    wireInput L (n, List.ofFn (headerIndex n I), j) = (n, (L.evaluator n).code, List.ofFn I, j) := by
  have code : sourceEvaluator L n = (L.evaluator n).code := by
    simp only [sourceEvaluator, sourceFields, LocalPRGFamily.circuitWords, Decoder.decode_enc,
      List.getD_cons_zero, List.getD_cons_succ, circuitWord]
  have count : (L.evaluator n).code.2.length = L.outputWidth n := by simp [Circuit.code]
  have drop : (headerWord n ++ List.ofFn I).drop (n + 1) = List.ofFn I := by
    have len : (headerWord n).length = n + 1 := by simp [headerWord]
    rw [← len, List.drop_left]
  simp only [wireInput, headerIndex_list, code, count, Nat.min_eq_right hj.le, drop]

theorem localPRGBlock_wireUniform {L : LocalPRGFamily} {d : ℕ} {tau : ℚ}
    {fit : ∀ n, 0 < n → outputLength n (tau : ℝ) ≤ L.outputWidth n}
    (hL : ComputableInPolyTime L.circuitWords encUnary encBits) : (localPRGBlock L d tau fit).WireUniform := by
  obtain ⟨run, hRun, hRunCode⟩ := probedRowUniform d
  refine ⟨run ∘ wireInput L, hRun.comp (computable_wireInput hL), ?_⟩
  intro n hn
  change ∀ I : def_bits (n + 1 + L.indexWidth n),
    I ∈ ((localPRGBlock L d tau fit).atLength n).indexLaw.support →
    ∀ j : Fin (outputLength n (tau : ℝ)), _
  intro I hI j
  obtain ⟨source, _, rfl⟩ := (localPRGBlock_support L d tau fit n I).mp hI
  calc
    _ = run (n, (L.evaluator n).code, List.ofFn source, j.val) :=
      congrArg run (wireInput_code L n j.val source (j.isLt.trans_le (fit n hn)))
    _ = (probedRow hn (prgProbedDescription (d := d) hn (L.evaluator n) source)
        (Fin.castLE (fit n hn) j)).machineWord :=
      hRunCode hn (L.evaluator n) source (Fin.castLE (fit n hn) j)
    _ = _ := congrArg Row.machineWord (localPRGBlock_wire L d tau fit n hn source j).symm

end Obfuscation.SPRG

end
