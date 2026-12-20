module

public import Obfuscation.Lib.SPRG.LFNIndexCompiler
import Obfuscation.Lib.CompilerTapeEvaluation

/-!
Outside Lean: `Cslib.Computability.Circuit.Composition` (`Circuit.eval_comp`),
`CslibFrontier.Computability.Circuit.Encoding.Combinators`
(`Circuit.code_comp`, `Circuit.computableInPolyTime_compCode`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder` (`Decoder.decode_enc`),
`CslibFrontier.Foundations.Data.BitString.List` (`BitString.ofFn_ofList_eq_take`), and
`Mathlib.Probability.ProbabilityMassFunction.Constructions`
(`PMF.map_comp`, `PMF.map_const`, `PMF.mem_support_map_iff`).

At an active seed length the index sampler runs the
supplied bounded LFN sampler and applies the fixed index processor. Below
activity its sole output is the unary seed-length header. Its uniform printer
uses the supplied circuit code and the index compiler's circuit code.
-/

@[expose] public noncomputable section

namespace Obfuscation.SPRG.LFNIndex

open Cslib Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Obfuscation.Theorem (lfnActivityOnset lfnDimension lfnDimension_pos)

variable {A k : ℕ} {rho : ℝ}

def IndexCompiler.sampler (Q : IndexCompiler A k rho) (S : LFNSamplerFamily k rho) (m : ℕ) :
    def_algo 0 (indexWidth A k m) :=
  if lfnActivityOnset A ≤ m then
    let source := S (lfnDimension A m) (lfnDimension_pos A m)
    ⟨source.coins, (Q.circuit m).comp source.circuit⟩
  else ⟨0, Compiler.literal (BitString.ofList (indexWidth A k m) (headerWord m))⟩

theorem IndexCompiler.sampler_eq_active (Q : IndexCompiler A k rho) (S : LFNSamplerFamily k rho)
    (m : ℕ) (ha : lfnActivityOnset A ≤ m) :
    Q.sampler S m =
      ⟨(S (lfnDimension A m) (lfnDimension_pos A m)).coins,
        (Q.circuit m).comp (S (lfnDimension A m) (lfnDimension_pos A m)).circuit⟩ := by
  unfold sampler
  split
  · rfl
  · contradiction

theorem IndexCompiler.sampler_eq_inactive (Q : IndexCompiler A k rho) (S : LFNSamplerFamily k rho)
    (m : ℕ) (ha : ¬ lfnActivityOnset A ≤ m) :
    Q.sampler S m = ⟨0, Compiler.literal (BitString.ofList (indexWidth A k m) (headerWord m))⟩ := by
  unfold sampler
  split
  · contradiction
  · rfl

theorem IndexCompiler.sampler_law (Q : IndexCompiler A k rho) (S : LFNSamplerFamily k rho)
    (m : ℕ) (ha : lfnActivityOnset A ≤ m) :
    lfnSamplerLaw (Q.sampler S m) =
      (lfnSamplerLaw (S (lfnDimension A m) (lfnDimension_pos A m))).map (evalCircuit (Q.circuit m)) := by
  rw [Q.sampler_eq_active S m ha]
  let source : def_algo 0 (sourceWidth A k rho m) := S (lfnDimension A m) (lfnDimension_pos A m)
  let q := uniformBits source.coins
  let joined := fun tape : def_bits source.coins => bitsAppend (Fin.elim0 : def_bits 0) tape
  change q.map (fun tape => evalCircuit ((Q.circuit m).comp source.circuit) (joined tape)) =
    (q.map (source.run Fin.elim0)).map (evalCircuit (Q.circuit m))
  rw [PMF.map_comp]
  apply congrArg q.map
  funext tape
  exact Circuit.eval_comp ..

theorem IndexCompiler.sampler_law_inactive (Q : IndexCompiler A k rho) (S : LFNSamplerFamily k rho)
    (m : ℕ) (ha : ¬ lfnActivityOnset A ≤ m) :
    lfnSamplerLaw (Q.sampler S m) = PMF.pure (BitString.ofList (indexWidth A k m) (headerWord m)) := by
  rw [Q.sampler_eq_inactive S m ha]
  unfold lfnSamplerLaw def_algo.law def_algo.run
  simp only [Compiler.eval_literal]
  exact PMF.map_const ..

theorem IndexCompiler.sampler_support_header (Q : IndexCompiler A k rho) (S : LFNSamplerFamily k rho)
    (m : ℕ) (I : def_bits (indexWidth A k m)) (hI : I ∈ (lfnSamplerLaw (Q.sampler S m)).support) :
    ∃ tail, List.ofFn I = headerWord m ++ tail := by
  by_cases ha : lfnActivityOnset A ≤ m
  · rw [Q.sampler_law S m ha] at hI
    obtain ⟨F, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hI
    exact ⟨_, Q.evalWord m F⟩
  · rw [Q.sampler_law_inactive S m ha, PMF.support_pure, Set.mem_singleton_iff] at hI
    subst I
    refine ⟨[], ?_⟩
    rw [BitString.ofFn_ofList_eq_take, List.append_nil, List.take_left']
    simp [indexWidth, ha, headerWord_length]

private def coinWord (A : ℕ) (print : ℕ → List Bool) (m : ℕ) : List Bool :=
  if lfnActivityOnset A ≤ m then (sourceFields print (lfnDimension A m)).getD 0 [] else []

private theorem computable_coinWord (A : ℕ) {print : ℕ → List Bool}
    (hPrint : ComputableInPolyTime print encUnary encBits) :
    ComputableInPolyTime (coinWord A print) encUnary encBits :=
  ite_decide (computable_active A)
    (listGetDWithInput ((computable_sourceFields hPrint).comp (computable_dimension A)) (const 0) [])
    (const [])

private def printSampler (Q : IndexCompiler A k rho) (print : ℕ → List Bool) (m : ℕ) : List Bool :=
  let coins := coinWord A print m
  let code := if lfnActivityOnset A ≤ m then
    Circuit.compCode coins.length (Q.circuit m).code (sourceCode print (lfnDimension A m))
    else Compiler.literalCode 0 (headerWord m)
  encList encBits [encUnary 0, coins, Circuit.encCode circuitGateEncoding code]

private theorem computable_printSampler (Q : IndexCompiler A k rho) {print : ℕ → List Bool}
    (hPrint : ComputableInPolyTime print encUnary encBits) :
    ComputableInPolyTime (printSampler Q print) encUnary encBits := by
  have coins := computable_coinWord A hPrint
  have coinCount := unary_to_binary.comp (length_bits.comp coins)
  have active := Circuit.computableInPolyTime_compCode coinCount Q.codePoly
    ((computable_sourceCode hPrint).comp (computable_dimension A))
  have inactive := Compiler.computable_literalCode (const 0) computable_headerWord
  have code := Compiler.computable_projectCodeWord.comp (ite_decide (computable_active A) active inactive)
  exact (cons' (const (encUnary 0)) (cons' coins (cons' code (const ([] : List (List Bool)))))).of_enc_eq
    (fun _ => rfl)

theorem IndexCompiler.samplerUniform (Q : IndexCompiler A k rho) (S : LFNSamplerFamily k rho)
    (hS : LFNUniform S) :
    ∃ print : ℕ → List Bool, ComputableInPolyTime print encUnary encBits ∧
      ∀ m, print m = samplerWord (Q.sampler S m) := by
  obtain ⟨print, hPrint, hprint⟩ := hS
  refine ⟨printSampler Q print, computable_printSampler Q hPrint, fun m => ?_⟩
  by_cases ha : lfnActivityOnset A ≤ m
  · have hCoins : coinWord A print m = encUnary (S (lfnDimension A m) (lfnDimension_pos A m)).coins := by
      simp only [coinWord, ite_eq_left ha, sourceFields, hprint _ (lfnDimension_pos A m), lfnSamplerDescription,
        Decoder.decode_enc, List.getD_cons_zero]
    rw [Q.sampler_eq_active S m ha]
    simp only [printSampler, ite_eq_left ha, hCoins, encUnary_apply, List.length_replicate,
      sourceCode_eq hprint _ (lfnDimension_pos A m), samplerWord, circuitWord]
    let source : def_algo 0 (sourceWidth A k rho m) := S (lfnDimension A m) (lfnDimension_pos A m)
    have hCode := (Circuit.code_comp (Q.circuit m) source.circuit).trans
      (congrArg (fun n => Circuit.compCode n (Q.circuit m).code source.circuit.code) (Nat.zero_add _))
    exact congrArg (fun code => (encList encBits) [encUnary 0, encUnary source.coins,
      (Circuit.encCode circuitGateEncoding) code]) hCode.symm
  · have hHeader : List.ofFn (BitString.ofList (indexWidth A k m) (headerWord m)) = headerWord m := by
      rw [BitString.ofFn_ofList_eq_take, List.take_left']
      simp [indexWidth, ha, headerWord_length]
    rw [Q.sampler_eq_inactive S m ha]
    simp only [printSampler, ite_eq_right ha, coinWord, samplerWord, circuitWord, Compiler.literal_code,
      hHeader, encUnary_apply, Nat.zero_add, List.replicate_zero]

end Obfuscation.SPRG.LFNIndex

end
