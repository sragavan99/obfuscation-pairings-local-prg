module

public import Obfuscation.Lib.FE1.PaddedViewParserMachine
import Obfuscation.Lib.FE1.TerminalMachineCircuits

/-!
Outside Lean: cslib-frontier's polynomial-time-to-circuit compilation and
product encoding length equations, and mathlib's polynomial evaluation laws.
Checks a uniform polynomial reserve for the full size of the padded view circuit, including ports.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib.Encoding Turing.MultiTapeTM Polynomial

theorem paddedViewAdvice_length_le (I : Instance) (o cap : ℕ)
    (E : def_fe_1key I.security I.messageWidth I.functionCap o) :
    (paddedViewAdviceEncoding (paddedViewAdvice I o cap E)).length ≤
      8 * (I.security + I.messageWidth + I.functionCap + o + cap + ((E.pkLen + E.keyLen) + E.ctLen)) + 16 := by
  simp only [paddedViewAdvice, paddedViewAdviceEncoding, shapeEncoding, length_encProd,
    encUnary_apply, List.length_replicate]
  omega

theorem exists_paddedViewReserve (C : Configuration) (valid : C.Valid) (bound : Polynomial ℕ) :
    ∃ extra : Polynomial ℕ, ∀ (I : Instance) (o cap n Y : ℕ)
      (E : def_fe_1key I.security I.messageWidth I.functionCap o),
      I.security + I.messageWidth + I.functionCap + o + cap + n + ((E.pkLen + E.keyLen) + E.ctLen) ≤ bound.eval Y →
      ∃ processor : def_circuit n ((E.pkLen + E.keyLen) + E.ctLen),
        circuitSize processor ≤ extra.eval Y ∧
        ∀ word, evalCircuit processor word = padSelectiveWord C I o cap E (List.ofFn word) := by
  obtain ⟨c, d, compiler⟩ := exists_terminalMachineCircuits (computable_paddedViewWord C valid)
  let extra : Polynomial ℕ := 2 * bound + 3 * (bound * (Polynomial.C c * (128 * (bound + 1)) ^ d + 2))
  refine ⟨extra, fun I o cap n Y E limits => ?_⟩
  let advice := paddedViewAdvice I o cap E
  let m := (E.pkLen + E.keyLen) + E.ctLen
  let B := bound.eval Y
  have hAdvice := paddedViewAdvice_length_le I o cap E
  change (paddedViewAdviceEncoding advice).length ≤
    8 * (I.security + I.messageWidth + I.functionCap + o + cap + m) + 16 at hAdvice
  change I.security + I.messageWidth + I.functionCap + o + cap + n + m ≤ B at limits
  have hWidth : n + 2 * m ≤ 2 * B := by omega
  have hOutput : m ≤ B := by omega
  have hInput : 4 * (paddedViewAdviceEncoding advice).length + 2 * m + n + 4 ≤ 128 * (B + 1) := by omega
  obtain ⟨processor, size, eval⟩ := compiler advice n m
  refine ⟨processor, ?_, fun word => (eval word).trans (paddedViewWord_eq C I o cap E (List.ofFn word))⟩
  have hDegree := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hInput d)
  have hGates := Nat.mul_le_mul hOutput (Nat.add_le_add_right hDegree 2)
  have hSize := (circuitSize_le_of_gateCount processor size).trans
    (Nat.add_le_add hWidth (Nat.mul_le_mul_left 3 hGates))
  simpa only [extra, eval_add, eval_mul, eval_pow, eval_C, eval_one, eval_ofNat, B] using hSize

end Obfuscation.FE1.PublicWorkNetwork

end
