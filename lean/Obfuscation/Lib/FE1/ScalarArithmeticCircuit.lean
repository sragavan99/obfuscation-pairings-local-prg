module

public import Obfuscation.Defs.FE1.EncodedGroup
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
Outside Lean: `CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation`
(`CircuitValue.exists_uniformCircuitFamily_exact`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString`
(`bitsLow`, `bitsTakeWithInput`, `bitsDropWithInput`, `bitsToNat`),
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv`
(`binary_mod'`, `binary_add'`, `binary_sub'`, `binary_mul'`),
`CslibFrontier.Foundations.Data.BitString.Binary` (`BitString.lsbValue_ofFn`,
`BitString.lsbValue_eq_foldr_bit`, `BitString.lowBits_eq_ofFn`),
`CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure`
(`PolynomiallyBounded.polynomial_eval`), `Mathlib.Algebra.Polynomial.Eval.Defs`
(`Polynomial.eval_eq_sum`), and `Mathlib.Data.ZMod.Basic` (`ZMod.val_natCast`, `ZMod.natCast_mod`, `ZMod.natCast_self`).
This file checks the uniform Boolean circuits for little-endian scalar operations
with public modulus and bounds the circuits in the encoded dimensions and modulus length.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.ScalarArithmetic

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

inductive Operation where
  | reduce
  | add
  | sub
  | mul

/-- Compute a canonical residue using binary natural arithmetic. -/
def Operation.residue (op : Operation) (p u v : ℕ) : ℕ :=
  match op with
  | .reduce => u % p
  | .add => (u + v) % p
  | .sub => (u + (p - v % p)) % p
  | .mul => u * v % p

/-- The corresponding operation after interpreting both operands in `ZMod p`. -/
def Operation.apply {p : ℕ} (op : Operation) (u v : ZMod p) : ZMod p :=
  match op with
  | .reduce => u
  | .add => u + v
  | .sub => u - v
  | .mul => u * v

theorem Operation.residue_eq_val (op : Operation) {p : ℕ} (hp : 0 < p) (u v : ℕ) :
    op.residue p u v = (op.apply (u : ZMod p) (v : ZMod p)).val := by
  cases op with
  | reduce => exact (ZMod.val_natCast _ _).symm
  | add => rw [Operation.residue, Operation.apply, ← Nat.cast_add, ZMod.val_natCast]
  | sub =>
      have h : ((p - v % p : ℕ) : ZMod p) = -(v : ZMod p) := by
        rw [Nat.cast_sub ((Nat.mod_lt v hp).le), ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
      rw [Operation.residue, Operation.apply, ← ZMod.val_natCast p (u + (p - v % p)),
        Nat.cast_add, h, sub_eq_add_neg]
  | mul => rw [Operation.residue, Operation.apply, ← Nat.cast_mul, ZMod.val_natCast]

private theorem computable_residue {α : Type} {enc : α ↪ List Bool} {p u v : α → ℕ}
    (op : Operation) (hp : ComputableInPolyTime p enc encNat)
    (hu : ComputableInPolyTime u enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => op.residue (p a) (u a) (v a)) enc encNat := by
  cases op with
  | reduce => exact binary_mod' hu hp
  | add => exact binary_mod' (binary_add' hu hv) hp
  | sub => exact binary_mod' (binary_add' hu (binary_sub' hp (binary_mod' hv hp))) hp
  | mul => exact binary_mod' (binary_mul' hu hv) hp

/-- The two input widths, the output width, and the public modulus. -/
abbrev Parameters := ℕ × ℕ × ℕ × ℕ

def parameterEncoding : Parameters ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary encNat))

def inputWidth (a : Parameters) : ℕ := a.1 + a.2.1

def outputWidth (a : Parameters) : ℕ := a.2.2.1

def modulus (a : Parameters) : ℕ := a.2.2.2

private def compute (op : Operation) (q : Parameters × List Bool) : List Bool :=
  BitString.lowBits (outputWidth q.1) (op.residue (modulus q.1)
    (ofBits (q.2.take q.1.1)) (ofBits (q.2.drop q.1.1)))

private theorem computable_inputWidth :
    ComputableInPolyTime inputWidth parameterEncoding encUnary :=
  unary_add' (fst' id') (fst' (snd' id'))

private theorem computable_outputWidth :
    ComputableInPolyTime outputWidth parameterEncoding encUnary :=
  fst' (snd' (snd' id'))

private theorem computable_compute (op : Operation) :
    ComputableInPolyTime (compute op) (encProd parameterEncoding encBits) encBits := by
  have hParams := fst parameterEncoding encBits
  have hLeft := fst' hParams
  have hMod := snd' (snd' (snd' hParams))
  have hBits := snd parameterEncoding encBits
  exact bitsLow (computable_outputWidth.comp hParams)
    (computable_residue op hMod (bitsToNat.comp (bitsTakeWithInput hBits hLeft))
      (bitsToNat.comp (bitsDropWithInput hBits hLeft)))

private theorem decode_word {n : ℕ} (x : def_bits n) :
    ofBits (List.ofFn x) = (BitString.equivFin n x).val := by
  rw [ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn]

/-- A natural number that fits in its word is recovered exactly by little-endian decoding. -/
theorem val_pairingNatWord {w n : ℕ} (hn : n < 2 ^ w) :
    (BitString.equivFin w (pairingNatWord w n)).val = n := by
  have h : (BitString.equivFin w).symm ⟨n, hn⟩ = pairingNatWord w n := by
    funext i
    exact BitString.equivFin_symm_apply _ _
  rw [← h, Equiv.apply_symm_apply]

/-- Compile each scalar operation into a circuit whose public modulus is supplied to the printer.
The binary data ports contain only the two operands. The right width may be zero for reduction. -/
theorem exists_circuit (op : Operation) :
    ∃ (C : ∀ a : Parameters, def_circuit (inputWidth a) (outputWidth a)) (P : Polynomial ℕ),
      ComputableInPolyTime (fun a => (C a).code) parameterEncoding Boolean.encCode ∧
      (∀ a, circuitSize (C a) ≤ inputWidth a + 2 * outputWidth a +
        3 * P.eval (parameterEncoding a).length) ∧
      ∀ (a : Parameters) (x : def_bits a.1) (y : def_bits a.2.1),
        evalCircuit (C a) (bitsAppend x y) = pairingNatWord (outputWidth a)
          (op.residue (modulus a) (BitString.equivFin a.1 x).val
            (BitString.equivFin a.2.1 y).val) := by
  obtain ⟨C, P, hCode, hSize, hEval⟩ :=
    Complexity.CircuitValue.exists_uniformCircuitFamily_exact computable_inputWidth
      computable_outputWidth (computable_compute op) (fun a _ _ => BitString.length_lowBits _ _)
  refine ⟨C, P, hCode, fun a => circuitSize_le_of_gateCount _ (hSize a), fun a x y => ?_⟩
  have h : List.ofFn (evalCircuit (C a) (bitsAppend x y)) =
      compute op (a, List.ofFn (bitsAppend x y)) :=
    (Complexity.evalCircuitOutputs_code (C a) (bitsAppend x y)).symm.trans
      (hEval a _ List.length_ofFn)
  rw [List.ofFn_fin_append, compute] at h
  have ht : (List.ofFn x ++ List.ofFn y).take a.1 = List.ofFn x := by
    simp
  have hd : (List.ofFn x ++ List.ofFn y).drop a.1 = List.ofFn y := by
    simp
  rw [ht, hd, decode_word, decode_word, BitString.lowBits_eq_ofFn] at h
  exact List.ofFn_injective h

/-- A modulus represented by `w` bits contributes at most `w` bits to the printer parameters. -/
theorem parameterEncoding_length_le (a : Parameters) (w : ℕ) (hp : modulus a < 2 ^ w) :
    (parameterEncoding a).length ≤ 2 * (inputWidth a + outputWidth a) + 3 + w := by
  have hm := length_encNat_le_of_lt_two_pow hp
  simp only [parameterEncoding, Encoding.length_encProd, encUnary_apply, List.length_replicate,
    inputWidth, outputWidth] at ⊢
  unfold modulus at hm
  omega

/-- State the size bound using only the operand widths, output width and a width for the
modulus. Both code printing and the circuit's Boolean evaluation are certified. -/
theorem exists_bounded_circuit (op : Operation) :
    ∃ (C : ∀ a : Parameters, def_circuit (inputWidth a) (outputWidth a)) (K E : ℕ),
      ComputableInPolyTime (fun a => (C a).code) parameterEncoding Boolean.encCode ∧
      (∀ (a : Parameters) (w : ℕ), modulus a < 2 ^ w →
        circuitSize (C a) ≤ K * (2 * (inputWidth a + outputWidth a) + w + 4) ^ E) ∧
      ∀ (a : Parameters) (x : def_bits a.1) (y : def_bits a.2.1),
        evalCircuit (C a) (bitsAppend x y) = pairingNatWord (outputWidth a)
          (op.residue (modulus a) (BitString.equivFin a.1 x).val
            (BitString.equivFin a.2.1 y).val) := by
  obtain ⟨C, P, print, size, eval⟩ := exists_circuit op
  have polynomial : PolynomiallyBounded (fun n => n + 3 * P.eval n) :=
    PolynomiallyBounded.id.add ((PolynomiallyBounded.const 3).mul
      (PolynomiallyBounded.polynomial_eval P))
  obtain ⟨K, E, bound⟩ := polynomiallyBounded_iff_le.mp polynomial
  refine ⟨C, K, E, print, fun a w hp => ?_, eval⟩
  let n := 2 * (inputWidth a + outputWidth a) + w + 3
  have hlen : (parameterEncoding a).length ≤ n := by
    have := parameterEncoding_length_le a w hp
    omega
  have hports : inputWidth a + 2 * outputWidth a ≤ n := by
    dsimp [n]
    omega
  have hEval : P.eval (parameterEncoding a).length ≤ P.eval n := by
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
    exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen k)
  calc
    circuitSize (C a) ≤ inputWidth a + 2 * outputWidth a + 3 * P.eval (parameterEncoding a).length := size a
    _ ≤ n + 3 * P.eval n := Nat.add_le_add hports (Nat.mul_le_mul_left 3 hEval)
    _ ≤ K * (2 * (inputWidth a + outputWidth a) + w + 4) ^ E := bound n

end Obfuscation.FE1.ScalarArithmetic

end
