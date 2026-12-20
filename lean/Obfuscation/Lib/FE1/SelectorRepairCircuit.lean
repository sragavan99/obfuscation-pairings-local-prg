module

public import Obfuscation.Defs.FE1.EncodedSelector
public import Obfuscation.Lib.FE1.QuadraticCircuit
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Outside Lean: `CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation`
(`CircuitValue.exists_uniformCircuitFamily_exact`), the polynomial-time bit and natural
operations (`bitsLow`, `bitsRowWithInput`, `binary_mul'`, `binary_mod'`, `binary_le'`),
`CslibFrontier.Foundations.Data.BitString.Binary` (`BitString.lsbValue_ofFn`),
`CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure` (`PolynomiallyBounded.polynomial_eval`),
and `Mathlib.LinearAlgebra.Matrix.Determinant.Basic` (`Matrix.det_fin_two`).
This file checks circuit families for the selector's matrix and column repairs.
Each circuit receives canonical scalar words and emits all entries of the repaired block.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-- A fixed-width application of the uniform compiler with a size bound on all circuit ports,
gates, and wire incidences. Only the unary dimensions and the public parameters enter the bound. -/
theorem exists_widthCircuit {α : Type} {enc : α ↪ List Bool} {n m : α → ℕ} {f : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hf : ComputableInPolyTime f (encProd enc encBits) encBits)
    (hlen : ∀ a u, u.length = n a → (f (a, u)).length = m a) :
    ∃ (C : ∀ a, def_circuit (n a) (m a)) (K E : ℕ),
      ComputableInPolyTime (fun a => (C a).code) enc Boolean.encCode ∧
      (∀ a, circuitSize (C a) ≤ K * (n a + 2 * m a + (enc a).length + 1) ^ E) ∧
      ∀ (a : α) (x : def_bits (n a)), List.ofFn (evalCircuit (C a) x) = f (a, List.ofFn x) := by
  obtain ⟨C, P, hPrint, hGates, hEval⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact hn hm hf hlen
  have polynomial : PolynomiallyBounded (fun t => t + 3 * P.eval t) :=
    PolynomiallyBounded.id.add ((PolynomiallyBounded.const 3).mul (PolynomiallyBounded.polynomial_eval P))
  obtain ⟨K, E, hSize⟩ := polynomiallyBounded_iff_le.mp polynomial
  refine ⟨C, K, E, hPrint, fun a => ?_, fun a x =>
    (Complexity.evalCircuitOutputs_code (C a) x).symm.trans (hEval a _ List.length_ofFn)⟩
  let t := n a + 2 * m a + (enc a).length
  have hGrowth : P.eval (enc a).length ≤ P.eval t := by
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
    exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) k)
  exact (circuitSize_le_of_gateCount _ (hGates a)).trans
    ((Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_left 3 hGrowth)).trans (hSize t))

theorem computable_binaryDecideEq {α : Type} {enc : α ↪ List Bool} {x y : α → ℕ}
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat) :
    ComputableInPolyTime (fun a => decide (x a = y a)) enc encBool := by
  refine ((of_finite (encOut := encBool) fun b : Bool × Bool => b.1 && b.2).comp
    ((binary_le' hx hy).prod (binary_le' hy hx))).of_enc_eq ?_
  intro a
  apply congrArg encBool
  by_cases h : x a = y a
  · simp [h]
  · by_cases hx' : x a ≤ y a
    · have hy' : ¬ y a ≤ x a := fun hy' => h (Nat.le_antisymm hx' hy')
      simp [h, hx', hy']
    · simp [h, hx']

namespace SelectorRepairCircuit

abbrev Parameters := ℕ × ℕ

def parameterEncoding : Parameters ↪ List Bool := encProd encUnary encNat

def matrixWidth (p : Parameters) : ℕ := (p.1 + p.1) + (p.1 + p.1)

def columnWidth (p : Parameters) : ℕ := p.1 + p.1

private def readScalar (w index : ℕ) (word : List Bool) : ℕ :=
  ofBits ((word.drop (index * w)).take w)

private theorem computable_readScalar {α : Type} {enc : α ↪ List Bool} {w : α → ℕ}
    {word : α → List Bool} (hw : ComputableInPolyTime w enc encUnary)
    (hword : ComputableInPolyTime word enc encBits) (i : ℕ) :
    ComputableInPolyTime (fun a => readScalar (w a) i (word a)) enc encNat := by
  exact bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hword (unary_mul' (const i) hw)) hw)

private def scalarPairList (w a b : ℕ) : List Bool :=
  BitString.lowBits w a ++ BitString.lowBits w b

private def matrixRepair (q : Parameters × List Bool) : List Bool :=
  let w := q.1.1
  let p := q.1.2
  let cell := fun i => readScalar w i q.2
  if cell 0 * cell 3 % p = cell 1 * cell 2 % p then
    scalarPairList w (1 % p) 0 ++ scalarPairList w 0 (1 % p)
  else q.2

private def columnRepair (q : Parameters × List Bool) : List Bool :=
  let w := q.1.1
  let p := q.1.2
  if readScalar w 0 q.2 = 0 ∧ readScalar w 1 q.2 = 0 then scalarPairList w (1 % p) 0
  else q.2

private theorem computable_matrixRepair :
    ComputableInPolyTime matrixRepair (encProd parameterEncoding encBits) encBits := by
  have hArg := fst parameterEncoding encBits
  have hWord := snd parameterEncoding encBits
  have hW := fst' hArg
  have hP := snd' hArg
  have hRead := computable_readScalar hW hWord
  have hCond := computable_binaryDecideEq
    (binary_mod' (binary_mul' (hRead 0) (hRead 3)) hP)
    (binary_mod' (binary_mul' (hRead 1) (hRead 2)) hP)
  have hOne := bitsLow hW (binary_mod' (const 1) hP)
  have hZero := bitsLow hW (const 0)
  refine (ite' hCond (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hOne hZero)
    (ComputableInPolyTime.bitsAppend hZero hOne)) hWord).of_enc_eq ?_
  intro q
  simp [matrixRepair, scalarPairList]

private theorem computable_columnRepair :
    ComputableInPolyTime columnRepair (encProd parameterEncoding encBits) encBits := by
  have hArg := fst parameterEncoding encBits
  have hWord := snd parameterEncoding encBits
  have hW := fst' hArg
  have hP := snd' hArg
  have hRead := computable_readScalar hW hWord
  have hCond := (of_finite (encOut := encBool) fun b : Bool × Bool => b.1 && b.2).comp
    ((computable_binaryDecideEq (hRead 0) (const 0)).prod (computable_binaryDecideEq (hRead 1) (const 0)))
  refine (ite' hCond (ComputableInPolyTime.bitsAppend (bitsLow hW (binary_mod' (const 1) hP)) (bitsLow hW (const 0))) hWord).of_enc_eq ?_
  intro q
  simp only [columnRepair, Function.comp_apply]
  by_cases h₀ : readScalar q.1.1 0 q.2 = 0 <;> by_cases h₁ : readScalar q.1.1 1 q.2 = 0 <;>
    simp [h₀, h₁, scalarPairList]

variable {F : def_pairing} {κ : ℕ}

/-- Pack a 2 by 2 scalar matrix in row-major order. -/
def matrixWord (G : EncodedGroup F κ) (A : Matrix (Fin 2) (Fin 2) G.Scalar) :
    def_bits (matrixWidth (F.scalarLength κ, G.order)) :=
  Obfuscation.bitsAppend (scalarRowWord (A 0)) (scalarRowWord (A 1))

private theorem matrixWord_list (G : EncodedGroup F κ) (A : Matrix (Fin 2) (Fin 2) G.Scalar) :
    List.ofFn (matrixWord G A) = List.ofFn (scalarWord (A 0 0)) ++ List.ofFn (scalarWord (A 0 1)) ++
      List.ofFn (scalarWord (A 1 0)) ++ List.ofFn (scalarWord (A 1 1)) := by
  calc
    _ = List.ofFn (scalarRowWord (A 0)) ++ List.ofFn (scalarRowWord (A 1)) := List.ofFn_fin_append _ _
    _ = _ := by
      have h₀ : List.ofFn (scalarRowWord (A 0)) = List.ofFn (scalarWord (A 0 0)) ++
          List.ofFn (scalarWord (A 0 1)) := List.ofFn_fin_append _ _
      have h₁ : List.ofFn (scalarRowWord (A 1)) = List.ofFn (scalarWord (A 1 0)) ++
          List.ofFn (scalarWord (A 1 1)) := List.ofFn_fin_append _ _
      simp only [h₀, h₁, List.append_assoc]

private theorem lowBits_scalarWord (G : EncodedGroup F κ) (a : G.Scalar) :
    BitString.lowBits (F.scalarLength κ) a.val = List.ofFn (scalarWord a) :=
  BitString.lowBits_eq_ofFn ..

private theorem readScalar_prefix {n : ℕ} (x : def_bits n) (rest : List Bool) :
    ofBits ((List.ofFn x ++ rest).take n) = (BitString.equivFin n x).val := by
  have h : (List.ofFn x ++ rest).take n = List.ofFn x := by simp
  rw [h, ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn]

private theorem readScalar_canonical (G : EncodedGroup F κ) (positive : 0 < G.order)
    (a : G.Scalar) (rest : List Bool) :
    ofBits ((List.ofFn (scalarWord a) ++ rest).take (F.scalarLength κ)) = a.val := by
  let _ : NeZero G.order := ⟨Nat.ne_of_gt positive⟩
  rw [readScalar_prefix, ScalarArithmetic.val_pairingNatWord (a.val_lt.trans G.order_fits)]

private theorem matrixRepair_eval (G : EncodedGroup F κ) (positive : 0 < G.order)
    (A : Matrix (Fin 2) (Fin 2) G.Scalar) :
    matrixRepair ((F.scalarLength κ, G.order), List.ofFn (matrixWord G A)) =
      List.ofFn (matrixWord G (repairSelectorMatrix A)) := by
  let _ : NeZero G.order := ⟨Nat.ne_of_gt positive⟩
  let w := F.scalarLength κ
  let a := List.ofFn (scalarWord (A 0 0))
  let b := List.ofFn (scalarWord (A 0 1))
  let c := List.ofFn (scalarWord (A 1 0))
  let d := List.ofFn (scalarWord (A 1 1))
  have input : List.ofFn (matrixWord G A) = a ++ b ++ c ++ d := matrixWord_list G A
  have h0 : readScalar w 0 (a ++ b ++ c ++ d) = (A 0 0).val := by
    simp only [readScalar, Nat.zero_mul, List.drop_zero, List.append_assoc, a]
    exact readScalar_canonical G positive _ _
  have h1 : readScalar w 1 (a ++ b ++ c ++ d) = (A 0 1).val := by
    have ha : a.length = w := by simp [a, w]
    have hd : (a ++ b ++ c ++ d).drop w = b ++ c ++ d := by
      simpa only [ha, List.append_assoc] using List.drop_append_length (l₁ := a) (l₂ := b ++ c ++ d)
    rw [readScalar, Nat.one_mul, hd]
    simpa only [List.append_assoc] using readScalar_canonical G positive (A 0 1) (c ++ d)
  have h2 : readScalar w 2 (a ++ b ++ c ++ d) = (A 1 0).val := by
    have h : 2 * w = (a ++ b).length := by simp [a, b, w, two_mul]
    rw [readScalar, h, show a ++ b ++ c ++ d = (a ++ b) ++ (c ++ d) by simp [List.append_assoc],
      List.drop_append_length]
    exact readScalar_canonical G positive _ _
  have h3 : readScalar w 3 (a ++ b ++ c ++ d) = (A 1 1).val := by
    have h : 3 * w = (a ++ b ++ c).length := by simp [a, b, c, w, Nat.succ_mul, Nat.add_assoc]
    rw [readScalar, h, List.drop_append_length, ← List.append_nil d]
    exact readScalar_canonical G positive _ _
  have test : (A 0 0).val * (A 1 1).val % G.order = (A 0 1).val * (A 1 0).val % G.order ↔ A.det = 0 := by
    rw [Matrix.det_fin_two, sub_eq_zero, ← ZMod.val_mul, ← ZMod.val_mul]
    exact (ZMod.val_injective _).eq_iff
  dsimp only [w] at h0 h1 h2 h3
  simp only [matrixRepair, input, h0, h1, h2, h3, test, repairSelectorMatrix]
  split_ifs
  · rw [matrixWord_list]
    simp only [← lowBits_scalarWord G, scalarPairList, ZMod.val_one_eq_one_mod, ZMod.val_zero,
      Matrix.one_apply, ite_true, Fin.zero_ne_one, show (1 : Fin 2) ≠ 0 by decide, ite_false, List.append_assoc]
  · exact input.symm

private theorem columnRepair_eval (G : EncodedGroup F κ) (positive : 0 < G.order)
    (x : Fin 2 → G.Scalar) :
    columnRepair ((F.scalarLength κ, G.order), List.ofFn (scalarRowWord x)) =
      List.ofFn (scalarRowWord (repairSelectorColumn x)) := by
  let _ : NeZero G.order := ⟨Nat.ne_of_gt positive⟩
  let w := F.scalarLength κ
  let a := List.ofFn (scalarWord (x 0))
  let b := List.ofFn (scalarWord (x 1))
  have input : List.ofFn (scalarRowWord x) = a ++ b := List.ofFn_fin_append _ _
  have h0 : readScalar w 0 (a ++ b) = (x 0).val := by
    simp only [readScalar, Nat.zero_mul, List.drop_zero, a]
    exact readScalar_canonical G positive _ _
  have h1 : readScalar w 1 (a ++ b) = (x 1).val := by
    have ha : a.length = w := by simp [a, w]
    have hd : (a ++ b).drop w = b := by
      simpa only [ha] using List.drop_append_length (l₁ := a) (l₂ := b)
    rw [readScalar, Nat.one_mul, hd]
    simpa only [List.append_nil] using readScalar_canonical G positive (x 1) []
  have test : (x 0).val = 0 ∧ (x 1).val = 0 ↔ x = 0 := by
    rw [ZMod.val_eq_zero, ZMod.val_eq_zero]
    constructor
    · rintro ⟨h₀, h₁⟩
      funext j
      fin_cases j <;> assumption
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
  dsimp only [w] at h0 h1
  simp only [columnRepair, input, h0, h1, test, repairSelectorColumn]
  split_ifs
  · rw [show List.ofFn (scalarRowWord (fun i : Fin 2 => if i = 0 then (1 : G.Scalar) else 0)) =
      List.ofFn (scalarWord (1 : G.Scalar)) ++ List.ofFn (scalarWord (0 : G.Scalar)) by
        exact List.ofFn_fin_append _ _]
    simp only [← lowBits_scalarWord G, scalarPairList, ZMod.val_one_eq_one_mod, ZMod.val_zero]
  · exact input.symm

/-- Repair a matrix with one local circuit. The public modulus is wired in and each input
word is already reduced modulo that modulus. -/
theorem exists_matrixCircuit :
    ∃ (C : ∀ q : Parameters, def_circuit (matrixWidth q) (matrixWidth q)) (K E : ℕ),
      ComputableInPolyTime (fun a => (C a).code) parameterEncoding Boolean.encCode ∧
      (∀ q, circuitSize (C q) ≤ K * (3 * matrixWidth q + (parameterEncoding q).length + 1) ^ E) ∧
      ∀ {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ), 0 < G.order →
        ∀ A : Matrix (Fin 2) (Fin 2) G.Scalar,
          evalCircuit (C (F.scalarLength κ, G.order)) (matrixWord G A) = matrixWord G (repairSelectorMatrix A) := by
  have hWidth : ComputableInPolyTime matrixWidth parameterEncoding encUnary := by
    have h := fst encUnary encNat
    exact unary_add' (unary_add' h h) (unary_add' h h)
  have hlen q word (hWord : word.length = matrixWidth q) : (matrixRepair (q, word)).length = matrixWidth q := by
    simp only [matrixRepair]
    split_ifs
    · simp [matrixWidth, scalarPairList, Nat.add_assoc]
    · exact hWord
  obtain ⟨C, K, E, hPrint, hSize, hEval⟩ := exists_widthCircuit hWidth hWidth computable_matrixRepair hlen
  refine ⟨C, K, E, hPrint, fun q => ?_, fun G hp A => ?_⟩
  · simpa [Nat.add_mul, two_mul, Nat.succ_mul, Nat.add_assoc] using hSize q
  · exact List.ofFn_injective ((hEval _ (matrixWord G A)).trans (matrixRepair_eval G hp A))

/-- Repair a column with one local circuit, emitting the two canonical repaired entries. -/
theorem exists_columnCircuit :
    ∃ (C : ∀ q : Parameters, def_circuit (columnWidth q) (columnWidth q)) (K E : ℕ),
      ComputableInPolyTime (fun a => (C a).code) parameterEncoding Boolean.encCode ∧
      (∀ q, circuitSize (C q) ≤ K * (3 * columnWidth q + (parameterEncoding q).length + 1) ^ E) ∧
      ∀ {F : def_pairing} {κ : ℕ} (G : EncodedGroup F κ), 0 < G.order →
        ∀ x : Fin 2 → G.Scalar,
          evalCircuit (C (F.scalarLength κ, G.order)) (scalarRowWord x) = scalarRowWord (repairSelectorColumn x) := by
  have hWidth : ComputableInPolyTime columnWidth parameterEncoding encUnary :=
    unary_add' (fst encUnary encNat) (fst encUnary encNat)
  have hlen q word (hWord : word.length = columnWidth q) : (columnRepair (q, word)).length = columnWidth q := by
    simp only [columnRepair]
    split_ifs
    · simp [columnWidth, scalarPairList]
    · exact hWord
  obtain ⟨C, K, E, hPrint, hSize, hEval⟩ := exists_widthCircuit hWidth hWidth computable_columnRepair hlen
  refine ⟨C, K, E, hPrint, fun q => ?_, fun G hp x => ?_⟩
  · simpa [Nat.add_mul, two_mul, Nat.succ_mul, Nat.add_assoc] using hSize q
  · exact List.ofFn_injective ((hEval (_, G.order) (scalarRowWord x)).trans (columnRepair_eval G hp x))

end SelectorRepairCircuit

end Obfuscation.FE1

end
