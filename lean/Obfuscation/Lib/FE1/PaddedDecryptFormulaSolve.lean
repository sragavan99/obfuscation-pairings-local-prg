module

public import Obfuscation.Lib.FE1.PaddedDecryptArithmetic
public import Obfuscation.Defs.Formula
import Obfuscation.Lib.FE1.PaddedDecryptSelectorColumns
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
Outside Lean: cslib-frontier's `foldlWith_of_bounded_growth`,
`foldl_of_bounded_growth`, and `BitString.bitEquiv_symm_foldl_xor`.
Checks exact polynomial-time back substitution for every binary matrix,
including matrices assembled from arbitrary malformed root words.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime

def paddedDecryptXor (word : List Bool) : Bool := word.foldl Bool.xor false

theorem paddedDecryptXor_polyTime : ComputableInPolyTime paddedDecryptXor encBits encBool := by
  apply foldl_of_bounded_growth (encA := encBool) (encL := encBits) (growth := 0)
  · exact id'
  · exact const false
  · exact bool_xor
  · intro a b
    cases a <;> cases b <;> decide

theorem paddedDecryptXor_eq {n : ℕ} (bits : Fin n → ZMod 2) :
    paddedDecryptXor (List.ofFn (fun j => decide (bits j = 1))) = decide ((∑ j, bits j) = 1) := by
  apply BitString.bitEquiv.symm.injective
  change BitString.bitEquiv.symm ((List.ofFn fun j => BitString.bitEquiv (bits j)).foldl Bool.xor false) =
    BitString.bitEquiv.symm (BitString.bitEquiv (∑ j, bits j))
  rw [BitString.bitEquiv_symm_foldl_xor, RingEquiv.symm_apply_apply, Fin.sum_univ_def, List.map_ofFn]
  simp only [Function.comp_def, RingEquiv.symm_apply_apply, List.ofFn_eq_map]

abbrev PaddedDecryptFormula := ℕ × List (List Bool)
abbrev PaddedDecryptFormulaEncoding := encProd encUnary (encList encBits)
abbrev PaddedDecryptFormulaStep := (PaddedDecryptFormula × List Bool) × ℕ
abbrev PaddedDecryptFormulaStepEncoding := encProd (encProd PaddedDecryptFormulaEncoding encBits) encUnary

def paddedDecryptFormulaTerm (p : (ℕ × List Bool × List Bool) × ℕ) : Bool :=
  let i := p.1.1
  let row := p.1.2.1
  let suffix := p.1.2.2
  let j := p.2
  decide (i < j) && row.getD j false && suffix.getD (j - (i + 1)) false

theorem paddedDecryptFormulaTerm_polyTime :
    ComputableInPolyTime paddedDecryptFormulaTerm
      (encProd (encProd encUnary (encProd encBits encBits)) encUnary) encBool := by
  let p := id' (encIn := encProd (encProd encUnary (encProd encBits encBits)) encUnary)
  let i := p.fst'.fst'
  let j := p.snd'
  let a := bitsGetDWithInput p.fst'.snd'.fst' j false
  let b := bitsGetDWithInput p.fst'.snd'.snd' (unary_sub' j (unary_add' i (const 1))) false
  exact bool_and' (bool_and' (unary_lt' i j) a) b

def paddedDecryptFormulaStep (p : PaddedDecryptFormulaStep) : List Bool :=
  let rows := p.1.1.1
  let i := rows - p.2 - 1
  let row := p.1.1.2.getD i []
  let suffix := p.1.2
  let products := (List.range rows).map (fun j => paddedDecryptFormulaTerm ((i, row, suffix), j))
  (row.getD rows false ^^ paddedDecryptXor products) :: suffix

theorem paddedDecryptFormulaStep_polyTime :
    ComputableInPolyTime paddedDecryptFormulaStep PaddedDecryptFormulaStepEncoding encBits := by
  let p := id' (encIn := PaddedDecryptFormulaStepEncoding)
  let rows := p.fst'.fst'.fst'
  let i := unary_sub' (unary_sub' rows p.snd') (const 1)
  let row := listGetDWithInput p.fst'.fst'.snd' i []
  let par := i.prod (row.prod p.fst'.snd')
  let q := id' (encIn := encProd PaddedDecryptFormulaStepEncoding encUnary)
  let term := paddedDecryptFormulaTerm_polyTime.comp ((par.comp q.fst').prod q.snd')
  let products := mapToBitsWithInput
    (f := fun (p : PaddedDecryptFormulaStep) j => paddedDecryptFormulaTerm
      ((p.1.1.1 - p.2 - 1, p.1.1.2.getD (p.1.1.1 - p.2 - 1) [], p.1.2), j))
    (range.comp rows) term
  let rhs := bitsGetDWithInput row rows false
  let bit := bool_xor.comp (rhs.prod (paddedDecryptXor_polyTime.comp products))
  exact bitsCons bit p.fst'.snd'

def paddedDecryptFormulaSolve (p : PaddedDecryptFormula) : List Bool :=
  (List.range p.1).foldl (fun acc k => paddedDecryptFormulaStep ((p, acc), k)) []

theorem paddedDecryptFormulaSolve_polyTime :
    ComputableInPolyTime paddedDecryptFormulaSolve PaddedDecryptFormulaEncoding encBits := by
  let p := id' (encIn := PaddedDecryptFormulaEncoding)
  unfold paddedDecryptFormulaSolve
  apply foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun q acc k => paddedDecryptFormulaStep ((q, acc), k)) (growth := fun _ => 1)
  · exact p
  · exact range.comp p.fst'
  · exact const []
  · exact paddedDecryptFormulaStep_polyTime
  · exact PolyBounded.const 1
  · intro q acc k _
    simp only [paddedDecryptFormulaStep, encBits_apply, List.length_cons, Nat.le_refl]

private theorem paddedFormulaFuel_stable {n : ℕ} (H : FormulaSystem n) (a b : ℕ)
    (i : Fin (n + 1)) (ha : n + 1 ≤ i.val + a) (hb : n + 1 ≤ i.val + b) :
    formulaSolveAux H i a = formulaSolveAux H i b := by
  induction a generalizing b i with
  | zero => have := i.isLt; omega
  | succ a ih =>
    cases b with
    | zero => have := i.isLt; omega
    | succ b =>
      simp only [formulaSolveAux]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i.val < j.val
      · simp only [show i < j from hij, ite_true]
        rw [ih b j (by omega) (by omega)]
      · simp only [show ¬i < j from hij, ite_false]

private theorem paddedFormulaSolve_rec {n : ℕ} (H : FormulaSystem n) (i : Fin (n + 1)) :
    formulaSolve H i = H i (Fin.last (n + 1)) +
      ∑ j : Fin (n + 1), if i < j then H i j.castSucc * formulaSolve H j else 0 := by
  change formulaSolveAux H i (n + 1) = _
  rw [formulaSolveAux]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i.val < j.val
  · simp only [show i < j from hij, ite_true, formulaSystemLeft, formulaSolve]
    have hj : 0 < j.val := by omega
    exact congrArg (fun z => H i j.castSucc * z) (paddedFormulaFuel_stable H n (n + 1) j (by omega) (by omega))
  · simp only [show ¬i < j from hij, ite_false]

private def paddedFormulaMatrix {n : ℕ} (H : FormulaSystem n) : PaddedDecryptFormula :=
  (n + 1, List.ofFn fun i => List.ofFn fun j => decide (H i j = 1))

private def paddedFormulaSuffix {n : ℕ} (H : FormulaSystem n) (k : ℕ) (fit : k ≤ n + 1) :
    List Bool :=
  List.ofFn fun j : Fin k => decide (formulaSolve H ⟨n + 1 - k + j.val, by omega⟩ = 1)

private theorem paddedFormulaHead_eq {n : ℕ} (H : FormulaSystem n) (k : ℕ) (hk : k < n + 1) :
    let i : Fin (n + 1) := ⟨n + 1 - k - 1, by omega⟩
    (paddedDecryptFormulaStep ((paddedFormulaMatrix H, paddedFormulaSuffix H k hk.le), k)).headD false =
      decide (formulaSolve H i = 1) := by
  intro i
  unfold paddedDecryptFormulaStep
  simp only [List.headD_cons, paddedFormulaMatrix]
  have readRow := selector_getD_ofFn (fun a => List.ofFn fun c => decide (H a c = 1)) i.val []
  simp only [i.isLt, dite_true] at readRow
  change (((List.ofFn (fun a => List.ofFn fun c => decide (H a c = 1))).getD i.val []).getD (n + 1) false ^^
      paddedDecryptXor ((List.range (n + 1)).map _)) = _
  rw [readRow]
  have rhs := selector_getD_ofFn (fun c => decide (H i c = 1)) (n + 1) false
  simp only [Nat.lt_succ_self, dite_true] at rhs
  rw [rhs]
  rw [← selector_finValues, List.map_map, ← List.ofFn_eq_map]
  have products :
      List.ofFn (fun j : Fin (n + 1) => paddedDecryptFormulaTerm
        ((i.val, List.ofFn (fun c => decide (H i c = 1)), paddedFormulaSuffix H k hk.le), j.val)) =
      List.ofFn (fun j : Fin (n + 1) =>
        decide ((if i < j then H i j.castSucc * formulaSolve H j else 0) = 1)) := by
    apply congrArg List.ofFn
    funext j
    unfold paddedDecryptFormulaTerm
    dsimp only
    by_cases h : i.val < j.val
    · have hj : j.val < n + 1 := j.isLt
      have idx : j.val - (i.val + 1) < k := by
        have hi : i.val = n + 1 - k - 1 := rfl
        omega
      have place : n + 1 - k + (j.val - (i.val + 1)) = j.val := by
        have hi : i.val = n + 1 - k - 1 := rfl
        omega
      have col := selector_getD_ofFn (fun c => decide (H i c = 1)) j.val false
      have bounded : j.val < n + 2 := by omega
      simp only [bounded, dite_true] at col
      unfold paddedFormulaSuffix
      rw [col, selector_getD_ofFn]
      simp only [h, show i < j from h, ite_true, decide_true, Bool.true_and, idx, dite_true]
      have step : (⟨n + 1 - k + (j.val - (i.val + 1)), by omega⟩ : Fin (n + 1)) = j :=
        Fin.ext place
      rw [step]
      exact (map_mul BitString.bitEquiv _ _).symm
    · simp only [h, show ¬i < j from h, ite_false, decide_false, Bool.false_and, zero_ne_one]
  simp only [Function.comp_def]
  change (decide (H i (Fin.last (n + 1)) = 1) ^^ paddedDecryptXor
    (List.ofFn (fun j : Fin (n + 1) => paddedDecryptFormulaTerm
      ((i.val, List.ofFn (fun c => decide (H i c = 1)), paddedFormulaSuffix H k hk.le), j.val)))) = _
  rw [products, paddedDecryptXor_eq, paddedFormulaSolve_rec H i]
  exact (map_add BitString.bitEquiv _ _).symm

private theorem paddedFormulaFold_eq {n : ℕ} (H : FormulaSystem n) (k : ℕ) (fit : k ≤ n + 1) :
    (List.range k).foldl (fun acc r => paddedDecryptFormulaStep ((paddedFormulaMatrix H, acc), r)) [] =
      paddedFormulaSuffix H k fit := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    have hk : k < n + 1 := by omega
    have head := paddedFormulaHead_eq H k hk
    unfold paddedFormulaSuffix
    rw [List.ofFn_succ]
    change paddedDecryptFormulaStep ((paddedFormulaMatrix H, paddedFormulaSuffix H k hk.le), k) = _
    unfold paddedDecryptFormulaStep at ⊢ head
    dsimp only at ⊢ head
    simp only [List.headD_cons] at head
    rw [head]
    congr 1
    apply congrArg List.ofFn
    funext j
    have hIdx : (⟨n + 1 - k + j.val, by omega⟩ : Fin (n + 1)) =
        ⟨n + 1 - (k + 1) + j.succ.val, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [hIdx]

theorem paddedDecryptFormulaSolve_eq {n : ℕ} (H : FormulaSystem n) :
    paddedDecryptFormulaSolve (n + 1, List.ofFn fun i => List.ofFn fun j => decide (H i j = 1)) =
      List.ofFn fun i => decide (formulaSolve H i = 1) := by
  change paddedDecryptFormulaSolve (paddedFormulaMatrix H) = _
  change (List.range (n + 1)).foldl (fun acc k => paddedDecryptFormulaStep ((paddedFormulaMatrix H, acc), k)) [] = _
  rw [paddedFormulaFold_eq H (n + 1) le_rfl]
  simp only [paddedFormulaSuffix, Nat.sub_self, Nat.zero_add, Fin.eta]

end Obfuscation.FE1

end
