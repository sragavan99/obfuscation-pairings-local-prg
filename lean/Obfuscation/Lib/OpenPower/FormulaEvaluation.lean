module

public import Obfuscation.Lib.OpenPower.FormulaLocalEval
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Prefix

/-!
Evaluation of the masked integer formula in `lem_formula`.
Outside Lean: `CslibFrontier.Foundations.Data.BitString.Basic`
(`BitString.val_equivFin_eq_sum`),
`CslibFrontier.Foundations.Data.BitString.Binary` (`BitString.testBit_equivFin`),
`CslibFrontier.Foundations.Data.BitString.Prefix`
(`BitString.val_equivFin_eq_div_mod_of_testBit`, `BitString.val_equivFin_zeroExtend_of_ge`),
`CslibFrontier.Foundations.Data.BitString.BitVec`
(`BitString.toNat_equivBitVec_eq_equivFin`),
`CslibFrontier.Computability.Circuit.Boolean.CarrySave.Reduce`
(`Boolean.val_eval_sumPairs`, `Boolean.pairVal_eval_pairWithZero`),
and `CslibFrontier.Computability.Circuit.Unfolding` (`Circuit.eval_toFormula`).
-/

public section

namespace Obfuscation.OpenPower

open Cslib Cslib.Circuits ExpGarbling LocalVariables Routing
open scoped BigOperators

private def wordSum {n w : ℕ} (X : def_bits n) (words : List (def_circuit n w)) : ℕ :=
  (words.map fun c => unsigned (c.eval Boolean.interpretation X)).sum

private theorem wordSum_append {n w : ℕ} (X : def_bits n)
    (left right : List (def_circuit n w)) :
    wordSum X (left ++ right) = wordSum X left + wordSum X right := by
  simp only [wordSum, List.map_append, List.sum_append]

private theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (value : β → ℕ) :
    ((l.flatMap f).map value).sum = (l.map fun a => ((f a).map value).sum).sum := by
  induction l with
  | nil => rfl
  | cons a tail ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem wordValue_eq_unsigned {w : ℕ} (b : def_bits w) : wordValue b = unsigned b :=
  BitString.toNat_equivBitVec_eq_equivFin b

private theorem eval_partialProduct {n p w : ℕ} (left right : Fin p → Formula Boolean.signature n)
    (X : def_bits n) (hw : 2 * p ≤ w) (shift : Fin p) :
    unsigned ((wordCircuit fun bit : Fin w =>
      if h : shift.val ≤ bit.val ∧ bit.val - shift.val < p then
        (left shift).and (right ⟨bit.val - shift.val, h.2⟩)
      else Formula.const false).eval Boolean.interpretation X) =
      (((left shift).eval Boolean.interpretation X).toNat * 2 ^ shift.val) *
        unsigned (fun i => (right i).eval Boolean.interpretation X) := by
  let rightWord : def_bits p := fun i => (right i).eval Boolean.interpretation X
  let b := (left shift).eval Boolean.interpretation X
  let Z := (unsigned rightWord) <<< shift.val
  have hZ : Z < 2 ^ w := by
    change unsigned rightWord <<< shift.val < 2 ^ w
    rw [Nat.shiftLeft_eq]
    have hpow : (2 : ℕ) ^ shift.val ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) shift.isLt.le
    have h := Nat.mul_lt_mul_of_lt_of_le (BitString.equivFin p rightWord).isLt hpow
      (Nat.two_pow_pos p)
    rw [← Nat.pow_add] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [eval_wordCircuit]
  change unsigned _ = (b.toNat * 2 ^ shift.val) * unsigned rightWord
  cases hb : b
  · have he : (fun bit : Fin w =>
          (if h : shift.val ≤ bit.val ∧ bit.val - shift.val < p then
            (left shift).and (right ⟨bit.val - shift.val, h.2⟩)
          else Formula.const false).eval Boolean.interpretation X) = fun _ => false := by
      funext bit
      split <;> simp [show (left shift).eval Boolean.interpretation X = false from hb]
    rw [he, unsigned, BitString.val_equivFin_false]
    simp
  · have he (bit : Fin w) :
        (if h : shift.val ≤ bit.val ∧ bit.val - shift.val < p then
          (left shift).and (right ⟨bit.val - shift.val, h.2⟩)
        else Formula.const false).eval Boolean.interpretation X = Z.testBit (0 + bit.val) := by
      simp only [Z, Nat.zero_add, Nat.testBit_shiftLeft]
      by_cases hlo : shift.val ≤ bit.val
      · by_cases hhi : bit.val - shift.val < p
        · have ht := BitString.testBit_equivFin rightWord (⟨bit.val - shift.val, hhi⟩ : Fin p)
          simp only [hlo, hhi, and_self, dite_true, Formula.eval_and,
            show (left shift).eval Boolean.interpretation X = true from hb,
            Bool.true_and, decide_true]
          exact ht.symm
        · have ht := Nat.testBit_lt_two_pow ((BitString.equivFin p rightWord).isLt.trans_le
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hhi)))
          simp [hlo, hhi, ht]
      · simp [hlo]
    rw [unsigned, BitString.val_equivFin_eq_div_mod_of_testBit he, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt hZ]
    simp only [Bool.toNat_true, Nat.one_mul, Z, Nat.shiftLeft_eq, Nat.mul_comm]

/-- The packed shifted terms sum to the product of the two underlying word values. -/
private theorem wordSum_productWords {n p w : ℕ} (left right : Fin p → Formula Boolean.signature n)
    (X : def_bits n) (hw : 2 * p ≤ w) :
    wordSum X (productWords left right : List (def_circuit n w)) =
      unsigned (fun i => (left i).eval Boolean.interpretation X) *
        unsigned (fun i => (right i).eval Boolean.interpretation X) := by
  unfold wordSum productWords
  simp only [List.map_map, Function.comp_def, eval_partialProduct left right X hw]
  rw [← List.ofFn_eq_map, List.sum_ofFn, ← Finset.sum_mul, ← BitString.val_equivFin_eq_sum]

variable {q ellP W hS P0 n : ℕ}
variable (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
variable (matrix : OutputMatrix hS P0 (M q)) (site : Site q)
variable (x : def_bits n) (rawB : def_bits (NB ellP))

private theorem wordSum_padWords (row : RowDescription q ellP) :
    let coins := wireCoins matrix ((Nat.le_add_right _ _).trans fits)
    let address := fun arg : RowInput q ellP => (⟨arg.track, applyOffset arg.offset site⟩ : Position q)
    wordSum (assignment fits matrix site (globalMessage x rawB)) (padWords row) =
      ∑ j : Fin row.arity, let arg := row.input j
        pad (label coins (address arg) (arg.colour ^^ wireMask coins (address arg)))
          (matrixB rawB) arg.column := by
  dsimp only
  unfold wordSum padWords
  rw [sum_map_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_map_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  unfold pad
  apply Finset.sum_congr rfl
  intro i _
  have hw : 2 * ellP ≤ openedWidth ellP W hS := by
    change 2 * ellP ≤ 2 * ellP + 2 * W ^ 4 + 8 + Nat.clog 2 (hS + 1)
    omega
  change wordSum (assignment fits matrix site (globalMessage x rawB)) (productWords _ _) = _
  rw [wordSum_productWords _ _ _ hw]
  simp only [eval_selectedWordBit, eval_semanticBit, eval_formulaInput, globalMessage, bitsAppend,
    Fin.append_right, matrixB, wordValue_eq_unsigned]

private theorem wordSum_maskWords (s : Scalar q ellP) :
    wordSum (assignment fits matrix site (globalMessage x rawB))
      (maskWords (W := W) (hS := hS) (n := n) s) =
        maskValue (ellP := ellP) (W := W) (readMaskWord fits matrix site s) := by
  unfold wordSum maskWords maskValue
  simp only [List.map_map, Function.comp_def]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro u _
  have he : (wordCircuit (fun k : Fin (openedWidth ellP W hS) =>
        if hk : k.val < maskWidth ellP W then
          formulaInput (.inr (.inr (u, maskType s ⟨k.val, hk⟩)))
        else Formula.const false)).eval Boolean.interpretation
          (assignment fits matrix site (globalMessage x rawB)) =
      BitString.zeroExtend (readMaskWord fits matrix site s u) := by
    funext k
    rw [eval_wordCircuit]
    dsimp only [BitString.zeroExtend]
    split
    · exact eval_maskInput fits matrix site (globalMessage x rawB) s u _
    · exact Formula.eval_const _ _
  rw [he, unsigned, BitString.val_equivFin_zeroExtend_of_ge (Nat.le_add_right (maskWidth ellP W) _)]

private theorem unsigned_single {n w : ℕ} (X : def_bits n) (low : Formula Boolean.signature n)
    (hw : 1 ≤ w) :
    unsigned ((wordCircuit fun i : Fin w => if i.val = 0 then low else Formula.const false).eval
      Boolean.interpretation X) = (low.eval Boolean.interpretation X).toNat := by
  let b := low.eval Boolean.interpretation X
  have hb : (wordCircuit fun i : Fin w => if i.val = 0 then low else Formula.const false).eval
      Boolean.interpretation X = BitString.zeroExtend (fun _ : Fin 1 => b) := by
    rw [eval_wordCircuit]
    funext i
    by_cases hi : i.val = 0
    · simp [BitString.zeroExtend, hi, b]
    · simp [BitString.zeroExtend, hi, show ¬i.val < 1 by omega]
  rw [hb, unsigned, BitString.val_equivFin_zeroExtend_of_ge hw, BitString.val_equivFin_eq_sum]
  simp [b]

private theorem scalarTerms_value {o : ℕ} (layout : Layout q n o) (s : Scalar q ellP) :
    let X := assignment fits matrix site (globalMessage x rawB)
    let terms := scalarTerms (W := W) (hS := hS) (scalarDescription layout site s)
    (terms.1.eval Boolean.interpretation X).toNat + wordSum X terms.2 =
      transcriptExponent layout matrix ((Nat.le_add_right _ _).trans fits) x rawB site s := by
  generalize hb : scalarBand s = band
  simp only [transcriptExponent, scalarExponent, scalarDescription, hb]
  cases band with
  | source k =>
    cases hc : layout.cell ⟨scalarTrack s, site⟩ <;> simp [scalarExponentAt, hc, scalarTerms, sourceValue,
      wordSum, eval_selectedLabelBit, eval_formulaInput, globalMessage, Fin.append_left]
  | mask =>
    cases h : isOutput layout ⟨scalarTrack s, site⟩ <;>
      simp [scalarExponentAt, h, scalarTerms, wordSum, eval_wireBitFormula, applyOffset, wireMask]
  | gate row k =>
    cases hc : layout.cell ⟨scalarTrack s, site⟩ with
    | zero => simp [scalarExponentAt, hc, scalarTerms, wordSum]
    | const b => simp [scalarExponentAt, hc, scalarTerms, wordSum]
    | input j => simp [scalarExponentAt, hc, scalarTerms, wordSum]
    | gate gate =>
      by_cases h : row.val < 2 ^ gate.arity
      · let colours := colourWord gate.arity row.val
        let desc : RowDescription q ellP :=
          ⟨gate.arity, gate.arity_le, (fun j =>
            let edge := gate.input j
            ⟨predecessorOffset site edge.position.site, edge.position.track, colours j,
              padColumn edge.useIndex (otherColourCode colours j) k⟩), gate.table⟩
        have address (j : Fin gate.arity) :
            (⟨(desc.input j).track, applyOffset (desc.input j).offset site⟩ : Position q) =
              (gate.input j).position := by
          change (⟨(gate.input j).position.track,
            applyOffset (predecessorOffset site (gate.input j).position.site) site⟩ : Position q) =
              (gate.input j).position
          rw [predecessorOffset_gateInput gate j]
        simp only [scalarExponentAt, hc, h, ite_true]
        change (((selectedLabelBit (scalarTrack s) (tableFormula desc) k).eval Boolean.interpretation
          (assignment fits matrix site (globalMessage x rawB))).toNat +
          wordSum (assignment fits matrix site (globalMessage x rawB)) (padWords desc)) =
            gateRowExponent (wireCoins matrix ((Nat.le_add_right _ _).trans fits)) (matrixB rawB)
              gate colours k
        simp only [eval_selectedLabelBit, eval_tableFormula, eval_semanticBit, wordSum_padWords, address]
        rfl
      · simp [scalarExponentAt, hc, h, scalarTerms, wordSum]

private theorem mod_sum_map {α : Type} (f : α → ℕ) (l : List α) (m : ℕ) :
    ((l.map fun a => f a % m).sum) % m = (l.map f).sum % m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      _ = (f a % m + (l.map fun a => f a % m).sum % m) % m := by
        rw [Nat.add_mod (f a % m), Nat.mod_mod]
      _ = _ := by rw [ih, ← Nat.add_mod]

/-- Evaluation of the sum circuit produces the low bits of the masked transcript exponent. -/
theorem eval_maskedCircuit {o : ℕ} (layout : Layout q n o) (s : Scalar q ellP) :
    (maskedCircuit (W := W) (hS := hS) s (scalarDescription layout site s)).eval Boolean.interpretation
      (assignment fits matrix site (globalMessage x rawB)) =
      maskedBits (ellP := ellP) (W := W)
        (transcriptExponent layout matrix ((Nat.le_add_right _ _).trans fits) x rawB site s)
        (readMaskWord fits matrix site s) := by
  let X := assignment fits matrix site (globalMessage x rawB)
  let terms := scalarTerms (W := W) (hS := hS) (scalarDescription layout site s)
  let single := wordCircuit fun i : Fin (openedWidth ellP W hS) =>
    if i.val = 0 then terms.1 else Formula.const false
  let words := single :: terms.2 ++ maskWords (W := W) (hS := hS) (n := n) s
  apply (BitString.equivFin _).injective
  apply Fin.ext
  change unsigned ((Boolean.sumPairs _ _ (words.map Boolean.pairWithZero)).eval Boolean.interpretation X) =
    unsigned (maskedBits _ _)
  rw [unsigned, Boolean.val_eval_sumPairs]
  simp only [List.map_map, Function.comp_def, Boolean.pairVal_eval_pairWithZero]
  rw [mod_sum_map]
  change wordSum X words % _ = _
  have hw : 1 ≤ openedWidth ellP W hS := by
    change 1 ≤ 2 * ellP + 2 * W ^ 4 + 8 + Nat.clog 2 (hS + 1)
    omega
  have hsingle : unsigned (single.eval Boolean.interpretation X) =
      (terms.1.eval Boolean.interpretation X).toNat := unsigned_single X _ hw
  change (unsigned (single.eval Boolean.interpretation X) +
    wordSum X (terms.2 ++ maskWords s)) % _ = _
  rw [hsingle, wordSum_append, ← Nat.add_assoc, scalarTerms_value fits matrix site x rawB layout s,
    wordSum_maskWords fits matrix site x rawB s]
  symm
  let value := maskedValue (ellP := ellP) (W := W)
    (transcriptExponent layout matrix ((Nat.le_add_right _ _).trans fits) x rawB site s)
    (readMaskWord fits matrix site s)
  change unsigned (pairingNatWord (openedWidth ellP W hS) value) =
    value % 2 ^ openedWidth ellP W hS
  simpa only [Nat.pow_zero, Nat.div_one] using
    (BitString.val_equivFin_eq_div_mod_of_testBit (s := 0) (N := value)
      (z := pairingNatWord (openedWidth ellP W hS) value) (fun _ => by simp [pairingNatWord]))

/-- Every cell formula bit opens the masked exponent of the matching transcript coordinate. -/
theorem cellFormula_eval {o : ℕ} (layout : Layout q n o) (s : Scalar q ellP)
    (k : Fin (openedWidth ellP W hS)) :
    (cellFormula s (scalarDescription layout site s) k).eval
      (fieldAssignment fits matrix site (globalMessage x rawB)) =
      if maskedBits (ellP := ellP) (W := W)
        (transcriptExponent layout matrix ((Nat.le_add_right _ _).trans fits) x rawB site s)
        (readMaskWord fits matrix site s) k then 1 else 0 := by
  unfold cellFormula fieldAssignment
  rw [eval_toAndNot, Circuit.eval_toFormula, eval_maskedCircuit]

end Obfuscation.OpenPower

end
