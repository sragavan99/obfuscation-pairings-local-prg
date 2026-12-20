module

public import Obfuscation.Lib.OpenPower.FormulaPrinterIndices
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.OfFn

/-!
Polynomial-time generation of the exact truth-table circuit code in `lem_formula`.
Outside Lean: `CslibFrontier.Computability.Circuit.Formula` (`Formula.bind`,
`Formula.gate_bind`, `Formula.balanced`),
`CslibFrontier.Foundations.Data.List.BalancedFold` (`List.balancedFold_hom`),
and the MultiTape polynomial-time list and arithmetic laws (`mapWith`, `filterWith`,
`range`, `listGetD_binary`, `binary_min_unary'`, `binary_two_pow`,
`binary_shiftRight'`, `binary_and'`).
-/

public section

namespace Obfuscation.OpenPower.FormulaPrinter

open Cslib.Circuits Cslib.Circuits.Boolean ExpGarbling Routing
open Turing.MultiTapeTM ComputableInPolyTime

private def enabledRow (p : Request) (j : ℕ) : Bool :=
  operand p (6 + 4 * rowCount p + j) == 1

private def enabledRows (p : Request) : List ℕ :=
  (List.range (min 64 (2 ^ rowCount p))).filter (enabledRow p)

private def literalCode (p : Request) (args : List Code) (row i : ℕ) : Code :=
  let c := args.getD i (constantCode (numArity p) false)
  if row.testBit i then c else notCode (numArity p) c

private def mintermCode (p : Request) (args : List Code) (row : ℕ) : Code :=
  balancedFormulaCode (numArity p) true
    ((List.range (rowCount p)).map (literalCode p args row))

/-- Print the balanced disjunction in the request's truth-table order. -/
def tableCode (p : Request) (args : List Code) : Code :=
  balancedFormulaCode (numArity p) false ((enabledRows p).map (mintermCode p args))

private theorem enabledRow_polyTime :
    ComputableInPolyTime (fun a : Request × ℕ => enabledRow a.1 a.2)
      (encProd encRequest encUnary) encBool := by
  have hp := fst encRequest encUnary
  have hj := unary_to_binary.comp (snd encRequest encUnary)
  have hr := unary_to_binary.comp (rowCount_polyTime.comp hp)
  have hi := binary_add' (binary_add' (const 6) (binary_mul' (const 4) hr)) hj
  exact (listGetD_binary (encA := encNat) 0 hp.snd' hi).beq (const 1)

private theorem enabledRows_polyTime :
    ComputableInPolyTime enabledRows encRequest (encList encUnary) :=
  filterWith enabledRow_polyTime id'
    (range.comp (binary_min_unary' (const 64) (binary_two_pow.comp rowCount_polyTime)))

private abbrev TableInput := Request × List Code

private abbrev encTableInput : TableInput ↪ List Bool := encProd encRequest (encList encCode)

private abbrev TermInput := TableInput × ℕ

private abbrev encTermInput : TermInput ↪ List Bool := encProd encTableInput encUnary

private theorem literalCode_polyTime :
    ComputableInPolyTime (fun a : TermInput × ℕ => literalCode a.1.1.1 a.1.1.2 a.1.2 a.2)
      (encProd encTermInput encUnary) encCode := by
  have hs := fst encTermInput encUnary
  have hp := hs.fst'.fst'
  have hn := unary_to_binary.comp (numArity_polyTime.comp hp)
  have hi := unary_to_binary.comp (snd encTermInput encUnary)
  have hr := unary_to_binary.comp hs.snd'
  have hb := bne (binary_and' (const 1) (binary_shiftRight' hr hi)) (const 0)
  have hbit : ComputableInPolyTime (fun a : TermInput × ℕ => a.1.2.testBit a.2)
      (encProd encTermInput encUnary) encBool := by
    exact hb.of_enc_eq (fun a => by simp [Nat.testBit])
  have hdefault : ComputableInPolyTime (fun a : TermInput × ℕ => constantCode (numArity a.1.1.1) false)
      (encProd encTermInput encUnary) encCode :=
    constantCode_polyTime hn false
  have hget : ComputableInPolyTime
      (fun a : TermInput × ℕ => a.1.1.2.getD a.2 (constantCode (numArity a.1.1.1) false))
      (encProd encTermInput encUnary) encCode :=
    (optionElimWithInput (getElem? (encA := encCode) hs.fst'.snd' (snd _ _)) hdefault
      (snd (encProd encTermInput encUnary) encCode)).of_enc_eq (fun a => by
        simp only [List.getD_eq_getElem?_getD]
        cases a.1.1.2[a.2]? <;> rfl)
  exact ite' hbit hget (notCode_polyTime hn hget)

private theorem mintermCode_polyTime :
    ComputableInPolyTime (fun a : TermInput => mintermCode a.1.1 a.1.2 a.2)
      encTermInput encCode :=
  balancedFormulaCode_polyTime (unary_to_binary.comp (numArity_polyTime.comp (fst _ _).fst')) true
    (mapWith literalCode_polyTime id' (range.comp (rowCount_polyTime.comp (fst _ _).fst')))

/-- Reading the table fields and instantiating the minterms takes polynomial time. -/
theorem tableCode_polyTime :
    ComputableInPolyTime (fun a : Request × List Code => tableCode a.1 a.2)
      (encProd encRequest (encList encCode)) encCode :=
  balancedFormulaCode_polyTime (unary_to_binary.comp (numArity_polyTime.comp (fst _ _))) false
    (mapWith mintermCode_polyTime id' (enabledRows_polyTime.comp (fst _ _)))

private theorem minterm_bind {r n : ℕ} (word : Obfuscation.def_bits r) (f : Fin r → Formula signature n) :
    (Formula.minterm word).bind f =
      Formula.andList ((List.finRange r).map fun j => if word j then f j else (f j).not) := by
  have hmerge (a b : Formula signature r) :
      (Formula.gate₂ Op.and rfl a b).bind f = Formula.gate₂ Op.and rfl (a.bind f) (b.bind f) := by
    change (Formula.gate (σ := signature) Op.and ![a, b]).bind f =
      Formula.gate (σ := signature) Op.and ![a.bind f, b.bind f]
    rw [Formula.gate_bind]
    apply congrArg (fun args : Fin 2 → Formula signature n =>
      Formula.gate (σ := signature) Op.and args)
    funext j
    fin_cases j <;> rfl
  have hbase : (Formula.const (n := r) true).bind f = Formula.const true := by
    simp only [Formula.const, Formula.gate_bind]
    apply congrArg (fun args : Fin 0 → Formula signature n =>
      Formula.gate (σ := signature) (Op.const true) args)
    funext j
    exact j.elim0
  unfold Formula.minterm Formula.andList Formula.balanced
  rw [List.balancedFold_hom (fun a : Formula signature r => a.bind f) hmerge, hbase,
    balancedFold_map, balancedFold_map]
  apply congrArg (fun fn => (List.finRange r).balancedFold (Formula.gate₂ Op.and rfl)
    (Formula.const true) fn)
  funext j
  simp only [Function.comp_def, id_eq, Formula.literal]
  split
  · rfl
  · simp only [Formula.not, Formula.gate_bind]
    apply congrArg (fun args : Fin 1 → Formula signature n =>
      Formula.gate (σ := signature) Op.not args)
    funext i
    fin_cases i
    rfl

private theorem literal_code_eq {n : ℕ} (b : Bool) (f : Formula signature n) :
    (if b then f.toCircuit.code else notCode n f.toCircuit.code) =
      (if b then f else f.not).toCircuit.code := by
  cases b
  · exact notCode_eq f
  · rfl

private theorem enabledRow_gateRequest {q ellP n W hS scalar out : ℕ}
    (row : RowDescription q ellP) (track : Track q) (k : Fin (ellM ellP))
    (j : Fin (2 ^ row.arity)) :
    enabledRow (gateRequest (n := n) W hS scalar out row track k) j.val =
      row.table (colourWord row.arity j.val) := by
  let header := [scalar, out, 3, track.number.val, k.val, row.arity]
  let records := (List.finRange row.arity).flatMap (fun i =>
    let arg := row.input i
    [(offsetCode arg.offset).val, arg.track.number.val, arg.colour.toNat, arg.column.val])
  let entries := (List.finRange (2 ^ row.arity)).map
    (fun i => (row.table (colourWord row.arity i.val)).toNat)
  have hrecords : records.length = 4 * row.arity := by
    simp [records, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
  have hlen : (header ++ records).length = 6 + 4 * row.arity := by
    simp [header, hrecords]
    omega
  unfold enabledRow
  rw [rowCount_eq]
  unfold operand
  change ((header ++ records ++ entries).getD (6 + 4 * row.arity + j.val) 0 == 1) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp only [hlen, Nat.add_sub_cancel_left]
  have hentry : entries[j.val]? = some (row.table (colourWord row.arity j.val)).toNat := by
    simp [entries, List.finRange, List.map_ofFn, j.isLt, Function.comp_def]
  rw [hentry, Option.getD_some]
  cases row.table (colourWord row.arity j.val) <;> rfl

/-- On a gate request the code uses exactly the canonical balanced minterms with their inputs substituted. -/
theorem tableCode_eq {q ellP W hS n : ℕ} (row : RowDescription q ellP) (track : Track q)
    (k : Fin (ellM ellP)) (scalar out : ℕ) :
    tableCode
      ([q, ellP, W, hS, n], scalar :: out :: (ScalarDescription.gate (n := n) row track k).code)
      ((List.finRange row.arity).map fun j =>
        (semanticBit (W := W) (hS := hS) (n := n) (row.input j)).toCircuit.code) =
      (tableFormula (W := W) (hS := hS) (n := n) row).toCircuit.code := by
  let p := gateRequest (n := n) W hS scalar out row track k
  let f := fun j => semanticBit (W := W) (hS := hS) (n := n) (row.input j)
  let args := (List.finRange row.arity).map fun j => (f j).toCircuit.code
  let entries := (List.finRange (2 ^ row.arity)).filter fun i => row.table (colourWord row.arity i.val)
  let term := fun i : Fin (2 ^ row.arity) => (Formula.minterm (colourWord row.arity i.val)).bind f
  change tableCode p args = (Formula.orList (entries.map term)).toCircuit.code
  have harity : rowCount p = row.arity := rowCount_eq row track k scalar out
  have hn : numArity p = FormulaArity q ellP W hS n := rfl
  have hrows : enabledRows p = entries.map Fin.val := by
    unfold enabledRows
    rw [harity, Nat.min_eq_right (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) row.arity_le),
      range_eq_finRange, List.filter_map]
    unfold entries
    congr 1
    apply List.filter_congr
    intro j _
    exact enabledRow_gateRequest row track k j
  have hterm (r : Fin (2 ^ row.arity)) : mintermCode p args r.val = (term r).toCircuit.code := by
    have harg (i : Fin row.arity) : args.getD i.val (constantCode (numArity p) false) =
        (f i).toCircuit.code := by
      simp [args, List.getD_eq_getElem?_getD, List.finRange, List.map_ofFn, i.isLt, Function.comp_def]
    have hchildren :
        ((List.range (rowCount p)).map (literalCode p args r.val)) =
          ((List.finRange row.arity).map (fun i =>
            if colourWord row.arity r.val i then f i else (f i).not)).map
              (fun g => g.toCircuit.code) := by
      rw [harity, range_eq_finRange, List.map_map, List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def, literalCode, harg i, colourWord, pairingNatWord]
      rw [hn]
      exact literal_code_eq _ _
    rw [mintermCode, hchildren, hn, balancedFormulaCode_eq]
    exact congrArg (fun g : Formula signature (FormulaArity q ellP W hS n) => g.toCircuit.code)
      (minterm_bind (colourWord row.arity r.val) f).symm
  rw [tableCode, hn, hrows, List.map_map]
  have hcodes : (entries.map (mintermCode p args ∘ Fin.val)) =
      (entries.map term).map (fun g => g.toCircuit.code) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact hterm i
  rw [hcodes, balancedFormulaCode_eq]
  rfl

end Obfuscation.OpenPower.FormulaPrinter

end
