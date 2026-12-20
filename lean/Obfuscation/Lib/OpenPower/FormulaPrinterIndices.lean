module

public import Obfuscation.Lib.OpenPower.FormulaPrinterCode
public import Obfuscation.Lib.OpenPower.FormulaPrinterRequest
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
Outside Lean: `Mathlib.Logic.Equiv.Fin.Basic` (`finProdFinEquiv`, `finSumFinEquiv`,
`finSuccEquiv`), `Mathlib.Data.List.GetD` (`List.getD_append`, `List.getD_append_right`),
and the MultiTape binary arithmetic and lookup laws (`binary_add'`, `binary_mul'`,
`unary_to_binary`, `listGetD_binary`).

This file checks the exact flat input ordinals and framed row operands used
by the `lem:formula` circuit printer.
-/

@[expose] public section

namespace Obfuscation.OpenPower.FormulaPrinter

open Cslib.Circuits Cslib.Circuits.Boolean LocalVariables ExpGarbling Routing
open Turing.MultiTapeTM ComputableInPolyTime

abbrev dimensionRecord (q ellP W hS n : ℕ) : List ℕ := [q, ellP, W, hS, n]

abbrev gateRequest {q ellP n : ℕ} (W hS scalar output : ℕ)
    (row : RowDescription q ellP) (track : Track q) (k : Fin (ellM ellP)) : Request :=
  (dimensionRecord q ellP W hS n, scalar :: output ::
    (ScalarDescription.gate (n := n) row track k).code)

def rowCount (p : Request) : ℕ := min 6 (operand p 5)

theorem rowCount_eq {q ellP W hS n : ℕ} (row : RowDescription q ellP)
    (track : Track q) (k : Fin (ellM ellP)) (s output : ℕ) :
    rowCount (gateRequest (n := n) W hS s output row track k) = row.arity :=
  Nat.min_eq_right row.arity_le

theorem rowCount_polyTime : ComputableInPolyTime rowCount encRequest encUnary :=
  binary_min_unary' (const 6) (operand_polyTime 5)

def wireIndex (p : Request) (offset track coin : ℕ) : ℕ :=
  let q := dimension p 0
  let ellP := dimension p 1
  let global := dimension p 4 + NB ellP
  global + (offset * wireCoinCount q ellP + (track * wireCoinWidth ellP + coin))

def labelIndex (ellP b component bit : ℕ) : ℕ := (b * 2 + component) * ellP + bit

def bIndex (p : Request) (component column bit : ℕ) : ℕ :=
  dimension p 4 + ((component * wB (dimension p 1) + column) * dimension p 1 + bit)

def maskIndex (p : Request) (share scalar bit : ℕ) : ℕ :=
  let q := dimension p 0
  let ellP := dimension p 1
  let W := dimension p 2
  dimension p 4 + NB ellP + (wireVariableCount q ellP +
    (share * maskTypeCount q ellP W + (scalar * maskWidth ellP W + bit)))

private theorem offsetEquiv_eq {q : ℕ} (offset : Offset q) : offsetEquiv q offset = offsetCode offset := by
  cases offset <;> rfl

theorem wireIndex_eq {q ellP W hS n : ℕ} (ops : List ℕ)
    (offset : Offset q) (track : Track q) (coin : Fin (wireCoinWidth ellP)) :
    inputCode (wireIndex (dimensionRecord q ellP W hS n, ops) (offsetCode offset).val
      track.number.val coin.val) = (wireBitFormula (W := W) (hS := hS) (n := n) offset track coin).toCircuit.code := by
  rw [wireBitFormula, formulaInput, ← inputCode_eq]
  congr 1
  simp [wireIndex, dimension, dimensionRecord, variableEquiv, wireVariableEquiv, wireCoinSlot,
    offsetEquiv_eq, finProdFinEquiv, finSumFinEquiv]
  ring

theorem labelIndex_eq {ellP : ℕ} (b : Bool) (component : Fin 2) (bit : Fin ellP) :
    labelIndex ellP b.toNat component.val bit.val = (labelCoinIndex b component bit).val := by
  cases b <;> simp [labelIndex, labelCoinIndex, finProdFinEquiv] <;> ring

theorem bIndex_eq {q ellP W hS n : ℕ} (ops : List ℕ)
    (component : Fin 2) (column : Fin (wB ellP)) (bit : Fin ellP) :
    inputCode (bIndex (dimensionRecord q ellP W hS n, ops) component.val column.val bit.val) =
      (formulaInput (q := q) (ellP := ellP) (W := W) (hS := hS) (n := n)
        (.inl (Fin.natAdd n (rawBBitIndex component column bit)))).toCircuit.code := by
  rw [formulaInput, ← inputCode_eq]
  congr 1
  simp [bIndex, dimension, dimensionRecord, variableEquiv, rawBBitIndex,
    finProdFinEquiv, finSumFinEquiv]
  ring

theorem maskIndex_eq {q ellP W hS n : ℕ} (ops : List ℕ) (share : Fin hS) (s : Scalar q ellP)
    (bit : Fin (maskWidth ellP W)) :
    inputCode (maskIndex (dimensionRecord q ellP W hS n, ops) share.val s.val bit.val) =
      (formulaInput (n := n) (.inr (.inr (share, maskType s bit)))).toCircuit.code := by
  rw [formulaInput, ← inputCode_eq]
  congr 1
  simp [maskIndex, dimension, dimensionRecord, variableEquiv, maskType,
    finProdFinEquiv, finSumFinEquiv]
  ring

theorem globalIndex_eq {q ellP W hS n : ℕ} (i : Fin n) :
    inputCode i.val = (formulaInput (q := q) (ellP := ellP) (W := W) (hS := hS) (n := n)
      (.inl (Fin.castAdd (NB ellP) i))).toCircuit.code := by
  rw [formulaInput, ← inputCode_eq]
  rfl

def rowFields {q ellP : ℕ} (args : RowInput q ellP) : List ℕ :=
  [(offsetCode args.offset).val, args.track.number.val, args.colour.toNat, args.column.val]

private theorem getD_flatMap_four {α : Type} (f : α → List ℕ)
    (hlen : ∀ x, (f x).length = 4) (xs : List α) (j : ℕ) (hj : j < xs.length) (i : Fin 4) :
    (xs.flatMap f).getD (4 * j + i.val) 0 = (f xs[j]).getD i.val 0 := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
      exact List.getD_append _ _ _ _ (by simp [hlen])
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      simp only [List.getElem_cons_succ, List.flatMap_cons]
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen,
        show 4 * (j + 1) + i.val - 4 = 4 * j + i.val by omega]
      exact ih j hj'

theorem rowOperand_eq {q ellP W hS n : ℕ} (row : RowDescription q ellP)
    (track : Track q) (k : Fin (ellM ellP)) (s output : ℕ) (j : Fin row.arity) (i : Fin 4) :
    operand (gateRequest (n := n) W hS s output row track k) (6 + 4 * j.val + i.val) =
      (rowFields (row.input j)).getD i.val 0 := by
  let header := [s, output, 3, track.number.val, k.val, row.arity]
  let records := (List.finRange row.arity).flatMap fun j => rowFields (row.input j)
  let table := (List.finRange (2 ^ row.arity)).map fun i => (row.table (colourWord row.arity i.val)).toNat
  change (header ++ (records ++ table)).getD (6 + 4 * j.val + i.val) 0 = _
  have hrecords : records.length = row.arity * 4 := by
    simp [records, List.length_flatMap, rowFields]
  rw [List.getD_append_right _ _ _ _ (by simp [header]; omega),
    show 6 + 4 * j.val + i.val - header.length = 4 * j.val + i.val by simp [header]; omega,
    List.getD_append _ _ _ _ (by rw [hrecords]; have hj := j.isLt; have hi := i.isLt; omega)]
  simpa [records] using getD_flatMap_four (fun j => rowFields (row.input j))
    (fun _ => rfl) (List.finRange row.arity) j.val (by simp) i

theorem operandAt_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request} {idx : α → ℕ}
    (hp : ComputableInPolyTime p enc encRequest) (hi : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime (fun a => operand (p a) (idx a)) enc encNat :=
  listGetD_binary 0 hp.snd' hi

theorem dimensionBinary_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    (hp : ComputableInPolyTime p enc encRequest) (i : ℕ) :
    ComputableInPolyTime (fun a => dimension (p a) i) enc encNat :=
  unary_to_binary.comp ((dimension_polyTime i).comp hp)

theorem wireIndex_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {offset track coin : α → ℕ} (hp : ComputableInPolyTime p enc encRequest)
    (ho : ComputableInPolyTime offset enc encNat) (ht : ComputableInPolyTime track enc encNat)
    (hc : ComputableInPolyTime coin enc encNat) :
    ComputableInPolyTime (fun a => wireIndex (p a) (offset a) (track a) (coin a)) enc encNat := by
  let hd := dimensionBinary_polyTime hp
  let hq := hd 0
  let he := hd 1
  let hD := binary_add' (const 1) (binary_mul' (const 4) (binary_mul' (const 2) hq))
  let hwire := binary_add' (binary_mul' (const 4) he) (const 1)
  let hB := binary_mul' (binary_mul' (const 2) (binary_mul' (const (6 * 32))
    (binary_add' (binary_mul' (const 2) he) (const 1)))) he
  exact binary_add' (binary_add' (hd 4) hB)
    (binary_add' (binary_mul' ho (binary_mul' hD hwire)) (binary_add' (binary_mul' ht hwire) hc))

theorem labelIndex_polyTime {α : Type} {enc : α ↪ List Bool} {ellP b component bit : α → ℕ}
    (he : ComputableInPolyTime ellP enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hc : ComputableInPolyTime component enc encNat) (hk : ComputableInPolyTime bit enc encNat) :
    ComputableInPolyTime (fun a => labelIndex (ellP a) (b a) (component a) (bit a)) enc encNat :=
  binary_add' (binary_mul' (binary_add' (binary_mul' hb (const 2)) hc) he) hk

theorem bIndex_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {component column bit : α → ℕ} (hp : ComputableInPolyTime p enc encRequest)
    (hi : ComputableInPolyTime component enc encNat) (hj : ComputableInPolyTime column enc encNat)
    (hk : ComputableInPolyTime bit enc encNat) :
    ComputableInPolyTime (fun a => bIndex (p a) (component a) (column a) (bit a)) enc encNat := by
  let he := dimensionBinary_polyTime hp 1
  let hW := binary_mul' (const (6 * 32)) (binary_add' (binary_mul' (const 2) he) (const 1))
  exact binary_add' (dimensionBinary_polyTime hp 4)
    (binary_add' (binary_mul' (binary_add' (binary_mul' hi hW) hj) he) hk)

theorem maskIndex_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {share scalar bit : α → ℕ} (hp : ComputableInPolyTime p enc encRequest)
    (hu : ComputableInPolyTime share enc encNat) (hs : ComputableInPolyTime scalar enc encNat)
    (hk : ComputableInPolyTime bit enc encNat) :
    ComputableInPolyTime (fun a => maskIndex (p a) (share a) (scalar a) (bit a)) enc encNat := by
  let hd := dimensionBinary_polyTime hp
  let he := hd 1
  let hW := hd 2
  let hbM := binary_mul' (const 2) (hd 0)
  let hD := binary_add' (const 1) (binary_mul' (const 4) hbM)
  let hm := binary_add' (binary_mul' (const 2) he) (const 1)
  let hNB := binary_mul' (binary_mul' (const 2) (binary_mul' (const (6 * 32)) hm)) he
  let hAM := binary_mul' hD (binary_add' (binary_mul' (const 65) hm) (const 1))
  let hMW := binary_add' (binary_add' (binary_mul' (const 2) he)
    (binary_mul' (const 2) (binary_pow' hW (const 4)))) (const 8)
  let hwire := binary_mul' (binary_add' (const 1) hbM)
    (binary_mul' hD (binary_add' (binary_mul' (const 4) he) (const 1)))
  exact binary_add' (binary_add' (hd 4) hNB)
    (binary_add' hwire (binary_add' (binary_mul' hu (binary_mul' hAM hMW))
      (binary_add' (binary_mul' hs hMW) hk)))

end Obfuscation.OpenPower.FormulaPrinter

end
