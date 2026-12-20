module

public import Obfuscation.Lib.OpenPower.FormulaPrinterIndices
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Data.List.OfFn

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Boolean.CodeComposition`
(`computableInPolyTime_appendCodes`), the MultiTape binary arithmetic and list laws
(`binary_lt'`, `binary_div'`, `binary_mod'`, `binary_sub'`, `range`, `mapWith`,
`flatMapWith`, `ite_decide`), and `Mathlib.Data.List.OfFn` (`List.map_ofFn`).

This file checks the exact leaf circuit codes used by `lem:formula` and their
uniform generation from encoded request records.
-/

@[expose] public section

namespace Obfuscation.OpenPower.FormulaPrinter

open Cslib.Circuits Cslib.Circuits.Boolean ExpGarbling Routing
open Turing.MultiTapeTM ComputableInPolyTime

def selectedWordCode (p : Request) (offset track : ℕ) (select : Code) (component bit : ℕ) : Code :=
  let n := numArity p
  let ellP := dimension p 1
  let wire := fun b => inputCode (wireIndex p offset track (labelIndex ellP b component bit))
  orCode n (andCode n select (wire 1)) (andCode n (notCode n select) (wire 0))

def selectedLabelCode (p : Request) (track : ℕ) (select : Code) (bit : ℕ) : Code :=
  let ellP := dimension p 1
  if bit < 2 * ellP then selectedWordCode p 0 track select (bit / ellP) (bit % ellP)
  else xorCode (numArity p) select (inputCode (wireIndex p 0 track (4 * ellP)))

def rowOperand (p : Request) (j slot : ℕ) : ℕ := operand p (6 + 4 * j + slot)

def semanticCode (p : Request) (j : ℕ) : Code :=
  let v := inputCode (wireIndex p (rowOperand p j 0) (rowOperand p j 1) (4 * dimension p 1))
  if rowOperand p j 2 = 1 then notCode (numArity p) v else v

def semanticCodes (p : Request) : List Code := (List.range (rowCount p)).map (semanticCode p)

def scalarWordCode (p : Request) (low : Code) : Code :=
  Boolean.appendCodes (numArity p) ((List.range (wordWidth p)).map fun k =>
    if k = 0 then low else constantCode (numArity p) false)

def padBitCode (p : Request) (j component shift bit : ℕ) : Code :=
  let ellP := dimension p 1
  if shift ≤ bit ∧ bit - shift < ellP then
    andCode (numArity p)
      (selectedWordCode p (rowOperand p j 0) (rowOperand p j 1) (semanticCode p j) component shift)
      (inputCode (bIndex p component (rowOperand p j 3) (bit - shift)))
  else constantCode (numArity p) false

def padWordCode (p : Request) (j component shift : ℕ) : Code :=
  Boolean.appendCodes (numArity p) ((List.range (wordWidth p)).map (padBitCode p j component shift))

def padProductCodes (p : Request) (j component : ℕ) : List Code :=
  (List.range (dimension p 1)).map (padWordCode p j component)

def padRowCodes (p : Request) (j : ℕ) : List Code :=
  (List.range 2).flatMap (padProductCodes p j)

def padCodes (p : Request) : List Code := (List.range (rowCount p)).flatMap (padRowCodes p)

def maskBitCode (p : Request) (share bit : ℕ) : Code :=
  if bit < maskWidth (dimension p 1) (dimension p 2) then
    inputCode (maskIndex p share (operand p 0) bit)
  else constantCode (numArity p) false

def maskWordCode (p : Request) (share : ℕ) : Code :=
  Boolean.appendCodes (numArity p) ((List.range (wordWidth p)).map (maskBitCode p share))

def maskCodes (p : Request) : List Code :=
  (List.range (dimension p 3)).map (maskWordCode p)

private theorem map_range_congr {α : Type} {n : ℕ} (f : ℕ → α) (g : Fin n → α)
    (h : ∀ i : Fin n, f i.val = g i) : (List.range n).map f = (List.finRange n).map g := by
  rw [range_eq_finRange, List.map_map]
  exact List.map_congr_left fun i _ => h i

private theorem flatMap_range_congr {α : Type} {n : ℕ} (f : ℕ → List α) (g : Fin n → List α)
    (h : ∀ i : Fin n, f i.val = g i) : (List.range n).flatMap f = (List.finRange n).flatMap g := by
  rw [range_eq_finRange, List.flatMap_map]
  exact List.flatMap_congr fun i _ => h i

theorem selectedWordCode_eq {q ellP W hS n : ℕ} (ops : List ℕ)
    (offset : Offset q) (track : Track q) (select : LocalFormula q ellP W hS n)
    (component : Fin 2) (bit : Fin ellP) :
    selectedWordCode (dimensionRecord q ellP W hS n, ops) (offsetCode offset).val track.number.val
        select.toCircuit.code component.val bit.val =
      (selectedWordBit offset track select component bit).toCircuit.code := by
  have h (b : Bool) := wireIndex_eq (W := W) (hS := hS) (n := n) ops offset track
    (labelCoinIndex b component bit)
  unfold selectedWordCode selectedWordBit
  change orCode (FormulaArity q ellP W hS n)
    (andCode (FormulaArity q ellP W hS n) select.toCircuit.code
      (inputCode (wireIndex _ _ _ (labelIndex ellP true.toNat component.val bit.val))))
    (andCode (FormulaArity q ellP W hS n) (notCode (FormulaArity q ellP W hS n) select.toCircuit.code)
      (inputCode (wireIndex _ _ _ (labelIndex ellP false.toNat component.val bit.val)))) = _
  rw [labelIndex_eq, labelIndex_eq, h, h, notCode_eq, andCode_eq, andCode_eq, orCode_eq]

theorem selectedLabelCode_eq {q ellP W hS n : ℕ} (ops : List ℕ)
    (track : Track q) (select : LocalFormula q ellP W hS n) (bit : Fin (ellM ellP)) :
    selectedLabelCode (dimensionRecord q ellP W hS n, ops) track.number.val select.toCircuit.code bit.val =
      (selectedLabelBit track select bit).toCircuit.code := by
  induction bit using Fin.addCases with
  | left k =>
    change (if k.val < 2 * ellP then selectedWordCode _ 0 track.number.val select.toCircuit.code
      (k.val / ellP) (k.val % ellP) else xorCode _ _ _) = _
    rw [ite_eq_left k.isLt]
    rw [selectedLabelBit, Fin.addCases_left]
    exact selectedWordCode_eq ops none track select k.divNat k.modNat
  | right k =>
    change (if 2 * ellP + k.val < 2 * ellP then selectedWordCode _ _ _ _ _ _ else
      xorCode (FormulaArity q ellP W hS n) select.toCircuit.code
        (inputCode (wireIndex (dimensionRecord q ellP W hS n, ops) 0 track.number.val (4 * ellP)))) = _
    rw [ite_eq_right (by omega), selectedLabelBit, Fin.addCases_right]
    change xorCode _ _ (inputCode (wireIndex _ (offsetCode (none : Offset q)).val _
      (maskCoinIndex ellP).val)) = _
    rw [wireIndex_eq, xorCode_eq]

private theorem semanticCode_eq {q ellP W hS n : ℕ} (row : RowDescription q ellP)
    (track : Track q) (k : Fin (ellM ellP)) (s output : ℕ) (j : Fin row.arity) :
    semanticCode (gateRequest (n := n) W hS s output row track k) j.val =
      (semanticBit (W := W) (hS := hS) (n := n) (row.input j)).toCircuit.code := by
  let p := gateRequest (n := n) W hS s output row track k
  have hn : numArity p = FormulaArity q ellP W hS n := rfl
  have hoff : rowOperand p j.val 0 = (offsetCode (row.input j).offset).val :=
    rowOperand_eq row track k s output j 0
  have ht : rowOperand p j.val 1 = (row.input j).track.number.val :=
    rowOperand_eq row track k s output j 1
  have hb : rowOperand p j.val 2 = (row.input j).colour.toNat :=
    rowOperand_eq row track k s output j 2
  unfold semanticCode semanticBit
  change (if rowOperand p j.val 2 = 1 then notCode (numArity p)
    (inputCode (wireIndex p (rowOperand p j.val 0) (rowOperand p j.val 1) (maskCoinIndex ellP).val))
    else inputCode (wireIndex p (rowOperand p j.val 0) (rowOperand p j.val 1) (maskCoinIndex ellP).val)) = _
  rw [hoff, ht, hb, hn, wireIndex_eq]
  cases (row.input j).colour <;> simp [notCode_eq]

theorem semanticCodes_eq {q ellP W hS n : ℕ} (row : RowDescription q ellP)
    (track : Track q) (k : Fin (ellM ellP)) (s output : ℕ) :
    semanticCodes (gateRequest (n := n) W hS s output row track k) =
      (List.finRange row.arity).map fun j =>
        (semanticBit (W := W) (hS := hS) (n := n) (row.input j)).toCircuit.code := by
  rw [semanticCodes, rowCount_eq]
  exact map_range_congr _ _ (semanticCode_eq row track k s output)

theorem scalarWordCode_eq {q ellP W hS n : ℕ} (ops : List ℕ) (low : LocalFormula q ellP W hS n) :
    scalarWordCode (dimensionRecord q ellP W hS n, ops) low.toCircuit.code =
      (wordCircuit fun i : Fin (openedWidth ellP W hS) => if i.val = 0 then low else Formula.const false).code := by
  rw [← wordCode_eq]
  refine congrArg (Boolean.appendCodes (FormulaArity q ellP W hS n)) (map_range_congr _ _ fun i => ?_)
  split
  · rfl
  · exact constantCode_eq false

private theorem padWordCode_eq {q ellP W hS n : ℕ} (row : RowDescription q ellP)
    (track : Track q) (k : Fin (ellM ellP)) (s output : ℕ) (j : Fin row.arity)
    (component : Fin 2) (shift : Fin ellP) :
    padWordCode (gateRequest (n := n) W hS s output row track k) j.val component.val shift.val =
      (wordCircuit fun i : Fin (openedWidth ellP W hS) =>
        if h : shift.val ≤ i.val ∧ i.val - shift.val < ellP then
          (selectedWordBit (row.input j).offset (row.input j).track
            (semanticBit (W := W) (hS := hS) (n := n) (row.input j)) component shift).and
            (formulaInput (.inl (Fin.natAdd n (rawBBitIndex component (row.input j).column ⟨i.val - shift.val, h.2⟩))))
        else Formula.const false).code := by
  let p := gateRequest (n := n) W hS s output row track k
  unfold padWordCode
  rw [← wordCode_eq]
  refine congrArg (Boolean.appendCodes (FormulaArity q ellP W hS n))
    (map_range_congr _ _ fun i => ?_)
  have hoff : rowOperand p j.val 0 = (offsetCode (row.input j).offset).val :=
    rowOperand_eq row track k s output j 0
  have ht : rowOperand p j.val 1 = (row.input j).track.number.val :=
    rowOperand_eq row track k s output j 1
  have hc : rowOperand p j.val 3 = (row.input j).column.val :=
    rowOperand_eq row track k s output j 3
  change (if shift.val ≤ i.val ∧ i.val - shift.val < ellP then
    andCode (FormulaArity q ellP W hS n)
      (selectedWordCode p (rowOperand p j.val 0) (rowOperand p j.val 1)
        (semanticCode p j.val) component.val shift.val)
      (inputCode (bIndex p component.val (rowOperand p j.val 3) (i.val - shift.val)))
    else constantCode (FormulaArity q ellP W hS n) false) = _
  split_ifs with h
  · rw [hoff, ht, hc, show semanticCode p j.val = _ from semanticCode_eq row track k s output j,
      selectedWordCode_eq,
      show inputCode (bIndex p component.val (row.input j).column.val (i.val - shift.val)) = _
        from bIndex_eq (q := q) (ellP := ellP) (W := W) (hS := hS) (n := n) _ component
          (row.input j).column ⟨i.val - shift.val, h.2⟩,
      andCode_eq]
  · exact constantCode_eq false

theorem padCodes_eq {q ellP W hS n : ℕ} (row : RowDescription q ellP)
    (track : Track q) (k : Fin (ellM ellP)) (s output : ℕ) :
    padCodes (gateRequest (n := n) W hS s output row track k) =
      (padWords (W := W) (hS := hS) (n := n) row).map Circuit.code := by
  rw [padCodes, rowCount_eq]
  simp only [padWords, List.map_flatMap]
  refine flatMap_range_congr _ _ fun j => ?_
  rw [padRowCodes]
  refine flatMap_range_congr _ _ fun component => ?_
  simp only [padProductCodes, productWords, List.map_map]
  exact map_range_congr _ _ (padWordCode_eq row track k s output j component)

theorem maskCodes_eq {q ellP W hS n : ℕ} (s : Scalar q ellP) (ops : List ℕ) :
    maskCodes (dimensionRecord q ellP W hS n, s.val :: ops) =
      (maskWords (W := W) (hS := hS) (n := n) s).map Circuit.code := by
  simp only [maskWords, maskCodes, List.map_map]
  refine map_range_congr (n := hS) _ _ fun share => ?_
  rw [maskWordCode]
  simp only [Function.comp_apply]
  rw [← wordCode_eq]
  refine congrArg (Boolean.appendCodes (FormulaArity q ellP W hS n))
    (map_range_congr _ _ fun bit => ?_)
  change (if bit.val < maskWidth ellP W then
    inputCode (maskIndex (dimensionRecord q ellP W hS n, s.val :: ops) share.val s.val bit.val)
    else constantCode (FormulaArity q ellP W hS n) false) = _
  split_ifs with h
  · exact maskIndex_eq (s.val :: ops) share s ⟨bit.val, h⟩
  · exact constantCode_eq false

private theorem numArityBinary_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    (hp : ComputableInPolyTime p enc encRequest) :
    ComputableInPolyTime (fun a => numArity (p a)) enc encNat :=
  unary_to_binary.comp (numArity_polyTime.comp hp)

theorem selectedWordCode_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {offset track component bit : α → ℕ} {select : α → Code}
    (hp : ComputableInPolyTime p enc encRequest) (hoff : ComputableInPolyTime offset enc encNat)
    (ht : ComputableInPolyTime track enc encNat) (hs : ComputableInPolyTime select enc encCode)
    (hi : ComputableInPolyTime component enc encNat) (hk : ComputableInPolyTime bit enc encNat) :
    ComputableInPolyTime (fun a => selectedWordCode (p a) (offset a) (track a) (select a)
      (component a) (bit a)) enc encCode := by
  let hn := numArityBinary_polyTime hp
  let he := dimensionBinary_polyTime hp 1
  let hw := fun b => inputCode_polyTime (wireIndex_polyTime hp hoff ht
    (labelIndex_polyTime he (const b) hi hk))
  exact orCode_polyTime hn (andCode_polyTime hn hs (hw 1))
    (andCode_polyTime hn (notCode_polyTime hn hs) (hw 0))

theorem selectedLabelCode_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {track bit : α → ℕ} {select : α → Code} (hp : ComputableInPolyTime p enc encRequest)
    (ht : ComputableInPolyTime track enc encNat) (hs : ComputableInPolyTime select enc encCode)
    (hk : ComputableInPolyTime bit enc encNat) :
    ComputableInPolyTime (fun a => selectedLabelCode (p a) (track a) (select a) (bit a)) enc encCode := by
  let hn := numArityBinary_polyTime hp
  let he := dimensionBinary_polyTime hp 1
  exact ite_decide (binary_lt' hk (binary_mul' (const 2) he))
    (selectedWordCode_polyTime hp (const 0) ht hs (binary_div' hk he) (binary_mod' hk he))
    (xorCode_polyTime hn hs (inputCode_polyTime (wireIndex_polyTime hp (const 0) ht
      (binary_mul' (const 4) he))))

private theorem rowOperand_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {j : α → ℕ} (hp : ComputableInPolyTime p enc encRequest)
    (hj : ComputableInPolyTime j enc encNat) (slot : ℕ) :
    ComputableInPolyTime (fun a => rowOperand (p a) (j a) slot) enc encNat :=
  operandAt_polyTime hp (binary_add' (binary_add' (const 6) (binary_mul' (const 4) hj)) (const slot))

private theorem semanticCode_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {j : α → ℕ} (hp : ComputableInPolyTime p enc encRequest)
    (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun a => semanticCode (p a) (j a)) enc encCode := by
  let hd := rowOperand_polyTime hp hj
  let hv := inputCode_polyTime (wireIndex_polyTime hp (hd 0) (hd 1)
    (binary_mul' (const 4) (dimensionBinary_polyTime hp 1)))
  exact ite_decide ((hd 2).beq (const 1)) (notCode_polyTime (numArityBinary_polyTime hp) hv) hv

theorem semanticCodes_polyTime : ComputableInPolyTime semanticCodes encRequest (encList encCode) :=
  mapWith (semanticCode_polyTime (fst encRequest encUnary)
    (unary_to_binary.comp (snd encRequest encUnary))) id' (range.comp rowCount_polyTime)

theorem scalarWordCode_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request} {low : α → Code}
    (hp : ComputableInPolyTime p enc encRequest) (hl : ComputableInPolyTime low enc encCode) :
    ComputableInPolyTime (fun a => scalarWordCode (p a) (low a)) enc encCode := by
  let hn := numArityBinary_polyTime hp
  let harg := fst enc encUnary
  let hk := unary_to_binary.comp (snd enc encUnary)
  exact computableInPolyTime_appendCodes hn
    (mapWith (ite_decide (hk.beq (const 0)) (hl.comp harg)
      (constantCode_polyTime (hn.comp harg) false)) id' (range.comp (wordWidth_polyTime.comp hp)))

private theorem padBitCode_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {j component shift bit : α → ℕ} (hp : ComputableInPolyTime p enc encRequest)
    (hj : ComputableInPolyTime j enc encNat) (hi : ComputableInPolyTime component enc encNat)
    (hs : ComputableInPolyTime shift enc encNat) (hk : ComputableInPolyTime bit enc encNat) :
    ComputableInPolyTime (fun a => padBitCode (p a) (j a) (component a) (shift a) (bit a))
      enc encCode := by
  let hn := numArityBinary_polyTime hp
  let he := dimensionBinary_polyTime hp 1
  let hd := rowOperand_polyTime hp hj
  let hdelta := binary_sub' hk hs
  have hle : ComputableInPolyTime (fun a => decide (shift a ≤ bit a)) enc encBool := by
    refine (bool_not.comp (binary_lt' hk hs)).of_enc_eq fun a => ?_
    by_cases h : shift a ≤ bit a
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  exact ite_decide (decide_and hle (binary_lt' hdelta he))
    (andCode_polyTime hn (selectedWordCode_polyTime hp (hd 0) (hd 1) (semanticCode_polyTime hp hj) hi hs)
      (inputCode_polyTime (bIndex_polyTime hp hi (hd 3) hdelta)))
    (constantCode_polyTime hn false)

private theorem padWordCode_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {j component shift : α → ℕ} (hp : ComputableInPolyTime p enc encRequest)
    (hj : ComputableInPolyTime j enc encNat) (hi : ComputableInPolyTime component enc encNat)
    (hs : ComputableInPolyTime shift enc encNat) :
    ComputableInPolyTime (fun a => padWordCode (p a) (j a) (component a) (shift a)) enc encCode := by
  let harg := fst enc encUnary
  let hidx := unary_to_binary.comp (snd enc encUnary)
  let hword := range.comp (wordWidth_polyTime.comp hp)
  exact computableInPolyTime_appendCodes (numArityBinary_polyTime hp)
    (mapWith (padBitCode_polyTime (hp.comp harg) (hj.comp harg) (hi.comp harg) (hs.comp harg) hidx) id' hword)

private theorem padProductCodes_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {j component : α → ℕ} (hp : ComputableInPolyTime p enc encRequest)
    (hj : ComputableInPolyTime j enc encNat) (hi : ComputableInPolyTime component enc encNat) :
    ComputableInPolyTime (fun a => padProductCodes (p a) (j a) (component a)) enc (encList encCode) := by
  let harg := fst enc encUnary
  let hidx := unary_to_binary.comp (snd enc encUnary)
  let hwidth := range.comp ((dimension_polyTime 1).comp hp)
  exact mapWith (padWordCode_polyTime (hp.comp harg) (hj.comp harg) (hi.comp harg) hidx) id' hwidth

private theorem padRowCodes_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {j : α → ℕ} (hp : ComputableInPolyTime p enc encRequest) (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun a => padRowCodes (p a) (j a)) enc (encList encCode) := by
  let harg := fst enc encUnary
  let hidx := unary_to_binary.comp (snd enc encUnary)
  exact flatMapWith (padProductCodes_polyTime (hp.comp harg) (hj.comp harg) hidx) id' (const (List.range 2))

theorem padCodes_polyTime : ComputableInPolyTime padCodes encRequest (encList encCode) :=
  flatMapWith (padRowCodes_polyTime (fst encRequest encUnary)
    (unary_to_binary.comp (snd encRequest encUnary))) id' (range.comp rowCount_polyTime)

private theorem maskBitCode_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {share bit : α → ℕ} (hp : ComputableInPolyTime p enc encRequest)
    (hu : ComputableInPolyTime share enc encNat) (hk : ComputableInPolyTime bit enc encNat) :
    ComputableInPolyTime (fun a => maskBitCode (p a) (share a) (bit a)) enc encCode := by
  let he := dimensionBinary_polyTime hp 1
  let hW := dimensionBinary_polyTime hp 2
  let hw := binary_add' (binary_add' (binary_mul' (const 2) he)
    (binary_mul' (const 2) (binary_pow' hW (const 4)))) (const 8)
  exact ite_decide (binary_lt' hk hw)
    (inputCode_polyTime (maskIndex_polyTime hp hu ((operand_polyTime 0).comp hp) hk))
    (constantCode_polyTime (numArityBinary_polyTime hp) false)

private theorem maskWordCode_polyTime {α : Type} {enc : α ↪ List Bool} {p : α → Request}
    {share : α → ℕ} (hp : ComputableInPolyTime p enc encRequest)
    (hu : ComputableInPolyTime share enc encNat) :
    ComputableInPolyTime (fun a => maskWordCode (p a) (share a)) enc encCode := by
  let harg := fst enc encUnary
  let hidx := unary_to_binary.comp (snd enc encUnary)
  exact computableInPolyTime_appendCodes (numArityBinary_polyTime hp)
    (mapWith (maskBitCode_polyTime (hp.comp harg) (hu.comp harg) hidx) id'
      (range.comp (wordWidth_polyTime.comp hp)))

theorem maskCodes_polyTime : ComputableInPolyTime maskCodes encRequest (encList encCode) :=
  mapWith (maskWordCode_polyTime (fst encRequest encUnary) (unary_to_binary.comp (snd encRequest encUnary)))
    id' (range.comp (dimension_polyTime 3))

end Obfuscation.OpenPower.FormulaPrinter

end
