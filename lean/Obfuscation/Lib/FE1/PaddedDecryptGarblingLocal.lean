module

public import Obfuscation.Lib.FE1.PaddedDecryptGarblingPowers
import Obfuscation.Lib.Routing.Incidence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
Outside Lean: cslib-frontier's `listGetD_binary`, `mapWithInput`,
`mapToBitsWithInput`, `bitsToNat`, and unary and binary arithmetic compositions.
Checks the active label at each garbled source or gate, including the
selection of input colours, public pad columns, and target scalar.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling Routing Routing.NetworkTime Turing.MultiTapeTM ComputableInPolyTime

abbrev DecryptGarblingLocal := DecryptGarblingContext × List (List Bool) × ℕ

abbrev decryptGarblingLocalEncoding : DecryptGarblingLocal ↪ List Bool :=
  encProd decryptGarblingContextEncoding (encProd (encList encBits) encUnary)

abbrev DecryptGarblingWires := List (ℕ × List Bool)

abbrev decryptGarblingWireEncoding : (ℕ × List Bool) ↪ List Bool := encProd encNat encBits

abbrev decryptGarblingWiresEncoding : DecryptGarblingWires ↪ List Bool := encList decryptGarblingWireEncoding

def garblingCell (p : DecryptGarblingLocal) : LayoutCellData :=
  (decryptGarblingLayout p.1).1.getD p.2.2 zeroCellData

private theorem garblingCell_polyTime :
    ComputableInPolyTime garblingCell decryptGarblingLocalEncoding encLayoutCellData := by
  let p := id' (encIn := decryptGarblingLocalEncoding)
  exact listGetDWithInput p.fst'.snd'.snd'.fst'.fst' p.snd'.snd' zeroCellData

private theorem garblingCell_eq {q n o : ℕ} (layout : Layout q n o) (v : Position q) :
    (rawDecryptLayout layout).1.getD v.number.val zeroCellData = (layout.cell v).asLayoutData := by
  have hv : v.number.val < (positions q).length := by
    have len := congrArg List.length (paddedDecrypt_positionNumbers q)
    simp only [List.length_map, List.length_range] at len
    rw [len]
    exact v.number.isLt
  have hget := congrArg (fun l : List ℕ => l[v.number.val]?) (paddedDecrypt_positionNumbers q)
  have value : ((positions q)[v.number.val]'hv).number = v.number := by
    apply Fin.ext
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hv, Option.map_some,
      List.getElem?_range, v.number.isLt, ite_true, Option.some.injEq] using hget
  unfold rawDecryptLayout
  have hfit : v.number.val < ((positions q).map fun w => (layout.cell w).asLayoutData).length := by
    rw [List.length_map]
    exact hv
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfit, Option.getD_some,
    List.getElem_map]
  exact congrArg (fun w => (layout.cell w).asLayoutData) (Position.number_injective value)

def garblingWires (p : DecryptGarblingLocal) : DecryptGarblingWires :=
  let predecessors := numberedPredecessors (decryptGarblingDimensions p.1, p.2.2)
  (garblingCell p).2.2.1.map fun selected =>
    let edge := predecessors.getD selected (0, 0)
    (edge.2, p.2.1.getD edge.1 [])

theorem garblingWires_polyTime :
    ComputableInPolyTime garblingWires decryptGarblingLocalEncoding decryptGarblingWiresEncoding := by
  let p := id' (encIn := decryptGarblingLocalEncoding)
  let args := garblingCell_polyTime.snd'.snd'.fst'
  let left := fst decryptGarblingLocalEncoding encUnary
  let j := snd decryptGarblingLocalEncoding encUnary
  let pred := numberedPredecessors_polyTime.comp (left.fst'.fst'.fst'.prod left.snd'.snd')
  let edge := listGetDWithInput pred j (0, 0)
  have wire := edge.snd'.prod (listGetD_binary (encA := encBits) [] left.snd'.fst' edge.fst')
  exact mapWithInput (f := fun (p : DecryptGarblingLocal) j =>
    let edge := (numberedPredecessors (decryptGarblingDimensions p.1, p.2.2)).getD j (0, 0)
    (edge.2, p.2.1.getD edge.1 [])) args wire

private theorem garblingWires_eq {κ q n o ell : ℕ} {F : def_pairing} (G : EncodedGroup F κ)
    (layout : Layout q n o) (B : def_bits (2 * wB ell * F.elementLength .two κ))
    (powers : Site q → Scalar q ell → G.Word .target) (v : Position q)
    (g : Gate v) (gate : layout.cell v = .gate g) (labels : List (List Bool)) (known : Position q → Label ell)
    (hKnown : ∀ u, labels.getD u.number.val [] = List.ofFn (known u)) :
    garblingWires (decryptGarblingContextOf G layout B powers, labels, v.number.val) =
      List.ofFn fun i : Fin g.arity => ((g.input i).useIndex.val, List.ofFn (known (g.input i).position)) := by
  unfold garblingWires garblingCell
  change ((rawDecryptLayout layout).1.getD v.number.val zeroCellData).2.2.1.map _ = _
  rw [garblingCell_eq, gate]
  simp only [Cell.asLayoutData, gateCellData, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let pred := numberedPredecessors ((bM q, siteCount q), v.number.val)
  change ((pred.getD (g.inputs i).val (0, 0)).2,
    labels.getD (pred.getD (g.inputs i).val (0, 0)).1 []) = _
  unfold pred
  rw [numberedPredecessors_eq]
  have fit : (g.inputs i).val < ((predecessors v).map incidentData).length := by
    rw [List.length_map]
    exact (g.inputs i).isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem fit, Option.getD_some,
    List.getElem_map, incidentData, Gate.input]
  change ((g.input i).useIndex.val, labels.getD (g.input i).position.number.val []) =
    ((g.input i).useIndex.val, List.ofFn (known (g.input i).position))
  rw [hKnown]

def garblingColour (ell : ℕ) (label : List Bool) : Bool := label.getD (2 * ell) false

theorem garblingColour_polyTime {α : Type} {enc : α ↪ List Bool} {ell : α → ℕ} {label : α → List Bool}
    (he : ComputableInPolyTime ell enc encUnary) (hl : ComputableInPolyTime label enc encBits) :
    ComputableInPolyTime (fun a => garblingColour (ell a) (label a)) enc encBool :=
  bitsGetDWithInput hl (unary_mul' (const 2) he) false

theorem garblingColour_eq {ell : ℕ} (label : Label ell) :
    garblingColour ell (List.ofFn label) = labelColour label := by
  unfold garblingColour labelColour
  have fit : 2 * ell < ellM ell := Nat.lt_succ_self _
  simp only [selector_getD_ofFn, fit, dite_true]
  rfl

def garblingColours (ell : ℕ) (wires : DecryptGarblingWires) : List Bool :=
  wires.map fun wire => garblingColour ell wire.2

private theorem garblingColours_polyTime :
    ComputableInPolyTime (fun a : ℕ × DecryptGarblingWires => garblingColours a.1 a.2)
      (encProd encUnary decryptGarblingWiresEncoding) encBits :=
  mapToBitsWithInput (snd encUnary decryptGarblingWiresEncoding)
    (garblingColour_polyTime (fst (encProd encUnary decryptGarblingWiresEncoding) decryptGarblingWireEncoding).fst'
      (snd (encProd encUnary decryptGarblingWiresEncoding) decryptGarblingWireEncoding).snd')

def garblingOtherColours (colours : List Bool) (j : ℕ) : List Bool :=
  (List.range 5).map fun k => colours.getD (if k < j then k else k + 1) false

theorem garblingOtherColours_polyTime :
    ComputableInPolyTime (fun a : List Bool × ℕ => garblingOtherColours a.1 a.2)
      (encProd encBits encUnary) encBits := by
  let p := fst (encProd encBits encUnary) encUnary
  let k := snd (encProd encBits encUnary) encUnary
  let port := ite_decide (unary_lt' k p.snd') k (unary_add' k (const 1))
  exact mapToBitsWithInput (const (List.range 5)) (bitsGetDWithInput p.fst' port false)

private theorem garblingOtherColours_eq {n : ℕ} (colours : def_bits n) (j : Fin n) :
    ofBits (garblingOtherColours (List.ofFn colours) j.val) = (otherColourCode colours j).val := by
  unfold garblingOtherColours
  rw [← selector_finValues 5, List.map_map, ← List.ofFn_eq_map, garblingWordValue_eq]
  unfold otherColourCode colourCode wordValue
  simp only [Function.comp_def, selector_getD_ofFn]
  rfl

def paddedGarblingPadAt (F : def_pairing) (p : DecryptGarblingContext) (wires : DecryptGarblingWires)
    (colours : List Bool) (k j : ℕ) : List Bool :=
  let wire := wires.getD j (0, [])
  let other := min 31 (ofBits (garblingOtherColours colours j))
  let occ := min 5 wire.1
  decryptGarblingRawPad F p wire.2 (decryptGarblingPadColumn (decryptGarblingDraw p) occ other k)

private abbrev GarblingPadInput := DecryptGarblingContext × DecryptGarblingWires × List Bool × ℕ × ℕ

private abbrev garblingPadInputEncoding : GarblingPadInput ↪ List Bool :=
  encProd decryptGarblingContextEncoding (encProd decryptGarblingWiresEncoding
    (encProd encBits (encProd encUnary encUnary)))

private theorem paddedGarblingPadAt_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F} (valid : P.Valid) :
    ComputableInPolyTime
      (fun a : GarblingPadInput => paddedGarblingPadAt F a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      garblingPadInputEncoding encBits := by
  let p := id' (encIn := garblingPadInputEncoding)
  let j := p.snd'.snd'.snd'.snd'
  let wire := listGetDWithInput p.snd'.fst' j (0, [])
  let other := bitsToNat.comp (garblingOtherColours_polyTime.comp (p.snd'.snd'.fst'.prod j))
  let column := decryptGarblingPadColumn_polyTime p.fst'.fst'.snd' (binary_min_unary' (const 5) wire.fst')
    (binary_min_unary' (const 31) other) p.snd'.snd'.snd'.fst'
  exact decryptGarblingRawPad_polyTime valid p.fst' wire.snd' column

def garblingGateBit (F : def_pairing) (p : DecryptGarblingContext) (v : ℕ)
    (wires : DecryptGarblingWires) (k : ℕ) : Bool :=
  let ell := decryptGarblingDraw p
  let group := decryptGarblingGroup p
  let colours := garblingColours ell wires
  let row := min 63 (ofBits colours)
  let scalar := decryptGarblingScalar p v (ellM ell + row * ellM ell + k)
  let pads := (List.range wires.length).map (paddedGarblingPadAt F p wires colours k)
  let sum := paddedDecryptSum F .target (group, pads)
  let opened := paddedDecryptAdd F .target (group, scalar, paddedDecryptNeg F .target (group, sum))
  paddedDecryptReadBit F (group, opened)

private abbrev GarblingGateInput := DecryptGarblingContext × ℕ × DecryptGarblingWires × ℕ

private abbrev garblingGateInputEncoding : GarblingGateInput ↪ List Bool :=
  encProd decryptGarblingContextEncoding (encProd encUnary (encProd decryptGarblingWiresEncoding encUnary))

private theorem garblingGateBit_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F} (valid : P.Valid) :
    ComputableInPolyTime (fun a : GarblingGateInput => garblingGateBit F a.1 a.2.1 a.2.2.1 a.2.2.2)
      garblingGateInputEncoding encBool := by
  let p := id' (encIn := garblingGateInputEncoding)
  let ell := p.fst'.fst'.snd'
  let label := unary_add' (unary_mul' (const 2) ell) (const 1)
  let group := p.fst'.snd'.fst'
  let wires := p.snd'.snd'.fst'
  let k := p.snd'.snd'.snd'
  let colours := garblingColours_polyTime.comp (ell.prod wires)
  let row := binary_min_unary' (const 63) (bitsToNat.comp colours)
  let band := unary_add' (unary_add' label (unary_mul' row label)) k
  let scalar := decryptGarblingScalar_polyTime p.fst' p.snd'.fst' band
  let args := range.comp ((length_list decryptGarblingWireEncoding).comp wires)
  let left := fst garblingGateInputEncoding encUnary
  let j := snd garblingGateInputEncoding encUnary
  have pads := mapWithInput (encB := encBits) (f := fun (a : GarblingGateInput) j =>
    paddedGarblingPadAt F a.1 a.2.2.1 (garblingColours (decryptGarblingDraw a.1) a.2.2.1) a.2.2.2 j) args
    ((paddedGarblingPadAt_polyTime valid).comp ((p.fst'.comp left).prod
      ((wires.comp left).prod ((colours.comp left).prod ((k.comp left).prod j)))))
  let sum := (paddedDecryptSum_polyTime valid .target).comp (group.prod pads)
  let negative := (paddedDecryptNeg_polyTime valid .target).comp (group.prod sum)
  let opened := (paddedDecryptAdd_polyTime valid .target).comp (group.prod (scalar.prod negative))
  exact (paddedDecryptReadBit_polyTime valid).comp (group.prod opened)

def garblingLocalBit (F : def_pairing) (p : DecryptGarblingLocal) (k : ℕ) : Bool :=
  if (garblingCell p).1 = 3 then garblingGateBit F p.1 p.2.2 (garblingWires p) k
  else paddedDecryptReadBit F (decryptGarblingGroup p.1, decryptGarblingScalar p.1 p.2.2 k)

def garblingLocalLabel (F : def_pairing) (p : DecryptGarblingLocal) : List Bool :=
  (List.range (ellM (decryptGarblingDraw p.1))).map (garblingLocalBit F p)

theorem garblingLocalLabel_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F} (valid : P.Valid) :
    ComputableInPolyTime (garblingLocalLabel F) decryptGarblingLocalEncoding encBits := by
  let p := fst decryptGarblingLocalEncoding encUnary
  let bit := snd decryptGarblingLocalEncoding encUnary
  let gate := unary_decide_eq (garblingCell_polyTime.comp p).fst' (const 3)
  let wires := garblingWires_polyTime.comp p
  let gateRead := (garblingGateBit_polyTime valid).comp (p.fst'.prod (p.snd'.snd'.prod (wires.prod bit)))
  let sourceRead := (paddedDecryptReadBit_polyTime valid).comp
    (p.fst'.snd'.fst'.prod (decryptGarblingScalar_polyTime p.fst' p.snd'.snd' bit))
  let ell := (id' (encIn := decryptGarblingLocalEncoding)).fst'.fst'.snd'
  let bits := range.comp (unary_add' (unary_mul' (const 2) ell) (const 1))
  exact mapToBitsWithInput bits (ite_decide gate gateRead sourceRead)

theorem garblingLocalLabel_length {F : def_pairing} (p : DecryptGarblingLocal) :
    (garblingLocalLabel F p).length = ellM (decryptGarblingDraw p.1) := by
  simp only [garblingLocalLabel, List.length_map, List.length_range]

/-- A local array update in the native evaluator, with its output-pad expression. -/
def garblingNativeStep {F : def_pairing} {κ q n o ell : ℕ} (G : EncodedGroup F κ)
    (layout : Layout q n o) (B : Matrix (Fin 2) (Fin (wB ell)) (G.Word .two))
    (powers : Site q → Scalar q ell → G.Word .target)
    (known : Position q → Label ell) (v : Position q) : Label ell :=
  let pad := fun (label : Label ell) column => G.sum .target ((List.finRange 2).map fun i =>
    G.smul .target (wordValue (labelWord label i)) (G.pair (G.generator .one) (B i column)))
  match layout.cell v with
  | .gate g => fun k =>
    let labels := fun j => known (g.input j).position
    let colours := fun j => labelColour (labels j)
    let row := selectedRow g.arity_le colours
    let scalar := powers v.site (scalarIndex v.track (.gate row k))
    let pads := G.sum .target ((List.finRange g.arity).map fun j =>
      pad (labels j) (padColumn (g.input j).useIndex (otherColourCode colours j) k))
    G.readBit (G.add .target scalar (G.neg .target pads))
  | _ => fun k => G.readBit (powers v.site (scalarIndex v.track (.source k)))

private theorem garblingGateBit_eq {κ q n o ell : ℕ} {F : def_pairing} (G : EncodedGroup F κ)
    (layout : Layout q n o) (B : def_bits (2 * wB ell * F.elementLength .two κ))
    (powers : Site q → Scalar q ell → G.Word .target) (v : Position q) (g : Gate v)
    (gate : layout.cell v = .gate g) (known : Position q → Label ell) (k : Fin (ellM ell)) :
    let wires := List.ofFn fun i : Fin g.arity =>
      ((g.input i).useIndex.val, List.ofFn (known (g.input i).position))
    garblingGateBit F (decryptGarblingContextOf G layout B powers) v.number.val wires k.val =
      garblingNativeStep G layout (readGroupMatrix B) powers known v k := by
  intro wires
  let ctx := decryptGarblingContextOf G layout B powers
  let lab := fun j : Fin g.arity => known (g.input j).position
  let colours := fun j => labelColour (lab j)
  let row := selectedRow g.arity_le colours
  let pad := fun j : Fin g.arity =>
    G.sum .target ((List.finRange 2).map fun i =>
      G.smul .target (wordValue (labelWord (lab j) i))
        (G.pair (G.generator .one) (readGroupMatrix B i (padColumn (g.input j).useIndex (otherColourCode colours j) k))))
  have coloursEq : garblingColours ell wires = List.ofFn colours := by
    unfold garblingColours wires
    simp only [List.map_ofFn, Function.comp_def, lab, colours, garblingColour_eq]
  have rowFit : ofBits (List.ofFn colours) ≤ 63 := by
    rw [garblingWordValue_eq]
    exact Nat.le_of_lt_succ row.isLt
  have rowNat : ofBits (List.ofFn colours) = row.val := by
    rw [garblingWordValue_eq]
    rfl
  have gateBand : ellM ell + row.val * ellM ell + k.val = (scalarBandIndex (.gate row k)).val := by
    simp only [scalarBandIndex, finProdFinEquiv_apply_val]
    ring
  have scalarEq :
      decryptGarblingScalar ctx v.number.val (ellM ell + min 63 (ofBits (garblingColours ell wires)) * ellM ell + k.val) =
        List.ofFn (powers v.site (scalarIndex v.track (.gate row k))) := by
    rw [coloursEq, Nat.min_eq_right rowFit, rowNat, gateBand, decryptGarblingScalar_eq]
  have padOne (j : Fin g.arity) :
      paddedGarblingPadAt F ctx wires (garblingColours ell wires) k.val j.val = List.ofFn (pad j) := by
    have wire : wires.getD j.val (0, []) = ((g.input j).useIndex.val, List.ofFn (lab j)) := by
      simp only [wires, selector_getD_ofFn, j.isLt, dite_true, lab]
    have occFit : (g.input j).useIndex.val ≤ 5 := Nat.le_of_lt_succ (g.input j).useIndex.isLt
    have other := garblingOtherColours_eq colours j
    have otherFit : (otherColourCode colours j).val ≤ 31 := Nat.le_of_lt_succ (otherColourCode colours j).isLt
    unfold paddedGarblingPadAt
    rw [wire, coloursEq, other]
    change decryptGarblingRawPad F ctx (List.ofFn (lab j))
      (decryptGarblingPadColumn ell (min 5 (g.input j).useIndex.val) (min 31 (otherColourCode colours j).val) k.val) = _
    rw [Nat.min_eq_right occFit, Nat.min_eq_right otherFit, decryptGarblingPadColumn_eq, decryptGarblingRawPad_eq]
  have pads :
      (List.range wires.length).map (paddedGarblingPadAt F ctx wires (garblingColours ell wires) k.val) =
        ((List.finRange g.arity).map pad).map List.ofFn := by
    have length : wires.length = g.arity := List.length_ofFn
    rw [length, ← selector_finValues, List.map_map, List.map_map]
    exact List.map_congr_left (fun j _ => padOne j)
  unfold garblingGateBit garblingNativeStep
  rw [gate]
  change paddedDecryptReadBit F (G.paddedDecryptGroup,
    paddedDecryptAdd F .target (G.paddedDecryptGroup,
      decryptGarblingScalar ctx v.number.val (ellM ell + min 63 (ofBits (garblingColours ell wires)) * ellM ell + k.val),
      paddedDecryptNeg F .target (G.paddedDecryptGroup, paddedDecryptSum F .target (G.paddedDecryptGroup,
        (List.range wires.length).map (paddedGarblingPadAt F ctx wires (garblingColours ell wires) k.val))))) =
    G.readBit (G.add .target (powers v.site (scalarIndex v.track (.gate row k)))
      (G.neg .target (G.sum .target ((List.finRange g.arity).map pad))))
  rw [scalarEq, pads, paddedDecryptSum_eq, paddedDecryptNeg_eq, paddedDecryptAdd_eq, paddedDecryptReadBit_eq]

theorem garblingLocalLabel_eq {κ q n o ell : ℕ} {F : def_pairing} (G : EncodedGroup F κ)
    (layout : Layout q n o) (B : def_bits (2 * wB ell * F.elementLength .two κ))
    (powers : Site q → Scalar q ell → G.Word .target) (v : Position q)
    (labels : List (List Bool)) (known : Position q → Label ell)
    (hKnown : ∀ u, labels.getD u.number.val [] = List.ofFn (known u)) :
    garblingLocalLabel F (decryptGarblingContextOf G layout B powers, labels, v.number.val) =
      List.ofFn (garblingNativeStep G layout (readGroupMatrix B) powers known v) := by
  unfold garblingLocalLabel
  change (List.range (ellM ell)).map _ = _
  rw [← selector_finValues, List.map_map, ← List.ofFn_eq_map]
  apply congrArg List.ofFn
  funext k
  have cell : garblingCell (decryptGarblingContextOf G layout B powers, labels, v.number.val) =
      (layout.cell v).asLayoutData := garblingCell_eq layout v
  change garblingLocalBit F (decryptGarblingContextOf G layout B powers, labels, v.number.val) k.val = _
  unfold garblingLocalBit
  rw [cell]
  have source : paddedDecryptReadBit F (G.paddedDecryptGroup,
      decryptGarblingScalar (decryptGarblingContextOf G layout B powers) v.number.val k.val) =
      G.readBit (powers v.site (scalarIndex v.track (.source k))) := by
    have band : (scalarBandIndex (.source k)).val = k.val := rfl
    rw [← band, decryptGarblingScalar_eq, paddedDecryptReadBit_eq]
  cases h : layout.cell v with
  | zero =>
    simp only [Cell.asLayoutData, garblingNativeStep, h]
    exact source
  | const bit =>
    simp only [Cell.asLayoutData, garblingNativeStep, h]
    exact source
  | input i =>
    simp only [Cell.asLayoutData, garblingNativeStep, h]
    exact source
  | gate g =>
    simp only [Cell.asLayoutData, ite_true]
    rw [garblingWires_eq G layout B powers v g h labels known hKnown]
    exact garblingGateBit_eq G layout B powers v g h known k

end Obfuscation.FE1

end
