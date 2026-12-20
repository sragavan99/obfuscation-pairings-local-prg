module

public import Obfuscation.Lib.FE1.PaddedDecryptFormulaSolve
public import Obfuscation.Lib.FE1.PaddedDecryptSelectorColumns
public import Obfuscation.Lib.FE1.PaddedRootAdviceDimensions
public import Obfuscation.Defs.FE1.Decrypt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's `mapToBitsWithInput`, arithmetic and
polynomial-time composition, and Mathlib's finite product and sum ordinals.
Checks that the encoded root columns reconstruct every bit of the
native recombined formula systems, even with arbitrary target words.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork
open ExpGarbling OpenPower Sharing

abbrev PaddedDecryptRoot := RootAdviceDimensions × PaddedDecryptGroup × List (List Bool)
abbrev PaddedDecryptRootEncoding :=
  encProd rootAdviceDimensionsEncoding (encProd PaddedDecryptGroupEncoding (encList encBits))

def paddedDecryptRootAddress (d : RootAdviceDimensions) (cell entry : ℕ) : ℕ :=
  cell * (d.emitted + d.scalars) + entry

theorem paddedDecryptRootAddress_polyTime {α : Type} {enc : α ↪ List Bool}
    {dims : α → RootAdviceDimensions} {cell entry : α → ℕ}
    (hd : ComputableInPolyTime dims enc rootAdviceDimensionsEncoding)
    (hc : ComputableInPolyTime cell enc encUnary) (he : ComputableInPolyTime entry enc encUnary) :
    ComputableInPolyTime (fun a => paddedDecryptRootAddress (dims a) (cell a) (entry a)) enc encUnary :=
  unary_add' (unary_mul' hc (unary_add' (computable_rootAdviceEmitted.comp hd)
    (computable_rootAdviceScalars.comp hd))) he

def paddedDecryptRootWord (F : def_pairing) (p : PaddedDecryptRoot) (cell entry : ℕ) : List Bool :=
  p.2.2.getD (paddedDecryptRootAddress p.1 cell entry) (paddedDecryptZero F .target p.2.1)

variable {F : def_pairing} {P : Theorem.PairingImplementation F}

theorem paddedDecryptRootWord_polyTime {α : Type} {enc : α ↪ List Bool}
    {root : α → PaddedDecryptRoot} {cell entry : α → ℕ}
    (valid : P.Valid) (hr : ComputableInPolyTime root enc PaddedDecryptRootEncoding)
    (hc : ComputableInPolyTime cell enc encUnary) (he : ComputableInPolyTime entry enc encUnary) :
    ComputableInPolyTime (fun a => paddedDecryptRootWord F (root a) (cell a) (entry a)) enc encBits := by
  let addr := unary_to_binary.comp (paddedDecryptRootAddress_polyTime hr.fst' hc he)
  let fallback := (paddedDecryptZero_polyTime valid .target).comp hr.snd'.fst'
  exact paddedDecryptLookup_polyTime hr.snd'.snd' addr fallback

def paddedDecryptEmissionAddress (d : RootAdviceDimensions) (f i j vertex : ℕ) : ℕ :=
  let vertices := scalarVertexCount d.padding d.shareIndex d.locals
  let pos := i * (d.padding + 2) + j
  f * (scalarCount d.padding * vertices) + pos * vertices + vertex

theorem paddedDecryptEmissionAddress_polyTime {α : Type} {enc : α ↪ List Bool}
    {dims : α → RootAdviceDimensions} {f i j vertex : α → ℕ}
    (hd : ComputableInPolyTime dims enc rootAdviceDimensionsEncoding)
    (hf : ComputableInPolyTime f enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hv : ComputableInPolyTime vertex enc encUnary) :
    ComputableInPolyTime (fun a => paddedDecryptEmissionAddress (dims a) (f a) (i a) (j a) (vertex a))
      enc encUnary := by
  let vertices := computable_rootAdviceVertices.comp hd
  let scalars := computable_rootAdviceScalarCount.comp hd
  let cols := unary_add' (computable_rootAdvicePadding.comp hd) (const 2)
  let pos := unary_add' (unary_mul' hi cols) hj
  exact unary_add' (unary_add' (unary_mul' hf (unary_mul' scalars vertices)) (unary_mul' pos vertices)) hv

abbrev PaddedDecryptRootFormula := (PaddedDecryptRoot × ℕ) × ℕ
abbrev PaddedDecryptRootFormulaEncoding := encProd (encProd PaddedDecryptRootEncoding encUnary) encUnary
abbrev PaddedDecryptRootEntry := PaddedDecryptRootFormula × (ℕ × ℕ)
abbrev PaddedDecryptRootEntryEncoding := encProd PaddedDecryptRootFormulaEncoding (encProd encUnary encUnary)

def paddedDecryptRootEmit (F : def_pairing) (p : PaddedDecryptRootEntry) (vertex : ℕ) : Bool :=
  let root := p.1.1.1
  let entry := paddedDecryptEmissionAddress root.1 p.1.2 p.2.1 p.2.2 vertex
  paddedDecryptReadBit F (root.2.1, paddedDecryptRootWord F root p.1.1.2 entry)

theorem paddedDecryptRootEmit_polyTime (valid : P.Valid) :
    ComputableInPolyTime (fun p : PaddedDecryptRootEntry × ℕ => paddedDecryptRootEmit F p.1 p.2)
      (encProd PaddedDecryptRootEntryEncoding encUnary) encBool := by
  let p := id' (encIn := encProd PaddedDecryptRootEntryEncoding encUnary)
  let root := p.fst'.fst'.fst'.fst'
  let cell := p.fst'.fst'.fst'.snd'
  let f := p.fst'.fst'.snd'
  let i := p.fst'.snd'.fst'
  let j := p.fst'.snd'.snd'
  let address := paddedDecryptEmissionAddress_polyTime root.fst' f i j p.snd'
  let word := paddedDecryptRootWord_polyTime valid root cell address
  exact (paddedDecryptReadBit_polyTime valid).comp (root.snd'.fst'.prod word)

def paddedDecryptRootEntry (F : def_pairing) (p : PaddedDecryptRootEntry) : Bool :=
  let d := p.1.1.1.1
  let count := scalarVertexCount d.padding d.shareIndex d.locals
  paddedDecryptXor ((List.range count).map (paddedDecryptRootEmit F p))

theorem paddedDecryptRootEntry_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptRootEntry F) PaddedDecryptRootEntryEncoding encBool := by
  let p := id' (encIn := PaddedDecryptRootEntryEncoding)
  let vertices := computable_rootAdviceVertices.comp p.fst'.fst'.fst'.fst'
  exact paddedDecryptXor_polyTime.comp (mapToBitsWithInput (f := paddedDecryptRootEmit F)
    (range.comp vertices) (paddedDecryptRootEmit_polyTime valid))

def paddedDecryptRootRow (F : def_pairing) (p : PaddedDecryptRootFormula × ℕ) : List Bool :=
  let d := p.1.1.1.1
  (List.range (d.padding + 2)).map fun j => paddedDecryptRootEntry F (p.1, p.2, j)

theorem paddedDecryptRootRow_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptRootRow F)
      (encProd PaddedDecryptRootFormulaEncoding encUnary) encBits := by
  let input := encProd PaddedDecryptRootFormulaEncoding encUnary
  let p := id' (encIn := input)
  let q := id' (encIn := encProd input encUnary)
  let count := unary_add' (computable_rootAdvicePadding.comp p.fst'.fst'.fst'.fst') (const 2)
  exact mapToBitsWithInput (f := fun (p : PaddedDecryptRootFormula × ℕ) j =>
    paddedDecryptRootEntry F (p.1, p.2, j)) (range.comp count)
    ((paddedDecryptRootEntry_polyTime valid).comp (q.fst'.fst'.prod (q.fst'.snd'.prod q.snd')))

def paddedDecryptRootMatrix (F : def_pairing) (p : PaddedDecryptRootFormula) : PaddedDecryptFormula :=
  let rows := p.1.1.1.padding + 1
  (rows, (List.range rows).map fun i => paddedDecryptRootRow F (p, i))

theorem paddedDecryptRootMatrix_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptRootMatrix F) PaddedDecryptRootFormulaEncoding
      PaddedDecryptFormulaEncoding := by
  let p := id' (encIn := PaddedDecryptRootFormulaEncoding)
  let rows := unary_add' (computable_rootAdvicePadding.comp p.fst'.fst'.fst') (const 1)
  exact rows.prod (mapWithInput (f := fun (q : PaddedDecryptRootFormula) i => paddedDecryptRootRow F (q, i))
    (range.comp rows) (paddedDecryptRootRow_polyTime valid))

private theorem paddedDecryptOfRange {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun j : Fin n => f j.val) := by
  rw [← selector_finValues, List.map_map, List.ofFn_eq_map]
  rfl

private theorem paddedDecryptOrdinalArithmetic (f i j vertex rows columns vertices : ℕ) :
    f * (rows * columns * vertices) + (i * columns + j) * vertices + vertex =
      vertex + vertices * (j + columns * i) + (rows * columns * vertices) * f := by ring

section Typed

variable {C : Configuration} {I : Instance} {n : ℕ}

abbrev PaddedNativeRootCell (C : Configuration) (I : Instance) := SharingCell (C.matrixSide I)

abbrev paddedDecryptRootDims (C : Configuration) (I : Instance) : RootAdviceDimensions :=
  (C.gridLog I, C.scalarTapeWidth I, C.groupW I, C.sharingIndex I, C.formulaBound I,
    I.messageWidth, C.matrixSide I)

theorem paddedDecryptRootDims_eq (C : Configuration) (I : Instance) :
    rootAdviceDimensions C (I.security, I.messageWidth, I.functionCap) = paddedDecryptRootDims C I := by
  cases I
  rfl

def paddedDecryptTypedRoot (C : Configuration) (I : Instance)
    (G : EncodedGroup C.pairing (C.groupIndex I))
    (columns : Fin n → G.Word .target) : PaddedDecryptRoot :=
  (paddedDecryptRootDims C I, G.paddedDecryptGroup,
    List.ofFn fun j => List.ofFn (columns j))

def paddedDecryptTypedRootColumn (C : Configuration) (I : Instance)
    (G : EncodedGroup C.pairing (C.groupIndex I))
    (columns : Fin n → G.Word .target) (j : ℕ) : G.Word .target :=
  if h : j < n then columns ⟨j, h⟩ else G.zero .target

def paddedDecryptCellAddress (cell : PaddedNativeRootCell C I) : ℕ :=
  cell.1.val * C.matrixSide I + cell.2.val

private theorem paddedDecryptCellAddress_eq (cell : PaddedNativeRootCell C I) :
    paddedDecryptCellAddress cell = (finProdFinEquiv cell).val := by
  simp only [paddedDecryptCellAddress, finProdFinEquiv_apply_val]
  ring

theorem paddedDecryptTypedRootWord_eq (G : EncodedGroup C.pairing (C.groupIndex I))
    (columns : Fin n → G.Word .target)
    (column : RootColumnIndex (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I)) :
    let d := paddedDecryptRootDims C I
    let code := finSumFinEquiv (column.2.map (emissionOrdinal d.q d.draw d.group d.shareIndex d.formulaBound) id)
    paddedDecryptRootWord C.pairing (paddedDecryptTypedRoot C I G columns) (paddedDecryptCellAddress column.1) code.val =
      List.ofFn (paddedDecryptTypedRootColumn C I G columns
        (rootColumnOrdinal d.q d.draw d.group d.shareIndex d.formulaBound column).val) := by
  unfold paddedDecryptRootWord paddedDecryptTypedRoot paddedDecryptTypedRootColumn
  intro d code
  rw [paddedDecryptZero_eq, selector_getD_ofFn]
  have address : paddedDecryptRootAddress d (paddedDecryptCellAddress column.1) code.val =
      (rootColumnOrdinal d.q d.draw d.group d.shareIndex d.formulaBound column).val := by
    rw [paddedDecryptCellAddress_eq]
    change (finProdFinEquiv column.1).val * (d.emitted + d.scalars) + code.val =
    (finProdFinEquiv (finProdFinEquiv column.1, code)).val
    simp only [finProdFinEquiv_apply_val]
    ring
  change (if h : paddedDecryptRootAddress d (paddedDecryptCellAddress column.1) code.val < n then _
    else List.ofFn (G.zero .target)) = _
  rw [address]
  split <;> rfl

private theorem paddedDecryptEmissionAddress_eq
    (f : Fin (encodedBitCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I + 1)))
    (p : SharingPosition (formulaPaddingIndex (C.formulaBound I)))
    (v : ScalarVertex (formulaPaddingIndex (C.formulaBound I)) (C.sharingIndex I)
      (LocalVariables.JLoc (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I))) :
    let d := paddedDecryptRootDims C I
    paddedDecryptEmissionAddress d f.val p.1.val p.2.val (scalarVertexOrdinal d.padding d.shareIndex d.locals v).val =
      (emissionOrdinal d.q d.draw d.group d.shareIndex d.formulaBound (f, p, v)).val := by
  intro d
  change paddedDecryptEmissionAddress d f.val p.1.val p.2.val
    (scalarVertexOrdinal d.padding d.shareIndex d.locals v).val =
    (finProdFinEquiv (f, finProdFinEquiv (finProdFinEquiv p,
      scalarVertexOrdinal d.padding d.shareIndex d.locals v))).val
  simp only [paddedDecryptEmissionAddress, finProdFinEquiv_apply_val]
  exact paddedDecryptOrdinalArithmetic f.val p.1.val p.2.val _ (d.padding + 1) (d.padding + 2) _

theorem paddedDecryptRootEmit_eq
    (G : EncodedGroup C.pairing (C.groupIndex I)) (columns : Fin n → G.Word .target)
    (cell : PaddedNativeRootCell C I)
    (f : Fin (encodedBitCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I + 1)))
    (p : SharingPosition (formulaPaddingIndex (C.formulaBound I)))
    (v : ScalarVertex (formulaPaddingIndex (C.formulaBound I)) (C.sharingIndex I)
      (LocalVariables.JLoc (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I))) :
    let d := paddedDecryptRootDims C I
    let view := rootEmittedView d.q d.draw d.group d.shareIndex d.formulaBound G
      (paddedDecryptTypedRootColumn C I G columns)
    paddedDecryptRootEmit C.pairing (((paddedDecryptTypedRoot C I G columns, paddedDecryptCellAddress cell),
      f.val), p.1.val, p.2.val) (scalarVertexOrdinal d.padding d.shareIndex d.locals v).val =
      decide (view cell f p v = 1) := by
  intro d view
  unfold paddedDecryptRootEmit
  dsimp only [paddedDecryptTypedRoot]
  rw [paddedDecryptEmissionAddress_eq (C := C) (I := I) f p v]
  have word := paddedDecryptTypedRootWord_eq G columns (cell, .inl (f, p, v))
  simp only [Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd, paddedDecryptTypedRoot] at word
  rw [word, paddedDecryptReadBit_eq]
  unfold view rootEmittedView
  have bit (b : Bool) : b = decide (bitValue b = 1) := by cases b <;> decide
  exact bit _

theorem paddedDecryptRootEntry_eq
    (G : EncodedGroup C.pairing (C.groupIndex I)) (columns : Fin n → G.Word .target)
    (cell : PaddedNativeRootCell C I)
    (f : Fin (encodedBitCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I + 1)))
    (p : SharingPosition (formulaPaddingIndex (C.formulaBound I))) :
    let d := paddedDecryptRootDims C I
    let view := rootEmittedView d.q d.draw d.group d.shareIndex d.formulaBound G
      (paddedDecryptTypedRootColumn C I G columns)
    paddedDecryptRootEntry C.pairing (((paddedDecryptTypedRoot C I G columns, paddedDecryptCellAddress cell),
      f.val), p.1.val, p.2.val) =
      decide (sharingRecombine view cell f p.1 p.2 = 1) := by
  intro d view
  let e := scalarVertexOrdinal d.padding d.shareIndex d.locals
  unfold paddedDecryptRootEntry
  change paddedDecryptXor ((List.range (scalarVertexCount d.padding d.shareIndex d.locals)).map _) = _
  rw [paddedDecryptOfRange]
  have each (j : Fin (scalarVertexCount d.padding d.shareIndex d.locals)) :
      paddedDecryptRootEmit C.pairing (((paddedDecryptTypedRoot C I G columns, paddedDecryptCellAddress cell),
        f.val), p.1.val, p.2.val) j.val = decide (view cell f p (e.symm j) = 1) := by
    conv_lhs => rw [← e.apply_symm_apply j]
    exact paddedDecryptRootEmit_eq G columns cell f p (e.symm j)
  have terms := congrArg List.ofFn (funext each)
  rw [terms, paddedDecryptXor_eq]
  have sum : (∑ j : Fin (scalarVertexCount d.padding d.shareIndex d.locals), view cell f p (e.symm j)) =
      sharingRecombine view cell f p.1 p.2 := by
    exact e.symm.sum_comp (view cell f p)
  exact congrArg (fun z : ZMod 2 => decide (z = 1)) sum

theorem paddedDecryptRootMatrix_eq
    (G : EncodedGroup C.pairing (C.groupIndex I)) (columns : Fin n → G.Word .target)
    (cell : PaddedNativeRootCell C I)
    (f : Fin (encodedBitCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I + 1))) :
    let d := paddedDecryptRootDims C I
    let view := rootEmittedView d.q d.draw d.group d.shareIndex d.formulaBound G
      (paddedDecryptTypedRootColumn C I G columns)
    paddedDecryptRootMatrix C.pairing ((paddedDecryptTypedRoot C I G columns, paddedDecryptCellAddress cell), f.val) =
      (d.padding + 1, List.ofFn fun i => List.ofFn fun j => decide (sharingRecombine view cell f i j = 1)) := by
  intro d view
  unfold paddedDecryptRootMatrix
  change (d.padding + 1, (List.range (d.padding + 1)).map _) = _
  apply congrArg (fun rows : List (List Bool) => (d.padding + 1, rows))
  let cellInput : PaddedDecryptRootFormula :=
    ((paddedDecryptTypedRoot C I G columns, paddedDecryptCellAddress cell), f.val)
  change (List.range (d.padding + 1)).map (fun i => paddedDecryptRootRow C.pairing (cellInput, i)) = _
  refine (paddedDecryptOfRange (d.padding + 1) _).trans (congrArg List.ofFn (funext ?_))
  intro i
  change (List.range (d.padding + 2)).map
    (fun j => paddedDecryptRootEntry C.pairing (cellInput, i.val, j)) = _
  refine (paddedDecryptOfRange (d.padding + 2) _).trans (congrArg List.ofFn (funext ?_))
  intro j
  exact paddedDecryptRootEntry_eq G columns cell f (i, j)

end Typed

end Obfuscation.FE1

end
