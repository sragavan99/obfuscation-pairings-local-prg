module

public import Obfuscation.Lib.FE1.PaddedDecryptRootEmissions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's `mapToBitsWithInput`, `bitsToNat`,
`intBin_natCast` and binary-word interpretation, and Mathlib's
`finProdFinEquiv_apply_val`.
Checks exact opening of all scalar target group words from the root columns.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork
open Routing ExpGarbling OpenPower Sharing

variable {F : def_pairing} {P : Theorem.PairingImplementation F}

def paddedDecryptOpenBit (F : def_pairing) (p : PaddedDecryptRootFormula) : Bool :=
  (paddedDecryptFormulaSolve (paddedDecryptRootMatrix F p)).headD false

theorem paddedDecryptOpenBit_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptOpenBit F) PaddedDecryptRootFormulaEncoding encBool := by
  let matrix := paddedDecryptRootMatrix_polyTime valid
  exact bitsHeadDWithInput (paddedDecryptFormulaSolve_polyTime.comp matrix) (const false)

abbrev PaddedDecryptOpenScalarInput := PaddedDecryptRootFormula
abbrev PaddedDecryptOpenScalarEncoding := PaddedDecryptRootFormulaEncoding

def paddedDecryptOpenedBits (F : def_pairing) (p : PaddedDecryptOpenScalarInput) : List Bool :=
  let d := p.1.1.1
  (List.range d.wordWidth).map fun j => paddedDecryptOpenBit F (p.1, p.2 * d.wordWidth + j)

theorem paddedDecryptOpenedBits_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptOpenedBits F) PaddedDecryptOpenScalarEncoding encBits := by
  let p := id' (encIn := PaddedDecryptOpenScalarEncoding)
  let width := computable_rootAdviceWordWidth.comp p.fst'.fst'.fst'
  let q := id' (encIn := encProd PaddedDecryptOpenScalarEncoding encUnary)
  let f := unary_add' (unary_mul' q.fst'.snd' (width.comp q.fst')) q.snd'
  let each := (paddedDecryptOpenBit_polyTime valid).comp (q.fst'.fst'.prod f)
  exact mapToBitsWithInput
    (f := fun (a : PaddedDecryptOpenScalarInput) j =>
      paddedDecryptOpenBit F (a.1, a.2 * a.1.1.1.wordWidth + j))
    (range.comp width) each

def paddedDecryptOpenScalar (F : def_pairing) (p : PaddedDecryptOpenScalarInput) : List Bool :=
  let root := p.1.1
  let group := root.2.1
  let mask := paddedDecryptRootWord F root p.1.2 (root.1.emitted + p.2)
  let power := paddedDecryptBracket F .target (group, (ofBits (paddedDecryptOpenedBits F p) : ℤ))
  paddedDecryptAdd F .target (group, power, paddedDecryptNeg F .target (group, mask))

theorem paddedDecryptOpenScalar_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptOpenScalar F) PaddedDecryptOpenScalarEncoding encBits := by
  let p := id' (encIn := PaddedDecryptOpenScalarEncoding)
  let root := p.fst'.fst'
  let group := root.snd'.fst'
  let mask := paddedDecryptRootWord_polyTime valid root p.fst'.snd'
    (unary_add' (computable_rootAdviceEmitted.comp root.fst') p.snd')
  let value := intBin_natCast.comp (bitsToNat.comp (paddedDecryptOpenedBits_polyTime valid))
  let power := (paddedDecryptBracket_polyTime valid .target).comp (group.prod value)
  let neg := (paddedDecryptNeg_polyTime valid .target).comp (group.prod mask)
  exact (paddedDecryptAdd_polyTime valid .target).comp (group.prod (power.prod neg))

abbrev PaddedDecryptOpenTable := List (List (List Bool))
abbrev PaddedDecryptOpenTableEncoding := encList (encList encBits)

def paddedDecryptOpenSite (F : def_pairing) (p : PaddedDecryptRoot × ℕ) : List (List Bool) :=
  (List.range p.1.1.scalars).map fun s => paddedDecryptOpenScalar F (p, s)

theorem paddedDecryptOpenSite_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptOpenSite F) (encProd PaddedDecryptRootEncoding encUnary)
      (encList encBits) := by
  let p := id' (encIn := encProd PaddedDecryptRootEncoding encUnary)
  let count := computable_rootAdviceScalars.comp p.fst'.fst'
  exact mapWithInput (f := fun (a : PaddedDecryptRoot × ℕ) s => paddedDecryptOpenScalar F (a, s))
    (range.comp count) (paddedDecryptOpenScalar_polyTime valid)

def paddedDecryptOpenFromDims (F : def_pairing) (p : PaddedDecryptRoot) : PaddedDecryptOpenTable :=
  (List.range (p.1.side * p.1.side)).map fun cell => paddedDecryptOpenSite F (p, cell)

theorem paddedDecryptOpenFromDims_polyTime (valid : P.Valid) :
    ComputableInPolyTime (paddedDecryptOpenFromDims F) PaddedDecryptRootEncoding
      PaddedDecryptOpenTableEncoding := by
  let p := id' (encIn := PaddedDecryptRootEncoding)
  let side := p.fst'.snd'.snd'.snd'.snd'.snd'.snd'
  exact mapWithInput (f := fun (a : PaddedDecryptRoot) cell => paddedDecryptOpenSite F (a, cell))
    (range.comp (unary_mul' side side)) (paddedDecryptOpenSite_polyTime valid)

abbrev PaddedDecryptOpenRootInput := Shape × PaddedDecryptGroup × List (List Bool)
abbrev PaddedDecryptOpenRootEncoding :=
  encProd shapeEncoding (encProd PaddedDecryptGroupEncoding (encList encBits))

def paddedDecryptOpenRoot (C : Configuration) (p : PaddedDecryptOpenRootInput) : PaddedDecryptOpenTable :=
  paddedDecryptOpenFromDims C.pairing (rootAdviceDimensions C p.1, p.2)

theorem paddedDecryptOpenRoot_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedDecryptOpenRoot C) PaddedDecryptOpenRootEncoding
      PaddedDecryptOpenTableEncoding := by
  let p := id' (encIn := PaddedDecryptOpenRootEncoding)
  exact (paddedDecryptOpenFromDims_polyTime valid.2.1).comp
    (((computable_rootAdviceDimensions C).comp p.fst').prod p.snd')

section Typed

variable {C : Configuration} {I : Instance} {n : ℕ}

private theorem paddedDecryptRootRange {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun j : Fin n => f j.val) := by
  rw [← selector_finValues, List.map_map, List.ofFn_eq_map]
  rfl

theorem paddedDecryptOpenBit_eq
    (G : EncodedGroup C.pairing (C.groupIndex I)) (columns : Fin n → G.Word .target)
    (cell : PaddedNativeRootCell C I)
    (f : Fin (encodedBitCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I + 1))) :
    let d := paddedDecryptRootDims C I
    let view := rootEmittedView d.q d.draw d.group d.shareIndex d.formulaBound G
      (paddedDecryptTypedRootColumn C I G columns)
    paddedDecryptOpenBit C.pairing ((paddedDecryptTypedRoot C I G columns, paddedDecryptCellAddress cell), f.val) =
      decide (sharingDecode view cell f = 1) := by
  intro d view
  unfold paddedDecryptOpenBit
  rw [paddedDecryptRootMatrix_eq, paddedDecryptFormulaSolve_eq, List.ofFn_succ]
  rfl

theorem paddedDecryptOpenedBits_eq
    (G : EncodedGroup C.pairing (C.groupIndex I)) (columns : Fin n → G.Word .target)
    (cell : PaddedNativeRootCell C I) (scalar : Scalar (C.gridLog I) (C.scalarTapeWidth I)) :
    let d := paddedDecryptRootDims C I
    let view := rootEmittedView d.q d.draw d.group d.shareIndex d.formulaBound G
      (paddedDecryptTypedRootColumn C I G columns)
    paddedDecryptOpenedBits C.pairing ((paddedDecryptTypedRoot C I G columns, paddedDecryptCellAddress cell), scalar.val) =
      List.ofFn (fun bit : Fin d.wordWidth => decide (sharingDecode view cell (finProdFinEquiv (scalar, bit)) = 1)) := by
  intro d view
  unfold paddedDecryptOpenedBits
  change (List.range d.wordWidth).map _ = _
  rw [paddedDecryptRootRange]
  apply congrArg List.ofFn
  funext bit
  have code : scalar.val * d.wordWidth + bit.val = (finProdFinEquiv (scalar, bit)).val := by
    simp only [finProdFinEquiv_apply_val]
    ring
  change paddedDecryptOpenBit C.pairing ((paddedDecryptTypedRoot C I G columns, paddedDecryptCellAddress cell),
    scalar.val * d.wordWidth + bit.val) = _
  rw [code]
  exact paddedDecryptOpenBit_eq G columns cell (finProdFinEquiv (scalar, bit))

theorem paddedDecryptSiteAddress_eq (site : Site (C.gridLog I)) :
    paddedDecryptCellAddress (site.row, site.column) = site.val := by
  simp only [paddedDecryptCellAddress, Site.row, Site.column]
  change site.val / C.matrixSide I * C.matrixSide I + site.val % C.matrixSide I = site.val
  simpa only [Nat.mul_comm] using Nat.div_add_mod site.val (C.matrixSide I)

theorem paddedDecryptOpenScalar_eq
    (G : EncodedGroup C.pairing (C.groupIndex I)) (columns : Fin n → G.Word .target)
    (site : Site (C.gridLog I)) (scalar : Scalar (C.gridLog I) (C.scalarTapeWidth I)) :
    paddedDecryptOpenScalar C.pairing ((paddedDecryptTypedRoot C I G columns, site.val), scalar.val) =
      List.ofFn (openedPowers C I G (paddedDecryptTypedRootColumn C I G columns) site scalar) := by
  rw [← paddedDecryptSiteAddress_eq (C := C) (I := I) site]
  unfold paddedDecryptOpenScalar
  dsimp only
  rw [paddedDecryptOpenedBits_eq]
  let d := paddedDecryptRootDims C I
  have mask := paddedDecryptTypedRootWord_eq G columns ((site.row, site.column), .inr scalar)
  simp only [Sum.map_inr, id_eq, finSumFinEquiv_apply_right, Fin.val_natAdd] at mask
  unfold paddedDecryptTypedRoot at mask ⊢
  rw [mask]
  simp only [paddedDecryptBracket_eq, paddedDecryptNeg_eq, paddedDecryptAdd_eq]
  change List.ofFn (G.add .target (G.bracket .target _)
    (G.neg .target (rootAggregateWord d.q d.draw d.group d.shareIndex d.formulaBound G
      (paddedDecryptTypedRootColumn C I G columns) (site.row, site.column) scalar))) = _
  unfold openedPowers
  simp only [ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn, unsigned, Int.cast_natCast]
  rfl

theorem paddedDecryptOpenRoot_eq
    (G : EncodedGroup C.pairing (C.groupIndex I)) (columns : Fin n → G.Word .target) :
    paddedDecryptOpenRoot C ((I.security, I.messageWidth, I.functionCap),
      G.paddedDecryptGroup, List.ofFn fun j => List.ofFn (columns j)) =
      List.ofFn (fun site : Site (C.gridLog I) => List.ofFn fun scalar =>
        List.ofFn (openedPowers C I G (paddedDecryptTypedRootColumn C I G columns) site scalar)) := by
  unfold paddedDecryptOpenRoot
  rw [paddedDecryptRootDims_eq]
  unfold paddedDecryptOpenFromDims
  change (List.range (C.matrixSide I * C.matrixSide I)).map
    (fun cell => paddedDecryptOpenSite C.pairing (paddedDecryptTypedRoot C I G columns, cell)) = _
  rw [← Routing.siteCount_eq, paddedDecryptRootRange]
  apply congrArg List.ofFn
  funext site
  unfold paddedDecryptOpenSite
  change (List.range (AM (C.gridLog I) (C.scalarTapeWidth I))).map _ = _
  rw [paddedDecryptRootRange]
  apply congrArg List.ofFn
  funext scalar
  exact paddedDecryptOpenScalar_eq G columns site scalar

end Typed

end Obfuscation.FE1

end
