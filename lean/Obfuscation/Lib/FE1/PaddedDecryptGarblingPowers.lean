module

public import Obfuscation.Lib.FE1.PaddedDecryptBlocks
public import Obfuscation.Lib.FE1.PaddedDecryptLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
Outside Lean: cslib-frontier's unary arithmetic, bounded list lookup,
`BitString.lsbValue_eq_foldr_bit`, `BitString.lsbValue_ofFn`, and
`BitString.toNat_equivBitVec_eq_equivFin`.
Checks site-major scalar reads and the two group powers selected by a label.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling Routing Routing.NetworkTime Turing.MultiTapeTM ComputableInPolyTime

abbrev DecryptGarblingWords := List (List (List Bool))

abbrev decryptGarblingWordsEncoding : DecryptGarblingWords ↪ List Bool :=
  encList (encList encBits)

abbrev DecryptGarblingData := PaddedDecryptGroup × RawDecryptLayout × List Bool × DecryptGarblingWords

abbrev decryptGarblingDataEncoding : DecryptGarblingData ↪ List Bool :=
  encProd PaddedDecryptGroupEncoding (encProd RawDecryptLayoutEncoding (encProd encBits decryptGarblingWordsEncoding))

abbrev DecryptGarblingContext := (Dimensions × ℕ) × DecryptGarblingData

abbrev decryptGarblingContextEncoding : DecryptGarblingContext ↪ List Bool :=
  encProd (encProd encDimensions encUnary) decryptGarblingDataEncoding

abbrev decryptGarblingDimensions (p : DecryptGarblingContext) : Dimensions := p.1.1
abbrev decryptGarblingDraw (p : DecryptGarblingContext) : ℕ := p.1.2
abbrev decryptGarblingGroup (p : DecryptGarblingContext) : PaddedDecryptGroup := p.2.1
abbrev decryptGarblingLayout (p : DecryptGarblingContext) : RawDecryptLayout := p.2.2.1
abbrev decryptGarblingB (p : DecryptGarblingContext) : List Bool := p.2.2.2.1
abbrev decryptGarblingPowers (p : DecryptGarblingContext) : DecryptGarblingWords := p.2.2.2.2

def decryptGarblingTable {F : def_pairing} {κ q ell : ℕ} {G : EncodedGroup F κ}
    (powers : Site q → Scalar q ell → G.Word .target) : DecryptGarblingWords :=
  List.ofFn fun site => List.ofFn fun scalar => List.ofFn (powers site scalar)

def decryptGarblingContextOf {F : def_pairing} {κ q n o ell : ℕ} (G : EncodedGroup F κ)
    (layout : Layout q n o) (powerB : def_bits (2 * wB ell * F.elementLength .two κ))
    (powers : Site q → Scalar q ell → G.Word .target) : DecryptGarblingContext :=
  (((bM q, siteCount q), ell), G.paddedDecryptGroup, rawDecryptLayout layout, List.ofFn powerB,
    decryptGarblingTable (G := G) powers)

theorem garblingWordValue_eq {n : ℕ} (b : def_bits n) : ofBits (List.ofFn b) = wordValue b := by
  rw [ofBits, ← BitString.lsbValue_eq_foldr_bit, BitString.lsbValue_ofFn, wordValue, wordVector,
    BitString.toNat_equivBitVec_eq_equivFin]

variable {α : Type} {enc : α ↪ List Bool} {p : α → DecryptGarblingContext}
variable {v band a b k : α → ℕ} {F : def_pairing} {P : Theorem.PairingImplementation F}

def decryptGarblingScalar (p : DecryptGarblingContext) (v band : ℕ) : List Bool :=
  let sites := (decryptGarblingDimensions p).2
  let ell := decryptGarblingDraw p
  ((decryptGarblingPowers p).getD (v % sites) []).getD
    (v / sites * wireScalars ell + band) []

theorem decryptGarblingScalar_polyTime
    (hp : ComputableInPolyTime p enc decryptGarblingContextEncoding)
    (hv : ComputableInPolyTime v enc encUnary) (hband : ComputableInPolyTime band enc encUnary) :
    ComputableInPolyTime (fun x => decryptGarblingScalar (p x) (v x) (band x)) enc encBits := by
  let sites := hp.fst'.fst'.snd'
  let ell := hp.fst'.snd'
  let label := unary_add' (unary_mul' (const 2) ell) (const 1)
  let count := unary_add' (unary_mul' (const 65) label) (const 1)
  let track := unary_div' hv sites
  let site := unary_mod' hv sites
  exact listGetDWithInput
    (listGetDWithInput hp.snd'.snd'.snd'.snd' site [])
    (unary_add' (unary_mul' track count) hband) []

theorem decryptGarblingScalar_eq {κ q n o ell : ℕ} (G : EncodedGroup F κ)
    (layout : Layout q n o) (powerB : def_bits (2 * wB ell * F.elementLength .two κ))
    (powers : Site q → Scalar q ell → G.Word .target) (v : Position q) (band : ScalarBand ell) :
    decryptGarblingScalar (decryptGarblingContextOf G layout powerB powers) v.number.val
      (scalarBandIndex band).val = List.ofFn (powers v.site (scalarIndex v.track band)) := by
  have hdiv : v.number.val / siteCount q = v.track.number.val := by
    unfold Position.number
    simp only
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt v.site.isLt, Nat.add_zero]
  have hmod : v.number.val % siteCount q = v.site.val := by
    unfold Position.number
    simp [Nat.add_mod, Nat.mod_eq_of_lt v.site.isLt]
  unfold decryptGarblingScalar
  change ((decryptGarblingTable (G := G) powers).getD (v.number.val % siteCount q) []).getD
    (v.number.val / siteCount q * wireScalars ell + (scalarBandIndex band).val) [] = _
  rw [hdiv, hmod]
  have index : v.track.number.val * wireScalars ell + (scalarBandIndex band).val =
      (scalarIndex v.track band).val := by
    simp only [scalarIndex, finProdFinEquiv_apply_val]
    ring
  rw [index]
  simp only [decryptGarblingTable, selector_getD_ofFn, v.site.isLt, (scalarIndex v.track band).isLt, dite_true]

def decryptGarblingPadColumn (ell occ other k : ℕ) : ℕ :=
  (occ * 32 + other) * ellM ell + k

theorem decryptGarblingPadColumn_polyTime {ell occ other bit : α → ℕ}
    (he : ComputableInPolyTime ell enc encUnary) (hu : ComputableInPolyTime occ enc encUnary)
    (ho : ComputableInPolyTime other enc encUnary) (hb : ComputableInPolyTime bit enc encUnary) :
    ComputableInPolyTime (fun x => decryptGarblingPadColumn (ell x) (occ x) (other x) (bit x)) enc encUnary :=
  unary_add' (unary_mul' (unary_add' (unary_mul' hu (const 32)) ho)
    (unary_add' (unary_mul' (const 2) he) (const 1))) hb

theorem decryptGarblingPadColumn_eq {ell : ℕ} (occ : Fin 6) (other : Fin 32) (bit : Fin (ellM ell)) :
    decryptGarblingPadColumn ell occ.val other.val bit.val = (padColumn occ other bit).val := by
  simp only [decryptGarblingPadColumn, padColumn, finProdFinEquiv_apply_val]
  ring

def decryptGarblingRawPad (F : def_pairing) (p : DecryptGarblingContext) (label : List Bool)
    (column : ℕ) : List Bool :=
  let ell := decryptGarblingDraw p
  let group := decryptGarblingGroup p
  let width := F.elementLength .two group.1
  paddedDecryptSum F .target (group, [0, 1].map fun i =>
    let coefficient := ofBits (paddedDecryptSlice (ell, i * ell, label))
    let power := paddedDecryptSlice (width, (i * wB ell + column) * width, decryptGarblingB p)
    let paired := paddedDecryptPair F (group, paddedDecryptGenerator F .one group, power)
    paddedDecryptSmul F .target (group, (coefficient : ℤ), paired))

theorem decryptGarblingRawPad_polyTime {label : α → List Bool}
    (valid : P.Valid) (hp : ComputableInPolyTime p enc decryptGarblingContextEncoding)
    (hl : ComputableInPolyTime label enc encBits) (hc : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => decryptGarblingRawPad F (p x) (label x) (k x)) enc encBits := by
  let ell := hp.fst'.snd'
  let group := hp.snd'.fst'
  let width := ((computable_pairingWidths valid).2.2 .two).comp group.fst'
  let bWidth := unary_mul' (const (6 * 32)) (unary_add' (unary_mul' (const 2) ell) (const 1))
  have powers := mapConst [0, 1] fun i _ =>
    let coefficient := bitsToNat.comp (paddedDecryptSlice_polyTime.comp
      (ell.prod ((unary_mul' (const i) ell).prod hl)))
    let start := unary_mul' (unary_add' (unary_mul' (const i) bWidth) hc) width
    let power := paddedDecryptSlice_polyTime.comp (width.prod (start.prod hp.snd'.snd'.snd'.fst'))
    let generator := (paddedDecryptGenerator_polyTime valid .one).comp group
    let paired := (paddedDecryptPair_polyTime valid).comp (group.prod (generator.prod power))
    (paddedDecryptSmul_polyTime valid .target).comp (group.prod ((intBin_natCast.comp coefficient).prod paired))
  exact (paddedDecryptSum_polyTime valid .target).comp (group.prod powers)

private theorem garblingLabelWord_eq {ell : ℕ} (label : Label ell) (i : Fin 2) :
    paddedDecryptSlice (ell, i.val * ell, List.ofFn label) = List.ofFn (labelWord label i) := by
  rw [paddedDecryptSlice_eq]
  apply congrArg List.ofFn
  funext k
  unfold tapeWord BitString.ofList labelWord
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_ofFn]
  have fit := (Fin.castSucc (finProdFinEquiv (i, k))).isLt
  simp only [Fin.val_castSucc, finProdFinEquiv_apply_val, Nat.mul_comm ell, Nat.add_comm k.val] at fit
  simp only [fit, dite_true, Option.getD_some]
  apply congrArg label
  apply Fin.ext
  simp only [Fin.val_castSucc, finProdFinEquiv_apply_val]
  ring

theorem decryptGarblingRawPad_eq {κ q n o ell : ℕ} (G : EncodedGroup F κ)
    (layout : Layout q n o) (powerB : def_bits (2 * wB ell * F.elementLength .two κ))
    (powers : Site q → Scalar q ell → G.Word .target) (label : Label ell) (column : Fin (wB ell)) :
    decryptGarblingRawPad F (decryptGarblingContextOf G layout powerB powers) (List.ofFn label) column.val =
      List.ofFn (G.sum .target ((List.finRange 2).map fun i =>
        G.smul .target (wordValue (labelWord label i))
          (G.pair (G.generator .one) (readGroupMatrix powerB i column)))) := by
  let term (i : Fin 2) :=
    G.smul .target (wordValue (labelWord label i)) (G.pair (G.generator .one) (readGroupMatrix powerB i column))
  let width := F.elementLength .two κ
  have step (i : Fin 2) :
      paddedDecryptSmul F .target (G.paddedDecryptGroup,
        (ofBits (paddedDecryptSlice (ell, i.val * ell, List.ofFn label)) : ℤ),
        paddedDecryptPair F (G.paddedDecryptGroup, paddedDecryptGenerator F .one G.paddedDecryptGroup,
          paddedDecryptSlice (width, (i.val * wB ell + column.val) * width, List.ofFn powerB))) =
      List.ofFn (term i) := by
    rw [garblingLabelWord_eq, garblingWordValue_eq, paddedDecryptGenerator_eq,
      paddedDecryptGroupMatrix_eq powerB i column, paddedDecryptPair_eq, paddedDecryptSmul_eq]
    exact congrArg List.ofFn (by simp [term])
  unfold decryptGarblingRawPad
  change paddedDecryptSum F .target (G.paddedDecryptGroup, _) = List.ofFn (G.sum .target ((List.finRange 2).map term))
  rw [← paddedDecryptSum_eq]
  apply congrArg (fun words => paddedDecryptSum F .target (G.paddedDecryptGroup, words))
  have two : List.finRange 2 = [(0 : Fin 2), 1] := rfl
  rw [two]
  simp only [List.map_cons, List.map_nil, decryptGarblingDraw, decryptGarblingGroup, decryptGarblingB,
    decryptGarblingContextOf]
  exact congrArg₂ (fun (x y : List Bool) => [x, y]) (step 0) (step 1)

end Obfuscation.FE1

end
