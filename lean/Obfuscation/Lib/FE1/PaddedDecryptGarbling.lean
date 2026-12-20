module

public import Obfuscation.Lib.FE1.PaddedDecryptGarblingLocal
import Obfuscation.Lib.FE1.PublicWorkMachine
import Obfuscation.Lib.FE1.RoutedLayout
import Mathlib.Data.List.GetD
public import Obfuscation.Lib.Routing.NetworkTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
Outside Lean: cslib-frontier's `Decoder.list`, `Decoder.decode_enc`,
`foldlWith_inv`, `listSetWithInput`, `length_encList_le_mul`, and
`dropDelimited_delimit_append`. Also uses Lean's `Array.toList_setIfInBounds`
and `List.map_set`.
Checks the polynomial-time garbled circuit sweep, reading every position in
the public order and returning the requested output prefix.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling Routing Routing.NetworkTime Turing.MultiTapeTM ComputableInPolyTime PublicWorkNetwork

def garblingOrder (side : ℕ) : List ℕ :=
  (Decoder.list Decoder.nat).decode (Cslib.Encoding.dropDelimited (generateNetwork side))

theorem garblingOrder_polyTime : ComputableInPolyTime garblingOrder encUnary (encList encNat) :=
  (Decoder.list Decoder.nat).computableInPolyTime.comp
    (ComputableInPolyTime.dropDelimited.comp generateNetwork_polyTime)

theorem garblingOrder_eq (q : ℕ) : garblingOrder (M q) = (orderedPositions q).map fun v => v.number.val := by
  unfold garblingOrder
  rw [generateNetwork_eq]
  unfold networkWord
  simp only [encProd_apply, Cslib.Encoding.dropDelimited_delimit_append, Decoder.decode_enc]

abbrev GarblingSweepInput := DecryptGarblingContext × List ℕ

abbrev garblingSweepEncoding : GarblingSweepInput ↪ List Bool :=
  encProd decryptGarblingContextEncoding (encList encNat)

def garblingInitial (p : DecryptGarblingContext) : List (List Bool) :=
  (decryptGarblingLayout p).1.map fun _ => List.replicate (ellM (decryptGarblingDraw p)) false

private theorem garblingInitial_polyTime :
    ComputableInPolyTime garblingInitial decryptGarblingContextEncoding (encList encBits) := by
  let p := id' (encIn := decryptGarblingContextEncoding)
  let cells := p.snd'.snd'.fst'.fst'
  let arg := fst decryptGarblingContextEncoding encLayoutCellData
  let ell := unary_add' (unary_mul' (const 2) arg.fst'.snd') (const 1)
  exact mapWithInput (f := fun (p : DecryptGarblingContext) (_ : LayoutCellData) =>
    List.replicate (ellM (decryptGarblingDraw p)) false) cells ((bitsReplicate false).comp ell)

def garblingSweepStep (F : def_pairing) (ctx : DecryptGarblingContext) (labels : List (List Bool))
    (address : ℕ) : List (List Bool) :=
  let v := min (decryptGarblingLayout ctx).1.length address
  labels.set v (garblingLocalLabel F (ctx, labels, v))

private abbrev GarblingSweepStepInput := DecryptGarblingContext × List (List Bool) × ℕ

private abbrev garblingSweepStepEncoding : GarblingSweepStepInput ↪ List Bool :=
  encProd decryptGarblingContextEncoding (encProd (encList encBits) encNat)

private theorem garblingSweepStep_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F} (valid : P.Valid) :
    ComputableInPolyTime (fun a : GarblingSweepStepInput => garblingSweepStep F a.1 a.2.1 a.2.2)
      garblingSweepStepEncoding (encList encBits) := by
  let p := id' (encIn := garblingSweepStepEncoding)
  let count := (length_list encLayoutCellData).comp p.fst'.snd'.snd'.fst'.fst'
  let v := binary_min_unary' count p.snd'.snd'
  let step := (garblingLocalLabel_polyTime valid).comp (p.fst'.prod (p.snd'.fst'.prod v))
  exact listSetWithInput encBits p.snd'.fst' v step

def garblingSweep (F : def_pairing) (p : GarblingSweepInput) : List (List Bool) :=
  p.2.foldl (garblingSweepStep F p.1) (garblingInitial p.1)

theorem garblingSweep_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F} (valid : P.Valid) :
    ComputableInPolyTime (garblingSweep F) garblingSweepEncoding (encList encBits) := by
  let ctx := fst decryptGarblingContextEncoding (encList encNat)
  let order := snd decryptGarblingContextEncoding (encList encNat)
  let count := (length_list encLayoutCellData).comp ctx.snd'.snd'.fst'.fst'
  let label := unary_add' (unary_mul' (const 2) ctx.fst'.snd') (const 1)
  let bound := unary_mul' count (unary_add' (unary_mul' (const 2) label) (const 1))
  let arg := fst (encProd decryptGarblingContextEncoding (encList encBits)) encNat
  let address := snd (encProd decryptGarblingContextEncoding (encList encBits)) encNat
  have step := (garblingSweepStep_polyTime valid).comp (arg.fst'.prod (arg.snd'.prod address))
  refine foldlWith_inv ctx order (garblingInitial_polyTime.comp ctx) step
    (fun p labels => labels.length = (decryptGarblingLayout p.1).1.length ∧
      ∀ a ∈ labels, a.length = ellM (decryptGarblingDraw p.1)) ?_ ?_ bound.polyBounded_length ?_
  · intro p
    refine ⟨List.length_map _, ?_⟩
    intro a mem
    obtain ⟨_, _, same⟩ := List.mem_map.mp mem
    rw [← same, List.length_replicate]
  · intro p labels address _ h
    refine ⟨(List.length_set ..).trans h.1, ?_⟩
    intro a mem
    rcases List.mem_or_eq_of_mem_set mem with old | updated
    · exact h.2 a old
    · rw [updated, garblingLocalLabel_length]
  · intro p labels h
    simp only [encUnary_apply, List.length_replicate, Function.comp_def]
    exact length_encList_le_mul encBits h.1.le
      (fun a ha => by simpa only [encBits_apply] using (h.2 a ha).le)

def garblingOutputBit (F : def_pairing) (p : DecryptGarblingContext) (labels : List (List Bool))
    (v : ℕ) : Bool :=
  let ell := decryptGarblingDraw p
  let mask := decryptGarblingScalar p v (65 * ellM ell)
  garblingColour ell (labels.getD v []) ^^ paddedDecryptReadBit F (decryptGarblingGroup p, mask)

private theorem garblingOutputBit_polyTime {F : def_pairing} {P : Theorem.PairingImplementation F} (valid : P.Valid) :
    ComputableInPolyTime (fun a : GarblingSweepStepInput =>
      garblingOutputBit F a.1 a.2.1 (min (decryptGarblingLayout a.1).1.length a.2.2))
      garblingSweepStepEncoding encBool := by
  let p := id' (encIn := garblingSweepStepEncoding)
  let count := (length_list encLayoutCellData).comp p.fst'.snd'.snd'.fst'.fst'
  let v := binary_min_unary' count p.snd'.snd'
  let ell := p.fst'.fst'.snd'
  let label := unary_add' (unary_mul' (const 2) ell) (const 1)
  let colour := garblingColour_polyTime ell (listGetDWithInput p.snd'.fst' v [])
  let mask := decryptGarblingScalar_polyTime p.fst' v (unary_mul' (const 65) label)
  let read := (paddedDecryptReadBit_polyTime valid).comp (p.fst'.snd'.fst'.prod mask)
  exact bool_xor.comp (colour.prod read)

abbrev PaddedDecryptGarblingInput := (Shape × ℕ) × DecryptGarblingData

abbrev paddedDecryptGarblingInputEncoding : PaddedDecryptGarblingInput ↪ List Bool :=
  encProd (encProd shapeEncoding encUnary) decryptGarblingDataEncoding

def paddedGarblingContext (C : Configuration) (p : PaddedDecryptGarblingInput) : DecryptGarblingContext :=
  let I := instanceOfShape p.1.1
  ((dimensions (C.matrixSide I), C.scalarTapeWidth I), p.2)

def paddedGarblingLabels (C : Configuration) (p : PaddedDecryptGarblingInput) : List (List Bool) :=
  let I := instanceOfShape p.1.1
  garblingSweep C.pairing (paddedGarblingContext C p, garblingOrder (C.matrixSide I))

def paddedGarblingRead (C : Configuration) (p : PaddedDecryptGarblingInput) (v : ℕ) : Bool :=
  let ctx := paddedGarblingContext C p
  garblingOutputBit C.pairing ctx (paddedGarblingLabels C p) (min (decryptGarblingLayout ctx).1.length v)

def paddedDecryptGarbling (C : Configuration) (p : PaddedDecryptGarblingInput) : List Bool :=
  (p.2.2.1.2.map (paddedGarblingRead C p)).take p.1.2

theorem paddedDecryptGarbling_polyTime (C : Configuration) (valid : C.Valid) :
    ComputableInPolyTime (paddedDecryptGarbling C) paddedDecryptGarblingInputEncoding encBits := by
  let p := id' (encIn := paddedDecryptGarblingInputEncoding)
  let shape := p.fst'.fst'
  let side := (computable_matrixSide C).comp shape
  have ctx : ComputableInPolyTime (paddedGarblingContext C) paddedDecryptGarblingInputEncoding
      decryptGarblingContextEncoding :=
    ((dimensions_polyTime.comp side).prod ((computable_drawBits C).comp shape)).prod p.snd'
  let schedule := garblingOrder_polyTime.comp side
  have labels : ComputableInPolyTime (paddedGarblingLabels C) paddedDecryptGarblingInputEncoding (encList encBits) :=
    (garblingSweep_polyTime valid.2.1).comp (ctx.prod schedule)
  let a := fst paddedDecryptGarblingInputEncoding encNat
  let v := snd paddedDecryptGarblingInputEncoding encNat
  have hRead := (garblingOutputBit_polyTime valid.2.1).comp ((ctx.comp a).prod ((labels.comp a).prod v))
  have read : ComputableInPolyTime (fun a : PaddedDecryptGarblingInput × ℕ => paddedGarblingRead C a.1 a.2)
      (encProd paddedDecryptGarblingInputEncoding encNat) encBool := hRead.of_enc_eq (fun _ => rfl)
  let out := mapToBitsWithInput (f := paddedGarblingRead C) p.snd'.snd'.fst'.snd' read
  exact bitsTakeWithInput out p.fst'.snd'

private theorem garblingLayoutLength {q n o : ℕ} (layout : Layout q n o) :
    (rawDecryptLayout layout).1.length = D q * siteCount q := by
  have h := congrArg List.length (paddedDecrypt_positionNumbers q)
  simpa only [rawDecryptLayout, List.length_map, List.length_range] using h

private theorem garblingReadLabel {q ell : ℕ} (a : Array (Label ell)) (size : a.size = D q * siteCount q)
    (v : Position q) :
    (a.toList.map List.ofFn).getD v.number.val [] = List.ofFn (a.getD v.number.val (fun _ => false)) := by
  have fit : v.number.val < a.size := by simpa only [size] using v.number.isLt
  have mapped : v.number.val < (a.toList.map List.ofFn).length := by
    simpa only [List.length_map, Array.length_toList] using fit
  rw [List.getD_eq_getElem _ _ mapped, List.getElem_map, Array.getElem_toList]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem fit, Option.getD_some]

private theorem garblingFold_eq {κ q n o ell : ℕ} {F : def_pairing} (G : EncodedGroup F κ)
    (layout : Layout q n o) (B : def_bits (2 * wB ell * F.elementLength .two κ))
    (powers : Site q → Scalar q ell → G.Word .target)
    (schedule : List (Position q)) (state : Array (Label ell)) (size : state.size = D q * siteCount q) :
    let nativeStep := fun (a : Array (Label ell)) v => a.setIfInBounds v.number.val
      (garblingNativeStep G layout (readGroupMatrix B) powers
        (fun u => a.getD u.number.val (fun _ => false)) v)
    schedule.foldl (fun labels v => garblingSweepStep F (decryptGarblingContextOf G layout B powers) labels v.number.val)
      (state.toList.map List.ofFn) = (schedule.foldl nativeStep state).toList.map List.ofFn := by
  intro nativeStep
  induction schedule generalizing state with
  | nil => rfl
  | cons v schedule ih =>
    have vFit : v.number.val ≤ (rawDecryptLayout layout).1.length := by
      rw [garblingLayoutLength]
      exact v.number.isLt.le
    have equation : garblingSweepStep F (decryptGarblingContextOf G layout B powers)
        (state.toList.map List.ofFn) v.number.val = (nativeStep state v).toList.map List.ofFn := by
      unfold garblingSweepStep
      change (state.toList.map List.ofFn).set (min (rawDecryptLayout layout).1.length v.number.val)
        (garblingLocalLabel F (decryptGarblingContextOf G layout B powers, state.toList.map List.ofFn,
          min (rawDecryptLayout layout).1.length v.number.val)) = _
      rw [Nat.min_eq_right vFit, garblingLocalLabel_eq G layout B powers v (state.toList.map List.ofFn)
        (fun u => state.getD u.number.val (fun _ => false)) (garblingReadLabel state size)]
      simp only [nativeStep, Array.toList_setIfInBounds, List.map_set]
    rw [List.foldl_cons, List.foldl_cons, equation]
    exact ih (nativeStep state v) (Array.size_setIfInBounds.trans size)

theorem garblingSweep_eq {κ q n o ell : ℕ} {F : def_pairing} (G : EncodedGroup F κ)
    (layout : Layout q n o) (B : def_bits (2 * wB ell * F.elementLength .two κ))
    (powers : Site q → Scalar q ell → G.Word .target) (v : Position q) :
    (garblingSweep F (decryptGarblingContextOf G layout B powers, garblingOrder (M q))).getD v.number.val [] =
      List.ofFn (evaluatePositions (fun _ => false)
        (garblingNativeStep G layout (readGroupMatrix B) powers) v) := by
  let ctx := decryptGarblingContextOf G layout B powers
  let zero : Label ell := fun _ => false
  let initial := Array.replicate (D q * siteCount q) zero
  let step := fun (a : Array (Label ell)) (u : Position q) => a.setIfInBounds u.number.val
    (garblingNativeStep G layout (readGroupMatrix B) powers (fun i => a.getD i.number.val zero) u)
  have initialEq : garblingInitial ctx = initial.toList.map List.ofFn := by
    change (rawDecryptLayout layout).1.map (Function.const LayoutCellData (List.replicate (ellM ell) false)) = _
    rw [List.map_const, garblingLayoutLength]
    simp only [initial, Array.toList_replicate, List.map_replicate, zero, List.ofFn_const]
  have initialSize : initial.size = D q * siteCount q := Array.size_replicate
  have size (schedule : List (Position q)) (a : Array (Label ell)) :
      (schedule.foldl step a).size = a.size := by
    induction schedule generalizing a with
    | nil => rfl
    | cons u tail ih =>
      rw [List.foldl_cons, ih]
      exact Array.size_setIfInBounds
  change (garblingSweep F (ctx, garblingOrder (M q))).getD v.number.val [] = _
  unfold garblingSweep
  simp only [garblingOrder_eq, List.foldl_map, initialEq]
  rw [garblingFold_eq G layout B powers (orderedPositions q) initial initialSize]
  exact garblingReadLabel ((orderedPositions q).foldl step initial)
    ((size _ initial).trans initialSize) v

private theorem garblingOutputMap_eq {κ q n o ell : ℕ} {F : def_pairing}
    (G : EncodedGroup F κ) (layout : Layout q n o)
    (B : def_bits (2 * wB ell * F.elementLength .two κ))
    (powers : Site q → Scalar q ell → G.Word .target) :
    let ctx := decryptGarblingContextOf G layout B powers
    ((rawDecryptLayout layout).2.map fun v =>
      garblingOutputBit F ctx (garblingSweep F (ctx, garblingOrder (M q)))
        (min (rawDecryptLayout layout).1.length v)) =
      List.ofFn (evalOpenedWords G layout (readGroupMatrix B) powers) := by
  intro ctx
  let known := evaluatePositions (fun _ => false) (garblingNativeStep G layout (readGroupMatrix B) powers)
  change ((List.ofFn fun i => (layout.output i).number.val).map _) = _
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let v := layout.output i
  change garblingOutputBit F ctx (garblingSweep F (ctx, garblingOrder (M q)))
    (min (rawDecryptLayout layout).1.length v.number.val) = _
  have vFit : v.number.val ≤ (rawDecryptLayout layout).1.length := by
    rw [garblingLayoutLength]
    exact v.number.isLt.le
  rw [Nat.min_eq_right vFit]
  unfold garblingOutputBit
  change (garblingColour ell ((garblingSweep F (ctx, garblingOrder (M q))).getD v.number.val []) ^^
    paddedDecryptReadBit F (G.paddedDecryptGroup, decryptGarblingScalar ctx v.number.val
      (scalarBandIndex (ellP := ell) .mask).val)) = _
  rw [garblingSweep_eq G layout B powers v, garblingColour_eq,
    decryptGarblingScalar_eq G layout B powers v .mask, paddedDecryptReadBit_eq]
  rfl

theorem paddedDecryptGarbling_eq (C : Configuration) (I : Instance) (o : ℕ)
    (G : EncodedGroup C.pairing (C.groupIndex I))
    (layout : Layout (C.gridLog I) I.messageWidth (routedArity o))
    (B : def_bits (2 * wB (C.scalarTapeWidth I) * C.pairing.elementLength .two (C.groupIndex I)))
    (powers : Site (C.gridLog I) → Scalar (C.gridLog I) (C.scalarTapeWidth I) → G.Word .target) :
    paddedDecryptGarbling C (((I.security, I.messageWidth, I.functionCap), o), G.paddedDecryptGroup,
      rawDecryptLayout layout, List.ofFn B, decryptGarblingTable (q := C.gridLog I) (ell := C.scalarTapeWidth I) (G := G) powers) =
      List.ofFn (truncateOutputs (o := o) (evalOpenedWords (ell := C.scalarTapeWidth I) G layout
        (readGroupMatrix (l := 2) (d := wB (C.scalarTapeWidth I))
          (w := C.pairing.elementLength .two (C.groupIndex I)) B) powers)) := by
  let p : PaddedDecryptGarblingInput := (((I.security, I.messageWidth, I.functionCap), o),
    G.paddedDecryptGroup, rawDecryptLayout layout, List.ofFn B, decryptGarblingTable (G := G) powers)
  let ctx := decryptGarblingContextOf (ell := C.scalarTapeWidth I) G layout B powers
  have caseOfShape : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  have hCtx : paddedGarblingContext C p = ctx := by
    unfold paddedGarblingContext p
    simp only [caseOfShape, dimensions_eq]
    rfl
  have hLabels : paddedGarblingLabels C p = garblingSweep C.pairing (ctx, garblingOrder (M (C.gridLog I))) := by
    unfold paddedGarblingLabels
    rw [hCtx]
    change garblingSweep C.pairing (ctx, garblingOrder (C.matrixSide (instanceOfShape
      (I.security, I.messageWidth, I.functionCap)))) = _
    rw [caseOfShape]
  have read (v : ℕ) : paddedGarblingRead C p v = garblingOutputBit C.pairing ctx
      (garblingSweep C.pairing (ctx, garblingOrder (M (C.gridLog I))))
      (min (rawDecryptLayout layout).1.length v) := by
    unfold paddedGarblingRead
    rw [hCtx, hLabels]
    rfl
  change paddedDecryptGarbling C p = _
  unfold paddedDecryptGarbling
  change (((rawDecryptLayout layout).2).map (paddedGarblingRead C p)).take o = _
  have mapped := funext read
  rw [mapped, garblingOutputMap_eq G layout B powers, truncateOutputs_toList]

end Obfuscation.FE1

end
