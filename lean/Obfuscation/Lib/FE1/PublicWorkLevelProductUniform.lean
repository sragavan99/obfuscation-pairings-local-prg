module

public import Obfuscation.Lib.FE1.PublicWorkLevelProductPrinter
public import Obfuscation.Lib.FE1.PublicWorkLevelGroup
import Obfuscation.Lib.FE1.PublicWorkQuadJobInputs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
Outside Lean: cslib-frontier's polynomial-time arithmetic, `mapWithInput`,
`listGetDWithInput`, and `optionGetDWithInput`.
Checks polynomial-time printing of the base products and the two lists of
register words for one level, including selection of the root share.
-/

@[expose] public section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib Cslib.Circuits Compiler Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool} {shape : α → Shape} {level : α → RawLevel}
  {isRoot : α → Bool} {n off on width : α → ℕ} {extras : α → List (List ℕ)}

theorem computable_rawBaseFirstJobs (C : Configuration)
    (hShape : ComputableInPolyTime shape enc shapeEncoding)
    (hLevel : ComputableInPolyTime level enc rawLevelEncoding)
    (hRoot : ComputableInPolyTime isRoot enc encBool) :
    ComputableInPolyTime (fun a => rawBaseFirstJobs C (instanceOfShape (shape a)) (level a) (isRoot a))
      enc encUnary := by
  have hBlocks := unary_add' (unary_mul' ((computable_shares C).comp hShape)
    ((computable_extendedWidth C).comp hShape)) (const 1)
  have hCount := (length_list rawProductEncoding).comp hLevel.snd'.fst'
  exact hRoot.ite (unary_mul' hBlocks (unary_max.comp ((const 3).prod hCount))) hCount

theorem computable_levelProductScalarWidth (C : Configuration) (valid : C.Valid)
    (hShape : ComputableInPolyTime shape enc shapeEncoding) :
    ComputableInPolyTime (fun a => C.pairing.scalarLength (C.groupIndex (instanceOfShape (shape a))))
      enc encUnary :=
  (computable_pairingWidths valid.2.1).2.1.comp ((computable_groupIndex C).comp hShape)

theorem computable_rawLevelProductsWidth (C : Configuration) (valid : C.Valid)
    (hShape : ComputableInPolyTime shape enc shapeEncoding)
    (hLevel : ComputableInPolyTime level enc rawLevelEncoding)
    (hRoot : ComputableInPolyTime isRoot enc encBool)
    (hN : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime
      (fun a => rawLevelProductsWidth C (instanceOfShape (shape a)) (level a) (isRoot a) (n a))
      enc encNat := by
  have hCount := unary_add' (computable_rawBaseFirstJobs C hShape hLevel hRoot)
    ((length_list (encSilentOption rawProductEncoding)).comp hLevel.snd'.snd'.fst')
  exact binary_add' hN (unary_to_binary.comp (unary_mul' hCount
    (computable_levelProductScalarWidth C valid hShape)))

private theorem computable_wireGetD {wires : α → List ℕ} {j : α → ℕ}
    (hWires : ComputableInPolyTime wires enc (encList encNat))
    (hIndex : ComputableInPolyTime j enc encUnary)
    (hOff : ComputableInPolyTime off enc encNat) :
    ComputableInPolyTime (fun a => (wires a).getD (j a) (off a)) enc encNat := by
  refine ((unary_lt' hIndex ((length_list encNat).comp hWires)).ite
    (listGetDWithInput hWires hIndex 0) hOff).of_enc_eq ?_
  intro a
  apply congrArg encNat
  by_cases h : j a < (wires a).length
  · simp only [Function.comp_apply, h, decide_true, ite_true]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  · simp [Function.comp_apply, h, List.getD_eq_getElem?_getD]

private theorem computable_rawRootFactor {shares : α → List ℕ} {block : α → ℕ}
    (hOff : ComputableInPolyTime off enc encNat) (hOn : ComputableInPolyTime on enc encNat)
    (hShares : ComputableInPolyTime shares enc (encList encNat))
    (hBlock : ComputableInPolyTime block enc encUnary) :
    ComputableInPolyTime (fun a => rawRootFactor (off a) (on a) (shares a) (block a))
      enc encNat :=
  ((unary_beq hBlock (const 0)).ite hOn
    (computable_wireGetD hShares (unary_sub' hBlock (const 1)) hOff)).of_enc_eq (fun a => by
      simp only [rawRootFactor, beq_iff_eq])

private theorem computable_rawFirstJobData {shares : α → List ℕ} {j : α → ℕ}
    (hLevel : ComputableInPolyTime level enc rawLevelEncoding)
    (hRoot : ComputableInPolyTime isRoot enc encBool)
    (hOff : ComputableInPolyTime off enc encNat) (hOn : ComputableInPolyTime on enc encNat)
    (hShares : ComputableInPolyTime shares enc (encList encNat))
    (hJ : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => rawFirstJobData (level a) (isRoot a) (off a) (on a) (shares a) (j a))
      enc (encProd rawProductEncoding encNat) := by
  have first := hLevel.snd'.fst'
  have width := unary_max.comp ((const 3).prod ((length_list rawProductEncoding).comp first))
  exact hRoot.ite
    ((listGetDWithInput first (unary_mod' hJ width) (false, [])).prod
      (computable_rawRootFactor hOff hOn hShares (unary_div' hJ width)))
    ((listGetDWithInput first hJ (false, [])).prod hOn)

private theorem computable_rawSecondJobData {j : α → ℕ}
    (hLevel : ComputableInPolyTime level enc rawLevelEncoding)
    (hJ : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => rawSecondJobData (level a) (j a)) enc rawProductEncoding :=
  optionGetDWithInput (listGetDWithInput hLevel.snd'.snd'.fst' hJ none) (const (false, []))

private theorem computable_rawActiveProductJob (Q : ProductCircuits)
    {scalarCode : α → RawCode} {active : α → ℕ} {pointer : α → RawPointer → RawPointerWire}
    {data : α → RawProduct}
    (hCode : ComputableInPolyTime scalarCode enc Boolean.encCode)
    (hOff : ComputableInPolyTime off enc encNat) (hOn : ComputableInPolyTime on enc encNat)
    (hActive : ComputableInPolyTime active enc encNat)
    (hPointer : ComputableInPolyTime (fun p : α × RawPointer => pointer p.1 p.2)
      (encProd enc rawPointerEncoding) rawPointerWireEncoding)
    (hData : ComputableInPolyTime data enc rawProductEncoding) :
    ComputableInPolyTime
      (fun a => rawActiveProductJob Q (scalarCode a) (off a) (on a) (active a) (pointer a) (data a))
      enc rawStepEncoding :=
  (computable_scalarProductRawJob Q).comp
    ((hOff.prod (hOn.prod (hData.fst'.ite hActive hOff))).prod
      (hCode.prod (mapWithInput hData.snd' hPointer)))

theorem computable_rawLevelProducts (Q : ProductCircuits) (C : Configuration)
    {scalarCode : α → RawCode} {shares : α → List ℕ} {pointer : α → RawPointer → RawPointerWire}
    (hShape : ComputableInPolyTime shape enc shapeEncoding)
    (hLevel : ComputableInPolyTime level enc rawLevelEncoding)
    (hRoot : ComputableInPolyTime isRoot enc encBool)
    (hCode : ComputableInPolyTime scalarCode enc Boolean.encCode)
    (hOff : ComputableInPolyTime off enc encNat) (hOn : ComputableInPolyTime on enc encNat)
    (hShares : ComputableInPolyTime shares enc (encList encNat))
    (hPointer : ComputableInPolyTime (fun p : α × RawPointer => pointer p.1 p.2)
      (encProd enc rawPointerEncoding) rawPointerWireEncoding) :
    ComputableInPolyTime (fun a => rawLevelProducts Q C (instanceOfShape (shape a)) (level a)
      (isRoot a) (scalarCode a) (off a) (on a) (shares a) (pointer a)) enc (encList rawStepEncoding) := by
  let outer := fst enc encUnary
  let j := snd enc encUnary
  let ctx := fst (encProd enc encUnary) rawPointerEncoding
  have hPoint := hPointer.comp (ctx.fst'.prod (snd (encProd enc encUnary) rawPointerEncoding))
  have hFirst := computable_rawFirstJobData (hLevel.comp outer) (hRoot.comp outer)
    (hOff.comp outer) (hOn.comp outer) (hShares.comp outer) j
  have hSecond := computable_rawSecondJobData (hLevel.comp outer) j
  exact listAppend'
    (mapWithInput (range.comp (computable_rawBaseFirstJobs C hShape hLevel hRoot))
      (computable_rawActiveProductJob Q (hCode.comp outer) (hOff.comp outer) (hOn.comp outer)
        hFirst.snd' hPoint hFirst.fst'))
    (mapWithInput (range.comp ((length_list (encSilentOption rawProductEncoding)).comp hLevel.snd'.snd'.fst'))
      (computable_rawActiveProductJob Q (hCode.comp outer) (hOff.comp outer) (hOn.comp outer)
        (hOn.comp outer) hPoint hSecond))

private theorem computable_scalarRefMap {bits origin baseCount baseSize : α → ℕ}
    (hN : ComputableInPolyTime n enc encNat) (hOff : ComputableInPolyTime off enc encNat)
    (hBits : ComputableInPolyTime bits enc encUnary)
    (hOrigin : ComputableInPolyTime origin enc encUnary)
    (hBaseCount : ComputableInPolyTime baseCount enc encUnary)
    (hBaseSize : ComputableInPolyTime baseSize enc encUnary)
    (hWidth : ComputableInPolyTime width enc encUnary)
    (hExtras : ComputableInPolyTime extras enc rawScalarRefsEncoding) :
    ComputableInPolyTime (fun a => (List.range (width a)).map fun j =>
      (List.range (bits a)).map fun b =>
        if j < baseCount a then n a + (origin a + j) * bits a + b
        else ((extras a).getD (j - baseSize a) []).getD b (off a)) enc rawScalarRefsEncoding := by
  let outer := fst enc encUnary
  let j := snd enc encUnary
  let row := fst (encProd enc encUnary) encUnary
  let b := snd (encProd enc encUnary) encUnary
  let input := outer.comp row
  have hBase := (binary_add' ((hN.comp outer)) (unary_to_binary.comp
    (unary_mul' (unary_add' (hOrigin.comp outer) j) (hBits.comp outer)))).comp row
  have hExtra := (listGetDWithInput (hExtras.comp outer) (unary_sub' j (hBaseSize.comp outer)) []).comp row
  have hBranch := (unary_lt' j (hBaseCount.comp outer)).comp row
  have hCell := ite_decide hBranch (binary_add' hBase (unary_to_binary.comp b))
    (computable_wireGetD hExtra b (hOff.comp input))
  exact mapWithInput (range.comp hWidth) (mapWithInput (range.comp (hBits.comp outer)) hCell)

theorem computable_rawFirstScalarRefs (C : Configuration) (valid : C.Valid)
    (hShape : ComputableInPolyTime shape enc shapeEncoding)
    (hLevel : ComputableInPolyTime level enc rawLevelEncoding)
    (hRoot : ComputableInPolyTime isRoot enc encBool)
    (hN : ComputableInPolyTime n enc encNat) (hOff : ComputableInPolyTime off enc encNat)
    (hWidth : ComputableInPolyTime width enc encUnary)
    (hExtras : ComputableInPolyTime extras enc rawScalarRefsEncoding) :
    ComputableInPolyTime (fun a => rawFirstScalarRefs C (instanceOfShape (shape a)) (level a)
      (isRoot a) (n a) (off a) (width a) (extras a)) enc rawScalarRefsEncoding := by
  apply (computable_scalarRefMap hN hOff (computable_levelProductScalarWidth C valid hShape) (const 0)
    (computable_rawBaseFirstJobs C hShape hLevel hRoot)
    ((length_list rawProductEncoding).comp hLevel.snd'.fst') hWidth hExtras).of_enc_eq
  intro a
  simp only [rawFirstScalarRefs, Nat.zero_add, Function.comp_apply]

theorem computable_rawSecondScalarRefs (C : Configuration) (valid : C.Valid)
    (hShape : ComputableInPolyTime shape enc shapeEncoding)
    (hLevel : ComputableInPolyTime level enc rawLevelEncoding)
    (hRoot : ComputableInPolyTime isRoot enc encBool)
    (hN : ComputableInPolyTime n enc encNat) (hOff : ComputableInPolyTime off enc encNat)
    (hWidth : ComputableInPolyTime width enc encUnary)
    (hExtras : ComputableInPolyTime extras enc rawScalarRefsEncoding) :
    ComputableInPolyTime (fun a => rawSecondScalarRefs C (instanceOfShape (shape a)) (level a)
      (isRoot a) (n a) (off a) (width a) (extras a)) enc rawScalarRefsEncoding := by
  have hSize := (length_list (encSilentOption rawProductEncoding)).comp hLevel.snd'.snd'.fst'
  exact computable_scalarRefMap hN hOff (computable_levelProductScalarWidth C valid hShape)
    (computable_rawBaseFirstJobs C hShape hLevel hRoot) hSize hSize hWidth hExtras

theorem computable_levelBitReduction (C : Configuration) (valid : C.Valid) (R : ScalarFamily)
    (hR : ComputableInPolyTime (fun a => (R a).code) ScalarArithmetic.parameterEncoding Boolean.encCode) :
    ComputableInPolyTime (fun p : PrinterInput => (scalarBitCircuit R (groupFromLevelWord C p)).code)
      printerEncoding Boolean.encCode := by
  have shape := fst shapeEncoding encBits
  have index := (computable_groupIndex C).comp shape
  have scalar := (computable_pairingWidths valid.2.1).2.1.comp index
  have order := EncodedGroup.computable_order valid.2.1 index
    (computable_groupFromLevelWord_description C valid)
  exact hR.comp ((const 1 (encOut := encUnary)).prod
    ((const 0 (encOut := encUnary)).prod (scalar.prod order)))

end Obfuscation.FE1.PublicWorkNetwork

end
