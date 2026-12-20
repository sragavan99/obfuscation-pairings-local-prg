module

public import Obfuscation.Lib.FE1.PaddedRootFormulaPorts
public import Obfuscation.Lib.FE1.PaddedDecryptLayout
public import Obfuscation.Lib.OpenPower.FormulaPrinterRequest
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
import Obfuscation.Lib.Routing.Incidence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
Checks uniform construction of the exact OpenPower formula request from a
parsed layout, public cell coordinates, and an encoded scalar bit index.
Outside Lean: cslib-frontier's list indexing, polynomial-time encodings,
and unary and binary arithmetic composition.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Routing Routing.NetworkTime ExpGarbling OpenPower Turing.MultiTapeTM ComputableInPolyTime

def rootFormulaPosition (ctx : RootFormulaContext) : ℕ := ctx.2.1 * ctx.1.2.1 + ctx.1.2.2

private theorem rootFormulaPosition_polyTime :
    ComputableInPolyTime rootFormulaPosition rootFormulaContextEncoding encUnary := by
  let p := id' (encIn := rootFormulaContextEncoding)
  exact unary_add' (unary_mul' p.snd'.fst' p.fst'.snd'.fst') p.fst'.snd'.snd'

abbrev RootFormulaGateInput := RootFormulaContext × (List ℕ × List Bool)

abbrev rootFormulaGateInputEncoding : RootFormulaGateInput ↪ List Bool :=
  encProd rootFormulaContextEncoding (encProd (encList encUnary) encBits)

def rawRootGateDescription (p : RootFormulaGateInput) : List ℕ :=
  let ctx := p.1
  let (args, table) := p.2
  let edges := numberedPredecessors ((ctx.1.1, ctx.1.2.1), rootFormulaPosition ctx)
  let operands := args.zipIdx.flatMap fun i =>
    rawRootFormulaPort (ctx, (args.length, i.2), edges.getD i.1 (0, 0))
  [3, ctx.2.1, ctx.2.2.2.1, args.length] ++ operands ++ table.map Bool.toNat

theorem computable_rawRootGateDescription :
    ComputableInPolyTime rawRootGateDescription rootFormulaGateInputEncoding (encList encNat) := by
  let input := rootFormulaGateInputEncoding
  let p := id' (encIn := input)
  let width := (length_list encUnary).comp p.snd'.fst'
  let entryEnc := encProd encUnary encUnary
  let w := fst input entryEnc
  let i := snd input entryEnc
  have domain := (w.fst'.fst'.fst'.prod w.fst'.fst'.snd'.fst').prod (rootFormulaPosition_polyTime.comp w.fst')
  have edges := numberedPredecessors_polyTime.comp domain
  have edge := listGetDWithInput edges i.fst' (0, 0)
  let operand (p : RootFormulaGateInput) (i : ℕ × ℕ) := rawRootFormulaPort
    (p.1, (p.2.1.length, i.2), (numberedPredecessors ((p.1.1.1, p.1.1.2.1),
      rootFormulaPosition p.1)).getD i.1 (0, 0))
  have port : ComputableInPolyTime (fun p => operand p.1 p.2) (encProd input entryEnc) (encList encNat) :=
    computable_rawRootFormulaPort.comp (w.fst'.prod (((width.comp w).prod i.snd').prod edge))
  have args := (zipIdx encUnary).comp p.snd'.fst'
  have operands := flatMapWithInput (f := operand) args port
  have table := mapWithInput (f := fun _ b => b.toNat) (bitsToList.comp p.snd'.snd')
    (unary_to_binary.comp (bool_toUnary.comp (snd input encBool)))
  have pieces := (listAppend encNat).comp (operands.prod table)
  exact cons' (const 3) (cons' (unary_to_binary.comp p.fst'.snd'.fst')
    (cons' (unary_to_binary.comp p.fst'.snd'.snd'.snd'.fst') (cons' (unary_to_binary.comp width) pieces)))

private theorem rawRootGateDescription_eq {q n ellP : ℕ} {v : Position q} (g : Gate v)
    (row : ℕ) (bit : Fin (ellM ellP)) :
    rawRootGateDescription (((bM q, siteCount q, v.site.val), v.track.number.val, row, bit.val, ellM ellP),
      ((Cell.gate g : Cell n v).asLayoutData).2.2) =
      (ScalarDescription.gate
        ⟨g.arity, g.arity_le, (fun i =>
          let edge := g.input i
          ⟨predecessorOffset v.site edge.position.site, edge.position.track, colourWord g.arity row i,
            padColumn edge.useIndex (otherColourCode (colourWord g.arity row) i) bit⟩), g.table⟩
        v.track bit : ScalarDescription q ellP n).code := by
  have number : rootFormulaPosition
      ((bM q, siteCount q, v.site.val), v.track.number.val, row, bit.val, ellM ellP) = v.number.val := rfl
  simp only [rawRootGateDescription, Cell.asLayoutData, List.length_ofFn, number, numberedPredecessors_eq,
    ScalarDescription.code, Function.comp_def, ← ofFn_val_eq_range, List.map_ofFn, List.finRange]
  have args : (List.ofFn fun i : Fin g.arity => (g.inputs i).val).zipIdx =
      List.ofFn fun i : Fin g.arity => ((g.inputs i).val, i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_zipIdx]
  rw [args]
  have ports : (List.ofFn fun i : Fin g.arity => rawRootFormulaPort
      (((bM q, siteCount q, v.site.val), v.track.number.val, row, bit.val, ellM ellP),
        (g.arity, i.val), ((predecessors v).map incidentData).getD (g.inputs i).val (0, 0))) =
      (List.ofFn fun i : Fin g.arity =>
        [(offsetCode (predecessorOffset v.site (g.input i).position.site)).val,
          (g.input i).position.track.number.val, (colourWord g.arity row i).toNat,
          (padColumn (g.input i).useIndex (otherColourCode (colourWord g.arity row) i) bit).val]) := by
    congr 1
    funext i
    have fit : (g.inputs i).val < ((predecessors v).map incidentData).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem fit, List.getElem_map, Option.getD_some]
    exact rawRootFormulaPort_eq g row v.track.number.val bit i
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def, ports, colourWord, pairingNatWord]
  rfl

abbrev RootFormulaDescriptionInput := RootFormulaContext × RawDecryptLayout × ℕ

abbrev rootFormulaDescriptionInputEncoding : RootFormulaDescriptionInput ↪ List Bool :=
  encProd rootFormulaContextEncoding (encProd RawDecryptLayoutEncoding encUnary)

def rawRootFormulaDescription (p : RootFormulaDescriptionInput) : List ℕ :=
  let ctx := p.1
  let number := rootFormulaPosition ctx
  let cell := p.2.1.1.getD number zeroCellData
  let tag := cell.1
  let track := ctx.2.1
  let row := ctx.2.2.1
  let bit := ctx.2.2.2.1
  if p.2.2 = 0 then
    if tag ≤ 1 then [1, (cell.2.2.2.getD 0 false).toNat, track, bit]
    else if tag = 2 then [2, cell.2.1, track, bit] else [0]
  else if p.2.2 = 1 then
    if tag = 3 ∧ row < 2 ^ cell.2.2.1.length then rawRootGateDescription (ctx, cell.2.2) else [0]
  else if p.2.1.2.any (fun output => output == number) then [4, track] else [0]

theorem computable_rawRootFormulaDescription :
    ComputableInPolyTime rawRootFormulaDescription rootFormulaDescriptionInputEncoding (encList encNat) := by
  let input := rootFormulaDescriptionInputEncoding
  let p := id' (encIn := input)
  let ctx := p.fst'
  let number := rootFormulaPosition_polyTime.comp ctx
  have cell := listGetDWithInput p.snd'.fst'.fst' number zeroCellData
  let tag := cell.fst'
  let track := unary_to_binary.comp ctx.snd'.fst'
  let row := unary_to_binary.comp ctx.snd'.snd'.fst'
  let bit := unary_to_binary.comp ctx.snd'.snd'.snd'.fst'
  let tail := cons' track (cons' bit (const []))
  have literal := unary_to_binary.comp (bool_toUnary.comp (bitsGetDWithInput cell.snd'.snd'.snd' (const 0) false))
  have source := (unary_le' tag (const 1)).ite (cons' (const 1) (cons' literal tail))
    ((unary_beq tag (const 2)).ite (cons' (const 2) (cons' cell.snd'.fst' tail)) (const [0]))
  have arity := (length_list encUnary).comp cell.snd'.snd'.fst'
  have live := bool_and.comp ((unary_beq tag (const 3)).prod (binary_lt' row (binary_two_pow.comp arity)))
  have gate := live.ite (computable_rawRootGateDescription.comp (ctx.prod cell.snd'.snd')) (const [0])
  let test (p : RootFormulaDescriptionInput) (output : ℕ) := output == rootFormulaPosition p.1
  have hTest : ComputableInPolyTime (fun p => test p.1 p.2) (encProd input encNat) encBool :=
    beq (snd input encNat) (unary_to_binary.comp (number.comp (fst input encNat)))
  have isOut := anyWithInput (test := test) p.snd'.fst'.snd' hTest
  have output := isOut.ite (cons' (const 4) (cons' track (const []))) (const [0])
  refine ((unary_beq p.snd'.snd' (const 0)).ite source
    ((unary_beq p.snd'.snd' (const 1)).ite gate output)).of_enc_eq ?_
  intro p
  simp [rawRootFormulaDescription, test, Function.comp_def, Bool.and_eq_true]

private theorem rawLayout_getCell {q n o : ℕ} (layout : Layout q n o) (v : Position q) :
    (rawDecryptLayout layout).1.getD v.number.val zeroCellData = (layout.cell v).asLayoutData := by
  have ordinals := paddedDecrypt_positionNumbers q
  have len : (positions q).length = D q * siteCount q := by
    simpa using congrArg List.length ordinals
  have fit : v.number.val < (positions q).length := by rw [len]; exact v.number.isLt
  have number : ((positions q)[v.number.val]).number.val = v.number.val := by
    have h := congrArg (fun xs : List ℕ => xs.getD v.number.val 0) ordinals
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, fit, v.number.isLt] using h
  have cell : (positions q)[v.number.val] = v := Position.number_injective (Fin.ext number)
  unfold rawDecryptLayout
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using fit), List.getElem_map,
    Option.getD_some, cell]

private theorem rawLayout_isOutput {q n o : ℕ} (layout : Layout q n o) (v : Position q) :
    (rawDecryptLayout layout).2.any (fun number => number == v.number.val) = isOutput layout v := by
  unfold isOutput rawDecryptLayout
  rw [List.ofFn_eq_map, List.any_map]
  congr 1
  funext i
  have eq : (layout.output i).number.val = v.number.val ↔ layout.output i = v :=
    ⟨fun h => Position.number_injective (Fin.ext h), fun h => h ▸ rfl⟩
  simp only [Function.comp_def, beq_eq_decide, eq]

def rawRootBand (labelWidth index : ℕ) : ℕ × ℕ × ℕ :=
  if index < labelWidth then (0, 0, index)
  else if index < 65 * labelWidth then (1, (index - labelWidth) / labelWidth, (index - labelWidth) % labelWidth)
  else (2, 0, 0)

private theorem rawRootBand_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawRootBand p.1 p.2) (encProd encUnary encUnary)
      (encProd encUnary (encProd encUnary encUnary)) := by
  let p := id' (encIn := encProd encUnary encUnary)
  have gate := computable_rootOrdinalPair p.fst' (unary_sub' p.snd' p.fst')
  let literal n := const (encIn := encProd encUnary encUnary) (encOut := encUnary) n
  have mask := (literal 2).prod ((literal 0).prod (literal 0))
  exact ((unary_lt' p.snd' p.fst').ite ((literal 0).prod ((literal 0).prod p.snd'))
    ((unary_lt' p.snd' (unary_mul' (const 65) p.fst')).ite ((literal 1).prod gate) mask)).of_enc_eq
    fun p => by simp [rawRootBand, rootOrdinalPair]

abbrev RootFormulaRequestInput := RootAdviceDimensions × RawDecryptLayout × (ℕ × ℕ) × ℕ

abbrev rootFormulaRequestInputEncoding : RootFormulaRequestInput ↪ List Bool :=
  encProd rootAdviceDimensionsEncoding (encProd RawDecryptLayoutEncoding (encProd (encProd encUnary encUnary) encUnary))

def rawRootFormulaRequest (p : RootFormulaRequestInput) : List Bool :=
  let d := p.1
  let cell := p.2.2.1
  let (scalar, bit) := rootOrdinalPair d.wordWidth p.2.2.2
  let labelWidth := ellM d.draw
  let (track, index) := rootOrdinalPair (wireScalars d.draw) scalar
  let (band, row, labelBit) := rawRootBand labelWidth index
  let address := (bM d.q, d.side * d.side, cell.1 * d.side + cell.2)
  let code := rawRootFormulaDescription ((address, track, row, labelBit, labelWidth), p.2.1, band)
  FormulaPrinter.encRequest ([d.q, d.draw, d.group, d.shares, d.messageWidth], scalar :: bit :: code)

theorem computable_rawRootFormulaRequest :
    ComputableInPolyTime rawRootFormulaRequest rootFormulaRequestInputEncoding encBits := by
  let p := id' (encIn := rootFormulaRequestInputEncoding)
  let d := p.fst'
  have shares := computable_rootAdviceShares.comp d
  have f := computable_rootOrdinalPair (computable_rootAdviceWordWidth.comp d) p.snd'.snd'.snd'
  have ell := unary_add' (unary_mul' (const 2) d.snd'.fst') (const 1)
  have width := unary_add' (unary_mul' (const 65) ell) (const 1)
  have s := computable_rootOrdinalPair width f.fst'
  have band := rawRootBand_polyTime.comp (ell.prod s.snd')
  let side := d.snd'.snd'.snd'.snd'.snd'.snd'
  let cell := p.snd'.snd'.fst'
  have address := (unary_mul' (const 2) d.fst').prod ((unary_mul' side side).prod
    (unary_add' (unary_mul' cell.fst' side) cell.snd'))
  have localBand := s.fst'.prod (band.snd'.fst'.prod (band.snd'.snd'.prod ell))
  have code := computable_rawRootFormulaDescription.comp ((address.prod localBand).prod (p.snd'.fst'.prod band.fst'))
  have dims := cons' d.fst' (cons' d.snd'.fst' (cons' d.snd'.snd'.fst'
    (cons' shares (cons' d.snd'.snd'.snd'.snd'.snd'.fst' (const [])))))
  refine (encoding_comp (dims.prod (cons' (unary_to_binary.comp f.fst')
    (cons' (unary_to_binary.comp f.snd') code)))).of_enc_eq ?_
  intro p
  simp only [rawRootFormulaRequest, FormulaPrinter.encRequest, Function.comp_apply, RootAdviceDimensions.q,
    RootAdviceDimensions.draw, RootAdviceDimensions.side, RootAdviceDimensions.group, RootAdviceDimensions.messageWidth]

theorem rawRootFormulaRequest_eq {q ellP W h S X o : ℕ} (layout : Layout q X o)
    (cell : Fin (M q) × Fin (M q)) (f : Fin (encodedBitCount q ellP W (h + 1))) :
    rawRootFormulaRequest ((q, ellP, W, h, S, X, M q), rawDecryptLayout layout,
      (cell.1.val, cell.2.val), f.val) =
      formulaRequest f.divNat (scalarDescription layout (gridSite cell.1 cell.2) f.divNat) f.modNat := by
  let site := gridSite cell.1 cell.2
  let s : Scalar q ellP := f.divNat
  let track := scalarTrack s
  let v : Position q := ⟨track, site⟩
  have hTrack : track.number.val = s.val / wireScalars ellP := congrArg Fin.val (Track.number_ofNumber s.divNat)
  have hPosition (a b : ℕ) : rootFormulaPosition
      ((bM q, siteCount q, site.val), track.number.val, a, b, ellM ellP) = v.number.val := rfl
  have hCell := rawLayout_getCell layout v
  have hOutput := rawLayout_isOutput layout v
  unfold rawRootFormulaRequest formulaRequest
  simp only [RootAdviceDimensions.wordWidth, RootAdviceDimensions.draw, RootAdviceDimensions.group,
    RootAdviceDimensions.shares, RootAdviceDimensions.shareIndex, RootAdviceDimensions.q,
    RootAdviceDimensions.side, RootAdviceDimensions.messageWidth, rootOrdinalPair, ← siteCount_eq]
  refine congrArg (fun code => FormulaPrinter.encRequest ([q, ellP, W, h + 1, X], s.val :: f.modNat.val :: code)) ?_
  change rawRootFormulaDescription (((bM q, siteCount q, site.val), s.val / wireScalars ellP,
      (rawRootBand (ellM ellP) s.modNat.val).2.1, (rawRootBand (ellM ellP) s.modNat.val).2.2,
      ellM ellP), rawDecryptLayout layout, (rawRootBand (ellM ellP) s.modNat.val).1) =
    (scalarDescription layout site s).code
  rw [← hTrack]
  unfold scalarDescription scalarBand scalarBandOfOrdinal rawRootBand
  by_cases source : s.modNat.val < ellM ellP
  · simp only [dite_true, ite_true, rawRootFormulaDescription, hPosition, hCell, source]
    cases layout.cell v <;> rfl
  · simp only [source, dite_false, ite_false]
    by_cases gate : s.modNat.val < 65 * ellM ellP
    · simp only [gate, dite_true, ite_true, rawRootFormulaDescription, hPosition, hCell, Nat.one_ne_zero,
        ite_false]
      cases cell : layout.cell v with
      | zero => rfl
      | const b => rfl
      | input i => rfl
      | gate g =>
        simp only [Cell.asLayoutData, List.length_ofFn, true_and]
        let j : Fin (64 * ellM ellP) := ⟨s.modNat.val - ellM ellP, by omega⟩
        by_cases active : (s.modNat.val - ellM ellP) / ellM ellP < 2 ^ g.arity
        · simp only [Fin.divNat, Fin.val_mk, active, ite_true]
          exact rawRootGateDescription_eq (n := X) (ellP := ellP) g j.divNat.val j.modNat
        · simp only [Fin.divNat, Fin.val_mk, active, ite_false, ScalarDescription.code]
    · simp only [gate, dite_false, ite_false, rawRootFormulaDescription, hPosition, hOutput]
      cases isOutput layout v <;> rfl

end Obfuscation.FE1.PublicWorkNetwork

end
