module

public import Obfuscation.Lib.FE1.PaddedRootAdviceValue
public import Obfuscation.Lib.FE1.PaddedRootPatternWires
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
Outside Lean: cslib-frontier's fixed-list map composition, unary arithmetic and
signed integer conversion, and Mathlib's `finProdFinEquiv_apply_val`.
Checks the instance-uniform list of advice terms for one template, with exact wiring addresses,
root ordinal, input-share block and truth table.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open Cslib ExpGarbling LocalVariables OpenPower Sharing Routing Turing.MultiTapeTM ComputableInPolyTime

abbrev RootTemplateContext := RootAdviceDimensions × RawDecryptLayout × (ℕ × ℕ)
abbrev rootTemplateContextEncoding : RootTemplateContext ↪ List Bool :=
  encProd rootAdviceDimensionsEncoding (encProd RawDecryptLayoutEncoding (encProd encUnary encUnary))

abbrev RootTemplateInputBlock := RootTemplateContext × ℕ
abbrev rootTemplateInputBlockEncoding : RootTemplateInputBlock ↪ List Bool :=
  encProd rootTemplateContextEncoding encUnary

def rawRootTemplateInputBlock (p : RootTemplateInputBlock) : ℕ :=
  (rawRootEmissionMiddle (p.1, rawRootEmissionAt p.1.1 p.2)).1

theorem computable_rawRootTemplateInputBlock :
    ComputableInPolyTime rawRootTemplateInputBlock rootTemplateInputBlockEncoding encUnary := by
  let p := id' (encIn := rootTemplateInputBlockEncoding)
  have emission := computable_rawRootEmissionAt.comp (p.fst'.fst'.prod p.snd')
  exact (computable_rawRootEmissionMiddle.comp (p.fst'.prod emission)).fst'

theorem rawRootTemplateInputBlock_eq {q ell W h S X o : ℕ} (layout : Layout q X o)
    (sharing : SharingPublic q ell W h S (X + NB ell)) (hs : sharingForLayout S layout = some sharing)
    (cell : SharingCell (Routing.M q)) (emission : Emission q ell W h S) :
    rawRootTemplateInputBlock (((q, ell, W, h, S, X, Routing.M q), rawDecryptLayout layout, (cell.1.val, cell.2.val)),
      (templateOrdinal q ell W h S (.inl emission)).val) =
        (templateInputRead sharing cell (.inl emission)).elim 0 (fun i => (finProdFinEquiv i).val + 1) := by
  change (rawRootEmissionMiddle (((q, ell, W, h, S, X, Routing.M q), rawDecryptLayout layout,
    (cell.1.val, cell.2.val)), rawRootEmissionAt (q, ell, W, h, S, X, Routing.M q)
      (emissionOrdinal _ _ _ _ _ emission).val)).1 = _
  rw [rawRootEmissionAt_eq, rawRootEmissionMiddle_eq layout sharing hs]
  exact nativeRootEmissionInput_eq sharing cell emission

abbrev RootTemplateValueInput := RootTemplateContext × ℕ × Bool × List Bool
abbrev rootTemplateValueInputEncoding : RootTemplateValueInput ↪ List Bool :=
  encProd rootTemplateContextEncoding (encProd encUnary (encProd encBool encBits))

def rawRootTemplateValue (p : RootTemplateValueInput) : ℤ :=
  let d := p.1.1
  let (ordinal, beta, bits) := p.2
  let reads := (rawRootTemplateSlots d ordinal, bits)
  let emission := rawRootEmissionAt d ordinal
  let middle := rawRootEmissionMiddle (p.1, emission)
  (if decide (ordinal < d.emitted) then rawRootEmissionBit ((d, emission), middle, beta, reads)
    else rawRootMaskTemplateBit d ordinal reads).toNat

theorem computable_rawRootTemplateValue :
    ComputableInPolyTime rawRootTemplateValue rootTemplateValueInputEncoding encIntBin := by
  let p := id' (encIn := rootTemplateValueInputEncoding)
  let d := p.fst'.fst'
  let ordinal := p.snd'.fst'
  have slots := computable_rawRootTemplateSlots.comp (d.prod ordinal)
  have reads := slots.prod p.snd'.snd'.snd'
  have emission := computable_rawRootEmissionAt.comp (d.prod ordinal)
  have middle := computable_rawRootEmissionMiddle.comp (p.fst'.prod emission)
  have emitted := computable_rawRootEmissionBit.comp ((d.prod emission).prod
    (middle.prod (p.snd'.snd'.fst'.prod reads)))
  have mask := computable_rawRootMaskTemplateBit.comp ((d.prod ordinal).prod reads)
  exact intBin_natCast_unary.comp (bool_toUnary.comp
    ((unary_lt' ordinal (computable_rootAdviceEmitted.comp d)).ite' emitted mask))

theorem rawRootTemplateValue_eq {q ell W h S X o : ℕ} (layout : Layout q X o)
    (sharing : SharingPublic q ell W h S (X + NB ell)) (hs : sharingForLayout S layout = some sharing)
    (cell : SharingCell (Routing.M q)) (template : Template q ell W h S) (beta : Bool) (bits : def_bits 6) :
    rawRootTemplateValue (((q, ell, W, h, S, X, Routing.M q), rawDecryptLayout layout, (cell.1.val, cell.2.val)),
      (templateOrdinal _ _ _ _ _ template).val, beta, List.ofFn bits) =
      terminalPatternValueOnBits sharing cell template beta bits := by
  cases template with
  | inl emission =>
    unfold rawRootTemplateValue
    dsimp only [Prod.fst, Prod.snd]
    change (↑((if decide ((emissionOrdinal q ell W h S emission).val < emittedTemplates q ell W h S) then
      rawRootEmissionBit (((q, ell, W, h, S, X, Routing.M q), rawRootEmissionAt (q, ell, W, h, S, X, Routing.M q)
        (emissionOrdinal _ _ _ _ _ emission).val), _, beta,
        rawRootTemplateSlots (q, ell, W, h, S, X, Routing.M q) (templateOrdinal _ _ _ _ _ (.inl emission)).val,
        List.ofFn bits) else _).toNat) : ℤ) = _
    rw [ite_eq_left (decide_eq_true (emissionOrdinal _ _ _ _ _ emission).isLt)]
    have middle := rawRootEmissionMiddle_eq layout sharing hs cell emission
    have decoded := rawRootEmissionAt_eq (X := X) emission
    rw [decoded]
    have same : rawRootEmissionMiddle (((q, ell, W, h, S, X, Routing.M q), rawDecryptLayout layout,
        (cell.1.val, cell.2.val)), rawRootEmissionAt (q, ell, W, h, S, X, Routing.M q)
          (templateOrdinal q ell W h S (.inl emission)).val) = nativeRootEmissionMiddle sharing cell emission := by
      change rawRootEmissionMiddle (_, rawRootEmissionAt (q, ell, W, h, S, X, Routing.M q)
        (emissionOrdinal _ _ _ _ _ emission).val) = _
      rw [decoded, middle]
    rw [same]
    exact rawRootEmissionBit_eq sharing cell emission beta bits
  | inr raw =>
    unfold rawRootTemplateValue
    dsimp only [Prod.fst, Prod.snd]
    let E := emittedTemplates q ell W h S
    change (↑(Bool.toNat (if decide (E + (finProdFinEquiv raw).val < E) then _ else _)) : ℤ) = _
    have no : ¬E + (finProdFinEquiv raw).val < E := Nat.not_lt_of_ge (Nat.le_add_right ..)
    rw [decide_eq_false no, ite_eq_right Bool.false_ne_true]
    exact rawRootMaskTemplateBit_eq (X := X) sharing cell raw beta bits

def rawRootTemplatePatternTable (ctx : RootTemplateContext) (ordinal : ℕ) (beta : Bool) : List ℤ :=
  List.ofFn fun i : Fin (2 ^ 6) =>
    rawRootTemplateValue (ctx, ordinal, beta, List.ofFn ((BitString.equivFin 6).symm i))

abbrev RootTemplatePatternTableInput := RootTemplateContext × ℕ × Bool
abbrev rootTemplatePatternTableInputEncoding : RootTemplatePatternTableInput ↪ List Bool :=
  encProd rootTemplateContextEncoding (encProd encUnary encBool)

theorem computable_rawRootTemplatePatternTable :
    ComputableInPolyTime (fun p : RootTemplatePatternTableInput => rawRootTemplatePatternTable p.1 p.2.1 p.2.2)
      rootTemplatePatternTableInputEncoding (encList encIntBin) := by
  let p := id' (encIn := rootTemplatePatternTableInputEncoding)
  have evaluate (i : Fin (2 ^ 6)) := computable_rawRootTemplateValue.comp (p.fst'.prod
    (p.snd'.fst'.prod (p.snd'.snd'.prod (const (List.ofFn ((BitString.equivFin 6).symm i))))))
  refine (mapConst (List.finRange (2 ^ 6)) (fun i _ => evaluate i)).of_enc_eq ?_
  intro p
  simp only [rawRootTemplatePatternTable, List.finRange, List.map_ofFn]
  rfl

theorem rawRootTemplatePatternTable_eq {q ell W h S X o : ℕ} (layout : Layout q X o)
    (sharing : SharingPublic q ell W h S (X + NB ell)) (hs : sharingForLayout S layout = some sharing)
    (cell : SharingCell (Routing.M q)) (template : Template q ell W h S) (beta : Bool) :
    rawRootTemplatePatternTable ((q, ell, W, h, S, X, Routing.M q), rawDecryptLayout layout,
      (cell.1.val, cell.2.val)) (templateOrdinal _ _ _ _ _ template).val beta =
      List.ofFn fun i : Fin (2 ^ 6) => terminalPatternValueOnBits sharing cell template beta ((BitString.equivFin 6).symm i) := by
  apply congrArg List.ofFn
  funext i
  exact rawRootTemplateValue_eq layout sharing hs cell template beta ((BitString.equivFin 6).symm i)

abbrev RootTermsForTemplateInput := (Shape × RawDecryptLayout × (ℕ × ℕ)) × ℕ × ℕ × Bool × ℤ
abbrev rootTermsForTemplateInputEncoding : RootTermsForTemplateInput ↪ List Bool :=
  encProd (encProd shapeEncoding (encProd RawDecryptLayoutEncoding (encProd encUnary encUnary)))
    (encProd encUnary (encProd encUnary (encProd encBool encIntBin)))

def rawRootTermForPattern (C : Configuration) (pattern : RootPattern C.generator.arity)
    (p : RootTermsForTemplateInput) : TerminalRootTerm :=
  let (shape, layout, cell) := p.1
  let (ordinal, block, beta, weight) := p.2
  let d := rootAdviceDimensions C shape
  let root := ordinal * 2 ^ (6 * C.generator.arity) + (BitString.equivFin _ pattern).val
  ((root, block), weight, rawRootPatternWires C pattern (shape, ordinal, cell.1),
    rawRootTemplatePatternTable (d, layout, cell) ordinal beta)

theorem computable_rawRootTermForPattern (C : Configuration) (pattern : RootPattern C.generator.arity) :
    ComputableInPolyTime (rawRootTermForPattern C pattern) rootTermsForTemplateInputEncoding TerminalRootTermEncoding := by
  let p := id' (encIn := rootTermsForTemplateInputEncoding)
  let shape := p.fst'.fst'
  let ordinal := p.snd'.fst'
  let d := (computable_rootAdviceDimensions C).comp shape
  let root := unary_add' (unary_mul' ordinal (const (2 ^ (6 * C.generator.arity))))
    (const ((BitString.equivFin _ pattern).val))
  let wires := (computable_rawRootPatternWires C pattern).comp (shape.prod (ordinal.prod p.fst'.snd'.snd'.fst'))
  let table := computable_rawRootTemplatePatternTable.comp ((d.prod p.fst'.snd').prod
    (ordinal.prod p.snd'.snd'.snd'.fst'))
  exact (root.prod p.snd'.snd'.fst').prod (p.snd'.snd'.snd'.snd'.prod (wires.prod table))

def rawRootTermsForTemplate (C : Configuration) (p : RootTermsForTemplateInput) : List TerminalRootTerm :=
  (Finset.univ : Finset (RootPattern C.generator.arity)).toList.map fun pattern => rawRootTermForPattern C pattern p

theorem computable_rawRootTermsForTemplate (C : Configuration) :
    ComputableInPolyTime (rawRootTermsForTemplate C) rootTermsForTemplateInputEncoding (encList TerminalRootTermEncoding) :=
  mapConst _ (fun pattern _ => computable_rawRootTermForPattern C pattern)

theorem rawRootTermsForTemplate_eq (C : Configuration) (I : Instance) {o : ℕ}
    (layout : Routing.Layout (C.gridLog I) I.messageWidth o)
    (sharing : PublicPlan.SharingData (C := C) (I := I)) (hs : sharingForLayout (C.formulaBound I) layout = some sharing)
    (cell : SharingCell (C.matrixSide I)) (template : TerminalTemplate C I) (block : ℕ) (beta : Bool) (weight : ℤ) :
    rawRootTermsForTemplate C (((I.security, I.messageWidth, I.functionCap), rawDecryptLayout layout,
      (cell.1.val, cell.2.val)), (templateOrdinal _ _ _ _ _ template).val, block, beta, weight) =
      terminalTermsForTemplate sharing cell template block beta weight := by
  unfold rawRootTermsForTemplate terminalTermsForTemplate
  apply List.map_congr_left
  intro pattern _
  unfold rawRootTermForPattern terminalPatternAdvice
  dsimp only [Prod.fst, Prod.snd]
  rw [rawRootPatternWires_eq C I]
  have rootEq : (rootOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
      (C.formulaBound I) C.generator.arity (template, pattern)).val =
        (templateOrdinal _ _ _ _ _ template).val * 2 ^ (6 * C.generator.arity) + (BitString.equivFin _ pattern).val := by
    change (finProdFinEquiv (templateOrdinal _ _ _ _ _ template, BitString.equivFin _ pattern)).val = _
    rw [finProdFinEquiv_apply_val]
    change (BitString.equivFin _ pattern).val + 2 ^ (6 * C.generator.arity) *
      (templateOrdinal _ _ _ _ _ template).val = _
    rw [Nat.add_comm, Nat.mul_comm (2 ^ (6 * C.generator.arity))]
  rw [rootEq]
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold rootAdviceDimensions
  dsimp only [Prod.fst, Prod.snd]
  rw [hI, rawRootTemplatePatternTable_eq layout sharing hs cell template beta]

end Obfuscation.FE1.PublicWorkNetwork

end
