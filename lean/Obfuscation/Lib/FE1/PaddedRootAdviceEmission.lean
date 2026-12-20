module

public import Obfuscation.Lib.FE1.PaddedRootAdviceFactors
public import Obfuscation.Lib.FE1.PaddedRootFormulaRequest
public import Obfuscation.Lib.OpenPower.FormulaPrinter
import Mathlib.Tactic.FinCases

/-!
Outside Lean: cslib-frontier's Boolean and option composition laws and
signed integer casting, and Mathlib's finite and binary-field arithmetic.
Checks the formula-dependent input block and emitted truth-table bit of a live root column.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open ExpGarbling LocalVariables OpenPower OpenPower.FormulaPrinter Sharing Routing
open Turing.MultiTapeTM ComputableInPolyTime

def nativeRootMiddleInput {q ell W h X : ℕ} (u : Fin (h + 1)) (t : Fin (JLoc q ell W + 1))
    (atom : FormulaAtom (variableCount q ell W (h + 1) X)) : Option (Fin (h + 1) × Fin X) :=
  match atom with
  | .constant _ => none
  | .variable i =>
    let entry := variableEquiv q ell W (h + 1) X i
    if t = middlePosition entry then entry.elim (fun x => some (u, x)) (fun _ => none) else none

theorem nativeRootMiddleAction_block {q ell W h S X : ℕ} (u : Fin (h + 1)) (t : Fin (JLoc q ell W + 1))
    (atom : FormulaAtom (variableCount q ell W (h + 1) X)) :
    (nativeRootMiddleAction (S := S) u t atom).1 =
      (nativeRootMiddleInput u t atom).elim 0 (fun i => (finProdFinEquiv i).val + 1) := by
  cases atom with
  | constant b => rfl
  | «variable» i =>
    simp only [nativeRootMiddleAction, nativeRootMiddleInput, nativeRootVariableAction]
    generalize variableEquiv q ell W (h + 1) X i = entry
    split <;> cases entry <;> rfl

def rawRootActionBit (action : RawRootMiddleAction) (beta : Bool) (reads : RawRootReadout) : Bool :=
  action.2.1 || (decide (0 < action.1) && beta) ||
    action.2.2.elim false (rawRootReadout reads)

abbrev RawRootActionInput := RawRootMiddleAction × Bool × RawRootReadout
abbrev rawRootActionInputEncoding : RawRootActionInput ↪ List Bool :=
  encProd rawRootMiddleActionEncoding (encProd encBool rawRootReadoutEncoding)

theorem computable_rawRootActionBit :
    ComputableInPolyTime (fun p : RawRootActionInput => rawRootActionBit p.1 p.2.1 p.2.2)
      rawRootActionInputEncoding encBool := by
  let p := id' (encIn := rawRootActionInputEncoding)
  let opt := p.fst'.snd'.snd'
  let b := id' (encIn := encProd rawRootActionInputEncoding rawRootSlotEncoding)
  have read := computable_rawRootBitsRead.comp (b.fst'.snd'.snd'.prod b.snd')
  have localBit := optionElimWithInput (body := fun (p : RawRootActionInput) s => rawRootReadout p.2.2 s)
    opt (const false) read
  have globalBit := bool_and.comp ((unary_lt' (const 0) p.fst'.fst').prod p.snd'.fst')
  exact bool_or.comp ((bool_or.comp (p.fst'.snd'.fst'.prod globalBit)).prod localBit)

theorem rawRootActionBit_eq {q ell W h S X : ℕ} (cell : SharingCell (Routing.M q))
    (template : Template q ell W h S) (bits : def_bits 6) (u : Fin (h + 1)) (t : Fin (JLoc q ell W + 1))
    (atom : FormulaAtom (variableCount q ell W (h + 1) X)) (beta : Bool) :
    bitValue (rawRootActionBit (nativeRootMiddleAction (S := S) u t atom) beta
      (List.ofFn fun i : Fin 6 => rawRootSlot (paddedTemplateSlot template i), List.ofFn bits)) =
      sharingMiddleAtom (fun s x => if nativeRootMiddleInput u t atom = some (s, x) then bitValue beta else 0)
        (nativeRootBitOutput cell template bits) (gridSite cell.1 cell.2) u t atom := by
  cases atom with
  | constant b =>
    have values : b = 0 ∨ b = 1 := by
      have fit := ZMod.val_lt b
      have hb : b.val = 0 ∨ b.val = 1 := by omega
      exact hb.imp (fun h => ZMod.val_injective 2 h) (fun h => ZMod.val_injective 2 h)
    rcases values with rfl | rfl <;> by_cases hu : u = 0 <;> by_cases ht : t = 0 <;>
      simp [rawRootActionBit, nativeRootMiddleAction, sharingMiddleAtom, sharingConstant, bitValue,
        hu, ht, beq_iff_eq]
  | «variable» i =>
    simp only [rawRootActionBit, nativeRootMiddleAction, nativeRootVariableAction, sharingMiddleAtom,
      nativeRootMiddleInput]
    let entry := variableEquiv q ell W (h + 1) X i
    by_cases hit : t = middlePosition (variableEquiv q ell W (h + 1) X i)
    · simp only [hit, ite_true]
      cases he : entry with
      | inl global =>
        have value : variableEquiv q ell W (h + 1) X i = .inl global := he
        simp [value]
      | inr localVar =>
        have value : variableEquiv q ell W (h + 1) X i = .inr localVar := he
        simp only [value]
        unfold localShareBit
        cases hs : shareRead (slotPrefixFits q ell W h S) u localVar with
        | none => rfl
        | some pair =>
          obtain ⟨typ, off⟩ := pair
          change bitValue (rawRootBitsRead _ _ (rawRootSlot ((u, typ, off) : TemplateSlot q ell W h S))) = _
          rw [rawRootBitsRead_eq]
          rfl
    · simp only [hit, ite_false]
      rfl

def nativeRootEmissionMiddle {q ell W h S X : ℕ} (sharing : SharingPublic q ell W h S X)
    (cell : SharingCell (Routing.M q)) (emission : Emission q ell W h S) : RawRootMiddleAction :=
  match emission.2.2 with
  | .inl term => nativeRootMiddleAction (S := S) term.2.2.1 term.1.2
    (sharingDescriptor sharing cell emission.1 term.1.1.1 term.1.1.2)
  | .inr _ => (0, false, none)

theorem nativeRootMiddleInput_template {q ell W h S X : ℕ} (sharing : SharingPublic q ell W h S X)
    (cell : SharingCell (Routing.M q)) (f : Fin (encodedBitCount q ell W (h + 1)))
    (p inner : SharingPosition (formulaPaddingIndex S))
    (t : Fin (JLoc q ell W + 1)) (a b c : Fin (h + 1)) :
    nativeRootMiddleInput b t (sharingDescriptor sharing cell f inner.1 inner.2) =
      templateInputRead sharing cell (.inl (f, p, .inl ((inner, t), a, b, c))) := by
  simp only [nativeRootMiddleInput, templateInputRead, templateMiddleRead]
  cases sharingDescriptor sharing cell f inner.1 inner.2 with
  | constant _ => rfl
  | «variable» i =>
    let entry := variableEquiv q ell W (h + 1) X i
    by_cases hit : t = middlePosition (variableEquiv q ell W (h + 1) X i)
    · simp only [hit, ite_true]
      cases he : entry with
      | inl x =>
        have value : variableEquiv q ell W (h + 1) X i = .inl x := he
        simp only [value]
        rfl
      | inr v =>
        have value : variableEquiv q ell W (h + 1) X i = .inr v := he
        simp only [value]
        cases shareRead (slotPrefixFits q ell W h S) b v <;> rfl
    · simp only [hit, ite_false]
      rfl

theorem nativeRootEmissionInput_eq {q ell W h S X : ℕ} (sharing : SharingPublic q ell W h S X)
    (cell : SharingCell (Routing.M q)) (emission : Emission q ell W h S) :
    (nativeRootEmissionMiddle sharing cell emission).1 =
      (templateInputRead sharing cell (.inl emission)).elim 0 (fun i => (finProdFinEquiv i).val + 1) := by
  obtain ⟨f, p, v⟩ := emission
  cases v with
  | inr _ => rfl
  | inl term =>
    obtain ⟨⟨inner, t⟩, a, b, c⟩ := term
    simp only [nativeRootEmissionMiddle, nativeRootMiddleAction_block,
      nativeRootMiddleInput_template sharing cell f p inner t a b c]

abbrev RawRootEmissionMiddleInput := (RootAdviceDimensions × RawDecryptLayout × (ℕ × ℕ)) × RawRootEmission
abbrev rawRootEmissionMiddleInputEncoding : RawRootEmissionMiddleInput ↪ List Bool :=
  encProd (encProd rootAdviceDimensionsEncoding (encProd RawDecryptLayoutEncoding (encProd encUnary encUnary)))
    rawRootEmissionEncoding

def rawRootEmissionMiddle (p : RawRootEmissionMiddleInput) : RawRootMiddleAction :=
  let (d, layout, cell) := p.1
  let (f, _, v) := p.2
  let term := rawRootTermVertexAt d v
  if decide (v < rootAdviceTermCount d) then
    let request := rawRootFormulaRequest (d, layout, cell, f)
    let graph := rootFormulaGraphFromWord (formulaPrinter request)
    let atom := rootFormulaDescriptor (graph, d.padding + 2, term.1.1.1, term.1.1.2)
    rawRootMiddleAction d term.2.2.1 term.1.2 atom
  else (0, false, none)

theorem computable_rawRootEmissionMiddle :
    ComputableInPolyTime rawRootEmissionMiddle rawRootEmissionMiddleInputEncoding rawRootMiddleActionEncoding := by
  let p := id' (encIn := rawRootEmissionMiddleInputEncoding)
  let dim := p.fst'.fst'
  let vertex := p.snd'.snd'.snd'
  have term := computable_rawRootTermVertexAt.comp (dim.prod vertex)
  have request := computable_rawRootFormulaRequest.comp (dim.prod
    (p.fst'.snd'.fst'.prod (p.fst'.snd'.snd'.prod p.snd'.fst')))
  have graph := computable_rootFormulaGraphFromWord.comp (formulaPrinter_polyTime.comp request)
  have width := unary_add' (computable_rootAdvicePadding.comp dim) (const 2)
  have atom := computable_rootFormulaDescriptor.comp (graph.prod (width.prod term.fst'.fst'))
  have action := computable_rawRootMiddleAction.comp (dim.prod (term.snd'.snd'.fst'.prod (term.fst'.snd'.prod atom)))
  exact (unary_lt' vertex (computable_rootAdviceTermCount.comp dim)).ite' action (const (0, false, none))

theorem sharingForLayout_formula {q ell W h S X o : ℕ} (layout : Layout q X o)
    (sharing : SharingPublic q ell W h S (X + NB ell)) (hs : sharingForLayout S layout = some sharing) :
    sharing.formula = cellBitFormula layout := by
  unfold sharingForLayout at hs
  dsimp only at hs
  split at hs
  · exact congrArg SharingPublic.formula (Option.some.inj hs).symm
  · cases hs

theorem rawRootEmissionMiddle_eq {q ell W h S X o : ℕ} (layout : Layout q X o)
    (sharing : SharingPublic q ell W h S (X + NB ell)) (hs : sharingForLayout S layout = some sharing)
    (cell : SharingCell (Routing.M q)) (emission : Emission q ell W h S) :
    rawRootEmissionMiddle (((q, ell, W, h, S, X, Routing.M q), rawDecryptLayout layout, (cell.1.val, cell.2.val)),
      (emission.1.val, (emission.2.1.1.val, emission.2.1.2.val), (scalarVertexOrdinal _ _ _ emission.2.2).val)) =
        nativeRootEmissionMiddle sharing cell emission := by
  obtain ⟨f, pos, v⟩ := emission
  have test := rootAdviceVertex_lt_iff (q := q) (ell := ell) (W := W) (h := h) (S := S) (X := X) v
  cases v with
  | inl t =>
    unfold rawRootEmissionMiddle nativeRootEmissionMiddle
    dsimp only [Prod.fst, Prod.snd]
    rw [ite_eq_left (decide_eq_true (test.2 rfl)), rawRootTermVertexAt_eq,
      rawRootFormulaRequest_eq, formulaPrinter_eq, rootFormulaGraphFromWord_eq]
    let φ := cellBitFormula (W := W) (h := h) layout cell f
    have spec : sharing.formula cell f = φ := congrFun (congrFun (sharingForLayout_formula layout sharing hs) cell) f
    have fit : φ.vertexCount ≤ formulaPaddingIndex S + 2 := spec ▸ sharing.fits cell f
    change rawRootMiddleAction (q, ell, W, h, S, X, Routing.M q) t.2.2.1.val t.1.2.val
      (rootFormulaDescriptor (rawRootFormulaGraph (def_formula_graph φ), formulaPaddingIndex S + 2,
        t.1.1.1.val, t.1.1.2.val)) = _
    rw [rootFormulaDescriptor_eq φ fit, rawRootMiddleAction_eq]
    unfold sharingDescriptor
    have atomEq : formulaSystemDesc φ (formulaPaddingIndex S) fit =
        formulaSystemDesc (sharing.formula cell f) (formulaPaddingIndex S) (sharing.fits cell f) := by
      congr
      exact spec.symm
    rw [atomEq]
  | inr conn =>
    have no : ¬(scalarVertexOrdinal _ _ _ (.inr conn)).val < rootAdviceTermCount (q, ell, W, h, S, X, Routing.M q) :=
      fun yes => Bool.false_ne_true (test.1 yes)
    have nq : decide ((scalarVertexOrdinal _ _ _ (.inr conn)).val <
        rootAdviceTermCount (q, ell, W, h, S, X, Routing.M q)) ≠ true := by simp [no]
    simp only [rawRootEmissionMiddle, nq]
    rfl

end Obfuscation.FE1.PublicWorkNetwork

end
