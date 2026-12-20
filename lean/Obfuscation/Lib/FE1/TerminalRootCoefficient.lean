module

public import Obfuscation.Lib.FE1.TerminalRootPattern
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
Outside Lean: cslib-frontier's polynomial-time unsigned division and
remainder, signed integer operations and lists; Mathlib's finite product
and sum identities.
Checks the live root quadratic coefficient by summing the native pattern
contributions in its input-share block.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Sharing ExpGarbling OpenPower Bilinear Cslib.Encoding Turing.MultiTapeTM

variable {C : Configuration} {I : Instance}

abbrev TerminalRootTerm := (ℕ × ℕ) × ℤ × TerminalPatternAdvice
abbrev TerminalRootTermEncoding := encProd (encProd encUnary encUnary) (encProd encIntBin TerminalPatternAdviceEncoding)

abbrev TerminalRootColumnFormat := TerminalRootBasisData × (ℕ × ℕ) × (ℕ × ℕ) × List Bool
abbrev TerminalRootColumnFormatEncoding := encProd TerminalRootBasisDataEncoding
  (encProd (encProd encUnary encUnary) (encProd (encProd encUnary encUnary) Turing.MultiTapeTM.encBits))

abbrev TerminalRootColumnInput := TerminalRootColumnFormat × List TerminalRootTerm
abbrev TerminalRootColumnInputEncoding := encProd TerminalRootColumnFormatEncoding (encList TerminalRootTermEncoding)

/-- Each term contributes only in its declared input-share block. -/
def terminalRootTermValue (k : ℕ) (p : TerminalRootColumnFormat) (term : TerminalRootTerm) : ℤ :=
  let w := terminalRootBasisWidth p.1
  let left := p.2.2.1.1
  let right := p.2.2.1.2
  if left / w = term.1.2 then
    let decoded := terminalRootBasis k (p.1, (term.1.1, p.2.1.1, p.2.1.2), left % w, right)
    term.2.1 * terminalReadPattern p.2.2.2 term.2.2 * decoded
  else 0

set_option maxHeartbeats 900000 in
theorem terminalRootTermValue_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : TerminalRootColumnFormat × TerminalRootTerm => terminalRootTermValue k p.1 p.2)
      (encProd TerminalRootColumnFormatEncoding TerminalRootTermEncoding) encIntBin := by
  let h := ComputableInPolyTime.id' (encIn := encProd TerminalRootColumnFormatEncoding TerminalRootTermEncoding)
  let data := h.fst'
  let term := h.snd'
  have width := terminalRootBasisWidth_polyTime.comp data.fst'
  let left := data.snd'.snd'.fst'.fst'
  let right := data.snd'.snd'.fst'.snd'
  have check := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.unary_div' left width) term.fst'.snd'
  have coord := term.fst'.fst'.prod data.snd'.fst'
  have residue := ComputableInPolyTime.unary_mod' left width
  have basis := (terminalRootBasis_polyTime k).comp (data.fst'.prod (coord.prod (residue.prod right)))
  have pattern := terminalReadPattern_polyTime.comp (data.snd'.snd'.snd'.prod term.snd'.snd')
  have scaling := ComputableInPolyTime.intBin_mul' term.snd'.fst' pattern
  refine (check.ite' (ComputableInPolyTime.intBin_mul' scaling basis) (ComputableInPolyTime.const 0)).of_enc_eq
    fun _ => ?_
  simp only [terminalRootTermValue, Function.comp_apply, decide_eq_true_eq]

def terminalRootColumnCoefficient (k : ℕ) (p : TerminalRootColumnInput) : ℤ :=
  (p.2.map (terminalRootTermValue k p.1)).sum

theorem terminalRootColumnCoefficient_polyTime (k : ℕ) :
    ComputableInPolyTime (terminalRootColumnCoefficient k) TerminalRootColumnInputEncoding encIntBin := by
  let p := ComputableInPolyTime.fst TerminalRootColumnInputEncoding TerminalRootTermEncoding
  let term := ComputableInPolyTime.snd TerminalRootColumnInputEncoding TerminalRootTermEncoding
  let terms := ComputableInPolyTime.snd TerminalRootColumnFormatEncoding (encList TerminalRootTermEncoding)
  exact ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput
    (f := fun (p : TerminalRootColumnInput) term => terminalRootTermValue k p.1 term) terms
    ((terminalRootTermValue_polyTime k).comp (p.fst'.prod term)))

abbrev TerminalRootColumn (C : Configuration) (I : Instance) :=
  RootColumnIndex (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I)

def terminalTermsForTemplate (sharing : PublicPlan.SharingData (C := C) (I := I))
    (cell : SharingCell (C.matrixSide I)) (template : TerminalTemplate C I)
    (block : ℕ) (beta : Bool) (weight : ℤ) : List TerminalRootTerm :=
  (Finset.univ : Finset (RootPattern C.generator.arity)).toList.map fun pattern =>
    let root := rootOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
      (C.formulaBound I) C.generator.arity (template, pattern)
    ((root.val, block), weight, terminalPatternAdvice sharing cell template pattern beta)

/-- A root column fixes the sharing cell and pattern advice. Its basis indices remain live. -/
def terminalRootColumnTerms (sharing : PublicPlan.SharingData (C := C) (I := I))
    (column : TerminalRootColumn C I) : List TerminalRootTerm :=
  match column.2 with
  | .inl emitted =>
    let template : TerminalTemplate C I := .inl emitted
    let terms := terminalTermsForTemplate sharing column.1 template
    let optional := (templateInputRead sharing column.1 template).map (fun i => (finProdFinEquiv i).succ)
    terms 0 false 1 ++ optional.elim [] fun j =>
      terms j.val true 1 ++ terms j.val false (-1)
  | .inr scalar =>
    (List.finRange (C.shares I)).flatMap fun share =>
      (List.finRange (maskWidth (C.scalarTapeWidth I) (C.groupW I))).flatMap fun bit =>
        terminalTermsForTemplate sharing column.1 (.inr (share, maskType scalar bit)) 0 false (2 ^ bit.val)

/-- A typed native root input identifies the live left and right basis positions. -/
def terminalRootColumnInput (D : C.Plan I) (sharing : PublicPlan.SharingData (C := C) (I := I))
    (data : TerminalWiringData C I) (column : TerminalRootColumn C I)
    (left : Fin (C.rootBlocks I * max 3 (D.rawFirstCount 0))) (right : Fin (max 3 (D.rawSecondCount 0))) :
    TerminalRootColumnInput :=
  ((D.terminalRootBasisData, (column.1.1.val, column.1.2.val), (left.val, right.val),
    List.ofFn (terminalWiringSource data)), terminalRootColumnTerms sharing column)

private theorem rootTermsAppend (k : ℕ) (format : TerminalRootColumnFormat) (left right : List TerminalRootTerm) :
    terminalRootColumnCoefficient k (format, left ++ right) =
      terminalRootColumnCoefficient k (format, left) + terminalRootColumnCoefficient k (format, right) := by
  simp only [terminalRootColumnCoefficient, List.map_append, List.sum_append]

private theorem rootTermsFlatMap {A : Type} (k : ℕ) (format : TerminalRootColumnFormat)
    (items : List A) (terms : A → List TerminalRootTerm) :
    terminalRootColumnCoefficient k (format, items.flatMap terms) =
      (items.map fun a => terminalRootColumnCoefficient k (format, terms a)).sum := by
  induction items with
  | nil => rfl
  | cons a rest ih => simp only [List.flatMap_cons, rootTermsAppend, List.map_cons, List.sum_cons, ih]

def terminalRootPatternSum (D : C.Plan I) (sharing : PublicPlan.SharingData (C := C) (I := I))
    (data : TerminalWiringData C I) (cell : SharingCell (C.matrixSide I))
    (left : Fin (max 3 (D.rawFirstCount 0))) (right : Fin (max 3 (D.rawSecondCount 0)))
    (template : TerminalTemplate C I) (beta : Bool) : ℤ :=
  ∑ pattern : RootPattern C.generator.arity,
    patternValue sharing (C.rows I data.1) cell template pattern beta *
      D.paddedRootCoefficients (rootOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I) C.generator.arity (template, pattern)) cell (left, right)

set_option maxHeartbeats 1100000 in
private theorem terminalTermsForTemplate_eq (D : C.Plan I) (sharing : PublicPlan.SharingData (C := C) (I := I))
    (data : TerminalWiringData C I) (cell : SharingCell (C.matrixSide I))
    (left : Fin (C.rootBlocks I * max 3 (D.rawFirstCount 0))) (right : Fin (max 3 (D.rawSecondCount 0)))
    (template : TerminalTemplate C I) (block : ℕ) (beta : Bool) (weight : ℤ) :
    terminalRootColumnCoefficient C.levels
        ((D.terminalRootBasisData, (cell.1.val, cell.2.val), (left.val, right.val),
          List.ofFn (terminalWiringSource data)), terminalTermsForTemplate sharing cell template block beta weight) =
      if left.divNat.val = block then weight * terminalRootPatternSum D sharing data cell left.modNat right template beta else 0 := by
  let format : TerminalRootColumnFormat :=
    (D.terminalRootBasisData, (cell.1.val, cell.2.val), (left.val, right.val), List.ofFn (terminalWiringSource data))
  let patterns := (Finset.univ : Finset (RootPattern C.generator.arity)).toList
  let root := rootOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity
  unfold terminalRootColumnCoefficient terminalTermsForTemplate
  rw [List.map_map]
  have term (p : RootPattern C.generator.arity) :
      terminalRootTermValue C.levels format (((root (template, p)).val, block), weight,
        terminalPatternAdvice sharing cell template p beta) =
      if left.divNat.val = block then weight *
        (patternValue sharing (C.rows I data.1) cell template p beta *
          D.paddedRootCoefficients (root (template, p)) cell (left.modNat, right)) else 0 := by
    unfold terminalRootTermValue
    dsimp only [format]
    rw [D.terminalRootBasisWidth_eq]
    change (if left.divNat.val = block then
      weight * terminalReadPattern (List.ofFn (terminalWiringSource data)) (terminalPatternAdvice sharing cell template p beta) *
        terminalRootBasis C.levels (D.terminalRootBasisData, ((root (template, p)).val, cell.1.val, cell.2.val),
          left.modNat.val, right.val) else 0) = _
    rw [terminalReadPattern_eq, D.terminalRootBasis_eq]
    simp only [DescentPlan.paddedRootCoefficients, mul_assoc]
    rfl
  change (patterns.map (fun p => terminalRootTermValue C.levels format
    (((root (template, p)).val, block), weight, terminalPatternAdvice sharing cell template p beta))).sum = _
  simp only [term]
  by_cases atBlock : left.divNat.val = block
  · simp only [ite_eq_left atBlock, List.sum_map_mul_left, terminalRootPatternSum]
    rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  · simp only [ite_eq_right atBlock, List.map_const', List.sum_replicate, nsmul_zero]

set_option maxHeartbeats 1500000 in
/-- The live integer printer agrees with the native quadratic root form on every native position. -/
theorem terminalRootColumnCoefficient_eq (D : C.Plan I) (sharing : PublicPlan.SharingData (C := C) (I := I))
    (data : TerminalWiringData C I) (column : TerminalRootColumn C I)
    (left : Fin (C.rootBlocks I * max 3 (D.rawFirstCount 0))) (right : Fin (max 3 (D.rawSecondCount 0))) :
    terminalRootColumnCoefficient C.levels (terminalRootColumnInput D sharing data column left right) =
      rootColumn sharing (C.rows I data.1) D.paddedRootCoefficients column (left, right) := by
  rcases column with ⟨cell, column⟩
  let format : TerminalRootColumnFormat :=
    (D.terminalRootBasisData, (cell.1.val, cell.2.val), (left.val, right.val), List.ofFn (terminalWiringSource data))
  let sum := terminalRootPatternSum D sharing data cell left.modNat right
  have hTerms (template : TerminalTemplate C I) (block : ℕ) (beta : Bool) (weight : ℤ) :
      terminalRootColumnCoefficient C.levels (format, terminalTermsForTemplate sharing cell template block beta weight) =
        if left.divNat.val = block then weight * sum template beta else 0 :=
    terminalTermsForTemplate_eq D sharing data cell left right template block beta weight
  change terminalRootColumnCoefficient C.levels (format, terminalRootColumnTerms sharing (cell, column)) = _
  unfold rootColumn
  rw [finProdFinEquiv_symm_apply]
  dsimp only
  cases column with
  | inl emitted =>
    let template : TerminalTemplate C I := .inl emitted
    let optional := (templateInputRead sharing cell template).map (fun i => (finProdFinEquiv i).succ)
    have hZero : left.divNat.val = 0 ↔ left.divNat = 0 :=
      ⟨fun e => Fin.ext e, fun eq => congrArg Fin.val eq⟩
    change terminalRootColumnCoefficient C.levels (format,
      terminalTermsForTemplate sharing cell template 0 false 1 ++ optional.elim [] (fun j =>
        terminalTermsForTemplate sharing cell template j.val true 1 ++
          terminalTermsForTemplate sharing cell template j.val false (-1))) =
      if left.divNat = 0 then sum template false
      else if optional = some left.divNat then
        ∑ p : RootPattern C.generator.arity,
          (patternValue sharing (C.rows I data.1) cell template p true *
            D.paddedRootCoefficients (rootOrdinal _ _ _ _ _ _ (template, p)) cell (left.modNat, right) -
          patternValue sharing (C.rows I data.1) cell template p false *
            D.paddedRootCoefficients (rootOrdinal _ _ _ _ _ _ (template, p)) cell (left.modNat, right))
      else 0
    simp only [rootTermsAppend, hTerms, hZero, Finset.sum_sub_distrib]
    change _ = if left.divNat = 0 then sum template false else
      if optional = some left.divNat then sum template true - sum template false else 0
    cases hOpt : templateInputRead sharing cell template with
    | none => simp [optional, hOpt, terminalRootColumnCoefficient]
    | some location =>
      let tag := (finProdFinEquiv location).succ
      have hOpt' : optional = some tag := by simp only [optional, hOpt, Option.map_some, tag]
      rw [hOpt', Option.elim_some, rootTermsAppend, hTerms, hTerms]
      have hTag : left.divNat.val = tag.val ↔ tag = left.divNat :=
        ⟨fun h => (Fin.ext h).symm, fun h => congrArg Fin.val h.symm⟩
      simp only [hTag]
      by_cases hZero : left.divNat = 0
      · have hNe : tag ≠ 0 := Fin.succ_ne_zero _
        simp [hZero, hNe]
      · by_cases hTag : tag = left.divNat <;> simp [hZero, hTag, sub_eq_add_neg]
  | inr scalar =>
    change terminalRootColumnCoefficient C.levels (format, (List.finRange (C.shares I)).flatMap fun share =>
      (List.finRange (maskWidth (C.scalarTapeWidth I) (C.groupW I))).flatMap fun bit =>
        terminalTermsForTemplate sharing cell (.inr (share, maskType scalar bit)) 0 false (2 ^ bit.val)) =
      if left.divNat = 0 then ∑ share : Fin (C.shares I), ∑ bit : Fin (maskWidth (C.scalarTapeWidth I) (C.groupW I)),
        (2 : ℤ) ^ bit.val * sum (.inr (share, maskType scalar bit)) false else 0
    simp only [rootTermsFlatMap, hTerms, ← List.ofFn_eq_map, List.sum_ofFn]
    by_cases hZero : left.divNat = 0
    · simp only [hZero, Fin.val_zero, ite_true]
    · have hNo : left.divNat.val ≠ 0 := fun e => hZero (Fin.ext e)
      simp only [hNo, hZero, ite_false, Finset.sum_const_zero]

end Obfuscation.FE1

end
