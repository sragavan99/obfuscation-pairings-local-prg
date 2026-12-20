module

public import Obfuscation.Lib.FE1.PaddedDecryptLevel
public import Obfuscation.Lib.FE1.PaddedNativeParserFunctionalKey
public import Obfuscation.Lib.FE1.PaddedJointSelectorEntry
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
Checks the uniform positive-level coefficient table on an arbitrary parsed
functional key. The machine regenerates the public plan from the wire words
and applies its coordinate bounds before extending coefficients by zero.
Outside Lean: cslib-frontier's polynomial-time list enumeration and unary
comparison and composition. Lean's `List.map_ofFn` gives the order of the
three enumerated indices.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

abbrev DecryptTableShape := ℕ × ℕ × ℕ
abbrev decryptTableShapeEncoding : DecryptTableShape ↪ List Bool := encProd encUnary (encProd encUnary encUnary)
abbrev DecryptCoefficientInput := Shape × RawFunctionalKey
abbrev decryptCoefficientInputEncoding : DecryptCoefficientInput ↪ List Bool :=
  encProd shapeEncoding rawFunctionalKeyEncoding

def paddedDecryptCoefficientShape (C : Configuration) (t : ℕ) (p : DecryptCoefficientInput) :
    DecryptTableShape :=
  let pk := p.2.1
  let view : PaddedDecryptLevelInput := (((p.1, pk.2.1), pk.2.2.getD t []), (p.2.2.2.getD t [], []), [])
  (paddedDecryptLevelColumns C t view, (paddedDecryptQuadKey C t view).2)

theorem paddedDecryptCoefficientShape_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedDecryptCoefficientShape C t) decryptCoefficientInputEncoding decryptTableShapeEncoding := by
  let p := id' (encIn := decryptCoefficientInputEncoding)
  let pk := p.snd'.fst'
  have inputs := (p.fst'.prod pk.snd'.fst').prod (listGetDWithInput pk.snd'.snd' (const t) [])
  have key := listGetDWithInput p.snd'.snd'.snd' (const t) []
  let view := inputs.prod ((key.prod (const [] (encOut := encBits))).prod
    (const [] (encOut := encList RawRecoveredColumnEncoding)))
  exact ((paddedDecryptLevelColumns_polyTime C valid t).comp view).prod
    ((paddedDecryptQuadKey_polyTime C valid t).comp view).snd'

theorem paddedDecryptCoefficientShape_eq {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (t : Fin C.levels) :
    paddedDecryptCoefficientShape C t.val ((I.security, I.messageWidth, I.functionCap), rawFunctionalKey key) =
      (key.publicKey.instructions.columns (C := C) (I := I) t,
        key.publicKey.instructions.firstWidth (C := C) (I := I) t,
        key.publicKey.instructions.secondWidth (C := C) (I := I) t) := by
  let fields : PaddedDecryptLevelInput := ((((I.security, I.messageWidth, I.functionCap),
    key.publicKey.instructions.raw), (List.ofFn fun a => List.ofFn (key.publicKey.levels a)).getD t.val []),
    ((List.ofFn fun a => List.ofFn (key.keys a)).getD t.val [], []), [])
  have view : fields = paddedDecryptTypedLevelInput key t [] [] := by
    simp only [fields, paddedDecryptTypedLevelInput, List.map_nil, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, t.isLt, dite_true, Option.getD_some, Fin.eta]
  change (paddedDecryptLevelColumns C t.val fields, (paddedDecryptQuadKey C t.val fields).2) = _
  rw [view, paddedDecryptQuadKey_eq, paddedDecryptLevelColumns_eq]

def decryptCoefficientTable {α : Type} (coeff : α × DecryptTableShape → ℤ) (p : α × DecryptTableShape) :
    List PaddedDecryptCoefficientMatrix :=
  (List.range p.2.1).map fun col => (List.range p.2.2.1).map fun i =>
    (List.range p.2.2.2).map fun j => coeff (p.1, col, i, j)

theorem decryptCoefficientTable_polyTime {α : Type} {enc : α ↪ List Bool} {coeff : α × DecryptTableShape → ℤ}
    (hCoeff : ComputableInPolyTime coeff (encProd enc decryptTableShapeEncoding) encIntBin) :
    ComputableInPolyTime (decryptCoefficientTable coeff) (encProd enc decryptTableShapeEncoding)
      (encList PaddedDecryptCoefficientEncoding) := by
  let input := encProd enc decryptTableShapeEncoding
  let column := encProd input encUnary
  let row := encProd column encUnary
  let entry := id' (encIn := encProd row encUnary)
  have point := entry.fst'.fst'.fst'.fst'.prod
    (entry.fst'.fst'.snd'.prod (entry.fst'.snd'.prod entry.snd'))
  let value (r : ((α × DecryptTableShape) × ℕ) × ℕ) (j : ℕ) := coeff (r.1.1.1, r.1.2, r.2, j)
  have each : ComputableInPolyTime (fun p => value p.1 p.2) (encProd row encUnary) encIntBin :=
    hCoeff.comp point
  have entries := mapWithInput (f := value) (range.comp (fst column encUnary).fst'.snd'.snd'.snd') each
  let rowValues (c : (α × DecryptTableShape) × ℕ) (i : ℕ) :=
    (List.range c.1.2.2.2).map (value (c, i))
  have rowTime : ComputableInPolyTime (fun p => rowValues p.1 p.2) row (encList encIntBin) := entries
  have rows := mapWithInput (f := rowValues) (range.comp (fst input encUnary).snd'.snd'.fst') rowTime
  let colValues (p : α × DecryptTableShape) (c : ℕ) := (List.range p.2.2.1).map (rowValues (p, c))
  have colTime : ComputableInPolyTime (fun p => colValues p.1 p.2) column PaddedDecryptCoefficientEncoding := rows
  exact mapWithInput (f := colValues) (range.comp (snd enc decryptTableShapeEncoding).fst') colTime

def paddedDecryptWirings (p : DecryptCoefficientInput) : PrinterInput := (p.1, p.2.1.1.flatten)

theorem paddedDecryptWirings_polyTime :
    ComputableInPolyTime paddedDecryptWirings decryptCoefficientInputEncoding printerEncoding := by
  let p := id' (encIn := decryptCoefficientInputEncoding)
  exact p.fst'.prod (bitsFlatten p.snd'.fst'.fst')

theorem paddedDecryptWirings_eq {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) :
    paddedDecryptWirings ((I.security, I.messageWidth, I.functionCap), rawFunctionalKey key) =
      ((I.security, I.messageWidth, I.functionCap),
        (List.finRange (C.shares I)).flatMap (List.ofFn ∘ key.publicKey.wirings)) := by
  unfold paddedDecryptWirings
  simp only [rawFunctionalKey, rawPublicKey, List.flatMap_def, List.finRange, List.map_ofFn]
  rfl

def paddedDecryptSelectorCoefficient (C : Configuration) (hk : 0 < C.levels) (t : ℕ)
    (p : JointSelectorEntryInput) : ℤ :=
  let (col, i, j) := p.2
  let plan := paddedJointTerminalLayout C hk p.1
  let (u, v, cols) := terminalLevelShape plan t
  if col < cols ∧ i < u ∧ j < v then paddedJointSelectorEntry C hk (t - 1) p else 0

theorem paddedDecryptSelectorCoefficient_polyTime (C : Configuration) (valid : C.Valid)
    (hk : 0 < C.levels) (t : ℕ) :
    ComputableInPolyTime (paddedDecryptSelectorCoefficient C hk t) jointSelectorEntryInputEncoding encIntBin := by
  let p := id' (encIn := jointSelectorEntryInputEncoding)
  let c := p.snd'.fst'
  let i := p.snd'.snd'.fst'
  let j := p.snd'.snd'.snd'
  have plan := (paddedJointTerminalLayout_polyTime C valid hk).comp p.fst'
  have dims := (terminalLevelShape_polyTime t).comp plan
  have bounds := bool_and.comp ((unary_lt' c dims.snd'.snd').prod
    (bool_and.comp ((unary_lt' i dims.fst').prod (unary_lt' j dims.snd'.fst'))))
  refine (bounds.ite (paddedJointSelectorEntry_polyTime C valid hk (t - 1)) (const 0)).of_enc_eq ?_
  intro p
  simp [paddedDecryptSelectorCoefficient, Function.comp_def, Bool.and_eq_true]

def paddedDecryptPositiveTable (C : Configuration) (t : Fin C.levels) (p : DecryptCoefficientInput) :
    List PaddedDecryptCoefficientMatrix :=
  decryptCoefficientTable (paddedDecryptSelectorCoefficient C (Nat.zero_lt_of_lt t.isLt) t.val)
    (paddedDecryptWirings p, paddedDecryptCoefficientShape C t.val p)

theorem paddedDecryptPositiveTable_polyTime (C : Configuration) (valid : C.Valid) (t : Fin C.levels) :
    ComputableInPolyTime (paddedDecryptPositiveTable C t) decryptCoefficientInputEncoding
      (encList PaddedDecryptCoefficientEncoding) :=
  (decryptCoefficientTable_polyTime (paddedDecryptSelectorCoefficient_polyTime C valid
    (Nat.zero_lt_of_lt t.isLt) t.val)).comp
    (paddedDecryptWirings_polyTime.prod (paddedDecryptCoefficientShape_polyTime C valid t.val))

set_option maxHeartbeats 1800000 in
theorem paddedDecryptPositiveTable_eq {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (hk : 0 < C.levels)
    (data : PublicPlan.SharingData (C := C) (I := I)) (t : Fin C.levels) (positive : 0 < t.val) :
    paddedDecryptPositiveTable C t ((I.security, I.messageWidth, I.functionCap), rawFunctionalKey key) =
      paddedDecryptTypedCoefficientTable key (publicPlan C I (C.rows I key.publicKey.wirings) hk) data t := by
  let P := publicPlan C I (C.rows I key.publicKey.wirings) hk
  let S : SetupPlan C I o := ⟨hk, key.publicKey.wirings, P, key.layout, data,
    groupsOnTape C.implementation C.levels (C.groupIndex I) (fun _ _ => false)⟩
  let input : PrinterInput := ((I.security, I.messageWidth, I.functionCap),
    (List.finRange (C.shares I)).flatMap (List.ofFn ∘ key.publicKey.wirings))
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  have layout : paddedJointTerminalLayout C hk input =
      terminalLayoutOf C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (C.rootBlocks I) (C.rootColumns I)
        P.instructions := by
    unfold paddedJointTerminalLayout input
    simp only [hI, paddedJointWiringSource_eq]
    exact terminalLayoutMachine_eq_native hk (key.publicKey.wirings, fun _ _ _ _ => false)
  have shape : terminalLevelShape (paddedJointTerminalLayout C hk input) t.val =
      (P.firstWidth t, P.secondWidth t, P.columns t) := by
    rw [layout]
    exact terminalLevelShape_eq_native _ _ _ _ _ P.instructions t
  let old : TerminalSuffixIndex C := ⟨t.val - 1, by simp; omega⟩
  have hLater : S.orderLaterLevels[old.val] = t := by
    apply Fin.ext
    exact (S.terminalLaterLevel_val old).trans (by dsimp [old]; omega)
  have entry (u : Fin C.levels) (hu : u = S.orderLaterLevels[old.val])
      (col : Fin (P.columns u)) (i : Fin (P.firstWidth u)) (j : Fin (P.secondWidth u)) :
      paddedJointSelectorEntry C hk old.val (input, col.val, i.val, j.val) = P.selectionCoefficient u col (i, j) := by
    subst u
    exact paddedJointSelectorEntry_eq S rfl old col i j
  unfold paddedDecryptPositiveTable
  rw [paddedDecryptWirings_eq, paddedDecryptCoefficientShape_eq]
  change decryptCoefficientTable _ (input, _) = paddedDecryptTypedCoefficientTable key P data t
  simp only [decryptCoefficientTable, paddedDecryptTypedCoefficientTable, ← Routing.ofFn_val_eq_range,
    List.map_ofFn, Function.comp_def]
  congr 1
  funext col
  congr 1
  funext i
  congr 1
  funext j
  unfold paddedDecryptSelectorCoefficient paddedDecryptLevelCoeff
  dsimp only
  rw [shape]
  by_cases cols : col.val < P.columns t
  · by_cases fits : i.val < P.firstWidth t ∧ j.val < P.secondWidth t
    · simp only [cols, fits, true_and, dite_true, ite_true, selectorExtendCoefficient,
        PublicPlan.coefficient, positive.ne', ite_false]
      exact entry t hLater.symm ⟨col.val, cols⟩ ⟨i.val, fits.1⟩ ⟨j.val, fits.2⟩
    · simp only [cols, fits, true_and, dite_true, ite_false, selectorExtendCoefficient, dite_false]
  · simp only [cols, false_and, dite_false, ite_false, Pi.zero_apply]

end Obfuscation.FE1

end
