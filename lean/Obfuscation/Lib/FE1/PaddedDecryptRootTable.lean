module

public import Obfuscation.Lib.FE1.PaddedDecryptPositiveTable
public import Obfuscation.Lib.FE1.PaddedJointRootEntry
import Obfuscation.Lib.FE1.InstructionReadout
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells

/-!
Outside Lean: cslib-frontier's product, unary comparison, and conditional
polynomial-time composition, and Lean's `List.map_ofFn`.
Checks the uniform level-zero coefficient table for any parsed functional
key, with the reconstructed public plan's clipping bounds.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Bilinear Turing.MultiTapeTM ComputableInPolyTime

def paddedDecryptRootCoefficient (C : Configuration) (hk : 0 < C.levels)
    (terms : JointRootTerms)
    (p : DecryptCoefficientInput × DecryptTableShape) : ℤ :=
  let (col, i, j) := p.2
  let wires := paddedDecryptWirings p.1
  let (u, v, cols) := terminalLevelShape (paddedJointTerminalLayout C hk wires) 0
  if col < cols ∧ i < u ∧ j < v then
    paddedJointLiveRootEntry C hk terms ((wires, p.1.2.2.1), col, i, j)
  else 0

private theorem paddedDecryptRootCoefficient_polyTime (C : Configuration) (valid : C.Valid)
    (hk : 0 < C.levels) {terms : JointRootTerms}
    (hTerms : ComputableInPolyTime terms jointRootTermsInputEncoding (encList TerminalRootTermEncoding)) :
    ComputableInPolyTime (paddedDecryptRootCoefficient C hk terms)
      (encProd decryptCoefficientInputEncoding decryptTableShapeEncoding) encIntBin := by
  let p := id' (encIn := encProd decryptCoefficientInputEncoding decryptTableShapeEncoding)
  let col := p.snd'.fst'
  let i := p.snd'.snd'.fst'
  let j := p.snd'.snd'.snd'
  have wires := paddedDecryptWirings_polyTime.comp p.fst'
  have plan := (paddedJointTerminalLayout_polyTime C valid hk).comp wires
  have dims := (terminalLevelShape_polyTime 0).comp plan
  have bounds := bool_and.comp ((unary_lt' col dims.snd'.snd').prod
    (bool_and.comp ((unary_lt' i dims.fst').prod (unary_lt' j dims.snd'.fst'))))
  have value := (paddedJointLiveRootEntry_polyTime C valid hk hTerms).comp
    ((wires.prod p.fst'.snd'.snd'.fst').prod p.snd')
  refine (bounds.ite value (const 0)).of_enc_eq ?_
  intro p
  simp [paddedDecryptRootCoefficient, Function.comp_def, Bool.and_eq_true]

def paddedDecryptRootTable (C : Configuration) (hk : 0 < C.levels)
    (terms : JointRootTerms) (p : DecryptCoefficientInput) :
    List PaddedDecryptCoefficientMatrix :=
  decryptCoefficientTable (paddedDecryptRootCoefficient C hk terms) (p, paddedDecryptCoefficientShape C 0 p)

set_option maxHeartbeats 700000 in
theorem paddedDecryptRootTable_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels)
    {terms : JointRootTerms}
    (hTerms : ComputableInPolyTime terms jointRootTermsInputEncoding (encList TerminalRootTermEncoding)) :
    ComputableInPolyTime (paddedDecryptRootTable C hk terms) decryptCoefficientInputEncoding
      (encList PaddedDecryptCoefficientEncoding) :=
  (decryptCoefficientTable_polyTime (paddedDecryptRootCoefficient_polyTime C valid hk hTerms)).comp
    ((id' (encIn := decryptCoefficientInputEncoding)).prod (paddedDecryptCoefficientShape_polyTime C valid 0))

private theorem paddedDecryptNativeRootWidths (C : Configuration) (I : Instance)
    (rows : C.Rows I) (hk : 0 < C.levels) :
    let P := publicPlan C I rows hk
    let t : Fin C.levels := ⟨0, hk⟩
    P.firstWidth t = C.rootBlocks I * max 3 (P.descent.rawFirstCount 0) ∧
      P.secondWidth t = max 3 (P.descent.rawSecondCount 0) := by
  intro P t
  let D := C.descentPlan I rows hk
  let literals := rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity (C.nativeLength I)
  let candidates := seedPointers (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I) ++ D.weightPointers
  have left : (P.instructions.levels t).first.size = P.descent.rawFirstCount 0 :=
    D.firstProducts_size literals candidates 0
  have right : (P.instructions.levels t).second.size = P.descent.rawSecondCount 0 :=
    D.secondProducts_size literals candidates 0
  unfold PublicPlan.firstWidth PublicPlan.secondWidth InstructionList.firstWidth InstructionList.secondWidth
    InstructionList.firstCount InstructionList.secondCount
  simp only [InstructionList.incoming, InstructionList.previousLevel, t, Nat.lt_irrefl, dite_false,
    Option.elim_none, List.map_nil, List.sum_nil, Nat.add_zero, ite_true, left, right, and_self]

set_option maxHeartbeats 1400000 in
private theorem paddedDecryptNativeRootEntry {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (hk : 0 < C.levels) (data : PublicPlan.SharingData (C := C) (I := I))
    {terms : JointRootTerms}
    (hTerms : ∀ column : TerminalRootColumn C I,
      terms ((I.security, I.messageWidth, I.functionCap), rawDecryptLayout key.layout,
        (rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
          (C.formulaBound I) column).val) = terminalRootColumnTerms data column)
    (col : Fin (C.rootColumns I))
    (left : Fin (C.rootBlocks I * max 3 ((C.descentPlan I (C.rows I key.publicKey.wirings) hk).rawFirstCount 0)))
    (right : Fin (max 3 ((C.descentPlan I (C.rows I key.publicKey.wirings) hk).rawSecondCount 0))) :
    let D := C.descentPlan I (C.rows I key.publicKey.wirings) hk
    let wires : PrinterInput := ((I.security, I.messageWidth, I.functionCap),
      (List.finRange (C.shares I)).flatMap (List.ofFn ∘ key.publicKey.wirings))
    let ord := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I)
    paddedJointLiveRootEntry C hk terms ((wires, rawDecryptLayout key.layout), col.val, left.val, right.val) =
      rootColumn data (C.rows I key.publicKey.wirings) D.paddedRootCoefficients (ord.symm col) (left, right) := by
  intro D wires ord
  let shape : Shape := (I.security, I.messageWidth, I.functionCap)
  let a := ord.symm col
  have atCol : (ord a).val = col.val := congrArg Fin.val (ord.apply_symm_apply col)
  have hI : instanceOfShape shape = I := by cases I; rfl
  have hDim : rootAdviceDimensions C shape = (C.gridLog I, C.scalarTapeWidth I, C.groupW I,
      C.sharingIndex I, C.formulaBound I, I.messageWidth, C.matrixSide I) := by
    unfold rootAdviceDimensions
    rw [hI]
  have cell : (rawRootColumnAt (rootAdviceDimensions C shape) col.val).1 = (a.1.1.val, a.1.2.val) := by
    rw [hDim, ← atCol]
    exact congrArg Prod.fst (rawRootColumnAt_eq a)
  have advice : terms (shape, rawDecryptLayout key.layout, col.val) = terminalRootColumnTerms data a := by
    rw [← atCol]
    exact hTerms a
  have source : paddedJointWiringSource C wires =
      List.ofFn (terminalWiringSource (key.publicKey.wirings, fun _ _ _ _ => false)) :=
    paddedJointWiringSource_eq C I key.publicKey.wirings
  change terminalLiveRootCoefficient C.levels
    ((terminalLiveLevelAdvice C (instanceOfShape shape) hk, (rawRootColumnAt (rootAdviceDimensions C shape) col.val).1,
      (left.val, right.val), terms (shape, rawDecryptLayout key.layout, col.val)), paddedJointWiringSource C wires) = _
  rw [hI, cell, advice, source]
  exact terminalLiveRootCoefficient_eq hk data (key.publicKey.wirings, fun _ _ _ _ => false) a left right

set_option maxHeartbeats 1800000 in
theorem paddedDecryptRootTable_eq {C : Configuration} {I : Instance} {o : ℕ}
    (key : FunctionalKey C I o) (hk : 0 < C.levels)
    (data : PublicPlan.SharingData (C := C) (I := I))
    {terms : JointRootTerms}
    (hTerms : ∀ column : TerminalRootColumn C I,
      terms ((I.security, I.messageWidth, I.functionCap), rawDecryptLayout key.layout,
        (rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
          (C.formulaBound I) column).val) = terminalRootColumnTerms data column) :
    paddedDecryptRootTable C hk terms ((I.security, I.messageWidth, I.functionCap), rawFunctionalKey key) =
      paddedDecryptTypedCoefficientTable key (publicPlan C I (C.rows I key.publicKey.wirings) hk) data ⟨0, hk⟩ := by
  let P := publicPlan C I (C.rows I key.publicKey.wirings) hk
  let t : Fin C.levels := ⟨0, hk⟩
  let shape : Shape := (I.security, I.messageWidth, I.functionCap)
  let wires : PrinterInput := (shape,
    (List.finRange (C.shares I)).flatMap (List.ofFn ∘ key.publicKey.wirings))
  have hI : instanceOfShape shape = I := by cases I; rfl
  have hWires : paddedDecryptWirings (shape, rawFunctionalKey key) = wires := paddedDecryptWirings_eq key
  have source : paddedJointWiringSource C wires =
      List.ofFn (terminalWiringSource (key.publicKey.wirings, fun _ _ _ _ => false)) :=
    paddedJointWiringSource_eq C I key.publicKey.wirings
  have hLayout : paddedJointTerminalLayout C hk wires =
      terminalLayoutOf C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (C.rootBlocks I) (C.rootColumns I)
        P.instructions := by
    unfold paddedJointTerminalLayout
    rw [source, show wires.1 = shape from rfl, hI]
    exact terminalLayoutMachine_eq_native hk (key.publicKey.wirings, fun _ _ _ _ => false)
  have hShape : terminalLevelShape (paddedJointTerminalLayout C hk wires) 0 =
      (P.firstWidth t, P.secondWidth t, P.columns t) := by
    rw [hLayout]
    exact terminalLevelShape_eq_native _ _ _ _ _ P.instructions t
  have widths := paddedDecryptNativeRootWidths C I (C.rows I key.publicKey.wirings) hk
  change P.firstWidth t = C.rootBlocks I * max 3 (P.descent.rawFirstCount 0) ∧
    P.secondWidth t = max 3 (P.descent.rawSecondCount 0) at widths
  unfold paddedDecryptRootTable
  have parsedShape : paddedDecryptCoefficientShape C 0 (shape, rawFunctionalKey key) =
      (key.publicKey.instructions.columns (C := C) (I := I) t,
        key.publicKey.instructions.firstWidth (C := C) (I := I) t,
        key.publicKey.instructions.secondWidth (C := C) (I := I) t) := paddedDecryptCoefficientShape_eq key t
  rw [parsedShape]
  change decryptCoefficientTable _ ((shape, rawFunctionalKey key), _) = paddedDecryptTypedCoefficientTable key P data t
  simp only [decryptCoefficientTable, paddedDecryptTypedCoefficientTable, ← Routing.ofFn_val_eq_range,
    List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext col
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  unfold paddedDecryptRootCoefficient paddedDecryptLevelCoeff
  dsimp only
  rw [hWires, hShape]
  by_cases cols : col.val < P.columns t
  · by_cases fits : i.val < P.firstWidth t ∧ j.val < P.secondWidth t
    · simp only [cols, fits, true_and, dite_true, ite_true, selectorExtendCoefficient]
      have hCol : col.val < C.rootColumns I := (P.terminalRootColumns hk) ▸ cols
      have hl : i.val < C.rootBlocks I * max 3 (P.descent.rawFirstCount 0) := widths.1 ▸ fits.1
      have hr : j.val < max 3 (P.descent.rawSecondCount 0) := widths.2 ▸ fits.2
      let left : Fin (C.rootBlocks I * max 3 (P.descent.rawFirstCount 0)) := ⟨i.val, hl⟩
      let right : Fin (max 3 (P.descent.rawSecondCount 0)) := ⟨j.val, hr⟩
      have hEntry := paddedDecryptNativeRootEntry key hk data hTerms ⟨col.val, hCol⟩ left right
      change paddedJointLiveRootEntry C hk terms ((wires, rawDecryptLayout key.layout), col.val, i.val, j.val) = _
      rw [hEntry]
      unfold PublicPlan.coefficient selectorExtendCoefficient
      simp only [t, ite_true, dite_eq_left hCol]
      have inside : i.val < ((C.sharingIndex I + 1) * C.extendedWidth I + 1) *
          max 3 (P.descent.rawFirstCount 0) ∧ j.val < max 3 (P.descent.rawSecondCount 0) := ⟨hl, hr⟩
      split
      · rfl
      · rename_i outside
        exact (outside inside).elim
    · simp only [cols, fits, true_and, dite_true, ite_false, selectorExtendCoefficient, dite_false]
  · simp only [cols, false_and, dite_false, ite_false, Pi.zero_apply]

end Obfuscation.FE1

end
