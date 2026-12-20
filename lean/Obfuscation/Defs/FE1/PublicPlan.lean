module

public import Obfuscation.Defs.FE1.CompileInstructions
public import Obfuscation.Defs.FE1.InstructionCodec
public import Obfuscation.Lib.Bilinear.ConstructionWeights

/-!
Provenance: new-here — `lem:pattern-forms`, `def:instruction-list` and `def:fe-scheme`.

The compiled public wiring determines the addresses, forest, list positions,
omissions and tape offsets. The selected function layout affects the root
integer columns through its cell formulas. At a positive level the public
columns combine the inherited weighted-child coefficients and the appended
selector entries. Setup and decryption recover these coefficients in the same
order, so the key needs only three group words per column.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib ExpGarbling

namespace Configuration

variable (C : Configuration) (I : Instance)

abbrev padBits : ℕ := NB (C.scalarTapeWidth I)
abbrev rootBlocks : ℕ := C.shares I * C.extendedWidth I + 1
abbrev rootColumns : ℕ := rootColumnCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
  (C.sharingIndex I) (C.formulaBound I)
abbrev CompiledWirings := Fin (C.shares I) → def_bits (C.wiringWidth I)
abbrev Rows := PrefixRows (C.gridLog I) (C.shares I) (C.nativeLength I)
abbrev Plan := DescentPlan C.levels (C.matrixSide I) (C.nativeLength I)
  (rootCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity) (C.orderBits I)

theorem nativeLength_pos : 0 < C.nativeLength I := by
  unfold Configuration.nativeLength Instance.nativeLength Instance.outputBase
    Theorem.nextPowerOfTwo
  positivity

def rows (wirings : C.CompiledWirings I) : C.Rows I :=
  fun share row =>
    let prefixRows : def_bits
        (SPRG.slotWiringLength (C.nativeLength I) C.generator.arity (C.matrixSide I)) :=
      bitsRight (n := SPRG.publicFieldLength (C.nativeLength I) C.constants.tapeExponent)
        (wirings share)
    SPRG.readSlotRow (C.nativeLength_pos I) prefixRows row

def inputSplitWidth : ℕ := C.sharingIndex I * C.extendedWidth I

def seedBlockCount : ℕ := C.shares I * C.matrixTypes I * C.matrixSide I

def encryptionPrefixWidth : ℕ :=
  C.padBits I + C.inputSplitWidth I + C.seedBlockCount I * C.seedTapeWidth I

theorem alpha_pos : 0 < alpha C.generator := by
  unfold alpha Theorem.feAlpha
  positivity

theorem alpha_lt_one : alpha C.generator < 1 := by
  have h : 2 ≤ stretchDenominator C.generator := by
    unfold FE1.stretchDenominator Theorem.stretchDenominator
    omega
  have h' : (2 : ℝ) ≤ stretchDenominator C.generator := by exact_mod_cast h
  unfold alpha Theorem.feAlpha
  exact (div_lt_one (by positivity)).2 (by linarith)

def descentPlan (rows : C.Rows I) (hk : 0 < C.levels) : C.Plan I :=
  DescentPlan.forSchedule (alpha C.generator) hk (Nat.two_pow_pos _) (C.alpha_pos)
    (constructionAdmissible hk C.alpha_pos C.alpha_lt_one)
    (C.pairing.elementLength .one (C.groupIndex I)) (C.pairing.elementLength .two (C.groupIndex I))
    (rootAddress rows (C.nativeLength_pos I))

end Configuration

structure PublicPlan (C : Configuration) (I : Instance) where
  descent : C.Plan I
  instructions : InstructionList C.levels

def publicPlan (C : Configuration) (I : Instance) (rows : C.Rows I)
    (hk : 0 < C.levels) : PublicPlan C I :=
  let D := C.descentPlan I rows hk
  let literals := rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) C.generator.arity (C.nativeLength I)
  ⟨D, D.instructionList C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (C.encryptionPrefixWidth I)
    literals (seedPointers (C.gridLog I) (C.shares I) (C.matrixTypes I) (C.nativeLength I))⟩

namespace InstructionList

variable {C : Configuration} {I : Instance} (ins : InstructionList C.levels)

abbrev firstWidth (t : Fin C.levels) : ℕ :=
  ins.firstCount C.pairing (C.groupIndex I) (C.rootBlocks I) t

abbrev secondWidth (t : Fin C.levels) : ℕ :=
  ins.secondCount C.pairing (C.groupIndex I) t

abbrev columns (t : Fin C.levels) : ℕ :=
  ins.keyColumnCount C.pairing (C.groupIndex I) (C.rootColumns I) t

end InstructionList

namespace PublicPlan

variable {C : Configuration} {I : Instance} (P : PublicPlan C I)

abbrev firstWidth := P.instructions.firstWidth (C := C) (I := I)
abbrev secondWidth := P.instructions.secondWidth (C := C) (I := I)
abbrev columns := P.instructions.columns (C := C) (I := I)

def selectionCoefficient (t : Fin C.levels) (column : Fin (P.columns t)) :
    QuadForm ℤ (P.firstWidth t) (P.secondWidth t) := by
  let D := P.descent
  let F := C.pairing
  let κ := C.groupIndex I
  exact ((P.instructions.incoming t).find? fun S =>
      S.columnStart ≤ column.val && column.val < S.columnStart + (S.outputOrder F κ).length).elim
    0 fun S =>
      ((D.selectionNodes (t.val - 1)).find? fun n => n.1.val == S.node).elim 0 fun n =>
        let shape := D.nodeAt n
        let slots := selectorOutputOrder F κ (D.schedule.r (C.matrixSide I) n.2)
          (D.grids n) (D.matchings n)
        (slots[column.val - S.columnStart]?).elim 0 fun slot =>
          let div := D.schedule.B_dvd_of_admissible (C.matrixSide I) D.rowsPos D.admissible n.2
          let read := fun addr code => selectorExtendCoefficient
            (descentLevelCoefficient D.schedule D.addresses D.forestShapes t.val addr code)
          let left := selectorSegmentSlots S.firstStart
            (selectorLeftOrder F κ (D.schedule.r (C.matrixSide I) n.2) (D.grids n) (D.matchings n))
          let right := selectorSegmentSlots S.secondStart
            (selectorRightOrder F κ (D.schedule.r (C.matrixSide I) n.2) (D.grids n) (D.matchings n))
          selectorColumn
            (selectorWeightedCoefficient F κ D.schedule n.2 (D.nodeAddresses n) shape.shape
              shape.address div read slot) left right slot

abbrev SharingData :=
  Sharing.SharingPublic (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I)
    (C.formulaBound I) (C.extendedWidth I)

def coefficient (rows : C.Rows I) (data : SharingData (C := C) (I := I))
    (t : Fin C.levels) (column : Fin (P.columns t)) :
    QuadForm ℤ (P.firstWidth t) (P.secondWidth t) :=
  if t.val = 0 then
    if j : column.val < C.rootColumns I then
      let a := (rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
        (C.sharingIndex I) (C.formulaBound I)).symm ⟨_, j⟩
      let coeff := rootColumn data rows P.descent.paddedRootCoefficients a
      fun (i, j) => selectorExtendCoefficient (fun l r => coeff (l, r)) i j
    else 0
  else P.selectionCoefficient t column

end PublicPlan

end Obfuscation.FE1

end
