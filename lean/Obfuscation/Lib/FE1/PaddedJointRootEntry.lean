module

public import Obfuscation.Lib.FE1.PaddedJointRootTables
public import Obfuscation.Lib.FE1.PaddedDecryptLayout
public import Obfuscation.Lib.FE1.TerminalLiveRootCoefficient

/-!
Checks the live scalar coefficient at level zero from the raw layout,
compiled wirings and the root term reader.
Outside Lean: cslib-frontier's polynomial-time product and composition laws,
and Mathlib's `Equiv.apply_symm_apply` and `Fin.val_cast`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

abbrev JointRootTerms := Shape × RawDecryptLayout × ℕ → List TerminalRootTerm

abbrev jointRootTermsInputEncoding := encProd shapeEncoding (encProd RawDecryptLayoutEncoding encUnary)

abbrev JointLiveRootEntryInput := (PrinterInput × RawDecryptLayout) × ℕ × ℕ × ℕ

abbrev jointLiveRootEntryInputEncoding : JointLiveRootEntryInput ↪ List Bool :=
  encProd (encProd printerEncoding RawDecryptLayoutEncoding) (encProd encUnary (encProd encUnary encUnary))

def paddedJointLiveRootEntry (C : Configuration) (hk : 0 < C.levels) (terms : JointRootTerms)
    (p : JointLiveRootEntryInput) : ℤ :=
  let wire := p.1.1
  let shape := wire.1
  let I := instanceOfShape shape
  let col := p.2.1
  let cell := (rawRootColumnAt (rootAdviceDimensions C shape) col).1
  let advised := terms (shape, p.1.2, col)
  terminalLiveRootCoefficient C.levels
    ((terminalLiveLevelAdvice C I hk, cell, p.2.2, advised), paddedJointWiringSource C wire)

theorem paddedJointLiveRootEntry_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels)
    {terms : JointRootTerms} (hTerms : ComputableInPolyTime terms jointRootTermsInputEncoding
      (encList TerminalRootTermEncoding)) :
    ComputableInPolyTime (paddedJointLiveRootEntry C hk terms) jointLiveRootEntryInputEncoding encIntBin := by
  let p := id' (encIn := jointLiveRootEntryInputEncoding)
  let shape := p.fst'.fst'.fst'
  let col := p.snd'.fst'
  let level := (jointTerminalLiveAdvice_polyTime C valid hk (jointRootWireTable_exact_polyTime C)).comp shape
  let cell := (computable_rawRootColumnAt.comp (((computable_rootAdviceDimensions C).comp shape).prod col)).fst'
  let table := hTerms.comp (shape.prod (p.fst'.snd'.prod col))
  let wiring := (paddedJointWiringSource_polyTime C).comp p.fst'.fst'
  exact (terminalLiveRootCoefficient_polyTime C.levels).comp
    ((level.prod (cell.prod (p.snd'.snd'.prod table))).prod wiring)

theorem paddedJointLiveRootEntry_eq {C : Configuration} {I : Instance} {o : ℕ}
    (hk : 0 < C.levels) (S : SetupPlan C I o)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) hk) (correct : S.plan.InstructionsCorrect)
    {terms : JointRootTerms} (hTerms : ∀ c : TerminalRootColumn C I,
      terms ((I.security, I.messageWidth, I.functionCap), rawDecryptLayout S.layout,
        (rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
          (C.sharingIndex I) (C.formulaBound I) c).val) = terminalRootColumnTerms S.sharing c)
    (q : Fin (S.plan.columns ⟨0, hk⟩)) (i : Fin (S.plan.firstWidth ⟨0, hk⟩))
    (j : Fin (S.plan.secondWidth ⟨0, hk⟩)) :
    paddedJointLiveRootEntry C hk terms
      ((((I.security, I.messageWidth, I.functionCap), (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings)),
        rawDecryptLayout S.layout), q.val, i.val, j.val) =
      S.plan.coefficient (C.rows I S.wirings) S.sharing ⟨0, hk⟩ q (i, j) := by
  let triple := (I.security, I.messageWidth, I.functionCap)
  let ordinal := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
    (C.sharingIndex I) (C.formulaBound I)
  let col := ordinal.symm (Fin.cast (S.plan.terminalRootColumns hk) q)
  have hCol : (ordinal col).val = q.val := by simp only [col, Equiv.apply_symm_apply, Fin.val_cast]
  have hI : instanceOfShape triple = I := by cases I; rfl
  have hDim : rootAdviceDimensions C triple = (C.gridLog I, C.scalarTapeWidth I, C.groupW I,
      C.sharingIndex I, C.formulaBound I, I.messageWidth, C.matrixSide I) := by
    unfold rootAdviceDimensions
    rw [hI]
  have hCell : (rawRootColumnAt (rootAdviceDimensions C triple) q.val).1 =
      (col.1.1.val, col.1.2.val) := by
    rw [hDim, ← hCol]
    exact congrArg Prod.fst (rawRootColumnAt_eq col)
  have hAdvice : terms (triple, rawDecryptLayout S.layout, q.val) = terminalRootColumnTerms S.sharing col := by
    rw [← hCol]
    exact hTerms col
  let wires := (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings)
  change terminalLiveRootCoefficient C.levels
    ((terminalLiveLevelAdvice C (instanceOfShape triple) hk, (rawRootColumnAt (rootAdviceDimensions C triple) q.val).1,
      (i.val, j.val), terms (triple, rawDecryptLayout S.layout, q.val)), paddedJointWiringSource C (triple, wires)) = _
  rw [hI, hCell, hAdvice]
  rw [show paddedJointWiringSource C (triple, wires) =
    List.ofFn (terminalWiringSource (S.wirings, fun _ _ _ _ => false)) from paddedJointWiringSource_eq C I S.wirings]
  exact S.plan.terminalRootCoefficient_eq hk S.sharing (S.wirings, fun _ _ _ _ => false) hPlan correct q i j

end Obfuscation.FE1

end
