module

public import Obfuscation.Lib.FE1.PaddedJointFormTable
public import Obfuscation.Lib.FE1.PaddedNativeParserFunctionalKey
public import Obfuscation.Lib.FE1.PaddedJointRootEntry
import Obfuscation.Lib.FE1.SchemeLayoutRead
import Obfuscation.Lib.FE1.SchemeSetupFacts
import Obfuscation.Lib.FE1.NativeReadLaw
import Obfuscation.Proofs.def_instruction_list

/-!
Checks the native level-zero form table from a root-term reader and the
computed selected layout and compiled wirings.
Outside Lean: cslib-frontier's `optionGetDWithInput`, `bitsAppend`,
and polynomial-time product and composition laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

def paddedJointRawLayout (C : Configuration) (p : FEParameters × List Bool) : RawDecryptLayout :=
  let shape := (jointParametersShape p.1, p.1.2.2.2)
  let word := WordParser.natWord p.1.2.2.2 ++ paddedJointSelectedLayoutWord C p
  (readRawKeyLayout (rawKeyLayoutShape C shape, word)).getD ([], [])

theorem paddedJointRawLayout_polyTime (C : Configuration) :
    ComputableInPolyTime (paddedJointRawLayout C) jointFunctionInputEncoding RawDecryptLayoutEncoding := by
  let h := id' (encIn := jointFunctionInputEncoding)
  let shape := jointParametersShape_polyTime.comp h.fst'
  let arity := h.fst'.snd'.snd'.snd'
  let dims := (computable_rawKeyLayoutShape C).comp (shape.prod arity)
  let word := (jointNatWord_polyTime.comp arity).bitsAppend (paddedJointSelectedLayoutWord_polyTime C)
  exact optionGetDWithInput (computable_readRawKeyLayout.comp (dims.prod word)) (const ([], []))

theorem paddedJointRawLayout_eq {C : Configuration} {I : Instance} {o : ℕ}
    (shape : C.ValidInstance I) (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S) :
    paddedJointRawLayout C ((I.security, I.messageWidth, I.functionCap, o), List.ofFn (def_code f)) =
      rawDecryptLayout S.layout := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  have selected := (prepared_layout_sharing_eq f tape prepared).1
  unfold paddedJointRawLayout
  rw [paddedJointSelectedLayoutWord_eq shape f selected]
  simp only [jointParametersShape, rawKeyLayoutShape, hI, readRawKeyLayout_eq]
  change ((readKeyLayoutWord (C.gridLog I) I.messageWidth o (keyLayoutWord o S.layout)).map
    rawDecryptLayout).getD ([], []) = _
  rw [readKeyLayoutWord_keyLayoutWord, readLayoutWord_layoutWord]
  rfl

def paddedJointRootEntry (C : Configuration) (hk : 0 < C.levels) (terms : JointRootTerms)
    (p : JointFormEntryInput) : ℤ :=
  let fn := (p.1.1.1.1, p.1.1.1.2.1)
  let wire := (jointParametersShape fn.1, p.1.1.2)
  paddedJointLiveRootEntry C hk terms ((wire, paddedJointRawLayout C fn), p.2)

theorem paddedJointRootEntry_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels)
    {terms : JointRootTerms} (hTerms : ComputableInPolyTime terms jointRootTermsInputEncoding
      (encList TerminalRootTermEncoding)) :
    ComputableInPolyTime (paddedJointRootEntry C hk terms) jointFormEntryInputEncoding encIntBin := by
  let p := id' (encIn := jointFormEntryInputEncoding)
  let fn := p.fst'.fst'.fst'
  let shape := jointParametersShape_polyTime.comp fn.fst'
  let layout := (paddedJointRawLayout_polyTime C).comp (fn.fst'.prod fn.snd'.fst')
  let wire := shape.prod p.fst'.fst'.snd'
  exact (paddedJointLiveRootEntry_polyTime C valid hk hTerms).comp ((wire.prod layout).prod p.snd')

def paddedJointRootForms (C : Configuration) (hk : 0 < C.levels) (terms : JointRootTerms) :
    JointFormsInput → List (List ℤ) :=
  paddedJointFormTable 0 (paddedJointRootEntry C hk terms)

theorem paddedJointRootForms_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels)
    {terms : JointRootTerms} (hTerms : ComputableInPolyTime terms jointRootTermsInputEncoding
      (encList TerminalRootTermEncoding)) :
    ComputableInPolyTime (paddedJointRootForms C hk terms) jointFormsInputEncoding jointFormsOutputEncoding :=
  paddedJointFormTable_polyTime 0 (paddedJointRootEntry_polyTime C valid hk hTerms)

theorem paddedJointRootEntry_eq {C : Configuration} {I : Instance} {o : ℕ}
    (valid : C.Valid) (shape : C.ValidInstance I) (hk : 0 < C.levels)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool) (S : SetupPlan C I o)
    (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S)
    {terms : JointRootTerms} (hTerms : ∀ c : TerminalRootColumn C I,
      terms ((I.security, I.messageWidth, I.functionCap), rawDecryptLayout S.layout,
        (rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
          (C.sharingIndex I) (C.formulaBound I) c).val) = terminalRootColumnTerms S.sharing c)
    (q : Fin (S.plan.columns ⟨0, hk⟩)) (i : Fin (S.plan.firstWidth ⟨0, hk⟩))
    (j : Fin (S.plan.secondWidth ⟨0, hk⟩)) :
    paddedJointRootEntry C hk terms (S.jointFormsInput f tape, q.val, i.val, j.val) =
      S.plan.coefficient (C.rows I S.wirings) S.sharing ⟨0, hk⟩ q (i, j) := by
  have hPlan : S.plan = publicPlan C I (C.rows I S.wirings) hk :=
    (paddedJointPreparedFields f tape prepared).2.1
  have correct : S.plan.InstructionsCorrect := by
    rw [hPlan]
    exact (def_instruction_list C I valid shape hk S.wirings).1
  let fn : FEParameters × List Bool := ((I.security, I.messageWidth, I.functionCap, o), List.ofFn (def_code f))
  have hRead : paddedJointRawLayout C fn = rawDecryptLayout S.layout :=
    paddedJointRawLayout_eq shape f tape prepared
  let wires := (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings)
  change paddedJointLiveRootEntry C hk terms
    ((((I.security, I.messageWidth, I.functionCap), wires), paddedJointRawLayout C fn), q.val, i.val, j.val) = _
  rw [hRead]
  exact paddedJointLiveRootEntry_eq hk S hPlan correct hTerms q i j

theorem paddedJointRootForms_eq {C : Configuration} {I : Instance} {o : ℕ}
    (valid : C.Valid) (shape : C.ValidInstance I) (hk : 0 < C.levels)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool) (S : SetupPlan C I o)
    (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S)
    {terms : JointRootTerms} (hTerms : ∀ c : TerminalRootColumn C I,
      terms ((I.security, I.messageWidth, I.functionCap), rawDecryptLayout S.layout,
        (rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
          (C.sharingIndex I) (C.formulaBound I) c).val) = terminalRootColumnTerms S.sharing c) :
    paddedJointRootForms C hk terms (S.jointFormsInput f tape) = S.jointFormsOutput ⟨0, hk⟩ :=
  paddedJointFormTable_eq f tape S ⟨0, hk⟩ (paddedJointRootEntry_eq valid shape hk f tape S prepared hTerms)

end Obfuscation.FE1

end
