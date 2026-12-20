module

public import Obfuscation.Lib.FE1.PaddedJointLivePlan
import Obfuscation.Lib.FE1.PublicWorkSetup

/-!
Checks joint generation of the two native keys from a polynomial-time
per-level form printer, on the complete supported input and tape domain.
Outside Lean: cslib-frontier's `ComputableInPolyTime.prod`, `mapConst`,
and `ComputableInPolyTime.comp`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

/-- Function input and setup tape, followed by compiled wirings and terminal dimensions. -/
abbrev JointFormsInput := (PaddedJointInput × List Bool) × TerminalLayoutInput

abbrev jointFormsInputEncoding : JointFormsInput ↪ List Bool :=
  encProd (encProd paddedJointInputEncoding encBits) TerminalLayoutInputEncoding

abbrev jointFormsOutputEncoding : List (List ℤ) ↪ List Bool := encList (encList encIntBin)

def SetupPlan.jointFormsInput {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool) : JointFormsInput :=
  ((((I.security, I.messageWidth, I.functionCap, o), List.ofFn (def_code f), tape),
      (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings)), S.terminalNativeLayout)

def SetupPlan.jointFormsOutput {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)
    (t : Fin C.levels) : List (List ℤ) :=
  List.ofFn fun col : Fin (S.plan.columns t) =>
    jointQuadFormWord (S.plan.coefficient (C.rows I S.wirings) S.sharing t col)

abbrev JointFormsLaw (C : Configuration) (forms : Fin C.levels → JointFormsInput → List (List ℤ)) : Prop :=
  ∀ (I : Instance), C.ValidInstance I → ∀ (o : ℕ)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool) (S : SetupPlan C I o),
    prepareSetup C I o (List.ofFn (def_code f)) tape = some S →
    ∀ t, forms t (S.jointFormsInput f tape) = S.jointFormsOutput t

def paddedJointFormsInput (C : Configuration) (hk : 0 < C.levels) (wire : PrinterInput → List Bool)
    (p : PaddedJointInput) : JointFormsInput :=
  let shape := jointParametersShape p.1
  let wires := wire (shape, p.2.2)
  ((p, wires), paddedJointTerminalLayout C hk (shape, wires))

theorem paddedJointFormsInput_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels)
    {wire : PrinterInput → List Bool} (hWire : ComputableInPolyTime wire printerEncoding encBits) :
    ComputableInPolyTime (paddedJointFormsInput C hk wire) paddedJointInputEncoding jointFormsInputEncoding := by
  let p := id' (encIn := paddedJointInputEncoding)
  let shape := jointParametersShape_polyTime.comp p.fst'
  let wires := hWire.comp (shape.prod p.snd'.snd')
  exact (p.prod wires).prod ((paddedJointTerminalLayout_polyTime C valid hk).comp (shape.prod wires))

def paddedJointSetupNativeInput (C : Configuration) (hk : 0 < C.levels) (wire : PrinterInput → List Bool)
    (forms : Fin C.levels → JointFormsInput → List (List ℤ)) (p : PaddedJointInput) : JointNativeInput :=
  let shape := jointParametersShape p.1
  let f := paddedJointFormsInput C hk wire p
  let inputs := ((shape, p.2.2), f.2)
  ((shape, f.1.2), (paddedJointInstructionWord C hk (shape, f.1.2), paddedJointLayoutFrame C (p.1, p.2.1)),
    (List.finRange C.levels).map fun t =>
      (paddedJointLevelPublicInput C t.val inputs, paddedJointLevelOrder C t.val inputs.1, forms t f))

theorem paddedJointSetupNativeInput_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels)
    {wire : PrinterInput → List Bool} (hWire : ComputableInPolyTime wire printerEncoding encBits)
    {forms : Fin C.levels → JointFormsInput → List (List ℤ)}
    (hForms : ∀ t, ComputableInPolyTime (forms t) jointFormsInputEncoding jointFormsOutputEncoding) :
    ComputableInPolyTime (paddedJointSetupNativeInput C hk wire forms) paddedJointInputEncoding jointNativeInputEncoding := by
  let p := id' (encIn := paddedJointInputEncoding)
  let shape := jointParametersShape_polyTime.comp p.fst'
  let f := paddedJointFormsInput_polyTime C valid hk hWire
  let inputs := (shape.prod p.snd'.snd').prod f.snd'
  let wireData := shape.prod f.fst'.snd'
  let instructions := (paddedJointInstructionWord_polyTime C valid hk).comp wireData
  let layout := (paddedJointLayoutFrame_polyTime C).comp (p.fst'.prod p.snd'.fst')
  refine wireData.prod ((instructions.prod layout).prod ?_)
  apply mapConst (List.finRange C.levels)
  intro t _
  exact ((paddedJointLevelPublicInput_polyTime C valid t.val).comp inputs).prod
    (((paddedJointLevelOrder_polyTime C valid t.val).comp inputs.fst').prod ((hForms t).comp f))

theorem exists_paddedJointNativeMachine (C : Configuration) (valid : C.Valid)
    (forms : Fin C.levels → JointFormsInput → List (List ℤ))
    (hForms : ∀ t, ComputableInPolyTime (forms t) jointFormsInputEncoding jointFormsOutputEncoding)
    (hFormsLaw : JointFormsLaw C forms) :
    ∃ run : PaddedJointInput → List Bool × List Bool,
      ComputableInPolyTime run paddedJointInputEncoding (encProd encBits encBits) ∧
      ∀ (I : Instance), C.ValidInstance I → ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o) tape,
        run ((I.security, I.messageWidth, I.functionCap, o), List.ofFn (def_code f), tape) =
          setup C I o (List.ofFn (def_code f)) tape := by
  obtain ⟨wire, hWire, computesWire⟩ := exists_paddedJointWirings C valid
  let hk := C.levels_pos valid
  let native := paddedJointSetupNativeInput C hk wire forms
  refine ⟨jointNativeWords C.pairing ∘ native, (jointNativeWords_polyTime valid.2.1).comp
    (paddedJointSetupNativeInput_polyTime C valid hk hWire hForms), ?_⟩
  intro I shape o f tape
  obtain ⟨S, prepared⟩ := prepareSetup_some valid shape f tape
  let p : PaddedJointInput := ((I.security, I.messageWidth, I.functionCap, o), List.ofFn (def_code f), tape)
  let tail := tape.drop (C.setupPrefixWidth I)
  let wires := (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings)
  let triple : Shape := (I.security, I.messageWidth, I.functionCap)
  have hI : instanceOfShape triple = I := by cases I; rfl
  have hWireLaw := computesWire (triple, tape)
  change C.ValidInstance (instanceOfShape triple) → _ at hWireLaw
  rw [hI] at hWireLaw
  have hPacked : wire (triple, tape) = wires :=
    hWireLaw shape S.wirings (paddedJointPreparedFields f tape prepared).1
  have hLayout : paddedJointTerminalLayout C hk (triple, wires) = S.terminalNativeLayout :=
    paddedJointTerminalLayout_eq f tape prepared hk
  have hInstr : paddedJointInstructionWord C hk (triple, wires) = S.plan.instructions.word :=
    paddedJointInstructionWord_eq f tape prepared hk
  have hFrame : paddedJointLayoutFrame C (p.1, p.2.1) = (S.issue tail).layoutFrame :=
    paddedJointPreparedLayoutFrame_eq shape f tape tail prepared
  have hFormsInput : paddedJointFormsInput C hk wire p = S.jointFormsInput f tape := by
    change ((p, wire (triple, tape)), paddedJointTerminalLayout C hk (triple, wire (triple, tape))) = _
    rw [hPacked, hLayout]
    rfl
  have hNative : native p = S.jointNativeInput tail := by
    unfold native paddedJointSetupNativeInput SetupPlan.jointNativeInput
    simp only [hFormsInput, SetupPlan.jointFormsInput]
    change ((triple, wires), (paddedJointInstructionWord C hk (triple, wires), paddedJointLayoutFrame C (p.1, p.2.1)),
      (List.finRange C.levels).map fun t =>
        (paddedJointLevelPublicInput C t.val ((triple, tape), S.terminalNativeLayout),
          paddedJointLevelOrder C t.val (triple, tape),
          forms t (S.jointFormsInput f tape))) =
      ((triple, wires), (S.plan.instructions.word, (S.issue tail).layoutFrame),
        (List.finRange C.levels).map fun t => S.jointQuadSecretInput t tail)
    rw [hInstr, hFrame]
    congr 1
    apply congrArg (Prod.mk (S.plan.instructions.word, (S.issue tail).layoutFrame))
    apply List.map_congr_left
    intro t _
    rw [paddedJointLevelPublicInput_eq valid f tape prepared, paddedJointLevelOrder_eq valid f tape prepared,
      hFormsLaw I shape o f tape S prepared]
    rfl
  change jointNativeWords C.pairing (native p) = _
  rw [hNative, S.jointNativeWords_eq]
  simp only [setup, prepared, Option.map_some, Option.getD_some, tail]

end Obfuscation.FE1

end
