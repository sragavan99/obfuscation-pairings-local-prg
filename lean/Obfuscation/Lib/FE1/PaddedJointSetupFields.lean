module

public import Obfuscation.Lib.FE1.PaddedJointLayout
public import Obfuscation.Lib.FE1.PaddedJointWirings
public import Obfuscation.Lib.FE1.TerminalLevelOffsets
import Obfuscation.Lib.FE1.OrderRootLaw
import Obfuscation.Lib.FE1.OrderSelectorJoins
import Obfuscation.Lib.FE1.OrderQuadCodec
import Obfuscation.Lib.FE1.PublicWorkSetup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-!
Checks the exact prepared setup fields and the polynomial-time construction of
each quadratic level's dimensions, sampled group, scalar tape slice, and draws.
Outside Lean: cslib-frontier's `mapConst`, `unary_sum`, `bitsDropWithInput`,
and `Circuit.ofCode_code`, and Mathlib's `List.sum_ofFn`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

abbrev JointLevelInput := PrinterInput × TerminalLayoutInput
abbrev jointLevelInputEncoding := encProd printerEncoding TerminalLayoutInputEncoding

def jointLevelTapeStart (C : Configuration) (p : JointLevelInput) (t : ℕ) : ℕ :=
  let ell := C.scalarTapeWidth (instanceOfShape p.1.1)
  ((List.finRange C.levels).map fun s =>
    let shape := terminalLevelShape p.2 s.val
    if s.val < t then jointQuadScalarCount shape.1 shape.2.1 * ell else 0).sum

theorem jointLevelTapeStart_polyTime (C : Configuration) (t : ℕ) :
    ComputableInPolyTime (fun p : JointLevelInput => jointLevelTapeStart C p t)
      jointLevelInputEncoding encUnary := by
  let p := id' (encIn := jointLevelInputEncoding)
  let draw := (computable_drawBits C).comp p.fst'.fst'
  apply unary_sum.comp
  apply mapConst (List.finRange C.levels)
  intro s _
  split
  · let dims := (terminalLevelShape_polyTime s.val).comp p.snd'
    exact unary_mul' (jointQuadScalarCount_polyTime dims.fst' dims.snd'.fst') draw
  · exact const 0

theorem jointLevelTapeStart_eq {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)
    (t : Fin C.levels) (tape : List Bool) :
    jointLevelTapeStart C (((I.security, I.messageWidth, I.functionCap), tape), S.terminalNativeLayout) t.val =
      S.levelTapeStart t := by
  unfold jointLevelTapeStart
  dsimp only
  rw [← List.ofFn_eq_map, List.sum_ofFn, SetupPlan.levelTapeStart]
  apply Finset.sum_congr rfl
  intro s _
  simp only [SetupPlan.terminalNativeLayout, terminalLevelShape_eq_native]
  rfl

theorem paddedJointPreparedFields {C : Configuration} {I : Instance} {o : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool) {S : SetupPlan C I o}
    (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S) :
    C.wiringsFromIndexTape I (tapeWord (C.indexTapeWidth I) 0 tape) = some S.wirings ∧
      S.plan = publicPlan C I (C.rows I S.wirings) S.hk ∧
      ∀ t : Fin C.levels, S.groups t = C.implementation.setupDescription (C.groupIndex I)
        (tapeWord (C.groupTapeWidth I) (C.indexTapeWidth I + t.val * C.groupTapeWidth I) tape) := by
  simp only [prepareSetup, Universal.readProgramCode_def_code, Circuit.ofCode_code,
    bind, Option.bind_some, dite_eq_left f.property, dite_eq_left S.hk] at prepared
  generalize hWires : C.wiringsFromIndexTape I (tapeWord (C.indexTapeWidth I) 0 tape) = w at prepared
  cases w with
  | none => cases prepared
  | some wires =>
    let groups := groupsOnTape C.implementation C.levels (C.groupIndex I) fun t =>
      tapeWord (C.groupTapeWidth I) (C.indexTapeWidth I + t.val * C.groupTapeWidth I) tape
    have core : prepareSetupFromPublic C I o f S.hk wires groups = some S := prepared
    have equalWires := prepareSetupFromPublic_wirings f S.hk wires groups S core
    have equalPlan := prepareSetupFromPublic_plan_groups f S.hk wires groups S core
    exact ⟨congrArg some equalWires.symm, equalWires ▸ equalPlan.1, fun t =>
      congrFun equalPlan.2 t⟩

def paddedJointLevelGroup (C : Configuration) (t : ℕ) (p : PrinterInput) : PaddedDecryptGroup :=
  (C.groupIndex (instanceOfShape p.1), paddedJointGroupWord C t p)

theorem paddedJointLevelGroup_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedJointLevelGroup C t) printerEncoding PaddedDecryptGroupEncoding :=
  ((computable_groupIndex C).comp (fst shapeEncoding encBits)).prod (paddedJointGroupWord_polyTime C valid t)

private theorem paddedJointLevelGroup_eq {C : Configuration} {I : Instance} {o : ℕ}
    (valid : C.Valid) (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S)
    (t : Fin C.levels) :
    paddedJointLevelGroup C t.val ((I.security, I.messageWidth, I.functionCap), tape) =
      (EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups t)).paddedDecryptGroup := by
  unfold paddedJointLevelGroup
  rw [paddedJointGroupWord_eq C valid]
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  change (_,
    List.ofFn (C.pairing.encodeDesc (C.groupIndex I)
      (C.implementation.setupDescription (C.groupIndex I)
        (tapeWord (C.groupTapeWidth I) (C.indexTapeWidth I + t.val * C.groupTapeWidth I) tape)))) = _
  rw [(paddedJointPreparedFields f tape prepared).2.2 t]
  rfl

def paddedJointLevelOrder (C : Configuration) (t : ℕ) (p : PrinterInput) : ℕ :=
  paddedDecryptOrder C.pairing (paddedJointLevelGroup C t p)

theorem paddedJointLevelOrder_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedJointLevelOrder C t) printerEncoding encNat :=
  (paddedDecryptOrder_polyTime valid.2.1).comp (paddedJointLevelGroup_polyTime C valid t)

theorem paddedJointLevelOrder_eq {C : Configuration} {I : Instance} {o : ℕ}
    (valid : C.Valid) (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S)
    (t : Fin C.levels) :
    paddedJointLevelOrder C t.val ((I.security, I.messageWidth, I.functionCap), tape) =
      C.pairing.order (C.groupIndex I) (S.groups t) := by
  unfold paddedJointLevelOrder
  rw [paddedJointLevelGroup_eq valid f tape prepared, paddedDecryptOrder_eq, EncodedGroup.ofDescription_order]

def paddedJointLevelDrawInput (C : Configuration) (t : ℕ) (p : JointLevelInput) : JointQuadDrawInput :=
  let I := instanceOfShape p.1.1
  let shape := terminalLevelShape p.2 t
  ((shape.1, shape.2.1, C.scalarTapeWidth I, paddedJointLevelOrder C t p.1),
    p.1.2.drop (C.setupPrefixWidth I + jointLevelTapeStart C p t))

theorem paddedJointLevelDrawInput_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedJointLevelDrawInput C t)
      jointLevelInputEncoding jointQuadDrawInputEncoding := by
  let p := id' (encIn := jointLevelInputEncoding)
  let dims := (terminalLevelShape_polyTime t).comp p.snd'
  let width := (computable_drawBits C).comp p.fst'.fst'
  let order := (paddedJointLevelOrder_polyTime C valid t).comp p.fst'
  let head :=  (paddedJointPrefixWidth_polyTime C valid).comp p.fst'.fst'
  exact (dims.fst'.prod (dims.snd'.fst'.prod (width.prod order))).prod
    (bitsDropWithInput p.fst'.snd' (unary_add' head (jointLevelTapeStart_polyTime C t)))

theorem paddedJointLevelDrawInput_eq {C : Configuration} {I : Instance} {o : ℕ}
    (valid : C.Valid) (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S)
    (t : Fin C.levels) :
    paddedJointLevelDrawInput C t.val (((I.security, I.messageWidth, I.functionCap), tape), S.terminalNativeLayout) =
      S.jointQuadDrawInput t (tape.drop (C.setupPrefixWidth I)) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold paddedJointLevelDrawInput SetupPlan.jointQuadDrawInput
  simp only [hI, SetupPlan.terminalNativeLayout, terminalLevelShape_eq_native,
    paddedJointLevelOrder_eq valid f tape prepared, List.drop_drop]
  rw [← SetupPlan.terminalNativeLayout, jointLevelTapeStart_eq]

def paddedJointLevelPublicInput (C : Configuration) (t : ℕ) (p : JointLevelInput) : JointQuadPublicInput :=
  let draw := paddedJointLevelDrawInput C t p
  (paddedJointLevelGroup C t p.1, draw.1.1, draw.1.2.1, jointQuadScalarDraws draw)

theorem paddedJointLevelPublicInput_polyTime (C : Configuration) (valid : C.Valid) (t : ℕ) :
    ComputableInPolyTime (paddedJointLevelPublicInput C t)
      jointLevelInputEncoding jointQuadPublicInputEncoding := by
  let draw := paddedJointLevelDrawInput_polyTime C valid t
  let group := (paddedJointLevelGroup_polyTime C valid t).comp (fst printerEncoding TerminalLayoutInputEncoding)
  exact group.prod (draw.fst'.fst'.prod (draw.fst'.snd'.fst'.prod (jointQuadScalarDraws_polyTime.comp draw)))

theorem paddedJointLevelPublicInput_eq {C : Configuration} {I : Instance} {o : ℕ}
    (valid : C.Valid) (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S)
    (t : Fin C.levels) :
    paddedJointLevelPublicInput C t.val (((I.security, I.messageWidth, I.functionCap), tape), S.terminalNativeLayout) =
      S.jointQuadPublicInput t (tape.drop (C.setupPrefixWidth I)) := by
  unfold paddedJointLevelPublicInput SetupPlan.jointQuadPublicInput
  dsimp only
  rw [paddedJointLevelDrawInput_eq valid f tape prepared, paddedJointLevelGroup_eq valid f tape prepared]
  rfl

end Obfuscation.FE1

end
