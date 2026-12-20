module

public import Obfuscation.Lib.FE1.PaddedJointRootTables
public import Obfuscation.Lib.FE1.PaddedJointSetupFields

/-!
Checks the instance-uniform compiler for the native instruction word and the
terminal dimensions used by joint setup, on the computed compiled wirings.
Outside Lean: cslib-frontier's `ComputableInPolyTime.comp` and
`ComputableInPolyTime.prod`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

def paddedJointTerminalLayout (C : Configuration) (hk : 0 < C.levels) (p : PrinterInput) :
    TerminalLayoutInput :=
  terminalLayoutMachine C.levels (terminalLayoutAdvice C (instanceOfShape p.1) hk, paddedJointWiringSource C p)

theorem paddedJointTerminalLayout_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels) :
    ComputableInPolyTime (paddedJointTerminalLayout C hk) printerEncoding TerminalLayoutInputEncoding :=
  (terminalLayoutMachine_polyTime _).comp
    (((jointTerminalLayoutAdvice_polyTime C valid hk (jointRootWireTable_exact_polyTime C)).comp
      (fst shapeEncoding encBits)).prod (paddedJointWiringSource_polyTime C))

def paddedJointInstructionWord (C : Configuration) (hk : 0 < C.levels) (p : PrinterInput) : List Bool :=
  terminalLiveInstructionWord C.levels
    (terminalInstructionAdvice C (instanceOfShape p.1) hk, paddedJointWiringSource C p)

theorem paddedJointInstructionWord_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels) :
    ComputableInPolyTime (paddedJointInstructionWord C hk) printerEncoding encBits :=
  (terminalLiveInstructionWord_polyTime _).comp
    (((jointTerminalInstructionAdvice_polyTime C valid hk (jointRootWireTable_exact_polyTime C)
      (jointRootLiteralTable_exact_polyTime C)).comp (fst shapeEncoding encBits)).prod (paddedJointWiringSource_polyTime C))

theorem paddedJointInstructionWord_eq {C : Configuration} {I : Instance} {o : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S)
    (hk : 0 < C.levels) :
    paddedJointInstructionWord C hk
      ((I.security, I.messageWidth, I.functionCap), (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings)) =
      S.plan.instructions.word := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold paddedJointInstructionWord
  simp only [hI, paddedJointWiringSource_eq]
  rw [(paddedJointPreparedFields f tape prepared).2.1]
  exact terminalLiveInstructionWord_eq hk (S.wirings, fun _ _ _ _ => false)

theorem paddedJointTerminalLayout_eq {C : Configuration} {I : Instance} {o : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S)
    (hk : 0 < C.levels) :
    paddedJointTerminalLayout C hk
      ((I.security, I.messageWidth, I.functionCap), (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings)) =
      S.terminalNativeLayout := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold paddedJointTerminalLayout SetupPlan.terminalNativeLayout
  simp only [hI, paddedJointWiringSource_eq]
  rw [(paddedJointPreparedFields f tape prepared).2.1]
  exact terminalLayoutMachine_eq_native hk (S.wirings, fun _ _ _ _ => false)

end Obfuscation.FE1

end
