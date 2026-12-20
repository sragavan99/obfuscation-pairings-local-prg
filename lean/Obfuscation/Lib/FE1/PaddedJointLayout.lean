module

public import Obfuscation.Lib.FE1.PaddedJointNormalize
public import Obfuscation.Lib.FE1.PaddedJointNativeWords
public import Obfuscation.Lib.Routing.LayoutTime
import Obfuscation.Lib.FE1.RoutedLayout
import Obfuscation.Lib.FE1.SchemeSetupDimensions
import Obfuscation.Lib.FE1.SchemeSetupFacts
import Obfuscation.Lib.Routing.DemandBounds
import Obfuscation.Lib.Routing.NormalizeWellFormed
import Obfuscation.Proofs.lem_dims
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

/-!
Checks polynomial-time compilation and serialization of the selected FE routing
layout from the original function code, and the exact frame installed in the native
functional key.
Outside Lean: cslib-frontier's `undelimit_delimit_append`, `undelimit`,
`delimit`, and `bitsAppend`, and Mathlib's `Real.sq_sqrt`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

def jointParametersShape (p : FEParameters) : Shape := (p.1, p.2.1, p.2.2.1)

theorem jointParametersShape_polyTime : ComputableInPolyTime jointParametersShape feParameterEncoding shapeEncoding := by
  let p := id' (encIn := feParameterEncoding)
  exact p.fst'.prod (p.snd'.fst'.prod p.snd'.snd'.fst')

def paddedJointSelectedLayoutWord (C : Configuration) (p : FEParameters × List Bool) : List Bool :=
  Cslib.Encoding.undelimit (Routing.printLayoutData
    (C.matrixSide (instanceOfShape (jointParametersShape p.1)), jointRoutedNormalWord p))

theorem paddedJointSelectedLayoutWord_polyTime (C : Configuration) :
    ComputableInPolyTime (paddedJointSelectedLayoutWord C) jointFunctionInputEncoding encBits := by
  let p := id' (encIn := jointFunctionInputEncoding)
  let shape := jointParametersShape_polyTime.comp p.fst'
  let width := (computable_matrixSide C).comp shape
  exact undelimit.comp (Routing.printLayoutData_polyTime.comp (width.prod jointRoutedNormalWord_polyTime))

def paddedJointLayoutFrame (C : Configuration) (p : FEParameters × List Bool) : List Bool :=
  Cslib.Encoding.delimit (WordParser.natWord p.1.2.2.2 ++ paddedJointSelectedLayoutWord C p)

theorem paddedJointLayoutFrame_polyTime (C : Configuration) :
    ComputableInPolyTime (paddedJointLayoutFrame C) jointFunctionInputEncoding encBits := by
  let p := id' (encIn := jointFunctionInputEncoding)
  let arity := jointNatWord_polyTime.comp p.fst'.snd'.snd'.snd'
  exact ComputableInPolyTime.delimit.comp (arity.bitsAppend (paddedJointSelectedLayoutWord_polyTime C))

private theorem jointRoutedSiteDemand {C : Configuration} {I : Instance} {o : ℕ}
    (shape : C.ValidInstance I) (f : BoundedCircuit I.functionCap I.messageWidth o) :
    (routedNormalForm f.val).siteDemand ≤ Routing.siteCount (C.gridLog I) := by
  have width := (lem_dims C.generator C.compression C.constants I shape).1
  rw [← I.routingWidth_eq] at width
  have capacity : 16 * I.functionCap ≤ (C.matrixSide I)^2 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 4 * Real.sqrt I.functionCap by positivity) width 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h
    norm_num at h
    exact_mod_cast h
  have capPos := shape.2.2.1
  rw [Routing.siteCount_eq, ← pow_two]
  cases o with
  | zero =>
    change (dummyNormalForm I.messageWidth).siteDemand ≤ (C.matrixSide I)^2
    rw [dummyNormalForm_siteDemand]
    omega
  | succ o =>
    have needed := Routing.cap_demand f.val f.property
    change (Routing.normalize f.val).siteDemand ≤ (C.matrixSide I)^2
    omega

theorem paddedJointSelectedLayoutWord_eq {C : Configuration} {I : Instance} {o : ℕ}
    (shape : C.ValidInstance I) (f : BoundedCircuit I.functionCap I.messageWidth o)
    {layout : Routing.Layout (C.gridLog I) I.messageWidth (routedArity o)}
    (selected : selectedLayout (C.gridLog I) f.val = some layout) :
    paddedJointSelectedLayoutWord C ((I.security, I.messageWidth, I.functionCap, o), List.ofFn (def_code f)) =
      Routing.layoutWord layout := by
  have formed : (routedNormalForm f.val).WellFormed := by
    cases o with
    | zero => exact dummyNormalForm_wellFormed I.messageWidth
    | succ o => exact Routing.normalize_wellFormed f.val
  obtain ⟨compiled, run, same⟩ := Routing.printLayoutData_eq (routedNormalForm f.val)
    (gridLog_pos_of_shape shape) formed (jointRoutedSiteDemand shape f)
  have hSelected : compiled.selected = layout := by
    unfold selectedLayout at selected
    rw [run, Option.map_some, Option.some.injEq] at selected
    exact selected
  have hShape : instanceOfShape (jointParametersShape (I.security, I.messageWidth, I.functionCap, o)) = I := by
    cases I
    rfl
  unfold paddedJointSelectedLayoutWord
  rw [hShape, jointRoutedNormalWord_eq f, same]
  unfold Routing.compilationWord
  change Cslib.Encoding.undelimit (Cslib.Encoding.delimit (Routing.layoutWord compiled.selected) ++
    Routing.layoutWord compiled.complete) = _
  rw [Cslib.Encoding.undelimit_delimit_append, hSelected]

theorem paddedJointPreparedLayoutFrame_eq {C : Configuration} {I : Instance} {o : ℕ}
    (shape : C.ValidInstance I) (f : BoundedCircuit I.functionCap I.messageWidth o) (tape tail : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S) :
    paddedJointLayoutFrame C ((I.security, I.messageWidth, I.functionCap, o), List.ofFn (def_code f)) =
      (S.issue tail).layoutFrame := by
  unfold paddedJointLayoutFrame
  rw [paddedJointSelectedLayoutWord_eq shape f (prepared_layout_sharing_eq f tape prepared).1]
  rfl

end Obfuscation.FE1

end
