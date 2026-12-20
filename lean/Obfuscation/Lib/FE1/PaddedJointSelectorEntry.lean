module

public import Obfuscation.Lib.FE1.PaddedJointLivePlan
public import Obfuscation.Lib.FE1.TerminalLiveSelectorCoefficient

/-!
Checks the uniform positive-level coefficient reader for the computed
compiled wirings and all native columns and matrix entries.
Outside Lean: cslib-frontier's `ComputableInPolyTime.comp`,
`ComputableInPolyTime.prod` and unary arithmetic composition.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

abbrev JointSelectorEntryInput := PrinterInput × ℕ × ℕ × ℕ

abbrev jointSelectorEntryInputEncoding : JointSelectorEntryInput ↪ List Bool :=
  encProd printerEncoding (encProd encUnary (encProd encUnary encUnary))

private theorem jointTerminalWiringInputWidth_polyTime (C : Configuration) :
    ComputableInPolyTime (fun p => C.terminalWiringInputWidth (instanceOfShape p)) shapeEncoding encUnary := by
  let M := computable_matrixSide C
  let slots := unary_mul' (computable_matrixTypes C) (unary_mul' M M)
  let shares := computable_shares C
  exact unary_add' (unary_mul' shares (computable_wiringWidth C)) (unary_mul' shares slots)

def paddedJointSelectorEntry (C : Configuration) (hk : 0 < C.levels) (old : ℕ)
    (p : JointSelectorEntryInput) : ℤ :=
  let I := instanceOfShape p.1.1
  terminalLiveSelectorCoefficient C.levels old
    (terminalLiveSelectorAdvice C I hk p.2.1 p.2.2.1 p.2.2.2, paddedJointWiringSource C p.1)

theorem paddedJointSelectorEntry_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels) (old : ℕ) :
    ComputableInPolyTime (paddedJointSelectorEntry C hk old) jointSelectorEntryInputEncoding encIntBin := by
  let p := id' (encIn := jointSelectorEntryInputEncoding)
  let shape := p.fst'.fst'
  let layout := (jointTerminalLayoutAdvice_polyTime C valid hk (jointRootWireTable_exact_polyTime C)).comp shape
  let level := (jointTerminalLiveAdvice_polyTime C valid hk (jointRootWireTable_exact_polyTime C)).comp shape
  let width := (jointTerminalWiringInputWidth_polyTime C).comp shape
  let bits := (jointOrderBits_polyTime C).comp shape
  let indices := p.snd'.fst'.prod (bits.prod p.snd'.snd')
  exact (terminalLiveSelectorCoefficient_polyTime C.levels old).comp
    (((layout.prod width).prod (level.prod indices)).prod ((paddedJointWiringSource_polyTime C).comp p.fst'))

theorem paddedJointSelectorEntry_eq {C : Configuration} {I : Instance} {o : ℕ}
    (S : SetupPlan C I o) (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (level : TerminalSuffixIndex C)
    (q : Fin (S.plan.columns S.orderLaterLevels[level.val]))
    (i : Fin (S.plan.firstWidth S.orderLaterLevels[level.val]))
    (j : Fin (S.plan.secondWidth S.orderLaterLevels[level.val])) :
    paddedJointSelectorEntry C S.hk level.val
      (((I.security, I.messageWidth, I.functionCap), (List.finRange (C.shares I)).flatMap (List.ofFn ∘ S.wirings)),
        q.val, i.val, j.val) =
      S.plan.selectionCoefficient S.orderLaterLevels[level.val] q (i, j) := by
  have hI : instanceOfShape (I.security, I.messageWidth, I.functionCap) = I := by cases I; rfl
  unfold paddedJointSelectorEntry
  simp only [hI, paddedJointWiringSource_eq]
  exact S.terminalLiveSelectorCoefficient_eq (S.wirings, fun _ _ _ _ => false) rfl hPlan level q i j

end Obfuscation.FE1

end
