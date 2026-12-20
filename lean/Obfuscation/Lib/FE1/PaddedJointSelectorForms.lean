module

public import Obfuscation.Lib.FE1.PaddedJointFormTable
public import Obfuscation.Lib.FE1.PaddedJointSelectorEntry

/-!
Checks the positive-level selector forms in the native column order and
row-major coefficient order, and joins them with the separate level-zero
form printer.
Outside Lean: cslib-frontier's polynomial-time product and composition laws.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

def paddedJointSelectorFormsEntry (C : Configuration) (hk : 0 < C.levels) (old : ℕ)
    (p : JointFormEntryInput) : ℤ :=
  let wire := (jointParametersShape p.1.1.1.1, p.1.1.2)
  paddedJointSelectorEntry C hk old (wire, p.2)

def paddedJointSelectorForms (C : Configuration) (hk : 0 < C.levels) (old : ℕ) :
    JointFormsInput → List (List ℤ) :=
  paddedJointFormTable (old + 1) (paddedJointSelectorFormsEntry C hk old)

theorem paddedJointSelectorForms_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels) (old : ℕ) :
    ComputableInPolyTime (paddedJointSelectorForms C hk old) jointFormsInputEncoding jointFormsOutputEncoding := by
  let p := id' (encIn := jointFormEntryInputEncoding)
  let wire := (jointParametersShape_polyTime.comp p.fst'.fst'.fst'.fst').prod p.fst'.fst'.snd'
  exact paddedJointFormTable_polyTime _
    ((paddedJointSelectorEntry_polyTime C valid hk old).comp (wire.prod p.snd'))

theorem paddedJointSelectorForms_eq {C : Configuration} {I : Instance} {o : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool) (S : SetupPlan C I o)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (level : TerminalSuffixIndex C) :
    paddedJointSelectorForms C S.hk level.val (S.jointFormsInput f tape) =
      S.jointFormsOutput S.orderLaterLevels[level.val] := by
  let t := S.orderLaterLevels[level.val]
  have hLevel : t.val = level.val + 1 := S.terminalLaterLevel_val level
  unfold paddedJointSelectorForms
  rw [← hLevel]
  apply paddedJointFormTable_eq
  intro q i j
  have positive : t.val ≠ 0 := by omega
  simp only [PublicPlan.coefficient, positive, ite_false]
  exact paddedJointSelectorEntry_eq S hPlan level q i j

def paddedJointForms (C : Configuration) (hk : 0 < C.levels)
    (root : JointFormsInput → List (List ℤ)) (t : Fin C.levels) : JointFormsInput → List (List ℤ) :=
  if t.val = 0 then root else paddedJointSelectorForms C hk (t.val - 1)

theorem paddedJointForms_polyTime (C : Configuration) (valid : C.Valid) (hk : 0 < C.levels)
    {root : JointFormsInput → List (List ℤ)}
    (hRoot : ComputableInPolyTime root jointFormsInputEncoding jointFormsOutputEncoding) (t : Fin C.levels) :
    ComputableInPolyTime (paddedJointForms C hk root t) jointFormsInputEncoding jointFormsOutputEncoding := by
  unfold paddedJointForms
  split
  · exact hRoot
  · exact paddedJointSelectorForms_polyTime C valid hk _

theorem paddedJointForms_law (C : Configuration) (hk : 0 < C.levels)
    {root : JointFormsInput → List (List ℤ)}
    (hRoot : ∀ (I : Instance), C.ValidInstance I → ∀ (o : ℕ) (f : BoundedCircuit I.functionCap I.messageWidth o)
      (tape : List Bool) (S : SetupPlan C I o),
      prepareSetup C I o (List.ofFn (def_code f)) tape = some S →
      root (S.jointFormsInput f tape) = S.jointFormsOutput ⟨0, hk⟩) :
    JointFormsLaw C (paddedJointForms C hk root) := by
  intro I shape o f tape S prepared t
  have hPlan := (paddedJointPreparedFields f tape prepared).2.1
  unfold paddedJointForms
  split
  · rename_i zero
    have equal : t = ⟨0, hk⟩ := Fin.ext zero
    subst t
    exact hRoot I shape o f tape S prepared
  · rename_i nonzero
    let i : TerminalSuffixIndex C := ⟨t.val - 1, by
      have fit := t.isLt
      simp only [List.length_drop, List.length_finRange]
      omega⟩
    have tEq : S.orderLaterLevels[i.val] = t := Fin.ext (by
      rw [S.terminalLaterLevel_val i]
      change t.val - 1 + 1 = t.val
      omega)
    rw [← tEq]
    have hOrdinal : (S.orderLaterLevels[i.val]).val - 1 = i.val := by
      rw [S.terminalLaterLevel_val i, Nat.add_sub_cancel]
    rw [hOrdinal]
    exact paddedJointSelectorForms_eq f tape S hPlan i

end Obfuscation.FE1

end
