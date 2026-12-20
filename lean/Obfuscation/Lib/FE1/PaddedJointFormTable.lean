module

public import Obfuscation.Lib.FE1.PaddedJointNativeSetup
public import Obfuscation.Lib.FE1.PaddedJointSeedPointers
import Obfuscation.Lib.Routing.LayoutTimeEmissionCells

/-!
Checks tabulation of the native quadratic coefficient matrices in level
column order with each matrix encoded row-major.
Outside Lean: cslib-frontier's `flatMapWithInput`, `mapWithInput`, and
`range`, and Lean's `List.ofFn_eq_map` and `List.map_ofFn`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open PublicWorkNetwork Turing.MultiTapeTM ComputableInPolyTime

abbrev JointFormEntryInput := JointFormsInput × ℕ × ℕ × ℕ

abbrev jointFormEntryInputEncoding : JointFormEntryInput ↪ List Bool :=
  encProd jointFormsInputEncoding (encProd encUnary (encProd encUnary encUnary))

def paddedJointFormTable (level : ℕ) (entry : JointFormEntryInput → ℤ)
    (p : JointFormsInput) : List (List ℤ) :=
  let shape := terminalLevelShape p.2 level
  (List.range shape.2.2).map fun q =>
    (List.range shape.1).flatMap fun i =>
      (List.range shape.2.1).map fun j => entry (p, q, i, j)

theorem paddedJointFormTable_polyTime (level : ℕ) {entry : JointFormEntryInput → ℤ}
    (hEntry : ComputableInPolyTime entry jointFormEntryInputEncoding encIntBin) :
    ComputableInPolyTime (paddedJointFormTable level entry) jointFormsInputEncoding jointFormsOutputEncoding := by
  let E₁ := encProd jointFormsInputEncoding encUnary
  let E₂ := encProd E₁ encUnary
  let E₃ := encProd E₂ encUnary
  let h := id' (encIn := E₃)
  let args := h.fst'.fst'.fst'.prod (h.fst'.fst'.snd'.prod (h.fst'.snd'.prod h.snd'))
  let entry := hEntry.comp args
  let p := fst E₁ encUnary
  have right := ((terminalLevelShape_polyTime level).comp p.fst'.snd').snd'.fst'
  have row := jointRangeMap_polyTime right entry
  let p := fst jointFormsInputEncoding encUnary
  have left := ((terminalLevelShape_polyTime level).comp p.snd').fst'
  have form := jointRangeFlatMap_polyTime left row
  have columns := ((terminalLevelShape_polyTime level).comp (id' (encIn := jointFormsInputEncoding)).snd').snd'.snd'
  exact jointRangeMap_polyTime columns form

theorem paddedJointFormTable_eq {C : Configuration} {I : Instance} {o : ℕ}
    (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool) (S : SetupPlan C I o) (t : Fin C.levels)
    {entry : JointFormEntryInput → ℤ}
    (hEntry : ∀ (q : Fin (S.plan.columns t)) (i : Fin (S.plan.firstWidth t)) (j : Fin (S.plan.secondWidth t)),
      entry (S.jointFormsInput f tape, q.val, i.val, j.val) =
        S.plan.coefficient (C.rows I S.wirings) S.sharing t q (i, j)) :
    paddedJointFormTable t.val entry (S.jointFormsInput f tape) = S.jointFormsOutput t := by
  unfold paddedJointFormTable SetupPlan.jointFormsOutput
  change ((List.range (terminalLevelShape S.terminalNativeLayout t.val).2.2).map fun q =>
    (List.range (terminalLevelShape S.terminalNativeLayout t.val).1).flatMap fun i =>
      (List.range (terminalLevelShape S.terminalNativeLayout t.val).2.1).map fun j =>
        entry (S.jointFormsInput f tape, q, i, j)) = _
  simp only [SetupPlan.terminalNativeLayout, terminalLevelShape_eq_native]
  rw [← Routing.ofFn_val_eq_range (S.plan.columns t), List.map_ofFn]
  apply congrArg (List.ofFn (n := S.plan.columns t))
  funext q
  unfold jointQuadFormWord
  rw [show List.range (S.plan.firstWidth t) = (List.finRange (S.plan.firstWidth t)).map Fin.val by simp]
  simp only [Function.comp_apply, List.flatMap_map]
  apply congrArg (fun rows => (List.finRange (S.plan.firstWidth t)).flatMap rows)
  funext i
  rw [← Routing.ofFn_val_eq_range, List.map_ofFn]
  apply congrArg (List.ofFn (n := S.plan.secondWidth t))
  funext j
  exact hEntry q i j

end Obfuscation.FE1

end
