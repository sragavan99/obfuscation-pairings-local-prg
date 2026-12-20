module

public import Obfuscation.Defs.FE1.Setup
import Obfuscation.Lib.FE1.PublicWorkSetup

/-!
Outside Lean: cslib-frontier's `Cslib.Circuits.Circuit.ofCode_code`.
Checks that the setup witness retains the selected layout and its connector sharing.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Circuits

variable {C : Configuration} {I : Instance} {o : ℕ}

private theorem preparedPublic_layout_sharing_eq (f : BoundedCircuit I.functionCap I.messageWidth o)
    (hk : 0 < C.levels) (wirings : C.CompiledWirings I)
    (groups : Fin C.levels → C.pairing.Desc (C.groupIndex I)) {S : SetupPlan C I o}
    (prepared : prepareSetupFromPublic C I o f hk wirings groups = some S) :
    selectedLayout (C.gridLog I) f.val = some S.layout ∧
      sharingForLayout (C.formulaBound I) S.layout = some S.sharing := by
  unfold prepareSetupFromPublic at prepared
  cases hLayout : selectedLayout (C.gridLog I) f.val with
  | none => simp [hLayout] at prepared
  | some layout =>
    simp only [hLayout, bind, Option.bind_some] at prepared
    cases hSharing : sharingForLayout (ellP := C.scalarTapeWidth I) (W := C.groupW I)
        (h := C.sharingIndex I) (C.formulaBound I) layout with
    | none => simp [hSharing] at prepared
    | some sharing =>
      simp only [hSharing, Option.bind_some, pure, Option.some.injEq] at prepared
      subst S
      exact ⟨rfl, hSharing⟩

theorem prepared_layout_sharing_eq (f : BoundedCircuit I.functionCap I.messageWidth o) (tape : List Bool)
    {S : SetupPlan C I o} (prepared : prepareSetup C I o (List.ofFn (def_code f)) tape = some S) :
    selectedLayout (C.gridLog I) f.val = some S.layout ∧
      sharingForLayout (C.formulaBound I) S.layout = some S.sharing := by
  simp only [prepareSetup, Universal.readProgramCode_def_code, Circuit.ofCode_code, bind, Option.bind_some,
    dite_eq_left f.property] at prepared
  split at prepared
  · rename_i hk
    cases hWirings : C.wiringsFromIndexTape I (tapeWord (C.indexTapeWidth I) 0 tape) with
    | none => simp [hWirings] at prepared
    | some wirings =>
      simp only [hWirings, Option.bind_some] at prepared
      exact preparedPublic_layout_sharing_eq f hk wirings _ prepared
  · cases prepared

end Obfuscation.FE1

end
