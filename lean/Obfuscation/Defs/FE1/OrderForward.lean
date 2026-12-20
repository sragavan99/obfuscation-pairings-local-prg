module

public import Obfuscation.Defs.FE1.OrderRoot
public import Obfuscation.Defs.FE1.QuadOrderHybrid
public import Obfuscation.Defs.FE1.SelectorOrderHybrid

/-!
Provenance: new-here — `lem:order`.

The terminal simulation is evaluated from the root upward. It uses the
root powers for the first quadratic instance and then each complete
ciphertext's omitted entries for the next one. The public column order
and list widths come from setup's compiled plan. An abort at any level
propagates to the final view.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

abbrev Configuration.LevelDescriptions (C : Configuration) (I : Instance) :=
  Fin C.levels → C.pairing.Desc (C.groupIndex I)

namespace PublicPlan

variable {C : Configuration} {I : Instance} (P : PublicPlan C I)

abbrev CompleteLevelWord (t : Fin C.levels) :=
  def_bits (quadViewLength C.pairing (C.groupIndex I) (P.firstWidth t) (P.secondWidth t) (P.columns t))

abbrev CompleteLevelWords := (t : Fin C.levels) → P.CompleteLevelWord t

def splitCompleteLevel (t : Fin C.levels) (word : P.CompleteLevelWord t) :
    QuadEncodedView C.pairing (C.groupIndex I) (P.firstWidth t) (P.secondWidth t) (P.columns t) :=
  quadSplitView word

def orderForms (rows : C.Rows I) (data : SharingData (C := C) (I := I))
    (d : C.pairing.Desc (C.groupIndex I)) (t : Fin C.levels) :
    Fin (P.columns t) → QuadForm (C.pairing.Scalar (C.groupIndex I) d) (P.firstWidth t) (P.secondWidth t) :=
  fun j index => P.coefficient rows data t j index

/-- Continue the simulation beyond the completed prefix, keeping complete ciphertexts for reading omissions. -/
def simulateOrderSuffix (descriptions : C.LevelDescriptions I) (rows : C.Rows I)
    (data : SharingData (C := C) (I := I)) (start : ℕ) (completed : P.CompleteLevelWords) :
    PMF (Option P.CompleteLevelWords) :=
  ((List.finRange C.levels).drop start).foldlM (init := some completed) fun partialViews t =>
    match partialViews, InstructionList.previousLevel t with
    | some words, some old =>
        let ct := (P.splitCompleteLevel old (words old)).ciphertext
        (selectorLevelFromOmissions (u := P.firstWidth old) (v := P.secondWidth old)
          (descriptions old) (descriptions t) ct (P.instructions.incoming t)).bind fun powers =>
          (quadOrderFromPowers (P.orderForms rows data (descriptions t) t)
            (fun j => powers[j.val]?.getD 0)).map fun result =>
            Option.map (fun word => Function.update words t word) result
    | _, _ => PMF.pure none

/-- Convert root powers to the instance's key-column order, then simulate the higher levels. -/
def simulateOrderFromRoot (descriptions : C.LevelDescriptions I) (rows : C.Rows I)
    (data : SharingData (C := C) (I := I)) (hasRoot : 0 < C.levels)
    (powers : RootPowerView C I (descriptions ⟨0, hasRoot⟩)) : PMF (Option P.CompleteLevelWords) :=
  let t : Fin C.levels := ⟨0, hasRoot⟩
  let ordinal := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
    (C.sharingIndex I) (C.formulaBound I)
  let values := fun j : Fin (P.columns t) =>
    powers.columnPower (ordinal.symm (Fin.cast (by rfl) j))
  (quadOrderFromPowers (P.orderForms rows data (descriptions t) t) values).bind fun result =>
    match result with
    | none => PMF.pure none
    | some word => P.simulateOrderSuffix descriptions rows data 1
        (Function.update (fun _ _ => false) t word)

end PublicPlan

end Obfuscation.FE1

end
