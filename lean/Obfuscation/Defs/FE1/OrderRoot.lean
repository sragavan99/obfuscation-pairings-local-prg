module

public import Obfuscation.Defs.FE1.PublicPlan
public import Obfuscation.Defs.FE1.ShareSwitch
public import Obfuscation.Defs.Sharing.Simulation

/-!
Provenance: new-here — `lem:order` and `lem:pattern-forms`.

The root simulator reads the source-two powers of the matrix, emissions
and aggregate smudging words. The genuine powers are computed from the
output matrix of full slot strings and an independent global input split.
The same interface accepts the emissions and mask powers of the
one-share simulator. Its scalar disclosure is used to generate those
outputs before this interface.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability ExpGarbling OpenPower

variable (C : Configuration) (I : Instance)

structure RootColumnPowers (F : def_pairing) (κ q ellP W h S₀ : ℕ) (d : F.Desc κ) where
  matrixPower : Matrix (Fin 2) (Fin (wB ellP)) (F.Carrier .two κ d)
  columnPower : RootColumnIndex q ellP W h S₀ → F.Carrier .two κ d

abbrev RootPowerView := RootColumnPowers C.pairing (C.groupIndex I) (C.gridLog I)
  (C.scalarTapeWidth I) (C.groupW I) (C.sharingIndex I) (C.formulaBound I)

variable {C I}

/-- The public root column order interleaves emission and aggregate columns by cell. -/
def RootColumnPowers.ofEmitted {F : def_pairing} {κ q ellP W h S₀ : ℕ} {d : F.Desc κ}
    (matrixPower : Matrix (Fin 2) (Fin (wB ellP)) (F.Carrier .two κ d))
    (emitted : Sharing.SharingView (Routing.M q) (encodedBitCount q ellP W (h + 1))
      (formulaPaddingIndex S₀) h (LocalVariables.JLoc q ellP W))
    (maskPower : Sharing.OpeningIndex q ellP → F.Carrier .two κ d) :
    RootColumnPowers F κ q ellP W h S₀ d :=
  { matrixPower
    columnPower := fun (cell, column) => match column with
      | .inl (formula, position, vertex) =>
          bracketElement F .two κ d ((emitted cell formula position vertex).val : ℕ)
      | .inr scalar => maskPower (cell, scalar) }

def RootPowerView.fromSharing {d : C.pairing.Desc (C.groupIndex I)}
    (view : Sharing.SimulationView C.pairing (C.groupIndex I) d (C.gridLog I) (C.scalarTapeWidth I)
      (C.groupW I) (C.sharingIndex I) (C.formulaBound I)) : RootPowerView C I d :=
  RootColumnPowers.ofEmitted view.disclosure.matrixPower view.emitted view.maskPowers

/-- The root inputs available after the final quadratic comparison. -/
def orderRootPowerLaw (data : PublicPlan.SharingData (C := C) (I := I))
    (d : C.pairing.Desc (C.groupIndex I)) (x : def_bits I.messageWidth)
    (slots : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I)) : PMF (RootPowerView C I d) :=
  (uniformBits (NB (C.scalarTapeWidth I))).bind fun rawB =>
    (PMF.uniformOfFintype (SharingInputShares (C.extendedWidth I) (C.sharingIndex I))).map fun coins =>
      let inputShares := Sharing.sharingInputSplit (globalMessage x rawB) coins
      RootColumnPowers.ofEmitted (sentB C.pairing (C.groupIndex I) d rawB)
        (Sharing.sharingEmit data inputShares slots) fun opening =>
          maskPower C.pairing .two (C.groupIndex I) d
            (maskValue (ellP := C.scalarTapeWidth I) (W := C.groupW I) (Sharing.maskWords slots opening))

end Obfuscation.FE1

end
