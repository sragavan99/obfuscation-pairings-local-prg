module

public import Obfuscation.Lib.FE1.OrderRootCircuit
public import Obfuscation.Lib.FE1.SimulationRootCircuit

/-!
Checks the level-zero quadratic simulator on the root-power word shared by the
garbling and PRG reductions, including the live description and matrix wires.
Outside Lean: Mathlib's `Fin.append_left`, `Fin.append_right`,
`Equiv.symm_apply_apply`, and finite product indexing.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open ExpGarbling

variable {C : Configuration} {I : Instance}

abbrev RootOrderInput (C : Configuration) (I : Instance) :=
  (d : C.pairing.Desc (C.groupIndex I)) × RootPowerView C I d

abbrev rootOrderInputWidth (C : Configuration) (I : Instance) :=
  rootPowerInputWidth C.pairing (C.groupIndex I) (C.gridLog I) (C.scalarTapeWidth I)
    (C.groupW I) (C.sharingIndex I) (C.formulaBound I)

def rootOrderSource (X : RootOrderInput C I) : def_bits (rootOrderInputWidth C I) :=
  encodeRootPowerInput X.2

/-- Read the root description from the common input prefix. -/
def rootOrderProcessor (C : Configuration) (I : Instance) :
    QuadProcessor C.pairing (C.groupIndex I) (rootOrderSource (C := C) (I := I)) where
  desc := Sigma.fst
  readDesc := (QuadComputes.project (Fin.castAdd _)).eq_output (fun X =>
    funext fun i => Fin.append_left (C.pairing.encodeDesc (C.groupIndex I) X.1)
      (encodeRootColumnPowers X.2) i)

def rootOrderMatrixWire (C : Configuration) (I : Instance) :
    Fin (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))) →
      Fin (rootOrderInputWidth C I) :=
  Fin.natAdd (C.pairing.descriptionLength (C.groupIndex I)) ∘ Fin.castAdd _

theorem rootOrderMatrixWire_read (X : RootOrderInput C I) :
    rootOrderSource X ∘ rootOrderMatrixWire C I =
      encodeGroupMatrix C.pairing (C.groupIndex I) .two X.1 X.2.matrixPower := by
  funext i
  simp only [rootOrderSource, encodeRootPowerInput, rootOrderMatrixWire, Function.comp_def,
    bitsAppend, Fin.append_right, encodeRootColumnPowers, Fin.append_left]

namespace PublicPlan

variable (P : PublicPlan C I)

theorem rootOrderPower_project (hk : 0 < C.levels) (q : Fin (P.columns ⟨0, hk⟩)) :
    (rootOrderProcessor C I).GroupComputes .two (fun X => P.rootOrderPowers hk X.2 q) 0 := by
  let col : Fin (rootColumnCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I)) := Fin.cast (by rfl) q
  refine (QuadComputes.project (fun i => Fin.natAdd (C.pairing.descriptionLength (C.groupIndex I))
    (Fin.natAdd _ (finProdFinEquiv (col, i))))).eq_output ?_
  intro X
  funext i
  simp only [rootOrderSource, encodeRootPowerInput, encodeRootColumnPowers, bitsAppend, Fin.append_right,
    quadEncodeVector, Equiv.symm_apply_apply, Function.comp_def]
  rfl

/-- Instantiate the root circuit on the complete input word and one fixed collection of
fair tape words, as needed when averaging a distribution over circuits. -/
theorem rootSimulatorOnInput_computes {width w : ℕ} (rows : C.Rows I)
    (data : SharingData (C := C) (I := I)) (hk : 0 < C.levels)
    (formsFit : ∀ q i, (P.coefficient rows data ⟨0, hk⟩ q i).natAbs < 2 ^ width)
    (tape : QuadSimulatorSlot (P.firstWidth ⟨0, hk⟩) (P.secondWidth ⟨0, hk⟩) → def_bits w) :
    QuadComputes rootOrderSource (fun X : RootOrderInput C I => encodeQuadSimulatorResult
      (quadSimulatorBounded (P.orderForms rows data X.1 ⟨0, hk⟩) (P.rootOrderPowers hk X.2) tape))
      (quadSimulatorGates C.pairing (C.groupIndex I) (P.firstWidth ⟨0, hk⟩) (P.secondWidth ⟨0, hk⟩)
        (P.columns ⟨0, hk⟩) (quadProcessorUnit C.pairing (C.groupIndex I) +
          orderFormScalarGates C.pairing (C.groupIndex I) width +
          (w + C.pairing.gateBound (C.groupIndex I) +
            (C.pairing.scalarLength (C.groupIndex I) + w * (22 * (C.pairing.scalarLength (C.groupIndex I) + 1) + 3))))) := by
  simpa only [Nat.add_zero, rootOrderProcessor] using P.rootSimulator_computes (rootOrderProcessor C I) rows data hk formsFit
    (P.rootOrderPower_project hk) (fun i => QuadComputes.const (tape i))

end PublicPlan

end Obfuscation.FE1

end
