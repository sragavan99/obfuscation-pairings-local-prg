module

public import Obfuscation.Lib.FE1.TerminalLiveData
public import Obfuscation.Lib.FE1.TerminalSweepReadout
public import Obfuscation.Lib.FE1.TerminalSuffixSelectorMachine
public import Obfuscation.Lib.FE1.TerminalSuffixTransition
public import Obfuscation.Lib.FE1.TerminalRootPowersCircuit
public import Obfuscation.Lib.FE1.TerminalResultPadding

/-!
Checks that the bounded root and suffix circuits feed the level sweep and
that the terminal matrix and fixed group descriptions use the correct ports.
Outside Lean: cslib's finite block wiring, and Lean's option, function and
finite append equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib ExpGarbling

variable {C : Configuration} {I : Instance} {o : ℕ}

section Common

variable {α : Type} (groups : C.LevelDescriptions I) (data : α → TerminalWiringData C I)

set_option maxHeartbeats 1000000 in
theorem terminalCommon_computes :
    QuadComputes (fun x => terminalWiringSource (C := C) (I := I) (data x)) (fun x => terminalSuffixCommonSource (C := C) (I := I) groups (data x))
      (C.levels * C.pairing.descriptionLength (C.groupIndex I)) := by
  let src (x : α) := terminalWiringSource (data x)
  let descriptions : def_bits (C.levels * C.pairing.descriptionLength (C.groupIndex I)) :=
    quadEncodeVector (C.pairing.encodeDesc (C.groupIndex I)) groups
  have raw := QuadComputes.project (src := src) (fun i : Fin (C.terminalWiringInputWidth I) => i)
  change QuadComputes src (fun x => bitsAppend (src x) descriptions) _
  exact (raw.append (QuadComputes.const descriptions)).budget (Nat.zero_add _).le

set_option maxHeartbeats 1000000 in
theorem terminalCommon_raw :
    QuadComputes (fun x => terminalSuffixCommonSource (C := C) (I := I) groups (data x))
      (fun x => terminalWiringSource (C := C) (I := I) (data x)) 0 := by
  let common (x : α) := terminalSuffixCommonSource groups (data x)
  let k := C.levels * C.pairing.descriptionLength (C.groupIndex I)
  refine (QuadComputes.project (src := common) (fun j : Fin (C.terminalWiringInputWidth I) =>
    Fin.castAdd k j)).eq_output ?_
  intro x
  funext j
  exact Fin.append_left (terminalWiringSource (data x)) (quadEncodeVector _ groups) j

set_option maxHeartbeats 1000000 in
theorem terminalCommon_wirings :
    QuadComputes (fun x => terminalSuffixCommonSource (C := C) (I := I) groups (data x)) (fun x => BitString.blocksEquiv.symm (data x).1) 0 := by
  refine ((terminalCommon_raw groups data).select (Fin.castAdd _)).eq_output fun x => ?_
  funext i
  exact Fin.append_left _ _ i

set_option maxHeartbeats 1000000 in
theorem terminalCommon_lift {w k : ℕ} {output : α → def_bits w}
    (h : QuadComputes (fun x => terminalWiringSource (C := C) (I := I) (data x)) output k) :
    QuadComputes (fun x => terminalSuffixCommonSource (C := C) (I := I) groups (data x)) output (k + 1) := by
  obtain ⟨D, hD, he⟩ := h.exists_circuit
  simpa only [Nat.zero_add] using (terminalCommon_raw groups data).via_bounded D hD he

end Common

set_option maxHeartbeats 1000000 in
theorem terminalCommon_matrix (seed : SetupPlan C I o) (x : def_bits I.messageWidth)
    (coin : TerminalPaddedCoin C I seed.hk) {k : ℕ}
    (D : def_circuit (C.terminalWiringInputWidth I) (C.terminalRootPowerWidth I)) (hD : D.size ≤ k)
    (hEval : ∀ wirings slots, evalCircuit D (encodeWiredTerminalInput wirings slots) =
      encodeRootColumnPowers ((seed.terminalPlanFor wirings coin.1).terminalPowersOnCoins x slots coin.2.1 coin.2.2.1)) :
    QuadComputes (fun p : TerminalLiveData C I => terminalSuffixCommonSource (C := C) (I := I) coin.1 p.val)
      (fun p => encodeGroupMatrix C.pairing (C.groupIndex I) .two (coin.1 seed.rootLevel)
        (seed.terminalPowersOn coin x p).matrixPower) k := by
  let right := rootColumnCount (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I) * C.pairing.elementLength .two (C.groupIndex I)
  let wire : Fin (groupMatrixLength C.pairing (C.groupIndex I) .two 2 (wB (C.scalarTapeWidth I))) →
      Fin (C.terminalRootPowerWidth I) := Fin.castAdd right
  have allBits := (terminalCommon_raw (C := C) (I := I) coin.1 (fun p : TerminalLiveData C I => p.val)).via D
  refine ((allBits.select wire).eq_output ?_).budget (by simpa only [Nat.zero_add] using hD)
  intro p
  funext i
  change evalCircuit D (encodeWiredTerminalInput p.val.1 p.val.2) (wire i) = _
  rw [hEval p.val.1 p.val.2]
  exact Fin.append_left _ _ i

variable (seed : SetupPlan C I o) (coin : TerminalPaddedCoin C I seed.hk) (x : def_bits I.messageWidth)

/-- The complete native state represented by the root and all bounded suffix transitions. -/
abbrev terminalLiveState (p : TerminalLiveData C I) : (seed.terminalPlanOn coin p).suffixState :=
  let actual := seed.terminalPlanOn coin p
  let tape := seed.terminalTapeOn coin p
  let root := actual.orderRootOnTape (seed.terminalPowersOn coin x p) tape.1
  actual.orderSuffixOnTapes actual.orderLaterLevels tape.2 (root.map actual.orderStartWords)

/-- The common input for the root and suffix circuits. -/
abbrev terminalLiveSource (p : TerminalLiveData C I) :=
  terminalSuffixCommonSource coin.1 p.val

abbrev TerminalRootComputes (U V Q rootCost : ℕ) :=
  QuadComputes (terminalLiveSource seed coin)
    (fun p => terminalPadWord (m := terminalQuadResultWidth C.pairing (C.groupIndex I) U V Q)
      (encodeQuadSimulatorResult ((seed.terminalPlanOn coin p).orderRootOnTape
        (seed.terminalPowersOn coin x p) (seed.terminalTapeOn coin p).1))) rootCost

abbrev TerminalSuffixComputes (U V Q suffixCost : ℕ) :=
  ∀ i : TerminalSuffixIndex C,
    QuadComputes (terminalSuffixInputSource (U := U) (V := V) (Q := Q) (seed.terminalPlanOn coin) i
        (terminalLiveSource seed coin))
      (fun p => terminalPadWord (m := terminalQuadResultWidth C.pairing (C.groupIndex I) U V Q)
        (encodeQuadSimulatorResult ((seed.terminalPlanOn coin p.1).terminalSuffixResult i p.2
          ((seed.terminalPlanOn coin p.1).orderSuffixTapeAt seed.orderLaterLevels i (seed.terminalTapeOn coin p.1).2))))
      suffixCost

set_option maxHeartbeats 1500000 in
/-- Compose the local root and suffix circuits in the public order. -/
def terminalLiveSweep {U V Q rootCost suffixCost : ℕ}
    (root : TerminalRootComputes seed coin x U V Q rootCost)
    (suffix : TerminalSuffixComputes seed coin U V Q suffixCost) :
    TerminalSweepComputes (w := quadViewLength C.pairing (C.groupIndex I) U V Q) (seed.terminalPlanOn coin)
      (terminalLiveSource seed coin)
      (terminalLiveState seed coin x)
      (TerminalSweepComputes.terminalSweepGateBound seed.orderLaterLevels.length rootCost suffixCost) := by
  let start := TerminalSweepComputes.ofRoot seed.hk
    (fun p => (seed.terminalPlanOn coin p).orderRootOnTape (seed.terminalPowersOn coin x p)
      (seed.terminalTapeOn coin p).1)
    (root.eq_output fun _ => terminalPadWord_encodeQuadResult _)
  refine start.sweep seed.orderLaterLevels (fun p => (seed.terminalTapeOn coin p).2) ?_
  intro j old hOld
  have ho : old = seed.terminalPrevious j := Option.some.inj (hOld.symm.trans (seed.terminalLaterLevel_previous j))
  subst old
  exact (suffix j).eq_output fun p => terminalPadWord_encodeQuadResult _

end Obfuscation.FE1

end
