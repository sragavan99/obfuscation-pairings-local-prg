module

public import Obfuscation.Lib.FE1.GarblingChallengeProcessor
public import Obfuscation.Lib.FE1.SelectiveComparison
public import Obfuscation.Defs.FE1.SecurityCounts
import Obfuscation.Lib.FE1.SelectiveFieldCharges
import Obfuscation.Lib.FE1.GarblingMatrix
import CslibFrontier.Probability.Product

/-!
Checks the two bounded-draw replacements of one exponent-garbling comparison,
with a supplied bounded shared continuation on the encoded disclosure.
Outside Lean: cslib-frontier's `PMF.pi_map`, `PMF.pi_uniformOfFintype`,
`PMF.dist_bind_le` and Mathlib's PMF support, map and bind laws,
`Fintype.card_prod`, and `Fintype.card_fin`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Sharing Routing ExpGarbling Cslib.Probability Cslib.Probability.PMF
open scoped Cslib.Probability.PMF NNReal

variable {C : Configuration} {I : Instance} {q n o width : ℕ}

private abbrev challengeLaw (C : Configuration) (I : Instance) (real : Bool) :=
  mddhSample C.pairing (C.groupIndex I) 2 (wB (C.scalarTapeWidth I)) 1
    (uniformMDDHBase C.pairing (C.groupIndex I) 2 (wB (C.scalarTapeWidth I))) real

private theorem challengeDesc_support {real : Bool} {X : MDDHChallenge C.pairing (C.groupIndex I) 2
    (wB (C.scalarTapeWidth I)) 1} (h : X ∈ (challengeLaw C I real).support) :
    X.desc ∈ (C.pairing.setup (C.groupIndex I)).support := by
  obtain ⟨d, hd, hX⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨A, _, hA⟩ := (PMF.mem_support_bind_iff _ _ _).mp hX
  obtain ⟨v, _, hV⟩ := (PMF.mem_support_map_iff _ _ _).mp hA
  exact hV ▸ hd

private abbrev GarblingTape (q ellP : ℕ) :=
  WireCoins q ellP × (OpeningIndex q ellP → def_bits ellP)

private def garblingTapeLaw (q ellP : ℕ) : PMF (GarblingTape q ellP) :=
  (garblingWordLaw q (wireCoinWidth ellP)).bind fun coins =>
    (uniformOfFintype (OpeningIndex q ellP → def_bits ellP)).map (Prod.mk coins)

private theorem garblingTape_draws (d : C.pairing.Desc (C.groupIndex I)) :
    let ellP := C.scalarTapeWidth I
    (uniformOfFintype (OpeningIndex q ellP → def_bits ellP)).map
      (fun tape j => modPDraw (p := C.pairing.order (C.groupIndex I) d) (tape j)) =
      PMF.pi fun _ : OpeningIndex q ellP => modPDrawLaw ellP (C.pairing.order (C.groupIndex I) d) := by
  intro ellP
  rw [← PMF.pi_uniformOfFintype]
  exact (PMF.pi_map (fun _ : OpeningIndex q ellP => uniformOfFintype (def_bits ellP))
    (fun _ tape => modPDraw (p := C.pairing.order (C.groupIndex I) d) tape)).symm

/-- Product count for the scalar draw at each cell and scalar coordinate. -/
def garblingDrawCount (q ellP : ℕ) : ℕ := (M q * M q) * AM q ellP

private theorem openingIndex_card : Fintype.card (OpeningIndex q (C.scalarTapeWidth I)) =
    garblingDrawCount q (C.scalarTapeWidth I) := by
  unfold garblingDrawCount OpeningIndex SharingCell Scalar
  simp

private theorem garblingDisclosure_coin_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length)
    (readout : GarblingView C.pairing (C.groupIndex I) q (C.scalarTapeWidth I) → BitLaw width) (real : Bool) :
    let ellP := C.scalarTapeWidth I
    dist ((garblingChallengeLaw C.pairing (C.groupIndex I) ellP layout x step real).bind readout)
      ((garblingTapeLaw q ellP).bind fun tape => (challengeLaw C I real).bind fun X =>
        readout (garblingDisclosureWithTape layout x step tape.1 tape.2 X)) ≤
        garblingDrawCount q ellP * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  classical
  intro ellP
  rw [PMF.bind_comm (garblingTapeLaw q ellP) (challengeLaw C I real)]
  unfold garblingChallengeLaw
  rw [PMF.bind_bind]
  apply bind_dist_le_const
  intro X hX
  unfold garblingLayerLaw garblingTapeLaw
  simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply bind_dist_le_const
  intro coins _
  let f : (OpeningIndex q ellP → C.pairing.Scalar (C.groupIndex I) X.desc) → BitLaw width :=
    fun draws =>
      let matrix := def_bracket C.pairing .two (C.groupIndex I) X.desc X.matrix.transpose
      let row := fun j => bracketElement C.pairing .two (C.groupIndex I) X.desc (X.response j 0)
      readout ⟨X.desc, ⟨hybridScalar layout x coins matrix ((orderedPositions q).take step.val)
        (some ((orderedPositions q).get step, row)) draws, matrix⟩⟩
  change dist ((uniformOfFintype _).bind f)
    ((uniformOfFintype (OpeningIndex q ellP → def_bits ellP)).bind fun tape => f (fun j => modPDraw (tape j))) ≤ _
  rw [← Function.comp_def f, ← PMF.bind_map, garblingTape_draws (q := q)]
  rw [dist_comm]
  refine (PMF.dist_bind_le _ _ f).trans ?_
  have h := C.boundedFieldDraws_dist I valid shape
    (fun _ : OpeningIndex q ellP => X.desc) (fun _ => challengeDesc_support hX)
  change _ ≤ (Fintype.card (OpeningIndex q (C.scalarTapeWidth I)) : ℝ) * _ at h
  rw [openingIndex_card (C := C) (I := I)] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The bounded garbling circuit and a bounded continuation form one processor
mixture, with the same approximation charge at each challenge endpoint. -/
theorem garblingChallenge_bounded_processors (valid : C.Valid) (shape : C.ValidInstance I)
    (layout : Layout q n o) (x : def_bits n) (step : Fin (orderedPositions q).length)
    (processors : PMF (def_circuit (garblingViewLength C.pairing (C.groupIndex I) q (C.scalarTapeWidth I)) width))
    (cap : ℕ) (fits : ∀ A ∈ processors.support, circuitSize A ≤ cap) :
    let κ := C.groupIndex I
    let ellP := C.scalarTapeWidth I
    let readout := fun view => processors.map fun A => evalCircuit A (encodeGarblingView view)
    ∃ reductions : PMF (def_circuit (mddhLength C.pairing κ .two 2 (wB ellP) 1) width),
      (∀ A ∈ reductions.support, circuitSize A ≤ garblingDisclosureCircuitSize C.pairing κ q ellP + cap) ∧
      ∀ real : Bool,
        dist ((garblingChallengeLaw C.pairing κ ellP layout x step real).bind readout)
          (processMixture reductions (fun _ => widthChallengeLaw C.pairing κ (wB ellP) (some .two) real) id) ≤
          garblingDrawCount q ellP * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  classical
  intro κ ellP readout
  choose A hA hEval using fun (tape : GarblingTape q ellP) =>
    garblingDisclosureCircuit_exists (F := C.pairing) (κ := κ) layout x step tape.1 tape.2
  let reductions := (garblingTapeLaw q ellP).bind fun tape => processors.map fun P => P.comp (A tape)
  refine ⟨reductions, ?_, fun real => ?_⟩
  · intro T hT
    obtain ⟨tape, _, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp hT
    obtain ⟨P, hP, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    exact (circuitSize_comp_le P (A tape)).trans (by have := fits P hP; have := hA tape; omega)
  · have hLaw : processMixture reductions
        (fun _ => widthChallengeLaw C.pairing κ (wB ellP) (some .two) real) id =
        (garblingTapeLaw q ellP).bind (fun tape => (challengeLaw C I real).bind fun X =>
          readout (garblingDisclosureWithTape layout x step tape.1 tape.2 X)) := by
      unfold processMixture
      simp only [reductions, PMF.bind_bind, PMF.bind_map, Function.comp_def, id_eq, readout]
      change (garblingTapeLaw q ellP).bind (fun tape => processors.bind fun P =>
          ((challengeLaw C I real).map (encodeMDDHChallenge C.pairing κ .two 2 (wB ellP) 1)).map
            (evalCircuit (P.comp (A tape)))) = _
      simp only [PMF.map_comp, Function.comp_def, Cslib.Circuits.Circuit.eval_comp, hEval]
      congr 1
      funext tape
      simp only [← PMF.bind_pure_comp, Function.comp_def]
      exact PMF.bind_comm processors (challengeLaw C I real) _
    rw [hLaw]
    exact garblingDisclosure_coin_dist valid shape layout x step readout real

end Obfuscation.FE1

end
