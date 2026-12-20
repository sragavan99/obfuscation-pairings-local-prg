module

public import Obfuscation.Lib.FE1.SelectorContinuationColumns
public import Obfuscation.Lib.FE1.SelectiveFieldCharges
import Obfuscation.Lib.FE1.OrderTapePacking
import Obfuscation.Lib.FE1.HybridAverages
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
Checks the endpoint charge for changing the preceding nodes' uniform
placement values to bounded draws under the live receiving modulus.
Outside Lean: cslib-frontier's `PMF.pi_map`, `PMF.pi_uniformOfFintype`,
`PMF.dist_pi_le_sum` and `PMF.dist_bind_le`, and Mathlib's PMF equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {F : def_pairing} {κ ell n : ℕ} {node : SelectionInstructions}

def selectorPlacedPowersBounded (d : F.Desc κ) (advice : SelectorOtherNodeAdvice F κ ell node) :
    PMF (node.PowerArray (F := F) (κ := κ) d) :=
  (selectorOtherNodeTapeLaw F κ ell node).map fun tape pair guess bit entry =>
    selectorPlacedPowerOnTape d advice.data.correctPayloads tape.shifts tape.fresh (pair, guess, bit, entry)

private theorem placedFairWords_mean {C : Configuration} {I : Instance} (d : C.pairing.Desc (C.groupIndex I)) :
    (PMF.uniformOfFintype (SelectorNodeSlot C.pairing (C.groupIndex I) node → def_bits (C.scalarTapeWidth I))).map
      (fun words i => modPDraw (p := C.pairing.order (C.groupIndex I) d) (words i)) =
      PMF.pi (fun _ : SelectorNodeSlot C.pairing (C.groupIndex I) node =>
        modPDrawLaw (C.scalarTapeWidth I) (C.pairing.order (C.groupIndex I) d)) := by
  rw [← PMF.pi_uniformOfFintype]
  exact (PMF.pi_map (fun _ => PMF.uniformOfFintype (def_bits (C.scalarTapeWidth I)))
    (fun _ word => modPDraw (p := C.pairing.order (C.groupIndex I) d) word)).symm

private theorem uniform_instances {A : Type} [h : Nonempty A] (a b : Fintype A) :
    @PMF.uniformOfFintype A a h = @PMF.uniformOfFintype A b h :=
  congrArg (fun t => @PMF.uniformOfFintype A t h) (Subsingleton.elim _ _)

private theorem simPowers_uniform (d : F.Desc κ)
    (payloads : SelectorPayloads F κ (Fin node.grids) (Fin node.matchings)) :
    selectorSimulatedPowers (r := node.matchingCap) d payloads =
      (selectorShiftLaw node.matchingCap (Fin node.grids) (Fin node.matchings)).bind fun shifts =>
        (PMF.uniformOfFintype (SelectorNodeSlot F κ node → F.Scalar κ d)).map fun draws pair guess bit entry =>
          bracketElement F .two κ d (if guess = shifts pair then
            if entry = 0 then selectorBitValue (payloads pair bit) else 0 else draws (pair, guess, bit, entry)) := by
  unfold selectorSimulatedPowers
  apply congrArg (selectorShiftLaw node.matchingCap (Fin node.grids) (Fin node.matchings)).bind
  funext shifts
  apply congrArg₂ PMF.map
  · rfl
  · exact uniform_instances _ _

set_option maxHeartbeats 1000000 in
theorem selectorPlacedPowersBounded_dist {C : Configuration} {I : Instance} (valid : C.Valid)
    (shape : C.ValidInstance I) (d : C.pairing.Desc (C.groupIndex I))
    (good : d ∈ (C.pairing.setup (C.groupIndex I)).support)
    (advice : SelectorOtherNodeAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) node)
    [Fintype (node.PowerArray (F := C.pairing) (κ := C.groupIndex I) d)] :
    dist (selectorSimulatedPowers d advice.data.correctPayloads) (selectorPlacedPowersBounded d advice) ≤
      (Fintype.card (SelectorNodeSlot C.pairing (C.groupIndex I) node) : ℝ) *
        (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  classical
  let F := C.pairing
  let κ := C.groupIndex I
  let ell := C.scalarTapeWidth I
  let R := F.Scalar κ d
  let Slot := SelectorNodeSlot F κ node
  rw [simPowers_uniform (node := node)]
  unfold selectorPlacedPowersBounded selectorOtherNodeTapeLaw
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  apply bind_dist_le_const
  intro shifts _
  let powers (random : Slot → R) : node.PowerArray (F := F) (κ := κ) d :=
    fun pair guess bit entry =>
      bracketElement F .two κ d
        (if guess = shifts pair then if entry = 0 then selectorBitValue (advice.data.correctPayloads pair bit) else 0
         else random (pair, guess, bit, entry))
  let raw := PMF.uniformOfFintype (Slot → def_bits ell)
  let exactDraws := PMF.uniformOfFintype (Slot → R)
  let convert (words : Slot → def_bits ell) (i : Slot) := modPDraw (p := F.order κ d) (words i)
  have h : dist (exactDraws.map powers) ((raw.map convert).map powers) ≤
      (Fintype.card Slot : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
    refine (PMF.dist_map_le _ _ powers).trans ?_
    unfold raw convert
    rw [placedFairWords_mean, dist_comm]
    exact C.boundedFieldDraws_dist I valid shape (fun _ : Slot => d) (fun _ => good)
  rw [PMF.map_comp] at h
  change dist (exactDraws.map powers) (raw.map (powers ∘ convert)) ≤ _
  exact h

section Surrounding

variable {nodes : List SelectionInstructions}
variable (i : Fin nodes.length)
variable (advice : ∀ j : Fin nodes.length, SelectorOtherNodeAdvice F κ ell (nodes.get j))
variable (X : SelectorNodeReadoutInput F κ (nodes.get i))

def selectorSurroundingPowerOnTape (j : Fin nodes.length) (tape : SelectorOtherNodeTape F κ ell (nodes.get j)) :
    (nodes.get j).PowerArray (F := F) (κ := κ) X.1 :=
  if h : j = i then
    cast (congrArg (fun k => (nodes.get k).PowerArray (F := F) (κ := κ) X.1) h.symm) X.2
  else if j < i then fun pair guess bit entry =>
    selectorPlacedPowerOnTape X.1 (advice j).data.correctPayloads tape.shifts tape.fresh (pair, guess, bit, entry)
  else selectorPowersOnTape X.1 (advice j).data ((advice j).words.toCoins (advice j).data.old X.1)

def selectorSurroundingPowerExact (j : Fin nodes.length) :
    PMF ((nodes.get j).PowerArray (F := F) (κ := κ) X.1) :=
  if h : j = i then
    PMF.pure (cast (congrArg (fun k => (nodes.get k).PowerArray (F := F) (κ := κ) X.1) h.symm) X.2)
  else if j < i then selectorSimulatedPowers X.1 (advice j).data.correctPayloads
  else PMF.pure (selectorPowersOnTape X.1 (advice j).data ((advice j).words.toCoins (advice j).data.old X.1))

theorem selectorSurroundingPowerOnTape_at (tapes : ∀ j : Fin nodes.length, SelectorOtherNodeTape F κ ell (nodes.get j))
    (j : Fin nodes.length) (slot : SelectorNodeSlot F κ (nodes.get j)) :
    selectorSurroundingPowerOnTape i advice X j (tapes j) slot.1 slot.2.1 slot.2.2.1 slot.2.2.2 =
      selectorContinuationPower i advice tapes X ⟨j, slot⟩ := by
  rcases slot with ⟨pair, guess, bit, entry⟩
  by_cases h : j = i
  · subst j
    simp only [selectorSurroundingPowerOnTape, selectorContinuationPower, dite_true]
    rfl
  · by_cases h' : j < i <;>
      simp only [selectorSurroundingPowerOnTape, selectorContinuationPower, h, h', dite_false, ite_true, ite_false]

theorem selectorSurroundingPower_dist {C : Configuration} {I : Instance} (valid : C.Valid) (shape : C.ValidInstance I)
    (i : Fin nodes.length)
    (data : ∀ j : Fin nodes.length, SelectorOtherNodeAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (nodes.get j))
    (X : SelectorNodeReadoutInput C.pairing (C.groupIndex I) (nodes.get i))
    (good : X.1 ∈ (C.pairing.setup (C.groupIndex I)).support) (j : Fin nodes.length)
    [Fintype ((nodes.get j).PowerArray (F := C.pairing) (κ := C.groupIndex I) X.1)] :
    dist (selectorSurroundingPowerExact i data X j)
      ((selectorOtherNodeTapeLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (nodes.get j)).map
        (selectorSurroundingPowerOnTape i data X j)) ≤
      (Fintype.card (SelectorNodeSlot C.pairing (C.groupIndex I) (nodes.get j)) : ℝ) *
        (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  classical
  unfold selectorSurroundingPowerOnTape
  by_cases h : j = i
  · subst j
    simp only [selectorSurroundingPowerExact, dite_true]
    change dist (PMF.pure X.2) ((selectorOtherNodeTapeLaw _ _ _ _).map (Function.const _ X.2)) ≤ _
    rw [PMF.map_const, dist_self]
    positivity
  · by_cases he : j < i
    · simp only [selectorSurroundingPowerExact, h, he, dite_false, ite_true]
      exact selectorPlacedPowersBounded_dist valid shape X.1 good (data j)
    · simp only [selectorSurroundingPowerExact, h, he,
        dite_false, ite_false]
      change dist (PMF.pure _) (PMF.map (Function.const _ _) _) ≤ _
      rw [PMF.map_const]
      change dist (PMF.pure (selectorPowersOnTape X.1 (data j).data
        ((data j).words.toCoins (data j).data.old X.1))) (PMF.pure (selectorPowersOnTape X.1 (data j).data
        ((data j).words.toCoins (data j).data.old X.1))) ≤ _
      rw [dist_self]
      positivity

end Surrounding

/-- Collect the independent exact node laws in the native column order. -/
def selectorContinuationColumnsExact {nodes : List SelectionInstructions} (i : Fin nodes.length)
    (advice : ∀ j : Fin nodes.length, SelectorOtherNodeAdvice F κ ell (nodes.get j))
    (X : SelectorNodeReadoutInput F κ (nodes.get i)) : PMF (List (F.Carrier .two κ X.1)) :=
  ((List.finRange nodes.length).mapM fun j =>
    (selectorSurroundingPowerExact i advice X j).map (nodes.get j).columnPowers).map List.flatten

/-- All placement coordinates may be charged even for nodes that do not use them. -/
def selectorContinuationPlacedDraws (F : def_pairing) (κ : ℕ) (nodes : List SelectionInstructions) :=
  (nodes.map fun node => Fintype.card (SelectorNodeSlot F κ node)).sum

set_option maxHeartbeats 800000 in
theorem selectorContinuationColumns_dist {C : Configuration} {I : Instance} {nodes : List SelectionInstructions}
    (valid : C.Valid) (shape : C.ValidInstance I) (i : Fin nodes.length)
    (data : ∀ j : Fin nodes.length, SelectorOtherNodeAdvice C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (nodes.get j))
    (X : SelectorNodeReadoutInput C.pairing (C.groupIndex I) (nodes.get i))
    (good : X.1 ∈ (C.pairing.setup (C.groupIndex I)).support)
    (finish : List (C.pairing.Carrier .two (C.groupIndex I) X.1) → BitLaw n) :
    dist ((selectorContinuationColumnsExact i data X).bind finish)
      ((PMF.pi (fun j => selectorOtherNodeTapeLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (nodes.get j))).bind
        (fun tapes => finish (selectorContinuationColumns i data tapes X))) ≤
      (selectorContinuationPlacedDraws C.pairing (C.groupIndex I) nodes : ℝ) *
        (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  classical
  let F := C.pairing
  let κ := C.groupIndex I
  let R := F.Carrier .two κ X.1
  let idx := Fin nodes.length
  let P (j : idx) := (nodes.get j).PowerArray (F := F) (κ := κ) X.1
  let _ : Finite R := Finite.of_injective (F.encode .two κ X.1) ((F.format κ).encode_injective _ _)
  let _ : (j : idx) → Fintype (P j) := fun j => Fintype.ofFinite (P j)
  let exactPower (j : idx) := selectorSurroundingPowerExact i data X j
  let raw (j : idx) := selectorOtherNodeTapeLaw F κ (C.scalarTapeWidth I) (nodes.get j)
  let toPower := selectorSurroundingPowerOnTape i data X
  let boundedPower (j : idx) := (raw j).map (toPower j)
  let collect (p : ∀ j, P j) := (List.ofFn fun j => (nodes.get j).columnPowers (p j)).flatten
  have hExact : selectorContinuationColumnsExact i data X = (PMF.pi exactPower).map collect := by
    unfold selectorContinuationColumnsExact
    rw [mapM_finRange_independent exactPower (fun j => (nodes.get j).columnPowers), PMF.map_comp]
    rfl
  have hBounded : (PMF.pi boundedPower).bind (finish ∘ collect) = (PMF.pi raw).bind
      (fun tapes => finish (selectorContinuationColumns i data tapes X)) := by
    have hMap : (PMF.pi boundedPower) = (PMF.pi raw).map (fun tapes j => toPower j (tapes j)) :=
      PMF.pi_map raw toPower
    rw [hMap, PMF.bind_map]
    apply congrArg (PMF.pi raw).bind
    funext tapes
    apply congrArg finish
    unfold collect selectorContinuationColumns selectorContinuationSlots
    rw [List.ofFn_eq_map, ← List.flatMap_def, List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    unfold SelectionInstructions.columnPowers
    rw [List.map_map]
    apply List.map_congr_left
    intro slot _
    exact selectorSurroundingPowerOnTape_at i data X tapes j slot
  rw [hExact, PMF.bind_map, ← hBounded]
  refine (PMF.dist_bind_le _ _ (finish ∘ collect)).trans ((PMF.dist_pi_le_sum _ _).trans ?_)
  calc
    _ ≤ ∑ j : idx, (Fintype.card (SelectorNodeSlot F κ (nodes.get j)) : ℝ) *
        (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) :=
      Finset.sum_le_sum fun j _ => selectorSurroundingPower_dist valid shape i data X good j
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      unfold selectorContinuationPlacedDraws
      let cost (q : SelectionInstructions) := Fintype.card (SelectorNodeSlot F κ q)
      have h := congrArg (fun list : List SelectionInstructions => (list.map cost).sum) (List.ofFn_get nodes)
      simp only [List.map_ofFn, List.sum_ofFn] at h
      exact_mod_cast h

end Obfuscation.FE1

end
