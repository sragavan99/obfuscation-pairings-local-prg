module

public import Obfuscation.Lib.FE1.SelectorSuffixCircuit
public import Obfuscation.Lib.FE1.SelectiveFieldCharges
import CslibFrontier.Probability.PMF.Uniform

/-!
Checks the exact and bounded tape laws for the suffix selector. Each node
uses three old-group draws per omission and one new-group draw per output
coordinate. The bound survives any subsequent randomized readout.
Outside Lean: Mathlib's `Equiv.piCongrRight`, `Fin.cons`, and finite cardinality
laws, and cslib-frontier's `PMF.pi_map`, `PMF.pi_uniformOfFintype`,
`PMF.uniformOfFintype_map_equiv`, and `PMF.dist_bind_le`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {F : def_pairing} {κ u v n : ℕ}

def threeWords (R : Type) : (Fin 3 → R) ≃ R × (Fin 2 → R) where
  toFun t := (t 0, fun i => t i.succ)
  invFun t := Fin.cons t.1 t.2
  left_inv t := Fin.cons_self_tail t
  right_inv t := by cases t; simp [Fin.cons_succ]

def reshareWordEquiv (A R : Type) : (A × Fin 3 → R) ≃ (A → R × (Fin 2 → R)) :=
  (Equiv.curry A (Fin 3) R).trans (Equiv.piCongrRight fun _ => threeWords R)

private def suffixScalars (node : SelectionInstructions) (old next : F.Desc κ)
    (ct : def_bits (quadCiphertextLength F κ u v)) (guesses : node.Omission → SelectorGuess node.matchingCap)
    (masks : node.Omission × Fin 3 → F.Scalar κ old)
    (fresh : SelectorPlacedSlot F κ node → F.Scalar κ next) : List (F.Carrier .two κ next) := by
  classical
  exact node.columnPowers fun pair guess bit entry =>
    let m := reshareWordEquiv node.Omission (F.Scalar κ old) masks pair
    let payload := selectorWrittenUniformPayload (node.encodedOmissions (u := u) old ct pair) m
    bracketElement F .two κ next
      (if guess = guesses pair then if entry = 0 then selectorBitValue (payload bit) else 0
       else fresh (pair, guess, bit, entry))

private theorem ordinal_lt_triples (node : SelectionInstructions) (pair : node.Omission) :
    node.omissionOrdinal pair < node.triples := by
  unfold SelectionInstructions.omissionOrdinal SelectionInstructions.triples
  calc
    _ < pair.1.val * node.matchings + node.matchings := Nat.add_lt_add_left pair.2.isLt _
    _ = (pair.1.val + 1) * node.matchings := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ pair.1.isLt

private theorem selectorResharedPowers_full (node : SelectionInstructions) (old next : F.Desc κ)
    (ct : def_bits (quadCiphertextLength F κ u v)) :
    selectorResharedPowers node old next node.triples (fun _ _ => false) (node.encodedOmissions (u := u) old ct) =
      (PMF.uniformOfFintype (node.Omission → SelectorMasks F κ old)).bind (fun masks =>
        selectorSimulatedPowers next fun pair =>
          selectorWrittenUniformPayload (node.encodedOmissions (u := u) old ct pair) (masks pair)) := by
  unfold selectorResharedPowers
  congr 1
  funext masks
  apply congrArg (selectorSimulatedPowers next)
  funext pair
  exact ite_eq_left (ordinal_lt_triples node pair)

private theorem uniform_instances {A : Type} [h : Nonempty A] (a b : Fintype A) :
    @PMF.uniformOfFintype A a h = @PMF.uniformOfFintype A b h :=
  congrArg (fun t => @PMF.uniformOfFintype A t h) (Subsingleton.elim _ _)

private theorem selectorSimulatedColumns_eq (node : SelectionInstructions) (next : F.Desc κ)
    (payload : SelectorPayloads F κ (Fin node.grids) (Fin node.matchings)) :
    (selectorSimulatedPowers next (r := node.matchingCap) payload).map node.columnPowers =
      (selectorShiftLaw node.matchingCap (Fin node.grids) (Fin node.matchings)).bind (fun guesses =>
        (PMF.uniformOfFintype (SelectorPlacedSlot F κ node → F.Scalar κ next)).map fun draws =>
          node.columnPowers fun pair guess bit entry =>
            bracketElement F .two κ next (if guess = guesses pair then
              if entry = 0 then selectorBitValue (payload pair bit) else 0 else draws (pair, guess, bit, entry))) := by
  unfold selectorSimulatedPowers
  rw [PMF.map_bind]
  apply congrArg (selectorShiftLaw node.matchingCap (Fin node.grids) (Fin node.matchings)).bind
  funext guesses
  rw [PMF.map_comp]
  apply congrArg₂ PMF.map
  · rfl
  · exact uniform_instances _ _

set_option maxHeartbeats 500000 in
private theorem selectorSuffixScalars_exact (node : SelectionInstructions) (old next : F.Desc κ)
    (ct : def_bits (quadCiphertextLength F κ u v)) :
    (selectorResharedPowers node old next node.triples (fun _ _ => false) (node.encodedOmissions (u := u) old ct)).map
      node.columnPowers =
    (selectorShiftLaw node.matchingCap (Fin node.grids) (Fin node.matchings)).bind (fun guesses =>
      (PMF.uniformOfFintype (node.Omission × Fin 3 → F.Scalar κ old)).bind (fun masks =>
        (PMF.uniformOfFintype (SelectorPlacedSlot F κ node → F.Scalar κ next)).map
          (suffixScalars (u := u) node old next ct guesses masks))) := by
  rw [selectorResharedPowers_full (u := u), PMF.map_bind]
  conv_lhs =>
    enter [2, masks]
    rw [selectorSimulatedColumns_eq node next]
  rw [PMF.bind_comm (PMF.uniformOfFintype (node.Omission → SelectorMasks F κ old))]
  apply congrArg (selectorShiftLaw node.matchingCap (Fin node.grids) (Fin node.matchings)).bind
  funext guesses
  rw [← PMF.uniformOfFintype_map_equiv (reshareWordEquiv node.Omission (F.Scalar κ old)), PMF.bind_map]
  rfl

/-- The actual coin law for one suffix selector, independent of its two descriptions. -/
def selectorSuffixTapeLaw (F : def_pairing) (κ ellP : ℕ) (node : SelectionInstructions) :
    PMF (SelectorSuffixTape F κ ellP node) :=
  (selectorShiftLaw node.matchingCap (Fin node.grids) (Fin node.matchings)).bind fun guesses =>
    (PMF.uniformOfFintype (node.Omission × Fin 3 → def_bits ellP)).bind fun masks =>
      (PMF.uniformOfFintype (SelectorPlacedSlot F κ node → def_bits ellP)).map
        fun fresh => ⟨reshareWordEquiv node.Omission (def_bits ellP) masks, guesses, fresh⟩

private theorem uniformWords_map_draws {ι : Type} [Fintype ι] [DecidableEq ι] {ellP : ℕ} (d : F.Desc κ) :
    (PMF.uniformOfFintype (ι → def_bits ellP)).map
      (fun words i => modPDraw (p := F.order κ d) (words i)) =
      PMF.pi (fun _ : ι => modPDrawLaw ellP (F.order κ d)) := by
  rw [← PMF.pi_uniformOfFintype]
  exact (PMF.pi_map (fun _ : ι => PMF.uniformOfFintype (def_bits ellP))
    (fun _ word => modPDraw (p := F.order κ d) word)).symm

/-- Counting the fixed indices gives the separate old and new field draw counts. -/
def selectorSuffixDrawCount (F : def_pairing) (κ : ℕ) (node : SelectionInstructions) : ℕ :=
  Fintype.card (node.Omission × Fin 3) + Fintype.card (SelectorPlacedSlot F κ node)

set_option maxHeartbeats 900000 in
/-- Changing both arrays to bounded draws incurs their total count times the field error. -/
theorem selectorSuffix_bounded_dist {C : Configuration} {I : Instance} (valid : C.Valid)
    (shape : C.ValidInstance I) (node : SelectionInstructions)
    (old next : C.pairing.Desc (C.groupIndex I)) (ho : old ∈ (C.pairing.setup (C.groupIndex I)).support)
    (hn : next ∈ (C.pairing.setup (C.groupIndex I)).support)
    (ct : def_bits (quadCiphertextLength C.pairing (C.groupIndex I) u v))
    (finish : List (C.pairing.Carrier .two (C.groupIndex I) next) → BitLaw n) :
    dist (((selectorResharedPowers node old next node.triples (fun _ _ => false)
        (node.encodedOmissions (u := u) old ct)).map node.columnPowers).bind finish)
      ((selectorSuffixTapeLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) node).bind fun tape =>
        finish (selectorSuffixColumnsOnTape (u := u) node old next ct tape)) ≤
      (selectorSuffixDrawCount C.pairing (C.groupIndex I) node : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  classical
  let F := C.pairing
  let κ := C.groupIndex I
  let ellP := C.scalarTapeWidth I
  let m := node.Omission × Fin 3
  let s := SelectorPlacedSlot F κ node
  rw [selectorSuffixScalars_exact (u := u)]
  simp only [selectorSuffixTapeLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply bind_dist_le_const
  intro guesses _
  let out := fun (masks : m → F.Scalar κ old) (fresh : s → F.Scalar κ next) =>
    finish (suffixScalars (u := u) node old next ct guesses masks fresh)
  let exactMasks := PMF.uniformOfFintype (m → F.Scalar κ old)
  let exactFresh := PMF.uniformOfFintype (s → F.Scalar κ next)
  let boundedMasks := PMF.pi fun _ : m => modPDrawLaw ellP (F.order κ old)
  let boundedFresh := PMF.pi fun _ : s => modPDrawLaw ellP (F.order κ next)
  have rhs : ((PMF.uniformOfFintype (m → def_bits ellP)).bind fun masks =>
      (PMF.uniformOfFintype (s → def_bits ellP)).bind fun fresh =>
        finish (selectorSuffixColumnsOnTape (u := u) node old next ct
          ⟨reshareWordEquiv node.Omission (def_bits ellP) masks, guesses, fresh⟩)) =
      boundedMasks.bind (fun masks => boundedFresh.bind (out masks)) := by
    unfold boundedMasks boundedFresh
    rw [← uniformWords_map_draws old, PMF.bind_map]
    congr 1
    funext masks
    simp only [Function.comp_def]
    rw [← uniformWords_map_draws next, PMF.bind_map]
    apply congrArg (PMF.uniformOfFintype (s → def_bits ellP)).bind
    funext fresh
    apply congrArg finish
    unfold selectorSuffixColumnsOnTape suffixScalars SelectionInstructions.columnPowers
    apply List.map_congr_left
    rintro ⟨pair, guess, bit, entry⟩ _
    dsimp only [Function.comp_apply, selectorSuffixPowerOnTape]
    by_cases hg : guess = guesses pair
    · by_cases he : entry = 0
      · simp only [hg, he, ite_true]
        rfl
      · simp only [hg, he, ite_true, ite_false]
    · simp only [hg, ite_false]
  change dist (exactMasks.bind fun masks => exactFresh.bind (out masks))
    ((PMF.uniformOfFintype (m → def_bits ellP)).bind _) ≤ _
  rw [rhs]
  have hm := C.boundedFieldDraws_dist I valid shape (fun _ : m => old) (fun _ => ho)
  have hs := C.boundedFieldDraws_dist I valid shape (fun _ : s => next) (fun _ => hn)
  have h1 : dist (exactMasks.bind fun masks => exactFresh.bind (out masks))
      (boundedMasks.bind fun masks => exactFresh.bind (out masks)) ≤
      (Fintype.card m : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
    rw [dist_comm]
    exact (PMF.dist_bind_le _ _ _).trans hm
  have h2 : dist (boundedMasks.bind fun masks => exactFresh.bind (out masks))
      (boundedMasks.bind fun masks => boundedFresh.bind (out masks)) ≤
      (Fintype.card s : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
    apply bind_dist_le_const
    intro masks _
    rw [dist_comm]
    exact (PMF.dist_bind_le _ _ _).trans hs
  refine (dist_triangle _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  simp only [selectorSuffixDrawCount, Nat.cast_add, add_mul, m, s, F, κ]

end Obfuscation.FE1

end
