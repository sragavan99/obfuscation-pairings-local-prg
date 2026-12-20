module

public import Obfuscation.Lib.FE1.SelectorSuffixSampling

/-!
Checks the concatenation of the suffix selectors in the incoming public
order. Fixing the tapes leaves a circuit for each selected power, while
changing to bounded draws sums the individual node charges.
Outside Lean: Mathlib's PMF bind and map laws and Lean's `List.getElem?_append`,
`List.getElem?_map`, and list induction equations.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {α : Type} {n κ u v : ℕ} {F : def_pairing} {src : α → def_bits n}

/-- One independent set of raw words and placements for each incoming node. -/
abbrev SelectorSuffixTapes (F : def_pairing) (κ ellP : ℕ) : List SelectionInstructions → Type
  | [] => Unit
  | node :: nodes => SelectorSuffixTape F κ ellP node × SelectorSuffixTapes F κ ellP nodes

def selectorSuffixTapesLaw (F : def_pairing) (κ ellP : ℕ) :
    (nodes : List SelectionInstructions) → PMF (SelectorSuffixTapes F κ ellP nodes)
  | [] => PMF.pure ()
  | node :: nodes => (selectorSuffixTapeLaw F κ ellP node).bind fun tape =>
      (selectorSuffixTapesLaw F κ ellP nodes).map (Prod.mk tape)

/-- The bounded selector, with its entire tape fixed independently of the previous ciphertext. -/
def selectorSuffixLevelOnTapes {ellP : ℕ} (old next : F.Desc κ)
    (ct : def_bits (quadCiphertextLength F κ u v)) : (nodes : List SelectionInstructions) →
      SelectorSuffixTapes F κ ellP nodes → List (F.Carrier .two κ next)
  | [], _ => []
  | node :: nodes, tapes => selectorSuffixColumnsOnTape (u := u) node old next ct tapes.1 ++
      selectorSuffixLevelOnTapes old next ct nodes tapes.2

/-- Project one group word from a single node's encoded output. -/
theorem selectorSuffixColumn_computes (K L : QuadProcessor F κ src)
    (node : SelectionInstructions) {ellP cost : ℕ} (tape : SelectorSuffixTape F κ ellP node)
    {ct : α → def_bits (quadCiphertextLength F κ u v)} (hct : QuadComputes src ct cost) (j : ℕ) :
    L.GroupComputes .two (fun x => (selectorSuffixColumnsOnTape (u := u) node (K.desc x) (L.desc x) (ct x) tape)[j]?.getD 0)
      (selectorSuffixPowerCost F κ ellP cost) := by
  by_cases hj : j < (node.outputOrder F κ).length
  · exact (selectorSuffixPower_computes K L node tape hct ((node.outputOrder F κ)[j])).eq_output
      (fun x => by simp only [selectorSuffixColumnsOnTape, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some])
  · refine ((L.groupZero .two).eq_output fun x => ?_).budget ?_
    · simp only [selectorSuffixColumnsOnTape, List.getElem?_map,
        List.getElem?_eq_none (by omega : (node.outputOrder F κ).length ≤ j), Option.map_none, Option.getD_none]
    · unfold selectorSuffixPowerCost
      omega

/-- The public ordinal chooses one node before evaluation and hence uses just one node's cap. -/
theorem selectorSuffixLevelColumn_computes (K L : QuadProcessor F κ src)
    (nodes : List SelectionInstructions) {ellP cost : ℕ} (tape : SelectorSuffixTapes F κ ellP nodes)
    {ct : α → def_bits (quadCiphertextLength F κ u v)} (hct : QuadComputes src ct cost) (j : ℕ) :
    L.GroupComputes .two (fun x => (selectorSuffixLevelOnTapes (u := u) (K.desc x) (L.desc x) (ct x) nodes tape)[j]?.getD 0)
      (selectorSuffixPowerCost F κ ellP cost) := by
  induction nodes generalizing j with
  | nil =>
    refine ((L.groupZero .two).eq_output (fun x => rfl)).budget ?_
    unfold selectorSuffixPowerCost
    omega
  | cons node nodes ih =>
    by_cases hj : j < (node.outputOrder F κ).length
    · refine (selectorSuffixColumn_computes K L node tape.1 hct j).eq_output fun x => ?_
      simp only [selectorSuffixLevelOnTapes, List.getElem?_append, selectorSuffixColumnsOnTape,
        List.length_map, hj, ite_true]
    · refine (ih tape.2 (j - (node.outputOrder F κ).length)).eq_output fun x => ?_
      simp only [selectorSuffixLevelOnTapes, List.getElem?_append, selectorSuffixColumnsOnTape,
        List.length_map, hj, ite_false]

/-- The level's total old and new field words. -/
def selectorSuffixLevelDraws (F : def_pairing) (κ : ℕ) (nodes : List SelectionInstructions) : ℕ :=
  (nodes.map (selectorSuffixDrawCount F κ)).sum

private theorem selectorLevelFromOmissions_cons (old next : F.Desc κ)
    (ct : def_bits (quadCiphertextLength F κ u v)) (node : SelectionInstructions) (nodes : List SelectionInstructions)
    (finish : List (F.Carrier .two κ next) → BitLaw n) :
    (selectorLevelFromOmissions (u := u) old next ct (node :: nodes)).bind finish =
    ((selectorResharedPowers node old next node.triples (fun _ _ => false)
        (node.encodedOmissions (u := u) old ct)).map node.columnPowers).bind (fun left =>
      (selectorLevelFromOmissions (u := u) old next ct nodes).bind (fun right => finish (left ++ right))) := by
  simp only [selectorLevelFromOmissions, List.mapM_cons, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, pure, bind, PMF.pure_bind]
  rfl

set_option maxHeartbeats 800000 in
/-- Replace each incoming node by its bounded, independently sampled tape. -/
theorem selectorSuffixLevel_bounded_dist {C : Configuration} {I : Instance} (valid : C.Valid)
    (shape : C.ValidInstance I) (nodes : List SelectionInstructions)
    (old next : C.pairing.Desc (C.groupIndex I)) (ho : old ∈ (C.pairing.setup (C.groupIndex I)).support)
    (hn : next ∈ (C.pairing.setup (C.groupIndex I)).support)
    (ct : def_bits (quadCiphertextLength C.pairing (C.groupIndex I) u v))
    (finish : List (C.pairing.Carrier .two (C.groupIndex I) next) → BitLaw n) :
    dist ((selectorLevelFromOmissions (u := u) old next ct nodes).bind finish)
      ((selectorSuffixTapesLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) nodes).bind fun tapes =>
        finish (selectorSuffixLevelOnTapes (u := u) old next ct nodes tapes)) ≤
      (selectorSuffixLevelDraws C.pairing (C.groupIndex I) nodes : ℝ) * (SecurityCounts.fieldErrorUnit (C.groupW I) : ℝ) := by
  induction nodes generalizing finish with
  | nil => simp [selectorLevelFromOmissions, selectorSuffixTapesLaw, selectorSuffixLevelOnTapes, selectorSuffixLevelDraws]
  | cons node nodes ih =>
    rw [selectorLevelFromOmissions_cons]
    simp only [selectorSuffixTapesLaw, selectorSuffixLevelDraws, List.map_cons, List.sum_cons,
      PMF.bind_bind, PMF.bind_map, Function.comp_def, selectorSuffixLevelOnTapes]
    let mid := (selectorSuffixTapeLaw C.pairing (C.groupIndex I) (C.scalarTapeWidth I) node).bind fun tape =>
      (selectorLevelFromOmissions (u := u) old next ct nodes).bind fun right =>
        finish (selectorSuffixColumnsOnTape (u := u) node old next ct tape ++ right)
    refine (dist_triangle _ mid _).trans ?_
    rw [Nat.cast_add, add_mul]
    apply add_le_add
    · simpa only [PMF.bind_map, Function.comp_def, mid] using selectorSuffix_bounded_dist valid shape node old next ho hn ct
        (fun left => (selectorLevelFromOmissions (u := u) old next ct nodes).bind fun right => finish (left ++ right))
    · apply bind_dist_le_const
      intro tape _
      simpa only [PMF.bind_map, Function.comp_def, selectorSuffixLevelDraws] using ih (fun right => finish (selectorSuffixColumnsOnTape (u := u) node old next ct tape ++ right))

end Obfuscation.FE1

end
