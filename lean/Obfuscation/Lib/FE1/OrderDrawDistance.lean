module

public import Obfuscation.Lib.FE1.OrderFairTape
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Tactic.Ring

/-!
Outside Lean: cslib-frontier's `PMF.pi_map`, `PMF.pi_uniformOfFintype` and
`PMF.dist_pi_le_sum`, Mathlib's `PMF.uniformOfFintype_prod`, `Finset.sum_div`,
and `Nat.cast_sum`.
Checks the summed statistical charge for the independent bounded field draws in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability
open scoped Cslib.Probability.PMF

variable {C : Configuration} {I : Instance} {o : ℕ}
variable {F : def_pairing} {κ width : ℕ}

abbrev reduceSetupDraws (S : SetupPlan C I o) (words : FairSetupDraws S) : SetupDraws S :=
  fun t i => modPDraw (words t i)

abbrev reduceSelectorDraws {node : SelectionInstructions} {old next : F.Desc κ}
    (words : FairSelectorDraws F κ width node) : SelectorTapeDraws F κ old next node :=
  (words.1, fun i => modPDraw (words.2.1 i), fun i => modPDraw (words.2.2 i))

abbrev reduceLevelDraws (S : SetupPlan C I o) (t : Fin C.levels) (words : FairLevelDraws S t) : LevelTapeDraws S t :=
  (fun i => modPDraw (words.1 i), fun i => reduceSelectorDraws (words.2 i))

abbrev reduceEncryptionDraws (S : SetupPlan C I o) (words : FairEncryptionDraws S) : EncryptionTapeDraws S :=
  (words.1, fun t => reduceLevelDraws S t (words.2 t))

abbrev encodeSetupDraws (S : SetupPlan C I o) (draws : SetupDraws S) : FairSetupDraws S :=
  fun t i => pairingNatWord (C.scalarTapeWidth I) (draws t i).val

abbrev encodeSelectorDraws {node : SelectionInstructions} {old next : F.Desc κ}
    (draws : SelectorTapeDraws F κ old next node) : FairSelectorDraws F κ width node :=
  (draws.1, fun i => pairingNatWord width (draws.2.1 i).val, fun i => pairingNatWord width (draws.2.2 i).val)

abbrev encodeLevelDraws (S : SetupPlan C I o) (t : Fin C.levels) (draws : LevelTapeDraws S t) : FairLevelDraws S t :=
  (fun i => pairingNatWord (C.scalarTapeWidth I) (draws.1 i).val, fun i => encodeSelectorDraws (draws.2 i))

abbrev encodeEncryptionDraws (S : SetupPlan C I o) (draws : EncryptionTapeDraws S) : FairEncryptionDraws S :=
  (draws.1, fun t => encodeLevelDraws S t (draws.2 t))

private abbrev boundedSelectorDraws (F : def_pairing) (κ width : ℕ) (old next : F.Desc κ)
    (node : SelectionInstructions) : PMF (SelectorTapeDraws F κ old next node) :=
  tapePair (uniformBits node.shiftWidth) (tapePair
    (boundedScalarDraws F κ old width (3 * node.triples))
    (boundedScalarDraws F κ next width (node.weightCount F κ)))

private abbrev boundedLevelDraws (S : SetupPlan C I o) (t : Fin C.levels) : PMF (LevelTapeDraws S t) :=
  tapePair (boundedScalarDraws C.pairing (C.groupIndex I) (S.groups t) (C.scalarTapeWidth I) 6)
    (PMF.pi fun i => boundedSelectorDraws C.pairing (C.groupIndex I) (C.scalarTapeWidth I)
      (S.groups t) (S.nextDescription t) ((S.plan.instructions.levels t).selectors.get i))

private abbrev boundedEncryptionDraws (S : SetupPlan C I o) : PMF (EncryptionTapeDraws S) :=
  tapePair (uniformBits S.plan.instructions.prefixWidth) (PMF.pi (boundedLevelDraws S))

private abbrev boundedSetupDraws (S : SetupPlan C I o) : PMF (SetupDraws S) :=
  PMF.pi fun t => boundedScalarDraws C.pairing (C.groupIndex I) (S.groups t)
      (C.scalarTapeWidth I) (S.quadScalarCount t)

private theorem uniformPair_map {α β γ δ : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → γ) (g : β → δ) :
    (PMF.uniformOfFintype (α × β)).map (Prod.map f g) =
      tapePair ((PMF.uniformOfFintype α).map f) ((PMF.uniformOfFintype β).map g) := by
  rw [← PMF.uniformOfFintype_prod]
  exact tapePair_map _ _ f g

private theorem uniformFamily_map {k : ℕ} {α β : Fin k → Type} [∀ i, Fintype (α i)]
    [∀ i, Nonempty (α i)] [∀ i, Finite (β i)] (f : ∀ i, α i → β i) :
    (PMF.uniformOfFintype ((i : Fin k) → α i)).map (fun words i => f i (words i)) =
      PMF.pi (fun i => (PMF.uniformOfFintype (α i)).map (f i)) := by
  rw [← PMF.pi_uniformOfFintype, PMF.pi_map]

private theorem reduceSelectorDraws_law (F : def_pairing) (κ width : ℕ) (old next : F.Desc κ)
    (node : SelectionInstructions) :
    (PMF.uniformOfFintype (FairSelectorDraws F κ width node)).map
      (reduceSelectorDraws (old := old) (next := next)) = boundedSelectorDraws F κ width old next node := by
  let masks := fun (b : Fin (3 * node.triples) → def_bits width) i => (modPDraw (b i) : F.Scalar κ old)
  let weights := fun (b : Fin (node.weightCount F κ) → def_bits width) i => (modPDraw (b i) : F.Scalar κ next)
  have h := uniformPair_map (id : def_bits node.shiftWidth → def_bits node.shiftWidth) (Prod.map masks weights)
  rw [PMF.map_id, uniformPair_map masks weights] at h
  exact h.trans (congrArg (tapePair (uniformBits node.shiftWidth))
    (congrArg₂ tapePair (boundedScalarDraws_eq F κ old width _).symm (boundedScalarDraws_eq F κ next width _).symm))

private theorem reduceLevelDraws_law (S : SetupPlan C I o) (t : Fin C.levels) :
    (PMF.uniformOfFintype (FairLevelDraws S t)).map (reduceLevelDraws S t) = boundedLevelDraws S t := by
  let nodes := (S.plan.instructions.levels t).selectors
  let rows := fun (b : Fin 6 → def_bits (C.scalarTapeWidth I)) i =>
    (modPDraw (b i) : C.pairing.Scalar (C.groupIndex I) (S.groups t))
  let select := fun (i : Fin nodes.length)
      (b : FairSelectorDraws C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (nodes.get i)) =>
    reduceSelectorDraws (old := S.groups t) (next := S.nextDescription t) b
  have h := uniformPair_map rows (fun (words : (i : Fin nodes.length) →
    FairSelectorDraws C.pairing (C.groupIndex I) (C.scalarTapeWidth I) (nodes.get i)) i => select i (words i))
  refine h.trans (congrArg₂ tapePair (boundedScalarDraws_eq _ _ _ _ _).symm ?_)
  refine (uniformFamily_map select).trans (congrArg PMF.pi (funext fun i => ?_))
  exact reduceSelectorDraws_law _ _ _ _ _ _

private theorem reduceEncryptionDraws_law (S : SetupPlan C I o) :
    (PMF.uniformOfFintype (FairEncryptionDraws S)).map (reduceEncryptionDraws S) = boundedEncryptionDraws S := by
  have h := uniformPair_map (id : def_bits S.plan.instructions.prefixWidth → def_bits S.plan.instructions.prefixWidth)
    (fun (words : (t : Fin C.levels) → FairLevelDraws S t) t => reduceLevelDraws S t (words t))
  rw [PMF.map_id] at h
  refine h.trans (congrArg (tapePair (uniformBits S.plan.instructions.prefixWidth)) ?_)
  exact (uniformFamily_map (reduceLevelDraws S)).trans (congrArg PMF.pi (funext (reduceLevelDraws_law S)))

private theorem reduceSetupDraws_law (S : SetupPlan C I o) :
    (PMF.uniformOfFintype (FairSetupDraws S)).map (reduceSetupDraws S) = boundedSetupDraws S := by
  let reduce (t : Fin C.levels) (b : Fin (S.quadScalarCount t) → def_bits (C.scalarTapeWidth I)) (i : Fin (S.quadScalarCount t)) :=
    (modPDraw (b i) : C.pairing.Scalar (C.groupIndex I) (S.groups t))
  exact (uniformFamily_map reduce).trans (congrArg PMF.pi
    (funext fun t => (boundedScalarDraws_eq C.pairing (C.groupIndex I) (S.groups t) (C.scalarTapeWidth I) _).symm))

private theorem selectorDraws_dist (valid : C.Valid) (shape : C.ValidInstance I)
    (old next : C.pairing.Desc (C.groupIndex I))
    (hold : old ∈ (C.pairing.setup (C.groupIndex I)).support)
    (hnext : next ∈ (C.pairing.setup (C.groupIndex I)).support) (node : SelectionInstructions) :
    dist (boundedSelectorDraws C.pairing (C.groupIndex I) (C.scalarTapeWidth I) old next node)
      (PMF.uniformOfFintype (SelectorTapeDraws C.pairing (C.groupIndex I) old next node)) ≤
      ((3 * node.triples + node.weightCount C.pairing (C.groupIndex I) : ℕ) : ℝ) /
        (2 : ℝ) ^ (2 * (C.groupW I) ^ 4) := by
  unfold SelectorTapeDraws
  rw [← PMF.uniformOfFintype_prod (def_bits node.shiftWidth),
    ← PMF.uniformOfFintype_prod (Fin (3 * node.triples) → C.pairing.Scalar (C.groupIndex I) old)]
  refine (tapePair_dist_le _ _ _ _).trans ?_
  change dist (uniformBits node.shiftWidth) (uniformBits node.shiftWidth) + _ ≤ _
  rw [dist_self, zero_add]
  refine (tapePair_dist_le _ _ _ _).trans ((add_le_add
    (C.boundedScalarDraws_dist I valid shape hold _) (C.boundedScalarDraws_dist I valid shape hnext _)).trans_eq ?_)
  rw [Nat.cast_add, add_div]

private theorem levelDraws_dist (S : SetupPlan C I o) (valid : C.Valid) (shape : C.ValidInstance I)
    (good : ∀ t, S.groups t ∈ (C.pairing.setup (C.groupIndex I)).support) (t : Fin C.levels) :
    dist (boundedLevelDraws S t) (PMF.uniformOfFintype (LevelTapeDraws S t)) ≤
      ((6 + ((S.plan.instructions.levels t).selectors.map fun node =>
        3 * node.triples + node.weightCount C.pairing (C.groupIndex I)).sum : ℕ) : ℝ) /
        (2 : ℝ) ^ (2 * (C.groupW I) ^ 4) := by
  let nodes := (S.plan.instructions.levels t).selectors
  let count := fun n : SelectionInstructions => 3 * n.triples + n.weightCount C.pairing (C.groupIndex I)
  let denom := (2 : ℝ) ^ (2 * (C.groupW I) ^ 4)
  have hnext : S.nextDescription t ∈ (C.pairing.setup (C.groupIndex I)).support := by
    unfold SetupPlan.nextDescription
    split <;> exact good _
  unfold LevelTapeDraws
  rw [← PMF.uniformOfFintype_prod]
  let scalar := Fin 6 → C.pairing.Scalar (C.groupIndex I) (S.groups t)
  let sel := fun i : Fin nodes.length => SelectorTapeDraws C.pairing (C.groupIndex I) (S.groups t) (S.nextDescription t) (nodes.get i)
  change dist (boundedLevelDraws S t) (tapePair (PMF.uniformOfFintype scalar) (PMF.uniformOfFintype ((i : Fin nodes.length) → sel i))) ≤ _
  have hpi : PMF.uniformOfFintype ((i : Fin nodes.length) → sel i) = PMF.pi (fun i => PMF.uniformOfFintype (sel i)) :=
    PMF.pi_uniformOfFintype.symm
  rw [hpi]
  refine (tapePair_dist_le _ _ _ _).trans ((add_le_add (C.boundedScalarDraws_dist I valid shape (good t) 6)
    ((PMF.dist_pi_le_sum _ _).trans (Finset.sum_le_sum fun i _ =>
      selectorDraws_dist valid shape (S.groups t) (S.nextDescription t) (good t) hnext (nodes.get i)))).trans_eq ?_)
  change (6 : ℝ) / denom + ∑ i : Fin nodes.length, (count (nodes.get i) : ℝ) / denom = _
  rw [← Finset.sum_div, ← add_div, Nat.cast_add, Nat.cast_ofNat, ← Nat.cast_sum]
  rw [← List.sum_ofFn]
  exact congrArg (fun counts : List ℕ => ((6 : ℝ) + counts.sum) / denom) (List.ofFn_getElem_eq_map nodes count)

/-- The bounded setup and encryption tapes, reduced to field draws, and their exact laws
have statistical distance at most the sum of the scalar charges. -/
theorem reducedTapeDraws_dist (S : SetupPlan C I o) (valid : C.Valid) (shape : C.ValidInstance I)
    (good : ∀ t, S.groups t ∈ (C.pairing.setup (C.groupIndex I)).support) :
    dist (tapePair ((PMF.uniformOfFintype (FairSetupDraws S)).map (reduceSetupDraws S))
      ((PMF.uniformOfFintype (FairEncryptionDraws S)).map (reduceEncryptionDraws S)))
      (tapePair (PMF.uniformOfFintype (SetupDraws S)) (PMF.uniformOfFintype (EncryptionTapeDraws S))) ≤
      (S.plan.orderFieldDrawCount : ℝ) / (2 : ℝ) ^ (2 * (C.groupW I) ^ 4) := by
  let denom := (2 : ℝ) ^ (2 * (C.groupW I) ^ 4)
  rw [reduceSetupDraws_law, reduceEncryptionDraws_law]
  refine (tapePair_dist_le _ _ _ _).trans ?_
  have hSetup : dist (boundedSetupDraws S) (PMF.uniformOfFintype (SetupDraws S)) ≤
      ∑ t : Fin C.levels, (S.quadScalarCount t : ℝ) / denom := by
    unfold SetupDraws
    rw [← PMF.pi_uniformOfFintype]
    exact (PMF.dist_pi_le_sum _ _).trans (Finset.sum_le_sum fun t _ =>
      C.boundedScalarDraws_dist I valid shape (good t) (S.quadScalarCount t))
  have hEnc : dist (boundedEncryptionDraws S) (PMF.uniformOfFintype (EncryptionTapeDraws S)) ≤
      ∑ t : Fin C.levels, ((6 + ((S.plan.instructions.levels t).selectors.map fun node =>
        3 * node.triples + node.weightCount C.pairing (C.groupIndex I)).sum : ℕ) : ℝ) / denom := by
    change dist (boundedEncryptionDraws S) (PMF.uniformOfFintype (def_bits S.plan.instructions.prefixWidth ×
      ((t : Fin C.levels) → LevelTapeDraws S t))) ≤ _
    have hpi : PMF.uniformOfFintype ((t : Fin C.levels) → LevelTapeDraws S t) =
      PMF.pi (fun t => PMF.uniformOfFintype (LevelTapeDraws S t)) := PMF.pi_uniformOfFintype.symm
    rw [← PMF.uniformOfFintype_prod, hpi]
    refine (tapePair_dist_le _ _ _ _).trans ?_
    change dist (uniformBits S.plan.instructions.prefixWidth) (uniformBits S.plan.instructions.prefixWidth) + _ ≤ _
    rw [dist_self, zero_add]
    exact (PMF.dist_pi_le_sum _ _).trans (Finset.sum_le_sum fun t _ => levelDraws_dist S valid shape good t)
  refine (add_le_add hSetup hEnc).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_div, ← Nat.cast_add]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  unfold PublicPlan.orderFieldDrawCount
  simp_rw [Nat.add_assoc]
  rfl

end Obfuscation.FE1

end
