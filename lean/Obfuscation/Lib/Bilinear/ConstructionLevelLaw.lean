module

public import Obfuscation.Defs.Bilinear.ConstructionLevels
public import Obfuscation.Lib.FE1.DescentLayoutLaw
public import Obfuscation.Lib.Bilinear.ForestStructure
public import Obfuscation.Proofs.cor_layer_realise

/-!
Outside Lean: none.

Checks that the construction's public level layout has a fixed realisation
plan, that each private forest instantiates it, and that the reader recovers
the actual value of any named cell in its level.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open FE1

variable {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)
    (hA : c.schedule.Admissible)

/-- The numerical states aligned to the public order of each level. -/
def ConstructionInputs.levelStates (X : c.RootArrays) (weights : c.Weights) (t : ℕ) :
    (c.levelLayout hA t).States m :=
  descentLevelStates (c.forest hA X weights) (c.forestShape hA)
    (descentForest_shape_eq c.rootAddresses c.invocationRule weights
      c.setup.rounds_pos c.setup.rows_pos hA X) t

theorem construction_levelFamily_eq (X : c.RootArrays) (weights : c.Weights) (t : ℕ) :
    levelNodes (c.forest hA X weights) t = c.levelFamily hA t (c.levelStates hA X weights t) := by
  let F := c.forest hA X weights
  let same : forestPublicShape F = c.forestShape hA :=
    descentForest_shape_eq c.rootAddresses c.invocationRule weights c.setup.rounds_pos c.setup.rows_pos hA X
  let L := c.levelLayout hA t
  let E := c.levelStates hA X weights t
  have hnode (i : Fin L.count) :
      (⟨L.round i, ((c.levelShapes hA t).get i).address, (E i).val⟩ : c.Node) =
        descentLevelNode same t i := by
    have hp := descentLevelState_pack same t i
    have ha := congrArg ForestNodeShape.address (descentLevelNode_shape same t i)
    have hA₀ (S : State M m (L.round i) (L.width i)) (hh : S.shape = L.shape i) :
        { shape := L.shape i, width_pos := S.width_pos,
          multiplier := by rw [← hh]; exact S.multiplier,
          table := by rw [← hh]; exact S.table } = S := by
      have he (shape : Shape M) (hh : S.shape = shape) :
          { shape := shape, width_pos := S.width_pos,
            multiplier := by rw [← hh]; exact S.multiplier,
            table := by rw [← hh]; exact S.table } = S := by
        subst shape
        cases S
        rfl
      exact he (L.shape i) hh
    have hE : L.state E i = (E i).val := hA₀ (E i).val (E i).property
    have hnode_eq (node : c.Node) (haddr : node.address = ((c.levelShapes hA t).get i).address)
        (hp : RealisationLayout.packState (E i).val = RealisationLayout.packState node.state) :
        (⟨L.round i, ((c.levelShapes hA t).get i).address, (E i).val⟩ : c.Node) = node := by
      rcases node with ⟨round, addr, state⟩
      change addr = ((c.levelShapes hA t).get i).address at haddr
      change RealisationLayout.packState (E i).val = RealisationLayout.packState state at hp
      have hr : round = L.round i := (congrArg Sigma.fst hp).symm
      subst round
      have hpack := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
      have he : (E i).val = state := eq_of_heq (Sigma.mk.inj_iff.mp hpack).2
      subst addr state
      rfl
    change RealisationLayout.packState (L.state E i) = _ at hp
    rw [hE] at hp
    exact hnode_eq _ ha hp
  unfold ConstructionInputs.levelFamily
  change levelNodes F t = List.ofFn (fun i : Fin L.count =>
    (⟨L.round i, ((c.levelShapes hA t).get i).address, (E i).val⟩ : c.Node))
  simp_rw [hnode]
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact descentLevelLength same t
  · intro n hn hf
    simp only [List.getElem_ofFn]
    rfl

private theorem construction_level_closed (X : c.RootArrays) (weights : c.Weights) (t : ℕ) :
    (c.levelLayout hA t).Closed c.schedule (c.levelAddresses hA t)
      (c.levelStates hA X weights t) := by
  exact descentLevel_closed
    (descentForest_shape_eq c.rootAddresses c.invocationRule weights
      c.setup.rounds_pos c.setup.rows_pos hA X) t c.rootAddresses
    (descentForest_levelClosed c.rootAddresses c.invocationRule weights
      c.setup.rounds_pos c.setup.rows_pos hA X t)
    (descentForest_address_nodup c.rootAddresses c.invocationRule weights
      c.setup.rounds_pos c.setup.rows_pos hA X)

theorem construction_level_plans :
    ∃ plan : ∀ t, RealisationPlan (c.levelLayout hA t) c.schedule (c.levelAddresses hA t),
      (∀ t, (plan t).Valid) ∧
      ∀ (X : c.RootArrays) (weights : c.Weights) (t : ℕ),
        (plan t).Realises (c.levelStates hA X weights t) := by
  let X₀ : c.RootArrays := fun _ _ _ _ => 0
  let W₀ : c.Weights := fun _ _ _ _ => ⟨fun _ => 0, fun _ => 0⟩
  have hb : c.BitRoots X₀ := fun _ _ _ _ => Or.inl rfl
  have same := descentForest_shape_eq c.rootAddresses c.invocationRule W₀
    c.setup.rounds_pos c.setup.rows_pos hA X₀
  have hex (t : ℕ) := cor_layer_realise k M m α c.setup c.schedule
    (c.levelLayout hA t) (c.levelAddresses hA t)
    (descentLevel_wellShaped same t fun n hn =>
        (descentForest_state_invariants c.rootAddresses c.invocationRule W₀
          c.setup.rounds_pos c.setup.rows_pos hA X₀ hb n hn).1)
    (descentLevel_publicClosed same t c.rootAddresses (construction_level_closed c hA X₀ W₀ t))
  choose p hP hE using hex
  exact ⟨p, hP, fun X W t => hE t _ (construction_level_closed c hA X W t)⟩

private theorem construction_cell_of_pack {r r' : Fin k} {w w' : ℕ}
    {S : State M m r w} {S' : State M m r' w'}
    (hp : RealisationLayout.packState S = RealisationLayout.packState S') (a : Addresses k M m)
    (cell : S'.Cell) : ∃ d : S.Cell, d.code = cell.code ∧ S.value a d = S'.value a cell := by
  have hr : r = r' := congrArg Sigma.fst hp
  subst r'
  have hbody := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  have hw : w = w' := congrArg Sigma.fst hbody
  subst w'
  have he := eq_of_heq (Sigma.mk.inj_iff.mp hbody).2
  subst S'
  exact ⟨cell, rfl, rfl⟩

theorem construction_levelReader_eq
    (plan : ∀ t, RealisationPlan (c.levelLayout hA t) c.schedule (c.levelAddresses hA t))
    (X : c.RootArrays) (weights : c.Weights)
    (t : ℕ) (hP : (plan t).Realises (c.levelStates hA X weights t))
    (node : c.Node) (hn : node ∈ levelNodes (c.forest hA X weights) t)
    (cell : node.state.Cell) :
    c.levelReader hA plan (c.levelStates hA X weights) t node.address cell.code =
      node.state.value (c.rootAddresses node.address.root) cell := by
  let L := c.levelLayout hA t
  let E := c.levelStates hA X weights t
  let F := c.forest hA X weights
  let addr : Fin L.count → ForestAddress c.rootCount c.pBits :=
    fun i => ((c.levelShapes hA t).get i).address
  have same : forestPublicShape F = c.forestShape hA :=
    descentForest_shape_eq c.rootAddresses c.invocationRule weights c.setup.rounds_pos c.setup.rows_pos hA X
  obtain ⟨i, hi⟩ := descentLevelNode_exists same hn
  have ha : node.address = addr i := by
    exact congrArg ForestNodeShape.address
      ((congrArg ForestNode.publicShape hi).symm.trans (descentLevelNode_shape same t i))
  have hp : RealisationLayout.packState (L.state E i) = RealisationLayout.packState node.state :=
    (descentLevelState_pack same t i).trans (congrArg (fun n : c.Node => RealisationLayout.packState n.state) hi)
  obtain ⟨d, hc, hvalue⟩ := construction_cell_of_pack hp (c.levelAddresses hA t i) cell
  have hnodup : (F.map ForestNode.address).Nodup :=
    descentForest_address_nodup c.rootAddresses c.invocationRule weights
      c.setup.rounds_pos c.setup.rows_pos hA X
  have hmember : (List.finRange L.count).find? (fun j => decide (addr j = node.address)) = some i := by
    rw [ha]
    apply list_find_unique _ _ _ (List.mem_finRange i)
    intro j
    rw [decide_eq_true_eq]
    exact ⟨fun e => descentLevelAddress_injective same hnodup t e, fun e => congrArg addr e⟩
  have hcell : ((L.shape i).cells (L.width i)).find? (fun z => z.code == cell.code) = some d := by
    rw [← hc]
    apply list_find_unique _ _ _ (Shape.mem_cells _ d)
    intro j
    rw [beq_iff_eq]
    exact ⟨fun e => shapeCell_code_injective (B := L.width i) _ e, fun e => congrArg Shape.Cell.code e⟩
  unfold ConstructionInputs.levelReader RealisationLayout.readCell
  change ((List.finRange L.count).find? (fun j => decide (addr j = node.address))).elim 0 _ = _
  rw [hmember]
  change (((L.shape i).cells (L.width i)).find? (fun z => z.code == cell.code)).elim 0 _ = _
  rw [hcell]
  exact (hP i d).symm.trans (hvalue.trans (congrArg
    (fun a : Addresses k M m => node.state.value a cell) (congrArg (fun u : ForestAddress c.rootCount c.pBits => c.rootAddresses u.root) ha).symm))

end Obfuscation.Bilinear

end
