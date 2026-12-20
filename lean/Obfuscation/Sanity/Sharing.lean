module

public import Obfuscation.Defs.Sharing.Simulation
public import Obfuscation.Defs.Sharing.ConnectorTrees
import Obfuscation.Statements.lem_one_share_sim

@[expose] public section

namespace Obfuscation.Sanity

open scoped BigOperators ENNReal

-- The one-cell simulation has 66 mask columns and the exponent is 2 · 2^4 = 32.
example (h : Statements.lem_one_share_sim) (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (data : Sharing.SharingPublic 0 0 2 1 1 (ExpGarbling.NB 0)) (layout : Routing.Layout 0 0 1)
    (x : def_bits 0) (rawB : def_bits (ExpGarbling.NB 0)) (u : Fin 2)
    (outside : Fin 1 → Sharing.ShareArray (Routing.M 0) (Sharing.outputTypeCount 0 0 2 1 1))
    (realizes : Sharing.RealizesOpening data layout x rawB) :
    Cslib.Probability.CloseTo (Sharing.realLaw F κ d data layout x rawB u outside)
      (Sharing.idealLaw F κ d data layout x rawB u outside) (66 * ((2 : ℝ≥0∞) ^ (32 : ℕ))⁻¹) :=
  h.2.2.2.2 F κ d 0 0 1 0 2 1 1 data layout x rawB u outside realizes

-- Two term leaves and two connectors give three independent edge bits.
example : ∀ left right : Sharing.TreeEdge 2 → ZMod 2,
    (∀ v, Sharing.treeIncidence left v = Sharing.treeIncidence right v) →
    ∀ e, left e = right e := by decide

-- The image is exactly the even-parity subspace. An odd vector is excluded.
example : ∀ bits : Sharing.TreeVertex 2 → ZMod 2,
    (∃ pads : Sharing.TreeEdge 2 → ZMod 2, ∀ v, Sharing.treeIncidence pads v = bits v) ↔
      (∑ v, bits v) = 0 := by decide

-- A term with the share triple `(0,0,1)` belongs to the two corresponding trees.
example :
    let v : Sharing.ScalarVertex 0 1 0 := .inl (((0, 0), 0), (0, 0, 1))
    ∀ u : Fin 2, Sharing.inTree u v = true := by decide

-- An interior connector meets its leaf and its predecessor and successor connectors.
example : Sharing.scalarDegree
    (.inr (0, ⟨1, by decide⟩) : Sharing.ScalarVertex 0 0 1) = 3 := by decide

private def degreeFixtureTriples (u : Fin 3) : List (Sharing.ShareTriple 2) :=
  (List.ofFn (Sharing.tripleIndex 2).symm).filter (Sharing.mentions u)

-- The finite reference lists give the same triples in the same order.
private theorem mentioningTriples_degreeFixture (u : Fin 3) :
    Sharing.mentioningTriples u = degreeFixtureTriples u := by
  let le (a b : Sharing.ShareTriple 2) : Prop := (Sharing.tripleIndex 2 a).val ≤ (Sharing.tripleIndex 2 b).val
  let : Std.Total le := ⟨fun _ _ => Nat.le_total _ _⟩
  let : IsTrans (Sharing.ShareTriple 2) le := ⟨fun _ _ _ => Nat.le_trans⟩
  let source (w : Fin 3) := List.ofFn fun i => Sharing.firstMentionTriple w ((Sharing.firstMentionIndex 2).symm i)
  have reference : ∀ w, (∀ triple, List.count triple (source w) = List.count triple (degreeFixtureTriples w)) ∧
      (degreeFixtureTriples w).Pairwise le := by decide +kernel
  have sorted := List.pairwise_insertionSort le (source u)
  have perm := (List.perm_insertionSort le (source u)).trans (List.perm_iff_count.mpr (reference u).1)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ ab ba =>
    (Sharing.tripleIndex 2).injective (Fin.ext (Nat.le_antisymm ab ba))) sorted (reference u).2 perm

private theorem treeVertex_degreeFixture (u : Fin 3) :
    Sharing.treeVertex (n := 0) (h := 2) (j := 0) u = fun
      | .inl i =>
        let (inner, rank) := finProdFinEquiv.symm i
        .inl ((Sharing.innerIndex 0 0).symm inner, (degreeFixtureTriples u)[rank.val]?.getD (u, u, u))
      | .inr i => .inr (u, i) := by
  funext v
  cases v with
  | inl i =>
    let rank := (finProdFinEquiv.symm i : Fin (Sharing.innerCount 0 0) × Fin (Sharing.mentioningCount 2)).2
    let index := Fin.cast (Sharing.mentioningTriples_length u).symm rank
    apply congrArg (Sum.inl : Sharing.TermVertex 0 2 0 → Sharing.ScalarVertex 0 2 0)
    refine Prod.ext rfl ?_
    change (Sharing.mentioningTriples u).get index = (degreeFixtureTriples u)[rank.val]?.getD _
    have lookup := (List.getElem?_eq_getElem index.isLt : (Sharing.mentioningTriples u)[index.val]? = _)
    rw [← mentioningTriples_degreeFixture u, show rank.val = index.val by rfl, lookup]
    rfl
  | inr i => rfl

-- Each distinct share in the triple supplies exactly one incident edge.
example :
    let term (r : Sharing.ShareTriple 2) : Sharing.ScalarVertex 0 2 0 := .inl (((0, 0), 0), r)
    Sharing.scalarDegree (term (0, 1, 2)) = 3 ∧ Sharing.scalarDegree (term (0, 0, 1)) = 2 := by
  simp only [Sharing.scalarDegree, Sharing.incidentEdges, Sharing.connectorEdgeEnds, treeVertex_degreeFixture]
  decide +kernel

-- With one nonzero edge bit, the other terms of the defining sum are zero.
private theorem connectorIncidence_onePad {n h j : ℕ} (u : Fin (h + 1))
    (edge : Sharing.TreeEdge (Sharing.connectorLeafCount n h j)) (v : Sharing.ScalarVertex n h j) :
    Sharing.connectorIncidence u (fun e => if e = edge then 1 else 0) v =
      (if (Sharing.connectorEdgeEnds u edge).1 = v then 1 else 0) +
      (if (Sharing.connectorEdgeEnds u edge).2 = v then 1 else 0) := by
  unfold Sharing.connectorIncidence Sharing.incidence
  rw [Finset.sum_eq_single edge]
  · simp
  · intro e _ different
    simp [different]
  · simp

private theorem sharingEmitAt_oneShare {n j : ℕ}
    (pads : Sharing.TreeEdge (Sharing.connectorLeafCount n 0 j) → ZMod 2) (v : Sharing.ScalarVertex n 0 j) :
    Sharing.sharingEmitAt (fun _ => 0) (fun _ => pads) v = Sharing.connectorIncidence 0 pads v := by
  unfold Sharing.sharingEmitAt
  change 0 + (∑ u : Fin 1, Sharing.connectorIncidence u pads v) = _
  rw [zero_add, Fin.sum_univ_one]

private theorem connectorTerm_oneShare {n j : ℕ} (i : Fin (Sharing.connectorLeafCount n 0 j)) :
    Sharing.connectorTerm (n := n) (h := 0) (j := j) 0 i =
      ((Sharing.innerIndex n j).symm (finProdFinEquiv.symm i).1, (0, 0, 0)) := by
  refine Prod.ext rfl ?_
  obtain ⟨a, b, c⟩ := (Sharing.connectorTerm (n := n) (h := 0) (j := j) 0 i).2
  exact Prod.ext (Fin.fin_one_eq_zero a) (Prod.ext (Fin.fin_one_eq_zero b) (Fin.fin_one_eq_zero c))

-- (n, h, j) = (0, 0, 1): 4 terms, 4 connectors, 7 edges, one share.
-- One spine edge set: exactly its two connectors flip.
example :
    let pads : Fin 1 → Sharing.TreeEdge (Sharing.connectorLeafCount 0 0 1) → ZMod 2 :=
      fun _ e => if e = .inr ⟨1, by decide⟩ then 1 else 0
    ∀ v : Sharing.ScalarVertex 0 0 1,
      Sharing.sharingEmitAt (fun _ => 0) pads v =
        if v = .inr (0, ⟨1, by decide⟩) ∨ v = .inr (0, ⟨2, by decide⟩) then 1 else 0 := by
  simp only [sharingEmitAt_oneShare, connectorIncidence_onePad, Sharing.connectorEdgeEnds,
    Sharing.treeEdgeEnds, Sharing.treeVertex]
  decide

-- One leaf edge set: its listed term and its own connector flip.
example :
    let pads : Fin 1 → Sharing.TreeEdge (Sharing.connectorLeafCount 0 0 1) → ZMod 2 :=
      fun _ e => if e = .inl ⟨3, by decide⟩ then 1 else 0
    ∀ v : Sharing.ScalarVertex 0 0 1,
      Sharing.sharingEmitAt (fun _ => 0) pads v =
        if v = .inl (((0, 1), 1), (0, 0, 0)) ∨ v = .inr (0, ⟨3, by decide⟩) then 1 else 0 := by
  simp only [sharingEmitAt_oneShare, connectorIncidence_onePad, Sharing.connectorEdgeEnds,
    Sharing.treeEdgeEnds, Sharing.treeVertex, connectorTerm_oneShare]
  decide

-- A nonzero outside value survives. A live spine pad flips both of its connectors,
-- so the full parity distinguishes the two prescribed scalars.
example :
    let outsideTerm : Sharing.ScalarVertex 0 1 0 := .inl (((0, 0), 0), (0, 0, 0))
    let pads : Sharing.TreeEdge (Sharing.connectorLeafCount 0 1 0) → ZMod 2 :=
      fun e => if e = .inr ⟨0, by decide⟩ then 1 else 0
    let filled (scalar : ZMod 2) := Sharing.sharingFillTree 1 scalar
      (fun v => if v = outsideTerm then 1 else 0) pads
    (∑ v, filled 1 v) = 1 ∧ (∑ v, filled 0 v) ≠ 1 ∧ filled 0 outsideTerm = 1 ∧
      filled 0 (.inr (1, ⟨0, by decide⟩)) = 1 ∧ filled 0 (.inr (0, ⟨0, by decide⟩)) = 0 := by
  simp only [Sharing.sharingFillTree, connectorIncidence_onePad, Sharing.connectorEdgeEnds,
    Sharing.treeEdgeEnds, Sharing.treeVertex]
  decide +kernel

private def designatedRaw : LocalVariables.Variable 0 0 0 2 0 := .inr (.inr (1, 0))

private def designatedRawAtom : FormulaAtom (LocalVariables.variableCount 0 0 0 2 0) :=
  .variable ((LocalVariables.variableEquiv 0 0 0 2 0).symm designatedRaw)

-- An all-one output array contributes the raw bit only in its designated share and position.
example :
    let atMiddle := Sharing.sharingMiddleAtom (q := 0) (ellP := 0) (W := 0) (h := 1) (S₀ := 1)
      (XLen := 0) (fun _ => Fin.elim0) (fun _ _ _ _ => true) 0
    let t := LocalVariables.middlePosition designatedRaw
    atMiddle 0 t designatedRawAtom = 0 ∧ atMiddle 1 t designatedRawAtom = 1 ∧
      atMiddle 1 0 designatedRawAtom = 0 := by decide

private def singleCellSharing : Sharing.SharingPublic 0 0 0 1 1 1 where
  formula := fun _ _ => .leaf (.variable ((LocalVariables.variableEquiv 0 0 0 2 1).symm (.inl 0)))
  size_le := by
    intro _ _
    decide
  fits := by
    intro _ _
    decide

-- Position zero is the sole global read. The same variable at position one has no input read.
example :
    let term (t : Fin (LocalVariables.JLoc 0 0 0 + 1)) : Sharing.Template 0 0 0 1 1 :=
      .inl (0, (0, 1), .inl (((0, 1), t), (0, 1, 0)))
    Sharing.templateInputRead singleCellSharing (0, 0) (term 0) = some (1, 0) ∧
      Sharing.templateInputRead singleCellSharing (0, 0) (term 1) = none := by decide

private def shiftedWire : LocalVariables.Variable 1 0 0 2 1 := .inr (.inl (some 0, 0))

private def shiftedSharing : Sharing.SharingPublic 1 0 0 1 1 1 where
  formula := fun _ _ => .leaf (.variable ((LocalVariables.variableEquiv 1 0 0 2 1).symm shiftedWire))
  size_le := by
    intro _ _
    decide
  fits := by
    intro _ _
    decide

-- The fixed middle slot selects the column bit flip, which gives the actual wire read.
example :
    let term : Sharing.ScalarVertex 0 1 (LocalVariables.JLoc 1 0 0) :=
      .inl (((0, 1), LocalVariables.middlePosition shiftedWire), (0, 1, 0))
    let read := Sharing.templateMiddleRead shiftedSharing (0, 0) 0 term
    let typ : Fin (Sharing.outputTypeCount 1 0 0 1 1) := ⟨0, by decide⟩
    let slot : Sharing.TemplateSlot 1 0 0 1 1 := (1, typ, some 0)
    Sharing.templateMiddleSlot (q := 1) (ellP := 0) (W := 0) (S₀ := 1) term = some slot ∧
      Sharing.templateSlotAt (0, 0) slot = (1, typ, (0, 1)) ∧
      read = some (.inl (1, typ, (0, 1))) ∧ read ≠ some (.inl (1, typ, (1, 0))) := by
  decide

-- A raw template reserves one identity-offset slot for its own share.
example :
    let template : Sharing.Template 0 0 0 1 1 := .inr (1, 0)
    let typ := Sharing.outputSlot 0 0 0 1 1 (.inl (.inr 0))
    Sharing.templateSlots template = {(1, typ, none)} ∧
      (0, typ, none) ∉ Sharing.templateSlots template := by
  decide

-- The first type of each block has its own ordinal.
example :
    let slot := Sharing.outputSlot 0 0 0 1 1
    let wire := slot (.inl (.inl 0))
    let raw := slot (.inl (.inr 0))
    let formula := slot (.inr (0, .inl ⟨0, by decide⟩))
    wire.val = 0 ∧ raw.val = 1 ∧ formula.val = 529 ∧ wire ≠ raw ∧ raw ≠ formula := by
  decide

-- The two-share counts include the raw-mask templates and all connector edges.
example :
    Sharing.outputTypeCount 0 0 0 1 1 = 19590649 ∧
    Fintype.card (Sharing.TreeEdge (Sharing.connectorLeafCount 0 1 (LocalVariables.JLoc 0 0 0))) = 14839 ∧
    Fintype.card (Sharing.EmissionTemplate 660 0 1 (LocalVariables.JLoc 0 0 0)) = 30782400 ∧
    Fintype.card (Sharing.RawTemplate 0 0 0 1) = 1056 ∧
    Fintype.card (Sharing.Template 0 0 0 1 1) = 30783456 ∧
    Fintype.card (Sharing.Template 0 0 0 1 1) ≠ 30782400 := by
  simp only [Sharing.Template, Sharing.EmissionTemplate, Sharing.RawTemplate, Sharing.ScalarVertex,
    Sharing.TermVertex, Sharing.InnerIndex, SharingPosition, Sharing.ShareTriple, Sharing.TreeEdge,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  decide

end Obfuscation.Sanity

end
