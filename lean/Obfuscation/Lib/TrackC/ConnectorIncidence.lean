module

public import Obfuscation.Defs.Sharing.ConnectorTrees
import CslibFrontier.Languages.Probabilistic.Sharing
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.CharP.Two

/-!
Outside Lean: `Mathlib.Data.List.Sort` (`List.perm_insertionSort`, `List.pairwise_insertionSort`),
`Mathlib.Data.List.FinRange` (`List.nodup_ofFn`), `Mathlib.Data.List.Nodup`
(`List.Nodup.injective_get`), `Mathlib.Data.Fin.SuccPred` (`Fin.exists_succAbove_eq`),
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`Finset.sum_comm`),
`Mathlib.Algebra.BigOperators.Group.Finset.Piecewise` (`Finset.sum_ite_eq`),
`Mathlib.Algebra.CharP.Two` (`CharTwo.add_self_eq_zero`),
`Mathlib.Data.Fintype.Card` (`Function.Injective.surjective_of_finite`),
`Mathlib.Combinatorics.SimpleGraph.Acyclic` (`SimpleGraph.isTree_iff_connected_and_card`),
`Mathlib.SetTheory.Cardinal.Finite` (`Nat.card_le_card_of_surjective`),
`Mathlib.Data.Finset.Card` (`Finset.card_le_one`, `Finset.card_le_card_of_injOn`), and
`CslibFrontier.Languages.Probabilistic.Sharing` (`completeShares`, `sum_completeShares`,
`completeShares_initOfShares`).
-/

public section

namespace Obfuscation.Sharing

open scoped BigOperators

private theorem firstMentionTriple_injective {h : ℕ} (u : Fin (h + 1)) :
    Function.Injective (firstMentionTriple u) := by
  rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) ((⟨c, d⟩ | ⟨c, d⟩) | ⟨c, d⟩) equal <;>
    simp_all [firstMentionTriple, Fin.succAbove_ne, Fin.ne_succAbove,
      Fin.succAbove_right_injective.eq_iff]

private theorem exists_firstMentionTriple {h : ℕ} (u : Fin (h + 1)) (v : ShareTriple h) :
    (∃ i : FirstMention h, firstMentionTriple u i = v) ↔ mentions u v = true := by
  constructor
  · rintro ⟨((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩), rfl⟩ <;> simp [firstMentionTriple, mentions]
  · obtain ⟨a, b, c⟩ := v
    intro listed
    by_cases ha : a = u
    · exact ⟨.inl (.inl (b, c)), by simp [firstMentionTriple, ha]⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ha
      by_cases hb : b = u
      · exact ⟨.inl (.inr (i, c)), by simp [firstMentionTriple, hb]⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
        have hc : c = u := by simpa [mentions, ha, hb] using listed
        exact ⟨.inr (i, j), by simp [firstMentionTriple, hc]⟩

private theorem mentioningTriples_nodup {h : ℕ} (u : Fin (h + 1)) :
    (mentioningTriples u).Nodup := by
  unfold mentioningTriples
  exact (List.perm_insertionSort _ _).nodup_iff.mpr
    (List.nodup_ofFn.mpr ((firstMentionTriple_injective u).comp (firstMentionIndex h).symm.injective))

private theorem mem_mentioningTriples {h : ℕ} (u : Fin (h + 1)) (v : ShareTriple h) :
    v ∈ mentioningTriples u ↔ mentions u v = true := by
  unfold mentioningTriples
  rw [List.mem_insertionSort, List.mem_ofFn, ← exists_firstMentionTriple]
  exact ⟨fun ⟨k, eq⟩ => ⟨(firstMentionIndex h).symm k, eq⟩,
    fun ⟨k, eq⟩ => ⟨firstMentionIndex h k, by simpa using eq⟩⟩

private theorem connectorTerm_injective {n h j : ℕ} (u : Fin (h + 1)) :
    Function.Injective (connectorTerm (n := n) (j := j) u) := by
  intro i k equal
  let index : Fin (connectorLeafCount n h j) ≃ Fin (innerCount n j) × Fin (mentioningCount h) :=
    finProdFinEquiv.symm
  apply index.injective
  apply Prod.ext
  · exact (innerIndex n j).symm.injective (congrArg Prod.fst equal)
  · have eq := (mentioningTriples_nodup u).injective_get (congrArg Prod.snd equal)
    exact Fin.ext (congrArg (fun v : Fin (mentioningTriples u).length => v.val) eq)

theorem treeVertex_injective {n h j : ℕ} (u : Fin (h + 1)) :
    Function.Injective (treeVertex (n := n) (j := j) u) := by
  intro v w equal
  cases v with
  | inl i =>
    cases w with
    | inl k => exact congrArg Sum.inl (connectorTerm_injective u (Sum.inl.inj equal))
    | inr k => simp [treeVertex] at equal
  | inr i =>
    cases w with
    | inl k => simp [treeVertex] at equal
    | inr k => exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj equal))

theorem treeVertex_range {n h j : ℕ} (u : Fin (h + 1)) (v : ScalarVertex n h j) :
    (∃ i : TreeVertex (connectorLeafCount n h j), treeVertex u i = v) ↔ inTree u v = true := by
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | inl i =>
      unfold treeVertex inTree connectorTerm
      rw [← mem_mentioningTriples]
      exact List.get_mem ..
    | inr i => simp [treeVertex, inTree]
  · cases v with
    | inl t =>
      intro hv
      have mem : t.2 ∈ mentioningTriples u := (mem_mentioningTriples u t.2).mpr hv
      obtain ⟨index, eq⟩ := List.mem_iff_get.mp mem
      refine ⟨.inl (finProdFinEquiv (innerIndex n j t.1,
        Fin.cast (mentioningTriples_length u) index)), ?_⟩
      simp [treeVertex, connectorTerm]
      exact Prod.ext rfl eq
    | inr v =>
      obtain ⟨a, i⟩ := v
      intro hv
      have eq : a = u := by simpa [inTree] using hv
      exact ⟨.inr i, by simp [treeVertex, eq]⟩

private theorem finProdIndex_lt_iff {m n : ℕ} (a b : Fin m × Fin n) :
    finProdFinEquiv a < finProdFinEquiv b ↔ a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2 := by
  change (a.2.val + n * a.1.val < b.2.val + n * b.1.val) ↔ _
  rcases lt_trichotomy a.1 b.1 with lt | eq | gt
  · have h := Nat.mul_le_mul_left n lt
    change n * (a.1.val + 1) ≤ n * b.1.val at h
    rw [Nat.mul_add, Nat.mul_one] at h
    have := a.2.isLt
    exact iff_of_true (by omega) (Or.inl lt)
  · rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    change a₁ = b₁ at eq
    subst b₁
    simp only [lt_irrefl, false_or, true_and]
    change _ ↔ a₂.val < b₂.val
    omega
  · have h := Nat.mul_le_mul_left n gt
    change n * (b.1.val + 1) ≤ n * a.1.val at h
    rw [Nat.mul_add, Nat.mul_one] at h
    have := b.2.isLt
    exact iff_of_false (by omega) (by simp [gt.not_gt, gt.ne'])

private theorem mentioningTriples_strict {h : ℕ} (u : Fin (h + 1)) :
    StrictMono (fun i : Fin (mentioningTriples u).length =>
      tripleIndex h ((mentioningTriples u).get i)) := by
  let r : ShareTriple h → ShareTriple h → Prop :=
    fun a b => (tripleIndex h a).val ≤ (tripleIndex h b).val
  let total : Std.Total r := ⟨fun a b => le_total (tripleIndex h a).val (tripleIndex h b).val⟩
  let trans : IsTrans (ShareTriple h) r := ⟨fun _ _ _ hab hbc => Nat.le_trans hab hbc⟩
  have sorted : (mentioningTriples u).Pairwise r :=
    @List.pairwise_insertionSort _ r _ total trans _
  intro i k lt
  have le := sorted.rel_get_of_lt lt
  refine lt_of_le_of_ne le (fun eq => (ne_of_lt lt) ?_)
  exact (mentioningTriples_nodup u).injective_get ((tripleIndex h).injective eq)

/-- Terms are listed first by the inner index and then by the share triple. -/
theorem connectorTerm_strict {n h j : ℕ} (u : Fin (h + 1)) :
    StrictMono (fun i : Fin (connectorLeafCount n h j) =>
      termIndex n h j (connectorTerm u i)) := by
  intro i k lt
  let index : Fin (innerCount n j) × Fin (mentioningCount h) ≃ Fin (connectorLeafCount n h j) :=
    finProdFinEquiv
  let i' := index.symm i
  let k' := index.symm k
  have hlt : finProdFinEquiv i' < finProdFinEquiv k' := by
    change index (index.symm i) < index (index.symm k)
    rw [index.apply_symm_apply, index.apply_symm_apply]
    exact lt
  have lex := (finProdIndex_lt_iff i' k').mp hlt
  change finProdFinEquiv (innerIndex n j ((innerIndex n j).symm i'.1),
      tripleIndex h ((mentioningTriples u).get (Fin.cast (mentioningTriples_length u).symm i'.2))) <
    finProdFinEquiv (innerIndex n j ((innerIndex n j).symm k'.1),
      tripleIndex h ((mentioningTriples u).get (Fin.cast (mentioningTriples_length u).symm k'.2)))
  rw [finProdIndex_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases lex with lt | ⟨eq, lt⟩
  · exact Or.inl lt
  · exact Or.inr ⟨eq, mentioningTriples_strict u lt⟩

private theorem treeEdge_adj {m : ℕ} (e : TreeEdge m) :
    (treeGraph m).Adj (treeEdgeEnds e).1 (treeEdgeEnds e).2 := by
  refine ⟨?_, Or.inl ⟨e, Prod.eta _⟩⟩
  cases e with
  | inl i => simp [treeEdgeEnds]
  | inr i =>
    simp [treeEdgeEnds, Fin.ext_iff]

private theorem treeGraph_connected (m : ℕ) (positive : 0 < m) : (treeGraph m).Connected := by
  cases m with
  | zero => omega
  | succ m =>
    have spine : ∀ i : Fin (m + 1), (treeGraph (m + 1)).Reachable (.inr 0) (.inr i) := by
      apply Fin.induction
      · exact SimpleGraph.Reachable.refl _
      · intro i ih
        exact ih.trans (treeEdge_adj (m := m + 1) (.inr i)).reachable
    refine (SimpleGraph.connected_iff_exists_forall_reachable (G := treeGraph (m + 1))).mpr ⟨.inr 0, ?_⟩
    rintro (i | i)
    · exact (spine i).trans (treeEdge_adj (m := m + 1) (.inl i)).symm.reachable
    · exact spine i

/-- A connected graph on the leaf and connector pairs has at most `2*m - 1`
edges, since the displayed leaf and spine edges cover its edge set. -/
theorem treeGraph_isTree (m : ℕ) (positive : 0 < m) : (treeGraph m).IsTree := by
  let toEdge (e : TreeEdge m) : (treeGraph m).edgeSet :=
    ⟨Sym2.mk (treeEdgeEnds e).1 (treeEdgeEnds e).2, (SimpleGraph.mem_edgeSet (G := treeGraph m)).mpr (treeEdge_adj e)⟩
  have onto : Function.Surjective toEdge := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases ((SimpleGraph.mem_edgeSet (G := treeGraph m)).mp he).2 with ⟨edge, eq⟩ | ⟨edge, eq⟩
      · exact ⟨edge, Subtype.ext (congrArg (fun p => Sym2.mk p.1 p.2) eq)⟩
      · exact ⟨edge, Subtype.ext ((congrArg (fun p => Sym2.mk p.1 p.2) eq).trans Sym2.eq_swap)⟩
  have connected := treeGraph_connected m positive
  have lower := connected.card_vert_le_card_edgeSet_add_one
  have upper := Nat.card_le_card_of_surjective toEdge onto
  have vertices : Nat.card (TreeVertex m) = m + m := by simp [TreeVertex, Nat.card_eq_fintype_card]
  have edges : Nat.card (TreeEdge m) = m + (m - 1) := by simp [TreeEdge, Nat.card_eq_fintype_card]
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected, ?_⟩
  rw [vertices] at lower ⊢
  rw [edges] at upper
  omega

theorem connectorLeafCount_pos (n h j : ℕ) : 0 < connectorLeafCount n h j := by
  have mentions := (firstMentionIndex h (.inl (.inl (0, 0)))).isLt
  exact Nat.mul_pos (by unfold innerCount scalarCount; positivity) (by omega)

/-- The enumerated incidence set records exactly the edges with an endpoint at the vertex. -/
theorem mem_incidentEdges {n h j : ℕ} (u : Fin (h + 1)) (v : ScalarVertex n h j)
    (e : TreeEdge (connectorLeafCount n h j)) :
    e ∈ incidentEdges u v ↔ (connectorEdgeEnds u e).1 = v ∨ (connectorEdgeEnds u e).2 = v := by
  simp [incidentEdges]

private theorem termIncident_iff {n h j : ℕ} (u : Fin (h + 1)) (t : TermVertex n h j)
    (e : TreeEdge (connectorLeafCount n h j)) :
    e ∈ incidentEdges u (.inl t) ↔ ∃ i, e = .inl i ∧ connectorTerm u i = t := by
  rw [mem_incidentEdges]
  cases e <;> simp [connectorEdgeEnds, treeEdgeEnds, treeVertex]

private theorem termIncident_card_le_one {n h j : ℕ} (u : Fin (h + 1)) (t : TermVertex n h j) :
    (incidentEdges u (.inl t)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨i, rfl, eq⟩ := (termIncident_iff u t e).mp he
  obtain ⟨k, rfl, eq'⟩ := (termIncident_iff u t f).mp hf
  exact congrArg Sum.inl (connectorTerm_injective u (eq.trans eq'.symm))

private theorem connectorIncident_card_le_three {n h j : ℕ} (u : Fin (h + 1))
    (k : Fin (connectorLeafCount n h j)) :
    (incidentEdges u (.inr (u, k))).card ≤ 3 := by
  let classify : TreeEdge (connectorLeafCount n h j) → Fin 3
    | .inl _ => 0
    | .inr i => if i.val = k.val then 1 else 2
  have bound := Finset.card_le_card_of_injOn (s := incidentEdges u (.inr (u, k)))
    (t := Finset.univ) classify (fun _ _ => Finset.mem_univ _) ?_
  · simpa using bound
  intro e he f hf eq
  have eh := (mem_incidentEdges u (.inr (u, k)) e).mp he
  have fh := (mem_incidentEdges u (.inr (u, k)) f).mp hf
  cases e with
  | inl i =>
    cases f with
    | inl j =>
      simp [connectorEdgeEnds, treeEdgeEnds, treeVertex] at eh fh
      exact congrArg Sum.inl (eh.trans fh.symm)
    | inr j => by_cases atStart : j.val = k.val <;> simp [classify, atStart] at eq
  | inr i =>
    cases f with
    | inl j => by_cases atStart : i.val = k.val <;> simp [classify, atStart] at eq
    | inr j =>
      have hi : i.val = k.val ∨ i.val + 1 = k.val := by
        simpa [connectorEdgeEnds, treeEdgeEnds, treeVertex, Fin.ext_iff] using eh
      have hj : j.val = k.val ∨ j.val + 1 = k.val := by
        simpa [connectorEdgeEnds, treeEdgeEnds, treeVertex, Fin.ext_iff] using fh
      by_cases ileft : i.val = k.val <;> by_cases jleft : j.val = k.val <;>
        simp [classify, ileft, jleft] at eq
      all_goals exact congrArg Sum.inr (Fin.ext (by omega))

/-- A term meets one leaf edge of each distinct share. A connector meets
only its leaf edge and its two possible spine edges. -/
theorem scalarDegree_le_three {n h j : ℕ} (v : ScalarVertex n h j) :
    scalarDegree v ≤ 3 := by
  cases v with
  | inl t =>
    let shares : Finset (Fin (h + 1)) := {t.2.1, t.2.2.1, t.2.2.2}
    calc
      scalarDegree (.inl t) = ∑ u ∈ shares, (incidentEdges u (.inl t)).card := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro u _ absent
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e mem
        obtain ⟨i, _, eq⟩ := (termIncident_iff u t e).mp mem
        have onTree := (treeVertex_range u (.inl t)).mp ⟨.inl i, congrArg Sum.inl eq⟩
        have hit : t.2.1 = u ∨ t.2.2.1 = u ∨ t.2.2.2 = u := by
          simpa only [inTree, mentions, Bool.or_eq_true, beq_iff_eq, or_assoc] using onTree
        apply absent
        simp only [shares, Finset.mem_insert, Finset.mem_singleton]
        exact hit.imp Eq.symm (Or.imp Eq.symm Eq.symm)
      _ ≤ ∑ _u ∈ shares, 1 := Finset.sum_le_sum (fun u _ => termIncident_card_le_one u t)
      _ = shares.card := by simp
      _ ≤ 3 := by
        have outer := Finset.card_insert_le t.2.1 {t.2.2.1, t.2.2.2}
        have inner := Finset.card_insert_le t.2.2.1 {t.2.2.2}
        simp only [Finset.card_singleton] at inner
        exact outer.trans (by omega)
  | inr v =>
    obtain ⟨owner, k⟩ := v
    unfold scalarDegree
    rw [Finset.sum_eq_single owner]
    · exact connectorIncident_card_le_three owner k
    · intro u _ other
      apply Finset.card_eq_zero.mpr
      ext e
      rw [mem_incidentEdges]
      cases e <;> simp [connectorEdgeEnds, treeEdgeEnds, treeVertex, other]
    · simp

/-- Summing all vertex parities counts the bit of each edge twice. -/
theorem incidence_sum {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (endpoints : E → V × V) (pads : E → ZMod 2) :
    (∑ v, incidence endpoints pads v) = 0 := by
  unfold incidence
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp [CharTwo.add_self_eq_zero]

private theorem incidence_sum_on {V E : Type} [DecidableEq V] [Fintype E]
    (endpoints : E → V × V) (pads : E → ZMod 2) (vertices : Finset V) :
    (∑ v ∈ vertices, incidence endpoints pads v) =
      ∑ e, ((if (endpoints e).1 ∈ vertices then pads e else 0) +
        (if (endpoints e).2 ∈ vertices then pads e else 0)) := by
  unfold incidence
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]

private theorem treeIncidence_leaf {m : ℕ} (pads : TreeEdge m → ZMod 2) (i : Fin m) :
    treeIncidence pads (.inl i) = pads (.inl i) := by
  unfold treeIncidence incidence
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp [treeEdgeEnds]
  · intro e _ he
    cases e with
    | inl j => simp [treeEdgeEnds, show j ≠ i from fun eq => he (congrArg Sum.inl eq)]
    | inr j => simp [treeEdgeEnds]
  · simp

private def vertexOrdinal {m : ℕ} : TreeVertex m → ℕ := Sum.elim Fin.val Fin.val

private def treePrefix {m : ℕ} (i : ℕ) : Finset (TreeVertex m) :=
  Finset.univ.filter fun v => vertexOrdinal v ≤ i

private theorem mem_treePrefix {m : ℕ} (i : ℕ) (v : TreeVertex m) :
    v ∈ treePrefix i ↔ vertexOrdinal v ≤ i := by
  unfold treePrefix
  rw [@Finset.mem_filter (TreeVertex m) (fun w => vertexOrdinal w ≤ i)]
  simp only [Finset.mem_univ, true_and]

/-- Summing the prefix containing both vertices at every listed index isolates
the unique spine edge from the end of that prefix to its successor. -/
private theorem treeIncidence_spine {m : ℕ} (pads : TreeEdge m → ZMod 2) (i : Fin (m - 1)) :
    (∑ v ∈ treePrefix i.val, treeIncidence pads v) = pads (.inr i) := by
  rw [treeIncidence, incidence_sum_on]
  calc
    _ = ∑ e : TreeEdge m, if e = .inr i then pads e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      cases e with
      | inl j =>
        simp only [treeEdgeEnds, mem_treePrefix, vertexOrdinal, Sum.elim_inl, Sum.elim_inr,
          reduceCtorEq, ite_false]
        split <;> simp [CharTwo.add_self_eq_zero]
      | inr j =>
        rcases lt_trichotomy j i with lt | eq | gt
        · have h₀ : j.val ≤ i.val := lt.le
          have h₁ : j.val + 1 ≤ i.val := lt
          simp [treeEdgeEnds, mem_treePrefix, vertexOrdinal, h₀, h₁, lt.ne, CharTwo.add_self_eq_zero]
        · subst j
          simp [treeEdgeEnds, mem_treePrefix, vertexOrdinal]
        · have h₀ : ¬ j.val ≤ i.val := not_le_of_gt gt
          have h₁ : ¬ j.val + 1 ≤ i.val := by
            have : i.val < j.val := gt
            omega
          simp [treeEdgeEnds, mem_treePrefix, vertexOrdinal, h₀, h₁, gt.ne']
    _ = _ := by simp

theorem treeIncidence_injective (m : ℕ) : Function.Injective (treeIncidence (m := m)) := by
  intro a b same
  funext e
  cases e with
  | inl i => calc
      a (.inl i) = treeIncidence a (.inl i) := (treeIncidence_leaf a i).symm
      _ = treeIncidence b (.inl i) := congrFun same (.inl i)
      _ = b (.inl i) := treeIncidence_leaf b i
  | inr i =>
    have eq := congrArg (fun f : TreeVertex m → ZMod 2 => ∑ v ∈ treePrefix i.val, f v) same
    rw [treeIncidence_spine, treeIncidence_spine] at eq
    exact eq

/-- Every even vertex vector is a canonical completion of all but one value. -/
private noncomputable def evenCompletionEquiv (m : ℕ) (positive : 0 < m) :
    (Fin (m + m - 1) → ZMod 2) ≃ {bits : TreeVertex m → ZMod 2 // (∑ v, bits v) = 0} := by
  letI : NeZero (m + m) := ⟨by omega⟩
  let e : TreeVertex m ≃ Fin (m + m) := finSumFinEquiv
  refine ⟨fun free => ⟨fun v => Cslib.ProbComp.completeShares (m + m) 0 free (e v), ?_⟩,
    fun bits => Cslib.ProbComp.initOfShares (m + m) (bits.val ∘ e.symm), ?_, ?_⟩
  · calc
      _ = ∑ i, Cslib.ProbComp.completeShares (m + m) 0 free i :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 0 := Cslib.ProbComp.sum_completeShares (m + m) _ _
  · intro free
    funext i
    simp [Cslib.ProbComp.initOfShares]
  · intro bits
    apply Subtype.ext
    funext v
    have parity : ∑ i : Fin (m + m), (bits.val ∘ e.symm) i = 0 :=
      (Fintype.sum_equiv e.symm _ bits.val (fun _ => rfl)).trans bits.property
    have eq := Cslib.ProbComp.completeShares_initOfShares (m + m) parity
    simpa using congrFun eq (e v)

theorem treeIncidence_range (m : ℕ) (bits : TreeVertex m → ZMod 2) :
    (∃ pads : TreeEdge m → ZMod 2, treeIncidence pads = bits) ↔ (∑ v, bits v) = 0 := by
  constructor
  · rintro ⟨pads, rfl⟩
    exact incidence_sum treeEdgeEnds pads
  · intro parity
    by_cases empty : m = 0
    · subst m
      refine ⟨fun _ => 0, funext ?_⟩
      intro v
      exact Sum.elim Fin.elim0 Fin.elim0 v
    · have positive : 0 < m := Nat.pos_of_ne_zero empty
      let edgeIndex : TreeEdge m ≃ Fin (m + m - 1) :=
        (treeEdgeIndex m).trans (finCongr (by unfold treeEdgeCount; omega))
      let e := (Equiv.arrowCongr edgeIndex (Equiv.refl (ZMod 2))).trans (evenCompletionEquiv m positive)
      let toEven (pads : TreeEdge m → ZMod 2) : {bits : TreeVertex m → ZMod 2 // (∑ v, bits v) = 0} :=
        ⟨treeIncidence pads, incidence_sum treeEdgeEnds pads⟩
      have injective : Function.Injective toEven := fun _ _ eq =>
        treeIncidence_injective m (congrArg Subtype.val eq)
      have onto := (e.symm.injective.comp injective).surjective_of_finite (Equiv.refl _)
      obtain ⟨pads, eq⟩ := onto (e.symm ⟨bits, parity⟩)
      exact ⟨pads, congrArg Subtype.val (e.symm.injective eq)⟩

end Obfuscation.Sharing

end
