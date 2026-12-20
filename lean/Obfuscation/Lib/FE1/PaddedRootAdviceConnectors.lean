module

public import Obfuscation.Lib.FE1.PaddedRootAdviceDimensions
import Obfuscation.Lib.TrackC.ConnectorIncidence
import Mathlib.Data.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
Outside Lean: mathlib's sorted-list permutation and finite ordinal laws,
and cslib-frontier's arithmetic, range, map, and filter composition machines.
Checks numerical enumeration of the connector-tree edges incident at each root template vertex.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1.PublicWorkNetwork

open ExpGarbling LocalVariables OpenPower Sharing Turing.MultiTapeTM ComputableInPolyTime

def rootTripleAt (shares ordinal : ℕ) : ℕ × ℕ × ℕ :=
  let x := rootOrdinalPair (shares * shares) ordinal
  (x.1, rootOrdinalPair shares x.2)

theorem computable_rootTripleAt {α : Type} {enc : α ↪ List Bool} {shares ordinal : α → ℕ}
    (hs : ComputableInPolyTime shares enc encUnary) (hi : ComputableInPolyTime ordinal enc encUnary) :
    ComputableInPolyTime (fun p => rootTripleAt (shares p) (ordinal p)) enc (encProd encUnary (encProd encUnary encUnary)) := by
  have outer := computable_rootOrdinalPair (unary_mul' hs hs) hi
  exact outer.fst'.prod (computable_rootOrdinalPair hs outer.snd')

theorem rootTripleAt_eq {h : ℕ} (triple : ShareTriple h) :
    rootTripleAt (h + 1) (tripleIndex h triple).val = (triple.1.val, triple.2.1.val, triple.2.2.val) := by
  change ((rootOrdinalPair ((h + 1) * (h + 1)) (finProdFinEquiv
      (triple.1, finProdFinEquiv triple.2)).val).1,
    rootOrdinalPair (h + 1) (rootOrdinalPair ((h + 1) * (h + 1)) (finProdFinEquiv
      (triple.1, finProdFinEquiv triple.2)).val).2) = _
  rw [rootOrdinalPair_prod, rootOrdinalPair_prod]

def rawRootMentions (h share ordinal : ℕ) : Bool :=
  let r := rootTripleAt (h + 1) ordinal
  r.1 == share || r.2.1 == share || r.2.2 == share

theorem computable_rawRootMentions :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rawRootMentions p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) encBool := by
  let left := fst (encProd encUnary encUnary) encUnary
  have right := snd (encProd encUnary encUnary) encUnary
  have shares := unary_add' left.fst' (const 1)
  have triple := computable_rootTripleAt shares right
  have first := unary_beq triple.fst' left.snd'
  have second := unary_beq triple.snd'.fst' left.snd'
  have third := unary_beq triple.snd'.snd' left.snd'
  exact bool_or.comp ((bool_or.comp (first.prod second)).prod third)

def rawRootMentioningTriples (h share : ℕ) : List ℕ :=
  (List.range ((h + 1) ^ 3)).filter (rawRootMentions h share)

theorem computable_rawRootMentioningTriples :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawRootMentioningTriples p.1 p.2)
      (encProd encUnary encUnary) (encList encUnary) :=
  filterWith computable_rawRootMentions id' (range.comp ((unary_pow 3).comp (unary_add' (fst encUnary encUnary) (const 1))))

private theorem firstMention_injective {h : ℕ} (u : Fin (h + 1)) : Function.Injective (firstMentionTriple u) := by
  rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) ((⟨c, d⟩ | ⟨c, d⟩) | ⟨c, d⟩) equal <;>
    simp_all [firstMentionTriple, Fin.succAbove_ne, Fin.ne_succAbove, Fin.succAbove_right_injective.eq_iff]

private theorem firstMention_exists {h : ℕ} (u : Fin (h + 1)) (v : ShareTriple h) :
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

theorem rawRootMentions_eq {h : ℕ} (u : Fin (h + 1)) (trip : ShareTriple h) :
    rawRootMentions h u.val (tripleIndex h trip).val = mentions u trip := by
  unfold rawRootMentions mentions
  rw [rootTripleAt_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Fin.val_inj, Bool.or_eq_true]

theorem rawRootMentioningTriples_eq {h : ℕ} (u : Fin (h + 1)) :
    rawRootMentioningTriples h u.val = (mentioningTriples u).map (fun r => (tripleIndex h r).val) := by
  let ordinal (r : ShareTriple h) := (tripleIndex h r).val
  let order (a b : ShareTriple h) := ordinal a ≤ ordinal b
  let total : Std.Total order := ⟨fun a b => le_total (ordinal a) (ordinal b)⟩
  let trans : IsTrans (ShareTriple h) order := ⟨fun _ _ _ hab hbc => Nat.le_trans hab hbc⟩
  have targetSorted : ((mentioningTriples u).map ordinal).SortedLE := by
    rw [List.sortedLE_iff_pairwise, List.pairwise_map]
    exact @List.pairwise_insertionSort _ order _ total trans _
  have nativeNodup : (mentioningTriples u).Nodup := by
    unfold mentioningTriples
    exact (List.perm_insertionSort _ _).nodup_iff.mpr
      (List.nodup_ofFn.mpr ((firstMention_injective u).comp (firstMentionIndex h).symm.injective))
  have targetNodup := nativeNodup.map (Fin.val_injective.comp (tripleIndex h).injective)
  have sourceSorted : (rawRootMentioningTriples h u.val).SortedLT :=
    List.sortedLT_iff_pairwise.mpr
      ((List.sortedLT_iff_pairwise.mp (List.sortedLT_range ((h + 1) ^ 3))).filter _)
  apply List.Perm.eq_of_sortedLE sourceSorted.sortedLE targetSorted
  apply (List.perm_ext_iff_of_nodup sourceSorted.nodup targetNodup).mpr
  intro r
  simp only [rawRootMentioningTriples, List.mem_filter, List.mem_range, List.mem_map]
  constructor
  · intro hr
    let triple := (tripleIndex h).symm ⟨r, hr.1⟩
    have val : (tripleIndex h triple).val = r := congrArg Fin.val ((tripleIndex h).apply_symm_apply ⟨r, hr.1⟩)
    have hMention : mentions u triple = true := by rw [← rawRootMentions_eq, val]; exact hr.2
    obtain ⟨choice, eq⟩ := (firstMention_exists u triple).mpr hMention
    refine ⟨triple, ?_, val⟩
    unfold mentioningTriples
    rw [List.mem_insertionSort, List.mem_ofFn]
    exact ⟨firstMentionIndex h choice, by simpa using eq⟩
  · rintro ⟨triple, hm, rfl⟩
    refine ⟨(tripleIndex h triple).isLt, ?_⟩
    unfold mentioningTriples at hm
    rw [List.mem_insertionSort, List.mem_ofFn] at hm
    obtain ⟨choice, eq⟩ := hm
    change rawRootMentions h u.val (tripleIndex h triple).val = true
    rw [rawRootMentions_eq]
    exact (firstMention_exists u triple).mp ⟨(firstMentionIndex h).symm choice, eq⟩

def rawRootConnectorTerm (h share ordinal : ℕ) : ℕ :=
  let index := rootOrdinalPair (mentioningCount h) ordinal
  index.1 * (h + 1) ^ 3 + (rawRootMentioningTriples h share).getD index.2 0

theorem computable_rawRootConnectorTerm :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rawRootConnectorTerm p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encUnary) encUnary := by
  have left := fst (encProd encUnary encUnary) encUnary
  have right := snd (encProd encUnary encUnary) encUnary
  have triples := (unary_pow 3).comp (unary_add' left.fst' (const 1))
  have count := unary_sub' triples ((unary_pow 3).comp left.fst')
  have pair := computable_rootOrdinalPair count right
  have list := computable_rawRootMentioningTriples.comp left
  exact unary_add' (unary_mul' pair.fst' triples) (listGetDWithInput list pair.snd' 0)

theorem rawRootConnectorTerm_eq {n h j : ℕ} (u : Fin (h + 1)) (leaf : Fin (connectorLeafCount n h j)) :
    rawRootConnectorTerm h u.val leaf.val = (termIndex n h j (connectorTerm u leaf)).val := by
  let pair := (finProdFinEquiv (m := innerCount n j) (n := mentioningCount h)).symm leaf
  have decoding : rootOrdinalPair (mentioningCount h) leaf.val = (pair.1.val, pair.2.val) := by
    have eq : finProdFinEquiv pair = leaf := (finProdFinEquiv (m := innerCount n j)
      (n := mentioningCount h)).apply_symm_apply leaf
    exact eq ▸ rootOrdinalPair_prod pair
  unfold rawRootConnectorTerm
  simp only [decoding, rawRootMentioningTriples_eq]
  let rank := Fin.cast (mentioningTriples_length u).symm pair.2
  have get : ((mentioningTriples u).map (fun r => (tripleIndex h r).val)).getD pair.2.val 0 =
      (tripleIndex h ((mentioningTriples u).get rank)).val := by
    have fit : pair.2.val < (mentioningTriples u).length := rank.isLt
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem fit, rank]
  rw [get]
  change _ = (finProdFinEquiv (innerIndex n j ((innerIndex n j).symm pair.1),
    tripleIndex h ((mentioningTriples u).get rank))).val
  simp only [Equiv.apply_symm_apply, finProdFinEquiv_apply_val]
  ac_rfl

def rootAdviceTermCount (d : RootAdviceDimensions) : ℕ :=
  innerCount d.padding d.locals * d.shares ^ 3

def rootAdviceLeafCount (d : RootAdviceDimensions) : ℕ := connectorLeafCount d.padding d.shareIndex d.locals

def rootAdviceEdgeCount (d : RootAdviceDimensions) : ℕ := treeEdgeCount (rootAdviceLeafCount d)

def rawRootConnectorVertex (d : RootAdviceDimensions) (share leaf : ℕ) : ℕ :=
  rootAdviceTermCount d + share * rootAdviceLeafCount d + leaf

def rawRootConnectorEnds (d : RootAdviceDimensions) (share edge : ℕ) : ℕ × ℕ :=
  let leaves := rootAdviceLeafCount d
  if edge < leaves then (rawRootConnectorTerm d.shareIndex share edge, rawRootConnectorVertex d share edge)
  else
    let i := edge - leaves
    (rawRootConnectorVertex d share i, rawRootConnectorVertex d share (i + 1))

theorem computable_rootAdviceTermCount :
    ComputableInPolyTime rootAdviceTermCount rootAdviceDimensionsEncoding encUnary :=
  unary_mul' computable_rootAdviceInner ((unary_pow 3).comp computable_rootAdviceShares)

theorem computable_rootAdviceEdgeCount :
    ComputableInPolyTime rootAdviceEdgeCount rootAdviceDimensionsEncoding encUnary :=
  unary_add' computable_rootAdviceLeaves (unary_sub' computable_rootAdviceLeaves (const 1))

theorem computable_rawRootConnectorEnds :
    ComputableInPolyTime (fun p : RootAdviceDimensions × ℕ × ℕ => rawRootConnectorEnds p.1 p.2.1 p.2.2)
      (encProd rootAdviceDimensionsEncoding (encProd encUnary encUnary)) (encProd encUnary encUnary) := by
  let input := id' (encIn := encProd rootAdviceDimensionsEncoding (encProd encUnary encUnary))
  have dim := input.fst'
  have share := input.snd'.fst'
  have edge := input.snd'.snd'
  have leaves := computable_rootAdviceLeaves.comp dim
  have terms := computable_rootAdviceTermCount.comp dim
  have destination := unary_add' terms (unary_mul' share leaves)
  have src := computable_rawRootConnectorTerm.comp ((dim.snd'.snd'.snd'.fst'.prod share).prod edge)
  have i := unary_sub' edge leaves
  apply ((unary_lt' edge leaves).ite' (src.prod (unary_add' destination edge))
    ((unary_add' destination i).prod (unary_add' destination (unary_add' i (const 1))))).of_enc_eq
  intro p
  let L := rootAdviceLeafCount p.1
  change _ = (encProd encUnary encUnary) (if decide (p.2.2 < L) = true then _ else _)
  have hL : L = connectorLeafCount p.1.padding p.1.shareIndex p.1.locals := rfl
  by_cases h : p.2.2 < L <;> simp [rawRootConnectorEnds, rawRootConnectorVertex, ← show
    L = rootAdviceLeafCount p.1 from rfl, ← hL, h]

theorem rawRootConnectorEnds_eq {q ell W h S X : ℕ}
    (share : Fin (h + 1)) (edge : TreeEdge (connectorLeafCount (formulaPaddingIndex S) h (JLoc q ell W))) :
    rawRootConnectorEnds (q, ell, W, h, S, X, Routing.M q) share.val (treeEdgeIndex _ edge).val =
      ((scalarVertexOrdinal (formulaPaddingIndex S) h (JLoc q ell W) (connectorEdgeEnds share edge).1).val,
        (scalarVertexOrdinal (formulaPaddingIndex S) h (JLoc q ell W) (connectorEdgeEnds share edge).2).val) := by
  let n := formulaPaddingIndex S
  let j := JLoc q ell W
  let L := connectorLeafCount n h j
  let T := innerCount n j * (h + 1) ^ 3
  have term (a : TermVertex n h j) :
      (scalarVertexOrdinal n h j (.inl a)).val = (termIndex n h j a).val := by
    change (finSumFinEquiv (Sum.inl (termIndex n h j a) : Fin T ⊕ Fin ((h + 1) * L))).val = _
    rw [finSumFinEquiv_apply_left, Fin.val_castAdd]
  have connector (i : Fin L) : (scalarVertexOrdinal n h j (.inr (share, i))).val = T + share.val * L + i.val := by
    change (finSumFinEquiv (Sum.inr (finProdFinEquiv (share, i)) : Fin T ⊕ Fin ((h + 1) * L))).val = _
    rw [finSumFinEquiv_apply_right, Fin.val_natAdd, finProdFinEquiv_apply_val]
    change T + (i.val + L * share.val) = T + share.val * L + i.val
    ac_rfl
  cases edge with
  | inl i =>
    change (if i.val < L then (rawRootConnectorTerm h share.val i.val, T + share.val * L + i.val)
      else (T + share.val * L + (i.val - L), T + share.val * L + (i.val - L + 1))) =
      ((scalarVertexOrdinal n h j (.inl (connectorTerm share i))).val, (scalarVertexOrdinal n h j (.inr (share, i))).val)
    rw [ite_eq_left i.isLt, term, connector, rawRootConnectorTerm_eq]
  | inr i =>
    have hlt : ¬L + i.val < L := Nat.not_lt_of_ge (Nat.le_add_right ..)
    have hi : i.val < L - 1 := i.isLt
    change (if L + i.val < L then _ else (T + share.val * L + (L + i.val - L),
      T + share.val * L + (L + i.val - L + 1))) =
      ((scalarVertexOrdinal n h j (.inr (share, ⟨i.val, by omega⟩))).val,
        (scalarVertexOrdinal n h j (.inr (share, ⟨i.val + 1, by omega⟩))).val)
    simp only [hlt, ite_false, Nat.add_sub_cancel_left, connector]

def rawRootIncident (d : RootAdviceDimensions) (vertex share edge : ℕ) : Bool :=
  let ends := rawRootConnectorEnds d share edge
  ends.1 == vertex || ends.2 == vertex

theorem computable_rawRootIncident :
    ComputableInPolyTime (fun p : (RootAdviceDimensions × ℕ) × ℕ × ℕ =>
      rawRootIncident p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd rootAdviceDimensionsEncoding encUnary) (encProd encUnary encUnary)) encBool := by
  let p := id' (encIn := encProd (encProd rootAdviceDimensionsEncoding encUnary) (encProd encUnary encUnary))
  have ends := computable_rawRootConnectorEnds.comp (p.fst'.fst'.prod p.snd')
  exact bool_or.comp ((unary_beq ends.fst' p.fst'.snd').prod (unary_beq ends.snd' p.fst'.snd'))

theorem rawRootIncident_eq {q ell W h S X : ℕ}
    (v : ScalarVertex (formulaPaddingIndex S) h (JLoc q ell W)) (share : Fin (h + 1))
    (edge : TreeEdge (connectorLeafCount (formulaPaddingIndex S) h (JLoc q ell W))) :
    rawRootIncident (q, ell, W, h, S, X, Routing.M q)
      (scalarVertexOrdinal _ _ _ v).val share.val (treeEdgeIndex _ edge).val = true ↔
      edge ∈ incidentEdges share v := by
  simp only [rawRootIncident, rawRootConnectorEnds_eq,
    Bool.or_eq_true, beq_iff_eq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
  exact (mem_incidentEdges share v edge).symm

def rawRootIncidentPair (p : RootAdviceDimensions × ℕ) (ordinal : ℕ) : List (ℕ × ℕ) :=
  let pair := rootOrdinalPair (rootAdviceEdgeCount p.1) ordinal
  if rawRootIncident p.1 p.2 pair.1 pair.2 then [pair] else []

def rawRootIncidentEdges (d : RootAdviceDimensions) (vertex : ℕ) : List (ℕ × ℕ) :=
  (List.range (d.shares * rootAdviceEdgeCount d)).flatMap (rawRootIncidentPair (d, vertex))

theorem computable_rawRootIncidentEdges :
    ComputableInPolyTime (fun p : RootAdviceDimensions × ℕ => rawRootIncidentEdges p.1 p.2)
      (encProd rootAdviceDimensionsEncoding encUnary) (encList (encProd encUnary encUnary)) := by
  let p := id' (encIn := encProd (encProd rootAdviceDimensionsEncoding encUnary) encUnary)
  have edgeCount := computable_rootAdviceEdgeCount.comp p.fst'.fst'
  have pair := computable_rootOrdinalPair edgeCount p.snd'
  have incident := computable_rawRootIncident.comp (p.fst'.prod pair)
  have rangeCount := unary_mul' (computable_rootAdviceShares.comp p.fst'.fst') edgeCount
  have ranges := range.comp (rangeCount.comp ((id' (encIn :=
    encProd rootAdviceDimensionsEncoding encUnary)).prod (const 0)))
  exact flatMapWithInput (f := rawRootIncidentPair) ranges
    (incident.ite' (pair.cons' (const [])) (const []))

theorem rawRootIncidentEdges_mem {q ell W h S X : ℕ}
    (v : ScalarVertex (formulaPaddingIndex S) h (JLoc q ell W)) (share : Fin (h + 1))
    (edge : TreeEdge (connectorLeafCount (formulaPaddingIndex S) h (JLoc q ell W))) :
    (share.val, (treeEdgeIndex _ edge).val) ∈ rawRootIncidentEdges (q, ell, W, h, S, X, Routing.M q)
      (scalarVertexOrdinal _ _ _ v).val ↔ edge ∈ incidentEdges share v := by
  let E := treeEdgeIndex (connectorLeafCount (formulaPaddingIndex S) h (JLoc q ell W))
  rw [rawRootIncidentEdges, List.mem_flatMap]
  constructor
  · rintro ⟨ordinal, _, hit⟩
    let pair := rootOrdinalPair (treeEdgeCount (connectorLeafCount (formulaPaddingIndex S) h (JLoc q ell W))) ordinal
    change (share.val, (E edge).val) ∈ (if rawRootIncident _ _ pair.1 pair.2 then [pair] else []) at hit
    split at hit
    · rename_i yes
      have eq : pair = (share.val, (E edge).val) := (List.mem_singleton.mp hit).symm
      rw [eq] at yes
      exact (rawRootIncident_eq v share edge).1 yes
    · exact False.elim (List.not_mem_nil hit)
  · intro hit
    refine ⟨(finProdFinEquiv (share, E edge)).val, List.mem_range.mpr
      (finProdFinEquiv (share, E edge)).isLt, ?_⟩
    unfold rawRootIncidentPair
    rw [show rootOrdinalPair (rootAdviceEdgeCount (q, ell, W, h, S, X, Routing.M q))
      (finProdFinEquiv (share, E edge)).val = (share.val, (E edge).val) from rootOrdinalPair_prod _]
    have yes := (rawRootIncident_eq (q := q) (ell := ell) (W := W) (S := S) (X := X) v share edge).2 hit
    rw [ite_eq_left yes]
    exact List.mem_singleton_self _

theorem rawRootIncidentEdges_bounds {d : RootAdviceDimensions} {v a b : ℕ}
    (hit : (a, b) ∈ rawRootIncidentEdges d v) : a < d.shares ∧ b < rootAdviceEdgeCount d := by
  obtain ⟨ordinal, fit, h⟩ := List.mem_flatMap.mp hit
  have hn : 0 < rootAdviceEdgeCount d := by
    have pos := List.mem_range.mp fit
    by_contra! eq
    simp [Nat.eq_zero_of_le_zero eq] at pos
  unfold rawRootIncidentPair at h
  dsimp only [Prod.fst, Prod.snd] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr (List.mem_range.mp fit), Nat.mod_lt _ hn⟩
  · exact False.elim (List.not_mem_nil h)

end Obfuscation.FE1.PublicWorkNetwork

end
