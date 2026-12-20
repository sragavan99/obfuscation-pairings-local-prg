module

public import Obfuscation.Lib.Routing.Incidence
public import Mathlib.Data.List.NodupEquivFin

/-!
Outside Lean: Lean's `Ordering.then_eq_lt`, `Std.compare_eq_lt`,
`List.pairwise_flatMap`, `List.pairwise_lt_finRange`, and
`List.pairwise_iff_getElem` and `List.getElem_idxOf`.

Every candidate edge strictly increases the signed block key.
The endpoint traversal enumerates that key in lexicographic order.
-/

@[expose] public section

namespace Obfuscation.Routing

private theorem key_lt_iff {a b : ℕ × ℕ × ℤ} :
    compareBlockKeys a b = .lt ↔
      a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2) := by
  simp only [compareBlockKeys, Ordering.then_eq_lt, Std.compare_eq_lt, Std.compare_eq_eq_iff_eq]

private theorem key_eq_iff {a b : ℕ × ℕ × ℤ} : compareBlockKeys a b = .eq ↔ a = b := by
  simp only [compareBlockKeys, Ordering.then_eq_eq, Std.compare_eq_eq_iff_eq, Prod.ext_iff]

private theorem precedes_iff {q : ℕ} {u v : Position q} :
    precedes u v ↔ compareBlockKeys u.blockKey v.blockKey = .lt ∨
      u.blockKey = v.blockKey ∧
        (u.track.number.val < v.track.number.val ∨ u.track.number.val = v.track.number.val ∧
          u.site.val < v.site.val) := by
  simp only [precedes, comparePositions, Position.orderKey, Ordering.then_eq_lt, Std.compare_eq_lt,
    Std.compare_eq_eq_iff_eq, key_eq_iff]

private theorem precedes_of_key {q : ℕ} {u v : Position q}
    (h : compareBlockKeys u.blockKey v.blockKey = .lt) : precedes u v := precedes_iff.2 (Or.inl h)

theorem precedes_irreflexive {q : ℕ} (u : Position q) : ¬ precedes u u := by
  simp [precedes_iff, key_lt_iff]

theorem precedes_trans {q : ℕ} {u v w : Position q} (huv : precedes u v) (hvw : precedes v w) :
    precedes u w := by
  simp only [precedes_iff, key_lt_iff, Prod.ext_iff] at huv hvw ⊢
  omega

theorem precedes_total {q : ℕ} {u v : Position q} (h : u ≠ v) : precedes u v ∨ precedes v u := by
  have index : u.track.number.val ≠ v.track.number.val ∨ u.site.val ≠ v.site.val := by
    by_cases track : u.track.number.val = v.track.number.val
    · right
      intro site
      apply h
      apply Position.number_injective
      exact Fin.ext (by dsimp [Position.number]; rw [track, site])
    · exact Or.inl track
  simp only [precedes_iff, key_lt_iff, Prod.ext_iff]
  omega

theorem candidate_key_increase {q : ℕ} {u v : Position q} (h : Candidate u v) :
    compareBlockKeys u.blockKey v.blockKey = .lt := by
  obtain ⟨i, edge⟩ := (candidate_iff_edge ..).1 h
  rcases edge with ⟨h, y, a⟩ | ⟨h, y, a⟩ | ⟨r, y, a, p, low⟩ |
    ⟨r, h, y, e, a, f, p, low⟩ | ⟨r, h, y, e, a, f, p, low⟩
  · simp [key_lt_iff, Position.blockKey, blockHigh_zero]
  · simp [key_lt_iff, Position.blockKey, blockLow_zero]
  · exact key_lt_iff.2 (Or.inl (turn_block_lt r y low))
  · simp only [key_lt_iff, Position.blockKey]
    rw [blockHigh_pair r (f == 1) y (Nat.lt_succ_self _)]
    have le := (blockHigh_le_succ r.val (pairSite r (e == 1) y).val)
    rw [blockHigh_pair r (e == 1) y (Nat.lt_succ_self _)] at le
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq, Or.inr ⟨trivial, Int.ofNat_lt.2 (Nat.lt_succ_self _)⟩⟩
  · simp only [key_lt_iff, Position.blockKey]
    rw [blockLow_pair r (f == 1) y (Nat.lt_succ_self _)]
    have le := blockLow_succ_le r.val (pairSite r (e == 1) y).val
    rw [blockLow_pair r (e == 1) y (Nat.lt_succ_self _)] at le
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq, Or.inr ⟨trivial, neg_lt_neg (Int.ofNat_lt.2 (Nat.lt_succ_self _))⟩⟩

private theorem blockIndex_lt {q : ℕ} (r : Fin (bM q)) (y : Site q) {i : ℕ}
    (bound : i < 2 ^ r.val) : blockLow r.val y.val + i < siteCount q := by
  have hi := blockHigh_lt r.isLt.le y.isLt
  unfold blockHigh at hi
  change _ < 2 ^ bM q
  omega

private theorem mem_blockSites {q : ℕ} (r : Fin (bM q)) (y z : Site q) :
    z ∈ blockSites r y ↔ blockLow r.val z.val = blockLow r.val y.val := by
  constructor
  · intro mem
    obtain ⟨i, hi, eq⟩ := List.mem_map.1 mem
    have index := List.mem_range.1 hi
    have val := congrArg Fin.val eq
    change (blockLow r.val y.val + i) % siteCount q = z.val at val
    rw [Nat.mod_eq_of_lt (blockIndex_lt r y index)] at val
    rw [← val]
    exact blockLow_same index (blockLow_idempotent ..)
  · intro eq
    have lo := blockLow_le r.val z.val
    have hi := blockHigh_ge r.val z.val
    rw [eq] at lo
    unfold blockHigh at hi
    rw [eq] at hi
    let i := z.val - blockLow r.val y.val
    have index : i < 2 ^ r.val := by have := Nat.two_pow_pos r.val; dsimp [i]; omega
    refine List.mem_map.2 ⟨i, List.mem_range.2 index, Fin.ext ?_⟩
    change (blockLow r.val y.val + i) % siteCount q = z.val
    rw [Nat.mod_eq_of_lt (blockIndex_lt r y index), Nat.add_sub_of_le lo]

private theorem blockSites_pairwise {q : ℕ} (r : Fin (bM q)) (y : Site q) :
    (blockSites r y).Pairwise (fun x z => x.val < z.val) := by
  unfold blockSites
  apply List.pairwise_map.2
  refine (List.pairwise_lt_range).imp_of_mem ?_
  intro a b ma mb lt
  change (blockLow r.val y.val + a) % siteCount q < (blockLow r.val y.val + b) % siteCount q
  rw [Nat.mod_eq_of_lt (blockIndex_lt r y (List.mem_range.1 ma)),
    Nat.mod_eq_of_lt (blockIndex_lt r y (List.mem_range.1 mb))]
  omega

private def blockEndpoint (outgoing : Bool) (r y : ℕ) : ℕ :=
  if outgoing then blockHigh r y else blockLow r y

private def endpointTrack {q : ℕ} (outgoing : Bool) (r : Fin (bM q)) (a : Port) : Track q :=
  if outgoing then .outgoing r a else .incoming r a

private def endpointSubkey (outgoing : Bool) (r : ℕ) : ℕ × ℤ :=
  if outgoing then (2, r) else (0, -(r : ℤ))

private def endpointBlock {q : ℕ} (outgoing : Bool) (y : Site q) (r : Fin (bM q)) :
    List (Position q) :=
  if blockEndpoint outgoing r.val y.val = y.val then
    let sites := blockSites r y
    sites.map (Position.mk (endpointTrack outgoing r 0)) ++
      sites.map (Position.mk (endpointTrack outgoing r 1))
  else []

private def endpointSide {q : ℕ} (outgoing : Bool) (y : Site q) : List (Position q) :=
  let levels := List.finRange (bM q)
  (if outgoing then levels else levels.reverse).flatMap (endpointBlock outgoing y)

private def atEndpoint {q : ℕ} (y : Site q) : List (Position q) :=
  endpointSide false y ++ [⟨.computation, y⟩] ++ endpointSide true y

private theorem endpoint_key {q : ℕ} {v : Position q} {outgoing : Bool}
    {r : Fin (bM q)} {a : Port} (track : v.track = endpointTrack outgoing r a) :
    v.blockKey = (blockEndpoint outgoing r.val v.site.val, endpointSubkey outgoing r.val) := by
  cases v
  cases outgoing <;> simpa [endpointTrack, Position.blockKey, blockEndpoint, endpointSubkey] using
    congrArg (fun t => (Position.mk t _).blockKey) track

private theorem blockEndpoint_eq_iff (outgoing : Bool) (r y z : ℕ) :
    blockEndpoint outgoing r y = blockEndpoint outgoing r z ↔ blockLow r y = blockLow r z := by
  cases outgoing <;> simp [blockEndpoint, blockHigh_eq_iff]

private theorem blockEndpoint_idempotent (outgoing : Bool) (r y : ℕ) :
    blockEndpoint outgoing r (blockEndpoint outgoing r y) = blockEndpoint outgoing r y := by
  cases outgoing
  · exact blockLow_idempotent ..
  · exact blockHigh_idempotent ..

private theorem mem_endpointBlock {q : ℕ} (outgoing : Bool) (y : Site q) (r : Fin (bM q))
    (v : Position q) :
    v ∈ endpointBlock outgoing y r ↔
      (∃ a, v.track = endpointTrack outgoing r a) ∧ blockEndpoint outgoing r.val v.site.val = y.val := by
  unfold endpointBlock
  by_cases guard : blockEndpoint outgoing r.val y.val = y.val
  · rw [ite_eq_left guard]
    constructor
    · rw [List.mem_append]
      intro h
      rcases h with h | h
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
        exact ⟨⟨0, rfl⟩, ((blockEndpoint_eq_iff ..).2 ((mem_blockSites ..).1 hz)).trans guard⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
        exact ⟨⟨1, rfl⟩, ((blockEndpoint_eq_iff ..).2 ((mem_blockSites ..).1 hz)).trans guard⟩
    · rintro ⟨⟨a, ha⟩, endpoint⟩
      have site : v.site ∈ blockSites r y :=
        (mem_blockSites ..).2 ((blockEndpoint_eq_iff ..).1 (endpoint.trans guard.symm))
      have eq : ⟨endpointTrack outgoing r a, v.site⟩ = v := by
        cases v
        cases ha
        rfl
      rcases port_cases a with rfl | rfl
      · exact List.mem_append_left _ (List.mem_map.2 ⟨_, site, eq⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, site, eq⟩)
  · rw [ite_eq_right guard]
    constructor
    · simp
    · rintro ⟨_, eq⟩
      exact False.elim (guard (by rw [← eq, blockEndpoint_idempotent]))

private theorem endpointBlock_key {q : ℕ} {outgoing : Bool} {y : Site q} {r : Fin (bM q)}
    {v : Position q} (mem : v ∈ endpointBlock outgoing y r) :
    v.blockKey = (y.val, endpointSubkey outgoing r.val) := by
  obtain ⟨⟨a, track⟩, endpoint⟩ := (mem_endpointBlock ..).1 mem
  rw [endpoint_key track, endpoint]

private theorem endpointBlock_pairwise {q : ℕ} (outgoing : Bool) (y : Site q)
    (r : Fin (bM q)) : (endpointBlock outgoing y r).Pairwise precedes := by
  by_cases guard : blockEndpoint outgoing r.val y.val = y.val
  · unfold endpointBlock
    rw [ite_eq_left guard]
    have keyOnPort (p : Port) (x : Site q) (hx : x ∈ blockSites r y) :
        (⟨endpointTrack outgoing r p, x⟩ : Position q).blockKey = (y.val, endpointSubkey outgoing r.val) := by
      rw [endpoint_key rfl]
      exact congrArg (fun v => (v, endpointSubkey outgoing r.val))
        (((blockEndpoint_eq_iff ..).2 ((mem_blockSites ..).1 hx)).trans guard)
    have samePort (p : Port) : ((blockSites r y).map
        (Position.mk (endpointTrack outgoing r p))).Pairwise precedes := by
      apply List.pairwise_map.2
      refine (blockSites_pairwise r y).imp_of_mem ?_
      intro x z hx hz lt
      exact precedes_iff.2 (Or.inr ⟨(keyOnPort p x hx).trans (keyOnPort p z hz).symm,
        Or.inr ⟨rfl, lt⟩⟩)
    refine List.pairwise_append.2 ⟨samePort 0, samePort 1, ?_⟩
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
    refine precedes_iff.2 (Or.inr ⟨(keyOnPort 0 x hx).trans (keyOnPort 1 z hz).symm, Or.inl ?_⟩)
    cases outgoing <;> simp [endpointTrack, Track.number]
  · simp [endpointBlock, guard]

private theorem endpointSide_pairwise {q : ℕ} (outgoing : Bool) (y : Site q) :
    (endpointSide outgoing y).Pairwise precedes := by
  apply List.pairwise_flatMap.2
  refine ⟨fun r _ => endpointBlock_pairwise outgoing y r, ?_⟩
  have levels : (if outgoing then List.finRange (bM q) else (List.finRange (bM q)).reverse).Pairwise
      (fun (r s : Fin (bM q)) => if outgoing then r < s else s < r) := by
    cases outgoing
    · exact List.pairwise_reverse.2 (List.pairwise_lt_finRange _)
    · exact List.pairwise_lt_finRange _
  refine levels.imp ?_
  intro r s lt u hu v hv
  apply precedes_of_key
  rw [endpointBlock_key hu, endpointBlock_key hv, key_lt_iff]
  cases outgoing
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, neg_lt_neg (Int.ofNat_lt.2 lt)⟩⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Int.ofNat_lt.2 lt⟩⟩

private theorem endpointSide_key {q : ℕ} {outgoing : Bool} {y : Site q}
    {v : Position q} (mem : v ∈ endpointSide outgoing y) :
    ∃ r : Fin (bM q), v.blockKey = (y.val, endpointSubkey outgoing r.val) := by
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.1 mem
  exact ⟨r, endpointBlock_key hr⟩

private theorem endpointSide_enumerates {q : ℕ} (outgoing : Bool) (r : Fin (bM q)) (a : Port)
    (y : Site q) (bound : blockEndpoint outgoing r.val y.val < siteCount q) :
    ⟨endpointTrack outgoing r a, y⟩ ∈ endpointSide outgoing ⟨blockEndpoint outgoing r.val y.val, bound⟩ := by
  refine List.mem_flatMap.2 ⟨r, ?_, (mem_endpointBlock ..).2 ⟨⟨a, rfl⟩, rfl⟩⟩
  cases outgoing
  · exact List.mem_reverse.2 (List.mem_finRange r)
  · exact List.mem_finRange r

private theorem atEndpoint_key {q : ℕ} {y : Site q} {v : Position q} (mem : v ∈ atEndpoint y) :
    v.blockKey.1 = y.val := by
  simp only [atEndpoint, List.mem_append, List.mem_singleton] at mem
  rcases mem with (left | rfl) | right
  · obtain ⟨_, eq⟩ := endpointSide_key left
    exact congrArg Prod.fst eq
  · rfl
  · obtain ⟨_, eq⟩ := endpointSide_key right
    exact congrArg Prod.fst eq

private theorem atEndpoint_pairwise {q : ℕ} (y : Site q) : (atEndpoint y).Pairwise precedes := by
  unfold atEndpoint
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨endpointSide_pairwise false y, List.pairwise_singleton .., ?_⟩,
    endpointSide_pairwise true y, ?_⟩
  · intro u hu v hv
    obtain ⟨r, eq⟩ := endpointSide_key hu
    obtain rfl := List.mem_singleton.1 hv
    apply precedes_of_key
    rw [eq]
    simp [key_lt_iff, endpointSubkey, Position.blockKey]
  · intro u hu v hv
    obtain ⟨r, hv⟩ := endpointSide_key hv
    apply precedes_of_key
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨s, hu⟩ := endpointSide_key hu
      rw [hv, hu]
      simp [key_lt_iff, endpointSubkey]
    · obtain rfl := List.mem_singleton.1 hu
      rw [hv]
      simp [key_lt_iff, endpointSubkey, Position.blockKey]

theorem orderedPositions_pairwise (q : ℕ) : (orderedPositions q).Pairwise precedes := by
  change ((List.finRange (siteCount q)).flatMap atEndpoint).Pairwise precedes
  refine List.pairwise_flatMap.2 ⟨fun y _ => atEndpoint_pairwise y, ?_⟩
  refine (List.pairwise_lt_finRange _).imp ?_
  intro x y lt u hu v hv
  apply precedes_of_key
  exact key_lt_iff.2 (Or.inl (by rwa [atEndpoint_key hu, atEndpoint_key hv]))

theorem mem_orderedPositions {q : ℕ} (v : Position q) : v ∈ orderedPositions q := by
  change v ∈ (List.finRange (siteCount q)).flatMap atEndpoint
  rcases v with ⟨track, y⟩
  cases track with
  | computation =>
    exact List.mem_flatMap.2 ⟨y, List.mem_finRange y, by simp [atEndpoint]⟩
  | incoming r a =>
    have bound : blockEndpoint false r.val y.val < siteCount q :=
      lt_of_le_of_lt (blockLow_le ..) y.isLt
    exact List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_left _ (endpointSide_enumerates false r a y bound))⟩
  | outgoing r a =>
    have bound : blockEndpoint true r.val y.val < siteCount q := blockHigh_lt r.isLt.le y.isLt
    exact List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_append_right _
      (endpointSide_enumerates true r a y bound)⟩

theorem orderedCandidateGraph (q : ℕ) : OrderedCandidateGraph q := by
  have sorted := orderedPositions_pairwise q
  have unique : (orderedPositions q).Nodup := by
    refine sorted.imp ?_
    intro u v h eq
    subst v
    exact precedes_irreflexive u h
  refine ⟨mem_orderedPositions, unique, ?_⟩
  intro v edge mem
  have h := (predecessors_iff_edge _ _ _).1 (show ⟨edge.position, edge.useIndex⟩ ∈ predecessors v from mem)
  have uv := precedes_of_key (candidate_key_increase ((candidate_iff_edge ..).2 ⟨_, h⟩))
  have ui := List.idxOf_lt_length_of_mem (mem_orderedPositions edge.position)
  have vi := List.idxOf_lt_length_of_mem (mem_orderedPositions v)
  by_contra notBefore
  have differs : (orderedPositions q).idxOf v ≠ (orderedPositions q).idxOf edge.position := by
    intro indices
    rw [← List.getElem_idxOf ui, ← List.getElem_idxOf vi] at uv
    exact precedes_irreflexive _ (by simpa only [indices] using uv)
  have after : (orderedPositions q).idxOf v < (orderedPositions q).idxOf edge.position := by omega
  have reverse := List.pairwise_iff_getElem.1 sorted _ _ vi ui after
  rw [List.getElem_idxOf vi, List.getElem_idxOf ui] at reverse
  exact precedes_irreflexive _ (precedes_trans uv reverse)

end Obfuscation.Routing

end
