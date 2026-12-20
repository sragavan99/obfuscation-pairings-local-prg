module

public import Obfuscation.Lib.Routing.Shape

/-!
Outside Lean: Lean's `List.mem_filterMap`, `List.eraseDups_cons` and
`List.mem_eraseDups`, `Mathlib.Data.List.Nodup` (`List.Nodup.filterMap`), and
`Mathlib.Algebra.BigOperators.Group.Finset.Basic` (`Finset.sum_add_distrib`).

The routing tracks that can feed at offset zero and at a single flip.
The counting proof adds the own-address reads by enumerating the two
disjoint classes of pairs.
-/

@[expose] public section

namespace Obfuscation.Routing

open scoped BigOperators

private def hasIdentity {q : ℕ} : Track q → Prop
  | .outgoing r _ => r.val + 1 < bM q
  | _ => True

private def identityPair {q : ℕ} (t : Track q) : Option (Track q × Offset q) :=
  match t with
  | .outgoing r _ => if r.val + 1 < bM q then some (t, none) else none
  | _ => some (t, none)

private def flipPairs {q : ℕ} (r : Fin (bM q)) : List (Track q × Offset q) :=
  let out := [(Track.outgoing r 0, some r), (Track.outgoing r 1, some r)]
  if h : r.val + 1 < bM q then
    out ++ [(Track.incoming ⟨r.val + 1, h⟩ 0, some r), (Track.incoming ⟨r.val + 1, h⟩ 1, some r)]
  else out

private def identities (q : ℕ) : List (Track q × Offset q) :=
  (tracks q).filterMap identityPair

private def flips (q : ℕ) : List (Track q × Offset q) :=
  (List.finRange (bM q)).flatMap flipPairs

private theorem used_eq (q : ℕ) : usedTrackOffsets q = identities q ++ flips q := rfl

private theorem identityPair_eq {q : ℕ} (a t : Track q) (offset : Offset q) :
    identityPair a = some (t, offset) ↔ a = t ∧ offset = none ∧ hasIdentity a := by
  cases a
  · simp [identityPair, hasIdentity, eq_comm]
  · unfold identityPair hasIdentity
    split <;> simp [*, eq_comm]
  · simp [identityPair, hasIdentity, eq_comm]

private theorem mem_identities {q : ℕ} (t : Track q) (offset : Offset q) :
    (t, offset) ∈ identities q ↔ offset = none ∧ hasIdentity t := by
  simp only [identities, List.mem_filterMap, mem_tracks, true_and, identityPair_eq]
  constructor
  · rintro ⟨a, eq, off, cond⟩
    exact ⟨off, eq ▸ cond⟩
  · rintro ⟨off, cond⟩
    exact ⟨t, rfl, off, cond⟩

private theorem mem_flipPairs {q : ℕ} (r : Fin (bM q)) (t : Track q) (offset : Offset q) :
    (t, offset) ∈ flipPairs r ↔ offset = some r ∧
      ((∃ p : Port, t = .outgoing r p) ∨
        ∃ (h : r.val + 1 < bM q) (p : Port), t = .incoming ⟨r.val + 1, h⟩ p) := by
  unfold flipPairs
  by_cases h : r.val + 1 < bM q
  · rw [dite_eq_left h]
    constructor
    · simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append,
        Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, Or.inl ⟨0, rfl⟩⟩
      · exact ⟨rfl, Or.inl ⟨1, rfl⟩⟩
      · exact ⟨rfl, Or.inr ⟨h, 0, rfl⟩⟩
      · exact ⟨rfl, Or.inr ⟨h, 1, rfl⟩⟩
    · rintro ⟨rfl, ⟨p, rfl⟩ | ⟨_, p, rfl⟩⟩ <;> rcases port_cases p with rfl | rfl <;> simp
  · rw [dite_eq_right h]
    constructor
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, Or.inl ⟨0, rfl⟩⟩
      · exact ⟨rfl, Or.inl ⟨1, rfl⟩⟩
    · rintro ⟨rfl, ⟨p, rfl⟩ | ⟨bad, _, _⟩⟩
      · rcases port_cases p with rfl | rfl <;> simp
      · exact (h bad).elim

private theorem mem_used_identity {q : ℕ} (t : Track q) :
    (t, none) ∈ usedTrackOffsets q ↔ hasIdentity t := by
  simp [used_eq, mem_identities, flips, List.mem_flatMap, mem_flipPairs]

private theorem mem_used_flip {q : ℕ} (t : Track q) (r : Fin (bM q)) :
    (t, some r) ∈ usedTrackOffsets q ↔
      (∃ p : Port, t = .outgoing r p) ∨ ∃ (h : r.val + 1 < bM q) (p : Port),
        t = .incoming ⟨r.val + 1, h⟩ p := by
  simp [used_eq, mem_identities, flips, List.mem_flatMap, mem_flipPairs, List.mem_finRange]

private theorem used_of_edge {q : ℕ} {u v : Position q} {i : Fin 6}
    (edge : W6Edge q u v i) (offset : Offset q) (atOffset : applyOffset offset v.site = u.site) :
    (u.track, offset) ∈ usedTrackOffsets q := by
  have specified (o : Offset q) (hit : applyOffset o v.site = u.site) :
      offset = o := applyOffset_injective_at v.site (atOffset.trans hit.symm)
  rcases edge with ⟨h, y, a⟩ | ⟨h, y, a⟩ | ⟨r, y, a, p, low⟩ |
    ⟨r, h, y, e, a, f, p, low⟩ | ⟨r, h, y, e, a, f, p, low⟩
  · rw [specified none rfl, mem_used_identity]
    trivial
  · rw [specified none rfl, mem_used_identity]
    trivial
  · rw [specified (some r) (flipSite_involutive ..), mem_used_flip]
    exact Or.inl ⟨a, rfl⟩
  · have pair := pairSite_eq_or_flip r (e == 1) (pairSite r (f == 1) y)
    rw [pairSite_pairSite] at pair
    rcases pair with same | flip
    · rw [specified none same.symm, mem_used_identity]
      exact h
    · rw [specified (some r) flip.symm, mem_used_flip]
      exact Or.inl ⟨a, rfl⟩
  · have pair := pairSite_eq_or_flip r (f == 1) (pairSite r (e == 1) y)
    rw [pairSite_pairSite] at pair
    rcases pair with same | flip
    · rw [specified none same.symm, mem_used_identity]
      trivial
    · rw [specified (some r) flip.symm, mem_used_flip]
      exact Or.inr ⟨h, p, rfl⟩

private theorem edge_of_used {q : ℕ} (hq : 0 < q) (t : Track q) (offset : Offset q)
    (mem : (t, offset) ∈ usedTrackOffsets q) :
    ∃ u v : Position q, Candidate u v ∧ u.track = t ∧ applyOffset offset v.site = u.site := by
  let zero : Site q := ⟨0, Nat.two_pow_pos _⟩
  have low (r : Fin (bM q)) : zero.val.testBit r.val = false := Nat.zero_testBit _
  have hb : 0 < bM q := by change 0 < 2 * q; omega
  suffices ∃ u v : Position q, (∃ i, W6Edge q u v i) ∧ u.track = t ∧ applyOffset offset v.site = u.site by
    obtain ⟨u, v, edge, track, movement⟩ := this
    exact ⟨u, v, (candidate_iff_edge ..).2 edge, track, movement⟩
  cases offset with
  | none =>
    rw [mem_used_identity] at mem
    cases t with
    | computation => exact ⟨_, _, ⟨_, .computeToPort hb zero 0⟩, rfl, rfl⟩
    | outgoing r a => exact ⟨_, _, ⟨_, .ascent r mem zero 0 a 0 0 (low r)⟩, rfl, rfl⟩
    | incoming r a =>
      by_cases first : r.val = 0
      · have rEq : r = ⟨0, hb⟩ := Fin.ext first
        subst r
        exact ⟨_, _, ⟨_, .portToCompute hb zero a⟩, rfl, rfl⟩
      · let prev : Fin (bM q) := ⟨r.val - 1, by have := r.isLt; omega⟩
        have h : prev.val + 1 < bM q := by have := r.isLt; dsimp [prev]; omega
        have same : (⟨prev.val + 1, h⟩ : Fin (bM q)) = r := Fin.ext (by dsimp [prev]; omega)
        exact ⟨_, _, ⟨_, .descent prev h zero 0 0 0 a (low prev)⟩, by rw [same], rfl⟩
  | some r =>
    rw [mem_used_flip] at mem
    rcases mem with ⟨p, rfl⟩ | ⟨h, p, rfl⟩
    · exact ⟨_, _, ⟨_, .turn r zero p 0 (low r)⟩, rfl, flipSite_involutive r zero⟩
    · refine ⟨_, _, ⟨_, .descent r h zero 1 0 0 p (low r)⟩, rfl, ?_⟩
      change flipSite r (pairSite r (1 == (1 : Port)) zero) = pairSite r (0 == (1 : Port)) zero
      change flipSite r (pairSite r true zero) = pairSite r false zero
      simp [pairSite, low r, flipSite_involutive]

theorem usedTrackOffsets_exact {q : ℕ} (hq : 0 < q) (t : Track q) (offset : Offset q) :
    (t, offset) ∈ usedTrackOffsets q ↔
      ∃ u v : Position q, Candidate u v ∧ u.track = t ∧ applyOffset offset v.site = u.site := by
  refine ⟨edge_of_used hq t offset, ?_⟩
  rintro ⟨u, v, edge, rfl, movement⟩
  obtain ⟨_, rule⟩ := (candidate_iff_edge ..).1 edge
  exact used_of_edge rule offset movement

private theorem identities_nodup (q : ℕ) : (identities q).Nodup := by
  apply (tracks_nodup q).filterMap
  intro a t b ha ht
  rcases b with ⟨track, offset⟩
  have ha' := (identityPair_eq ..).1 (Option.mem_def.1 ha)
  have ht' := (identityPair_eq ..).1 (Option.mem_def.1 ht)
  exact ha'.1.trans ht'.1.symm

private theorem flips_nodup (q : ℕ) : (flips q).Nodup := by
  have ports : (0 : Port) ≠ 1 := by decide
  apply List.nodup_flatMap.2
  refine ⟨?_, ?_⟩
  · intro r _
    simp only [flipPairs]
    split <;> simp [ports]
  · apply (List.nodup_finRange _).imp
    intro r s distinct
    apply List.disjoint_left.2
    rintro ⟨track, offset⟩ hr hs
    have eo := (mem_flipPairs ..).1 hr
    have en := (mem_flipPairs ..).1 hs
    exact distinct (Option.some.inj (eo.1.symm.trans en.1))

theorem usedTrackOffsets_nodup (q : ℕ) : (usedTrackOffsets q).Nodup := by
  rw [used_eq]
  refine List.nodup_append.2 ⟨identities_nodup q, flips_nodup q, ?_⟩
  rintro ⟨t, o⟩ h _ edge rfl
  have eqNone := ((mem_identities ..).1 h).1
  obtain ⟨r, _, edge⟩ := List.mem_flatMap.1 edge
  have eqSome := ((mem_flipPairs ..).1 edge).1
  have bad := eqNone.symm.trans eqSome
  cases bad

private theorem identities_length {q : ℕ} (hq : 0 < q) : (identities q).length = 4 * bM q - 1 := by
  have hb : 0 < bM q := by change 0 < 2 * q; omega
  simp only [identities, tracks, List.filterMap_cons, identityPair, List.length_cons,
    List.filterMap_flatMap, List.length_flatMap, sum_finRange]
  have lengthAt (r : Fin (bM q)) :
      ([Track.outgoing r 0, Track.outgoing r 1, Track.incoming r 0, Track.incoming r 1].filterMap
        identityPair).length = (if r.val + 1 < bM q then 2 else 0) + 2 := by
    by_cases h : r.val + 1 < bM q <;> simp [identityPair, h]
  change (∑ r : Fin (bM q),
    ([Track.outgoing r 0, Track.outgoing r 1, Track.incoming r 0, Track.incoming r 1].filterMap
      identityPair).length) + 1 = _
  simp only [lengthAt, Finset.sum_add_distrib, sum_before_last hb, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  omega

private theorem flips_length {q : ℕ} (hq : 0 < q) : (flips q).length = 4 * bM q - 2 := by
  have hb : 0 < bM q := by change 0 < 2 * q; omega
  rw [flips, List.length_flatMap, sum_finRange]
  have lengthAt (r : Fin (bM q)) :
      (flipPairs r).length = (if r.val + 1 < bM q then 2 else 0) + 2 := by
    by_cases h : r.val + 1 < bM q <;> simp [flipPairs, h]
  simp only [lengthAt, Finset.sum_add_distrib, sum_before_last hb, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  omega

theorem usedTrackOffsets_length {q : ℕ} (hq : 0 < q) :
    (usedTrackOffsets q).length = 8 * bM q - 3 := by
  have hb : 0 < bM q := by change 0 < 2 * q; omega
  rw [used_eq, List.length_append, identities_length hq, flips_length hq]
  omega

private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  induction size : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons]
      refine List.nodup_cons.2 ⟨?_, ih _ ?_ _ rfl⟩
      · rw [List.mem_eraseDups, List.mem_filter]
        simp
      · rw [← size, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem ownTrackOffsets_length {q : ℕ} (hq : 0 < q) :
    ((usedTrackOffsets q ++ (tracks q).map (fun t => (t, none))).eraseDups).length = 8 * bM q - 1 := by
  let own : List (Track q × Offset q) := (tracks q).map fun t => (t, none)
  have unique : (own ++ flips q).Nodup := by
    refine List.nodup_append.2 ⟨(tracks_nodup q).map (fun _ _ eq => congrArg Prod.fst eq), flips_nodup q, ?_⟩
    rintro _ first ⟨t, offset⟩ second rfl
    obtain ⟨a, _, eq⟩ := List.mem_map.1 first
    obtain ⟨r, _, edge⟩ := List.mem_flatMap.1 second
    have flip := ((mem_flipPairs ..).1 edge).1
    have eqNone := congrArg Prod.snd eq
    have bad := eqNone.trans flip
    cases bad
  have same : (usedTrackOffsets q ++ own).eraseDups.Perm (own ++ flips q) := by
    apply (List.perm_ext_iff_of_nodup (eraseDups_nodup _) unique).2
    rintro ⟨t, offset⟩
    simp only [List.mem_eraseDups, used_eq, List.mem_append]
    constructor
    · rintro ((identity | flip) | ownMem)
      · have atZero := ((mem_identities ..).1 identity).1
        exact Or.inl (List.mem_map.2 ⟨t, mem_tracks t, by rw [atZero]⟩)
      · exact Or.inr flip
      · exact Or.inl ownMem
    · rintro (ownMem | flip)
      · exact Or.inr ownMem
      · exact Or.inl (Or.inr flip)
  have hb : 0 < bM q := by change 0 < 2 * q; omega
  change (usedTrackOffsets q ++ own).eraseDups.length = _
  rw [same.length_eq, List.length_append, flips_length hq]
  simp only [own, List.length_map, tracks_length, D]
  omega

end Obfuscation.Routing

end
