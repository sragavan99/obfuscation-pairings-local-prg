module

public import Obfuscation.Lib.Routing.Address
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
Outside Lean: `Mathlib.Data.List.Sort` (`List.mem_insertionSort`,
`List.perm_insertionSort`, `List.pairwise_insertionSort`),
`Mathlib.Data.List.Nodup` (`List.inj_on_of_nodup_map`),
`Mathlib.Logic.Equiv.Fin.Basic` (`finProdFinEquiv_apply_val`), and Lean's
`List.find?_eq_none`, `List.find?_some` and `List.mem_of_find?_eq_some`.

Both incident lists realize the same four edge rules and the same occurrence
indices. The bounded table enumeration preserves multiplicities under sorting.
-/

@[expose] public section

namespace Obfuscation.Routing

/-- Distinct routed positions have distinct array addresses. -/
theorem Position.number_injective {q : ℕ} : Function.Injective (@Position.number q) := by
  intro u v h
  have value (w : Position q) : (finProdFinEquiv (w.track.number, w.site)).val = w.number.val := by
    rw [finProdFinEquiv_apply_val]
    change w.site.val + siteCount q * w.track.number.val = w.track.number.val * siteCount q + w.site.val
    ac_rfl
  have code : finProdFinEquiv (u.track.number, u.site) = finProdFinEquiv (v.track.number, v.site) :=
    Fin.ext (by simpa only [value] using congrArg Fin.val h)
  have parts := finProdFinEquiv.injective code
  have track : u.track = v.track := by
    simpa only [Track.ofNumber_number] using congrArg (fun pair => Track.ofNumber pair.1) parts
  have site : u.site = v.site := congrArg Prod.snd parts
  cases u
  cases v
  congr

theorem port_cases (a : Port) : a = 0 ∨ a = 1 := by
  have ha := a.isLt
  change a.val < 2 at ha
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

@[simp] theorem port_eq_half (a : Port) : halfOfBit (a == 1) = a := by
  rcases port_cases a with rfl | rfl <;> rfl

@[simp] theorem half_eq_test (b : Bool) : (halfOfBit b == 1) = b := by
  cases b <;> rfl

theorem mem_twoPorts {α : Type} (f : Port → α) (z : α) :
    z ∈ twoPorts f ↔ ∃ p, z = f p := by
  constructor
  · simp only [twoPorts, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨a, rfl⟩
    rcases port_cases a with rfl | rfl <;> simp [twoPorts]

theorem mem_fourPorts {α : Type} (f : Port → Port → α) (z : α) :
    z ∈ fourPorts f ↔ ∃ e p, z = f e p := by
  unfold fourPorts
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, mem, hz⟩
    obtain ⟨e, rfl⟩ := (mem_twoPorts _ _).1 mem
    obtain ⟨p, hp⟩ := (mem_twoPorts _ _).1 hz
    exact ⟨e, p, hp⟩
  · rintro ⟨e, p, rfl⟩
    exact ⟨_, (mem_twoPorts _ _).2 ⟨e, rfl⟩, (mem_twoPorts _ _).2 ⟨p, rfl⟩⟩

theorem mem_incidentOrder {q : ℕ} (a : Incident q) (as : List (Incident q)) :
    a ∈ incidentOrder as ↔ a ∈ as := by
  exact List.mem_insertionSort _

private theorem mem_successorTable_of_edge {q : ℕ} {u v : Position q} {i : Fin 6}
    (edge : W6Edge q u v i) : ⟨v, i⟩ ∈ successorTable u := by
  rcases edge with ⟨h, y, a⟩ | ⟨h, y, a⟩ | ⟨r, y, a, p, low⟩ |
    ⟨r, h, y, e, a, f, p, low⟩ | ⟨r, h, y, e, a, f, p, low⟩
  · simp only [successorTable, dite_eq_left h, mem_twoPorts]
    exact ⟨a, rfl⟩
  · simp [successorTable]
  · simp only [successorTable, List.mem_append, low, Bool.false_eq_true, ite_false, mem_twoPorts]
    exact Or.inr ⟨p, rfl⟩
  · simp only [successorTable, List.mem_append, dite_eq_left h, mem_fourPorts]
    exact Or.inl ⟨f, p, by rw [pairSite_pairSite]⟩
  · simp only [successorTable, show 0 < r.val + 1 by omega, dite_eq_left, Nat.add_sub_cancel_right,
      mem_fourPorts]
    exact ⟨e, a, by rw [pairSite_pairSite]⟩

private theorem edge_of_mem_successorTable {q : ℕ} {u : Position q} {edge : Incident q}
    (mem : edge ∈ successorTable u) : W6Edge q u edge.position edge.useIndex := by
  rcases u with ⟨track, y⟩
  cases track with
  | computation =>
    by_cases h : 0 < bM q
    · simp only [successorTable, dite_eq_left h, mem_twoPorts] at mem
      obtain ⟨a, rfl⟩ := mem
      exact .computeToPort h y a
    · simp [successorTable, h] at mem
  | outgoing r a =>
    simp only [successorTable, List.mem_append] at mem
    rcases mem with ascent | turn
    · by_cases h : r.val + 1 < bM q
      · simp only [dite_eq_left h, mem_fourPorts] at ascent
        obtain ⟨f, p, rfl⟩ := ascent
        let z := pairSite r false y
        let e := halfOfBit (y.val.testBit r.val)
        have rule := W6Edge.ascent r h z e a f p (pairSite_bit r false y)
        rw [show (e == 1) = y.val.testBit r.val by exact half_eq_test _, pairSite_pairSite,
          pairSite_eq_self, pairSite_pairSite] at rule
        exact rule
      · simp [h] at ascent
    · cases low : y.val.testBit r.val
      · simp only [low, Bool.false_eq_true, ite_false, mem_twoPorts] at turn
        obtain ⟨p, rfl⟩ := turn
        exact .turn r y a p low
      · simp [low] at turn
  | incoming r a =>
    by_cases h : 0 < r.val
    · simp only [successorTable, dite_eq_left h, mem_fourPorts] at mem
      let level : Fin (bM q) := ⟨r.val - 1, by have := r.isLt; omega⟩
      change ∃ e p, edge = ⟨⟨.incoming level p, pairSite level (e == 1) y⟩, pairUse e p⟩ at mem
      obtain ⟨e, p, rfl⟩ := mem
      let z := pairSite level false y
      let f := halfOfBit (y.val.testBit level.val)
      have hn : level.val + 1 < bM q := by have := r.isLt; dsimp [level]; omega
      have eq : (⟨level.val + 1, hn⟩ : Fin (bM q)) = r := Fin.ext (by dsimp [level]; omega)
      have rule := W6Edge.descent level hn z e p f a (pairSite_bit level false y)
      rw [eq, show (f == 1) = y.val.testBit level.val by exact half_eq_test _,
        pairSite_pairSite, pairSite_eq_self, pairSite_pairSite] at rule
      exact rule
    · simp only [successorTable, dite_eq_right h, List.mem_singleton] at mem
      subst edge
      have hp : 0 < bM q :=  Nat.zero_lt_of_lt r.isLt
      have eq : (⟨0, hp⟩ : Fin (bM q)) = r := Fin.ext (by dsimp; omega)
      simpa only [eq] using W6Edge.portToCompute hp y a

theorem successors_iff_edge {q : ℕ} (u v : Position q) (i : Fin 6) :
    ⟨v, i⟩ ∈ successors u ↔ W6Edge q u v i := by
  rw [successors, mem_incidentOrder]
  exact ⟨edge_of_mem_successorTable, mem_successorTable_of_edge⟩

private theorem mem_predecessorTable_of_edge {q : ℕ} {u v : Position q} {i : Fin 6}
    (edge : W6Edge q u v i) : ⟨u, i⟩ ∈ predecessorTable v := by
  rcases edge with ⟨h, y, a⟩ | ⟨h, y, a⟩ | ⟨r, y, a, p, low⟩ |
    ⟨r, h, y, e, a, f, p, low⟩ | ⟨r, h, y, e, a, f, p, low⟩
  · simp [predecessorTable]
  · simp only [predecessorTable, dite_eq_left h, mem_twoPorts]
    exact ⟨a, rfl⟩
  · simp only [predecessorTable, List.mem_append, flipSite_bit, low, Bool.not_false, ite_true,
      mem_twoPorts]
    exact Or.inr ⟨a, by rw [flipSite_involutive]⟩
  · simp only [predecessorTable, show 0 < r.val + 1 by omega, dite_eq_left, Nat.add_sub_cancel_right,
      pairSite_bit, port_eq_half, mem_fourPorts]
    exact ⟨e, a, by rw [pairSite_pairSite]⟩
  · simp only [predecessorTable, List.mem_append, dite_eq_left h, pairSite_bit, port_eq_half, mem_fourPorts]
    exact Or.inl ⟨f, p, by rw [pairSite_pairSite]⟩

private theorem edge_of_mem_predecessorTable {q : ℕ} {v : Position q} {edge : Incident q}
    (mem : edge ∈ predecessorTable v) : W6Edge q edge.position v edge.useIndex := by
  rcases v with ⟨track, y⟩
  cases track with
  | computation =>
    by_cases h : 0 < bM q
    · simp only [predecessorTable, dite_eq_left h, mem_twoPorts] at mem
      obtain ⟨a, rfl⟩ := mem
      exact .portToCompute h y a
    · simp [predecessorTable, h] at mem
  | outgoing r a =>
    by_cases h : 0 < r.val
    · simp only [predecessorTable, dite_eq_left h, mem_fourPorts] at mem
      let level : Fin (bM q) := ⟨r.val - 1, by have := r.isLt; omega⟩
      let f := halfOfBit (y.val.testBit level.val)
      change ∃ e p, edge = ⟨⟨.outgoing level p, pairSite level (e == 1) y⟩, pairUse f a⟩ at mem
      obtain ⟨e, p, rfl⟩ := mem
      let z := pairSite level false y
      have hn : level.val + 1 < bM q := by have := r.isLt; dsimp [level]; omega
      have eq : (⟨level.val + 1, hn⟩ : Fin (bM q)) = r := Fin.ext (by dsimp [level]; omega)
      have rule := W6Edge.ascent level hn z e p f a (pairSite_bit level false y)
      rw [eq, pairSite_pairSite, show (f == 1) = y.val.testBit level.val by exact half_eq_test _,
        pairSite_pairSite, pairSite_eq_self] at rule
      exact rule
    · simp only [predecessorTable, dite_eq_right h, List.mem_singleton] at mem
      subst edge
      have hp : 0 < bM q := Nat.zero_lt_of_lt r.isLt
      have eq : (⟨0, hp⟩ : Fin (bM q)) = r := Fin.ext (by dsimp; omega)
      simpa only [eq] using W6Edge.computeToPort hp y a
  | incoming r a =>
    simp only [predecessorTable, List.mem_append] at mem
    rcases mem with descent | turn
    · by_cases h : r.val + 1 < bM q
      · simp only [dite_eq_left h, mem_fourPorts] at descent
        obtain ⟨f, p, rfl⟩ := descent
        let z := pairSite r false y
        let e := halfOfBit (y.val.testBit r.val)
        have rule := W6Edge.descent r h z e a f p (pairSite_bit r false y)
        rw [pairSite_pairSite, show (e == 1) = y.val.testBit r.val by exact half_eq_test _,
          pairSite_pairSite, pairSite_eq_self] at rule
        exact rule
      · simp [h] at descent
    · cases high : y.val.testBit r.val
      · simp [high] at turn
      · simp only [high, ite_true, mem_twoPorts] at turn
        obtain ⟨p, rfl⟩ := turn
        have rule := W6Edge.turn r (flipSite r y) p a (by simp [high])
        rw [flipSite_involutive] at rule
        exact rule

theorem predecessors_iff_edge {q : ℕ} (u v : Position q) (i : Fin 6) :
    ⟨u, i⟩ ∈ predecessors v ↔ W6Edge q u v i := by
  rw [predecessors, mem_incidentOrder]
  exact ⟨edge_of_mem_predecessorTable, mem_predecessorTable_of_edge⟩

theorem candidate_iff_edge {q : ℕ} (u v : Position q) :
    Candidate u v ↔ ∃ i, W6Edge q u v i := by
  constructor
  · rintro ⟨⟨_, i⟩, mem, rfl⟩
    exact ⟨i, (successors_iff_edge ..).1 mem⟩
  · rintro ⟨i, rule⟩
    exact ⟨⟨v, i⟩, (successors_iff_edge ..).2 rule, rfl⟩

private theorem map_twoPorts {α β : Type} (g : α → β) (f : Port → α) :
    (twoPorts f).map g = twoPorts (g ∘ f) := rfl

private theorem map_fourPorts {α β : Type} (g : α → β) (f : Port → Port → α) :
    (fourPorts f).map g = fourPorts (fun e p => g (f e p)) := rfl

private theorem twoPorts_nodup {α : Type} {f : Port → α} (hf : Function.Injective f) :
    (twoPorts f).Nodup := by
  simp only [twoPorts, List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true]
  exact fun h => (by decide : (0 : Port) ≠ 1) (hf h)

private theorem fourPorts_nodup {α : Type} {f : Port → Port → α}
    (hf : ∀ {e p e' p'}, f e p = f e' p' → e = e' ∧ p = p') :
    (fourPorts f).Nodup := by
  change (twoPorts (f 0) ++ twoPorts (f 1)).Nodup
  refine List.nodup_append.2 ⟨twoPorts_nodup (fun _ _ h => (hf h).2),
    twoPorts_nodup (fun _ _ h => (hf h).2), ?_⟩
  intro x hx y hy eq
  obtain ⟨p, rfl⟩ := (mem_twoPorts _ _).1 hx
  obtain ⟨p', rfl⟩ := (mem_twoPorts _ _).1 hy
  exact (by decide : (0 : Port) ≠ 1) (hf eq).1

private theorem sameSite_nodup {q : ℕ} (track : Port → Track q) (ht : Function.Injective track)
    (site : Site q) :
    (twoPorts fun p => (⟨track p, site⟩ : Position q)).Nodup :=
  twoPorts_nodup (fun _ _ h => ht (congrArg Position.track h))

private theorem pairPositions_nodup {q : ℕ} (track : Port → Track q)
    (ht : Function.Injective track) (r : Fin (bM q)) (y : Site q) :
    (fourPorts fun e p => (⟨track p, pairSite r (e == 1) y⟩ : Position q)).Nodup := by
  apply fourPorts_nodup
  intro e p e' p' h
  have bit := congrArg (fun v : Position q => halfOfBit (v.site.val.testBit r.val)) h
  exact ⟨by simpa only [pairSite_bit, port_eq_half] using bit, ht (congrArg Position.track h)⟩

private theorem twoTrackKinds_nodup {q : ℕ} {x : List (Position q)} {y : List (Position q)}
    (hx : x.Nodup) (hy : y.Nodup)
    (disjoint : ∀ a ∈ x, ∀ b ∈ y, a.track ≠ b.track) : (x ++ y).Nodup :=
  List.nodup_append.2 ⟨hx, hy, fun a ha b hb eq => disjoint a ha b hb (congrArg Position.track eq)⟩

private theorem successorTable_positions_nodup {q : ℕ} (u : Position q) :
    ((successorTable u).map Incident.position).Nodup := by
  rcases u with ⟨track, y⟩
  cases track with
  | computation =>
    simp only [successorTable]
    split
    · rw [map_twoPorts]
      exact sameSite_nodup _ (fun _ _ h => (Track.outgoing.inj h).2) y
    · simp
  | outgoing r a =>
    simp only [successorTable, List.map_append]
    apply twoTrackKinds_nodup
    · split
      · rw [map_fourPorts]
        exact pairPositions_nodup _ (fun _ _ h => (Track.outgoing.inj h).2) r y
      · simp
    · split
      · simp
      · rw [map_twoPorts]
        exact sameSite_nodup _ (fun _ _ h => (Track.incoming.inj h).2) (flipSite r y)
    · intro x hx v hv
      split at hx
      · rw [map_fourPorts, mem_fourPorts] at hx
        obtain ⟨e, p, rfl⟩ := hx
        split at hv
        · simp at hv
        · rw [map_twoPorts, mem_twoPorts] at hv
          obtain ⟨b, rfl⟩ := hv
          simp
      · simp at hx
  | incoming r a =>
    simp only [successorTable]
    split
    · rw [map_fourPorts]
      exact pairPositions_nodup _ (fun _ _ h => (Track.incoming.inj h).2) _ y
    · simp

private theorem predecessorTable_positions_nodup {q : ℕ} (v : Position q) :
    ((predecessorTable v).map Incident.position).Nodup := by
  rcases v with ⟨track, y⟩
  cases track with
  | computation =>
    simp only [predecessorTable]
    split
    · rw [map_twoPorts]
      exact sameSite_nodup _ (fun _ _ h => (Track.incoming.inj h).2) y
    · simp
  | outgoing r a =>
    simp only [predecessorTable]
    split
    · rw [map_fourPorts]
      exact pairPositions_nodup _ (fun _ _ h => (Track.outgoing.inj h).2) _ y
    · simp
  | incoming r a =>
    simp only [predecessorTable, List.map_append]
    apply twoTrackKinds_nodup
    · split
      · rw [map_fourPorts]
        exact pairPositions_nodup _ (fun _ _ h => (Track.incoming.inj h).2) r y
      · simp
    · split
      · rw [map_twoPorts]
        exact sameSite_nodup _ (fun _ _ h => (Track.outgoing.inj h).2) (flipSite r y)
      · simp
    · intro x hx u hu
      split at hx
      · rw [map_fourPorts, mem_fourPorts] at hx
        obtain ⟨e, p, rfl⟩ := hx
        split at hu
        · rw [map_twoPorts, mem_twoPorts] at hu
          obtain ⟨b, rfl⟩ := hu
          simp
        · simp at hu
      · simp at hx

private theorem pairUse_inj {e p e' p' : Port} (h : pairUse e p = pairUse e' p') :
    e = e' ∧ p = p' := by
  have value := congrArg Fin.val h
  change 2 * e.val + p.val = 2 * e'.val + p'.val at value
  have he := e.isLt
  have hp := p.isLt
  have he' := e'.isLt
  have hp' := p'.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem turnUse_injective : Function.Injective turnUse := by
  intro p p' h
  have value := congrArg Fin.val h
  change 4 + p.val = 4 + p'.val at value
  exact Fin.ext (by omega)

private theorem pairUse_lt_turnUse (e p r : Port) : (pairUse e p).val < (turnUse r).val := by
  have he := e.isLt
  have hp := p.isLt
  change 2 * e.val + p.val < 4 + r.val
  omega

private theorem successorTable_uses_nodup {q : ℕ} (u : Position q) :
    ((successorTable u).map Incident.useIndex).Nodup := by
  rcases u with ⟨track, y⟩
  cases track with
  | computation =>
    simp only [successorTable]
    split
    · rw [map_twoPorts]
      exact twoPorts_nodup (fun _ _ eq => Fin.ext (congrArg (fun i : Fin 6 => i.val) eq))
    · simp
  | outgoing r a =>
    simp only [successorTable, List.map_append]
    apply List.nodup_append.2
    refine ⟨?_, ?_, ?_⟩
    · split
      · rw [map_fourPorts]
        exact fourPorts_nodup pairUse_inj
      · simp
    · split
      · simp
      · rw [map_twoPorts]
        exact twoPorts_nodup turnUse_injective
    · intro x hx v hv
      split at hx
      · rw [map_fourPorts, mem_fourPorts] at hx
        obtain ⟨e, p, rfl⟩ := hx
        split at hv
        · simp at hv
        · rw [map_twoPorts, mem_twoPorts] at hv
          obtain ⟨b, rfl⟩ := hv
          exact fun eq => (Nat.ne_of_lt (pairUse_lt_turnUse e p b)) (congrArg Fin.val eq)
      · simp at hx
  | incoming r a =>
    simp only [successorTable]
    split
    · rw [map_fourPorts]
      exact fourPorts_nodup pairUse_inj
    · simp

theorem incidentOrder_perm {q : ℕ} (edges : List (Incident q)) :
    (incidentOrder edges).Perm edges := List.perm_insertionSort _ _

theorem successors_ports {q : ℕ} (u : Position q) :
    ((successors u).map Incident.position).Nodup ∧ ((successors u).map Incident.useIndex).Nodup :=
  ⟨((incidentOrder_perm _).map _).nodup_iff.2 (successorTable_positions_nodup u),
    ((incidentOrder_perm _).map _).nodup_iff.2 (successorTable_uses_nodup u)⟩

theorem predecessors_ports {q : ℕ} (v : Position q) : ((predecessors v).map Incident.position).Nodup :=
  ((incidentOrder_perm _).map _).nodup_iff.2 (predecessorTable_positions_nodup v)

theorem incidentOrder_strict {q : ℕ} (edges : List (Incident q))
    (unique : ((incidentOrder edges).map Incident.position).Nodup) :
    (incidentOrder edges).Pairwise (fun a b => a.position.number < b.position.number) := by
  let rel := fun (a b : Incident q) => a.position.number.val ≤ b.position.number.val
  let total : Std.Total rel := ⟨fun a b => Nat.le_total a.position.number.val b.position.number.val⟩
  let transitive : IsTrans (Incident q) rel := ⟨fun _ _ _ => Nat.le_trans⟩
  have sorted : (incidentOrder edges).Pairwise rel := @List.pairwise_insertionSort _ rel _ total transitive edges
  have distinct : (incidentOrder edges).Pairwise (fun a b => a.position ≠ b.position) :=
    List.pairwise_map.1 unique
  exact (sorted.and distinct).imp fun ⟨le, ne⟩ =>
    Nat.lt_of_le_of_ne le (fun eq => ne (Position.number_injective (Fin.ext eq)))

theorem useIndex_iff_edge {q : ℕ} (u v : Position q) (i : Fin 6) :
    useIndex u v = some i ↔ W6Edge q u v i := by
  rw [← successors_iff_edge]
  unfold useIndex
  cases eq : (successors u).find? (fun a => decide (a.position = v)) with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    exact fun mem => (List.find?_eq_none.1 eq _ mem) (by simp)
  | some edge =>
    have mem := List.mem_of_find?_eq_some eq
    have hit := List.find?_some (p := fun a : Incident q => decide (a.position = v)) eq
    have endpoint : edge.position = v := of_decide_eq_true hit
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro h
      obtain ⟨w, j⟩ := edge
      change w = v at endpoint
      change j = i at h
      simpa only [endpoint, h] using mem
    · intro listed
      have same : edge = ⟨v, i⟩ :=
        List.inj_on_of_nodup_map (successors_ports u).1 mem listed endpoint
      rw [same]

theorem candidate_locality {q : ℕ} (u v : Position q) (h : Candidate u v) :
    (∃! offset : Offset q, applyOffset offset v.site = u.site) ∧
      ∃ offset ∈ headOffsets v.track, applyOffset offset v.site = u.site := by
  suffices fitting : ∃ offset ∈ headOffsets v.track, applyOffset offset v.site = u.site by
    obtain ⟨offset, allowed, hit⟩ := fitting
    exact ⟨⟨offset, hit, fun other h => applyOffset_injective_at v.site (h.trans hit.symm)⟩,
      offset, allowed, hit⟩
  obtain ⟨i, rule⟩ := (candidate_iff_edge u v).1 h
  rcases rule with ⟨h, y, a⟩ | ⟨h, y, a⟩ | ⟨r, y, a, p, low⟩ |
    ⟨r, h, y, e, a, f, p, low⟩ | ⟨r, h, y, e, a, f, p, low⟩
  · exact ⟨none, by simp [headOffsets], rfl⟩
  · exact ⟨none, by simp [headOffsets], rfl⟩
  · exact ⟨some r, by simp [headOffsets], flipSite_involutive ..⟩
  · suffices offsetFits : ∃ offset ∈ ([none, some r] : List (Offset q)),
          applyOffset offset (pairSite r (f == 1) y) = pairSite r (e == 1) y by
      simpa only [headOffsets, show 0 < r.val + 1 by omega, dite_eq_left, Nat.add_sub_cancel_right] using offsetFits
    rw [← pairSite_pairSite r (e == 1) (f == 1)]
    rcases pairSite_eq_or_flip r (e == 1) (pairSite r (f == 1) y) with eq | eq
    · exact ⟨none, by simp, eq.symm⟩
    · exact ⟨some r, by simp, eq.symm⟩
  · change ∃ offset ∈ ([none, some r] : List (Offset q)),
      applyOffset offset (pairSite r (e == 1) y) = pairSite r (f == 1) y
    rw [← pairSite_pairSite r (f == 1) (e == 1)]
    rcases pairSite_eq_or_flip r (f == 1) (pairSite r (e == 1) y) with eq | eq
    · exact ⟨none, by simp, eq.symm⟩
    · exact ⟨some r, by simp, eq.symm⟩

theorem candidate_turn_flip {q : ℕ} (r : Fin (bM q)) (a p : Port) (x y : Site q)
    (h : Candidate ⟨.outgoing r a, x⟩ ⟨.incoming r p, y⟩) : x = flipSite r y := by
  obtain ⟨_, edge⟩ := (candidate_iff_edge ..).1 h
  cases edge
  exact (flipSite_involutive ..).symm

end Obfuscation.Routing

end
