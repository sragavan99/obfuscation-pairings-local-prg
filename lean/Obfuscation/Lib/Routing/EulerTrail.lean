module

public import Obfuscation.Lib.Routing.EulerIncidence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Outside Lean: Lean's `Option.isNone_iff_eq_none` and
`Array.size_setIfInBounds`, and `Mathlib.Algebra.BigOperators.Group.Finset.Basic`
(`Finset.sum_congr`, `Finset.sum_add_distrib`).

Alternating an open trail has an imbalance only at its start and cursor.
At a stuck cursor the degree is even and all its edges have colours, so
the cursor is the start. The two sides alternate along the trail, making
its length even and its contribution to both colours equal at every vertex.
-/

@[expose] public section

namespace Obfuscation.Routing

open scoped BigOperators

private def prune (state : EulerState) (cursor : ℕ) (rest : List ℕ) (visits : ℕ) : EulerState :=
  { state with incident := state.incident.setIfInBounds cursor rest, inspected := state.inspected + visits }

private def paintEdge (state : EulerState) (i : ℕ) (color : Bool) : EulerState :=
  { state with color := state.color.setIfInBounds i (some color) }

private def finishedAt (m : ℕ) (edges : PairEdges) (state : EulerState) (v : ℕ) : Prop :=
  ∀ k < edges.size, pairTouches m (edges.getD k (0, 0)) v = true → state.color.getD k none ≠ none

private def keepsColors (before after : EulerState) : Prop :=
  ∀ k, before.color.getD k none ≠ none → after.color.getD k none = before.color.getD k none

private theorem keepsColors_trans {a b c : EulerState} (hab : keepsColors a b) (hbc : keepsColors b c) :
    keepsColors a c := by
  intro k hk
  have eq := hab k hk
  rw [hbc k (by rwa [eq]), eq]

private theorem finishedAt_transfer {m : ℕ} {edges : PairEdges} {before after : EulerState}
    {v : ℕ} (done : finishedAt m edges before v) (keep : keepsColors before after) :
    finishedAt m edges after v := by
  intro k hk touch
  have colored := done k hk touch
  rwa [keep k colored]

private theorem stuck_finishedAt {m : ℕ} {edges : PairEdges} {state : EulerState}
    (valid : EulerValid m edges state) (cursor : ℕ) {rest : List ℕ}
    (take : TakeUnusedSpec state.color (state.incident.getD cursor []) rest none) :
    finishedAt m edges state cursor := by
  intro k hk touch unused
  have mem := valid.covers cursor k hk touch unused
  rcases take.retained k mem unused with bad | found
  · cases bad
  · rw [take.cleared rfl] at found
    simp at found

private theorem prune_stuck_valid {m : ℕ} {edges : PairEdges} {state : EulerState}
    (valid : EulerValid m edges state) (cursor : ℕ) (hc : cursor < 2 * m) {rest : List ℕ} (visits : ℕ)
    (take : TakeUnusedSpec state.color (state.incident.getD cursor []) rest none) :
    EulerValid m edges (prune state cursor rest visits) := by
  have bound : cursor < state.incident.size := valid.incidentSize.symm ▸ hc
  refine ⟨by simpa [prune] using valid.incidentSize, valid.colorSize, ?_, ?_⟩
  · intro v k mem
    rw [prune, arrayRead_set _ _ _ _ _ bound] at mem
    split at mem
    · subst v
      exact valid.sound cursor k (take.subset mem)
    · exact valid.sound v k mem
  · intro v k hk touch unused
    rw [prune, arrayRead_set _ _ _ _ _ bound]
    split
    · subst v
      exact (stuck_finishedAt valid cursor take k hk touch unused).elim
    · exact valid.covers v k hk touch unused

private theorem paint_valid {m : ℕ} {edges : PairEdges} {state : EulerState}
    (valid : EulerValid m edges state) (cursor : ℕ) (hc : cursor < 2 * m) {rest : List ℕ} (visits k : ℕ)
    (color : Bool) (take : TakeUnusedSpec state.color (state.incident.getD cursor []) rest (some k)) :
    let after := paintEdge (prune state cursor rest visits) k color
    EulerValid m edges after ∧ keepsColors state after ∧ k < edges.size ∧
      pairTouches m (edges.getD k (0, 0)) cursor = true ∧ state.color.getD k none = none := by
  have cursorBound : cursor < state.incident.size := valid.incidentSize.symm ▸ hc
  obtain ⟨present, prior⟩ := take.chosen k rfl
  obtain ⟨hk, touches⟩ := valid.sound cursor k present
  have paintBound : k < state.color.size := valid.colorSize.symm ▸ hk
  refine ⟨⟨by simpa [paintEdge, prune] using valid.incidentSize,
    by simpa [paintEdge, prune] using valid.colorSize, ?_, ?_⟩, ?_, hk, touches, prior⟩
  · intro v e he
    change e ∈ (state.incident.setIfInBounds cursor rest).getD v [] at he
    rw [arrayRead_set _ _ _ _ _ cursorBound] at he
    split at he
    · subst v
      exact valid.sound cursor e (take.subset he)
    · exact valid.sound v e he
  · intro v e he touch unused
    change (state.color.setIfInBounds k (some color)).getD e none = none at unused
    rw [arrayRead_set _ _ _ _ _ paintBound] at unused
    have different : k ≠ e := by
      intro eq
      simp [eq] at unused
    rw [ite_eq_right different] at unused
    have old := valid.covers v e he touch unused
    change e ∈ (state.incident.setIfInBounds cursor rest).getD v []
    rw [arrayRead_set _ _ _ _ _ cursorBound]
    split
    · subst v
      exact (take.retained e old unused).resolve_left (fun eq => different (Option.some.inj eq))
    · exact old
  · intro e colored
    change (state.color.setIfInBounds k (some color)).getD e none = _
    have different : k ≠ e := fun eq => colored (eq ▸ prior)
    rw [arrayRead_set _ _ _ _ _ paintBound, ite_eq_right different]

private def remaining (edges : PairEdges) (colors : Array (Option Bool)) : ℕ :=
  ∑ k : Fin edges.size, (colors.getD k.val none).isNone.toNat

private theorem remaining_le (edges : PairEdges) (colors : Array (Option Bool)) :
    remaining edges colors ≤ edges.size := by
  have le : (∑ k : Fin edges.size, (colors.getD k.val none).isNone.toNat) ≤ ∑ _ : Fin edges.size, 1 :=
    Finset.sum_le_sum (fun k _ => by cases (colors.getD k.val none).isNone <;> decide)
  simpa [remaining] using le

private theorem sum_single_change {n : ℕ} (i : Fin n) (f g : Fin n → ℕ) (amount : ℕ)
    (same : ∀ j ≠ i, f j = g j) (changeAt : f i = g i + amount) :
    (∑ j, f j) = (∑ j, g j) + amount := by
  calc
    _ = ∑ j, (g j + if j = i then amount else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases eq : j = i
      · subst j
        simp [changeAt]
      · simp [eq, same j eq]
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem remaining_paint {edges : PairEdges} {colors : Array (Option Bool)}
    {k : ℕ} (hk : k < edges.size) (hb : k < colors.size)
    (unused : colors.getD k none = none) (color : Bool) :
    remaining edges (colors.setIfInBounds k (some color)) + 1 = remaining edges colors := by
  symm
  unfold remaining
  apply sum_single_change ⟨k, hk⟩
  · intro j different
    have ne : k ≠ j.val := fun eq => different (Fin.ext eq.symm)
    simp [arrayRead_set _ _ _ _ _ hb, ne]
  · simp [arrayRead_set _ _ _ _ _ hb, unused]

private theorem pairColorDegree_paint {m : ℕ} {edges : PairEdges} {colors : Array (Option Bool)}
    {k : ℕ} (hk : k < edges.size) (hb : k < colors.size)
    (unused : colors.getD k none = none) (color query : Bool) (v : ℕ) :
    pairColorDegree m edges (colors.setIfInBounds k (some color)) v query =
      pairColorDegree m edges colors v query +
        (if pairTouches m (edges.getD k (0, 0)) v && color == query then 1 else 0) := by
  unfold pairColorDegree
  apply sum_single_change ⟨k, hk⟩
  · intro j different
    have ne : k ≠ j.val := fun eq => different (Fin.ext eq.symm)
    simp [arrayRead_set _ _ _ _ _ hb, ne]
  · simp [arrayRead_set _ _ _ _ _ hb, unused]

private def balance (m : ℕ) (edges : PairEdges) (colors : Array (Option Bool)) (v : ℕ) : ℤ :=
  (pairColorDegree m edges colors v false : ℤ) - pairColorDegree m edges colors v true

private def colorSign (color : Bool) : ℤ := if color then -1 else 1

private theorem sign_flip (color : Bool) : colorSign (!color) = -colorSign color := by
  cases color <;> decide

private theorem balance_paint {m : ℕ} {edges : PairEdges} {colors : Array (Option Bool)}
    {k : ℕ} (hk : k < edges.size) (hb : k < colors.size)
    (unused : colors.getD k none = none) (color : Bool) (v : ℕ) :
    balance m edges (colors.setIfInBounds k (some color)) v =
      balance m edges colors v + if pairTouches m (edges.getD k (0, 0)) v then colorSign color else 0 := by
  rw [balance, pairColorDegree_paint hk hb unused, pairColorDegree_paint hk hb unused, balance]
  cases color <;> cases pairTouches m (edges.getD k (0, 0)) v <;> simp [colorSign] <;> omega

private theorem degree_of_finished {m : ℕ} {edges : PairEdges} {state : EulerState} {v : ℕ}
    (done : finishedAt m edges state v) :
    pairDegree m edges v = pairColorDegree m edges state.color v false + pairColorDegree m edges state.color v true := by
  unfold pairDegree pairColorDegree
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases touch : pairTouches m (edges.getD k.val (0, 0)) v
  · simp
  · cases colored : state.color.getD k.val none with
    | none => exact (done k.val k.isLt touch colored).elim
    | some b => cases b <;> simp

private theorem oppositeEnd {m cursor : ℕ} {edge : ℕ × ℕ}
    (bound : edge.1 < m ∧ edge.2 < m) (touch : pairTouches m edge cursor = true) :
    let next := if cursor < m then m + edge.2 else edge.1
    next < 2 * m ∧ next ≠ cursor ∧ (next < m ↔ ¬cursor < m) ∧
      ∀ v, pairTouches m edge v = true ↔ v = cursor ∨ v = next := by
  rcases pairTouches_iff.1 touch with rfl | rfl
  · rw [ite_eq_left bound.1]
    refine ⟨by omega, by omega, by omega, fun _ => pairTouches_iff⟩
  · rw [ite_eq_right (show ¬m + edge.2 < m by omega)]
    exact ⟨by omega, by omega, by omega, fun _ => pairTouches_iff.trans or_comm⟩

private theorem colorTrail_spec {m : ℕ} {edges : PairEdges} (bounded : edges.Bounded m)
    (evenDegree : ∀ v < 2 * m, Even (pairDegree m edges v))
    (start cursor fuel : ℕ) (hc : cursor < 2 * m) (nextColor : Bool) (state : EulerState)
    (valid : EulerValid m edges state) (enough : remaining edges state.color < fuel)
    (side : nextColor = (decide (start < m) ^^ decide (cursor < m)))
    (imbalance : ∀ v, balance m edges state.color v =
      (if v = start then 1 else 0) - if v = cursor then colorSign nextColor else 0) :
    let after := colorTrail m edges fuel cursor nextColor state
    EulerValid m edges after ∧ keepsColors state after ∧
      (∀ v, balance m edges after.color v = 0) ∧ finishedAt m edges after start := by
  induction fuel generalizing cursor nextColor state with
  | zero => omega
  | succ fuel ih =>
    have take := takeUnused_spec state.color (state.incident.getD cursor [])
    simp only [colorTrail]
    rcases result : takeUnused state.color (state.incident.getD cursor []) with ⟨rest, picked, visits⟩
    rw [result] at take
    cases picked with
    | none =>
      have done := stuck_finishedAt valid cursor take
      have endAtStart : cursor = start := by
        obtain ⟨half, degree⟩ := evenDegree cursor hc
        have count := degree_of_finished done
        by_contra notStart
        have bad := imbalance cursor
        simp only [notStart, ite_false, ite_true, balance, colorSign] at bad
        cases nextColor <;> simp at bad <;> omega
      subst cursor
      have firstColor : nextColor = false := by rw [side]; cases decide (start < m) <;> rfl
      refine ⟨prune_stuck_valid valid start hc visits take, fun _ _ => rfl, ?_, done⟩
      intro v
      change balance m edges state.color v = 0
      rw [imbalance, firstColor]
      by_cases eq : v = start <;> simp [eq, colorSign]
    | some k =>
      let edge := edges.getD k (0, 0)
      let next := if cursor < m then m + edge.2 else edge.1
      let after := paintEdge (prune state cursor rest visits) k nextColor
      obtain ⟨validAfter, keep, kBound, touch, unused⟩ := paint_valid valid cursor hc visits k nextColor take
      obtain ⟨nextBound, different, nextSide, describes⟩ := oppositeEnd (bounded k kBound) touch
      have nextBool : decide (next < m) = !decide (cursor < m) := by
        by_cases h : cursor < m
        · have h' : ¬next < m := fun this => nextSide.1 this h
          simp [h, h']
        · have h' : next < m := nextSide.2 h
          simp [h, h']
      have flag : (!nextColor) = (decide (start < m) ^^ decide (next < m)) := by
        rw [side, nextBool]
        cases decide (start < m) <;> cases decide (cursor < m) <;> rfl
      have decremented := remaining_paint kBound (valid.colorSize.symm ▸ kBound) unused nextColor
      change remaining edges after.color + 1 = remaining edges state.color at decremented
      have later : remaining edges after.color < fuel := by omega
      have balanceAfter (v : ℕ) : balance m edges after.color v =
          (if v = start then 1 else 0) - if v = next then colorSign (!nextColor) else 0 := by
        have update := balance_paint kBound (valid.colorSize.symm ▸ kBound) unused nextColor v (m := m)
        change balance m edges after.color v = _ at update
        rw [update, imbalance, sign_flip]
        change (if v = start then 1 else 0) - (if v = cursor then colorSign nextColor else 0) +
          (if pairTouches m edge v then colorSign nextColor else 0) =
          (if v = start then 1 else 0) - (if v = next then -colorSign nextColor else 0)
        by_cases atCursor : v = cursor
        · have absent : v ≠ next := fun eq => different (eq.symm.trans atCursor)
          have incident : pairTouches m edge v = true := (describes v).2 (Or.inl atCursor)
          rw [ite_eq_left atCursor, ite_eq_right absent, ite_eq_left incident]
          omega
        · by_cases atNext : v = next
          · have incident : pairTouches m edge v = true := (describes v).2 (Or.inr atNext)
            rw [ite_eq_right atCursor, ite_eq_left atNext, ite_eq_left incident]
            omega
          · have other : pairTouches m edge v = false := by
              cases h : pairTouches m edge v
              · rfl
              · exact ((describes v).1 h).elim (fun hc => (atCursor hc).elim) (fun hn => (atNext hn).elim)
            rw [ite_eq_right atCursor, ite_eq_right atNext, other]
            simp
      obtain ⟨good, keeps, zero, done⟩ :=
        ih next nextBound (!nextColor) after validAfter later flag balanceAfter
      exact ⟨good, keepsColors_trans keep keeps, zero, done⟩

private theorem eulerFold_spec {m : ℕ} {edges : PairEdges} (bounded : edges.Bounded m)
    (evenDegree : ∀ v < 2 * m, Even (pairDegree m edges v)) (vertices : List ℕ)
    (verticesBound : ∀ v ∈ vertices, v < 2 * m) (state : EulerState)
    (valid : EulerValid m edges state) (balanced : ∀ v, balance m edges state.color v = 0) :
    let after := vertices.foldl (fun s cursor => colorTrail m edges (edges.size + 1) cursor false s) state
    EulerValid m edges after ∧ keepsColors state after ∧ (∀ v, balance m edges after.color v = 0) ∧
      ∀ v ∈ vertices, finishedAt m edges after v := by
  induction vertices generalizing state with
  | nil => exact ⟨valid, fun _ _ => rfl, balanced, by simp⟩
  | cons start rest ih =>
    have here : start < 2 * m := verticesBound start List.mem_cons_self
    have next : remaining edges state.color < edges.size + 1 := Nat.lt_succ_of_le (remaining_le ..)
    have side : false = (decide (start < m) ^^ decide (start < m)) := by
      cases decide (start < m) <;> rfl
    have imbalance (v : ℕ) : balance m edges state.color v =
        (if v = start then 1 else 0) - if v = start then colorSign false else 0 := by
      rw [balanced]
      by_cases eq : v = start <;> simp [eq, colorSign]
    obtain ⟨good, keep, zero, done⟩ :=
      colorTrail_spec bounded evenDegree start start (edges.size + 1) here false state valid next side imbalance
    obtain ⟨goodTail, keepTail, zeroTail, doneTail⟩ :=
      ih (fun v hv => verticesBound v (List.mem_cons_of_mem _ hv)) _ good zero
    refine ⟨goodTail, keepsColors_trans keep keepTail, zeroTail, ?_⟩
    intro v mem
    rcases List.mem_cons.1 mem with rfl | hr
    · exact finishedAt_transfer done keepTail
    · exact doneTail v hr

structure EvenSplit (m : ℕ) (edges : PairEdges) (colors : Array (Option Bool)) : Prop where
  size : colors.size = edges.size
  total : ∀ k < edges.size, ∃ b : Bool, colors.getD k none = some b
  halfDegree : ∀ v < 2 * m, ∀ b, 2 * pairColorDegree m edges colors v b = pairDegree m edges v

theorem splitEven_spec {m : ℕ} {edges : PairEdges} (bounded : edges.Bounded m)
    (evenDegree : ∀ v < 2 * m, Even (pairDegree m edges v)) : EvenSplit m edges (splitEven m edges).1 := by
  let init := EulerState.mk (pairIncidence m edges) (Array.replicate edges.size none) 0
  let result := (List.range (2 * m)).foldl (fun s cursor =>
    colorTrail m edges (edges.size + 1) cursor false s) init
  have zero : ∀ v, balance m edges init.color v = 0 := by
    intro v
    have read (i : Fin edges.size) : init.color.getD i.val none = none := by
      simp [init, Array.getD_eq_getD_getElem?, i.isLt]
    simp [balance, pairColorDegree, read]
  obtain ⟨valid, _, balanced, finished⟩ :=
    eulerFold_spec bounded evenDegree (List.range (2 * m)) (fun _ => List.mem_range.1)
      init (eulerInitial_valid bounded) zero
  change EvenSplit m edges result.color
  refine ⟨valid.colorSize, ?_, ?_⟩
  · intro k hk
    let v := (edges.getD k (0, 0)).1
    have h := finished v (List.mem_range.2 (by have := (bounded k hk).1; change v < m at this; omega))
      k hk (pairTouches_iff.2 (Or.inl rfl))
    change result.color.getD k none ≠ none at h
    cases val : result.color.getD k none with
    | none => exact (h val).elim
    | some b => exact ⟨b, rfl⟩
  · intro v hv b
    have half := balanced v
    change balance m edges result.color v = 0 at half
    unfold balance at half
    have all := degree_of_finished (finished v (List.mem_range.2 hv))
    change pairDegree m edges v =
      pairColorDegree m edges result.color v false + pairColorDegree m edges result.color v true at all
    cases b <;> omega

end Obfuscation.Routing

end
