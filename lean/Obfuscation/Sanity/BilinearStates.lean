module

public import Obfuscation.Defs.Bilinear.Rebucket

/-! Checks of rebucketing, reduction, monomial multipliers and the population bound. -/

@[expose] public section

namespace Obfuscation.Bilinear

open scoped BigOperators

private def paddingFixture : State 5 2 (firstRound (k := 2) (by decide)) 5 :=
  State.root (by decide) (by decide) fun q a j => 1 + (q.val : ℤ) + 3 * (a.val : ℤ) + j.val

private def splitFixture : State 5 2 (firstRound (k := 2) (by decide)) 2 :=
  paddingFixture.rebucket (by decide)

private def twoAddresses : Addresses 2 5 2 :=
  fun q _ => if q.val = 0 then 0 else 1

private def paddedCell : splitFixture.Cell :=
  ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩, ⟨0, Finset.mem_univ _⟩, 1⟩

private def finalOriginalCell : splitFixture.Cell :=
  ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩, ⟨0, Finset.mem_univ _⟩, 0⟩

-- The final segment repeats its own first column. Copying column zero would change the value.
example : paddingFixture.rebucketPadding (by decide) paddedCell := by
  unfold State.rebucketPadding
  decide

example : ¬ paddingFixture.rebucketPadding (by decide) finalOriginalCell := by
  unfold State.rebucketPadding
  decide

example : (paddingFixture.rebucketCell (by decide) paddedCell).column.val = 4 := by decide

example : splitFixture.value twoAddresses paddedCell = 45 := by decide

-- A column kept only as padding is still a cell, with its own slot.
example : splitFixture.cellCount = 30 := by decide

private def secondRound : Fin 2 := 1

private def monomialArrays : Arrays 2 2 2 :=
  fun q _ _ => if q.val = 0 then 2 else 3

private def withDeadHistory : State 2 2 secondRound 2 where
  shape :=
    { historyCount := 2
      rows := fun h => {h}
      buckets := fun h => if h.val = 0 then 0 else 1
      disjointRows := by
        intro h h' hne
        simpa using hne }
  width_pos := by decide
  multiplier := fun _ _ => 2
  table := fun q _ y a => monomialArrays q.val a y

private theorem liveFixtureHistories :
    withDeadHistory.shape.liveHistories = {⟨1, by decide⟩} := by
  decide

private theorem liveHistoryIsOne (h : withDeadHistory.reduce.shape.History) :
    withDeadHistory.shape.liveHistory h = ⟨1, by decide⟩ := by
  have hh : withDeadHistory.shape.liveHistory h ∈ withDeadHistory.shape.liveHistories :=
    Finset.orderEmbOfFin_mem ..
  exact Finset.mem_singleton.mp
    ((congrArg (withDeadHistory.shape.liveHistory h ∈ ·) liveFixtureHistories).mp hh)

private theorem reducedRows (h : withDeadHistory.reduce.shape.History) :
    withDeadHistory.reduce.shape.rows h = {1} := by
  change withDeadHistory.shape.rows (withDeadHistory.shape.liveHistory h) = _
  rw [liveHistoryIsOne]
  rfl

private theorem reducedBuckets (h : withDeadHistory.reduce.shape.History) :
    withDeadHistory.reduce.shape.buckets h = 1 := by
  change withDeadHistory.shape.buckets (withDeadHistory.shape.liveHistory h) = _
  rw [liveHistoryIsOne]
  rfl

private def survivingCell (column : Fin 2) : withDeadHistory.reduce.Cell :=
  ⟨⟨⟨0, by decide⟩, ⟨0, by simp only [reducedBuckets, Nat.zero_lt_one]⟩⟩,
    ⟨1, by simp only [reducedRows, Finset.mem_singleton]⟩, column⟩

-- The first history has a row but no bucket. Its deletion moves history 1 to slot 0.
example : ¬ withDeadHistory.Reduced ∧ withDeadHistory.reduce.Reduced := by
  constructor
  · change ¬ ∀ h : withDeadHistory.shape.History,
      0 < (withDeadHistory.shape.rows h).card ∧ 0 < withDeadHistory.shape.buckets h
    decide
  · intro h
    simp only [reducedRows, reducedBuckets, Finset.card_singleton, Nat.zero_lt_one, and_self]

example : withDeadHistory.reduce.shape.historyCount = 1 ∧
    withDeadHistory.reduce.cellCount = 2 ∧
    ((List.finRange 2).map fun y =>
      let c := withDeadHistory.liftCell (survivingCell y)
      (c.bucket.1.val, c.row.val.val, c.column.val)) = [(1, 1, 0), (1, 1, 1)] := by
  refine ⟨by decide, ?_, ?_⟩
  · simp only [Shape.cellCount, Shape.rowBucketCount, reducedRows, reducedBuckets,
      Finset.card_singleton, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    decide
  · have hlift (y : Fin 2) :
        (withDeadHistory.liftCell (survivingCell y)).bucket.1.val = 1 :=
      congrArg Fin.val (liveHistoryIsOne _)
    simp only [hlift]
    rfl

private theorem earlierFactor (entry : Past secondRound → Fin 2 × Fin 2) :
    (∏ q : Past secondRound, monomialArrays q.val (entry q).1 (entry q).2) = 2 := by
  have earlier (q : Past secondRound) : q.val.val = 0 := by
    have h := q.property
    change q.val.val < 1 at h
    omega
  simp only [monomialArrays, earlier, ite_true, Finset.prod_const, Finset.card_univ]
  decide +kernel

-- Round 1 multipliers take exactly one factor, from round 0.
example : withDeadHistory.Monomial monomialArrays := by
  constructor
  · exact ⟨fun _ y => y, fun _ _ _ _ => rfl⟩
  · intro b i
    exact ⟨fun _ => (0, 0), (earlierFactor _).symm⟩

private def withExtraFactor : State 2 2 secondRound 2 :=
  { withDeadHistory with multiplier := fun _ _ => 6 }

example : ¬ withExtraFactor.Monomial monomialArrays := by
  intro h
  obtain ⟨entry, he⟩ := h.2 ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ ⟨1, by decide⟩
  rw [earlierFactor] at he
  exact (by decide : (6 : ℤ) ≠ 2) he

private noncomputable def populationSchedule (beta : ℝ) (hbeta : 0 ≤ beta) : Schedule 2 where
  beta _ := beta
  rho _ := 0
  gamma := 1
  beta_nonneg _ := hbeta
  rho_nonneg _ := le_rfl
  gamma_pos := by norm_num

private def emptyRows : State 2 1 secondRound 1 where
  shape :=
    { historyCount := 1
      rows := fun _ => ∅
      buckets := fun _ => 1
      disjointRows := fun _ _ => by simp }
  width_pos := by decide
  multiplier := fun _ _ => 0
  table := fun _ _ _ _ => 0

-- The positive case needs truncation, because the loss exceeds M despite having no rows.
example : emptyRows.Pop (populationSchedule 2 (by norm_num)) ∧
    ¬ emptyRows.Pop (populationSchedule 0 le_rfl) := by
  simp [State.Pop, emptyRows, Schedule.populationLoss, Schedule.pi, Schedule.B,
    populationSchedule, secondRound, Step.round, Step.next, Shape.History]
  decide

end Obfuscation.Bilinear

end
