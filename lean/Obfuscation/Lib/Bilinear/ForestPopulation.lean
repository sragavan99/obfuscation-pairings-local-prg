module

public import Obfuscation.Defs.Bilinear.Forest
public import Obfuscation.Lib.Bilinear.Floors

/-!
Outside Lean: Mathlib.Data.Finset.Sort (`Finset.orderIsoOfFin_symm_apply`,
`Finset.orderEmbOfFin_mem`), Mathlib.Data.Fintype.Card
(`Fintype.card_le_of_injective`), Mathlib.Data.Fintype.Sigma
(`Fintype.card_sigma`), Mathlib.Algebra.BigOperators.Group.Finset.Basic
(`Finset.card_eq_sum_card_fiberwise`), and Mathlib.Algebra.Order.Floor.Div
(`ceilDiv_le_iff_le_mul`).

Population and bit-state invariants of the root and of each child are enough
for the forest structure proof. Full groups keep one row per place and lose
fewer than one group's width per address class.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

private theorem rowRank_groupRow {M m B : ℕ} {sh : Shape M} {a : Fin M → Fin m}
    {h : sh.History} (g : RowGroup sh a B h) (x : Fin B) :
    (rowRank sh a h (g.row x)).val = (g.rank x).val := by
  rw [rowRank, Finset.orderIsoOfFin_symm_apply]
  change (rowClass sh a h (a (g.row x).val)).sort.idxOf (g.row x).val = (g.rank x).val
  rw [g.row_address x]
  change (rowClass sh a h g.address).sort.idxOf (g.classRow x).val = (g.rank x).val
  rw [← Finset.orderIsoOfFin_symm_apply _ rfl (g.classRow x)]
  simp [RowGroup.classRow]

private theorem rowGroupAt_groupRow {M m B : ℕ} {sh : Shape M} {a : Fin M → Fin m}
    {h : sh.History} (g : RowGroup sh a B h) (x : Fin B) :
    rowGroupAt sh a B h (g.row x) = some (g, x) := by
  have hB : 0 < B := Nat.zero_lt_of_lt x.isLt
  have hdiv : (g.rank x).val / B = g.2.val := by
    change (g.2.val * B + x.val) / B = g.2.val
    rw [Nat.mul_comm g.2.val, Nat.mul_add_div hB, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
  have hmod : (g.rank x).val % B = x.val := by
    change (g.2.val * B + x.val) % B = x.val
    rw [Nat.mul_add_mod_of_lt x.isLt]
  unfold rowGroupAt
  rw [dite_eq_left hB]
  dsimp only
  have ha := g.row_address x
  have hg : (rowRank sh a h (g.row x)).val / B <
      (rowClass sh a h (a (g.row x).val)).card / B := by
    rw [rowRank_groupRow, hdiv, ha]
    exact g.2.isLt
  rw [dite_eq_left hg]
  apply congrArg some
  apply Prod.ext
  · apply Sigma.ext ha
    apply (Fin.heq_ext_iff (congrArg (fun addr => (rowClass sh a h addr).card / B) ha)).mpr
    exact (congrArg (· / B) (rowRank_groupRow g x)).trans hdiv
  · exact Fin.ext ((congrArg (· % B) (rowRank_groupRow g x)).trans hmod)

private def keptRow {M m B : ℕ} {sh : Shape M} {a : Fin M → Fin m}
    {h : sh.History} (x : Fin B) (g : RowGroup sh a B h) : ↥(splitRows sh a B (h, x)) :=
  ⟨(g.row x).val, by
    apply Finset.mem_image.mpr
    refine ⟨g.row x, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
    change (rowGroupAt sh a B h (g.row x)).map Prod.snd = some x
    rw [rowGroupAt_groupRow]
    rfl⟩

private theorem keptRow_injective {M m B : ℕ} {sh : Shape M} {a : Fin M → Fin m}
    {h : sh.History} (x : Fin B) : Function.Injective (keptRow (sh := sh) (a := a) (h := h) x) := by
  intro g g' e
  have erow : g.row x = g'.row x :=
    Subtype.ext (congrArg (fun r : ↥(splitRows sh a B (h, x)) => r.val) e)
  have eg := congrArg (rowGroupAt sh a B h) erow
  rw [rowGroupAt_groupRow, rowGroupAt_groupRow] at eg
  exact congrArg Prod.fst (Option.some.inj eg)

private theorem splitRows_lower {M m B : ℕ} (sh : Shape M) (a : Fin M → Fin m)
    (h : sh.History) (x : Fin B) :
    (sh.rows h).card ≤ ((splitRows sh a B (h, x)).card + m) * B := by
  have hB : 0 < B := Nat.zero_lt_of_lt x.isLt
  have groups_le := Fintype.card_le_of_injective
    (keptRow (sh := sh) (a := a) (h := h) x) (keptRow_injective x)
  rw [Fintype.card_coe, Fintype.card_sigma] at groups_le
  simp only [Fintype.card_fin] at groups_le
  calc
    (sh.rows h).card = ∑ addr : Fin m, (rowClass sh a h addr).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
    _ ≤ ∑ addr : Fin m, ((rowClass sh a h addr).card / B * B + B) := by
      apply Finset.sum_le_sum
      intro addr _
      have hmod := Nat.mod_lt (rowClass sh a h addr).card hB
      have hdecomp := Nat.div_add_mod (rowClass sh a h addr).card B
      rw [Nat.mul_comm B] at hdecomp
      omega
    _ = ((∑ addr : Fin m, (rowClass sh a h addr).card / B) + m) * B := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.nsmul_eq_mul, ← Finset.sum_mul, Nat.add_mul]
    _ ≤ ((splitRows sh a B (h, x)).card + m) * B :=
      Nat.mul_le_mul_right B (Nat.add_le_add_right groups_le m)

private theorem populationLoss_next {k : ℕ} (s : Schedule k) (M m : ℕ) (ν : Step k) :
    s.populationLoss M m ν.next = s.populationLoss M m ν.round + m * s.pi M ν.next := by
  have pref :
      Finset.univ.filter (fun u : Step k => u.round < ν.next) =
        insert ν (Finset.univ.filter (fun u : Step k => u.round < ν.round)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, Step.next, Step.round]
    omega
  unfold Schedule.populationLoss
  rw [pref, Finset.sum_insert, Nat.add_comm]
  simp

private theorem splitRows_population {k M m : ℕ} (s : Schedule k) (ν : Step k)
    (a : Addresses k M m) (S : State M m ν.round (s.B M ν.round)) (hPop : S.Pop s)
    (p : S.shape.History × Fin (s.B M ν.round)) :
    M - s.populationLoss M m ν.next ≤
      (splitRows S.shape (a ν.round) (s.B M ν.round) p).card * s.pi M ν.next := by
  rcases p with ⟨h, x⟩
  have hRows := splitRows_lower S.shape (a ν.round) h x
  have hMul := Nat.mul_le_mul_right (s.pi M ν.round) hRows
  rw [Nat.mul_assoc, Nat.mul_comm (s.B M ν.round), ← s.pi_next ν, Nat.add_mul] at hMul
  have hOld := Nat.sub_le_iff_le_add.mp (hPop h)
  rw [populationLoss_next]
  exact Nat.sub_le_iff_le_add.mpr (by omega)

private theorem reduce_reduced {M : ℕ} (sh : Shape M) : sh.reduce.Reduced := by
  intro h
  exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sh.liveHistories rfl h)).2

private theorem bit_mul {x y : ℤ} (hx : IsBit x) (hy : IsBit y) : IsBit (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [IsBit]

private theorem intBit_isBit (x j : ℕ) : IsBit (intBit x j) := by
  unfold intBit
  split <;> simp [IsBit]

theorem crossChild_invariants {k M m : ℕ} (s : Schedule k) (ν : Step k)
    (a : Addresses k M m) (S : State M m ν.round (s.B M ν.round))
    (hbit : S.Bit) (hPop : S.Pop s) :
    (crossChild s ν a S).Reduced ∧ (crossChild s ν a S).Bit ∧ (crossChild s ν a S).Pop s := by
  refine ⟨reduce_reduced _, ⟨?_, ?_⟩, ?_⟩
  · intro b i
    exact bit_mul (hbit.1 _ _) (hbit.2 _ _ _ _)
  · intro q b y j
    exact hbit.2 _ _ _ _
  · intro h
    exact splitRows_population s ν a S hPop (crossHistoryParent s ν a S.shape h)

theorem weightedChild_invariants {k M m n : ℕ} (s : Schedule k) (ν : Step k)
    (a : Addresses k M m) (S : State M m ν.round (s.B M ν.round))
    (hdiv : s.B M ν.next ∣ s.B M ν.round) (weights : WeightInvocation s ν a S.shape n)
    (i j : Fin n) (hbit : S.Bit) (hPop : S.Pop s) :
    (weightedChild s ν a S hdiv weights i j).Reduced ∧
      (weightedChild s ν a S hdiv weights i j).Bit ∧
      (weightedChild s ν a S hdiv weights i j).Pop s := by
  refine ⟨reduce_reduced _, ⟨?_, ?_⟩, ?_⟩
  · intro b row
    exact bit_mul (hbit.1 _ _) (intBit_isBit _ _)
  · intro q b y addr
    change IsBit (if q.val = ν.next then _ * _ else _)
    split
    · exact bit_mul (hbit.2 _ _ _ _) (intBit_isBit _ _)
    · exact hbit.2 _ _ _ _
  · intro h
    exact splitRows_population s ν a S hPop (weightedHistoryParent s ν a S.shape h)

theorem forestRoot_invariants {k M m roots n : ℕ} (s : Schedule k)
    (hk : 0 < k) (hM : 0 < M) (i : Fin roots) (X : Arrays k M m) (hX : BitArrays X) :
    let node : ForestNode s M m roots n := ForestNode.root s hk hM i X
    node.state.Reduced ∧ node.state.Bit ∧ node.state.Pop s := by
  dsimp only
  constructor
  · intro h
    change 0 < (Finset.univ : Finset (Fin M)).card ∧
      0 < 1 * (M ⌈/⌉ s.B M (firstRound hk))
    constructor
    · simpa [Finset.card_univ] using hM
    · simp only [Nat.one_mul]
      by_contra hn
      have hz := (ceilDiv_le_iff_le_mul (s.B_pos M (firstRound hk))).mp (Nat.le_of_not_gt hn)
      simp at hz
      omega
  · refine ⟨⟨fun _ _ => Or.inr rfl, fun _ _ _ _ => hX _ _ _⟩, ?_⟩
    intro h
    change M - s.populationLoss M m (firstRound hk) ≤
      (Finset.univ : Finset (Fin M)).card * s.pi M (firstRound hk)
    simp [Schedule.pi, firstRound, Fin.lt_def]

end Obfuscation.Bilinear

end
