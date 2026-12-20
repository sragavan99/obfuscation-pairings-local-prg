module

public import Obfuscation.Defs.LFN.SparseMat
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace Obfuscation

open Cslib Cslib.Circuits

/-- Number of set bits strictly before the given position. -/
def lfnPrefixWeight {n : ℕ} (row : def_bits n) (i : ℕ) : ℕ :=
  ((sparseRowSupport row).filter fun j => j.val < i).card

/-- A rank flag marks the position of the specified set bit, with ranks starting at zero. -/
def lfnRankMark {n k : ℕ} (row : def_bits n) (i : Fin n) (r : Fin k) : Bool :=
  row i && decide (lfnPrefixWeight row i.val = r.val)

private theorem lfnPrefixWeight_at_orderEmb {n k : ℕ} (row : def_bits n)
    (h : (sparseRowSupport row).card = k) (r : Fin k) :
    lfnPrefixWeight row ((sparseRowSupport row).orderEmbOfFin h r).val = r.val := by
  let S := sparseRowSupport row
  let e := S.orderEmbOfFin h
  have hfilter : (S.filter fun j => j.val < (e r).val) = (Finset.Iio r).map e.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hi, hir⟩
      have hMembership : i ∈ Set.range e := (Finset.range_orderEmbOfFin S h).symm ▸ hi
      obtain ⟨r', rfl⟩ := hMembership
      exact ⟨r', e.lt_iff_lt.mp hir, rfl⟩
    · rintro ⟨r', hr', rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S h r', e.strictMono hr'⟩
  change (S.filter fun j => j.val < (e r).val).card = _
  rw [hfilter, Finset.card_map, Fin.card_Iio]

/-- The rank flag is true exactly when sorted support lookup returns this position. -/
theorem lfnRankMark_iff_getElem? {n k : ℕ} (row : def_bits n) (i : Fin n) (r : Fin k) :
    lfnRankMark row i r = true ↔ (sparseRowSupport row).sort[r.val]? = some i := by
  let S := sparseRowSupport row
  let e := S.orderEmbOfFin (k := S.card) rfl
  have hAt (q : Fin S.card) :
      S.sort[q.val]? = some (e q) := by
    rw [List.getElem?_eq_some_iff]
    exact ⟨by simpa only [Finset.length_sort] using q.isLt, Finset.orderEmbOfFin_apply S rfl q |>.symm⟩
  change (row i && decide (lfnPrefixWeight row i.val = r.val)) = true ↔ S.sort[r.val]? = some i
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hRank⟩
    have hiS : i ∈ S := by simp [S, sparseRowSupport, hi]
    have hiRange : i ∈ Set.range e := (Finset.range_orderEmbOfFin S rfl).symm ▸ hiS
    obtain ⟨q, rfl⟩ := hiRange
    rw [show r.val = q.val from hRank.symm.trans (lfnPrefixWeight_at_orderEmb row rfl q)]
    exact hAt q
  · intro hGet
    obtain ⟨hLen, _⟩ := List.getElem?_eq_some_iff.mp hGet
    let q : Fin S.card := ⟨r.val, by simpa only [Finset.length_sort] using hLen⟩
    have hEq : e q = i := Option.some.inj ((hAt q).symm.trans hGet)
    have hiS : e q ∈ S := Finset.orderEmbOfFin_mem S rfl q
    rw [← hEq]
    exact ⟨(Finset.mem_filter.mp hiS).2, lfnPrefixWeight_at_orderEmb row rfl q⟩

private theorem lfnPrefixWeight_succ {n : ℕ} (row : def_bits n) (i : Fin n) :
    lfnPrefixWeight row (i.val + 1) = lfnPrefixWeight row i.val + (row i).toNat := by
  let S := sparseRowSupport row
  have hSplit : (S.filter fun j => j.val < i.val + 1) =
      (S.filter fun j => j.val < i.val) ∪ (S.filter fun j => j = i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, ← and_or_left, Fin.ext_iff]
    exact and_congr_right fun _ => by omega
  have hDisjoint : Disjoint (S.filter fun j => j.val < i.val) (S.filter fun j => j = i) :=
    Finset.disjoint_left.mpr fun j hj hj' => by
      obtain rfl := (Finset.mem_filter.mp hj').2
      exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hj).2
  have hSingleton : (S.filter fun j => j = i) = if i ∈ S then {i} else ∅ := by
    ext j
    by_cases h : j = i
    · subst j
      by_cases hi : i ∈ S <;> simp [hi]
    · by_cases hi : i ∈ S <;> simp [h, hi]
  change (S.filter fun j => j.val < i.val + 1).card =
    (S.filter fun j => j.val < i.val).card + _
  rw [hSplit, Finset.card_union_of_disjoint hDisjoint, hSingleton]
  cases hi : row i <;> simp [S, sparseRowSupport, hi]

private def prefixThreshold {n : ℕ} (row : def_bits n) (i r : ℕ) : Bool :=
  decide (r ≤ lfnPrefixWeight row i)

private theorem prefixThreshold_zero_rank {n : ℕ} (row : def_bits n) (i : ℕ) :
    prefixThreshold row i 0 = true := by simp [prefixThreshold]

private theorem prefixThreshold_zero_prefix {n : ℕ} (row : def_bits n) (r : ℕ) :
    prefixThreshold row 0 r = decide (r = 0) := by
  simp [prefixThreshold, lfnPrefixWeight]

private theorem prefixThreshold_succ {n : ℕ} (row : def_bits n) (i : Fin n) (r : ℕ) :
    prefixThreshold row (i.val + 1) (r + 1) =
      (prefixThreshold row i.val (r + 1) || (row i && prefixThreshold row i.val r)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [prefixThreshold, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    lfnPrefixWeight_succ]
  cases row i with
  | false => simp
  | true => simp; omega

private def prefixFamily {w n : ℕ} (row : Fin n → BooleanFunction w) (k u : ℕ) :
    Set (BooleanFunction w) :=
  {f | ∃ i ≤ u, ∃ r ≤ k, f = fun x => prefixThreshold (fun j => row j x) i r}

private theorem prefixThreshold_synthesis {w n : ℕ} {sources : Set (BooleanFunction w)}
    (row : Fin n → BooleanFunction w) (hrow : ∀ i, row i ∈ sources)
    (k u : ℕ) (hu : u ≤ n) :
    Synthesis Boolean.interpretation sources (prefixFamily row k u) (2 + 2 * u * k) := by
  induction u with
  | zero =>
    have hTrue : Synthesis Boolean.interpretation sources {fun _ => true} 1 := Synthesis.const true
    have hFalse : Synthesis Boolean.interpretation sources {fun _ => false} 1 := Synthesis.const false
    refine (hTrue.union hFalse).mono Set.Subset.rfl ?_ (by simp)
    rintro f ⟨i, hi, r, _, rfl⟩
    have hi' : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    by_cases hr : r = 0
    · left
      funext x
      simp [prefixThreshold_zero_prefix, hr]
    · right
      funext x
      simp [prefixThreshold_zero_prefix, hr]
  | succ u ih =>
    let pos : Fin n := ⟨u, hu⟩
    let W := sources ∪ prefixFamily row k u
    have hCell (i : ℕ) (hi : i ≤ u) (r : ℕ) (hr : r ≤ k) :
        Synthesis Boolean.interpretation W {fun x => prefixThreshold (fun j => row j x) i r} 0 :=
      Synthesis.of_mem (Set.mem_union_right _ ⟨i, hi, r, hr, rfl⟩)
    have hNext (r : Fin k) : Synthesis Boolean.interpretation W
        {fun x => prefixThreshold (fun j => row j x) (u + 1) (r.val + 1)} 2 := by
      have hPos : Synthesis Boolean.interpretation W {row pos} 0 :=
        Synthesis.of_mem (Set.mem_union_left _ (hrow pos))
      refine Synthesis.congr_iff
        ((hCell u le_rfl (r.val + 1) r.isLt).or
          (hPos.and (hCell u le_rfl r.val r.isLt.le))) (fun x => ?_)
      rw [prefixThreshold_succ (fun j => row j x) pos r.val]
    have hAll : Synthesis Boolean.interpretation W
        (Set.range fun (r : Fin k) x => prefixThreshold (fun j => row j x) (u + 1) (r.val + 1))
        (2 * k) := by
      simpa [Nat.mul_comm] using (Synthesis.family _ (fun _ : Fin k => 2) hNext)
    refine ((ih (Nat.le_of_succ_le hu)).comp hAll).mono Set.Subset.rfl ?_ ?_
    · rintro f ⟨i, hi, r, hr, rfl⟩
      by_cases hi' : i ≤ u
      · exact Set.mem_union_left _ ⟨i, hi', r, hr, rfl⟩
      have hieq : i = u + 1 := by omega
      subst i
      cases r with
      | zero =>
        apply Set.mem_union_left
        refine ⟨0, Nat.zero_le _, 0, Nat.zero_le _, ?_⟩
        funext x
        simp only [prefixThreshold_zero_rank]
      | succ r =>
        exact Set.mem_union_right _ ⟨⟨r, hr⟩, rfl⟩
    · ring_nf
      exact le_rfl

/-- For all positions and the first `k` ranks, a shared prefix-threshold circuit uses at most
`5 * n * k + 2` gates. The source wires can be any available Boolean functions. -/
theorem lfnRankMark_synthesis {w n k : ℕ} {sources : Set (BooleanFunction w)}
    (row : Fin n → BooleanFunction w) (hrow : ∀ i, row i ∈ sources) :
    Synthesis Boolean.interpretation sources
      (Set.range fun (p : Fin n × Fin k) x => lfnRankMark (fun i => row i x) p.1 p.2)
      (5 * n * k + 2) := by
  let W := sources ∪ prefixFamily row k n
  have hCell (i : Fin n) (r : ℕ) (hr : r ≤ k) :
      Synthesis Boolean.interpretation W
        {fun x => prefixThreshold (fun j => row j x) i.val r} 0 :=
    Synthesis.of_mem (Set.mem_union_right _ ⟨i.val, i.isLt.le, r, hr, rfl⟩)
  have hMark (p : Fin n × Fin k) : Synthesis Boolean.interpretation W
      {fun x => lfnRankMark (fun i => row i x) p.1 p.2} 3 := by
    have hPos : Synthesis Boolean.interpretation W {row p.1} 0 :=
      Synthesis.of_mem (Set.mem_union_left _ (hrow p.1))
    refine Synthesis.congr_iff
      (hPos.and ((hCell p.1 p.2.val p.2.isLt.le).and
        (hCell p.1 (p.2.val + 1) p.2.isLt).not)) (fun x => ?_)
    simp only [lfnRankMark, prefixThreshold, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true_eq_eq_false, decide_eq_false_iff_not]
    exact and_congr_right fun _ => by omega
  have hAll : Synthesis Boolean.interpretation W
      (Set.range fun (p : Fin n × Fin k) x => lfnRankMark (fun i => row i x) p.1 p.2)
      (3 * n * k) := by
    simpa [Fintype.card_prod, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (Synthesis.family _ (fun _ : Fin n × Fin k => 3) hMark)
  refine ((prefixThreshold_synthesis row hrow k n le_rfl).trans hAll).mono
    Set.Subset.rfl Set.Subset.rfl ?_
  ring_nf
  exact le_rfl

end Obfuscation

end
