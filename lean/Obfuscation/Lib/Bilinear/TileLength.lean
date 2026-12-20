module

public import Obfuscation.Lib.Bilinear.TileChain
public import Obfuscation.Lib.FE1.SelectorOrderLaw
public import Obfuscation.Lib.Bilinear.LayerCounting
public import Obfuscation.Lib.Bilinear.ForestPopulation
public import Obfuscation.Lib.Bilinear.CrossSizeLaw
public import Obfuscation.Lib.Bilinear.PartitionKeyCount
public import Obfuscation.Proofs.lem_cross_descent
public import Obfuscation.Proofs.lem_tile_schedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's finite sums, real powers and casts (`Finset.sum_le_sum`,
`Real.rpow_add`, `Real.rpow_le_rpow_of_exponent_le`, `Nat.cast_sum`), and Lean's
finite list lengths.

Checks the endpoint population condition and the recursive branch's combined list length.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

variable {k M m : ℕ}

private def roundReadCount (s : Schedule k) (a : Addresses k M m) (i : Fin k) (sh : Shape M) : ℕ :=
  if h : i.val + 1 < k then
    let v := RealisationLayout.asStep i h
    (directCells sh (a v.round) (partition (s.B M i) (s.r M v))).length + privateSumCount s v a sh
  else sh.rowBucketCount

private theorem tileLayout_secondCount (s : Schedule k) (hk : 0 < k) (hM : 0 < M) (a : Addresses k M m) :
    (tileLayout s hk hM a).secondCount s (fun _ => a) =
      ∑ i : Fin k, (1 + roundReadCount s a i (tileRound s hk hM a i.val i.isLt).shape) := by
  classical
  let L := tileLayout s hk hM a
  change L.secondCount s (fun _ => a) = _
  unfold RealisationLayout.secondCount RealisationLayout.secondRecipes
  rw [List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.length_cons]
  unfold roundReadCount
  by_cases h : i.val + 1 < k
  · have h' : (L.round i).val + 1 < k := h
    simp only [dite_eq_left h', dite_eq_left h, List.length_append, List.length_map, List.length_flatMap,
      List.map_const', List.sum_replicate]
    let v := RealisationLayout.asStep i h
    let sh := (tileRound s hk hM a i.val i.isLt).shape
    have hGrid : (gridOrder sh (a v.round) (s.B M i)).length = gridCount s v a sh :=
      FE1.selectorNodeGridOrder_length s v a sh
    have hMatching : (partition (s.B M i) (s.r M v)).matchingOrder.length = matchingCount s v M :=
      by
        have hLen := FE1.selectorNodeMatchingOrder_length M s v
        simp only [FE1.selectorNodeMatchingOrder, List.length_map, List.length_attach] at hLen
        exact hLen
    change (directCells sh (a v.round) (partition (s.B M i) (s.r M v))).length +
        (gridOrder sh (a v.round) (s.B M i)).length * (partition (s.B M i) (s.r M v)).matchingOrder.length + 1 =
      1 + ((directCells sh (a v.round) (partition (s.B M i) (s.r M v))).length + privateSumCount s v a sh)
    rw [hGrid, hMatching]
    change _ = 1 + (_ + gridCount s v a sh * matchingCount s v M)
    ac_rfl
  · have h' : ¬ (L.round i).val + 1 < k := h
    simp only [dite_eq_right h', dite_eq_right h, List.length_map, rowBuckets_length]
    exact Nat.add_comm _ _

private theorem tileRound_pop (s : Schedule k) (hk : 0 < k) (hM : 0 < M) (a : Addresses k M m)
    (X : Arrays k M m) (i : Fin k) : ((tileRound s hk hM a i.val i.isLt).eval X).Pop s := by
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero =>
    let zero : Arrays k M m := fun _ _ _ => 0
    have hzero : BitArrays zero := fun _ _ _ => Or.inl rfl
    have h := (forestRoot_invariants (roots := 1) (n := 0) s hk hM 0 zero hzero).2.2
    exact h
  | succ n ih =>
    let v : Step k := ⟨n, by omega⟩
    have h := crossChild_pop s v a ((tileRound s hk hM a n v.round.isLt).eval X) (ih v.round.isLt)
    exact (TileSymbolicState.eval_cross v a _ _ _ X).symm ▸ h

private theorem tileRho_mono {α : ℝ} (hα : 0 ≤ α) (hk : 0 < k) : Monotone (tileRho hk α) := by
  intro i j hij
  unfold tileRho
  have hβ : 0 ≤ tileBeta α (lastRound hk) := by unfold tileBeta; positivity
  have hExp : k - 1 - j.val ≤ k - 1 - i.val := Nat.sub_le_sub_left hij _
  exact div_le_div_of_nonneg_left hβ (by positivity) (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hExp) (by norm_num))

private theorem tileRho_last {α : ℝ} (hk : 0 < k) :
    tileRho hk α (lastRound hk) = tileBeta α (lastRound hk) / 1024 := by
  simp [tileRho, lastRound]

private theorem tileRho_pos {α : ℝ} (hα : 0 < α) (hk : 0 < k) (i : Fin k) : 0 < tileRho hk α i := by
  unfold tileRho tileBeta
  positivity

private theorem tilePopulation {α : ℝ} (H : Setup k M m α) {β : ℝ} (hβ : 0 < β) (hβOne : β ≤ 1)
    (hDensity : (m : ℝ) ≤ (M : ℝ) ^ (1 - β)) (hRec : (2 * (k : ℝ)) ≤ (M : ℝ) ^ (3 * β / 4)) :
    (tileSchedule H.rounds_pos hβ).Populated M m H.rounds_pos := by
  let s := tileSchedule H.rounds_pos hβ
  let U : ℝ := M
  have hU : 0 < U := by change (0 : ℝ) < (M : ℝ); exact_mod_cast H.rows_pos
  have hPi := (Obfuscation.lem_tile_schedule k M m β H.rounds_pos hβ H.rows_pos H.addresses_pos hβOne hDensity).1.2.1
  have hK : (2 * (k : ℝ)) * U ^ (1 - 3 * β / 4) ≤ U := by
    calc
      _ ≤ U ^ (3 * β / 4) * U ^ (1 - 3 * β / 4) := mul_le_mul_of_nonneg_right hRec (Real.rpow_nonneg hU.le _)
      _ = _ := by rw [← Real.rpow_add hU, show 3 * β / 4 + (1 - 3 * β / 4) = 1 by ring, Real.rpow_one]
  have hmPi : (m : ℝ) * s.pi M (lastRound H.rounds_pos) ≤ U ^ (1 - 3 * β / 4) := by
    calc
      _ ≤ U ^ (1 - β) * U ^ (β / 4) := mul_le_mul hDensity (hPi _) (by positivity) (Real.rpow_nonneg hU.le _)
      _ = _ := by rw [← Real.rpow_add hU]; congr 1; ring
  change (k : ℝ) * m * s.pi M (lastRound H.rounds_pos) ≤ U / 2
  have h := mul_le_mul_of_nonneg_left hmPi (show (0 : ℝ) ≤ 2 * k by positivity)
  linarith

private theorem tileInitial_bound (s : Schedule k) (hk : 0 < k) (hM : 0 < M)
    (hA : s.Admissible) (a : Addresses k M m) :
    (tileRound s hk hM a 0 hk).shape.cellCount (s.B M (firstRound hk)) ≤ 2 * M ^ 2 := by
  let B := s.B M (firstRound hk)
  let X : Arrays k M m := fun _ _ _ => 0
  change ((State.root hk hM X).rebucket (s.B_pos M (firstRound hk))).cellCount ≤ _
  rw [State.rebucket_count]
  have hr : (State.root hk hM X).shape.rowBucketCount = M := by
    change (∑ _ : Fin 1, (Finset.univ : Finset (Fin M)).card * 1) = M
    simp
  rw [hr]
  have hBound : B * (M ⌈/⌉ B) ≤ 2 * M := by
    rw [Nat.mul_comm]
    exact (ceilDiv_mul_le_add_pred M B).trans (by have := s.B_first_le M hM hA hk; change B ≤ M at this; omega)
  change (B * (M ⌈/⌉ B)) * M ≤ _
  calc
    _ ≤ (2 * M) * M := Nat.mul_le_mul_right M hBound
    _ = _ := by ring

private theorem tileRound_next (s : Schedule k) (hk : 0 < k) (hM : 0 < M)
    (a : Addresses k M m) (v : Step k) (X : Arrays k M m) :
    (tileRound s hk hM a v.next.val v.next.isLt).eval X =
      crossChild s v a ((tileRound s hk hM a v.round.val v.round.isLt).eval X) :=
  TileSymbolicState.eval_cross v a _ _ _ X

private theorem inverse_floor_bound {U x E : ℝ} (hU : 0 < U) (hx : U ^ E / 2 ≤ x) :
    1 / x ≤ 2 * U ^ (-E) := by
  calc
    _ ≤ 1 / (U ^ E / 2) := one_div_le_one_div_of_le (by positivity) hx
    _ = _ := by rw [Real.rpow_neg hU.le]; ring

private theorem tileRhoBefore_next {β : ℝ} (hk : 0 < k) (v : Step k) :
    tileRhoBefore hk β v.next = tileRhoBefore hk β v.round + tileRho hk β v.round := by
  unfold tileRhoBefore
  rw [Schedule.prefix_next v, Finset.sum_insert]
  · ring
  · simp

private theorem tileReadCount_bound {α β : ℝ} (H : Setup k M m α) (hβ : 0 < β) (hβOne : β ≤ 1)
    (hDensity : (m : ℝ) ≤ (M : ℝ) ^ (1 - β)) (hRec : (2 * (k : ℝ)) ≤ (M : ℝ) ^ (3 * β / 4))
    (a : Addresses k M m) (i : Fin k) :
    let s := tileSchedule H.rounds_pos hβ
    (roundReadCount s a i (tileRound s H.rounds_pos H.rows_pos a i.val i.isLt).shape : ℝ) ≤
      20 * (4 : ℝ) ^ i.val * (M : ℝ) ^ (2 - tileSaving k β) := by
  let hk := H.rounds_pos
  let hM := H.rows_pos
  let s := tileSchedule hk hβ
  let U : ℝ := M
  let ρ := tileRho hk β
  let ρ₀ := ρ (firstRound hk)
  let pre := tileRhoBefore hk β
  let γ := tileSaving k β
  let X : Arrays k M m := fun _ _ _ => 0
  let S (q : Fin k) := (tileRound s hk hM a q.val q.isLt).eval X
  let N (q : Fin k) : ℝ := (S q).cellCount
  have hUOne : 1 ≤ U := by change (1 : ℝ) ≤ (M : ℝ); exact_mod_cast (show 1 ≤ M from hM)
  have hU : 0 < U := by linarith
  obtain ⟨⟨_, hPi, _⟩, ⟨hA, hWidth⟩, hPre, ⟨hRhoBeta, hInv⟩, hGamma⟩ :=
    Obfuscation.lem_tile_schedule k M m β hk hβ hM H.addresses_pos hβOne hDensity
  have hGamma' : γ = ρ₀ / 2 := hGamma.symm
  have hPopulated := tilePopulation H hβ hβOne hDensity hRec
  have hN0 (q : Fin k) : 0 ≤ N q := Nat.cast_nonneg _
  have hGrowth (v : Step k) : N v.next ≤ 4 * U ^ (ρ v.round) * N v.round := by
    have hCross := crossCounts_actual s v a (S v.round)
    have hCross' : N v.next ≤ ((s.r M v : ℝ) - 1 + (s.B M v.next : ℝ) *
        (s.B M v.round : ℝ) ^ (-(1 : ℝ) / 64)) * N v.round := by
      have hNext := tileRound_next s hk hM a v X
      have hC : N v.next = ((crossChild s v a (S v.round)).cellCount : ℝ) := congrArg (fun x => (x.cellCount : ℝ)) hNext
      rw [hC]
      exact (show ((crossChild s v a (S v.round)).cellCount : ℝ) ≤ _ from by exact_mod_cast hCross.2.1).trans hCross.2.2
    let B : ℝ := s.B M v.round
    have hBOne : 1 ≤ B := by change (1 : ℝ) ≤ (s.B M v.round : ℝ); exact_mod_cast (s.B_pos M v.round)
    have hB : 0 < B := by linarith
    have hBterm : (s.B M v.next : ℝ) * B ^ (-(1 : ℝ) / 64) ≤ 2 := by
      calc
        _ ≤ (2 * B ^ (1 / 128 : ℝ)) * B ^ (-(1 : ℝ) / 64) :=
          mul_le_mul_of_nonneg_right (hWidth v).2 (Real.rpow_nonneg hB.le _)
        _ = 2 * B ^ (-(1 / 128) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hB]
          congr 2
          ring
        _ ≤ 2 := by
          have h : B ^ (-(1 / 128) : ℝ) ≤ 1 := by
            rw [← Real.rpow_zero B]
            exact Real.rpow_le_rpow_of_exponent_le hBOne (by norm_num)
          linarith
    have hrOne : (1 : ℝ) ≤ s.r M v := by exact_mod_cast s.r_pos M v
    have hR := (s.r_bounds hM v).2
    apply hCross'.trans
    apply mul_le_mul_of_nonneg_right _ (hN0 _)
    change (s.r M v : ℝ) - 1 + (s.B M v.next : ℝ) * B ^ (-(1 : ℝ) / 64) ≤ 4 * U ^ ρ v.round
    change (s.r M v : ℝ) ≤ U ^ ρ v.round at hR
    linarith
  have hCells (q : Fin k) : N q ≤ 2 * (4 : ℝ) ^ q.val * U ^ (2 + pre q) := by
    obtain ⟨n, hn⟩ := q
    induction n with
    | zero =>
      have h := tileInitial_bound s hk hM hA a
      have hStart : N (firstRound hk) ≤ 2 * U ^ (2 : ℕ) := by
        change (↑((tileRound s hk hM a 0 hk).shape.cellCount (s.B M (firstRound hk))) : ℝ) ≤ 2 * (M : ℝ) ^ (2 : ℕ)
        exact_mod_cast h
      have hZero : pre (firstRound hk) = 0 := by
        change tileRhoBefore hk β (firstRound hk) = 0
        rw [hPre]; ring
      change N (firstRound hk) ≤ 2 * (4 : ℝ) ^ (0 : ℕ) * U ^ (2 + pre (firstRound hk))
      simpa only [hZero, pow_zero, mul_one, add_zero, Real.rpow_two] using hStart
    | succ n ih =>
      let v : Step k := ⟨n, by omega⟩
      have hP : pre v.next = pre v.round + ρ v.round := tileRhoBefore_next hk v
      change N v.next ≤ 2 * (4 : ℝ) ^ (n + 1) * U ^ (2 + pre v.next)
      calc
        _ ≤ 4 * U ^ (ρ v.round) * N v.round := hGrowth v
        _ ≤ 4 * U ^ (ρ v.round) * (2 * (4 : ℝ) ^ n * U ^ (2 + pre v.round)) :=
          mul_le_mul_of_nonneg_left (ih v.round.isLt) (by positivity)
        _ = _ := by
          rw [hP, show 2 + (pre v.round + ρ v.round) = ρ v.round + (2 + pre v.round) by ring,
            Real.rpow_add hU (ρ v.round) (2 + pre v.round), pow_succ]
          ring
  have hRhoNonneg (q : Fin k) : 0 ≤ ρ q := (tileRho_pos hβ hk q).le
  have hRhoFirst (q : Fin k) : ρ₀ ≤ ρ q := tileRho_mono hβ.le hk (Nat.zero_le q.val)
  have hRhoSmall (q : Fin k) : ρ q ≤ 3 * β / 4 := by
    have hβLast : tileBeta β (lastRound hk) ≤ β := by
      unfold tileBeta
      apply (div_le_iff₀ (by positivity)).mpr
      have hb : (1 : ℝ) ≤ (512 : ℝ) ^ (lastRound hk).val := one_le_pow₀ (by norm_num)
      nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hb)]
    have hr := tileRho_mono hβ.le hk (show q ≤ lastRound hk from Nat.le_sub_one_of_lt q.isLt)
    rw [tileRho_last] at hr
    exact hr.trans (by linarith)
  change _ ≤ 20 * (4 : ℝ) ^ i.val * U ^ (2 - γ)
  by_cases hi : i.val + 1 < k
  · let v := RealisationLayout.asStep i hi
    let B : ℝ := s.B M v.round
    let r : ℝ := s.r M v
    let sh := (S v.round).shape
    have hR : 0 < r := by change (0 : ℝ) < (s.r M v : ℝ); exact_mod_cast s.r_pos M v
    have hCap : (1 : ℝ) / r ≤ 2 * U ^ (-(ρ i)) := inverse_floor_bound hU (s.r_bounds hM v).1.le
    have hS : (S v.round).Pop s := tileRound_pop s hk hM a X v.round
    have hLeft := leftoverCount_popBound s hM hk a v (S v.round) hS hPopulated
    have hTail := partition_exceptional_count (B := s.B M v.round) (r := s.r M v) rfl
    have hMatches := partition_matching_count (B := s.B M v.round) (r := s.r M v) rfl (s.r_pos M v)
    obtain ⟨hExcept, hSums⟩ := storageCount_of_partition s v a sh hTail hMatches
    have hDirect := directCells_length_bound sh (a v.round) (roundPartition (M := M) s v)
    have hDirect' : (roundReadCount s a i sh : ℝ) ≤
        (2 * m * s.pi M v.next / U + 2 * B ^ (-(1 / 128) : ℝ) + B ^ (-(7 / 128) : ℝ) + 1 / r) * N i := by
      have hDirect' : ((directCells sh (a v.round) (roundPartition (M := M) s v)).length : ℝ) ≤
          (leftoverCount s v a sh : ℝ) + exceptionalCount s v a sh := by
        exact_mod_cast hDirect
      have hBound : (roundReadCount s a i sh : ℝ) =
          ((directCells sh (a v.round) (roundPartition (M := M) s v)).length : ℝ) + privateSumCount s v a sh := by
        simp [roundReadCount, v, hi, roundPartition, RealisationLayout.asStep_round]
        rfl
      rw [hBound]
      have hLeft' : (leftoverCount s v a sh : ℝ) ≤ (2 * m * s.pi M v.next / U) * N i := hLeft
      change (exceptionalCount s v a sh : ℝ) ≤ 2 * B ^ (-(1 / 128) : ℝ) * N i at hExcept
      change (privateSumCount s v a sh : ℝ) ≤ (B ^ (-(7 / 128) : ℝ) + 1 / r) * N i at hSums
      linarith [hDirect', hLeft', hExcept, hSums]
    have hDensityPi : 2 * m * s.pi M v.next / U ≤ 2 * U ^ (-(3 * β / 4)) := by
      apply (div_le_iff₀ hU).mpr
      have h := mul_le_mul hDensity (hPi v.next) (by positivity) (Real.rpow_nonneg hU.le _)
      change (m : ℝ) * s.pi M v.next ≤ U ^ (1 - β) * U ^ (β / 4) at h
      have hPower : U ^ (1 - β) * U ^ (β / 4) = U ^ (-(3 * β / 4)) * U := by
        calc
          _ = U ^ ((1 - β) + β / 4) := (Real.rpow_add hU _ _).symm
          _ = U ^ (-(3 * β / 4) + 1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hU (-(3 * β / 4)) 1, Real.rpow_one]
      rw [hPower] at h
      linarith
    have hDensityRho : U ^ (-(3 * β / 4)) ≤ U ^ (-(ρ i)) :=
      Real.rpow_le_rpow_of_exponent_le hUOne (by linarith [hRhoSmall i])
    have hLow : pre i - ρ i ≤ -γ := by
      have hPre' : pre i = (ρ i - ρ₀) / 3 := hPre i
      linarith [hRhoNonneg i, hRhoFirst i]
    change (roundReadCount s a i sh : ℝ) ≤ _
    calc
      _ ≤ _ := hDirect'
      _ ≤ (10 * U ^ (-(ρ i))) * N i := by
        apply mul_le_mul_of_nonneg_right _ (hN0 _)
        obtain ⟨h1, h2⟩ := hInv v
        change B ^ (-(1 / 128) : ℝ) ≤ 1 / r at h1
        change B ^ (-(7 / 128) : ℝ) ≤ 1 / r at h2
        linarith
      _ ≤ (10 * U ^ (-(ρ i))) * (2 * (4 : ℝ) ^ i.val * U ^ (2 + pre i)) :=
        mul_le_mul_of_nonneg_left (hCells i) (by positivity)
      _ = (20 * (4 : ℝ) ^ i.val) * U ^ (2 + (pre i - ρ i)) := by
        rw [show 2 + (pre i - ρ i) = -(ρ i) + (2 + pre i) by ring,
          Real.rpow_add hU (-(ρ i)) (2 + pre i)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hUOne (by linarith)) (by positivity)
  · let B : ℝ := s.B M i
    have hB : 0 < B := by change (0 : ℝ) < (s.B M i : ℝ); exact_mod_cast s.B_pos M i
    have hLast : i = lastRound hk := Fin.ext (by have := i.isLt; change i.val = k - 1; omega)
    have hTerminal : (roundReadCount s a i (S i).shape : ℝ) = (1 / B) * N i := by
      rw [roundReadCount, dite_eq_right hi]
      unfold N State.cellCount Shape.cellCount
      rw [Nat.cast_mul]
      change _ = 1 / B * (B * _)
      field_simp
    have hLow : pre i - s.beta i ≤ -γ := by
      have hPre' : pre i = (ρ i - ρ₀) / 3 := hPre i
      have hR : ρ i = s.beta i / 1024 := by rw [hLast]; exact tileRho_last hk
      linarith [hRhoNonneg i, hRhoFirst i]
    have hCap : 1 / B ≤ 2 * U ^ (-(s.beta i)) := inverse_floor_bound hU (s.B_bounds hM i).1.le
    change (roundReadCount s a i (S i).shape : ℝ) ≤ _
    rw [hTerminal]
    calc
      _ ≤ (2 * U ^ (-(s.beta i))) * N i := mul_le_mul_of_nonneg_right hCap (hN0 _)
      _ ≤ (2 * U ^ (-(s.beta i))) * (2 * (4 : ℝ) ^ i.val * U ^ (2 + pre i)) :=
        mul_le_mul_of_nonneg_left (hCells i) (by positivity)
      _ = (4 * (4 : ℝ) ^ i.val) * U ^ (2 + (pre i - s.beta i)) := by
        rw [show 2 + (pre i - s.beta i) = -(s.beta i) + (2 + pre i) by ring,
          Real.rpow_add hU (-(s.beta i)) (2 + pre i)]
        ring
      _ ≤ (4 * (4 : ℝ) ^ i.val) * U ^ (2 - γ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hUOne (by linarith)) (by positivity)
      _ ≤ _ := by gcongr; norm_num

theorem tileRecursiveOutput_length {α β : ℝ} (H : Setup k M m α) (hβ : 0 < β) (hβOne : β ≤ 1)
    (hDensity : (m : ℝ) ≤ (M : ℝ) ^ (1 - β)) (hRec : (2 * (k : ℝ)) ≤ (M : ℝ) ^ (3 * β / 4))
    (a : Addresses k M m) (X : Arrays k M m) :
    let out := tileRecursiveOutput (tileSchedule H.rounds_pos hβ) H.rounds_pos H.rows_pos a
    (((tileFirstList X).length + (tileSecondList X out).length : ℕ) : ℝ) ≤
      (tileLengthConstant k : ℝ) * (M : ℝ) ^ (2 - tileSaving k β) := by
  let hk := H.rounds_pos
  let hM := H.rows_pos
  let s := tileSchedule hk hβ
  let U : ℝ := M
  let γ := tileSaving k β
  let Q := U ^ (2 - γ)
  let out := tileRecursiveOutput s hk hM a
  let L := tileLayout s hk hM a
  let T := tileLabels s hk hM a
  let read (i : Fin k) := roundReadCount s a i (tileRound s hk hM a i.val i.isLt).shape
  have hUOne : 1 ≤ U := by change (1 : ℝ) ≤ (M : ℝ); exact_mod_cast (show 1 ≤ M from hM)
  have hU : 0 < U := by linarith
  have hSaving : γ ≤ β := (tileSaving_le_threeQuarters hβ.le).trans (by linarith)
  have hQ : 1 ≤ Q := Real.one_le_rpow hUOne (by linarith)
  have hP : (m : ℝ) * U ≤ Q := by
    calc
      _ ≤ U ^ (1 - β) * U := mul_le_mul_of_nonneg_right hDensity hU.le
      _ = U ^ (2 - β) := by
        rw [show U ^ (2 - β) = U ^ ((1 - β) + 1) by congr 1; ring, Real.rpow_add hU, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hUOne (by linarith)
  have hLeft : ((tileFirstList X).length : ℝ) ≤ (1 + k) * Q := by
    rw [tileFirstList_length]
    push_cast
    change 1 + (k : ℝ) * m * U ≤ (1 + k) * Q
    have hMul := mul_le_mul_of_nonneg_left hP (show (0 : ℝ) ≤ k by positivity)
    linarith
  have hRight : (tileSecondList X out).length ≤ ∑ i : Fin k, (1 + read i) := by
    have h : (T.retainedSeconds s (fun _ => a)).length ≤ (List.finRange (L.secondCount s (fun _ => a))).length := by
      unfold TileLayoutLabels.retainedSeconds
      exact List.length_filterMap_le _ _
    rw [List.length_finRange] at h
    have hTotal := h.trans_eq (tileLayout_secondCount s hk hM a)
    change ((T.retainedSeconds s (fun _ => a)).map Prod.snd |>.map (TileLayoutLabels.tileSumValue X)).length ≤ _
    simpa only [List.length_map] using hTotal
  have hCount (i : Fin k) : (read i : ℝ) ≤ 20 * (4 : ℝ) ^ k * Q := by
    have h := tileReadCount_bound H hβ hβOne hDensity hRec a i
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) i.isLt.le) (by norm_num)) (by linarith))
  have hSum : ((tileSecondList X out).length : ℝ) ≤ (k : ℝ) * (1 + 20 * (4 : ℝ) ^ k * Q) := by
    calc
      _ ≤ (↑(∑ i : Fin k, (1 + read i)) : ℝ) := by exact_mod_cast hRight
      _ = ∑ i : Fin k, (1 + (read i : ℝ)) := by push_cast; rfl
      _ ≤ ∑ _ : Fin k, (1 + 20 * (4 : ℝ) ^ k * Q) := Finset.sum_le_sum fun i _ => add_le_add_right (hCount i) 1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCoeff : (k : ℝ) * (4 : ℝ) ^ k ≤ (10 : ℝ) ^ k := by
    calc
      _ ≤ (2 : ℝ) ^ k * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le) (by positivity)
      _ = (8 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hTen : (1 : ℝ) ≤ (10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hK1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  change (↑((tileFirstList X).length + (tileSecondList X out).length) : ℝ) ≤ (tileLengthConstant k : ℝ) * Q
  push_cast
  calc
    _ ≤ (1 + (k : ℝ)) * Q + ((k : ℝ) * (1 + 20 * (4 : ℝ) ^ k * Q)) := add_le_add hLeft hSum
    _ ≤ (1 + 2 * (k : ℝ) + 20 * (10 : ℝ) ^ k) * Q := by
      have h1 := mul_le_mul_of_nonneg_left hQ (show (0 : ℝ) ≤ k by positivity)
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCoeff (show 0 ≤ Q by linarith))
        (show (0 : ℝ) ≤ 20 by norm_num)
      linarith
    _ ≤ (tileLengthConstant k : ℝ) * Q := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      unfold tileLengthConstant
      push_cast
      linarith

end Obfuscation.Bilinear

end
