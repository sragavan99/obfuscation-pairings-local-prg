module

public import Obfuscation.Defs.Bilinear.TileSchedule
public import Obfuscation.Defs.Bilinear.TileReadout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Outside Lean: Mathlib's logarithm, real power and floor laws (`Real.logb_rpow`, `Real.logb_mul`,
`Real.logb_le_logb`, `Real.rpow_sub`, `Nat.le_floor_iff`), and cslib-frontier's encoding bounds
(`length_encList_le_mul`, `length_encNat_le_log2`).

Checks the endpoint density, an integer test for its logarithmic floors, and the input and direct-list bounds.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open Cslib.Encoding Turing.MultiTapeTM

/-- Largest density exponent for the dimensions, including dimension one. -/
def tileEndpoint (M m : ℕ) : ℝ :=
  if M ≤ 1 then 1 else 1 - Real.logb 2 m / Real.logb 2 M

theorem tileEndpoint_spec {k M m : ℕ} {α : ℝ} (H : Setup k M m α) :
    α ≤ tileEndpoint M m ∧ tileEndpoint M m ≤ 1 ∧ (M : ℝ) ^ (1 - tileEndpoint M m) = m := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast H.rows_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast H.addresses_pos
  by_cases hM : M ≤ 1
  · have hOne : M = 1 := by have := H.rows_pos; omega
    have hm : m = 1 := by
      have h := H.density
      rw [hOne, Nat.cast_one, Real.one_rpow] at h
      exact le_antisymm (by exact_mod_cast h) H.addresses_pos
    subst M m
    simpa [tileEndpoint] using H.alpha_lt_one.le
  · have hBig : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
    have hLog := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hBig
    have hmLog : 0 ≤ Real.logb 2 m := by
      rw [← Real.logb_one (b := 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast H.addresses_pos)
    have hPowerLog (x : ℝ) : Real.logb 2 ((M : ℝ) ^ x) = x * Real.logb 2 M := by
      unfold Real.logb
      rw [Real.log_rpow hM0]
      ring
    have hDensity := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm0 H.density
    rw [hPowerLog] at hDensity
    unfold tileEndpoint
    rw [ite_eq_right hM]
    refine ⟨?_, by linarith [div_nonneg hmLog hLog.le], ?_⟩
    · have hDiv := (div_le_iff₀ hLog).mpr hDensity
      linarith
    · apply le_antisymm
      · apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hM0 _) hm0).mp
        rw [hPowerLog]
        field_simp
        ring_nf
        exact le_rfl
      · apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hm0 (Real.rpow_pos_of_pos hM0 _)).mp
        rw [hPowerLog]
        field_simp
        ring_nf
        exact le_rfl

theorem tileEndpoint_pos {k M m : ℕ} {α : ℝ} (H : Setup k M m α) :
    0 < tileEndpoint M m := H.alpha_pos.trans_le (tileEndpoint_spec H).1

theorem tileEndpoint_floor {k M m d j : ℕ} {α : ℝ} (H : Setup k M m α) (hd : 0 < d) :
    j ≤ ⌊tileEndpoint M m * Real.logb 2 M / d⌋₊ ↔ m * 2 ^ (d * j) ≤ M := by
  let β := tileEndpoint M m
  have he := (tileEndpoint_spec H).2.2
  have hM : (0 : ℝ) < M := by exact_mod_cast H.rows_pos
  have hm : (0 : ℝ) < m := by exact_mod_cast H.addresses_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hLog : Real.logb 2 m = (1 - β) * Real.logb 2 M := by
    rw [← he]
    unfold Real.logb
    rw [Real.log_rpow hM]
    ring
  have hNonneg : 0 ≤ β * Real.logb 2 M / d := by
    apply div_nonneg (mul_nonneg (tileEndpoint_pos H).le _) hd'.le
    rw [← Real.logb_one (b := 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast H.rows_pos)
  have hProd : (0 : ℝ) < (m : ℝ) * 2 ^ (d * j) := by positivity
  change _ ↔ _
  rw [Nat.le_floor_iff hNonneg, le_div_iff₀ hd']
  have hCast : m * 2 ^ (d * j) ≤ M ↔ (m : ℝ) * 2 ^ (d * j) ≤ M := by exact_mod_cast Iff.rfl
  rw [hCast, ← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hProd hM,
    Real.logb_mul hm.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), hLog]
  push_cast
  rw [mul_one]
  constructor <;> intro h <;> linarith

theorem tileInput_length {k M m : ℕ} {α : ℝ} (H : Setup k M m α) (a : Addresses k M m) :
    (tileInputEncoding (tileInput a)).length ≤ 4 * M + 2 + k * M * (2 * M + 1) := by
  let addrs := (tileInput a).2.2
  have hLen : addrs.length = k * M := by
    simp [addrs, tileInput, List.length_flatMap, List.map_const', List.sum_replicate]
  have hSmall : m ≤ M := by
    have hBase : (1 : ℝ) ≤ M := by exact_mod_cast H.rows_pos
    have h := H.density.trans (Real.rpow_le_rpow_of_exponent_le hBase (show 1 - α ≤ 1 by linarith [H.alpha_pos]))
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have hWord {x : ℕ} (hx : x ≤ M) : (encNat x).length ≤ M := by
    have h := length_encNat_le_log2 hx
    have hLog : M.log2 + 1 ≤ M := by
      cases M with
      | zero => exact (Nat.not_lt_zero _ H.rows_pos).elim
      | succ n => exact (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
    exact h.trans hLog
  have hAddrs (x : ℕ) (hx : x ∈ addrs) : (encNat x).length ≤ M := by
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hWord ((Nat.le_of_lt (a q i).isLt).trans hSmall)
  have hList := length_encList_le_mul encNat (n := k * M) (b := M) hLen.le hAddrs
  change (encProd encUnary (encProd encNat (encList encNat)) (M, m, addrs)).length ≤ _
  simp only [length_encProd, encUnary_apply, List.length_replicate]
  have hmWord := hWord hSmall
  omega

theorem tileFirstList_length {k M m : ℕ} (X : Arrays k M m) :
    (tileFirstList X).length = 1 + k * m * M := by
  simp [tileFirstList, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_assoc, Nat.add_comm]

theorem tileSaving_le {k : ℕ} {α β : ℝ} (h : α ≤ β) : tileSaving k α ≤ tileSaving k β :=
  div_le_div_of_nonneg_right h (by positivity)

theorem tileSaving_le_threeQuarters {k : ℕ} {α : ℝ} (hα : 0 ≤ α) : tileSaving k α ≤ 3 * α / 4 := by
  have hPow : (16 : ℝ) ≤ (2 : ℝ) ^ (11 * k + 4) := by
    calc
      _ = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 4 ≤ 11 * k + 4 by omega)
  have hPos : (0 : ℝ) < (2 : ℝ) ^ (11 * k + 4) := by positivity
  apply (div_le_iff₀ hPos).mpr
  nlinarith [mul_nonneg hα (sub_nonneg.mpr hPow)]

theorem tileLength_direct {k M m : ℕ} {α : ℝ} (H : Setup k M m α) (X : Arrays k M m)
    {out : TileOutput} (hLength : out.1.length ≤ M ^ 2)
    (hDirect : (M : ℝ) ^ (3 * tileEndpoint M m / 4) ≤ 2 * k) :
    (((tileFirstList X).length + (tileSecondList X out).length : ℕ) : ℝ) ≤
      (tileLengthConstant k : ℝ) * (M : ℝ) ^ (2 - tileSaving k α) := by
  let M' : ℝ := M
  let γ := tileSaving k α
  have hBase : 1 ≤ M' := by
    change (1 : ℝ) ≤ (M : ℝ)
    exact_mod_cast (show 1 ≤ M from H.rows_pos)
  have hPos : 0 < M' := by linarith
  have hγα : γ ≤ α := (tileSaving_le_threeQuarters H.alpha_pos.le).trans (by linarith [H.alpha_pos])
  have hSave : γ ≤ 3 * tileEndpoint M m / 4 := by
    have he := (tileEndpoint_spec H).1
    exact (tileSaving_le_threeQuarters H.alpha_pos.le).trans (by linarith)
  have hMγ : M' ^ γ ≤ (2 * (k : ℝ)) := (Real.rpow_le_rpow_of_exponent_le hBase hSave).trans hDirect
  have hM1 : 1 ≤ M' ^ (2 - γ) := Real.one_le_rpow hBase (by linarith [H.alpha_lt_one])
  have hmM : (m : ℝ) * M' ≤ M' ^ (2 - γ) := by
    calc
      _ ≤ M' ^ (1 - α) * M' := mul_le_mul_of_nonneg_right H.density hPos.le
      _ = M' ^ (2 - α) := by
        rw [show M' ^ (2 - α) = M' ^ ((1 - α) + 1) by congr 1; ring, Real.rpow_add hPos, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hBase (by linarith)
  have hM2 : M' ^ (2 : ℕ) ≤ 2 * (k : ℝ) * M' ^ (2 - γ) := by
    calc
      _ = M' ^ (γ + (2 - γ)) := by rw [show γ + (2 - γ) = 2 by ring, ← Real.rpow_natCast]; norm_num
      _ = M' ^ γ * M' ^ (2 - γ) := Real.rpow_add hPos _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hMγ (Real.rpow_nonneg hPos.le _)
  have hCoeff : (1 : ℝ) + 3 * k ≤ tileLengthConstant k := by
    have hTen : (1 : ℕ) ≤ 10 ^ k := Nat.succ_le_of_lt (by positivity)
    unfold tileLengthConstant
    push_cast
    exact_mod_cast (show 1 + 3 * k ≤ 4 * k + 24 * 10 ^ k by omega)
  rw [tileFirstList_length, tileSecondList, List.length_map]
  push_cast
  have hLen : (out.1.length : ℝ) ≤ M' ^ (2 : ℕ) := by
    change (out.1.length : ℝ) ≤ (M : ℝ) ^ (2 : ℕ)
    exact_mod_cast hLength
  change 1 + (k : ℝ) * m * M' + out.1.length ≤ (tileLengthConstant k : ℝ) * M' ^ (2 - γ)
  calc
    _ = 1 + (k : ℝ) * (m * M') + out.1.length := by ring
    _ ≤ (1 + 3 * (k : ℝ)) * M' ^ (2 - γ) := by
      have hm := mul_le_mul_of_nonneg_left hmM (show (0 : ℝ) ≤ k by positivity)
      linarith [hLen.trans hM2]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (by positivity)

theorem tileRecursive_iff {k M m : ℕ} {α : ℝ} (H : Setup k M m α) :
    (2 * k) ^ 4 * m ^ 3 ≤ M ^ 3 ↔ (2 * (k : ℝ)) ≤ (M : ℝ) ^ (3 * tileEndpoint M m / 4) := by
  let B : ℝ := M
  let β := tileEndpoint M m
  have hB : 0 < B := by
    change (0 : ℝ) < (M : ℝ)
    exact_mod_cast H.rows_pos
  have hm : (0 : ℝ) < m := by exact_mod_cast H.addresses_pos
  have he : B ^ (1 - β) = (m : ℝ) := (tileEndpoint_spec H).2.2
  have hDiv : B ^ β = B / m := by
    calc
      _ = B ^ (1 - (1 - β)) := by congr 1; ring
      _ = B ^ (1 : ℝ) / B ^ (1 - β) := Real.rpow_sub hB _ _
      _ = _ := by rw [he, Real.rpow_one]
  have hPower : (B ^ (3 * β / 4)) ^ (4 : ℕ) = (B / m) ^ (3 : ℕ) := by
    calc
      _ = B ^ (3 * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, Nat.cast_ofNat]
        congr 1
        ring
      _ = (B ^ β) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, Nat.cast_ofNat]
        congr 1
        ring
      _ = _ := by rw [hDiv]
  change _ ↔ 2 * (k : ℝ) ≤ B ^ (3 * β / 4)
  rw [← pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2 : ℝ) * k) (Real.rpow_nonneg hB.le _) (by decide : 4 ≠ 0),
    hPower, div_pow, le_div_iff₀ (pow_pos hm _)]
  change _ ↔ (2 * (k : ℝ)) ^ (4 : ℕ) * (m : ℝ) ^ (3 : ℕ) ≤ (M : ℝ) ^ (3 : ℕ)
  exact_mod_cast Iff.rfl

theorem tileEndpoint_length_transfer {k M m : ℕ} {α : ℝ} (H : Setup k M m α) {len : ℕ}
    (hLen : (len : ℝ) ≤ tileLengthConstant k * (M : ℝ) ^ (2 - tileSaving k (tileEndpoint M m))) :
    (len : ℝ) ≤ tileLengthConstant k * (M : ℝ) ^ (2 - tileSaving k α) := by
  have hBase : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from H.rows_pos)
  have hSave := tileSaving_le (k := k) (tileEndpoint_spec H).1
  exact hLen.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hBase (sub_le_sub_left hSave 2)) (by positivity))

end Obfuscation.Bilinear

end
