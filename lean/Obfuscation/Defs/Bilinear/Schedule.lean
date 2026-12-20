module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.NormNum

/-!
Provenance: new-here — `def:schedule-general`, `def:schedule` and `lem:layer`.

Round indices start at zero. Matching exponents have a separate index of length
k − 1, so there is no matching at the last round. The natural floor agrees with
the integer floor for the nonnegative exponents and log of every allowed M.
The paper uses conditions (A), (R) and (T). The construction schedule
equates the crossing and matching exponents.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

/-- An index for a round that has a successor. -/
abbrev Step (k : ℕ) := Fin (k - 1)

def Step.round {k : ℕ} (ν : Step k) : Fin k :=
  ⟨ν.val, by have := ν.isLt; omega⟩

def Step.next {k : ℕ} (ν : Step k) : Fin k :=
  ⟨ν.val + 1, by have := ν.isLt; omega⟩

def firstRound {k : ℕ} (hk : 0 < k) : Fin k :=
  ⟨0, hk⟩

def lastRound {k : ℕ} (hk : 0 < k) : Fin k :=
  ⟨k - 1, by omega⟩

/-- The indices of the factors at and after a state's round. -/
abbrev Remaining {k : ℕ} (ν : Fin k) := {q : Fin k // ν ≤ q}

/-- The indices of the factors strictly before a state's round. -/
abbrev Past {k : ℕ} (ν : Fin k) := {q : Fin k // q < ν}

def Step.remaining {k : ℕ} (ν : Step k) (q : Remaining ν.next) : Remaining ν.round :=
  ⟨q.val, by
    have h : ν.val + 1 ≤ q.val.val := q.property
    exact Nat.le_trans (Nat.le_succ ν.val) h⟩

/-- The dimensions and density in the setup of §6. -/
structure Setup (k M m : ℕ) (α : ℝ) : Prop where
  rounds_pos : 0 < k
  rows_pos : 0 < M
  addresses_pos : 0 < m
  alpha_pos : 0 < α
  alpha_lt_one : α < 1
  density : (m : ℝ) ≤ (M : ℝ) ^ (1 - α)

structure Schedule (k : ℕ) where
  beta : Fin k → ℝ
  rho : Step k → ℝ
  gamma : ℝ
  beta_nonneg : ∀ ν, 0 ≤ beta ν
  rho_nonneg : ∀ ν, 0 ≤ rho ν
  gamma_pos : 0 < gamma

namespace Schedule

variable {k : ℕ} (s : Schedule k)

/-- The grid side is a power of two. -/
def B (M : ℕ) (ν : Fin k) : ℕ :=
  2 ^ ⌊s.beta ν * Real.logb 2 M⌋₊

/-- The maximum size of a matching in a nonfinal round. -/
def r (M : ℕ) (ν : Step k) : ℕ :=
  2 ^ ⌊s.rho ν * Real.logb 2 M⌋₊

theorem B_pos (M : ℕ) (ν : Fin k) : 0 < s.B M ν := by
  exact pow_pos (by decide) _

theorem r_pos (M : ℕ) (ν : Step k) : 0 < s.r M ν := by
  exact pow_pos (by decide) _

def pi (M : ℕ) (ν : Fin k) : ℕ :=
  ∏ u ∈ Finset.univ.filter (fun u : Fin k => u < ν), s.B M u

/-- The accumulated row loss in the population condition. -/
def populationLoss (M m : ℕ) (ν : Fin k) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun u : Step k => u.round < ν), m * s.pi M u.next

def betaBefore (ν : Fin k) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin k => u < ν), s.beta u

def rhoBar (ν : Step k) : ℝ :=
  max (s.rho ν) (s.beta ν.next - s.beta ν.round / 64)

def rhoBarBefore (ν : Fin k) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : Step k => u.round < ν), s.rhoBar u

def gammaAt (ν : Fin k) : ℝ :=
  s.gamma + s.rhoBarBefore ν

/-- Condition (A). -/
def Admissible : Prop :=
  (∀ ν : Fin k, ν.val = 0 → s.beta ν ≤ 1) ∧
  (∀ ν : Step k, s.beta ν.next ≤ s.beta ν.round ∧ s.rho ν ≤ 1)

theorem B_dvd_of_admissible (M : ℕ) (hM : 0 < M) (hA : s.Admissible) (ν : Step k) :
    s.B M ν.next ∣ s.B M ν.round := by
  have hLog : 0 ≤ Real.logb 2 M :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
  exact pow_dvd_pow 2 (Nat.floor_mono (mul_le_mul_of_nonneg_right (hA.2 ν).1 hLog))

theorem B_first_le (M : ℕ) (hM : 0 < M) (hA : s.Admissible) (hk : 0 < k) :
    s.B M (firstRound hk) ≤ M := by
  have hLog : 0 ≤ Real.logb 2 M :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
  have hFloor := Nat.floor_le (mul_nonneg (s.beta_nonneg (firstRound hk)) hLog)
  have hβ := mul_le_mul_of_nonneg_right (hA.1 (firstRound hk) rfl) hLog
  simp only [one_mul] at hβ
  change (2 : ℕ) ^ _ ≤ M
  have hPow : (2 : ℝ) ^ (⌊s.beta (firstRound hk) * Real.logb 2 M⌋₊ : ℝ) ≤ M :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hFloor.trans hβ)).trans_eq
      (Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hM))
  rw [Real.rpow_natCast] at hPow
  exact_mod_cast hPow

/-- Condition (R). -/
def Populated (M m : ℕ) (hk : 0 < k) : Prop :=
  (k : ℝ) * m * s.pi M (lastRound hk) ≤ (M : ℝ) / 2

/-- Condition (T). -/
def ChargeBound (α : ℝ) (hk : 0 < k) : Prop :=
  (∀ ν : Step k,
    s.gammaAt ν.round ≤ min (α - s.betaBefore ν.next)
      (min (s.beta ν.round / 128)
        (min (7 * s.beta ν.round / 128 - s.rho ν / 2) (s.rho ν / 2)))) ∧
  s.gammaAt (lastRound hk) ≤ min (α - s.betaBefore (lastRound hk)) (s.beta (lastRound hk))

end Schedule

end Obfuscation.Bilinear

end
