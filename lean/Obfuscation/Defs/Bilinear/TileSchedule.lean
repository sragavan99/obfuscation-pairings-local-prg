module

public import Obfuscation.Defs.Bilinear.Schedule

/-!
Provenance: new-here — `lem:tile-schedule` and `cor:tile`.

Round indices start at zero. We keep the auxiliary exponent ρ at the final
round for the geometric sum. The general schedule's cap uses only the
nonfinal exponents. Its saving field is ρ₁/2, as allowed by the paper.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

open scoped BigOperators

/-- The warm-up grid exponent α · 512^(1−ν) / 16. -/
def tileBeta {k : ℕ} (α : ℝ) (ν : Fin k) : ℝ :=
  α / (16 * (512 : ℝ) ^ ν.val)

/-- The warm-up matching exponent βₖ · 4^(ν−k) / 1024, also at the last round. -/
def tileRho {k : ℕ} (hk : 0 < k) (α : ℝ) (ν : Fin k) : ℝ :=
  tileBeta α (lastRound hk) / (1024 * (4 : ℝ) ^ (k - 1 - ν.val))

def tileRhoBefore {k : ℕ} (hk : 0 < k) (α : ℝ) (ν : Fin k) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin k => u < ν), tileRho hk α u

/-- The power saving c in the warm-up bound. -/
def tileSaving (k : ℕ) (α : ℝ) : ℝ :=
  α / (2 : ℝ) ^ (11 * k + 4)

def tileSchedule {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α) : Schedule k where
  beta := tileBeta α
  rho ν := tileRho hk α ν.round
  gamma := tileRho hk α (firstRound hk) / 2
  beta_nonneg ν := by
    unfold tileBeta
    positivity
  rho_nonneg ν := by
    unfold tileRho tileBeta
    positivity
  gamma_pos := by
    unfold tileRho tileBeta
    positivity

/-- The combined list length coefficient A_{k,α}. -/
def tileLengthConstant (k : ℕ) : ℕ := 4 * k + 24 * 10 ^ k

end Obfuscation.Bilinear

end
