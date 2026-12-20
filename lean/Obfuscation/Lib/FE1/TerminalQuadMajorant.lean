module

public import Obfuscation.Lib.FE1.TerminalQuadCircuit
public import Obfuscation.Lib.FE1.OrderTerminalSize

/-!
Outside Lean: Mathlib's polynomial evaluation laws and monotonicity of
natural arithmetic.
Checks that the live quadratic dispatch has one polynomial gate bound in
the public dimensions and supplied input circuit costs.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Polynomial

/-- Substitute a common public bound for the finite shape and group word widths. -/
def terminalQuadGateMajorant {R : Type*} [Semiring R] (b guard forms powers tape : R) : R :=
  let unit := b + 1024 * (b + 1) ^ 4
  let draw := tape + b + (b + b * (22 * (b + 1) + 3))
  let g := unit + forms + powers + draw
  let key := 3 * (((2 * b + 2 * b) * (6 * (b * b) + 4) + 6 * (b * b) + 7) * g) + 220 * g
  let result := 1 + orderQuadWordMajorant b
  let sim := 31 * g + (1 + ((6 + 8 * b + 6 * b) * (3 * g) +
    (b * 3 * key + (3 + 3 * b + 3 * b) * (3 * g)))) + 4 * result
  (b + 1) ^ 3 * (guard + sim + 4 * result)

theorem terminalQuadResultWidth_le_majorant (F : def_pairing) {κ u v q b : ℕ}
    (hu : u ≤ b) (hv : v ≤ b) (hq : q ≤ b)
    (hDesc : F.descriptionLength κ ≤ b) (hGroup : ∀ s, F.elementLength s κ ≤ b) :
    terminalQuadResultWidth F κ u v q ≤ 1 + orderQuadWordMajorant b := by
  dsimp only [terminalQuadResultWidth, quadViewLength, quadPublicKeyLength,
    quadCiphertextLength, groupMatrixLength, orderQuadWordMajorant]
  gcongr <;> exact hGroup _

set_option maxHeartbeats 900000 in
theorem terminalQuadGateBound_le_majorant (F : def_pairing) {κ u v q w b : ℕ}
    (hu : u ≤ b) (hv : v ≤ b) (hq : q ≤ b) (hw : w ≤ b)
    (hDesc : F.descriptionLength κ ≤ b) (hGroup : ∀ s, F.elementLength s κ ≤ b)
    (hScalar : F.scalarLength κ ≤ b) (hGate : F.gateBound κ ≤ b)
    {guard forms powers tape : ℕ} :
    terminalQuadGateBound F κ u v q w guard forms powers tape ≤
      terminalQuadGateMajorant b guard forms powers tape := by
  have factors : (u + 1) * ((v + 1) * (q + 1)) ≤ (b + 1) ^ 3 := by
    calc
      _ ≤ (b + 1) * ((b + 1) * (b + 1)) :=
        Nat.mul_le_mul (Nat.add_le_add_right hu 1)
          (Nat.mul_le_mul (Nat.add_le_add_right hv 1) (Nat.add_le_add_right hq 1))
      _ = _ := by ring
  have hResult := terminalQuadResultWidth_le_majorant F hu hv hq hDesc hGroup
  dsimp only [terminalQuadGateBound, terminalQuadGateMajorant]
  apply Nat.mul_le_mul factors
  apply Nat.add_le_add _ (Nat.mul_le_mul_left 4 hResult)
  apply Nat.add_le_add_left
  dsimp only [quadSimulatorGates, quadSimulatorKeyGates, quadProcessorUnit, quadViewLength,
    quadPublicKeyLength, quadCiphertextLength, groupMatrixLength, orderQuadWordMajorant]
  gcongr <;> exact hGroup _

/-- Majorizing the public parameters by polynomials gives one polynomial bound before the instance. -/
theorem eval_terminalQuadGateMajorant (Y : ℕ) (b guard forms powers tape : Polynomial ℕ) :
    (terminalQuadGateMajorant b guard forms powers tape).eval Y =
      terminalQuadGateMajorant (b.eval Y) (guard.eval Y) (forms.eval Y) (powers.eval Y) (tape.eval Y) := by
  simp only [terminalQuadGateMajorant, orderQuadWordMajorant, eval_add, eval_mul, eval_pow,
    eval_ofNat, eval_one]

end Obfuscation.FE1

end
