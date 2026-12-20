module

public import Obfuscation.Lib.FE1.TerminalSelectorLive
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
Checks a single polynomial bound for the selector's packed input width and
group evaluation cost in the public parameters and Boolean reader cost.
Outside Lean: Mathlib's polynomial evaluation laws and monotonicity of
natural addition, multiplication and powers.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Polynomial

/-- Bound the packed reader output when field words and group elements have width at most `b`. -/
def terminalSelectorWordMajorant {R : Type*} [Semiring R] (b : R) : R :=
  b + (b + b) + ((b + (b + (b + b))) + (1 + (1 + (1 + 2 * (b + 2 * b + 3)))))

/-- Bound the branch computation, including all six old draws and the new draw. -/
def terminalSelectorGateMajorant {R : Type*} [Semiring R] (b reader : R) : R :=
  let unit := b + 1024 * (b + 1) ^ 4
  let draw := reader + b + (b + b * (22 * (b + 1) + 3))
  let shape := (b + 1) * (3 * (b + 1) + 1)
  let payload := 3 * reader + 6 * draw + 18 * unit + 2 * (shape + 2 * shape)
  (1 + 2 * (b + 2 * b + 3)) * (reader + payload + 4) + draw + 2 * reader + 6 * unit + 12 * b

theorem terminalSelectorWordWidth_le_majorant (F : def_pairing) {κ ell b : ℕ}
    (hEll : ell ≤ b) (hElement : ∀ s, F.elementLength s κ ≤ b) :
    terminalSelectorWordWidth F κ ell ≤ terminalSelectorWordMajorant b := by
  dsimp only [terminalSelectorWordWidth, terminalSelectorWordMajorant, SelectorPayloadLength,
    SelectorPayWidth, selectorPayloadLength, selectorPayWidth, Bilinear.payloadLength, Bilinear.payloadShareLength]
  gcongr <;> exact hElement _

theorem terminalSelectorColumnCost_le_majorant (F : def_pairing) {κ ell b reader limit : ℕ}
    (hEll : ell ≤ b) (hScalar : F.scalarLength κ ≤ b) (hGate : F.gateBound κ ≤ b)
    (hElement : ∀ s, F.elementLength s κ ≤ b) (hReader : reader ≤ limit) :
    terminalSelectorColumnCost F κ ell reader reader reader ≤ terminalSelectorGateMajorant b limit := by
  dsimp only [terminalSelectorColumnCost, terminalSelectorGateMajorant, terminalSelectorPayloadCost,
    terminalSelectorDrawCost, quadProcessorUnit, selectorWriteShareCost, SelectorPayloadLength,
    SelectorPayWidth, selectorPayloadLength, selectorPayWidth, Bilinear.payloadLength, Bilinear.payloadShareLength]
  gcongr <;> exact hElement _

theorem eval_terminalSelectorWordMajorant (Y : ℕ) (b : Polynomial ℕ) :
    (terminalSelectorWordMajorant b).eval Y = terminalSelectorWordMajorant (b.eval Y) := by
  simp only [terminalSelectorWordMajorant, eval_add, eval_mul, eval_ofNat, eval_one]

theorem eval_terminalSelectorGateMajorant (Y : ℕ) (b reader : Polynomial ℕ) :
    (terminalSelectorGateMajorant b reader).eval Y = terminalSelectorGateMajorant (b.eval Y) (reader.eval Y) := by
  simp only [terminalSelectorGateMajorant, eval_add, eval_mul, eval_pow, eval_ofNat, eval_one]

end Obfuscation.FE1

end
