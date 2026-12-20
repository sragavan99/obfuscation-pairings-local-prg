module

public import Obfuscation.Lib.FE1.TerminalLiveSelectorCoefficient
public import Obfuscation.Lib.FE1.TerminalSuffixFormsCircuit

/-!
Outside Lean: cslib's `length_encProd` and unary encoding, and Mathlib's
polynomial evaluation. Checks a uniform scalar coefficient circuit
reserve for the live terminal suffix at every admissible instance.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Encoding Turing.MultiTapeTM Polynomial

variable {C : Configuration} {I : Instance}

private theorem terminalLiveSelectorAdvice_length_le (hk : 0 < C.levels) {a b q i j : ℕ}
    (h : TerminalSharedMajorant C I a) (hq : q ≤ b) (hi : i ≤ b) (hj : j ≤ b) :
    (TerminalLiveSelectorAdviceEncoding (terminalLiveSelectorAdvice C I hk q i j)).length ≤
      16 * (1 + a + b) := by
  have hLayout := h.layoutAdvice hk
  have hLevel := h.liveLevelAdvice hk
  have hWired := h.wired
  have hOrder := h.toTerminalAdviceDimensions.orderBits
  simp only [length_encProd, encUnary_apply, List.length_replicate] at hLayout hLevel
  simp only [TerminalLiveSelectorAdviceEncoding, terminalLiveSelectorAdvice,
    TerminalWiredLayoutAdviceEncoding, length_encProd, encUnary_apply, List.length_replicate]
  omega

set_option maxHeartbeats 750000 in
theorem exists_terminalLiveSelectorReserve (C : Configuration) (valid : C.Valid)
    (dimensions shared : Polynomial ℕ)
    (hShared : ∀ I, C.ValidInstance I →
      TerminalSharedMajorant C I (shared.eval (I.innerY C.generator C.compression C.constants))) :
    ∃ formReserve : Polynomial ℕ, ∀ I, C.ValidInstance I →
      let Y := I.innerY C.generator C.compression C.constants
      ∀ {o : ℕ} (seed : SetupPlan C I o) (coin : TerminalPaddedCoin C I seed.hk),
      let b := dimensions.eval Y
      ∀ bounds : ∀ p, TerminalSuffixFits (seed.terminalPlanOn coin p) b b b,
        TerminalSuffixFormsComputes seed coin b (formReserve.eval Y) bounds := by
  let adviceReserve : Polynomial ℕ := 16 * (1 + shared + dimensions)
  apply exists_terminalSuffixFormsReserve_of_machine C valid dimensions shared adviceReserve hShared
    (fun i => terminalLiveSelectorCoefficient C.levels i.val)
    (fun i => terminalLiveSelectorCoefficient_polyTime C.levels i.val)
    (terminalLiveSelectorAdvice C)
  · intro I shape hk q i j Y hq hi hj
    simp only [adviceReserve, eval_mul, eval_add, eval_one, eval_ofNat]
    exact terminalLiveSelectorAdvice_length_le hk (hShared I shape) hq.le hi.le hj.le
  · intro I _ o seed coin suffix p S t q i j
    exact S.terminalLiveSelectorCoefficient_eq p.val rfl rfl suffix q i j

end Obfuscation.FE1

end
