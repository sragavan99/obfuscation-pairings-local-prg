module

public import Obfuscation.Lib.FE1.TerminalLayoutAdviceBounds
public import Obfuscation.Lib.FE1.TerminalPaddedLaw
import Obfuscation.Lib.FE1.SelectiveReserveFloor

/-!
Outside Lean: Mathlib's polynomial evaluation and natural product
monotonicity. Checks a common polynomial bound for the terminal tape,
wired input, matrix dimensions, and both live layout advice words.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Polynomial

structure TerminalSharedMajorant (C : Configuration) (I : Instance) (b : ℕ) : Prop
    extends TerminalAdviceDimensions C I b where
  tape : ∀ hk : 0 < C.levels, C.terminalPaddedWidth I hk ≤ b
  layoutAdvice : ∀ hk : 0 < C.levels,
    (TerminalLayoutAdviceEncoding (terminalLayoutAdvice C I hk)).length ≤ b
  liveLevelAdvice : ∀ hk : 0 < C.levels,
    (TerminalLiveLevelAdviceEncoding (terminalLiveLevelAdvice C I hk)).length ≤ b

theorem exists_terminalSharedMajorant (C : Configuration) (valid : C.Valid) :
    ∃ b : Polynomial ℕ, ∀ I, C.ValidInstance I →
      TerminalSharedMajorant C I (b.eval (I.innerY C.generator C.compression C.constants)) := by
  obtain ⟨base, hBase⟩ := exists_terminalAdviceDimensions C valid
  obtain ⟨field, hField⟩ := exists_selectiveReserveFloor C valid
  obtain ⟨layout, forest, hLayout⟩ := exists_terminalLayoutAdviceBounds C valid
  let b := base + (base + 1) * field + layout + forest
  refine ⟨b, fun I shape => ?_⟩
  let Y := I.innerY C.generator C.compression C.constants
  have hd := hBase I shape
  have hb : b.eval Y = base.eval Y + (base.eval Y + 1) * field.eval Y + layout.eval Y + forest.eval Y := by
    simp only [b, eval_add, eval_mul, eval_one]
  have hle : base.eval Y ≤ b.eval Y := by rw [hb]; omega
  refine ⟨⟨hd.unit.trans hle, hd.side.trans hle, hd.wired.trans hle, hd.columns.trans hle⟩,
    ?_, ?_, ?_⟩
  · intro hk
    have h := hField I shape
    change 16 * (1 + (C.securityCounts I hk).twoSidedComparisons + (C.securityCounts I hk).fieldOperationBound) ≤
      field.eval Y at h
    have hf : (C.securityCounts I hk).fieldOperationBound ≤ field.eval Y := by omega
    have hs := hd.raw
    change C.scalarTapeWidth I ≤ base.eval Y at hs
    refine (Nat.mul_le_mul (Nat.add_le_add_right hs 1) hf).trans ?_
    rw [hb]
    omega
  · intro hk
    have hl : layout.eval Y ≤ b.eval Y := by rw [hb]; omega
    exact (hLayout I shape hk).1.trans hl
  · intro hk
    have hl : forest.eval Y ≤ b.eval Y := by rw [hb]; omega
    exact (hLayout I shape hk).2.trans hl

end Obfuscation.FE1

end
