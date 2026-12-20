module

public import Obfuscation.Lib.FE1.TerminalTapeCodec
public import Obfuscation.Lib.FE1.OrderSuffixDrawBound

/-!
Outside Lean: Mathlib's finite cardinality laws and natural multiplication
and sum identities.
Checks one plan-independent number of fair bits sufficient for the
terminal's quadratic words, selector placements and selector field words.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

theorem terminalSelectorCodec_width_le (F : def_pairing) (κ ellP : ℕ) (node : SelectionInstructions) :
    (terminalSelectorCodec F κ ellP node).width ≤ (ellP + 1) * selectorSuffixDrawCount F κ node := by
  let d := node.digitBase
  let l := SelectorPayloadLength F κ
  let g := node.triples
  let fresh := g * (d * d * (l * 2))
  have hm : Fintype.card (node.Omission × Fin 3) = g * 3 := by
    simp only [SelectionInstructions.Omission, g, SelectionInstructions.triples,
      Fintype.card_prod, Fintype.card_fin]
  have hf : Fintype.card (SelectorPlacedSlot F κ node) = fresh := Fintype.card_congr (terminalPlacedOrdinal F κ node)
    |>.trans (Fintype.card_fin _)
  have hDigit : node.digitWidth ≤ d := (Nat.lt_two_pow_self (n := node.digitWidth)).le
  have hd : 1 ≤ d := Nat.two_pow_pos _
  have hl : 1 ≤ l := by
    change 1 ≤ 1 + 2 * SelectorPayWidth F κ
    omega
  have hdL : d ≤ d * d * l := by
    calc
      d = d * 1 := by simp
      _ ≤ d * d := Nat.mul_le_mul_left _ hd
      _ = (d * d) * 1 := by simp
      _ ≤ (d * d) * l := Nat.mul_le_mul_left _ hl
  have hShift : g * 2 * node.digitWidth ≤ fresh := by
    calc
      g * 2 * node.digitWidth = g * (node.digitWidth * 2) := by ring
      _ ≤ g * ((d * d * l) * 2) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (hDigit.trans hdL))
      _ = fresh := by unfold fresh; ring
  unfold selectorSuffixDrawCount
  rw [hm, hf]
  change g * 2 * node.digitWidth + (g * 3 * ellP + fresh * ellP) ≤ (ellP + 1) * (g * 3 + fresh)
  calc
    _ ≤ (g * 3 + fresh) + (g * 3 * ellP + fresh * ellP) :=
      Nat.add_le_add_right (hShift.trans (Nat.le_add_left _ _)) _
    _ = _ := by ring

theorem terminalSelectorsCodec_width_le (F : def_pairing) (κ ellP : ℕ) (nodes : List SelectionInstructions) :
    (terminalSelectorsCodec F κ ellP nodes).width ≤ (ellP + 1) * selectorSuffixLevelDraws F κ nodes := by
  induction nodes with
  | nil => exact Nat.zero_le _
  | cons node nodes ih =>
    change (terminalSelectorCodec F κ ellP node).width + (terminalSelectorsCodec F κ ellP nodes).width ≤
      (ellP + 1) * (selectorSuffixDrawCount F κ node + selectorSuffixLevelDraws F κ nodes)
    rw [Nat.mul_add]
    exact Nat.add_le_add (terminalSelectorCodec_width_le F κ ellP node) ih

namespace SetupPlan

variable {C : Configuration} {I : Instance} {o : ℕ} (S : SetupPlan C I o)

theorem terminalSuffixLevelCodec_width_le (t : Fin C.levels) :
    (S.terminalSuffixLevelCodec t).width ≤ (C.scalarTapeWidth I + 1) * S.orderSuffixLevelDraws t := by
  let F := C.pairing
  let ellP := C.scalarTapeWidth I
  let count := 9 + 9 * (S.plan.firstWidth t + S.plan.secondWidth t)
  change (terminalSelectorsCodec F (C.groupIndex I) ellP (S.plan.instructions.incoming t)).width +
      count * ellP ≤ (ellP + 1) *
      (selectorSuffixLevelDraws F (C.groupIndex I) (S.plan.instructions.incoming t) + count)
  rw [Nat.mul_add, Nat.mul_comm count ellP]
  exact Nat.add_le_add (terminalSelectorsCodec_width_le _ _ _ _)
    (Nat.mul_le_mul_right count (Nat.le_succ ellP))

theorem terminalSuffixCodec_width_le (levels : List (Fin C.levels)) :
    (S.terminalSuffixCodec levels).width ≤ (C.scalarTapeWidth I + 1) * (levels.map S.orderSuffixLevelDraws).sum := by
  induction levels with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    change (S.terminalSuffixLevelCodec t).width + (S.terminalSuffixCodec ts).width ≤
      (C.scalarTapeWidth I + 1) * (S.orderSuffixLevelDraws t + (ts.map S.orderSuffixLevelDraws).sum)
    rw [Nat.mul_add]
    exact Nat.add_le_add (S.terminalSuffixLevelCodec_width_le t) ih

theorem terminalTapeCodec_width_le :
    S.terminalTapeCodec.width ≤ (C.scalarTapeWidth I + 1) * S.orderTerminalDraws := by
  change S.orderRootDraws * C.scalarTapeWidth I + (S.terminalSuffixCodec S.orderLaterLevels).width ≤
    (C.scalarTapeWidth I + 1) * (S.orderRootDraws + (S.orderLaterLevels.map S.orderSuffixLevelDraws).sum)
  rw [Nat.mul_add, Nat.mul_comm S.orderRootDraws (C.scalarTapeWidth I)]
  exact Nat.add_le_add (Nat.mul_le_mul_right S.orderRootDraws (Nat.le_succ _))
    (S.terminalSuffixCodec_width_le S.orderLaterLevels)

end SetupPlan

end Obfuscation.FE1

end
