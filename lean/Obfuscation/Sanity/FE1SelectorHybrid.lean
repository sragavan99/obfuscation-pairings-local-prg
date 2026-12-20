module

public import Obfuscation.Statements.lem_selector

/-!
The final component of the selector chain is an exact equality at the full
row count. The 112 rows in the example include both matrix rows at each
high-digit guess. The preceding boundary uses ordinal 111.
-/

open Obfuscation Obfuscation.FE1

example : selectorComparisonCount 7 2 4 = 112 ∧
    selectorRowOrdinal (6 : Fin 7) (1 : Fin 2) (3 : Fin 4) (1 : Fin 2) = 111 := by
  decide

open scoped NNReal Cslib.Probability.PMF

/-- Two grids, three matchings and a base-four selector distinguish the repair and width counts. -/
example (h : Statements.lem_selector) (F : def_pairing) (κ : ℕ) (A : Type)
    (aux : F.Desc κ → PMF (SelectorData F κ 6 (Fin 2) (Fin 3) A))
    (run : SelectorProcessor F κ 6 5 (Fin 2) (Fin 3) A)
    (order : ∀ d ∈ (F.setup κ).support, 32 < F.order κ d)
    (sums : ∀ d ∈ (F.setup κ).support, ∀ data ∈ (aux d).support, ∀ pair,
      (data.sum pair).val ≤ 6) :
    let L := SelectorPayloadLength F κ
    let repairCost := fun d =>
      ((((L * 7 * 4 : ℕ) : ℝ≥0) / (F.order κ d : ℝ≥0)) : ℝ)
    (∀ d ∈ (F.setup κ).support,
      dist (selectorGivenGroup aux run selectorRepairedPowers d)
        (selectorGivenGroup aux run (fun next data => selectorRowsPowers next data 0) d) ≤
        repairCost d) ∧
    dist (selectorRepairedView aux run) (selectorRowsView aux run 0) ≤ groupAverage F κ repairCost ∧
    (∀ i : Fin (2 * L * 2 * 4),
      WidthComparison F κ 12 (some .two)
        (selectorRowsView aux run i.val) (selectorRowsView aux run (i.val + 1))) ∧
    selectorRowsView aux run (2 * L * 2 * 4) = selectorSimulatedView aux run := by
  have bounds := h F κ 2 8 6 5 1 (Fin 2) (Fin 3) A aux run
    (by decide) (by simp) (by decide) (by decide) order sums
  exact ⟨fun d hd => bounds.1 d hd, bounds.2.1, fun i => bounds.2.2.1 i, bounds.2.2.2⟩
