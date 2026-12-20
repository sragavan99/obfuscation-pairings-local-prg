module

public import Obfuscation.Defs.Bilinear.ConstructionInputs

/-!
Provenance: new-here — `lem:history-rows`.

Lean identifies the rows of each retained child history using the public
parent history and slot from the actual child construction. Row groups use
the node's root maps. Before the last round the charge counts the two
constants. The last round also charges the multipliers.
-/

@[expose] public noncomputable section

namespace Obfuscation.Bilinear

/-- A child history at one slot has that slot's row from every parent group. -/
def ChildHistoryRows {M m B : ℕ} (sh : Shape M) (a : Fin M → Fin m)
    (child : Shape M) (origin : child.History → sh.History × Fin B) : Prop :=
  ∀ h : child.History,
    let loc := origin h
    let groups := rowGroups sh a B loc.1
    child.rows h = groups.image (fun g => (g.row loc.2).val) ∧
      (child.rows h).card = groups.card ∧
      (↑(sh.rows loc.1).card : ℝ) / (B : ℝ) - (m : ℝ) ≤ (groups.card : ℝ)

def ConstructionHistoryBounds {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α)
    (F : List c.Node) : Prop :=
  ∀ node ∈ F,
    let s := c.schedule
    let a := c.rootAddresses node.address.root
    let ν := node.round
    let sh := node.state.shape
    let B := s.B M ν
    let N := (node.state.cellCount : ℝ)
    let pi := (s.pi M ν : ℝ)
    let remainingRows := (M : ℝ) - (s.populationLoss M m ν : ℝ)
    ((∀ h : sh.History, remainingRows ≤ (sh.rows h).card * pi) ∧
      (M : ℝ) / 2 ≤ remainingRows ∧ pi ≤ (M : ℝ) ^ (s.betaBefore ν)) ∧
    (∀ step : Step k, ν = step.round →
      (∀ h : sh.History, (rowGroups sh (a ν) B h).Nonempty) ∧
      ChildHistoryRows sh (a step.round) (crossShape s step a sh)
        (crossHistoryParent s step a sh) ∧
      (0 < invocationCount s a c.invocationRule step sh →
        ChildHistoryRows sh (a step.round) (weightedShape s step a sh)
          (weightedHistoryParent s step a sh)) ∧
      (leftoverCount s step a sh : ℝ) ≤
        2 * (M : ℝ) ^ (-(α - s.betaBefore step.next)) * N) ∧
    (let saving := (M : ℝ) ^ (-(α - s.betaBefore ν)) * N
     (tableCount sh ν m B : ℝ) ≤ 2 * (↑(k - ν.val) : ℝ) * saving ∧
     2 * (↑(k - ν.val) : ℝ) * saving ≤ 2 * (k : ℝ) * saving) ∧
    (2 : ℝ) + (if ν = lastRound c.setup.rounds_pos then sh.rowBucketCount else 0) ≤ 3 * N / B

end Obfuscation.Bilinear

namespace Obfuscation.Statements

open Obfuscation.Bilinear

/-- `lem:history-rows` bounds populations and storage, including rows of both child kinds. -/
def lem_history_rows : Prop :=
  ∀ {k M m : ℕ} {α : ℝ} (c : ConstructionInputs k M m α), ¬ c.direct →
    ∃ hA : c.schedule.Admissible,
      ∀ (X : c.RootArrays) (weights : c.Weights), c.BitRoots X →
        ConstructionHistoryBounds c (c.forest hA X weights)

end Obfuscation.Statements

end
