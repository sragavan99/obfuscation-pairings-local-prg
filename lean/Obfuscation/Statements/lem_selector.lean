module

public import Obfuscation.Defs.FE1.SelectorHybrid

/-!
Provenance: new-here — `lem:selector` and `lem:bilateral-width`.
The width comparison uses the two-source rank-two game from the preliminaries,
with the source-two projection of `lem:bilateral-width`.

The grid and matching types index one node at the preceding level. The
repair bound is conditional on the supplied description. The same
statistical link in the complete view incurs its mean over the setup law.
The group is drawn with its ordinary marginal in every comparison. The
postprocessing cannot read this node's shifts, matrices or columns, except
through the powers of the selection outputs. Letting the auxiliary data
include the masks broadens the statement's applicability. The paper lists the
masks among the independent draws, and `lem:order` uses their independence
for a separate identity. The last law uses the written masked shares.
Each comparison binds one common kernel to both challenge laws, leaving size
and gap unrestricted. `widthComparison_iff_processMixture` gives the equivalent
circuit-mixture form. The proof of `lem:fe-selective` constructs its own
size-bounded reductions and charges their bounded draws.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1
open scoped Cslib.Probability.PMF

/-- `lem:selector` switches one node from repaired weights to uniform payload placement. -/
def lem_selector : Prop :=
  ∀ (F : def_pairing) (κ k M r n : ℕ) (level : Fin k)
    (G C A : Type) [Fintype G] [Fintype C]
    (aux : F.Desc κ → PMF (SelectorData F κ r G C A))
    (run : SelectorProcessor F κ r n G C A),
    0 < level.val → 0 < Fintype.card G * Fintype.card C → 0 < r → r ≤ M →
    (∀ d ∈ (F.setup κ).support, 4 * M < F.order κ d) →
    (∀ d ∈ (F.setup κ).support, ∀ data ∈ (aux d).support, ∀ pair, (data.sum pair).val ≤ r) →
    let D := Bilinear.digitBase r
    let L := SelectorPayloadLength F κ
    let repairCost := fun d =>
      (selectorRepairCharge L (Fintype.card G) (Fintype.card C) D (F.order κ d) : ℝ)
    let count := selectorComparisonCount L (Fintype.card G) D
    (∀ d ∈ (F.setup κ).support,
      dist (selectorGivenGroup aux run selectorRepairedPowers d)
        (selectorGivenGroup aux run (fun next data => selectorRowsPowers next data 0) d) ≤
        repairCost d) ∧
    dist (selectorRepairedView aux run) (selectorRowsView aux run 0) ≤ groupAverage F κ repairCost ∧
    (∀ i : Fin count,
      WidthComparison F κ (Fintype.card C * D) (some .two)
        (selectorRowsView aux run i.val) (selectorRowsView aux run (i.val + 1))) ∧
    selectorRowsView aux run count = selectorSimulatedView aux run

end Obfuscation.Statements

end
