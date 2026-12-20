module

public import Obfuscation.Defs.Bilinear.ConstructionSchedule
public import Obfuscation.Defs.FE1.SelectorForest

/-!
Provenance: new-here — `lem:selector-realization`.

The forest uses `4*L*D^2` weighted invocations with `P_p` bits.
The index-type cardinalities are `2*e*Z` shift bits, `3*Z` masks in the old
field and `L*D*(4*G+2*C)` matrix and column elements in the next field.
The tape offsets are in `def:instruction-list`. The stated list bound is
the paper's `32*L*D*Z`. The integer columns are computed from the public forest
shapes before the arrays and coins, with the inherited root maps and the
fixed extra-slot ordering. The earlier and later extra segments allow the
other active nodes' entries and the level's padding. Only those columns
issue keys, one for each component of each guess and payload bit.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear FE1

/-- `lem:selector-realization` states the counts and public quadratic forms for delegation. -/
def lem_selector_realization : Prop :=
  ∀ {k M m roots pBits : ℕ} {α : ℝ} (params : Setup k M m α),
  ¬ Direct M params.rounds_pos params.alpha_pos →
  ∀ (F : def_pairing) (κ : ℕ) (desc : Fin k → F.Desc κ),
  ∀ groupBounds : (∀ t, 4 * M < F.order κ (desc t) ∧ F.order κ (desc t) < 2 ^ pBits),
  ∀ (a : Fin roots → Addresses k M m),
    let s := constructionSchedule params.rounds_pos params.alpha_pos
    let ℓ₁ := F.elementLength .one κ
    let ℓ₂ := F.elementLength .two κ
    let W := selectorInvocationRule s M ℓ₁ ℓ₂
    ∀ hA : s.Admissible,
      let shapes := descentForestShape s a W pBits params.rounds_pos params.rows_pos hA
      ∀ (ν : Step k) (address : ForestAddress roots pBits) (sh : Shape M),
      (⟨ν.round, address, sh⟩ : ForestNodeShape k M roots pBits) ∈ shapes →
      ∀ active : 0 < privateSumCount s ν (a address.root) sh,
      ∀ (t nextLevel : Fin k), t.val = address.level → nextLevel.val = t.val + 1 →
        let r := s.r M ν
        let e := digitExponent r
        let D := digitBase r
        let L := selectorPayloadLength ℓ₁ ℓ₂
        let G := SelectorNodeGrid s ν (a address.root) sh
        let C := SelectorNodeMatching M s ν
        let nG := gridCount s ν (a address.root) sh
        let nC := matchingCount s ν M
        let Z := privateSumCount s ν (a address.root) sh
        let grids := selectorNodeGridOrder s ν (a address.root) sh
        let matchings := selectorNodeMatchingOrder M s ν
        let leftOrder := selectorLeftOrder F κ r grids matchings
        let rightOrder := selectorRightOrder F κ r grids matchings
        let outputOrder := selectorOutputOrder F κ r grids matchings
        let old := desc t
        let next := desc nextLevel
        (4 ^ e ≥ r + 1 ∧ (∀ e', 4 ^ e' ≥ r + 1 → e ≤ e') ∧
          D = 2 ^ e ∧ (selectorGuessOrder r).length = D ^ 2 ∧
          Fintype.card (SelectorPayloadBit F κ) = L ∧ L = 1 + 2 * (ℓ₂ + 2 * ℓ₁ + 3)) ∧
        (Fintype.card (Fin 2 × Fin 2) = 4 ∧ invocationCount s (a address.root) W ν sh = 4 * L * D ^ 2 ∧
          ∀ (tape : SelectorCoins F κ old next r G C)
            (invocation : SelectorInvocation F κ r),
            let W' := selectorWeightInvocation s ν (a address.root) sh tape
              (pBits := pBits) (groupBounds nextLevel).2 invocation
            let (guess, bit, out, inner) := invocation
            (∀ grid, (W'.grid grid).val = (tape.matrix bit grid guess.1 out inner).val ∧
              (W'.grid grid).val < 2 ^ pBits) ∧
            (∀ matching, (W'.matching matching).val = (tape.column bit matching guess.2 inner).val ∧
              (W'.matching matching).val < 2 ^ pBits)) ∧
        (grids.length = nG ∧ matchings.length = nC ∧ Z = nG * nC ∧
          Fintype.card ((G × C) × Fin 2 × Fin e) = 2 * e * Z ∧
          Fintype.card ((G × C) × Fin 3) = 3 * Z ∧
          Fintype.card (SelectorPayloadBit F κ × G × SelectorDigit r × Fin 2 × Fin 2) +
            Fintype.card (SelectorPayloadBit F κ × C × SelectorDigit r × Fin 2) =
              selectorWeightDrawCount L D nG nC ∧
          leftOrder.length + rightOrder.length ≤ 32 * L * D * Z) ∧
        outputOrder.length = selectorKeyColumnCount L D Z ∧
        ∀ (earlier₁ later₁ earlier₂ later₂ : ℕ),
          let lay := descentLevelLayout s shapes (address.level + 1)
          let maps := descentLevelAddresses s a shapes (address.level + 1)
          let hdiv := s.B_dvd_of_admissible M params.rows_pos hA ν
          let forms := selectorNodeColumn F κ s ν a shapes address sh hdiv earlier₁ later₁ earlier₂ later₂
          (∀ msk : QuadMasterKey F κ next (lay.firstCount m + (earlier₁ + (leftOrder.length + later₁)))
            (lay.secondCount s maps + (earlier₂ + (rightOrder.length + later₂))),
            (selectorNodeKeys msk grids matchings forms).length = selectorKeyColumnCount L D Z) ∧
          ∀ (X : Fin roots → Arrays k M m) (weights : ForestWeights s a W pBits),
          (∀ root, BitArrays (X root)) →
          ∀ (tape : SelectorCoins F κ old next r G C)
            (base : G × C → QuadOmitted F κ old) (row : Fin 2 → F.Scalar κ old),
          (∀ i, weights address ν sh i =
            selectorForestWeightInvocation s ν (a address.root) sh active tape (groupBounds nextLevel).2 i) →
          let forest := descentForest s a W weights params.rounds_pos params.rows_pos hA X
          ∃ same : forestPublicShape forest = shapes,
            let E := descentLevelStates forest shapes same (address.level + 1)
            ∀ (S : State M m ν.round (s.B M ν.round)) (hShape : S.shape = sh),
            (⟨ν.round, address, S⟩ : ForestNode s M m roots pBits) ∈ forest →
            ∀ (firstEarlier : Fin earlier₁ → F.Scalar κ next) (firstLater : Fin later₁ → F.Scalar κ next)
              (secondEarlier : Fin earlier₂ → F.Scalar κ next) (secondLater : Fin later₂ → F.Scalar κ next),
              let l₁ := selectorAppendValues (fun i => (lay.firstValue E i : F.Scalar κ next))
                firstEarlier leftOrder (selectorLeftValue tape base row) firstLater
              let l₂ := selectorAppendValues (fun i => (lay.secondValue s maps E i : F.Scalar κ next))
                secondEarlier rightOrder (selectorRightValue tape row) secondLater
              ∀ slot : SelectorOutputSlot F κ r G C,
                let (pair, guess, bit, out) := slot
                let sum := selectorNodePrivateSum s ν (a address.root) sh S hShape pair
                0 ≤ sum ∧ sum ≤ r ∧
                  (∃ hBound : sum.toNat < D ^ 2,
                    let digits := privateSumDigits r ⟨sum.toNat, hBound⟩
                    sum.toNat = D * digits.1.val + digits.2.val) ∧
                  quadValue l₁ l₂ (fun i => (forms slot i : F.Scalar κ next)) =
                    selectorOutput tape (base pair) row pair sum.toNat guess bit out

end Obfuscation.Statements

end
