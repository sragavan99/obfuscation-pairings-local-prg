module

public import Obfuscation.Defs.Pairing
public import Obfuscation.Defs.SPRG.Hypothesis

/-!
Provenance: new-here — the pairing implementation hypotheses in `def:pairing-group` and `thm:main`.

The pairing object supplies the laws, validity, encodings and circuit operations.
A bounded fair-tape circuit realizes its exact setup law and has a valid description
on every tape. One polynomial bounds the sizes of setup and the operations and the
encoding lengths, and unary inputs suffice to print the circuits uniformly.
For κ ≥ κ_min all generated groups have orders with c_p κ ≤ log₂ p ≤ C_p κ.
The Lean witnesses are rational c_p ∈ (0, 1] and integer C_p ≥ 1.

Lean states these conditions on `def_pairing`. The order conditions refer
to actual group orders. The target encoding length obeys its polynomial bound.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

open Turing.MultiTapeTM

structure PairingImplementation (F : def_pairing) where
  lowerOrderCoefficient : ℚ
  upperOrderCoefficient : ℕ
  orderOnset : ℕ
  resources : Polynomial ℕ
  setupCircuit : ∀ κ, def_algo 0 (F.descriptionLength κ)
  setupDescription : ∀ κ, def_bits (setupCircuit κ).coins → F.Desc κ

/-- Encode the publicly specified circuits for a group's side in operation order. -/
def operationWords (F : def_pairing) (κ : ℕ) (side : PairingSide) : List (List Bool) :=
  let C := F.operations κ side
  [circuitWord C.zero, circuitWord C.generator, circuitWord C.add, circuitWord C.neg,
    circuitWord C.smul]

def PairingImplementation.circuitWords {F : def_pairing} (P : PairingImplementation F)
    (κ : ℕ) : List Bool :=
  encList encBits
    ([encList encUnary [F.descriptionLength κ, F.scalarLength κ, F.elementLength .one κ,
        F.elementLength .two κ, F.elementLength .target κ],
      SPRG.samplerWord (P.setupCircuit κ), circuitWord (F.orderCircuit κ),
      circuitWord (F.pairCircuit κ)] ++
      operationWords F κ .one ++ operationWords F κ .two ++ operationWords F κ .target)

def PairingImplementation.Valid {F : def_pairing} (P : PairingImplementation F) : Prop :=
  0 < P.lowerOrderCoefficient ∧ P.lowerOrderCoefficient ≤ 1 ∧
  1 ≤ P.upperOrderCoefficient ∧
  (∀ κ, (uniformBits (P.setupCircuit κ).coins).map (P.setupDescription κ) = F.setup κ) ∧
  (∀ κ r, (P.setupCircuit κ).run Fin.elim0 r = F.encodeDesc κ (P.setupDescription κ r)) ∧
  (∀ κ ≥ P.orderOnset, ∀ D ∈ (F.setup κ).support,
    (P.lowerOrderCoefficient : ℝ) * κ ≤ Real.logb 2 (F.order κ D) ∧
      Real.logb 2 (F.order κ D) ≤ P.upperOrderCoefficient * (κ : ℝ)) ∧
  (∀ κ,
    let bound := P.resources.eval (κ + 1)
    circuitSize (P.setupCircuit κ).circuit ≤ bound ∧ F.gateBound κ ≤ bound ∧
    F.descriptionLength κ ≤ bound ∧ F.scalarLength κ ≤ bound ∧
    ∀ side, F.elementLength side κ ≤ bound) ∧
  ComputableInPolyTime P.circuitWords encUnary encBits

end Obfuscation.Theorem

end
