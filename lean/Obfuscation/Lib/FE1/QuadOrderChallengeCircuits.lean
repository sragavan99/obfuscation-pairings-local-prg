module

public import Obfuscation.Lib.FE1.QuadOrderLocalInput

/-!
Outside Lean: Mathlib's `Matrix.transpose_apply`.
Checks deterministic, uniformly size-bounded circuits on all three quadratic
comparison challenges after fixing independent bounded field draw tapes.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {P : def_pairing} {κ u v Q a c b : ℕ} {Ω : Type}

set_option maxRecDepth 2048 in
theorem quadOrderResponse_circuit_exists (aux : QuadAux P κ u v Q a c Ω) (ω : Ω)
    (tape : QuadResponseTape u v → def_bits b) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    ∃ R : def_circuit (mddhLength P κ .one 2 3 1) (orderLocalResultWidth P κ u v Q a),
      circuitSize R ≤ quadOrderLocalCircuitSize P κ u v Q a 3 c b (Fintype.card (QuadResponseTape u v)) (some .one) ∧
      ∀ X : QuadSupportedChallenge P κ 3,
        evalCircuit R (encodeMDDHChallenge P κ .one 2 3 1 X.val) =
          encodeOrderLocalResult X.val.desc (aux.output X.val.desc ω).data
            (quadOrderResponseOnTape (aux.output X.val.desc ω) X.val.matrix.transpose
              (fun j => X.val.response j 0) (quadBoundedTape X.val tape)) := by
  let K := OrderLocal.processor (w := 3) aux ω (some .one) tape
  let V := OrderLocal.privateWires (w := 3) aux ω (some .one) tape
  have h := quadOrderResponseOnTape_computes K V
    (A := fun X => X.val.matrix.transpose) (row := fun X j => X.val.response j 0)
    (r := fun X => quadBoundedTape X.val tape) (OrderLocal.singleMatrix aux ω tape .one)
    (OrderLocal.singleResponse aux ω tape .one) (OrderLocal.localDraw (w := 3) aux ω (some .one) tape) hu hv
  exact quadOrderLocal_circuit_exists aux ω (some .one) tape (OrderLocal.withPrefix aux ω (some .one) tape h)

set_option maxRecDepth 2048 in
theorem quadOrderFirst_circuit_exists (aux : QuadAux P κ u v Q a c Ω) (ω : Ω)
    (tape : QuadFirstTape u v → def_bits b) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    ∃ R : def_circuit (bilateralLength P κ 2 u 1) (orderLocalResultWidth P κ u v Q a),
      circuitSize R ≤ quadOrderLocalCircuitSize P κ u v Q a u c b (Fintype.card (QuadFirstTape u v)) none ∧
      ∀ X : QuadSupportedChallenge P κ u,
        evalCircuit R (encodeBilateralChallenge P κ 2 u 1 X.val) =
          encodeOrderLocalResult X.val.desc (aux.output X.val.desc ω).data
            (quadOrderFirstOnTape (aux.output X.val.desc ω) X.val.matrix.transpose
              (fun j => X.val.response j 0) (quadBoundedTape X.val tape)) := by
  let K := OrderLocal.processor (w := u) aux ω none tape
  let V := OrderLocal.privateWires (w := u) aux ω none tape
  have h := quadOrderFirstOnTape_computes K V
    (A := fun X => X.val.matrix.transpose) (row := fun X j => X.val.response j 0)
    (r := fun X => quadBoundedTape X.val tape) (OrderLocal.bothMatrix aux ω tape)
    (OrderLocal.bothResponse aux ω tape) (OrderLocal.localDraw (w := u) aux ω none tape) hu hv
  exact quadOrderLocal_circuit_exists aux ω none tape (OrderLocal.withPrefix aux ω none tape h)

set_option maxRecDepth 2048 in
theorem quadOrderSecond_circuit_exists (aux : QuadAux P κ u v Q a c Ω) (ω : Ω)
    (tape : QuadSecondTape u v → def_bits b) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    ∃ R : def_circuit (mddhLength P κ .two 2 v 1) (orderLocalResultWidth P κ u v Q a),
      circuitSize R ≤ quadOrderLocalCircuitSize P κ u v Q a v c b (Fintype.card (QuadSecondTape u v)) (some .two) ∧
      ∀ X : QuadSupportedChallenge P κ v,
        evalCircuit R (encodeMDDHChallenge P κ .two 2 v 1 X.val) =
          encodeOrderLocalResult X.val.desc (aux.output X.val.desc ω).data
            (quadOrderSecondOnTape (aux.output X.val.desc ω) X.val.matrix.transpose
              (fun j => X.val.response j 0) (quadBoundedTape X.val tape)) := by
  let K := OrderLocal.processor (w := v) aux ω (some .two) tape
  let V := OrderLocal.privateWires (w := v) aux ω (some .two) tape
  have h := quadOrderSecondOnTape_computes K V
    (A := fun X => X.val.matrix.transpose) (row := fun X j => X.val.response j 0)
    (r := fun X => quadBoundedTape X.val tape) (OrderLocal.singleMatrix aux ω tape .two)
    (OrderLocal.singleResponse aux ω tape .two) (OrderLocal.localDraw (w := v) aux ω (some .two) tape) hu hv
  exact quadOrderLocal_circuit_exists aux ω (some .two) tape (OrderLocal.withPrefix aux ω (some .two) tape h)

end Obfuscation.FE1

end
