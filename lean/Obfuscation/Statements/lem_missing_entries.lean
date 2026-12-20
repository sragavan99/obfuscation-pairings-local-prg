module

public import Obfuscation.Defs.FE1.Digits
public import Obfuscation.Defs.FE1.PartialQuad

/-!
Provenance: new-here — `lem:missing-entries`.
The quadratic scheme is from [Wee20] Appendix A.

The first clause identifies the exact fields at any specified second-vector position.
It applies to every private-sum position of a level. The indexed partial ciphertext
is computed from the public key, the coins, the first vector and the available entries
of the second vector. The terminal-level clause applies to the generalized forest,
including its weighted invocation rule. The paper names the terminal level explicitly.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Bilinear FE1

/-- `lem:missing-entries` identifies the omitted quadratic fields and the terminal level. -/
def lem_missing_entries : Prop :=
  (∀ (F : def_pairing) (κ u v : ℕ) (d : F.Desc κ)
      (s : QuadSetupTape (F.Scalar κ d) u v) (coins : QuadEncTape (F.Scalar κ d))
      (z₁ : Fin u → F.Scalar κ d) (z₂ : Fin v → F.Scalar κ d),
    let scheme := def_quad_scheme F κ u v
    let pk := (scheme.setupOnTape d s).publicKey
    let ct := scheme.encryptOnTape pk z₁ z₂ coins
    (∀ j : Fin v,
      let E := quadOmittedAt ct j
      E.two = bracketElement F .two κ d ((Matrix.vecMul coins.r₂ s.a₂) j + z₂ j) ∧
      (∀ i : Fin 2,
        E.one i = bracketElement F .one κ d
          ((Matrix.vecMul coins.r₀ (s.a₀ * s.w₀)) (.inl (i, j)) + coins.r₁ i * z₂ j)) ∧
      E = quadOmitted pk coins j (z₂ j)) ∧
    ∀ omissions : Finset (Fin v),
      let part := quadEncryptPartial pk coins z₁ omissions (fun j => z₂ j.val)
      quadErase ct omissions = part ∧
      part.complete (fun j _ => quadOmitted pk coins j (z₂ j)) = ct) ∧
  (∀ {k M m roots n : ℕ} (s : Schedule k) (a : Fin roots → Addresses k M m)
      (W : ForestRule k M) (weights : ForestWeights s a W n)
      (hk : 0 < k) (hM : 0 < M) (hA : s.Admissible) (X : Fin roots → Arrays k M m),
    let forest := descentForest s a W weights hk hM hA X
    ∀ node ∈ levelNodes forest (k - 1), ∀ ν : Step k, node.round = ν.round →
      privateSumCount s ν (a node.address.root) node.state.shape = 0)

end Obfuscation.Statements

end
