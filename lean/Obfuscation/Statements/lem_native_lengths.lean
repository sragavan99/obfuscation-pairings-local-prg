module

public import Obfuscation.Defs.FE1.MainDimensions

/-!
Provenance: new-here — `lem:native-lengths`.

Lean quantifies over the positive tier caps of the [BV15] construction at shape Ξ.
The caps and the key-bound polynomial are inputs. With k = 6d, the native
set Λ(Ξ) contains m_⊕ and the output-matrix lengths n_G(i). The group
bound applies to each κ(i). Clause (4) uses c̄, the rational construction
power. MainConstruction uses the same inner dimensions at its compiler tiers.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Obfuscation.FE1 Obfuscation.Theorem

/-- `lem:native-lengths` bounds the native parameters at each active shape. -/
def lem_native_lengths : Prop :=
  ∀ (B : SPRG.Family) (c : ℚ) (C : Constants) {F : def_pairing}
    (P : PairingImplementation F) (jP : ℕ) (keyBound : Polynomial ℕ),
    B.Valid → 0 < c → 32 ≤ C.capacityFloor → P.Valid → 6 ≤ jP →
    ∀ (s : PublicShape) (levelCap : ℕ → ℕ),
      2 ≤ s.inputs → (∀ i ∈ mainLevels s, 0 < levelCap i) →
      let w := mainScale C s
      let A := constructionExponent B c
      let native := mainNativeLengths B c C keyBound s levelCap
      -- (1) At each level, both inner scales dominate the outer scale.
      (∀ i ∈ mainLevels s,
        let I := mainLevelInstance C keyBound s i (levelCap i)
        w ^ 16 ≤ I.innerY B c C ∧ I.innerY B c C ≤ I.groupW B c C) ∧
      -- (2) Bound every native length, including the XOR generator.
      (∀ m ∈ native, w ^ (5 * A) ≤ m) ∧
      -- (3) Bound the actual group parameter of every used level.
      (∀ i ∈ mainLevels s,
        let I := mainLevelInstance C keyBound s i (levelCap i)
        let W := I.groupW B c C
        w ^ (64 * jP) ≤ W ^ (4 * jP) ∧ W ^ (4 * jP) ≤ I.groupParameter B c C P jP) ∧
      -- (4) The hardness exponent multiplies the native-length exponent.
      8 < (A : ℝ) * (c : ℝ) ∧ (∀ m ∈ native, (w : ℝ) ^ (40 : ℕ) ≤ (m : ℝ) ^ (c : ℝ))

end Obfuscation.Statements

end
