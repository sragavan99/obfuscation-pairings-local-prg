module

public import Obfuscation.Defs.QuadSimulation
public import CslibFrontier.Probability.PMF.Uniform

/-!
Provenance: new-here — `lem:order` and `lem:quad-instance`, using the quadratic scheme of [Wee20] Appendix A and §3.3.

The laws used by the quadratic FE comparison fix the two random-row choices
and the view with numerical public products. The same definitions support the quadratic comparison proofs and the
exact-field links in `lem:order`.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Cslib.Probability
open scoped Matrix

/-- The scalar challenge in the row convention used by the quadratic instance. -/
def quadRowSample (R : Type) [Semiring R] [Fintype R] (w : ℕ) (real : Bool) :
    PMF (Matrix (Fin 2) (Fin w) R × (Fin w → R)) :=
  (PMF.uniformOfFintype _).bind fun A =>
    if real then (PMF.uniformOfFintype (Fin 2 → R)).map fun r => (A, r ᵥ* A)
    else (PMF.uniformOfFintype _).map (A, ·)

/-- The public products with a numerical setup matrix can be evaluated on group inputs. -/
def quadEncodedProduct {P : def_pairing} {κ u v : ℕ} {d : P.Desc κ}
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Carrier .one κ d))
    (w₀ : Matrix (Fin 3) (QuadStackIndex u v) (P.Scalar κ d)) :
    Matrix (Fin 2) (QuadStackIndex u v) (P.Carrier .one κ d) :=
  fun i j => ∑ k, w₀ k j • a₀ i k

/-- First substitution. The challenge supplies both the encoded base and encoded row. -/
def quadResponseView {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Carrier .one κ d))
    (c₀ : Fin 3 → P.Carrier .one κ d)
    (a₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d))
    (a₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d))
    (w₀ : Matrix (Fin 3) (QuadStackIndex u v) (P.Scalar κ d)) (r₁ r₂ : Fin 2 → P.Scalar κ d) :
    def_bits (quadViewLength P κ u v Q) :=
  let pk : QuadPublicKey P κ d u v :=
    ⟨a₀, quadEncodedProduct a₀ w₀, def_bracket P .one κ d a₁,
      def_bracket P .two κ d a₁, def_bracket P .two κ d a₂⟩
  let y₁ := r₁ ᵥ* a₁ + out.z₁
  let y₂ := r₂ ᵥ* a₂ + out.z₂
  let cross := Sum.elim (quadTensor r₁ out.z₂) (quadTensor y₁ r₂)
  let keys := fun j => quadMulGroupColumn w₀ (quadEncodedHF pk (out.forms j))
  let ct : QuadCiphertext P κ d u v :=
    ⟨c₀, bracketElement P .one κ d ∘ y₁,
      fun i => (∑ j, w₀ j i • c₀ j) + bracketElement P .one κ d (cross i),
      bracketElement P .two κ d ∘ y₂⟩
  quadEncodeView pk keys ct

/-- The view with numerical public-product and ciphertext rows. -/
def quadViewWithStack {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d)) (c₀ : Fin 3 → P.Scalar κ d)
    (prod' : Matrix (Fin 2) (QuadStackIndex u v) (P.Scalar κ d))
    (y₀ : QuadStackIndex u v → P.Scalar κ d)
    (a₁ : Matrix (Fin 2) (Fin u) (P.Scalar κ d))
    (a₂ : Matrix (Fin 2) (Fin v) (P.Scalar κ d))
    (y₁ : Fin u → P.Scalar κ d) (y₂ : Fin v → P.Scalar κ d) :
    def_bits (quadViewLength P κ u v Q) :=
  let pk : QuadPublicKey P κ d u v :=
    ⟨def_bracket P .one κ d a₀, def_bracket P .one κ d prod', def_bracket P .one κ d a₁,
      def_bracket P .two κ d a₁, def_bracket P .two κ d a₂⟩
  let keys := fun j => quadSimKey (quadSimStack a₀ c₀) pk prod' y₀ y₁ y₂ (out.forms j)
    (bracketElement P .two κ d (quadValue out.z₁ out.z₂ (out.forms j)))
  let ct : QuadCiphertext P κ d u v :=
    ⟨bracketElement P .one κ d ∘ c₀, bracketElement P .one κ d ∘ y₁,
      bracketElement P .one κ d ∘ y₀, bracketElement P .two κ d ∘ y₂⟩
  quadEncodeView pk keys ct

/-- Conditional law after replacing the square stack's row and changing variables.
A Boolean controls whether each remaining private row is sampled from the MDDH real world. -/
def quadHybridGivenStack {P : def_pairing} {κ u v Q a : ℕ} {d : P.Desc κ}
    (out : QuadAuxData (P.Scalar κ d) u v Q a)
    (a₀ : Matrix (Fin 2) (Fin 3) (P.Scalar κ d)) (c₀ : Fin 3 → P.Scalar κ d)
    (firstReal secondReal : Bool) : BitLaw (quadViewLength P κ u v Q) :=
  if (quadSimStack a₀ c₀).det = 0 then PMF.pure (quadDummyView P κ u v Q)
  else (PMF.uniformOfFintype _).bind fun prod' =>
    (PMF.uniformOfFintype _).bind fun y₀ =>
      (quadRowSample (P.Scalar κ d) u firstReal).bind fun first =>
        (quadRowSample (P.Scalar κ d) v secondReal).map fun second =>
          quadViewWithStack out a₀ c₀ prod' y₀ first.1 second.1
            (first.2 + out.z₁) (second.2 + out.z₂)

end Obfuscation

end
