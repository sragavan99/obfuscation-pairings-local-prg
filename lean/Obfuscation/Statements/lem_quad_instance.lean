module

public import Obfuscation.Statements.lem_bilateral_width

/-!
Provenance: new-here — `lem:quad-instance` and [Wee20] Appendix A and §3.3.

The whole-instance reduction states width-three premises using the width
lifts, and its singular slack uses the minimum order. The FE order step
states five phases in `FE1.QuadOrderLinks` and uses the average inverse-order
charge from the paper. The phase definitions shared with it are in
`Defs.QuadHybrid`.
-/

@[expose] public section

namespace Obfuscation.Statements

open scoped NNReal

/-- `lem:quad-instance` compares one whole quadratic instance, including the joint list
of key columns. It gives the three-premise bound and the single bilateral premise. -/
def lem_quad_instance : Prop :=
  ∀ (P : def_pairing) (κ u v Q a t c_aux : ℕ) (Ω : Type) (coins : PMF Ω)
    (aux : QuadAux P κ u v Q a c_aux Ω), 3 ≤ u → 3 ≤ v →
    let b := t + c_aux + c_quad P κ u v Q
    let real := quadRealLaw coins aux
    let ideal := quadIdealLaw coins aux
    (∀ eps₁ eps₂ eps₃ : ℝ≥0,
      asm_mddh P κ .one 2 3 1 b eps₁ →
      asm_bilateral_row P κ 3 (b + c_bilateral_width P κ u) eps₂ →
      asm_mddh P κ .two 2 3 1 (b + c_bilateral_width P κ v) eps₃ →
      def_indist t (quadInstanceGap P κ eps₁ eps₂ eps₃) real ideal) ∧
    (∀ eps : ℝ≥0, asm_bilateral_row P κ 3 (b + c_quad_bilateral P κ u v) eps →
      def_indist t (3 * eps + 5 * quadSingularSlack P κ) real ideal)

end Obfuscation.Statements

end
