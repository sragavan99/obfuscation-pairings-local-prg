module

public import Obfuscation.Defs.Quad

@[expose] public section

namespace Obfuscation.Statements

/-- `lem:quad-correct` gives the bilinear exponent in the target group on every setup
and encryption tape. -/
def lem_quad_correct : Prop :=
  ∀ (P : def_pairing) (κ u v : ℕ) (d : P.Desc κ)
    (s : QuadSetupTape (P.Scalar κ d) u v) (r : QuadEncTape (P.Scalar κ d))
    (z₁ : Fin u → P.Scalar κ d) (z₂ : Fin v → P.Scalar κ d) (f : QuadForm (P.Scalar κ d) u v),
    let scheme := def_quad_scheme P κ u v
    let msk := scheme.setupOnTape d s
    let ct := scheme.encryptOnTape msk.publicKey z₁ z₂ r
    scheme.decrypt msk.publicKey f (scheme.key msk f) ct =
      bracketElement P .target κ d (quadValue z₁ z₂ f)

end Obfuscation.Statements

end
