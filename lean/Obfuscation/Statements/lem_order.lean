module

public import Obfuscation.Defs.FE1.NativeView
public import Obfuscation.Defs.FE1.OrderLaws

/-!
Provenance: new-here — `lem:order`.
The quadratic instance uses [Wee20] Appendix A at the paper's ranks.

The function and input precede setup, and the test width contains the
native views. The bounded endpoint is the actual selective view.
`PublicPlan.OrderChain` first charges the bounded-to-exact field change
of `lem:modp-draw`, then descends from the deepest level. Its auxiliary law
for the quadratic step is formed before the
active level's public key, keys and ciphertext. The endpoint replacement
includes the bounded draws of the [Wee20] setup matrices. With the public indices
fixed, each selector comparison still uses the native group marginal.
Link (iii) is equality of laws for each independent omission mask.
`orderTerminalKernel` is the law of the paper's A with independent coins.
It reads the seed tapes through their first-M output strings and passes
[B]₂, emission powers and [ω]₂ to the upward simulator. The last chain
equality gives this terminal law. Each comparison binds one common kernel
to both challenge laws, leaving size and gap unrestricted.
`widthComparison_iff_processMixture` gives the equivalent circuit-mixture form.
The proof of `lem:fe-selective` constructs its own size-bounded reductions
and charges their bounded draws.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1

/-- `lem:order` gives the deepest-first chain and its power-only terminal law. -/
def lem_order : Prop :=
  ∀ (C : Configuration) (I : Instance) (o width : ℕ)
    (f : BoundedCircuit I.functionCap I.messageWidth o) (x : def_bits I.messageWidth)
    (valid : C.Valid),
    C.ValidInstance I → NativeViewFits C I width →
    let hasRoot := C.levels_pos valid
    selectiveView C I f x width = (orderIndexLaw C I).bind (orderBoundedViewGiven f x hasRoot) ∧
    ∀ indices ∈ (orderIndexLaw C I).support,
      ∃ wirings, C.wiringsFromIndices I indices = some wirings ∧
        PublicPlan.OrderChain f x hasRoot indices (publicPlan C I (C.rows I wirings) hasRoot)
          width

end Obfuscation.Statements

end
