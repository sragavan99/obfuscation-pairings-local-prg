module

public import Obfuscation.Defs.FE1.Setup
public import Obfuscation.Defs.FE1.Encrypt
public import Obfuscation.Defs.FE1.Decrypt

/-!
Provenance: new-here — `def:fe-scheme`. Each quadratic level uses [Wee20] Appendix A.

One configuration fixes the SPRG family, the pairing implementation, c̄,
j_p and the three construction constants. The instance fixes the inner
security parameter λ̃, message width N̂ and function cap τ_f. Native functions receive
bit words and explicit tapes, with one setup call issuing both keys. The
setup matrices are sampled by bounded draws reduced modulo the given order.
The size and selective security statements attach their own width parameters.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

structure Scheme (I : Instance) where
  setup : ℕ → List Bool → List Bool → List Bool × List Bool
  encrypt : List Bool → def_bits I.messageWidth → List Bool → List Bool
  decrypt : (o : ℕ) → List Bool → List Bool → def_bits o

def feScheme (C : Configuration) (I : Instance) : Scheme I :=
  ⟨setup C I, encrypt C I, decrypt C I⟩

end Obfuscation.FE1

end
