module

public import Obfuscation.Defs.Routing.Compiler

/-!
Provenance: new-here — `def:fe-scheme`.

The routing compiler receives at least one output. With no requested
outputs, the normal form has no active inputs or gates. Its two reserved
constant wires remain, and its sole output reads wire zero.
-/

@[expose] public section

namespace Obfuscation.FE1

def routedArity : ℕ → ℕ
  | 0 => 1
  | o + 1 => o + 1

def dummyNormalForm (n : ℕ) : Routing.NormalCircuit n 1 :=
  ⟨#[], #[], fun _ => 0⟩

def routedNormalForm {n : ℕ} : {o : ℕ} → def_circuit n o → Routing.NormalCircuit n (routedArity o)
  | 0, _ => dummyNormalForm n
  | _ + 1, f => Routing.normalize f

def selectedLayout {n o : ℕ} (q : ℕ) (f : def_circuit n o) :
    Option (Routing.Layout q n (routedArity o)) :=
  (Routing.compile q (routedNormalForm f)).map Routing.Compilation.selected

/-- Take the first requested outputs of the routed word. -/
def truncateOutputs : {o : ℕ} → def_bits (routedArity o) → def_bits o
  | 0, _ => Fin.elim0
  | _ + 1, outputs => outputs

end Obfuscation.FE1

end
