module

public import Obfuscation.Defs.LFN.Laws
public import CslibFrontier.Computability.Circuit.Pi

@[expose] public section

namespace Obfuscation

/-!
Provenance: standard — adding Bernoulli noise to the labels and dropping outputs are standard
operations ([RVV24], p. 22, in a parenthesis).

The circuits and their circuit-size accounting (`ov_noise`, `ov_trunc`) are new here.
-/

open Cslib.Circuits

/-- Apply the fixed coordinate flips to the label field. -/
def lfnFixedNoiseLabels {w m : ℕ} (z : def_bits m) : def_circuit (w + m) m :=
  Circuit.pi fun j : Fin m =>
    if z j then
      ⟨.gate .empty ⟨.not, fun _ => .input (Fin.natAdd w j)⟩, fun _ => .gate 0⟩
    else
      Circuit.wiring Boolean.signature (fun _ => Fin.natAdd w j)

/-- Copy the public field and apply the fixed coordinate flips to the label field. -/
def lfnFixedNoiseCircuit {w m : ℕ} (z : def_bits m) : def_circuit (w + m) (w + m) :=
  (Circuit.wiring Boolean.signature (Fin.castAdd m)).append (lfnFixedNoiseLabels z)

/-- Circuit size of the worst fixed-noise processor at the given field widths. -/
def ov_noise (w m : ℕ) : ℕ :=
  Finset.univ.sup (fun z : def_bits m => circuitSize (lfnFixedNoiseCircuit (w := w) z))

/-- Keep the first `m'` description blocks. -/
def lfnDescPrefix {n m m' d : ℕ} (h : m' ≤ m) (F : LocalDesc n m d) : LocalDesc n m' d :=
  fun i => F (Fin.castLE (Nat.mul_le_mul_right (localBlockLength n d) h) i)

/-- Added input ports when a test ignores the trailing blocks and trailing labels. -/
def ov_trunc (n m m' d : ℕ) : ℕ :=
  (m - m') * (localBlockLength n d + 1)

end Obfuscation

end
