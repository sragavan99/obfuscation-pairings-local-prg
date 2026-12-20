module

public import Obfuscation.Defs.OpenPower.Formula

/-!
Provenance: new-here — `lem:formula`.

For every routed scalar and every bit of its masked integer `y`, one
polynomial-time printer gives an AND/NOT formula in the global `X` bits and
the local variable family of `def:local-variables`. The same printed
formula evaluates correctly for every assignment induced by the message,
the raw B tape and the output matrix. Its depth is at most
`D_* = 384 + 128 ceil(log₂ Z_len)` and its size at most `s₀ = 2^(D_*+1)`,
where `Z_len = 2^16 (1 + L_y + h_s + ℓ_p)`. Lean counts all
formula nodes, including leaves. It models printing with one deterministic
polynomial-time machine on unary dimensions and framed local operand records.
The request encodes q, ℓp, W, h_s and n in unary. The time bound is polynomial
in those unary lengths and the framed record length. One printer works
uniformly across dimensions, with the polynomial supplied by the proof.
The compiled formula uses arithmetic on the bit variables and never unfolds
a sampler or a group operation. The layout may use the selected or
full input lists, since the truth table still has arity at most six.
-/

@[expose] public section

namespace Obfuscation.Statements

open ExpGarbling LocalVariables OpenPower Routing Turing.MultiTapeTM

/-- `lem:formula` gives the uniform printer, bounds and evaluation for every masked scalar bit. -/
def lem_formula : Prop :=
  ∃ printer : List Bool → List Bool,
    ComputableInPolyTime printer encBits encBits ∧
    ∀ {q ellP W hS n o : ℕ} (layout : Layout q n o) (site : Site q)
      (s : Scalar q ellP) (k : Fin (openedWidth ellP W hS)),
      let description := scalarDescription layout site s
      let formula := cellFormula s description k
      printer (formulaRequest s description k) = formulaWord formula ∧
      formula.depth ≤ formulaDepthBound ellP W hS ∧
      formula.size ≤ formulaSizeBound ellP W hS ∧
      ∀ {P0 : ℕ} (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
        (matrix : OutputMatrix hS P0 (M q)) (x : def_bits n) (rawB : def_bits (NB ellP)),
        let values := fieldAssignment fits matrix site (globalMessage x rawB)
        let dPrime := transcriptExponent layout matrix ((Nat.le_add_right _ _).trans fits)
          x rawB site s
        let words := readMaskWord fits matrix site s
        formula.eval values = if maskedBits (ellP := ellP) (W := W) dPrime words k then 1 else 0

end Obfuscation.Statements

end
