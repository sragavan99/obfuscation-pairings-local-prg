module

public import Obfuscation.Defs.Sharing

/-!
Provenance: new-here — `lem:template-counts`.

Write `l = 2*s₀`, `J_l = (l-1)l`, `J' = J_l(1+J_loc)` and
`d_h = h_s³ - (h_s-1)³`. Each share has `P₀ = n_trk(4ℓ_p+1) + A_m L_ω +
a(l² + J_l(2J'd_h - 1))` type slots. The three blocks hold wire coins,
raw mask bits and the space for `a` encoded formulas. Distinct formula and
local slot indices yield distinct output-matrix types. The three blocks
together map bijectively to the types. Each scalar has
`J'h_s³` term vertices and `h_s J'd_h` connectors. There are
`t_e = aJ_lJ'(h_s³ + h_s d_h)` numerical bit templates and
`t_ω = A_m L_ω h_s` raw mask-bit templates per cell, giving `t₀ = t_e + t_ω`.
-/

@[expose] public section

namespace Obfuscation.Statements

open ExpGarbling LocalVariables OpenPower Routing

/-- `lem:template-counts` gives exact slot and template cardinalities. -/
def lem_template_counts : Prop :=
  ∀ q ellP W h S₀ : ℕ, 1 ≤ S₀ →
    let hS := h + 1
    let l := 2 * S₀
    let n := formulaPaddingIndex S₀
    let a := AM q ellP * openedWidth ellP W hS
    let jl := (l - 1) * l
    let jPrime := jl * (1 + JLoc q ellP W)
    let dh := hS ^ 3 - (hS - 1) ^ 3
    let te := a * jl * jPrime * (hS ^ 3 + hS * dh)
    let tOmega := AM q ellP * maskWidth ellP W * hS
    Sharing.outputTypeCount q ellP W h S₀ =
      D q * (4 * ellP + 1) + AM q ellP * maskWidth ellP W +
        a * (l ^ 2 + jl * (2 * jPrime * dh - 1)) ∧
    Fintype.card (Sharing.TreeEdge (Sharing.connectorLeafCount n h (JLoc q ellP W))) =
      2 * jPrime * dh - 1 ∧
    Fintype.card (Sharing.EmissionTemplate a n h (JLoc q ellP W)) = te ∧
    Fintype.card (Sharing.RawTemplate q ellP W h) = tOmega ∧
    Fintype.card (Sharing.Template q ellP W h S₀) = te + tOmega ∧
    Function.Injective (fun pair : Fin a × Sharing.FormulaSlot n h (JLoc q ellP W) =>
      Sharing.formulaSlot (q := q) (ellP := ellP) (W := W) (h := h) (S₀ := S₀) pair.1 pair.2) ∧
    Function.Bijective (Sharing.outputSlot q ellP W h S₀)

end Obfuscation.Statements

end
