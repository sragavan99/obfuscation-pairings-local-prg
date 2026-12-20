module

public import Obfuscation.Defs.LocalVariables.Basic

/-!
Provenance: new-here — `def:local-variables`.

The `X` bits are the global variables. Wire inputs have one value per eligible
type and offset, equal to the XOR of the array bits over all shares. Each raw
mask bit is a separate variable for its designated share at the cell itself.
It is supported in that share only, at the position of its type and the
identity movement. Thus the common list of type-and-offset positions has
`J_loc = (1+b_M)n_trk(4ℓ_p+1) + A_m L_ω` entries, with global variables at formal
position zero. The Lean formula index includes the share for raw variables;
the middle-position index counts positions independently of the share.
-/

@[expose] public section

namespace Obfuscation.Statements

open ExpGarbling LocalVariables OpenPower Routing

/-- `def:local-variables` specifies all global and local variable values and share positions. -/
def def_local_variables : Prop :=
  ∀ {q ellP W hS P0 XLen : ℕ} (fits : wireCoinCount q ellP + maskTypeCount q ellP W ≤ P0)
    (matrix : OutputMatrix hS P0 (M q)) (site : Site q) (X : def_bits XLen),
    let index := (variableEquiv q ellP W hS XLen).symm
    let values := assignment fits matrix site X
    JLoc q ellP W = (1 + bM q) * D q * (4 * ellP + 1) + AM q ellP * maskWidth ellP W ∧
    variableCount q ellP W hS XLen =
      XLen + (1 + bM q) * D q * (4 * ellP + 1) + hS * AM q ellP * maskWidth ellP W ∧
    (∀ j : Fin XLen, values (index (.inl j)) = X j ∧
      (middlePosition (.inl j : Variable q ellP W hS XLen)).val = 0) ∧
    (∀ (off : Offset q) (typ : Fin (wireCoinCount q ellP)),
      let wire : LocalVariable q ellP W hS := .inl (off, typ)
      let address := applyOffset off site
      let slot := typ.castLE ((Nat.le_add_right _ _).trans fits)
      (∀ u : Fin hS, shareRead fits u wire = some (slot, off)) ∧
      values (index (.inr wire)) =
        (List.finRange hS).foldl (fun b u => b ^^ matrix u slot address.column address.row) false ∧
      (middlePosition (.inr wire : Variable q ellP W hS XLen)).val =
        1 + (offsetCode off).val * wireCoinCount q ellP + typ.val) ∧
    (∀ (owner : Fin hS) (typ : Fin (maskTypeCount q ellP W)),
      let raw : LocalVariable q ellP W hS := .inr (owner, typ)
      let slot := maskSlot fits typ
      (∀ u : Fin hS, shareRead fits u raw = if u = owner then some (slot, none) else none) ∧
      values (index (.inr raw)) = matrix owner slot site.column site.row ∧
      (middlePosition (.inr raw : Variable q ellP W hS XLen)).val =
        1 + wireVariableCount q ellP + typ.val)

end Obfuscation.Statements

end
