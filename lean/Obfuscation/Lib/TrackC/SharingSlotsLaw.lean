module

public import Obfuscation.Defs.Sharing.Layout

/-!
Outside Lean: Mathlib finite-index operations `Fin.castSucc`, `Fin.last` and
their injectivity and order lemmas.
The proof uses two mask coordinate ranges.
-/

@[expose] public section

namespace Obfuscation

abbrev SharingUpperIndex (n : ℕ) :=
  {ij : Fin (n + 1) × Fin (n + 1) // ij.1 < ij.2}

abbrev SharingMaskIndex (n : ℕ) := SharingUpperIndex n ⊕ Fin n

def sharingMaskPosition {n : ℕ} : SharingMaskIndex n → SharingPosition n
  | .inl ij => (ij.val.1, ij.val.2.castSucc)
  | .inr i => (i.succ, Fin.last (n + 1))

theorem sharingMaskPosition_injective (n : ℕ) :
    Function.Injective (sharingMaskPosition (n := n)) := by
  intro i j eq
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have h1 : i.val.1 = j.val.1 := congrArg (Prod.fst : SharingPosition n → Fin (n + 1)) eq
      have h2 : i.val.2.castSucc = j.val.2.castSucc := congrArg Prod.snd eq
      cases Subtype.ext (Prod.ext h1 (Fin.castSucc_injective _ h2))
      rfl
    | inr j =>
      exact ((Fin.castSucc_lt_last i.val.2).ne (congrArg Prod.snd eq)).elim
  | inr i =>
    cases j with
    | inl j =>
      exact ((Fin.castSucc_lt_last j.val.2).ne (congrArg Prod.snd eq.symm)).elim
    | inr j =>
      exact congrArg Sum.inr (Fin.succ_injective _ (congrArg Prod.fst eq))

end Obfuscation

end
