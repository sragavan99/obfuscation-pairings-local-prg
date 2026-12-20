module

public import Obfuscation.Defs.ExpGarbling.Evaluation
public import Obfuscation.Lib.Routing.Evaluation

/-!
Outside Lean: `CslibFrontier.Computability.Circuit.Local` (`IsLocal.eq_of_isFixed`)
and `Mathlib.Data.List.NodupEquivFin` (`List.Nodup.getEquivOfForallMemList`)
via the ordered evaluation lemmas. The group-decoding round stays within
the predecessor list, so the ordered array pass satisfies every label equation.
-/

public section

namespace Obfuscation.ExpGarbling

open Routing

/-- The group decoder's step is local with respect to the candidate order. -/
theorem decodeLabelStep_local (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {q n o ellP : ℕ}
    (order : OrderedCandidateGraph q) (layout : Layout q n o)
    (opened : OpenedTranscript F κ d q ellP) : DependsOnEarlier (decodeLabelStep F κ d layout opened) := by
  intro a b v h
  unfold decodeLabelStep
  split
  · rename_i g _
    have input_eq (j : Fin g.arity) : a (g.input j).position = b (g.input j).position :=
      h _ (order.earlier v (g.input j) (List.get_mem _ _))
    simp only [input_eq]
  · rfl

/-- The one-pass decoder satisfies every local group-decoding equation. -/
theorem decodeLabels_fixed (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {q n o ellP : ℕ}
    (order : OrderedCandidateGraph q) (layout : Layout q n o)
    (opened : OpenedTranscript F κ d q ellP) :
    decodeLabelStep F κ d layout opened (decodeLabels F κ d layout opened) =
      decodeLabels F κ d layout opened :=
  evaluatePositions_fixed order (fun _ => false) _ (decodeLabelStep_local F κ d order layout opened)

end Obfuscation.ExpGarbling

end
