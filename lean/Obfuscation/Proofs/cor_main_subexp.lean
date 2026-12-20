module

public import Obfuscation.Statements.cor_main_subexp
public import Obfuscation.Proofs.thm_main
public import Obfuscation.Lib.SPRG.MainRegimeSecurity

/-!
Outside Lean: none.
The concrete theorem supplies one construction. Its shape-wise bounds
give the size-2^λ regime through the regime estimates and the two-stage lemma.
-/

@[expose] public section

namespace Obfuscation

theorem cor_main_subexp : Statements.cor_main_subexp := by
  intro B F P c jP hB hP hStretch hc hjP
  obtain ⟨C, hFixed, hIO, _, hSecure⟩ := thm_main B F P c jP hB hP hStretch hc hjP
  refine ⟨C, hFixed, hIO, fun theta hTheta => ⟨hSecure theta hTheta, ?_⟩⟩
  intro cS cP onsetS onsetP hFit hFitP hPRG hPairing
  exact Theorem.MainConstruction.subexpSecurity hFixed (hSecure theta hTheta) hc hjP hTheta
    hFit hFitP hPRG hPairing

end Obfuscation

end
