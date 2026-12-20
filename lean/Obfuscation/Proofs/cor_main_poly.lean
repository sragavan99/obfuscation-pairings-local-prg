module

public import Obfuscation.Statements.cor_main_poly
public import Obfuscation.Proofs.thm_main
public import Obfuscation.Lib.SPRG.MainRegimeSecurity

/-!
Outside Lean: none.
The concrete theorem supplies one construction before the polynomial
test cap. The regime estimates and the two-stage lemma give the bound for each cap.
-/

@[expose] public section

namespace Obfuscation

theorem cor_main_poly : Statements.cor_main_poly := by
  intro B F P c jP hB hP hStretch hc hjP
  obtain ⟨C, hFixed, hIO, _, hSecure⟩ := thm_main B F P c jP hB hP hStretch hc hjP
  refine ⟨C, hFixed, hIO, fun theta hTheta => ⟨hSecure theta hTheta, ?_⟩⟩
  intro cS cP hFit hFitP hPRG hPairing
  exact Theorem.MainConstruction.polySecurity hFixed (hSecure theta hTheta) hc hjP hTheta
    hFit hFitP hPRG hPairing

end Obfuscation

end
