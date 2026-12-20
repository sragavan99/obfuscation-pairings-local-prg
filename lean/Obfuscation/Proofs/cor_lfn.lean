module

public import Obfuscation.Statements.cor_lfn
import Obfuscation.Proofs.lem_lfn_to_sprg
import Obfuscation.Proofs.cor_main_subexp
import Obfuscation.Proofs.cor_main_poly
import Obfuscation.Lib.SPRG.LFNRegimeTransfer
import Obfuscation.Lib.SPRG.LFNSeedParameters

/-!
Outside Lean: none.
This file proves `cor:lfn`.
`lem_lfn_to_sprg` determines the reduction before the pairing. `thm_main`
supplies the construction. The same-construction forms of `cor_main_subexp`
and `cor_main_poly` are `MainConstruction.subexpSecurity` and
`MainConstruction.polySecurity`, respectively. They apply to this one witness.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Obfuscation.Theorem

/-- The conditional proof, with Theorem 1 as an explicit premise for the axiom check. -/
theorem cor_lfn_of_main (main : Statements.thm_main) : Statements.cor_lfn := by
  intro k rho S delta A samplerExponent hk hrho hAδ hAρ hUniform hBounded
  obtain ⟨R, hR, hTransfer⟩ := lem_lfn_to_sprg S delta A samplerExponent hk hrho hAδ hAρ hUniform hBounded
  have hA : 2 ≤ A := (show 2 ≤ 14 by decide).trans (SPRG.LFNSeed.exponent_ge delta hAδ)
  have hStretch : ∃ tau : ℚ, (tau : ℝ) = R.block.stretch :=
    ⟨lfnGeneratorStretch A, hR.2.2.1.symm⟩
  refine ⟨R, hR, hTransfer, fun F P hP c jP hc hjP => ?_⟩
  obtain ⟨C, hFixed, hIO, _, hSecurity⟩ := main R.block F P c jP hR.1 hP hStretch hc hjP
  refine ⟨C, hFixed, hIO, fun theta mu0 hTheta hMass => ?_⟩
  have hConcrete := hSecurity theta hTheta
  refine ⟨hConcrete.ofReduction (fun _ _ _ => LFNReduction.pointToSecure hTransfer hMass), ?_, ?_, ?_⟩
  · intro a cP onsetS onsetP hS _ hPair
    obtain ⟨nativeOnset, hPRG⟩ := LFNReduction.subexpFromLFN hA hR hTransfer hMass hS.1
    exact ⟨⟨nativeOnset, hPRG⟩, fun hFit hFitP =>
      MainConstruction.subexpSecurity hFixed hConcrete hc hjP hTheta hFit hFitP hPRG hPair⟩
  · intro c0 cP hS _ hPair
    have hPRG := LFNReduction.polyFromLFN hA hR hTransfer hMass hS.1
    exact ⟨hPRG, fun hFit hFitP =>
      MainConstruction.polySecurity hFixed hConcrete hc hjP hTheta hFit hFitP hPRG hPair⟩
  · intro D massOnset c0 hD
    have hCommon := LFNReduction.fixedPolyFromLFN hA hR hTransfer hMass D hD
    exact ⟨hCommon, fun cP _ hPair hFit hFitP =>
      MainConstruction.polySecurity hFixed hConcrete hc hjP hTheta hFit hFitP hCommon.toPRGPoly hPair⟩

theorem cor_lfn : Statements.cor_lfn := cor_lfn_of_main thm_main

end Obfuscation

end
