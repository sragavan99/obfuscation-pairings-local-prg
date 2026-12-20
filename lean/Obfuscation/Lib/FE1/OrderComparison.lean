module

public import Obfuscation.Defs.FE1.OrderComparison
import Cslib.Computability.Circuit.Boolean.Complexity
import CslibFrontier.Probability.Product

/-!
Outside Lean: Cslib's Boolean circuit completeness (`Interpretation.IsComplete.exists_computes`),
CslibFrontier.Probability.Product (`PMF.pi_map_eval`) and Mathlib's PMF laws (`PMF.bind_comm`,
`PMF.bind_bind`, `PMF.pure_bind`).

The common kernel and the mixture of postprocessing circuits express the same
pair of law equalities.
-/

public section

namespace Obfuscation.FE1

/-- The common kernel admits a circuit mixture chosen independently of the challenge. -/
theorem widthComparison_iff_processMixture {n : ℕ} (F : def_pairing) (κ w : ℕ)
    (source : Option SourceSide) (X Y : BitLaw n) :
    WidthComparison F κ w source X Y ↔
      ∃ processors : PMF (def_circuit (widthChallengeLength F κ w source) n),
        X = processMixture processors (fun _ => widthChallengeLaw F κ w source true) id ∧
        Y = processMixture processors (fun _ => widthChallengeLaw F κ w source false) id := by
  classical
  constructor
  · rintro ⟨kernel, hX, hY⟩
    have computes : ∀ g : def_bits (widthChallengeLength F κ w source) → def_bits n,
        ∃ A : def_circuit (widthChallengeLength F κ w source) n, ∀ c, evalCircuit A c = g c :=
      fun g => Cslib.Circuits.Interpretation.IsComplete.exists_computes
        (I := Cslib.Circuits.Boolean.interpretation) g
    choose circuit hCircuit using computes
    have hLaw (L : BitLaw (widthChallengeLength F κ w source)) :
        L.bind kernel =
          processMixture ((Cslib.Probability.PMF.pi kernel).map circuit) (fun _ => L) id := by
      unfold processMixture
      simp only [id, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hCircuit]
      rw [PMF.bind_comm (Cslib.Probability.PMF.pi kernel) L]
      refine congrArg _ (funext fun c => ?_)
      exact (Cslib.Probability.PMF.pi_map_eval kernel c).symm
    exact ⟨_, hX.trans (hLaw _), hY.trans (hLaw _)⟩
  · rintro ⟨processors, hX, hY⟩
    have hLaw (L : BitLaw (widthChallengeLength F κ w source)) :
        processMixture processors (fun _ => L) id =
          L.bind fun c => processors.map fun A => evalCircuit A c := by
      unfold processMixture
      simp only [id, PMF.map, Function.comp_def]
      exact PMF.bind_comm processors L _
    exact ⟨fun c => processors.map fun A => evalCircuit A c, hX.trans (hLaw _), hY.trans (hLaw _)⟩

end Obfuscation.FE1

end
