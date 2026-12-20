module

public import Obfuscation.Defs.Trees.FirstGood

/-!
Provenance: new-here — `lem:first-good`.

For independent finite index laws and an independent advice law, suppose every
index weight γ_v lies in [0,1] and has mean at least θ. The first-good terms and
the residual term sum to 1 pointwise, and the residual has mass at most (1−θ)^h.
For any comparison with conditional gap Δ in [−1,1], assume that, for each fixed
other index and advice and each v, the signed γ_v-weighted comparison over index
v costs at most δ_v. With advice weight κ the v-th term costs at most
Eκ (1−θ)^v δ_v, and the full weighted gap costs at most Eκ times the sum of these
geometric charges and the residual charge (with Eκ factored out).

In the refined bound the decomposition of Δ may depend on the selected term. The
part using that term's index has the same δ_v bound. Each other step has gap η_j
after unweighted advice averaging when κ is 1, or κ-weighted gap at most η_j Eκ,
for every full fixing of the index tuple. Each such η_j is charged once. Lean uses
products of finite PMFs and keeps these inequalities valid at Eκ = 0.

The SPRG case uses a deterministic capped test on the fresh challenge for index v
and gives it only the other indices as advice, with an independent outer draw.
The term uses the original law of index v. All weights occur in the signed
expectations. The threshold θ is an explicit probability parameter in both forms.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open Cslib.Probability.PMF (expect pi)
open Obfuscation.Trees
open scoped NNReal

/-- `lem:first-good` gives the first-good partition and its signed comparison bounds. -/
def lem_first_good : Prop :=
  (∀ (h : ℕ) (X : Fin h → Type) [∀ v, Fintype (X v)] (Z : Type) [Fintype Z]
      (laws : (v : Fin h) → PMF (X v)) (adviceLaw : PMF Z)
      (theta : unitInterval) (g : (v : Fin h) → X v → unitInterval)
      (kappa : Z → unitInterval),
    (∀ v, (theta : ℝ) ≤ expect (laws v) (fun i => (g v i : ℝ))) →
    let law := pi laws
    let mean := expect adviceLaw (fun z => (kappa z : ℝ))
    let weights := fun (indices : (v : Fin h) → X v) v => g v (indices v)
    (∀ indices, (∑ v, firstGoodWeight (weights indices) v) +
      noGoodWeight (weights indices) = 1) ∧
    (expect law (fun indices => noGoodWeight (weights indices)) ≤ (1 - (theta : ℝ)) ^ h) ∧
    (∀ (gap : ((v : Fin h) → X v) → Z → ℝ) (delta : Fin h → ℝ≥0),
      (∀ indices advice, |gap indices advice| ≤ 1) →
      (∀ v indices advice,
        |coordinateGap laws g gap v indices advice| ≤ (delta v : ℝ)) →
      (∀ v,
        |weightedAdviceGap law adviceLaw kappa
          (fun indices advice => firstGoodWeight (weights indices) v * gap indices advice)| ≤
          mean * (1 - (theta : ℝ)) ^ v.val * (delta v : ℝ)) ∧
      (|weightedAdviceGap law adviceLaw kappa
        (fun indices advice => noGoodWeight (weights indices) * gap indices advice)| ≤
        mean * (1 - (theta : ℝ)) ^ h) ∧
      |weightedAdviceGap law adviceLaw kappa gap| ≤
        mean * ((∑ v, (1 - (theta : ℝ)) ^ v.val * (delta v : ℝ)) +
          (1 - (theta : ℝ)) ^ h)) ∧
    (∀ (k : ℕ) (gap : ((v : Fin h) → X v) → Z → ℝ)
      (group : Fin h → ((v : Fin h) → X v) → Z → ℝ)
      (other : Fin h → Fin k → ((v : Fin h) → X v) → Z → ℝ)
      (delta : Fin h → ℝ≥0) (eta : Fin k → ℝ≥0),
      (∀ indices advice, |gap indices advice| ≤ 1) →
      (∀ v indices advice, gap indices advice =
        group v indices advice + ∑ j, other v j indices advice) →
      (∀ v indices advice,
        |coordinateGap laws g (group v) v indices advice| ≤ (delta v : ℝ)) →
      (∀ v j,
        ((∀ z, kappa z = 1) ∧
          ∀ indices, |expect adviceLaw (other v j indices)| ≤ (eta j : ℝ)) ∨
        (∀ indices, |expect adviceLaw (fun z => (kappa z : ℝ) * other v j indices z)| ≤
          mean * (eta j : ℝ))) →
      |weightedAdviceGap law adviceLaw kappa gap| ≤
        mean * ((∑ v, (1 - (theta : ℝ)) ^ v.val * (delta v : ℝ)) +
          (∑ j, (eta j : ℝ)) + (1 - (theta : ℝ)) ^ h))) ∧
  (∀ {m out : ℕ} (B : SPRG.AtLength m out) (h cap : ℕ) (eps : ℝ≥0)
      (theta : unitInterval) (g : def_bits B.indexWidth → unitInterval)
      (Z : Type) [Fintype Z] (adviceLaw : PMF Z) (kappa : Z → unitInterval),
    (theta : ℝ) ≤ B.weightMean g →
    B.WeightControls g cap eps →
    ∀ (v : Fin h)
      (D : ({u : Fin h // u ≠ v} → def_bits B.indexWidth) → Z →
        def_circuit (B.indexWidth + out) 1),
      (∀ others advice, def_test cap (D others advice)) →
      |weightedAdviceGap (pi (fun _ : Fin h => B.indexLaw)) adviceLaw kappa
        (fun indices advice =>
          firstGoodWeight (fun u => g (indices u)) v *
            B.conditionalGap (D (fun u => indices u.val) advice) (indices v))| ≤
        expect adviceLaw (fun z => (kappa z : ℝ)) * (1 - (theta : ℝ)) ^ v.val * (eps : ℝ))

end Obfuscation.Statements

end
