module

public import Obfuscation.Proofs.lem_post
public import Obfuscation.Lib.LFNProcessing
public import Obfuscation.Statements.Assumptions.asm_lfn

@[expose] public section

namespace Obfuscation

open scoped NNReal

/-- Applying a description encoder to the public field of both views preserves the mixture and gap. -/
theorem lfn_secure_reencode {A : Type} {w n m d t : ℕ} (hn : 0 < n)
    (hm : 0 < m) (hd : 0 < d) {eta mu : unitInterval} (hmu : 0 < (mu : ℝ))
    {eps : ℝ≥0} (encode : A → def_bits w) (f : A → def_bits n → def_bits m)
    (embed : A → LocalDesc n m d) (C : def_circuit (w + m) (localDescLength n m d + m))
    (hEval : ∀ a, localEval (m := m) (d := d) hn (embed a) = f a)
    (hC : ∀ a y, evalCircuit C (bitsAppend (encode a) y) = bitsAppend (embed a) y)
    {Λ G B : PMF A} (hMix : Λ = lfnMixture mu G B)
    (hSecure : def_indist (t + circuitSize C) eps
      (lfnPlantedView encode f eta G) (lfnRandomView encode m G)) :
    lfn_secure (m := m) (d := d) hn (Λ.map embed) eta mu t eps := by
  refine ⟨hm, hd, hmu, G.map embed, B.map embed, ?_, ?_⟩
  · rw [hMix, lfnMixture_map]
  · have hP :
        (lfnPlantedView encode f eta G).map (evalCircuit C) =
          lfnPlanted (m := m) (d := d) hn eta (G.map embed) := by
      simp only [lfnPlanted, lfnPlantedView, PMF.map_bind, PMF.bind_map, PMF.map_comp,
        Function.comp_def, id_eq, hC, hEval]
    have hR :
        (lfnRandomView encode m G).map (evalCircuit C) =
          lfnRand (n := n) (m := m) (d := d) (G.map embed) := by
      simp only [lfnRand, lfnRandomView, PMF.map_bind, PMF.bind_map, PMF.map_comp,
        Function.comp_def, id_eq, hC]
    rw [← hP, ← hR]
    exact lem_post C le_rfl hSecure

end Obfuscation

end
