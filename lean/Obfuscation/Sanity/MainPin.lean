module

public import Obfuscation.Statements.thm_main

/-!
Outside Lean: none.
This checks the two identities fixing the FE family and parameter records of `thm:main` at a fixed shape and tier.
-/

@[expose] public noncomputable section

namespace Obfuscation.Theorem

/-- The headline theorem gives one construction with both the padded family and
the scheme's full public count list at the selected compiler tier. -/
example (main : Statements.thm_main) (B : SPRG.Family) (F : def_pairing)
    (P : PairingImplementation F) (c : ℚ) (jP : ℕ) (hB : B.Valid) (hP : P.Valid)
    (hStretch : ∃ tau : ℚ, (tau : ℝ) = B.stretch) (hc : 0 < c) (hjP : 6 ≤ jP)
    (s : PublicShape) (hSecurity : 0 < s.security) (hSize : 0 < s.size)
    (hOutputs : 0 < s.outputs) (hInputs : 2 ≤ s.inputs)
    (i : ℕ) (hTier : i ∈ Finset.Icc 2 s.inputs) :
    ∃ C : MainConstruction,
      let scheme : FE1.Configuration := ⟨B, F, P, c, jP, FE1.Constants.ofMain C⟩
      let AStar := feAbsorptionExponent (feWorkExponent B c C.publicWorkExponent)
        C.publicWorkCoefficient (feCapacityEnvelope B c C.capacityFloor)
      let levelsPos : 0 < scheme.levels := Nat.mul_pos (by decide) hB.1
      ∃ data : FE1.PaddedFEData scheme AStar,
        C.fe = FE1.paddedFEFamily scheme AStar data ∧
        C.publicChoices s i =
          scheme.publicChoices (FE1.Instance.ofCompiler (C.dimensions s) i) levelsPos := by
  obtain ⟨C, _, _, ⟨data, family, choices⟩, _⟩ := main B F P c jP hB hP hStretch hc hjP
  exact ⟨C, data, family, choices s hSecurity hSize hOutputs hInputs i hTier⟩

end Obfuscation.Theorem

end
