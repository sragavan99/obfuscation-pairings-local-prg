module

public import Obfuscation.Statements.lem_native_lengths

/-!
Provenance: new-here — checks of `lem:native-lengths`.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Obfuscation.Theorem

/-- The length set has one XOR length and one length per level. This
equality detects restoring a second native length at any level. -/
example (B : SPRG.Family) (c : ℚ) (C : Constants) (keyBound : Polynomial ℕ)
    (s : PublicShape) (levelCap : ℕ → ℕ) (hs : 2 ≤ s.inputs) :
    mainNativeLengths B c C keyBound s levelCap =
      insert ((2 * mainScale C s ^ 5) ^ constructionExponent B c)
        ((Finset.Icc 2 s.inputs).image fun i =>
          (mainLevelInstance C keyBound s i (levelCap i)).nativeLength B c C) := by
  simp [mainNativeLengths, hs, mainXorLength, mainXorCopies, mainLevels]

example (B : SPRG.Family) (c : ℚ) (C : Constants) (keyBound : Polynomial ℕ)
    (s : PublicShape) (levelCap : ℕ → ℕ) (hs : s.inputs ≤ 1) :
    mainNativeLengths B c C keyBound s levelCap = ∅ := by
  have inactive : ¬ 2 ≤ s.inputs := by omega
  simp [mainNativeLengths, inactive]

/-- The last clause applies to the XOR length as well as every level length. -/
example (claim : Statements.lem_native_lengths) (B : SPRG.Family) (c : ℚ) (C : Constants)
    {F : def_pairing} (P : PairingImplementation F) (jP : ℕ) (keyBound : Polynomial ℕ)
    (hB : B.Valid) (hc : 0 < c) (hY : 32 ≤ C.capacityFloor) (hP : P.Valid) (hjP : 6 ≤ jP)
    (s : PublicShape) (levelCap : ℕ → ℕ) (hs : 2 ≤ s.inputs)
    (hCap : ∀ i ∈ mainLevels s, 0 < levelCap i) :
    8 < (constructionExponent B c : ℝ) * (c : ℝ) ∧
    (mainScale C s : ℝ) ^ (40 : ℕ) ≤ (mainXorLength B c C s : ℝ) ^ (c : ℝ) := by
  have h := (claim B c C P jP keyBound hB hc hY hP hjP s levelCap hs hCap).2.2.2
  exact ⟨h.1, h.2 (mainXorLength B c C s) (by simp [mainNativeLengths, hs])⟩

/-- All four bounds at three inputs and j_p = 6. -/
example (claim : Statements.lem_native_lengths) (B : SPRG.Family) (c : ℚ) (C : Constants)
    {F : def_pairing} (P : PairingImplementation F) (keyBound : Polynomial ℕ)
    (hB : B.Valid) (hc : 0 < c) (hY : 32 ≤ C.capacityFloor) (hP : P.Valid)
    (levelCap : ℕ → ℕ) (hCap : ∀ i ∈ Finset.Icc 2 3, 0 < levelCap i) :
    let s : PublicShape := ⟨4, 3, 14, 2⟩
    let w := mainScale C s
    let A := constructionExponent B c
    let native := mainNativeLengths B c C keyBound s levelCap
    (∀ i ∈ Finset.Icc 2 3,
      let I := mainLevelInstance C keyBound s i (levelCap i)
      w ^ 16 ≤ I.innerY B c C ∧ I.innerY B c C ≤ I.groupW B c C) ∧
    (∀ m ∈ native, w ^ (5 * A) ≤ m) ∧
    (∀ i ∈ Finset.Icc 2 3,
      let I := mainLevelInstance C keyBound s i (levelCap i)
      let W := I.groupW B c C
      w ^ (64 * 6) ≤ W ^ 24 ∧ W ^ 24 ≤ I.groupParameter B c C P 6) ∧
    8 < (A : ℝ) * (c : ℝ) ∧ (∀ m ∈ native, (w : ℝ) ^ (40 : ℕ) ≤ (m : ℝ) ^ (c : ℝ)) :=
  claim B c C P 6 keyBound hB hc hY hP (by decide) ⟨4, 3, 14, 2⟩ levelCap (by decide) hCap

end Obfuscation.FE1

end
