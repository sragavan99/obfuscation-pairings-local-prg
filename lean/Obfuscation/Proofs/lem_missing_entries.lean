module

public import Obfuscation.Statements.lem_missing_entries
public import Obfuscation.Lib.Bilinear.ForestDepthLaw
public import Obfuscation.Lib.TrackC.QuadHybridAlgebra

/-!
Outside Lean: Mathlib's add_smul and Lean's list filter membership.

Checks lem:missing-entries by the explicit quadratic encryption fields, partial completion and the
terminal forest level bound.
-/

@[expose] public noncomputable section

namespace Obfuscation

open Bilinear FE1

theorem lem_missing_entries : Statements.lem_missing_entries := by
  constructor
  · intro F κ u v d s coins z₁ z₂
    let scheme := def_quad_scheme F κ u v
    let pk := (scheme.setupOnTape d s).publicKey
    let ct := scheme.encryptOnTape pk z₁ z₂ coins
    have fields (j : Fin v) : quadOmittedAt ct j = quadOmitted pk coins j (z₂ j) := rfl
    refine ⟨fun j => ⟨?_, ?_, fields j⟩, ?_⟩
    · change quadGroupRowProduct coins.r₂ (def_bracket F .two κ d s.a₂) j +
        bracketElement F .two κ d (z₂ j) = _
      rw [quadRowProduct_bracket]
      exact (add_smul _ _ _).symm
    · intro i
      change quadGroupRowProduct coins.r₀ (def_bracket F .one κ d (s.a₀ * s.w₀)) (.inl (i, j)) +
        bracketElement F .one κ d (coins.r₁ i * z₂ j) = _
      rw [quadRowProduct_bracket]
      exact (add_smul _ _ _).symm
    · intro omissions
      let part := quadEncryptPartial pk coins z₁ omissions (fun j => z₂ j.val)
      have herase : quadErase ct omissions = part := rfl
      refine ⟨herase, ?_⟩
      change part.complete (fun j _ => quadOmitted pk coins j (z₂ j)) = ct
      rw [← herase]
      have h₀ :
          ((quadErase ct omissions).complete (fun j _ => quadOmitted pk coins j (z₂ j))).y₀ = ct.y₀ := by
        funext i
        rcases i with ⟨i, j⟩ | ⟨i, h⟩
        · change (if h : j ∈ omissions then (quadOmitted pk coins j (z₂ j)).one i else ct.y₀ (.inl (i, j))) = _
          rw [← fields j]
          split <;> rfl
        · rfl
      have h₂ :
          ((quadErase ct omissions).complete (fun j _ => quadOmitted pk coins j (z₂ j))).y₂ = ct.y₂ := by
        funext j
        change (if h : j ∈ omissions then (quadOmitted pk coins j (z₂ j)).two else ct.y₂ j) = _
        rw [← fields j]
        split <;> rfl
      have extFields {x y : QuadCiphertext F κ d u v} (hc : x.c₀ = y.c₀) (hy : x.y₁ = y.y₁)
          (h₀ : x.y₀ = y.y₀) (h₂ : x.y₂ = y.y₂) : x = y := by
        cases x
        cases y
        exact QuadCiphertext.mk.injEq .. |>.mpr ⟨hc, hy, h₀, h₂⟩
      exact extFields rfl rfl h₀ h₂
  · intro k M m roots n s a W weights hk hM hA X
    dsimp only
    intro node hn ν hr
    obtain ⟨hn, hlevel⟩ := List.mem_filter.mp hn
    have hlevel' : node.level = k - 1 := of_decide_eq_true hlevel
    have hp := descentForest_level_le_round a W weights hk hM hA X hn
    have hround : node.round.val = ν.val := congrArg Fin.val hr
    have hv := ν.isLt
    omega

end Obfuscation

end
