module

public import Obfuscation.Defs.FE1.RootDecode

/-!
Provenance: new-here — `lem:root-decode`, `lem:pattern-forms` and `def:fe-scheme`.
The underlying quadratic scheme is from [Wee20] Appendix A.

Quadratic correctness supplies the target power before encoding. A column
whose scalar is a bit can be read by comparing the encoded power with zero.
At the root, the column realizations in `lem:pattern-forms` give
the connector emissions and the mask sums. The decryptor tests the emitted
bits and passes the aggregate words through for opening. Sharing
recombination and the exponent evaluator act on these results later.
-/

@[expose] public noncomputable section

namespace Obfuscation.Statements

open FE1 ExpGarbling OpenPower

/-- `lem:root-decode` reads bit columns and retains the aggregate target powers on every tape. -/
def lem_root_decode : Prop :=
  ∀ (F : def_pairing) (κ u v : ℕ) (d : F.Desc κ)
    (s : QuadSetupTape (F.Scalar κ d) u v) (r : QuadEncTape (F.Scalar κ d))
    (z₁ : Fin u → F.Scalar κ d) (z₂ : Fin v → F.Scalar κ d),
    let G : EncodedGroup F κ := ⟨F.encodeDesc κ d⟩
    let scheme := def_quad_scheme F κ u v
    let msk := scheme.setupOnTape d s
    let ct := scheme.encryptOnTape msk.publicKey z₁ z₂ r
    let targetWord := fun f => F.encode .target κ d
      (scheme.decrypt msk.publicKey f (scheme.key msk f) ct)
    (∀ (f : QuadForm (F.Scalar κ d) u v) (b : ZMod 2),
      quadValue z₁ z₂ f = (b.val : F.Scalar κ d) →
      (targetWord f = G.zero .target ↔ b = 0) ∧
        Sharing.bitValue (G.readBit (targetWord f)) = b) ∧
    ∀ (q ellP W h S₀ XLen : ℕ) (data : Sharing.SharingPublic q ellP W h S₀ XLen)
      (xs : SharingInputShares XLen (h + 1))
      (output : OutputMatrix (h + 1) (Sharing.outputTypeCount q ellP W h S₀) (Routing.M q))
      (forms : RootColumnIndex q ellP W h S₀ → QuadForm (F.Scalar κ d) u v),
      let emitted := Sharing.sharingEmit data xs output
      let omega := fun (cell : SharingCell (Routing.M q)) (scalar : Scalar q ellP) =>
        maskValue (ellP := ellP) (W := W) (readMaskWord (Sharing.slotPrefixFits q ellP W h S₀)
          output (Routing.gridSite cell.1 cell.2) scalar)
      (∀ cell f pos v, quadValue z₁ z₂ (forms (cell, .inl (f, pos, v))) =
        ((emitted cell f pos v).val : F.Scalar κ d)) →
      (∀ cell scalar, quadValue z₁ z₂ (forms (cell, .inr scalar)) =
        (omega cell scalar : F.Scalar κ d)) →
      let columns := fun j : ℕ =>
        if hj : j < rootColumnCount q ellP W h S₀ then
          targetWord (forms ((rootColumnOrdinal q ellP W h S₀).symm ⟨j, hj⟩))
        else G.zero .target
      rootEmittedView q ellP W h S₀ G columns = emitted ∧
      ∀ cell scalar, rootAggregateWord q ellP W h S₀ G columns cell scalar =
        F.encode .target κ d (bracketElement F .target κ d (omega cell scalar : F.Scalar κ d))

end Obfuscation.Statements

end
