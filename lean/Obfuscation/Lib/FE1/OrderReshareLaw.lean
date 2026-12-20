module

public import Obfuscation.Defs.FE1.SelectorOrderHybrid
import Obfuscation.Lib.FE1.OrderQuadCodec
import Obfuscation.Lib.FE1.SelectorReadback
import Obfuscation.Lib.FE1.SelectorSharesLaw
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Uniform

/-!
Outside Lean: Cslib's `undelimit_delimit_append` and `BitString.ofFn_ofList`,
cslib-frontier's `BitString.length_padWord`, `PMF.pi_map`,
`PMF.pi_uniformOfFintype`, and `PMF.uniformOfFintype_prod_map_fst`,
and Mathlib's `PMF.map_comp`.
Checks the single-omission change from written masked shares to freshly
written uniform shares of the same complete triple in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

variable {F : def_pairing} {κ r u v : ℕ} {d : F.Desc κ}

private theorem selectorWriteEncodedElement_encode (side : PairingSide) (x : F.Carrier side κ d) :
    selectorWriteEncodedElement F κ side (F.encode side κ d x) = selectorWriteElement side x := by
  let raw := side.word F.family (F.publicDesc κ d) x
  let cap := (F.format κ).elementCap side
  have fits : raw.length ≤ cap := (F.format κ).elementFits side d x
  change selectorWriteField _ (Cslib.Encoding.undelimit (List.ofFn (Cslib.BitString.ofList
    (2 * cap + 1) (Cslib.BitString.padWord cap raw)))) = selectorWriteField _ raw
  rw [Cslib.BitString.ofFn_ofList (Cslib.BitString.length_padWord fits)]
  rw [Cslib.BitString.padWord, Cslib.Encoding.undelimit_delimit_append]

theorem selectorWriteEncodedShare_encode (x : QuadOmitted F κ d) :
    selectorWriteEncodedShare F κ (selectorEncodeOmitted x) = selectorWriteShare x := by
  simp only [selectorWriteEncodedShare, selectorEncodeOmitted, selectorWriteShare, Function.comp_def,
    selectorWriteEncodedElement_encode]

theorem selectorWrittenUniformPayload_encode (E : QuadOmitted F κ d) (m : SelectorMasks F κ d) :
    selectorWrittenUniformPayload (selectorEncodeOmitted E) m =
      selectorJoinPayload (selectorWriteShare (selectorUniformShares E m).1)
        (selectorWriteShare (selectorUniformShares E m).2) := by
  simp only [selectorWrittenUniformPayload, selectorUniformShares, selectorMultiplyShares_encode,
    selectorWriteEncodedShare_encode]

open Cslib.Probability Bilinear

theorem selectorWrittenMasked_eq_uniform (pk : QuadPublicKey F κ d u v)
    (coins : QuadEncTape (F.Scalar κ d)) (j : Fin v) (sum : Fin (digitBase r ^ 2)) :
    (selectorUniformMasks F κ d).map (fun m => selectorJoinPayload
      (selectorWriteShare (selectorHighShare (quadOmittedBase pk coins j) coins.r₁ m (privateSumDigits r sum).1))
      (selectorWriteShare (selectorLowShare coins.r₁ m (privateSumDigits r sum).2))) =
    (selectorUniformMasks F κ d).map
      (selectorWrittenUniformPayload (selectorEncodeOmitted (quadOmitted pk coins j (sum.val : F.Scalar κ d)))) := by
  let write := fun shares : QuadOmitted F κ d × QuadOmitted F κ d =>
    selectorJoinPayload (selectorWriteShare shares.1) (selectorWriteShare shares.2)
  calc
    _ = (selectorMaskedSharesLaw (quadOmittedBase pk coins j) coins.r₁ (privateSumDigits r sum)).map write := by
      simp only [selectorMaskedSharesLaw, PMF.map_comp, Function.comp_def, write]
    _ = (selectorUniformSharesLaw (quadOmitted pk coins j (sum.val : F.Scalar κ d))).map write := by
      rw [selectorMaskedSharesLaw_translate, selectorTranslatedSharesLaw_uniform]
    _ = _ := by
      simp only [selectorUniformSharesLaw, PMF.map_comp, Function.comp_def, write]
      exact congrArg ((selectorUniformMasks F κ d).map)
        (funext fun m => (selectorWrittenUniformPayload_encode _ m).symm)

theorem quadEncodedOmittedAt_encode (ct : QuadCiphertext F κ d u v) (j : Fin v) :
    quadEncodedOmittedAt (u := u) (quadEncodeCiphertext ct) j = selectorEncodeOmitted (quadOmittedAt ct j) := by
  unfold quadEncodedOmittedAt
  rw [quadSplitCiphertext_encode]
  rfl


/-- Changing any set of original masks to fresh uniform sharings preserves the selector law. -/
theorem selectorResharedPowers_maskLaw (node : SelectionInstructions) (next : F.Desc κ)
    (pk : QuadPublicKey F κ d u v) (rows : QuadEncTape (F.Scalar κ d))
    (position : node.Omission → Fin v) (sum : node.Omission → Fin (node.digitBase ^ 2)) (shared : ℕ) :
    let T := SelectorMasks F κ d
    let omitted := fun p => selectorEncodeOmitted (quadOmitted pk rows (position p) ((sum p).val : F.Scalar κ d))
    let masked := fun masks : node.Omission → T => fun p => selectorJoinPayload
      (selectorWriteShare (selectorHighShare (quadOmittedBase pk rows (position p)) rows.r₁ (masks p)
        (privateSumDigits node.matchingCap (sum p)).1))
      (selectorWriteShare (selectorLowShare rows.r₁ (masks p) (privateSumDigits node.matchingCap (sum p)).2))
    (PMF.uniformOfFintype (node.Omission → T)).bind (fun masks =>
      selectorResharedPowers node d next shared (masked masks) omitted) =
      (PMF.uniformOfFintype (node.Omission → T)).bind (fun masks =>
        selectorSimulatedPowers next (fun p => selectorWrittenUniformPayload (omitted p) (masks p))) := by
  classical
  intro T omitted masked
  let tapeLaw := PMF.uniformOfFintype (node.Omission → T)
  let all := PMF.uniformOfFintype (node.Omission → T × T)
  let combine : ((node.Omission → T) × (node.Omission → T)) ≃ (node.Omission → T × T) :=
    ⟨fun xs p => (xs.1 p, xs.2 p), fun xs => (fun p => (xs p).1, fun p => (xs p).2),
      fun xs => by cases xs; rfl, fun xs => funext fun p => Prod.eta _⟩
  let part := fun p : node.Omission => fun draws : T × T =>
    if node.omissionOrdinal p < shared then selectorWrittenUniformPayload (omitted p) draws.2
    else selectorJoinPayload
      (selectorWriteShare (selectorHighShare (quadOmittedBase pk rows (position p)) rows.r₁ draws.1
        (privateSumDigits node.matchingCap (sum p)).1))
      (selectorWriteShare (selectorLowShare rows.r₁ draws.1 (privateSumDigits node.matchingCap (sum p)).2))
  let payloadLaws := fun p => (selectorUniformMasks F κ d).map (selectorWrittenUniformPayload (omitted p))
  have hp (p : node.Omission) : (PMF.uniformOfFintype (T × T)).map (part p) = payloadLaws p := by
    by_cases h : node.omissionOrdinal p < shared
    · simp only [part, h, ite_true, payloadLaws]
      change (PMF.uniformOfFintype (T × T)).map ((selectorWrittenUniformPayload (omitted p)) ∘ Prod.snd) = _
      rw [← PMF.map_comp, PMF.uniformOfFintype_prod_map_snd]
      rfl
    · simp only [part, h, ite_false, payloadLaws]
      let basic := fun m : T => selectorJoinPayload
        (selectorWriteShare (selectorHighShare (quadOmittedBase pk rows (position p)) rows.r₁ m
          (privateSumDigits node.matchingCap (sum p)).1))
        (selectorWriteShare (selectorLowShare rows.r₁ m (privateSumDigits node.matchingCap (sum p)).2))
      change (PMF.uniformOfFintype (T × T)).map (basic ∘ Prod.fst) = _
      rw [← PMF.map_comp, PMF.uniformOfFintype_prod_map_fst]
      exact selectorWrittenMasked_eq_uniform pk rows (position p) (sum p)
  calc
    _ = all.bind (fun draws => selectorSimulatedPowers next (fun p => part p (draws p))) := by
      unfold all selectorResharedPowers
      rw [← PMF.uniformOfFintype_map_equiv combine, ← PMF.uniformOfFintype_prod]
      simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def, combine, Equiv.coe_fn_mk]
      rfl
    _ = (PMF.pi payloadLaws).bind (selectorSimulatedPowers next) := by
      unfold all
      have laws : payloadLaws = fun p => (PMF.uniformOfFintype (T × T)).map (part p) :=
        funext fun p => (hp p).symm
      rw [laws]
      rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.bind_map]
      rfl
    _ = _ := by
      unfold payloadLaws selectorUniformMasks
      rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.bind_map]
      rfl

end Obfuscation.FE1

end
