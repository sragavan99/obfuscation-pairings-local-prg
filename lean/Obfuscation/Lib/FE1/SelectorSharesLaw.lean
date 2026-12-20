module

public import Obfuscation.Defs.FE1.SelectorPayload
public import Obfuscation.Lib.FE1.SelectorDigitsLaw
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Outside Lean: Cslib.Probability.PMF (uniformOfFintype_map_equiv), cslib-frontier's
PrimeOrderGroupFamily.smul_generator_surjective, and Mathlib's module and additive group identities.

Checks componentwise reconstruction and the exact uniform-mask laws for omitted triples.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability Bilinear

variable {F : def_pairing} {κ r u v : ℕ} {d : F.Desc κ}

theorem quadOmitted_ext {x y : QuadOmitted F κ d}
    (h₂ : x.two = y.two) (h₁ : ∀ i, x.one i = y.one i) : x = y := by
  cases x
  cases y
  congr
  exact funext h₁

private theorem quadOmitted_add_assoc (a b c : QuadOmitted F κ d) :
    (a.add b).add c = a.add (b.add c) :=
  quadOmitted_ext (add_assoc _ _ _) (fun _ => add_assoc _ _ _)

private theorem bracketOmitted_add (a b : SelectorMasks F κ d) :
    bracketOmitted (a + b) = (bracketOmitted a).add (bracketOmitted b) := by
  apply quadOmitted_ext
  · exact add_smul _ _ _
  · intro i
    exact add_smul _ _ _

private theorem bracketOmitted_neg (a : SelectorMasks F κ d) :
    bracketOmitted (-a) = (bracketOmitted a).neg := by
  apply quadOmitted_ext
  · exact neg_smul _ _
  · intro i
    exact neg_smul _ _

private theorem bracketOmitted_surjective :
    Function.Surjective (bracketOmitted (F := F) (κ := κ) (d := d)) := by
  intro E
  obtain ⟨two, htwo⟩ := F.family.G₁.toFamily.smul_generator_surjective (F.publicDesc κ d) E.two
  have hone i := F.family.G₀.smul_generator_surjective (F.publicDesc κ d) (E.one i)
  choose one h using hone
  exact ⟨(two, one), quadOmitted_ext htwo h⟩

private def shareExponents (row : Fin 2 → F.Scalar κ d) (t : F.Scalar κ d) :
    SelectorMasks F κ d :=
  (t, fun i => row i * t)

private theorem shareExponents_add (row : Fin 2 → F.Scalar κ d) (a b : F.Scalar κ d) :
    shareExponents row a + shareExponents row b = shareExponents row (a + b) := by
  apply Prod.ext
  · rfl
  · funext i
    exact (mul_add _ _ _).symm

private theorem digitCast_sum (sum : Fin (digitBase r ^ 2)) :
    (((digitBase r * (privateSumDigits r sum).1.val : ℕ) : F.Scalar κ d) +
      ((privateSumDigits r sum).2.val : F.Scalar κ d)) = (sum.val : F.Scalar κ d) := by
  rw [← Nat.cast_add, ← privateSumDigits_spec sum]

theorem selectorShares_add (pk : QuadPublicKey F κ d u v)
    (coins : QuadEncTape (F.Scalar κ d)) (j : Fin v)
    (sum : Fin (digitBase r ^ 2)) (m : SelectorMasks F κ d) :
    (selectorHighShare (quadOmittedBase pk coins j) coins.r₁ m (privateSumDigits r sum).1).add
        (selectorLowShare coins.r₁ m (privateSumDigits r sum).2) =
      quadOmitted pk coins j (sum.val : F.Scalar κ d) := by
  let hi : F.Scalar κ d := (digitBase r * (privateSumDigits r sum).1.val : ℕ)
  let lo : F.Scalar κ d := (privateSumDigits r sum).2.val
  let base := quadOmittedBase pk coins j
  change (base.add (bracketOmitted (shareExponents coins.r₁ hi + m))).add
      (bracketOmitted (shareExponents coins.r₁ lo - m)) =
    base.add (bracketOmitted (shareExponents coins.r₁ (sum.val : F.Scalar κ d)))
  rw [← digitCast_sum (F := F) (κ := κ) (d := d) sum]
  change _ = base.add (bracketOmitted (shareExponents coins.r₁ (hi + lo)))
  rw [quadOmitted_add_assoc, ← bracketOmitted_add, ← shareExponents_add]
  congr 2
  abel

private theorem selectorMaskedShares_translate (pk : QuadPublicKey F κ d u v)
    (coins : QuadEncTape (F.Scalar κ d)) (j : Fin v)
    (sum : Fin (digitBase r ^ 2)) (m : SelectorMasks F κ d) :
    let E := quadOmitted pk coins j (sum.val : F.Scalar κ d)
    let digits := privateSumDigits r sum
    let shift := shareExponents coins.r₁ (digits.2.val : F.Scalar κ d)
    (selectorHighShare (quadOmittedBase pk coins j) coins.r₁ m digits.1,
      selectorLowShare coins.r₁ m digits.2) =
      (E.add (bracketOmitted (m - shift)), (bracketOmitted (m - shift)).neg) := by
  let hi : F.Scalar κ d := (digitBase r * (privateSumDigits r sum).1.val : ℕ)
  let lo : F.Scalar κ d := (privateSumDigits r sum).2.val
  let base := quadOmittedBase pk coins j
  apply Prod.ext
  · change base.add (bracketOmitted (shareExponents coins.r₁ hi + m)) =
      (base.add (bracketOmitted (shareExponents coins.r₁ (sum.val : F.Scalar κ d)))).add
        (bracketOmitted (m - shareExponents coins.r₁ lo))
    rw [← digitCast_sum (F := F) (κ := κ) (d := d) sum]
    change _ = (base.add (bracketOmitted (shareExponents coins.r₁ (hi + lo)))).add _
    rw [← shareExponents_add, quadOmitted_add_assoc, ← bracketOmitted_add]
    rw [show (shareExponents coins.r₁ hi + shareExponents coins.r₁ lo) +
      (m - shareExponents coins.r₁ lo) = shareExponents coins.r₁ hi + m by abel]
  · change bracketOmitted (shareExponents coins.r₁ lo - m) =
      (bracketOmitted (m - shareExponents coins.r₁ lo)).neg
    rw [← bracketOmitted_neg, neg_sub]

theorem selectorMaskedSharesLaw_translate (pk : QuadPublicKey F κ d u v)
    (coins : QuadEncTape (F.Scalar κ d)) (j : Fin v) (sum : Fin (digitBase r ^ 2)) :
    selectorMaskedSharesLaw (quadOmittedBase pk coins j) coins.r₁ (privateSumDigits r sum) =
      selectorTranslatedSharesLaw (quadOmitted pk coins j (sum.val : F.Scalar κ d)) := by
  let shift : SelectorMasks F κ d :=
    shareExponents coins.r₁ ((privateSumDigits r sum).2.val : F.Scalar κ d)
  let translation := Equiv.subRight shift
  unfold selectorMaskedSharesLaw selectorTranslatedSharesLaw selectorUniformMasks
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv translation, PMF.map_comp]
  apply congrArg (fun f => (PMF.uniformOfFintype (SelectorMasks F κ d)).map f)
  funext m
  exact selectorMaskedShares_translate pk coins j sum m

theorem selectorTranslatedSharesLaw_uniform (E : QuadOmitted F κ d) :
    selectorTranslatedSharesLaw E = selectorUniformSharesLaw E := by
  obtain ⟨e, he⟩ := bracketOmitted_surjective E
  subst E
  let translation := Equiv.addLeft e
  unfold selectorTranslatedSharesLaw selectorUniformSharesLaw selectorUniformMasks
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv translation, PMF.map_comp]
  apply congrArg (fun f => (PMF.uniformOfFintype (SelectorMasks F κ d)).map f)
  funext m
  change ((bracketOmitted e).add (bracketOmitted m), (bracketOmitted m).neg) =
    selectorUniformShares (bracketOmitted e) (e + m)
  unfold selectorUniformShares
  rw [bracketOmitted_add]
  apply Prod.ext
  · rfl
  · apply quadOmitted_ext
    · change -(bracketOmitted m).two =
        (bracketOmitted e).two + -((bracketOmitted e).two + (bracketOmitted m).two)
      abel
    · intro i
      change -(bracketOmitted m).one i =
        (bracketOmitted e).one i + -((bracketOmitted e).one i + (bracketOmitted m).one i)
      abel

end Obfuscation.FE1

end
