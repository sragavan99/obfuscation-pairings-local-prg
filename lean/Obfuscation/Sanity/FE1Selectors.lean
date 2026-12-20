module

public import Obfuscation.Statements.def_selector
public import Obfuscation.Statements.lem_masked_shares
public import Obfuscation.Statements.lem_selector_correct
public import Obfuscation.Statements.lem_missing_entries
public import Obfuscation.Defs.FE1.EncodedSelector

/-! Boundary checks for the selector words, flag, and omitted fields. -/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

-- The two digits of 6 in base 4 are 1 and 2. Their words distinguish bit order.
example :
    let digits := privateSumDigits 6 ⟨6, by decide⟩
    let words := selectorDigitWords 6 digits
    (digits.1.val, digits.2.val) = (1, 2) ∧
      List.ofFn words.1 = [true, false] ∧ List.ofFn words.2 = [false, true] := by
  decide

-- The sentinel preserves the last zero of the underlying group word.
example :
    let word := selectorWriteField 5 [false, true, false]
    List.ofFn word = [false, true, false, true, false, false] ∧
      selectorReadField word = some [false, true, false] := by
  decide

example : selectorReadField (cap := 5) (fun _ => false) = none := by decide

-- The selector sentinel follows the raw word inside the group circuit's frame.
example (F : def_pairing) (κ : ℕ) (s : PairingSide) (raw : List Bool)
    (fits : raw.length ≤ (F.format κ).elementCap s) :
    selectorWriteEncodedElement F κ s
        (Cslib.BitString.ofList _ (Cslib.BitString.padWord ((F.format κ).elementCap s) raw)) =
      selectorWriteField _ raw := by
  unfold selectorWriteEncodedElement
  rw [Cslib.BitString.ofFn_ofList (Cslib.BitString.length_padWord fits)]
  simp only [Cslib.BitString.padWord, Cslib.Encoding.undelimit_delimit_append]

private def singleSelector : SelectionInstructions := ⟨0, 6, 1, 1, #[0], 2, 0, 0, 0⟩

-- A nonzero tape offset and opposite little-endian words identify both shift fields.
example (F : def_pairing) (κ : ℕ) :
    let word := singleSelector.selectorDrawWords F κ 3 [false, true, true, false, false, true]
    let shifts := word.decodedShifts (⟨0, by decide⟩, ⟨0, by decide⟩)
    (shifts.1.val, shifts.2.val) = (1, 2) := by
  rfl

private def lastBinaryGuess : SelectorGuess 1 := (⟨1, by decide⟩, ⟨1, by decide⟩)

-- Every guess has first component zero. Only the last guess has both components zero.
example : selectorFindZeroFlag 1 (fun _ : Fin 1 => false)
    (fun guess i _ => decide (guess ≠ lastBinaryGuess ∧ i = 1)) = some lastBinaryGuess := by
  decide

example : repairSelectorMatrix (0 : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 1 := by
  simp [repairSelectorMatrix]

example : repairSelectorColumn (0 : Fin 2 → ZMod 7) 1 = 0 ∧
    repairSelectorColumn (0 : Fin 2 → ZMod 7) 0 = 1 := by
  simp [repairSelectorColumn]

-- The positive-level key count has two components for every bit of every guess.
example : selectorKeyColumnCount (selectorPayloadLength 2 3) (digitBase 1) 2 = 336 := by
  decide

example (F : def_pairing) (κ : ℕ) : selectorPayloadSlot (selectorFlagBit F κ) = none := by
  rfl

/-- At sum six, a base-four high digit and a low digit carry distinct masks over the field. -/
example :
    let row : Fin 2 → ZMod 7 := fun i => if i = 0 then 2 else 5
    let masks : ZMod 7 × (Fin 2 → ZMod 7) := (3, fun i => if i = 0 then 1 else 4)
    let high := selectorHighExponents (r := 6) row masks ⟨1, by decide⟩
    let low := selectorLowExponents (r := 6) row masks ⟨2, by decide⟩
    (high.1, high.2 0, high.2 1) = (0, 2, 3) ∧
    (low.1, low.2 0, low.2 1) = (6, 3, 6) ∧
    (high.1 + low.1, high.2 0 + low.2 0, high.2 1 + low.2 1) = (6, 5, 2) := by
  decide

example (h : Statements.def_selector) (digits : SelectorGuess 6) :
    (selectorUniformShifts 6).map (fun shift =>
      (xorSelectorDigit digits.1 shift.1, xorSelectorDigit digits.2 shift.2)) = selectorUniformShifts 6 :=
  h.1 6 digits

/-- Equation (10) uses the unshifted base-four digits and a payload on component zero. -/
example (h : Statements.def_selector) (F : def_pairing) (κ : ℕ) (old next : F.Desc κ)
    (words : SelectorDrawWords F κ 6 3 (Fin 2) (Fin 3))
    (pk : QuadPublicKey F κ old 3 4) (coins : QuadEncTape (F.Scalar κ old))
    (position : Fin 2 × Fin 3 → Fin 4) :
    let tape := words.toCoins old next
    let base := fun pair => quadOmittedBase pk coins (position pair)
    selectorShareExponentiationCount 6 = 30 ∧
    (∀ bit g digit, (tape.matrix bit g digit).det ≠ 0) ∧
    (∀ bit c digit, tape.column bit c digit ≠ 0) ∧
    (∀ pair bit guess (sum : ℕ),
      let (hi, lo) := tape.unshift pair guess
      let mat := tape.matrix bit pair.1 guess.1
      let col := tape.column bit pair.2 guess.2
      let δ : F.Scalar κ next := (sum : F.Scalar κ next) -
        4 * (hi.val : F.Scalar κ next) - (lo.val : F.Scalar κ next)
      selectorOutput tape (base pair) coins.r₁ pair sum guess bit =
        fun i => mat.mulVec col i * δ +
          if i = 0 then selectorBitValue (selectorPayload tape (base pair) coins.r₁ pair guess bit) else 0) ∧
    (∀ pair guess,
      selectorPayload tape (base pair) coins.r₁ pair guess (selectorFlagBit F κ) = false) ∧
    (∀ pair guess bit hi, selectorPayloadSlot bit = some (.inl hi) →
      selectorPayload tape (base pair) coins.r₁ pair guess bit =
        selectorWrittenHigh tape (base pair) coins.r₁ pair guess.1 hi) ∧
    (∀ pair guess bit lo, selectorPayloadSlot bit = some (.inr lo) →
      selectorPayload tape (base pair) coins.r₁ pair guess bit =
        selectorWrittenLow tape coins.r₁ pair guess.2 lo) :=
  h.2 F κ old next words pk coins position

-- The uniform-sharing conclusion is an equality of joint laws.
example (h : Statements.lem_masked_shares) {r u v : ℕ} (F : def_pairing) (κ : ℕ) (old : F.Desc κ)
    (pk : QuadPublicKey F κ old u v) (coins : QuadEncTape (F.Scalar κ old)) (j : Fin v)
    (sum : Fin (digitBase r ^ 2)) (hs : sum.val ≤ r) :
    selectorMaskedSharesLaw (quadOmittedBase pk coins j) coins.r₁ (privateSumDigits r sum) =
      selectorUniformSharesLaw (quadOmitted pk coins j (sum.val : F.Scalar κ old)) :=
  (h F κ old pk coins j sum hs).2

-- A tape with a wrong guess cannot supply the zero flag, with no rank condition on its raw draws.
example (h : Statements.lem_selector_correct) {r M u v : ℕ} (hr : 0 < r) (hM : r ≤ M)
    (F : def_pairing) (κ : ℕ) (old next : F.Desc κ) (hOld : 4 * M < F.order κ old)
    (hNext : 4 * M < F.order κ next) {G C : Type} (tape : SelectorCoins F κ old next r G C)
    (pk : QuadPublicKey F κ old u v) (coins : QuadEncTape (F.Scalar κ old))
    (pair : G × C) (j : Fin v) (sum : Fin (digitBase r ^ 2)) (hs : sum.val ≤ r)
    (guess : SelectorGuess r) (wrong : guess ≠ tape.unshift pair (privateSumDigits r sum)) :
    selectorOutput tape (quadOmittedBase pk coins j) coins.r₁ pair sum.val guess (selectorFlagBit F κ) ≠ 0 :=
  fun zero => wrong (((h hM hr F κ old next hOld hNext tape pk coins pair j sum hs).1 guess).1 zero)

-- The restriction of the second vector to easy positions suffices for the transmitted fields.
example (h : Statements.lem_missing_entries) (F : def_pairing) (κ : ℕ) (d : F.Desc κ)
    (s : QuadSetupTape (F.Scalar κ d) 3 4) (coins : QuadEncTape (F.Scalar κ d))
    (z₁ : Fin 3 → F.Scalar κ d) (z₂ : Fin 4 → F.Scalar κ d) (omissions : Finset (Fin 4)) :
    let scheme := def_quad_scheme F κ 3 4
    let pk := (scheme.setupOnTape d s).publicKey
    let ct := scheme.encryptOnTape pk z₁ z₂ coins
    let E := quadOmittedAt ct 3
    let part := quadEncryptPartial pk coins z₁ omissions (fun j => z₂ j.val)
    (E.two = bracketElement F .two κ d ((Matrix.vecMul coins.r₂ s.a₂) 3 + z₂ 3) ∧
      (∀ i : Fin 2,
        E.one i = bracketElement F .one κ d
          ((Matrix.vecMul coins.r₀ (s.a₀ * s.w₀)) (.inl (i, 3)) + coins.r₁ i * z₂ 3)) ∧
      E = quadOmitted pk coins 3 (z₂ 3)) ∧
    quadErase ct omissions = part ∧ part.complete (fun j _ => quadOmitted pk coins j (z₂ j)) = ct :=
  let fields := h.1 F κ 3 4 d s coins z₁ z₂
  ⟨fields.1 3, fields.2 omissions⟩

example (h : Statements.lem_missing_entries) (s : Schedule 3)
    (a : Fin 2 → Addresses 3 8 2) (W : ForestRule 3 8) (weights : ForestWeights s a W 5)
    (hA : s.Admissible) (X : Fin 2 → Arrays 3 8 2) :
    let forest := descentForest s a W weights (by decide) (by decide) hA X
    ∀ node ∈ levelNodes forest 2, ∀ ν : Step 3, node.round = ν.round →
      privateSumCount s ν (a node.address.root) node.state.shape = 0 :=
  h.2 s a W weights (by decide) (by decide) hA X

end Obfuscation.FE1

end
