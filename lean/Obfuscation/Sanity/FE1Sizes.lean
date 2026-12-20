module

public import Obfuscation.Statements.lem_lengths
public import Obfuscation.Statements.lem_public_work
public import Obfuscation.Statements.lem_short_side
public import Obfuscation.Statements.thm_fe_sublinear
public import Obfuscation.Statements.thm_fe_1key
public import Obfuscation.Lib.FE1.Padding

/-!
Provenance: new-here — checks of `lem:lengths`, `lem:short-side`, `lem:public-work`,
`thm:fe-1key` (ii) and (ii′), and `lem:selector-realization`.

The length fixture accounts for the ciphertext omissions and selector masks. The arithmetic widths must match the selectors' ordered
slot lists at every shape. The public-work exponent precedes H and the
coefficient. The padding checks cover the two smallest gate increments,
the circuit-size floor margin and the fixed-width functional-key length field.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

private def testChoice : LengthChoice 2 where
  levelCounts t := if t.val = 0 then ⟨5, 4, 9⟩ else ⟨3, 3, 7⟩
  omissions t := if t.val = 0 then 2 else 0
  selectionCounts t := if t.val = 0 then [⟨⟨13, 1, 4, 2⟩, 2⟩] else []

example : testChoice.publicKeyBound 21 8 2 12 5 7 11 = 1009 := by
  decide

example : testChoice.functionalKeyBound 1009 75 11 = 1612 := by
  decide

example : testChoice.keyColumnsAt 8 2 1 0 = 192 := by
  decide

example : testChoice.keyColumnsAt 8 2 1 1 = 832 := by
  decide

example : testChoice.ciphertextBound 3 7 11 = 401 := by
  decide

-- The additional omission masks contribute exactly eighteen of these bits.
example : testChoice.encryptTapeBound 4 6 2 3 8 10 3 = 1806 := by
  decide

-- Vary the stored digit width independently to check that the shift charge reads it.
example : LengthChoice.selectionTapeBits 3 ⟨⟨13, 1, 4, 2⟩, 3⟩ = 1260 := by
  decide

example (node : SelectionInstructions) (F : def_pairing) (κ : ℕ) :
    (node.leftOrder F κ).length = node.leftCount F κ := by
  simp [SelectionInstructions.leftOrder, SelectionInstructions.leftCount, SelectionInstructions.triples,
    selectorLeftOrder, selectorTripleOrder, List.length_flatMap, List.map_const', List.sum_replicate,
    Nat.mul_comm, Nat.mul_assoc, Nat.add_comm]

example (node : SelectionInstructions) (F : def_pairing) (κ : ℕ) :
    (node.rightOrder F κ).length = node.rightCount F κ := by
  simp [SelectionInstructions.rightOrder, SelectionInstructions.rightCount, SelectionInstructions.triples,
    selectorRightOrder, selectorTripleOrder, List.length_flatMap, List.map_const', List.sum_replicate,
    Nat.mul_comm, Nat.mul_assoc, Nat.add_comm]

example (node : SelectionInstructions) (F : def_pairing) (κ : ℕ) :
    (node.outputOrder F κ).length = node.outputCount F κ := by
  simp [SelectionInstructions.outputOrder, SelectionInstructions.outputCount, SelectionInstructions.triples,
    selectorOutputOrder, selectorTripleOrder, selectorGuessOrder, selectorKeyColumnCount, pow_two,
    List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

example (hWork : Statements.lem_public_work) (B : SPRG.Family) (c : ℚ)
    (Y₀ e : ℕ) {F : def_pairing} (P : Theorem.PairingImplementation F) (jP : ℕ)
    (hB : B.Valid) (hP : P.Valid) (hc : 0 < c) (hY₀ : 32 ≤ Y₀) (hjP : 6 ≤ jP)
    (he : B.costExponent ≤ e) :
    ∃ _ : ℕ, ∀ H : ℕ, minimumRootDegree B c ≤ H → ∃ C_H : ℝ, 0 < C_H := by
  obtain ⟨a₁, chooseAt⟩ := hWork B c Y₀ e P jP hB hP hc hY₀ hjP he
  refine ⟨a₁, fun H hH => ?_⟩
  obtain ⟨C_H, positive, _⟩ := chooseAt H hH
  exact ⟨C_H, positive⟩

/-- At B = 4, the two smallest gaps use a unary gate or a binary gate. -/
example :
    circuitSize (fillCircuitSize (constBitCircuit 15 false) 0 2) = 20 ∧
    circuitSize (fillCircuitSize (constBitCircuit 14 true) 0 3) = 20 := by
  decide

private def smallNativeEncrypt : def_circuit (1 + 1) 1 :=
  Cslib.Circuits.Circuit.wiring Cslib.Circuits.Boolean.signature (fun _ => 0)

/-- Include actual tape and ciphertext port extensions at the smallest budget. -/
example :
    circuitSize smallNativeEncrypt = 4 ∧
    circuitSize (padEncryptionPorts smallNativeEncrypt (by decide : 1 ≤ 4) 4) = 14 ∧
    circuitSize (padEncryptionCircuit smallNativeEncrypt (by decide : 1 ≤ 4) 4 20 0) = 20 := by
  decide

example (word : def_bits 5) :
    evalCircuit (padEncryptionCircuit smallNativeEncrypt (by decide : 1 ≤ 4) 4 20 0) word =
      fun j : Fin 4 => if j = 0 then word 0 else false := by
  rw [eval_padEncryptionCircuit]
  funext j
  fin_cases j <;> rfl

example (budget : ℝ) (hbudget : 4 ≤ budget) :
    4 * budget + 1 ≤ (Nat.floor (5 * budget) : ℝ) - 2 :=
  w124_floor_margin hbudget

example : functionalKeyLengthWidth 3 = 2 ∧ paddedFunctionalKeyWidth 3 = 5 ∧
    padFunctionalKey 3 [true, false] = [false, true, true, false, false] ∧
    readPaddedFunctionalKey 3 [false, true, true, false, false] = some [true, false] := by
  decide

example : readPaddedFunctionalKey 0 (padFunctionalKey 0 []) = some [] ∧
    readPaddedFunctionalKey 2 [true, true, true, false] = none := by
  exact ⟨read_padFunctionalKey (by decide), by decide⟩

/-- The bound on the order of the encoded formula is a separate clause.
Its exponent is fixed before the choice of H and then the coefficient. -/
example (hShort : Statements.lem_short_side) (B : SPRG.Family) (c : ℚ)
    (Y₀ e : ℕ) {F : def_pairing} (P : Theorem.PairingImplementation F) (jP : ℕ)
    (hB : B.Valid) (hP : P.Valid) (hc : 0 < c) (hY₀ : 32 ≤ Y₀) (hjP : 6 ≤ jP)
    (H : ℕ) (hH : minimumRootDegree B c ≤ H) (I : Instance)
    (hMu : 0 < I.security) (hN : 0 < I.messageWidth) (hTau : 0 < I.functionCap) :
    let C : Constants := ⟨Y₀, H, e⟩
    let W := I.groupW B c C
    let hS := I.shareCount B c C
    let ellP := I.drawBits B c C P jP
    2 * formulaCap ellP W hS ≤ 2 ^ 514 * OpenPower.formulaAuxLength ellP W hS ^ 128 := by
  obtain ⟨E, _, hHBounds⟩ := hShort B c Y₀ e P jP hB hP hc hY₀ hjP
  obtain ⟨K, _, hBounds⟩ := hHBounds H hH
  exact (hBounds I hMu hN hTau).2.2.2.2.2.1

-- The inequality must also transfer the unpadded circuit-size bound.
example (hSublinear : Statements.thm_fe_sublinear) (B : SPRG.Family) (c : ℚ)
    (Y₀ e a₁ : ℕ) (hd : 0 < B.arity) (hs : 0 < B.stretch) (hc : 0 < c) (hY₀ : 32 ≤ Y₀)
    (coefficient : ℝ) (hCoefficient : 0 < coefficient) (I : Instance)
    (hMu : 0 < I.security) (hN : 0 < I.messageWidth) (hTau : 0 < I.functionCap)
    (publicKeyBits ciphertextBits tapeBits circuitCost : ℕ) :
    let b := stretchDenominator B
    let j := powerDenominator c
    let aStar := 2 + a₁ + 8 * j * (b + 1)
    let H := max (minimumRootDegree B c) (Nat.ceil (4 * (aStar : ℝ) / gamma B))
    let K := 2 ^ (2 * b + 6) * Nat.ceil coefficient
    let Q₀ := 2 * (Y₀ + 36 + levelCount B + j + b)
    let AStar := 2 + aStar + Nat.clog 2 (2 + K * Q₀ ^ aStar)
    let C : Constants := ⟨Y₀, H, e⟩
    let rawBound := coefficient * (I.innerY B c C : ℝ) ^ a₁ *
      (I.matrixWidth B c C : ℝ) ^ (2 - gamma B)
    let budget := FEBudget I.security I.messageWidth I.functionCap AStar (saving B)
    (publicKeyBits : ℝ) ≤ rawBound → (ciphertextBits : ℝ) ≤ rawBound →
    (tapeBits : ℝ) ≤ rawBound → (circuitCost : ℝ) ≤ rawBound →
      (circuitCost : ℝ) ≤ budget := by
  intro b j aStar H K Q₀ AStar C rawBound budget hPk hCt hTape hCircuit
  have transfer := (hSublinear B c Y₀ e a₁ hd hs hc hY₀ coefficient hCoefficient
    I hMu hN hTau).2 publicKeyBits ciphertextBits tapeBits circuitCost hPk hCt hTape hCircuit
  exact transfer.2.2.2

end Obfuscation.FE1

end
