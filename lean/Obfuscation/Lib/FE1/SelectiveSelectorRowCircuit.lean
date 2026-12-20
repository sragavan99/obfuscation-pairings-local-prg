module

public import Obfuscation.Lib.FE1.SelectiveScalarWord
public import Obfuscation.Lib.FE1.SelectorHybridPlacement
public import Obfuscation.Defs.FE1.SelectorLists
import Obfuscation.Lib.FE1.OrderQuadCodec
public import Obfuscation.Lib.TrackC.QuadChallengeInputs

/-!
Outside Lean: Mathlib's `Fin.sum_univ_two`, `Fin.append_left`, `Fin.append_right`,
`finProdFinEquiv`, `Fintype.equivFin`, `Nat.cast_sub` arithmetic and finite scalar laws.
Checks the source-two selector row reduction on the live encoded receiving
description, including modular conversion of the fixed fair draw words.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear

variable {F : def_pairing} {κ r : ℕ} {G C A : Type} [Fintype G] [Fintype C]

abbrev SelectorRowWidth (r : ℕ) (C : Type) [Fintype C] := Fintype.card C * digitBase r

abbrev SelectorActiveRow (F : def_pairing) (κ r : ℕ) (G : Type) [Fintype G] :=
  Fin (selectorComparisonCount (SelectorPayloadLength F κ) (Fintype.card G) (digitBase r))

abbrev SelectorRowChallenge (F : def_pairing) (κ r : ℕ) (C : Type) [Fintype C] :=
  MDDHChallenge F κ 2 (SelectorRowWidth r C) 1

abbrev SelectorRowSource (F : def_pairing) (κ r : ℕ) (C : Type) [Fintype C] :=
  encodeMDDHChallenge F κ .two 2 (SelectorRowWidth r C) 1

abbrev SelectorRowWeights (F : def_pairing) (κ r : ℕ) (G C R : Type) :=
  (SelectorRowIndex F κ r G → Fin 2 → R) ×
  (SelectorPayloadBit F κ → (C × SelectorDigit r) → Fin 2 → R) ×
  (SelectorProductIndex F κ r G C → R)

/-- The receiving challenge uses the same column numbering as the row law. -/
def selectorRowColumnIndex : (C × SelectorDigit r) ≃ Fin (SelectorRowWidth r C) :=
  (Equiv.prodCongr (Fintype.equivFin C) (Equiv.refl _)).trans finProdFinEquiv

/-- Reduction of each auxiliary field draw uses the modulus of the live description. -/
def selectorRowWeightsOnTape {ell : ℕ} (d : F.Desc κ)
    (tape : SelectorRowWeights F κ r G C (def_bits ell)) :
    SelectorRowWeights F κ r G C (F.Scalar κ d) :=
  (fun row i => modPDraw (tape.1 row i), fun bit col i => modPDraw (tape.2.1 bit col i),
    fun entry => modPDraw (tape.2.2 entry))

/-- The active response supplies one row. Every later row for its payload bit
uses the challenge columns, and other rows use the auxiliary field draws. -/
def selectorInjectedProduct (active : SelectorActiveRow F κ r G)
    (X : SelectorRowChallenge F κ r C) (weights : SelectorRowWeights F κ r G C (F.Scalar κ X.desc))
    (row : SelectorRowIndex F κ r G) (col : C × SelectorDigit r) : F.Scalar κ X.desc :=
  let id := selectorRowIndexEquiv row
  let index := selectorRowColumnIndex col
  let activeBit := (selectorRowIndexEquiv.symm active).1
  if id = active then X.response index 0
  else if id.val < active.val then weights.2.2 (row, col)
  else ∑ a : Fin 2, weights.1 row a *
    (if row.1 = activeBit then X.matrix index a else weights.2.1 row.1 col a)

def selectorShiftTape (data : SelectorData F κ r G C A) (shifts : G × C → SelectorGuess r)
    (next : F.Desc κ) : SelectorCoins F κ data.old next r G C :=
  ⟨shifts, fun _ _ _ => 0, fun _ _ _ => 0, data.masks⟩

/-- The output of the injected row computation before the rest of the FE view is assembled. -/
def selectorInjectedPowers (active : SelectorActiveRow F κ r G)
    (X : SelectorRowChallenge F κ r C) (weights : SelectorRowWeights F κ r G C (F.Scalar κ X.desc))
    (data : SelectorData F κ r G C A) (shifts : G × C → SelectorGuess r) :
    SelectorPowers F κ X.desc r G C :=
  let tape := selectorShiftTape data shifts X.desc
  fun pair guess bit entry =>
    let product := selectorInjectedProduct active X weights (bit, pair.1, guess.1, entry) (pair.2, guess.2)
    let delta := selectorDifference tape pair (data.sum pair).val guess
    let payload := selectorPayload tape (data.base pair) data.row pair guess bit
    bracketElement F .two κ X.desc (product * delta + if entry = 0 then selectorBitValue payload else 0)

namespace SelectorRowCircuit

def processor (F : def_pairing) (κ r : ℕ) (C : Type) [Fintype C] :
    QuadProcessor F κ (SelectorRowSource F κ r C) where
  desc X := X.desc
  readDesc := (QuadComputes.project (Fin.castAdd _)).eq_output fun X => quadMddh_description F κ _ .two X

private theorem matrix (a : Fin 2) (j : Fin (SelectorRowWidth r C)) :
    (processor F κ r C).GroupComputes .two
      (fun X => bracketElement F .two κ X.desc (X.matrix j a)) 0 := by
  refine (QuadComputes.project (fun k => Fin.natAdd _ (Fin.castAdd _
    (finProdFinEquiv (finProdFinEquiv (j, a), k))))).eq_output ?_
  intro X
  funext k
  simp only [SelectorRowSource, processor, encodeMDDHChallenge, bitsAppend, Fin.append_right, Fin.append_left,
    encodeGroupMatrix, Equiv.symm_apply_apply, def_bracket, SourceSide.groupSide]

private theorem response (j : Fin (SelectorRowWidth r C)) :
    (processor F κ r C).GroupComputes .two
      (fun X => bracketElement F .two κ X.desc (X.response j 0)) 0 := by
  refine (QuadComputes.project (fun k => Fin.natAdd _ (Fin.natAdd _
    (finProdFinEquiv (finProdFinEquiv (j, (0 : Fin 1)), k))))).eq_output ?_
  intro X
  funext k
  simp only [SelectorRowSource, processor, encodeMDDHChallenge, bitsAppend, Fin.append_right,
    encodeGroupMatrix, Equiv.symm_apply_apply, def_bracket, SourceSide.groupSide]

/-- Gate charge for one public-width scalar word converted to a canonical field element. -/
def drawCharge (F : def_pairing) (κ width : ℕ) : ℕ :=
  width + F.gateBound κ + (F.scalarLength κ + width * (22 * (F.scalarLength κ + 1) + 3))

private theorem draw {ell : ℕ} (raw : def_bits ell) :
    (processor F κ r C).ScalarComputes
      (fun X => modPDraw (p := F.order κ X.desc) raw) (drawCharge F κ ell) :=
  (processor F κ r C).scalarWord (QuadComputes.const raw)

private theorem natCast {ell value : ℕ} (fit : value < 2 ^ ell) :
    (processor F κ r C).ScalarComputes (fun _ => (value : (processor F κ r C).Scalar _))
      (drawCharge F κ ell) := by
  apply (draw (F := F) (κ := κ) (C := C) (r := r) (pairingNatWord ell value)).eq_output
  intro X
  simp only [modPDraw, natWord_value fit]
  rfl

private theorem product {ell : ℕ} (active : SelectorActiveRow F κ r G)
    (tape : SelectorRowWeights F κ r G C (def_bits ell)) (row : SelectorRowIndex F κ r G)
    (col : C × SelectorDigit r) :
    (processor F κ r C).GroupComputes .two
      (fun X => bracketElement F .two κ X.desc
        (selectorInjectedProduct active X (selectorRowWeightsOnTape X.desc tape) row col))
      (4 * drawCharge F κ ell + 7 * quadProcessorUnit F κ) := by
  let P := processor F κ r C
  let j := selectorRowColumnIndex col
  let U := quadProcessorUnit F κ
  let D := drawCharge F κ ell
  have hMake (a : Fin 2) : P.GroupComputes .two
      (fun X => bracketElement F .two κ X.desc
        (modPDraw (tape.1 row a) *
          (if row.1 = (selectorRowIndexEquiv.symm active).1 then X.matrix j a
           else modPDraw (tape.2.1 row.1 col a)))) (2 * D + 3 * U) := by
    by_cases hBit : row.1 = (selectorRowIndexEquiv.symm active).1
    · simp only [hBit, ite_true]
      refine ((P.groupSmul (draw (tape.1 row a)) (matrix a j)).eq_output ?_).budget ?_
      · intro X
        congr 1
        simp only [bracketElement, mul_smul]
        rfl
      · change D + 0 + U ≤ 2 * D + 3 * U
        omega
    · simp only [hBit, ite_false]
      apply (P.bracket .two (P.scalarMul (draw (tape.1 row a)) (draw (tape.2.1 row.1 col a)))).budget
      change D + D + U + 2 * U ≤ 2 * D + 3 * U
      omega
  by_cases isActive : selectorRowIndexEquiv row = active
  · simp only [selectorInjectedProduct, isActive, ite_true]
    exact (response j).budget (Nat.zero_le _)
  by_cases earlier : (selectorRowIndexEquiv row).val < active.val
  · simp only [selectorInjectedProduct, isActive, earlier, ite_false, ite_true, selectorRowWeightsOnTape]
    apply (P.bracket .two (draw (tape.2.2 (row, col)))).budget
    change D + 2 * U ≤ 4 * D + 7 * U
    omega
  · simp only [selectorInjectedProduct, isActive, earlier, ite_false, Fin.sum_univ_two,
      selectorRowWeightsOnTape]
    refine ((P.groupAdd (hMake 0) (hMake 1)).eq_output ?_).budget ?_
    · intro X
      congr 1
      simp only [bracketElement, add_smul]
      rfl
    · change (2 * D + 3 * U) + (2 * D + 3 * U) + U ≤ 4 * D + 7 * U
      omega

/-- Gate charge of one encoded output element, including every operation of
its live scalar reduction and group arithmetic. -/
def entryCharge (F : def_pairing) (κ r ell : ℕ) : ℕ :=
  4 * drawCharge F κ ell + 2 * drawCharge F κ (2 * digitExponent r) + 13 * quadProcessorUnit F κ

theorem entry {ell : ℕ} (active : SelectorActiveRow F κ r G)
    (tape : SelectorRowWeights F κ r G C (def_bits ell))
    (data : SelectorData F κ r G C A) (shifts : G × C → SelectorGuess r)
    (pair : G × C) (guess : SelectorGuess r) (bit : SelectorPayloadBit F κ) (out : Fin 2) :
    (processor F κ r C).GroupComputes .two
      (fun X => selectorInjectedPowers active X (selectorRowWeightsOnTape X.desc tape) data shifts pair guess bit out)
      (entryCharge F κ r ell) := by
  let P := processor F κ r C
  let U := quadProcessorUnit F κ
  let D := drawCharge F κ ell
  let DD := drawCharge F κ (2 * digitExponent r)
  let preTape := selectorShiftTape data shifts data.old
  let unshifted := preTape.unshift pair guess
  let target := (data.sum pair).val
  let guessIndex := digitBase r * unshifted.1.val + unshifted.2.val
  have fitTarget : target < 2 ^ (2 * digitExponent r) := by
    simpa only [target, digitBase, ← Nat.pow_mul, Nat.mul_comm] using (data.sum pair).isLt
  have fitGuess : guessIndex < 2 ^ (2 * digitExponent r) := by
    have h := (finProdFinEquiv unshifted).isLt
    change unshifted.2.val + digitBase r * unshifted.1.val < digitBase r * digitBase r at h
    simpa only [guessIndex, digitBase, ← pow_add, ← two_mul, Nat.add_comm] using h
  have hDelta := P.scalarSub (natCast (F := F) (κ := κ) (C := C) (r := r) fitTarget)
    (natCast (F := F) (κ := κ) (C := C) (r := r) fitGuess)
  have delta : P.ScalarComputes
      (fun X => selectorDifference (selectorShiftTape data shifts X.desc) pair target guess) (DD + DD + U) := by
    apply hDelta.eq_output
    intro X
    apply congrArg (F.encodeScalar κ X.desc)
    change (target : F.Scalar κ X.desc) - (guessIndex : F.Scalar κ X.desc) =
      (target : F.Scalar κ X.desc) - ((digitBase r : F.Scalar κ X.desc) * unshifted.1.val) - unshifted.2.val
    simp only [guessIndex, Nat.cast_add, Nat.cast_mul, sub_sub]
  let b := selectorPayload preTape (data.base pair) data.row pair guess bit
  have hp : P.ScalarComputes (fun _ => if out = 0 then selectorBitValue b else 0) U := by
    by_cases ho : out = 0
    · cases b
      · apply (P.scalarZero.budget (Nat.zero_le U)).eq_output
        intro X
        simp only [ho, ite_true, selectorBitValue, Bool.false_eq_true, ite_false]
      · apply P.scalarOne.eq_output
        intro X
        simp only [ho, ite_true, selectorBitValue]
    · apply (P.scalarZero.budget (Nat.zero_le U)).eq_output
      intro X
      simp only [ho, ite_false]
  have hProd := product active tape (bit, pair.1, guess.1, out) (pair.2, guess.2)
  refine ((P.groupAdd (P.groupSmul delta hProd) (P.bracket .two hp)).eq_output ?_).budget ?_
  · intro X
    congr 1
    simp only [selectorInjectedPowers, bracketElement, b, add_smul]
    rw [mul_comm, mul_smul]
    rfl
  · change (DD + DD + U + (4 * D + 7 * U) + U) + (U + 2 * U) + U ≤ 4 * D + 2 * DD + 13 * U
    omega

/-- Compile every source-two word used by a subsequent processor, in any
fixed ordering of the public addresses. -/
theorem powers {ell count : ℕ} (active : SelectorActiveRow F κ r G)
    (tape : SelectorRowWeights F κ r G C (def_bits ell))
    (data : SelectorData F κ r G C A) (shifts : G × C → SelectorGuess r)
    (wires : Fin count → SelectorOutputSlot F κ r G C × Fin (F.elementLength .two κ)) :
    QuadComputes (SelectorRowSource F κ r C) (fun X j =>
      let p := (wires j).1
      F.encode .two κ X.desc
        (selectorInjectedPowers active X (selectorRowWeightsOnTape X.desc tape) data shifts p.1 p.2.1 p.2.2.1 p.2.2.2)
        (wires j).2) (Fintype.card (SelectorOutputSlot F κ r G C) * entryCharge F κ r ell) :=
  QuadComputes.family_uniform (fun p X => F.encode .two κ X.desc
    (selectorInjectedPowers active X (selectorRowWeightsOnTape X.desc tape) data shifts
      p.1 p.2.1 p.2.2.1 p.2.2.2)) wires
    (fun p => entry active tape data shifts p.1 p.2.1 p.2.2.1 p.2.2.2)

end SelectorRowCircuit

end Obfuscation.FE1

end
