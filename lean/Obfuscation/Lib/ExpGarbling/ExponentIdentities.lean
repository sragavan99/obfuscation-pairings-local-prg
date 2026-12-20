module

public import Obfuscation.Defs.ExpGarbling.Evaluation

/-!
Outside Lean: `CslibFrontier.Foundations.Data.BitString.BitVec`
(`Cslib.BitString.getLsbD_equivBitVec`),
`CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup`
(`PrimeOrderGroupFamily.generator_ne_zero`),
`CslibFrontier.Crypto.Computational.Pairing`
(`PairingGroupFamily.pair_smul_generator_smul_generator`, via `pair_bracketElement`),
`Mathlib.Logic.Equiv.Fin.Basic` (`finProdFinEquiv`),
`Mathlib.Algebra.BigOperators.Ring.Finset` (`Nat.cast_sum`), and Mathlib's
module arithmetic (`mul_smul`, `add_smul`, `Finset.sum_smul`).

The fixed row number preserves the full colour tuple. Computing each pad
from the entries of [B]₂ has the same effect as bracketing its integer dot
product. Consequently stripping those pads from the selected power of `eq:exp-row`
leaves the bracket of the intended Boolean label bit, on every tape.
-/

@[expose] public section

namespace Obfuscation.ExpGarbling

open Routing

theorem labelColour_label {q ellP : ℕ} (coins : WireCoins q ellP) (v : Position q) (b : Bool) :
    labelColour (label coins v b) = (b ^^ wireMask coins v) := by
  have h : Fin.last (2 * ellP) = Fin.natAdd (2 * ellP) (0 : Fin 1) := rfl
  simp only [labelColour, label, h, Fin.addCases_right]

private theorem colourWord_colourCode {n : ℕ} (colours : def_bits n) :
    colourWord n (colourCode colours).val = colours := by
  funext i
  exact Cslib.BitString.getLsbD_equivBitVec colours i

@[simp] theorem scalarTrack_index {q ellP : ℕ} (track : Track q) (band : ScalarBand ellP) :
    scalarTrack (scalarIndex track band) = track := by
  have inverse := finProdFinEquiv.symm_apply_apply (track.number, scalarBandIndex band)
  change Track.ofNumber
    (finProdFinEquiv.symm (finProdFinEquiv (track.number, scalarBandIndex band))).1 = track
  rw [inverse, Track.ofNumber_number]

@[simp] theorem scalarBand_index {q ellP : ℕ} (track : Track q) (band : ScalarBand ellP) :
    scalarBand (scalarIndex track band) = band := by
  have inverse := finProdFinEquiv.symm_apply_apply (track.number, scalarBandIndex band)
  have hmod : (scalarIndex track band).modNat = scalarBandIndex band := congrArg Prod.snd inverse
  unfold scalarBand
  rw [hmod]
  dsimp only [scalarBandOfOrdinal]
  cases band with
  | source k => simp [scalarBandIndex, k.isLt]
  | gate row k =>
    have below : ellM ellP + (finProdFinEquiv (row, k)).val < 65 * ellM ellP := by
      have := (finProdFinEquiv (row, k)).isLt
      omega
    have above : ¬ellM ellP + (finProdFinEquiv (row, k)).val < ellM ellP := by omega
    simp only [scalarBandIndex, above, dite_false, below, dite_true, Nat.add_sub_cancel_left]
    have recovered := finProdFinEquiv.symm_apply_apply (row, k)
    exact congrArg (fun (parts : Fin 64 × Fin (ellM ellP)) => ScalarBand.gate parts.1 parts.2) recovered
  | mask => simp [scalarBandIndex, show ¬65 * ellM ellP < ellM ellP by omega]

/-- The prescribed source coordinate is its active label bit when the wire is a source. -/
theorem scalarExponent_source {q n o ellP : ℕ} (layout : Layout q n o) (coins : WireCoins q ellP)
    (x : def_bits n) (rawB : def_bits (NB ellP)) (v : Position q) (k : Fin (ellM ellP)) :
    scalarExponent layout coins x rawB v.site (scalarIndex v.track (.source k)) =
      (((sourceValue x (layout.cell v)).map (fun b => label coins v b k)).getD false).toNat := by
  simp only [scalarExponent, scalarTrack_index, scalarBand_index]
  rfl

/-- The output mask is present at a designated wire, regardless of output-read multiplicity. -/
theorem scalarExponent_mask {q n o ellP : ℕ} (layout : Layout q n o) (coins : WireCoins q ellP)
    (x : def_bits n) (rawB : def_bits (NB ellP)) (j : Fin o) :
    scalarExponent layout coins x rawB (layout.output j).site
      (scalarIndex (layout.output j).track .mask) = (wireMask coins (layout.output j)).toNat := by
  have h : isOutput layout (layout.output j) = true :=
    List.any_eq_true.mpr ⟨j, List.mem_finRange j, by simp⟩
  simp only [scalarExponent, scalarTrack_index, scalarBand_index]
  simp only [scalarExponentAt, h, ite_true]

private theorem scalarExponent_gate {q n o ellP : ℕ} (layout : Layout q n o) (coins : WireCoins q ellP)
    (x : def_bits n) (rawB : def_bits (NB ellP)) {v : Position q} (g : Gate v)
    (isGate : layout.cell v = .gate g) (colours : def_bits g.arity) (k : Fin (ellM ellP)) :
    scalarExponent layout coins x rawB v.site (scalarIndex v.track (.gate (selectedRow g.arity_le colours) k)) =
      gateRowExponent coins (matrixB rawB) g colours k := by
  have h : (selectedRow g.arity_le colours).val < 2 ^ g.arity := (colourCode colours).isLt
  have hc : colourWord g.arity (selectedRow g.arity_le colours).val = colours :=
    colourWord_colourCode colours
  simp only [scalarExponent, scalarTrack_index, scalarBand_index]
  simp only [scalarExponentAt, isGate, h, ite_true, hc]

/-- The canonical target powers of zero and one read as their respective bits. -/
theorem readBit_bracket (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (b : Bool) :
    readBit F κ d (bracketElement F .target κ d (b.toNat : F.Scalar κ d)) = b := by
  have nonzero : bracketElement F .target κ d 1 ≠ bracketElement F .target κ d 0 := by
    simp only [bracketElement, one_smul, zero_smul]
    change F.family.GT.generator (F.publicDesc κ d) ≠ 0
    exact F.family.GT.generator_ne_zero (F.publicDesc κ d)
  have distinct : F.encode .target κ d (bracketElement F .target κ d 1) ≠
      F.encode .target κ d (bracketElement F .target κ d 0) :=
    fun h => nonzero ((F.format κ).encode_injective .target d h)
  cases b <;> simp [readBit, distinct]

private theorem pairedB (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {ellP : ℕ}
    (rawB : def_bits (NB ellP)) (i : Fin 2) (column : Fin (wB ellP)) :
    F.pairing κ d (F.generator .one κ d) (sentB F κ d rawB i column) =
      bracketElement F .target κ d (matrixB rawB i column : F.Scalar κ d) := by
  rw [show F.generator .one κ d = bracketElement F .one κ d 1 by simp [bracketElement]]
  change F.pairing κ d (bracketElement F .one κ d 1)
    (bracketElement F .two κ d (matrixB rawB i column : F.Scalar κ d)) = _
  rw [pair_bracketElement, one_mul]

private theorem padPower_eq (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {ellP : ℕ}
    (rawB : def_bits (NB ellP)) (lab : Label ellP) (column : Fin (wB ellP)) :
    padPower F κ d (sentB F κ d rawB) lab column =
      bracketElement F .target κ d (pad lab (matrixB rawB) column : F.Scalar κ d) := by
  simp only [padPower, pairedB, bracketElement, pad, Nat.cast_sum, Nat.cast_mul, Finset.sum_smul, mul_smul]

/-- Equation `eq:exp-row` after subtraction of the pads computed from the active input labels. -/
theorem gateBitPower_eq (F : def_pairing) (κ : ℕ) (d : F.Desc κ) {q n o ellP : ℕ}
    (layout : Layout q n o) (coins : WireCoins q ellP) (x : def_bits n) (rawB : def_bits (NB ellP))
    {v : Position q} (g : Gate v) (isGate : layout.cell v = .gate g)
    (b : def_bits g.arity) (k : Fin (ellM ellP)) :
    gateBitPower F κ d (openedTranscript F κ d rawB (scalarExponent layout coins x rawB)) g
      (fun j => label coins (g.input j).position (b j)) k =
      bracketElement F .target κ d ((label coins v (g.table b) k).toNat : F.Scalar κ d) := by
  let colours := fun j => labelColour (label coins (g.input j).position (b j))
  have unmask (j : Fin g.arity) : (colours j ^^ wireMask coins (g.input j).position) = b j := by
    simp [colours, labelColour_label]
  change bracketElement F .target κ d
      (scalarExponent layout coins x rawB v.site
        (scalarIndex v.track (.gate (selectedRow g.arity_le colours) k)) : F.Scalar κ d) -
    ∑ j, padPower F κ d (sentB F κ d rawB) (label coins (g.input j).position (b j))
      (padColumn (g.input j).useIndex (otherColourCode colours j) k) = _
  rw [scalarExponent_gate layout coins x rawB g isGate]
  simp only [gateRowExponent, unmask, padPower_eq, bracketElement, Nat.cast_add, Nat.cast_sum,
    add_smul, Finset.sum_smul, add_sub_cancel_right]

end Obfuscation.ExpGarbling

end
