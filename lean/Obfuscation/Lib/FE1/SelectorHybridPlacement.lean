module

public import Obfuscation.Defs.FE1.SelectorHybrid
import Obfuscation.Lib.FE1.SelectorDifferenceLaw
import Obfuscation.Lib.FE1.SelectorWeightsLaw
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Ring

/-!
Outside Lean: `Cslib.Probability.PMF` (`uniformOfFintype_map_equiv`),
`CslibFrontier.Probability.PMF.Bind` (bind congruence on support), and Mathlib's
`finProdFinEquiv`, `Equiv.piCongrRight`, `Equiv.mulLeft₀`, and `Equiv.addRight`.
Checks the uniform placement law after every selector product row is replaced.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

open Bilinear Cslib.Probability

variable {F : def_pairing} {κ r : ℕ} {G C A : Type}

/-- The row labels in the selector's public order. -/
abbrev SelectorRowIndex (F : def_pairing) (κ r : ℕ) (G : Type) :=
  SelectorPayloadBit F κ × G × SelectorDigit r × Fin 2

/-- Row-major indexing in precisely the order used for the product replacements. -/
def selectorRowIndexEquiv [Fintype G] :
    SelectorRowIndex F κ r G ≃
      Fin (selectorComparisonCount (SelectorPayloadLength F κ) (Fintype.card G) (digitBase r)) := by
  classical
  let r₀ : SelectorRowIndex F κ r G ≃ (((SelectorPayloadBit F κ × Fin (Fintype.card G)) ×
      SelectorDigit r) × Fin 2) :=
    { toFun := fun x => (((x.1, Fintype.equivFin G x.2.1), x.2.2.1), x.2.2.2)
      invFun := fun y => (y.1.1.1, (Fintype.equivFin G).symm y.1.1.2, y.1.2, y.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  exact r₀.trans ((Equiv.prodCongr
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv) (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (by unfold selectorComparisonCount; ac_rfl))))

theorem selectorRowIndexEquiv_val [Fintype G] (x : SelectorRowIndex F κ r G) :
    (selectorRowIndexEquiv x).val =
      selectorRowOrdinal x.1 (Fintype.equivFin G x.2.1) x.2.2.1 x.2.2.2 := by
  change x.2.2.2.val + 2 * (x.2.2.1.val + digitBase r *
    ((Fintype.equivFin G x.2.1).val + Fintype.card G * x.1.val)) = _
  unfold selectorRowOrdinal
  ring

private abbrev OutputIndex (F : def_pairing) (κ r : ℕ) (G C : Type) :=
  (G × C) × SelectorGuess r × SelectorPayloadBit F κ × Fin 2

private def outputIndexEquiv : OutputIndex F κ r G C ≃ SelectorProductIndex F κ r G C where
  toFun x := ((x.2.2.1, x.1.1, x.2.1.1, x.2.2.2), (x.1.2, x.2.1.2))
  invFun x := ((x.1.2.1, x.2.1), (x.1.2.2.1, x.2.2), x.1.1, x.1.2.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def selectorPlacedGuess (data : SelectorData F κ r G C A)
    (shifts : G × C → SelectorGuess r) (pair : G × C) : SelectorGuess r :=
  (xorSelectorDigit (privateSumDigits r (data.sum pair)).1 (shifts pair).1,
    xorSelectorDigit (privateSumDigits r (data.sum pair)).2 (shifts pair).2)

private theorem xorSelectorDigit_left_involutive (s : SelectorDigit r) :
    Function.Involutive (xorSelectorDigit s) := by
  intro t
  rw [xorSelectorDigit_comm s (xorSelectorDigit s t), xorSelectorDigit_comm s t,
    xorSelectorDigit_cancel]

private def selectorPlacementEquiv (data : SelectorData F κ r G C A) :
    Equiv.Perm (G × C → SelectorGuess r) :=
  (show Function.Involutive (selectorPlacedGuess data) from by
    intro shifts
    funext pair
    exact Prod.ext (xorSelectorDigit_left_involutive _ _) (xorSelectorDigit_left_involutive _ _)).toPerm

private theorem selector_unshift_eq_iff {data : SelectorData F κ r G C A}
    {next : F.Desc κ} (tape : SelectorCoins F κ data.old next r G C)
    (pair : G × C) (guess : SelectorGuess r) :
    tape.unshift pair guess = privateSumDigits r (data.sum pair) ↔
      guess = selectorPlacedGuess data tape.shifts pair := by
  let s := tape.shifts pair
  have h : Function.Involutive (fun g : SelectorGuess r =>
      (xorSelectorDigit g.1 s.1, xorSelectorDigit g.2 s.2)) := fun g =>
    Prod.ext (xorSelectorDigit_cancel _ _) (xorSelectorDigit_cancel _ _)
  exact h.eq_iff

private theorem selectorPayload_atPlacement (next : F.Desc κ) (data : SelectorData F κ r G C A)
    (tape : SelectorCoins F κ data.old next r G C) (pair : G × C) (guess : SelectorGuess r)
    (hmasks : tape.masks = data.masks) (correct : guess = selectorPlacedGuess data tape.shifts pair) :
    selectorPayload tape (data.base pair) data.row pair guess = data.correctPayloads pair := by
  have h := (selector_unshift_eq_iff tape pair guess).mpr correct
  have hhi := congrArg Prod.fst h
  have hlo := congrArg Prod.snd h
  unfold SelectorCoins.unshift at hhi hlo
  change xorSelectorDigit guess.1 (tape.shifts pair).1 = _ at hhi
  change xorSelectorDigit guess.2 (tape.shifts pair).2 = _ at hlo
  simp only [selectorPayload, selectorWrittenHigh, selectorWrittenLow, SelectorData.correctPayloads,
    hhi, hlo, hmasks]

variable [Fintype G] [Fintype C]

/-- Once all rows are uniform, the only nonuniform output coordinates are
the correct guesses. The other coordinates are independent uniform powers. -/
theorem selectorRowsPowers_all (next : F.Desc κ) (data : SelectorData F κ r G C A)
    (hp : digitBase r ^ 2 < F.order κ next) :
    selectorRowsPowers next data
        (selectorComparisonCount (SelectorPayloadLength F κ) (Fintype.card G) (digitBase r)) =
      selectorSimulatedPowers next data.correctPayloads := by
  classical
  let : Fact (F.order κ next).Prime := ⟨F.family.G₀.prime_order (F.publicDesc κ next)⟩
  let R := F.Scalar κ next
  let Out := OutputIndex F κ r G C
  let Product := SelectorProductIndex F κ r G C
  let placed : (G × C → SelectorGuess r) → (Out → R) → SelectorPowers F κ next r G C :=
    fun good random pair guess bit entry => bracketElement F .two κ next
      (if guess = good pair then
        if entry = 0 then selectorBitValue (data.correctPayloads pair bit) else 0
      else random (pair, guess, bit, entry))
  have hfix (tape : SelectorCoins F κ data.old next r G C) (hmasks : tape.masks = data.masks) :
      (PMF.uniformOfFintype (Product → R)).map
          (fun rows pair guess bit entry =>
            let ordinal := selectorRowOrdinal bit (Fintype.equivFin G pair.1) guess.1 entry
            let product := if ordinal < selectorComparisonCount (SelectorPayloadLength F κ)
                (Fintype.card G) (digitBase r) then
              rows ((bit, pair.1, guess.1, entry), (pair.2, guess.2))
              else (tape.rawMatrix bit pair.1 guess.1).mulVec (tape.rawColumn bit pair.2 guess.2) entry
            let delta := selectorDifference tape pair (data.sum pair).val guess
            let b := selectorPayload tape (data.base pair) data.row pair guess bit
            bracketElement F .two κ next (product * delta + if entry = 0 then selectorBitValue b else 0)) =
        (PMF.uniformOfFintype (Out → R)).map (placed (selectorPlacedGuess data tape.shifts)) := by
    let good := selectorPlacedGuess data tape.shifts
    let d : Out → R := fun i => selectorDifference tape i.1 (data.sum i.1).val i.2.1
    let b : Out → R := fun i =>
      if i.2.2.2 = 0 then selectorBitValue
        (selectorPayload tape (data.base i.1) data.row i.1 i.2.1 i.2.2.1) else 0
    have zero_iff (i : Out) : d i = 0 ↔ i.2.1 = good i.1 :=
      (selectorDifference_zero_iff_digits tape i.1 (data.sum i.1) i.2.1 hp).trans
        (selector_unshift_eq_iff tape i.1 i.2.1)
    let reindex : (Product → R) ≃ (Out → R) :=
      { toFun := fun values i => values (outputIndexEquiv i)
        invFun := fun values i => values (outputIndexEquiv.symm i)
        left_inv := fun values => funext fun i => congrArg values (Equiv.apply_symm_apply _ _)
        right_inv := fun values => funext fun i => congrArg values (Equiv.symm_apply_apply _ _) }
    let affineAt : Out → Equiv.Perm R := fun i =>
      if hgood : i.2.1 = good i.1 then Equiv.refl R
      else (Equiv.mulLeft₀ (d i) (fun hz => hgood ((zero_iff i).mp hz))).trans (Equiv.addRight (b i))
    let move := reindex.trans (Equiv.piCongrRight affineAt)
    rw [← PMF.uniformOfFintype_map_equiv move, PMF.map_comp]
    apply congrArg ((PMF.uniformOfFintype (Product → R)).map)
    funext rows pair guess bit entry
    let i : Out := (pair, guess, bit, entry)
    have hrow := (selectorRowIndexEquiv (F := F) (κ := κ) (r := r)
      (bit, pair.1, guess.1, entry)).isLt
    rw [selectorRowIndexEquiv_val] at hrow
    simp only [ite_eq_left hrow, Function.comp_apply]
    change bracketElement F .two κ next (rows (outputIndexEquiv i) * d i + b i) =
      placed good (move rows) pair guess bit entry
    by_cases hc : guess = good pair
    · have hz : d i = 0 := (zero_iff i).mpr hc
      have hb : selectorPayload tape (data.base pair) data.row pair guess =
          data.correctPayloads pair := selectorPayload_atPlacement next data tape pair guess hmasks hc
      rw [hz, mul_zero, zero_add]
      change bracketElement F .two κ next
        (if entry = 0 then selectorBitValue (selectorPayload tape (data.base pair) data.row pair guess bit)
          else 0) = _
      rw [hb]
      simp only [placed, ite_eq_left hc]
    · have hc' : i.2.1 ≠ good i.1 := hc
      simp only [placed, ite_eq_right hc]
      change _ = bracketElement F .two κ next (affineAt i (rows (outputIndexEquiv i)))
      unfold affineAt
      rw [dite_eq_right hc']
      change _ = bracketElement F .two κ next (d i * rows (outputIndexEquiv i) + b i)
      rw [mul_comm (rows (outputIndexEquiv i)) (d i)]
  calc
    _ = (selectorShiftLaw r G C).bind fun shifts =>
        (PMF.uniformOfFintype (Out → R)).map (placed (selectorPlacedGuess data shifts)) := by
      simp only [selectorRowsPowers, selectorConditionalCoins, PMF.bind_bind, PMF.bind_map,
        Function.comp_def]
      apply congrArg ((selectorShiftLaw r G C).bind)
      funext shifts
      let target := (PMF.uniformOfFintype (Out → R)).map (placed (selectorPlacedGuess data shifts))
      let μM := PMF.uniformOfFintype (SelectorPayloadBit F κ → G → SelectorDigit r →
        Matrix (Fin 2) (Fin 2) R)
      let μC := PMF.uniformOfFintype (SelectorPayloadBit F κ → C → SelectorDigit r → Fin 2 → R)
      calc
        _ = μM.bind (fun _ => μC.bind (fun _ => target)) := by
          apply congrArg μM.bind
          funext matrices
          apply congrArg μC.bind
          funext columns
          exact hfix ⟨shifts, matrices, columns, data.masks⟩ rfl
        _ = _ := by simp only [PMF.bind_const, target]
    _ = _ := by
      unfold selectorSimulatedPowers
      have hshift : (selectorShiftLaw r G C).map (selectorPlacementEquiv data) =
          selectorShiftLaw r G C := by
        let zero : SelectorDigit r := ⟨0, pow_pos (by decide) _⟩
        let : Nonempty (G × C → SelectorGuess r) := ⟨fun _ => (zero, zero)⟩
        unfold selectorShiftLaw
        exact PMF.uniformOfFintype_map_equiv (selectorPlacementEquiv data)
      conv_rhs => rw [← hshift, PMF.bind_map]
      rfl

end Obfuscation.FE1

end
