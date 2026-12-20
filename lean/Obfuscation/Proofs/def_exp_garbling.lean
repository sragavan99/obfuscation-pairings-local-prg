module

public import Obfuscation.Statements.def_exp_garbling
import Obfuscation.Lib.ExpGarbling.ExponentIdentities

/-!
Outside Lean: `CslibFrontier.Probability.PMF.ExactCoupling` (`indepCoupling`),
`CslibFrontier.Foundations.Data.BitString.BitVec` (`equivBitVec`, `toNat_equivBitVec_eq_equivFin`),
`CslibFrontier.Foundations.Data.BitString.Basic` (`val_equivFin_eq_sum`),
`Mathlib.Probability.ProbabilityMassFunction.Monad` (`PMF.bind_apply`),
`Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF.map_apply`),
`Mathlib.Logic.Equiv.Prod` (`Equiv.prodAssoc`, `Equiv.prodCongr`),
`Mathlib.Logic.Equiv.Fin.Basic` (`finProdFinEquiv`), `Mathlib.Logic.Equiv.Defs` (`finTwoEquiv`),
`Mathlib.Data.Fin.SuccPred` (`Fin.castSucc_injective`, `Fin.castSucc_ne_last`),
Mathlib's `tsum_eq_single`, and Lean's `BitVec.eq_of_toNat_eq` and `Fin.addCases_left`.

Specification witness for `def:exp-garbling`.
-/

@[expose] public section

namespace Obfuscation

open ExpGarbling Routing

/-- Once the omitted port's colour is fixed, every other port is recorded. -/
private theorem otherColourCode_injective {n : ℕ} (arity : n ≤ 6) (port : Fin n) (b : Bool) :
    Function.Injective (fun c : {c : def_bits n // c port = b} => otherColourCode c.val port) := by
  intro left right same
  apply Subtype.ext
  funext i
  by_cases own : i = port
  · subst i
    exact left.property.trans right.property.symm
  have different : i.val ≠ port.val := fun h => own (Fin.ext h)
  have iBound := i.isLt
  have portBound := port.isLt
  let k : Fin 5 := ⟨if i.val < port.val then i.val else i.val - 1, by split <;> omega⟩
  let originalPort (j : Fin 5) := if j.val < port.val then j.val else j.val + 1
  have original : originalPort k = i.val := by
    by_cases before : i.val < port.val
    · simp [originalPort, k, before]
    · have after : ¬ i.val - 1 < port.val := by omega
      simp only [originalPort, k, before, ite_false, after]
      omega
  let packed (colours : def_bits n) (j : Fin 5) :=
    if h : originalPort j < n then colours ⟨originalPort j, h⟩ else false
  have samePacked : packed left.val = packed right.val :=
    Cslib.BitString.equivBitVec.injective (BitVec.eq_of_toNat_eq (congrArg Fin.val same))
  have read (colours : def_bits n) : packed colours k = colours i := by
    unfold packed
    split
    · exact congrArg colours (Fin.ext original)
    · omega
  simpa only [read] using congrFun samePacked k

private theorem scalarBandIndex_ofOrdinal {ellP : ℕ} (i : Fin (wireScalars ellP)) :
    scalarBandIndex (scalarBandOfOrdinal i) = i := by
  unfold scalarBandOfOrdinal
  dsimp only
  split
  · rfl
  · rename_i notSource
    split
    · rename_i gate
      let k : Fin (64 * ellM ellP) := ⟨i.val - ellM ellP, by omega⟩
      have joined : finProdFinEquiv (k.divNat, k.modNat) = k := finProdFinEquiv.apply_symm_apply k
      apply Fin.ext
      change ellM ellP + (finProdFinEquiv (k.divNat, k.modNat)).val = i.val
      rw [joined]
      exact Nat.add_sub_of_le (Nat.le_of_not_gt notSource)
    · have bounded := i.isLt
      change i.val < 65 * ellM ellP + 1 at bounded
      apply Fin.ext
      change 65 * ellM ellP = i.val
      omega

theorem def_exp_garbling : Statements.def_exp_garbling := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q ellP
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro Setup setup ellP a tape
    classical
    rw [sampleBWithSetup, Cslib.Probability.PMF.indepCoupling, PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single tape]
      · simp
      · intro t different
        simp [Ne.symm different]
    · intro other different
      simp [Ne.symm different]
  · intro F κ d n ellP x tape
    refine ⟨rfl, ?_, fun i j => ⟨?_, rfl⟩⟩
    · exact ((Equiv.prodAssoc (Fin 2) (Fin (wB ellP)) (Fin ellP)).symm.trans
        ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).bijective
    · simp only [matrixB, wordValue, wordVector, Cslib.BitString.toNat_equivBitVec_eq_equivFin,
        Cslib.BitString.val_equivFin_eq_sum]
  · intro q ellP hS P0 output reserve v
    refine ⟨?_, rfl, labelColour_label _ _⟩
    intro b i k
    let wordBit := finProdFinEquiv (i, k)
    change label (wireCoins output reserve) v b (wordBit.castAdd 1) = _
    simp only [label, Fin.addCases_left]
    change wireCoins output reserve v
      (labelCoinIndex b (finProdFinEquiv.symm wordBit).1 (finProdFinEquiv.symm wordBit).2) = _
    dsimp only [wordBit]
    rw [Equiv.symm_apply_apply]
    rfl
  · intro ellP
    exact ((Equiv.prodAssoc (Fin 6) (Fin 32) (Fin (ellM ellP))).symm.trans
        ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).bijective
  · intro n arity j b
    exact otherColourCode_injective arity j b
  · intro q ellP
    constructor
    · intro i j same
      exact Prod.ext (by simpa using congrArg scalarTrack same)
        (by simpa using congrArg scalarBand same)
    · intro s
      refine ⟨(scalarTrack s, scalarBand s), ?_⟩
      change finProdFinEquiv ((Track.ofNumber s.divNat).number,
        scalarBandIndex (scalarBandOfOrdinal s.modNat)) = s
      rw [Track.number_ofNumber, scalarBandIndex_ofOrdinal]
      exact finProdFinEquiv.apply_symm_apply s
  · intro q n o ellP hS P0 layout output reserve x tape v
    refine ⟨fun k => scalarExponent_source layout (wireCoins output reserve) x tape v k, ?_, ?_⟩
    · intro row k
      simp only [transcriptExponent, scalarExponent, scalarTrack_index, scalarBand_index]
      rfl
    · simp only [transcriptExponent, scalarExponent, scalarTrack_index, scalarBand_index]
      rfl
  · intro q ellP
    let trackNumber : Track q ≃ Fin (D q) :=
      ⟨Track.number, Track.ofNumber, Track.ofNumber_number, Track.number_ofNumber⟩
    exact ((Equiv.prodCongr trackNumber (Equiv.refl _)).trans finProdFinEquiv).bijective
  · intro ellP
    let index : Bool × Fin 2 × Fin ellP ≃ Fin (4 * ellP) :=
      (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans <|
        (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin ellP)).symm.trans <|
          (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
    have agrees (p : Bool × Fin 2 × Fin ellP) :
        labelCoinIndex p.1 p.2.1 p.2.2 = (index p).castSucc := by
      rcases p with ⟨b, i, k⟩
      cases b <;> rfl
    intro left right same
    change labelCoinIndex left.1 left.2.1 left.2.2 =
      labelCoinIndex right.1 right.2.1 right.2.2 at same
    rw [agrees left, agrees right] at same
    exact index.injective (Fin.castSucc_injective _ same)
  · intro ellP b i k
    exact Fin.castSucc_ne_last _

end Obfuscation

end
