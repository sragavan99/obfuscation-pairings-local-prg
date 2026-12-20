module

public import Obfuscation.Defs.Sharing.Simulation
public import Obfuscation.Lib.TrackC.SharingPathLaw
public import Obfuscation.Proofs.lem_share_correct

/-!
Outside Lean: `CslibFrontier.Languages.Probabilistic.Sharing`
(`completeShares`), `Cslib.Probability.PMF`
(`uniformOfFintype_map_equiv`), `Mathlib.Algebra.BigOperators.Fin`
(`Fin.sum_univ_succAbove`) and `Mathlib.Data.Fin.Tuple.Basic`
(`Fin.insertNth_apply_succAbove`).

The projection applies a bijection argument to the library's additive share
completion.
-/

public section

namespace Obfuscation.Sharing

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
open ExpGarbling LocalVariables OpenPower Routing
open scoped BigOperators

theorem outsideInputsLaw_uniform {XLen h : ℕ} (u : Fin (h + 1)) (X : def_bits XLen) :
    outsideInputsLaw u X = uniformOfFintype (SharingInputShares XLen h) := by
  let restrict (coins : SharingInputShares XLen h) : SharingInputShares XLen h :=
    fun i => sharingInputSplit X coins (u.succAbove i)
  have inj : Function.Injective restrict := by
    intro a b hab
    have sum (coins : SharingInputShares XLen h) (j : Fin XLen) :
        sharingInputSplit X coins u j + ∑ i, restrict coins i j = bitValue (X j) := by
      rw [← Fin.sum_univ_succAbove (fun i => sharingInputSplit X coins i j) u]
      exact sharingInputSplit_sum X coins j
    have same : sharingInputSplit X a = sharingInputSplit X b := by
      funext k j
      obtain rfl | hku := eq_or_ne k u
      · exact add_right_cancel (calc
          sharingInputSplit X a k j + ∑ i, restrict a i j = bitValue (X j) := sum a j
          _ = sharingInputSplit X b k j + ∑ i, restrict a i j := by rw [hab, sum b])
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hku
        exact congrFun (congrFun hab i) j
    funext i j
    simpa [sharingInputSplit, Cslib.ProbComp.completeShares, i.isLt] using
      congrFun (congrFun same i.castSucc) j
  exact uniformOfFintype_map_equiv (Equiv.ofBijective restrict inj.bijective_of_finite)

theorem gridSite_row {q : ℕ} (row column : Fin (Routing.M q)) : (gridSite row column).row = row := by
  apply Fin.ext
  change (row.val * Routing.M q + column.val) / Routing.M q = row.val
  rw [Nat.mul_comm row.val, Nat.mul_add_div (Nat.two_pow_pos q), Nat.div_eq_of_lt column.isLt, Nat.add_zero]

theorem gridSite_column {q : ℕ} (row column : Fin (Routing.M q)) : (gridSite row column).column = column := by
  apply Fin.ext
  exact Nat.mul_add_mod_of_lt column.isLt

theorem gridSite_row_column {q : ℕ} (site : Site q) : gridSite site.row site.column = site :=
  Fin.ext (Nat.div_add_mod' site.val (Routing.M q))

theorem wireCoinGrid_offset {q ellP W h S₀ : ℕ}
    (output : OutputMatrix (h + 1) (outputTypeCount q ellP W h S₀) (Routing.M q))
    (site : Site q) (wire : WireVariable q ellP) :
    let address := applyOffset wire.1 site
    localValue (slotPrefixFits q ellP W h S₀) output site (.inl wire) =
      wireCoinGrid output wire.2 address.column address.row := by
  obtain ⟨offset, typ⟩ := wire
  dsimp only [wireCoinGrid]
  rw [gridSite_row_column]
  rfl

private theorem bitValue_injective : Function.Injective bitValue := by
  intro a b
  cases a <;> cases b <;> decide

private theorem bitValue_xor (a b : Bool) : bitValue (a ^^ b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

private theorem wireCoinGrid_insert {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀))
    (own : ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀))
    (typ : Fin (wireCoinCount q ellP)) (col row : Fin (Routing.M q)) :
    wireCoinGrid (Fin.insertNth u own outside) typ col row =
      (own (typ.castLE ((Nat.le_add_right _ _).trans (slotPrefixFits q ellP W h S₀))) col row ^^
        wireCoinGrid (omittedArray u outside) typ col row) := by
  apply bitValue_injective
  rw [bitValue_xor]
  simp only [wireCoinGrid, ← bitValue_localValue, LocalVariables.localShareBit, LocalVariables.shareRead,
    applyOffset, gridSite_row, gridSite_column, omittedArray]
  rw [Fin.sum_univ_succAbove _ u, Fin.sum_univ_succAbove _ u]
  simp [bitValue, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private def xorPerm {ι : Type} (mask : ι → Bool) : Equiv.Perm (ι → Bool) where
  toFun f i := f i ^^ mask i
  invFun f i := f i ^^ mask i
  left_inv f := funext fun i => by simp
  right_inv f := funext fun i => by simp

theorem wireCoinsLaw_uniform {q ellP W h S₀ : ℕ} (u : Fin (h + 1))
    (outside : Fin h → ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀)) :
    wireCoinsLaw u outside = uniformOfFintype (ShareArray (Routing.M q) (wireCoinCount q ellP)) := by
  let reserve : wireCoinCount q ellP ≤ outputTypeCount q ellP W h S₀ :=
    (Nat.le_add_right _ _).trans (slotPrefixFits q ellP W h S₀)
  let restrict (own : ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀)) :
      ShareArray (Routing.M q) (wireCoinCount q ellP) := fun typ => own (typ.castLE reserve)
  let mask := wireCoinGrid (omittedArray u outside)
  let shift : Equiv.Perm (ShareArray (Routing.M q) (wireCoinCount q ellP)) :=
    Equiv.piCongrRight fun typ =>
      Equiv.piCongrRight fun col => xorPerm (mask typ col)
  have real (own : ShareArray (Routing.M q) (outputTypeCount q ellP W h S₀)) :
      wireCoinGrid (Fin.insertNth u own outside) = shift (restrict own) := by
    funext typ col row
    exact wireCoinGrid_insert u outside own typ col row
  unfold wireCoinsLaw
  simp_rw [real]
  change (uniformOfFintype _).map (shift ∘ restrict) = uniformOfFintype _
  rw [← PMF.map_comp (g := shift) (f := restrict)]
  rw [show (uniformOfFintype _).map restrict = uniformOfFintype _ from
    sharingUniform_restrict (Fin.castLE reserve) (Fin.castLE_injective reserve)]
  exact uniformOfFintype_map_equiv shift

end Obfuscation.Sharing

end
