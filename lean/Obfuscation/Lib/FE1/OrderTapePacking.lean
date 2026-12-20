module

public import Obfuscation.Defs.FE1.OrderSampling
import Obfuscation.Lib.FE1.OrderQuadCodec
import Obfuscation.Proofs.lem_group_params
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
Outside Lean: cslib-frontier's `PMF.pi_fin_succ_dep`, `BitString.ofFn_blocksEquiv_symm`,
`BitString.block_blocksEquiv_symm` and `BitString.ofList_ofFn`, and Lean and Mathlib's
`List.sum_take_ofFn`, `List.drop_eq_getElem_cons`, `List.ofFn_succ`,
`List.getElem?_append_left`, and `ZMod.natCast_zmod_val`.

Checks the independent scalar tape packing and fixed-offset reads used
by the exact-field endpoint of lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1

open Cslib.Probability

theorem mapM_finRange_independent {count : ℕ} {α : Fin count → Type} {β : Type}
    [∀ i, Finite (α i)] (law : ∀ i, PMF (α i)) (view : ∀ i, α i → β) :
    (List.finRange count).mapM (m := PMF) (fun i => (law i).map (view i)) =
      (PMF.pi law).map (fun samples => List.ofFn fun i => view i (samples i)) := by
  induction count with
  | zero =>
    simp only [List.finRange_zero, List.mapM_nil, List.ofFn_zero]
    change PMF.pure [] = _
    exact (PMF.map_const _ _).symm
  | succ count ih =>
    rw [List.finRange_succ, List.mapM_cons, List.mapM_map, PMF.pi_fin_succ_dep]
    have tail := ih (fun i => law i.succ) (fun i => view i.succ)
    change ((law 0).map (view 0)).bind (fun first => (_ : PMF (List β)).map (first :: ·)) = _
    simp only [Function.comp_def]
    rw [tail]
    simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, List.ofFn_succ,
      Fin.cons_zero, Fin.cons_succ]

theorem tapeWord_after_prefix {width start : ℕ} (leading suffix : List Bool) :
    tapeWord width (leading.length + start) (leading ++ suffix) = tapeWord width start suffix := by
  unfold tapeWord
  rw [← List.drop_drop, List.drop_append_length]

theorem tapeWord_before_suffix {width start : ℕ} (leading suffix : List Bool)
    (fits : start + width ≤ leading.length) :
    tapeWord width start (leading ++ suffix) = tapeWord width start leading := by
  funext j
  simp only [tapeWord, Cslib.BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [List.getElem?_append_left (show start + j.val < leading.length by omega)]

theorem tapeWord_flatten_at {count width start : ℕ} (chunks : Fin count → List Bool) (i : Fin count)
    (fits : start + width ≤ (chunks i).length) :
    tapeWord width ((∑ j : Fin count, if j < i then (chunks j).length else 0) + start)
      (List.ofFn chunks).flatten = tapeWord width start (chunks i) := by
  let leading := ((List.ofFn chunks).take i.val).flatten
  let suffix := ((List.ofFn chunks).drop (i.val + 1)).flatten
  have length : leading.length = ∑ j : Fin count, if j < i then (chunks j).length else 0 := by
    simp only [leading, List.length_flatten, List.map_take, List.map_ofFn, Function.comp_def]
    rw [List.sum_take_ofFn, Finset.sum_filter]
    rfl
  have split : (List.ofFn chunks).flatten = leading ++ (chunks i ++ suffix) := by
    have h : i.val < (List.ofFn chunks).length := by simp
    conv_lhs => rw [← List.take_append_drop i.val (List.ofFn chunks)]
    rw [List.drop_eq_getElem_cons h, List.flatten_append, List.flatten_cons, List.getElem_ofFn]
  rw [split, ← length, tapeWord_after_prefix, tapeWord_before_suffix _ _ fits]

abbrev packedScalarWords {F : def_pairing} {κ count : ℕ} {d : F.Desc κ}
    (width : ℕ) (draws : Fin count → F.Scalar κ d) : List Bool :=
  List.ofFn (Cslib.BitString.blocksEquiv.symm (fun i => pairingNatWord width (draws i).val))

theorem exactScalarWords_packed (F : def_pairing) (κ : ℕ) (d : F.Desc κ) (width count : ℕ) :
    exactScalarWords F κ d width count =
      (PMF.uniformOfFintype (Fin count → F.Scalar κ d)).map (packedScalarWords width) := by
  unfold exactScalarWords packedScalarWords
  congr 1
  funext draws
  rw [Cslib.BitString.ofFn_blocksEquiv_symm, List.flatMap_def, ← List.ofFn_eq_map]

theorem packedScalarWords_length {F : def_pairing} {κ count : ℕ} {d : F.Desc κ}
    (width : ℕ) (draws : Fin count → F.Scalar κ d) :
    (packedScalarWords width draws).length = count * width := by
  simp [packedScalarWords]

theorem tapeWord_packedScalarWords {F : def_pairing} {κ count : ℕ} {d : F.Desc κ}
    (width : ℕ) (draws : Fin count → F.Scalar κ d) (i : Fin count) :
    tapeWord width (i.val * width) (packedScalarWords width draws) = pairingNatWord width (draws i).val := by
  have step (j : Fin width) : i.val * width + j.val = (finProdFinEquiv (i, j)).val := by
    simp only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  funext j
  simp only [packedScalarWords, tapeWord, Cslib.BitString.ofList, List.getD_eq_getElem?_getD,
    List.getElem?_drop, step, List.getElem?_ofFn, (finProdFinEquiv (i, j)).isLt, ↓reduceDIte, Option.getD_some]
  exact congrFun (congrFun (Cslib.BitString.block_blocksEquiv_symm _) i) j

theorem modPDraw_pairingNatWord {F : def_pairing} {κ width : ℕ} {d : F.Desc κ}
    (fit : F.order κ d ≤ 2 ^ width) (value : F.Scalar κ d) :
    (modPDraw (pairingNatWord width value.val) : F.Scalar κ d) = value := by
  have hv := value.val_lt.trans_le fit
  unfold modPDraw
  rw [natWord_value hv, ZMod.natCast_zmod_val]

namespace Configuration

theorem orderFits_scalarTapeWidth (C : Configuration) (I : Instance) (valid : C.Valid)
    {d : C.pairing.Desc (C.groupIndex I)} (hd : d ∈ (C.pairing.setup (C.groupIndex I)).support) :
    C.pairing.order (C.groupIndex I) d ≤ 2 ^ C.scalarTapeWidth I := by
  have h := generated_order_le_power C.implementation valid.2.1 C.generator C.compression C.constants
    I C.groupExponent hd
  change _ ≤ 2 ^ (C.implementation.upperOrderCoefficient * C.groupIndex I + 2 * (C.groupW I)^4)
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

end Configuration

end Obfuscation.FE1

end
