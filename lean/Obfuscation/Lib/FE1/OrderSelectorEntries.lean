module

public import Obfuscation.Lib.FE1.OrderEncryptionTapeLaw
import Obfuscation.Lib.FE1.OrderReshareLaw
import Obfuscation.Lib.FE1.SelectorEntryCircuit

/-!
Outside Lean: Mathlib's `Matrix.det_fin_two`, ring equivalence laws, and Lean's
list and option lookup equations.

Checks that the encoded selector entries used by native encryption are the
typed selector entries of lem:order, with the same repaired weights and shares.
-/

public noncomputable section

namespace Obfuscation.FE1

variable {F : def_pairing} {κ r ell : ℕ} {old next : F.Desc κ} {G C : Type}

private theorem repairSelectorMatrix_map {R T : Type} [CommRing R] [CommRing T]
    [DecidableEq R] [DecidableEq T] (e : R ≃+* T) (mat : Matrix (Fin 2) (Fin 2) R) :
    (repairSelectorMatrix mat).map e = repairSelectorMatrix (mat.map e) := by
  have hdet : (mat.map e).det = e mat.det := by simp [Matrix.det_fin_two]
  have hzero : (mat.map e).det = 0 ↔ mat.det = 0 := by
    rw [hdet, ← e.map_zero, e.injective.eq_iff]
  by_cases h : mat.det = 0
  · rw [repairSelectorMatrix, ite_eq_left h, repairSelectorMatrix, ite_eq_left (hzero.mpr h)]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · rw [repairSelectorMatrix, ite_eq_right h, repairSelectorMatrix, ite_eq_right (hzero.not.mpr h)]

private theorem repairSelectorColumn_map {R T : Type} [CommRing R] [CommRing T]
    [DecidableEq R] [DecidableEq T] (e : R ≃+* T) (col : Fin 2 → R) :
    e ∘ repairSelectorColumn col = repairSelectorColumn (e ∘ col) := by
  have hzero : e ∘ col = 0 ↔ col = 0 := by
    constructor
    · intro h
      funext i
      apply e.injective
      simpa only [Function.comp_apply, Pi.zero_apply, map_zero] using congrFun h i
    · intro h
      subst col
      funext i
      exact e.map_zero
  by_cases h : col = 0
  · rw [repairSelectorColumn, ite_eq_left h, repairSelectorColumn, ite_eq_left (hzero.mpr h)]
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  · rw [repairSelectorColumn, ite_eq_right h, repairSelectorColumn, ite_eq_right (hzero.not.mpr h)]

namespace SelectorDrawWords

variable (words : SelectorDrawWords F κ r ell G C)

theorem encodedMatrix_toCoins (bit : SelectorPayloadBit F κ) (grid : G)
    (guess : SelectorDigit r) (i j : Fin 2) :
    EncodedGroup.scalarEquiv F κ next
        (words.encodedMatrix (EncodedGroup.ofDescription F κ next) bit grid guess i j) =
      (words.toCoins old next).matrix bit grid guess i j := by
  have h := repairSelectorMatrix_map (EncodedGroup.scalarEquiv F κ next)
    (fun a b => (EncodedGroup.ofDescription F κ next).draw (words.matrix bit grid guess a b))
  have hm : Matrix.map (fun a b => (EncodedGroup.ofDescription F κ next).draw (words.matrix bit grid guess a b))
      (EncodedGroup.scalarEquiv F κ next) = (words.toCoins old next).rawMatrix bit grid guess := by
    ext a b
    exact EncodedGroup.ofDescription_draw (words.matrix bit grid guess a b)
  rw [hm] at h
  exact congrFun (congrFun h i) j

theorem encodedColumn_toCoins (bit : SelectorPayloadBit F κ) (matching : C)
    (guess : SelectorDigit r) (i : Fin 2) :
    EncodedGroup.scalarEquiv F κ next
        (words.encodedColumn (EncodedGroup.ofDescription F κ next) bit matching guess i) =
      (words.toCoins old next).column bit matching guess i := by
  have h := repairSelectorColumn_map (EncodedGroup.scalarEquiv F κ next)
    (fun a => (EncodedGroup.ofDescription F κ next).draw (words.column bit matching guess a))
  have hm : EncodedGroup.scalarEquiv F κ next ∘
      (fun a => (EncodedGroup.ofDescription F κ next).draw (words.column bit matching guess a)) =
      (words.toCoins old next).rawColumn bit matching guess :=
    funext fun a => EncodedGroup.ofDescription_draw (words.column bit matching guess a)
  rw [hm] at h
  exact congrFun h i

theorem encodedMasks_toCoins (pair : G × C) :
    let e := EncodedGroup.scalarEquiv F κ old
    let m := words.encodedMasks (EncodedGroup.ofDescription F κ old) pair
    (e m.1, e ∘ m.2) = (words.toCoins old next).masks pair :=
  Prod.ext (EncodedGroup.ofDescription_draw _) (funext fun i => EncodedGroup.ofDescription_draw ((words.masks pair).2 i))

end SelectorDrawWords

private theorem selectorEncodedHighShare_encode (base : QuadOmitted F κ old)
    (row : Fin 2 → (EncodedGroup.ofDescription F κ old).Scalar)
    (mask : (EncodedGroup.ofDescription F κ old).Scalar ×
      (Fin 2 → (EncodedGroup.ofDescription F κ old).Scalar)) (digit : SelectorDigit r) :
    let e := EncodedGroup.scalarEquiv F κ old
    selectorEncodedHighShare (EncodedGroup.ofDescription F κ old) (selectorEncodeOmitted base)
      row mask digit = selectorEncodeOmitted (selectorHighShare base (e ∘ row) (e mask.1, e ∘ mask.2) digit) := by
  simp only [selectorEncodedHighShare_components, EncodedGroup.ofDescription_bracket,
    selectorEncodeOmitted, Function.comp_apply, EncodedGroup.ofDescription_add,
    selectorHighShare, bracketOmitted, QuadOmitted.add, selectorHighExponents,
    map_add, map_mul, map_natCast]
  rfl

private theorem selectorEncodedLowShare_encode
    (row : Fin 2 → (EncodedGroup.ofDescription F κ old).Scalar)
    (mask : (EncodedGroup.ofDescription F κ old).Scalar ×
      (Fin 2 → (EncodedGroup.ofDescription F κ old).Scalar)) (digit : SelectorDigit r) :
    let e := EncodedGroup.scalarEquiv F κ old
    selectorEncodedLowShare (EncodedGroup.ofDescription F κ old) row mask digit =
      selectorEncodeOmitted (selectorLowShare (e ∘ row) (e mask.1, e ∘ mask.2) digit) := by
  simp only [selectorEncodedLowShare_components, EncodedGroup.ofDescription_bracket,
    selectorEncodeOmitted, Function.comp_apply, selectorLowShare, bracketOmitted,
    selectorLowExponents, map_sub, map_mul, map_natCast]
  rfl

theorem selectorEncodedEntries_toCoins (node : SelectionInstructions)
    (words : SelectorDrawWords F κ node.matchingCap ell (Fin node.grids) (Fin node.matchings))
    (base : node.Omission → QuadOmitted F κ old)
    (row : Fin 2 → (EncodedGroup.ofDescription F κ old).Scalar) :
    let e := EncodedGroup.scalarEquiv F κ next
    let entries := selectorEncodedEntries (EncodedGroup.ofDescription F κ old)
      (EncodedGroup.ofDescription F κ next) node words (selectorEncodeOmitted ∘ base) row
    (entries.1.map e, entries.2.map e) = selectorEntries (words.toCoins old next) base
      (EncodedGroup.scalarEquiv F κ old ∘ row) (List.finRange node.grids) (List.finRange node.matchings) := by
  dsimp only
  rw [selectorEncodedEntries_eq_maps]
  simp only [selectorEntries, List.map_map, Prod.mk.injEq]
  constructor
  · apply List.map_congr_left
    intro slot _
    cases slot with
    | one => exact map_one _
    | matrix pair guess bit out inner shifted =>
      cases shifted <;> simp only [Function.comp_apply, selectorLeftValue, selectorLeftSlotValue,
        Bool.false_eq_true, ite_false, ite_true, SelectorDrawWords.toCoins, map_mul, map_natCast,
        SelectorDrawWords.encodedMatrix_toCoins (old := old)]
    | payload pair guess i =>
      simp only [Function.comp_apply, selectorLeftValue, selectorLeftSlotValue, selectorBitValue,
        selectorEncodedHighShare_encode, selectorWriteEncodedShare_encode, words.encodedMasks_toCoins (next := next),
        selectorWrittenHigh, SelectorDrawWords.toCoins, apply_ite, map_zero, map_one]
      rfl
  · apply List.map_congr_left
    intro slot _
    cases slot with
    | one => exact map_one _
    | column pair guess bit inner shifted =>
      cases shifted <;> simp only [Function.comp_apply, selectorRightValue, selectorRightSlotValue,
        Bool.false_eq_true, ite_false, ite_true, SelectorDrawWords.toCoins, map_mul, map_natCast,
        SelectorDrawWords.encodedColumn_toCoins (old := old)]
    | payload pair guess i =>
      simp only [Function.comp_apply, selectorRightValue, selectorRightSlotValue, selectorBitValue,
        selectorEncodedLowShare_encode, selectorWriteEncodedShare_encode, words.encodedMasks_toCoins (next := next),
        selectorWrittenLow, SelectorDrawWords.toCoins, apply_ite, map_zero, map_one]
      rfl


namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}

set_option maxHeartbeats 1500000 in
theorem selectorEntriesAt_toCoins (H : OrderHonestState S) (old next : Fin C.levels)
    (node : SelectionInstructions) :
    let entries := H.encryption.selectorEntriesAt old next node
    let data := H.selectorData old next node
    (entries.1.map fun a => (a.val : C.pairing.Scalar (C.groupIndex I) (S.groups next)),
      entries.2.map fun a => (a.val : C.pairing.Scalar (C.groupIndex I) (S.groups next))) =
    selectorEntries (H.selectorTape old next node) data.base data.row
      (List.finRange node.grids) (List.finRange node.matchings) := by
  obtain ⟨tail, ⟨pk, rawB, shares, seeds, tape⟩, heq⟩ := H
  dsimp only at heq
  subst pk
  let E : EncryptionState C I := ⟨(S.issue tail).publicKey, rawB, shares, seeds, tape⟩
  let H : OrderHonestState S := ⟨tail, E, rfl⟩
  let F := C.pairing
  let κ := C.groupIndex I
  let oldPK := (S.quadMaster old tail).publicKey
  let nextPK := (S.quadMaster next tail).publicKey
  let words := node.selectorDrawWords F κ (C.scalarTapeWidth I) tape
  let base := fun pair : node.Omission =>
    if h : node.position pair.1 pair.2 < S.plan.secondWidth old then
      quadOmittedBase oldPK (H.fieldRows old) ⟨node.position pair.1 pair.2, h⟩
    else ⟨0, fun _ => 0⟩
  change ((E.selectorEntriesAt old next node).1.map
      (fun a => (a.val : F.Scalar κ (S.groups next))), (E.selectorEntriesAt old next node).2.map
      (fun a => (a.val : F.Scalar κ (S.groups next)))) =
    selectorEntries (words.toCoins (S.groups old) (S.groups next)) base (H.fieldRows old).r₁
      (List.finRange node.grids) (List.finRange node.matchings)
  have hold : E.pk.quad old = quadPublicKeyWords oldPK := quadSplitPublicKey_encode oldPK
  have hnext : E.pk.quad next = quadPublicKeyWords nextPK := quadSplitPublicKey_encode nextPK
  let rows := quadDrawRows (EncodedGroup.ofDescription F κ (S.groups old)) (C.scalarTapeWidth I)
    (S.plan.instructions.levels old).rowStart tape
  have hRows : H.fieldRows old = quadFieldRows F κ (S.groups old) rows := by
    dsimp only [fieldRows, H, EncryptionState.rows]
    erw [hold]
    unfold quadFieldRows
    change (⟨fun i => (rows.r₀ i).val, fun i => (rows.r₁ i).val, fun i => (rows.r₂ i).val⟩ :
      QuadEncTape (F.Scalar κ (S.groups old))) = _
    apply QuadEncTape.mk.injEq .. |>.mpr
    exact ⟨funext fun i => EncodedGroup.scalarEquiv_valCast (rows.r₀ i),
      funext fun i => EncodedGroup.scalarEquiv_valCast (rows.r₁ i),
      funext fun i => EncodedGroup.scalarEquiv_valCast (rows.r₂ i)⟩
  have hBase (pair : node.Omission) :
      (if h : node.position pair.1 pair.2 < S.plan.secondWidth old then
        quadEncodedBase (quadPublicKeyWords oldPK) rows ⟨node.position pair.1 pair.2, h⟩
      else ((EncodedGroup.ofDescription F κ (S.groups old)).zero .two,
        fun _ => (EncodedGroup.ofDescription F κ (S.groups old)).zero .one)) =
      selectorEncodeOmitted (base pair) := by
    by_cases h : node.position pair.1 pair.2 < S.plan.secondWidth old
    · rw [dite_eq_left h]
      have beq : base pair = quadOmittedBase oldPK (H.fieldRows old) ⟨_, h⟩ := dite_eq_left h
      rw [beq, hRows]
      exact quadEncodedBase_encode oldPK rows _
    · rw [dite_eq_right h]
      have beq : base pair = ⟨0, fun _ => 0⟩ := dite_eq_right h
      rw [beq]
      exact Prod.ext ((F.operations κ .two).zeroCorrect (S.groups old))
        (funext fun _ => (F.operations κ .one).zeroCorrect (S.groups old))
  let read := fun (prev : QuadEncodedPublicKey F κ (S.plan.firstWidth old) (S.plan.secondWidth old))
      (nextGroup : EncodedGroup F κ) =>
    let nativeRows := quadDrawRows prev.group (C.scalarTapeWidth I)
      (S.plan.instructions.levels old).rowStart tape
    let nativeBase := fun pair : node.Omission =>
      if h : node.position pair.1 pair.2 < S.plan.secondWidth old then
        quadEncodedBase prev nativeRows ⟨node.position pair.1 pair.2, h⟩
      else (prev.group.zero .two, fun _ => prev.group.zero .one)
    let values := selectorEncodedEntries prev.group nextGroup node words nativeBase nativeRows.r₁
    (values.1.map fun a => (a.val : F.Scalar κ (S.groups next)),
      values.2.map fun a => (a.val : F.Scalar κ (S.groups next)))
  change read (E.pk.quad old) (E.pk.quad next).group = _
  rw [hold, hnext]
  have hBaseFun := funext hBase
  let nativeBase := fun pair : node.Omission =>
    if h : node.position pair.1 pair.2 < S.plan.secondWidth old then
      quadEncodedBase (quadPublicKeyWords oldPK) rows ⟨node.position pair.1 pair.2, h⟩
    else ((EncodedGroup.ofDescription F κ (S.groups old)).zero .two,
      fun _ => (EncodedGroup.ofDescription F κ (S.groups old)).zero .one)
  let castEntries := fun b : node.Omission → SelectorEncodedTriple F κ =>
    let entries := selectorEncodedEntries (EncodedGroup.ofDescription F κ (S.groups old))
      (EncodedGroup.ofDescription F κ (S.groups next)) node words b rows.r₁
    (entries.1.map fun a => (a.val : F.Scalar κ (S.groups next)),
      entries.2.map fun a => (a.val : F.Scalar κ (S.groups next)))
  change castEntries nativeBase = _
  rw [show nativeBase = selectorEncodeOmitted ∘ base from hBaseFun, hRows]
  have hc : (fun a : (EncodedGroup.ofDescription F κ (S.groups next)).Scalar =>
      (a.val : F.Scalar κ (S.groups next))) = EncodedGroup.scalarEquiv F κ (S.groups next) :=
    funext EncodedGroup.scalarEquiv_valCast
  unfold castEntries
  rw [hc]
  exact selectorEncodedEntries_toCoins node words base rows.r₁

end OrderHonestState

end Obfuscation.FE1

end
