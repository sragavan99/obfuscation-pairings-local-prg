module

public import Obfuscation.Lib.FE1.OrderRootLaw
public import Obfuscation.Proofs.def_instruction_list
public import Obfuscation.Proofs.lem_pattern_forms
public import Obfuscation.Proofs.lem_dims
import Obfuscation.Lib.FE1.QuadraticValueLaw
import Obfuscation.Lib.FE1.OrderQuadCodec

/-!
Outside Lean: Mathlib's finite product equivalence and casts (`finProdFinEquiv`,
`ZMod.val_one`, `Int.cast_natCast`) and Lean's finite array and option lookup laws.

Checks that the deterministic native root input lists and coefficients evaluate to
exactly the root powers used by the order hybrid.
-/

public noncomputable section

namespace Obfuscation.FE1.OrderHonestState

open Bilinear Sharing Cslib ExpGarbling OpenPower

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}

theorem rootProbeArrays (H : OrderHonestState S) :
    DescentPlan.probeArrays (rootLiterals (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I) C.generator.arity (C.nativeLength I)) H.encryption.readPointer =
      rootArrays H.encryption.seeds := by
  funext r i a j
  unfold DescentPlan.probeArrays rootLiterals rootArrays patternArrays
  dsimp only
  let info := (rootOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
    (C.sharingIndex I) (C.formulaBound I) C.generator.arity).symm r
  let slot := paddedTemplateSlot info.1 i.divNat
  let col := OutputMatrix.columnPermutation (C.gridLog I) (Routing.offsetCode slot.2.2) j
  change (if H.encryption.readPointer (.seed slot.1.val slot.2.1.val col.val a.val (info.2 i)) then 1 else 0) =
    if H.encryption.seeds slot.1 slot.2.1 col a = info.2 i then 1 else 0
  have ht : slot.2.1.val < C.matrixTypes I := slot.2.1.isLt
  simp only [EncryptionState.readPointer, dite_eq_left slot.1.isLt, dite_eq_left ht,
    dite_eq_left col.isLt, dite_eq_left a.isLt, beq_iff_eq]
  rfl

private theorem rootFirstWidth (hInstructions : S.plan.InstructionsCorrect) :
    S.plan.firstWidth ⟨0, S.hk⟩ = C.rootBlocks I * max 3 (S.plan.descent.rawFirstCount 0) := by
  let t : Fin C.levels := ⟨0, S.hk⟩
  have hSize := (hInstructions.2.1 t).1
  change (S.plan.instructions.levels t).first.size = S.plan.descent.rawFirstCount 0 at hSize
  unfold PublicPlan.firstWidth InstructionList.firstWidth InstructionList.firstCount
  simp only [InstructionList.incoming, InstructionList.previousLevel, t, Nat.lt_irrefl, dite_false,
    Option.elim_none, List.map_nil, List.sum_nil, Nat.add_zero, ite_true, hSize]

private theorem rootSecondWidth (hInstructions : S.plan.InstructionsCorrect) :
    S.plan.secondWidth ⟨0, S.hk⟩ = max 3 (S.plan.descent.rawSecondCount 0) := by
  let t : Fin C.levels := ⟨0, S.hk⟩
  have hSize := (hInstructions.2.1 t).2.1
  change (S.plan.instructions.levels t).second.size = S.plan.descent.rawSecondCount 0 at hSize
  unfold PublicPlan.secondWidth InstructionList.secondWidth InstructionList.secondCount
  simp only [InstructionList.incoming, InstructionList.previousLevel, t, Nat.lt_irrefl, dite_false,
    Option.elim_none, List.map_nil, List.sum_nil, Nat.add_zero, hSize]

private theorem encodedOrder_gt_one (H : OrderHonestState S) (t : Fin C.levels) :
    1 < (H.encryption.pk.quad t).group.order := by
  rw [H.encodedGroup_eq t, EncodedGroup.ofDescription_order]
  exact lt_of_lt_of_le (show 1 < C.pairing.orderFloor (C.groupIndex I) from C.pairing.orderFloor_ge_two _)
    (C.pairing.orderFloor_le _ _)

private theorem second_descent_of_easy {k M m roots pBits : ℕ} (D : DescentPlan k M m roots pBits)
    (arrays : Fin roots → Arrays k M m) (forest : List (ForestNode D.schedule M m roots pBits))
    (t : ℕ) (j : Fin (D.rawSecondCount t)) (h : DescentPlan.omissionKey (D.secondKey t j) = false) :
    D.numericalSecond arrays forest t true j = D.numericalSecond arrays forest t false j := by
  unfold DescentPlan.numericalSecond
  split
  · rfl
  · simp only [h, Bool.not_false, Bool.or_true, ite_true]

private theorem rootSecondList_eq (H : OrderHonestState S) (hInstructions : S.plan.InstructionsCorrect)
    (j : Fin (S.plan.secondWidth ⟨0, S.hk⟩)) :
    let t : Fin C.levels := ⟨0, S.hk⟩
    let D := S.plan.descent
    let arrays := rootArrays H.encryption.seeds
    let forest := D.numericalForest (D.probeWeights H.encryption.readPointer) arrays
    (H.quadData t).z₂ j =
      (DescentPlan.padValues (D.numericalSecond arrays forest 0 true) (Fin.cast (rootSecondWidth hInstructions) j) :
        C.pairing.Scalar (C.groupIndex I) (S.groups t)) := by
  let t : Fin C.levels := ⟨0, S.hk⟩
  let D := S.plan.descent
  let E := H.encryption
  let level := S.plan.instructions.levels t
  let arrays := rootArrays (arity := C.generator.arity) E.seeds
  let forest := D.numericalForest (D.probeWeights E.readPointer) arrays
  let G := (E.pk.quad t).group
  let inst : Fact (1 < G.order) := ⟨encodedOrder_gt_one H t⟩
  have hSame : E.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  have hLevel : E.pk.instructions.levels t = level := congrArg (fun p => p.levels t) hSame
  have hSize : level.second.size = D.rawSecondCount 0 := (hInstructions.2.1 t).2.1
  have hIncoming : (E.incoming t).2 = [] := by
    unfold EncryptionState.incoming InstructionList.previousLevel
    rfl
  dsimp only [quadData, EncryptionState.secondList, Fin.val_cast]
  erw [hLevel, hIncoming]
  simp only [DescentPlan.padValues, Fin.val_cast]
  by_cases hj : j.val < D.rawSecondCount 0
  · rw [dite_eq_left hj]
    have hj' : j.val < level.second.size := hSize.symm ▸ hj
    cases hOpt : level.second[j.val] with
    | none =>
      rw [Array.getElem?_eq_getElem hj', hOpt]
      change ((if hj : j.val < D.rawSecondCount 0 then D.numericalSecond arrays forest 0 true ⟨_, hj⟩ else 0 : ℤ) :
        C.pairing.Scalar (C.groupIndex I) (S.groups t)) = _
      rw [dite_eq_left hj]
    | some product =>
      rw [Array.getElem?_eq_getElem hj', hOpt]
      have hEasy : S.plan.instructions.isOmitted t j.val = false := by
        unfold InstructionList.isOmitted
        change (match level.second[j.val]? with | some none => true | _ => false) = false
        rw [Array.getElem?_eq_getElem hj', hOpt]
      have hKey := (hInstructions.2.1 t).2.2.2.2.1 ⟨j.val, hj⟩
      have hNum := (hInstructions.2.2.1 E.readPointer t).2 ⟨j.val, hj⟩ hEasy
      change D.numericalSecond (DescentPlan.probeArrays _ E.readPointer)
        (D.numericalForest (D.probeWeights E.readPointer) (DescentPlan.probeArrays _ E.readPointer)) 0 false
        ⟨j.val, hj⟩ = _ at hNum
      erw [rootProbeArrays H] at hNum
      change D.numericalSecond arrays forest 0 false ⟨j.val, hj⟩ =
        if ((level.second[j.val]?.join).getD ⟨false, []⟩).value E.readPointer then 1 else 0 at hNum
      rw [Array.getElem?_eq_getElem hj', hOpt] at hNum
      change _ = if product.value H.encryption.readPointer then 1 else 0 at hNum
      have hEq := second_descent_of_easy D arrays forest 0 ⟨j.val, hj⟩ (hKey.symm.trans hEasy)
      rw [hEq, hNum]
      simp only [Option.map_some]
      by_cases hb : product.value H.encryption.readPointer
      · simp only [hb, ite_true]
        change ((1 : G.Scalar).val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) = ((1 : ℤ) : _)
        simp only [ZMod.val_one, Nat.cast_one, Int.cast_one]
      · simp only [hb, ite_false, Bool.false_eq_true]
        change ((0 : G.Scalar).val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) = ((0 : ℤ) : _)
        simp only [ZMod.val_zero, Nat.cast_zero, Int.cast_zero]
  · rw [dite_eq_right hj, Array.getElem?_eq_none (show level.second.size ≤ j.val by omega)]
    simp [ZMod.val_zero]

private theorem rootInputPointer_succ {shares width : ℕ} (j : Fin (shares * width)) :
    rootInputPointer shares width j.succ.val = some (finProdFinEquiv.symm j) := by
  unfold rootInputPointer
  have hn : j.succ.val ≠ 0 := by simp
  rw [ite_eq_right hn]
  dsimp only
  have hq : j.val / width < shares := (finProdFinEquiv.symm j).1.isLt
  have hr : j.val % width < width := (finProdFinEquiv.symm j).2.isLt
  simp only [Fin.val_succ, Nat.add_sub_cancel, dite_eq_left (show j.val / width < shares ∧ j.val % width < width from ⟨hq, hr⟩)]
  rfl

private theorem shareBitValue (b : ZMod 2) : (b.val : ℤ) = if b = 1 then 1 else 0 := by
  have h := ZMod.val_lt b
  have hcases : b.val = 0 ∨ b.val = 1 := by omega
  rcases hcases with h0 | h1
  · have hb : b = 0 := ZMod.val_injective 2 (h0.trans (ZMod.val_zero).symm)
    subst b
    decide
  · have hb : b = 1 := ZMod.val_injective 2 (h1.trans (by decide : (1 : ZMod 2).val = 1).symm)
    subst b
    decide

private def rootFirstRead (H : OrderHonestState S) (i : ℕ) : (H.encryption.pk.quad ⟨0, S.hk⟩).group.Scalar :=
  match (S.plan.instructions.levels ⟨0, S.hk⟩).first[i]? with
  | some product => if product.value H.encryption.readPointer then 1 else 0
  | none => 0

private theorem rootFirstRead_eq (H : OrderHonestState S) (hInstructions : S.plan.InstructionsCorrect)
    (i : Fin (max 3 (S.plan.descent.rawFirstCount 0))) :
    let t : Fin C.levels := ⟨0, S.hk⟩
    let D := S.plan.descent
    let arrays := rootArrays H.encryption.seeds
    let forest := D.numericalForest (D.probeWeights H.encryption.readPointer) arrays
    ((H.rootFirstRead i.val).val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) =
      (DescentPlan.padValues (D.numericalFirst forest 0) i : ℤ) := by
  let t : Fin C.levels := ⟨0, S.hk⟩
  let D := S.plan.descent
  let E := H.encryption
  let level := S.plan.instructions.levels t
  let arrays := rootArrays (arity := C.generator.arity) E.seeds
  let forest := D.numericalForest (D.probeWeights E.readPointer) arrays
  let G := (E.pk.quad t).group
  let inst : Fact (1 < G.order) := ⟨encodedOrder_gt_one H t⟩
  have hSize : level.first.size = D.rawFirstCount 0 := (hInstructions.2.1 t).1
  dsimp only [rootFirstRead, DescentPlan.padValues]
  change ((match level.first[i.val]? with
      | some product => if product.value H.encryption.readPointer then (1 : G.Scalar) else 0
      | none => 0).val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) = _
  by_cases hi : i.val < D.rawFirstCount 0
  · rw [dite_eq_left hi]
    have hi' : i.val < level.first.size := hSize.symm ▸ hi
    rw [Array.getElem?_eq_getElem hi']
    have hNum := (hInstructions.2.2.1 E.readPointer t).1 ⟨i.val, hi⟩
    change D.numericalFirst (D.numericalForest (D.probeWeights E.readPointer)
      (DescentPlan.probeArrays _ E.readPointer)) 0 ⟨i.val, hi⟩ = _ at hNum
    erw [rootProbeArrays H] at hNum
    change D.numericalFirst forest 0 ⟨i.val, hi⟩ =
      if (level.first[i.val]?.getD ⟨false, []⟩).value E.readPointer then 1 else 0 at hNum
    rw [Array.getElem?_eq_getElem hi', Option.getD_some] at hNum
    change _ = if (level.first[i.val]'hi').value H.encryption.readPointer then 1 else 0 at hNum
    rw [hNum]
    by_cases hb : (level.first[i.val]'hi').value H.encryption.readPointer
    · simp only [hb, ite_true, ZMod.val_one, Nat.cast_one, Int.cast_one]
    · simp only [hb, ite_false, Bool.false_eq_true, ZMod.val_zero, Nat.cast_zero, Int.cast_zero]
  · rw [dite_eq_right hi, Array.getElem?_eq_none (show level.first.size ≤ i.val by omega)]
    simp only [ZMod.val_zero, Nat.cast_zero, Int.cast_zero]

private theorem rootFirstList_eq (H : OrderHonestState S) (hInstructions : S.plan.InstructionsCorrect)
    (i : Fin (S.plan.firstWidth ⟨0, S.hk⟩)) :
    let t : Fin C.levels := ⟨0, S.hk⟩
    let D := S.plan.descent
    let arrays := rootArrays H.encryption.seeds
    let forest := D.numericalForest (D.probeWeights H.encryption.readPointer) arrays
    (H.quadData t).z₁ i =
      (rootFirstList H.encryption.inputShares (DescentPlan.padValues (D.numericalFirst forest 0))
        (Fin.cast (rootFirstWidth hInstructions) i) : C.pairing.Scalar (C.groupIndex I) (S.groups t)) := by
  let t : Fin C.levels := ⟨0, S.hk⟩
  let D := S.plan.descent
  let E := H.encryption
  let level := S.plan.instructions.levels t
  let arrays := rootArrays (arity := C.generator.arity) E.seeds
  let forest := D.numericalForest (D.probeWeights E.readPointer) arrays
  let n := max 3 (D.rawFirstCount 0)
  let G := (E.pk.quad t).group
  let decode : Fin (C.rootBlocks I * n) ≃ Fin (C.rootBlocks I) × Fin n := finProdFinEquiv.symm
  let ij := decode (Fin.cast (rootFirstWidth hInstructions) i)
  have hBlock : i.val / n = ij.1.val := rfl
  have hPos : i.val % n = ij.2.val := rfl
  have hSame : E.pk.instructions = S.plan.instructions := congrArg PublicKey.instructions H.publicKey_eq
  have hLevel : E.pk.instructions.levels t = level := congrArg (fun p => p.levels t) hSame
  have hSize : level.first.size = D.rawFirstCount 0 := (hInstructions.2.1 t).1
  have hIncoming : (E.incoming t).1 = [] := by unfold EncryptionState.incoming InstructionList.previousLevel; rfl
  have hRead : ((H.rootFirstRead ij.2.val).val : C.pairing.Scalar (C.groupIndex I) (S.groups t)) =
      (DescentPlan.padValues (D.numericalFirst forest 0) ij.2 : ℤ) := rootFirstRead_eq H hInstructions ij.2
  have hDivRead (z : ℕ) : (match level.first[z]? with
      | some product => if product.value H.encryption.readPointer then (1 : G.Scalar) else 0
      | none => (#[] : Array G.Scalar)[z - D.rawFirstCount 0]?.getD 0) = H.rootFirstRead z := by
    unfold rootFirstRead
    cases level.first[z]? <;> rfl
  dsimp only [quadData, EncryptionState.firstList, Fin.val_cast]
  erw [hLevel, hIncoming]
  simp only [t, ite_true, hSize]
  rw [hBlock, hPos]
  have hReplace := congrArg (fun z : G.Scalar =>
    ((if ij.1.val = 0 then z else
      (rootInputPointer (C.shares I) (C.extendedWidth I) ij.1.val).elim 0 (fun (u, x) =>
        if E.inputShares u x = 1 then z else 0)).val :
        C.pairing.Scalar (C.groupIndex I) (S.groups t))) (hDivRead ij.2.val)
  refine hReplace.trans ?_
  change ((if ij.1.val = 0 then H.rootFirstRead ij.2.val else
      (rootInputPointer (C.shares I) (C.extendedWidth I) ij.1.val).elim 0 (fun (u, x) =>
        if E.inputShares u x = 1 then H.rootFirstRead ij.2.val else 0)).val :
        C.pairing.Scalar (C.groupIndex I) (S.groups t)) =
    ((Fin.cases 1 (fun j => let pair := finProdFinEquiv.symm j; ((E.inputShares pair.1 pair.2).val : ℤ)) ij.1 *
      DescentPlan.padValues (D.numericalFirst forest 0) ij.2 : ℤ) : _)
  obtain ⟨block, entry⟩ := ij
  cases block using Fin.cases with
  | zero =>
    simp only [Fin.val_zero, ite_true, Fin.cases_zero, one_mul]
    exact hRead
  | succ block =>
    let pair := finProdFinEquiv.symm block
    have hPtr := rootInputPointer_succ block
    have hBit := shareBitValue (E.inputShares pair.1 pair.2)
    simp only [Fin.val_succ, Nat.succ_ne_zero, ite_false, Fin.cases_succ]
    erw [hPtr]
    change ((if E.inputShares pair.1 pair.2 = 1 then H.rootFirstRead entry.val else (0 : G.Scalar)).val :
         C.pairing.Scalar (C.groupIndex I) (S.groups t)) =
      ((E.inputShares pair.1 pair.2).val * (DescentPlan.padValues (D.numericalFirst forest 0) entry) : ℤ)
    rw [hBit]
    by_cases hb : E.inputShares pair.1 pair.2 = 1
    · simp only [hb, ite_true, one_mul]
      exact hRead
    · simp only [hb, ite_false, zero_mul, ZMod.val_zero, Nat.cast_zero, Int.cast_zero]

private theorem rootIntegerColumn (H : OrderHonestState S) (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hArity : ∀ u i, (C.rows I S.wirings u i).arity = C.generator.arity)
    (address : RootColumnIndex (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I)) :
    let D := S.plan.descent
    let arrays := rootArrays H.encryption.seeds
    let forest := D.numericalForest (D.probeWeights H.encryption.readPointer) arrays
    let left := DescentPlan.padValues (D.numericalFirst forest 0)
    let right := DescentPlan.padValues (D.numericalSecond arrays forest 0 true)
    let output : MatrixSlots (C.shares I) (C.matrixTypes I) (C.matrixSide I) :=
      fun u a j i => (C.rows I S.wirings u i).eval (H.encryption.seeds u a j)
    quadValue (rootFirstList H.encryption.inputShares left) right
      (rootColumn S.sharing (C.rows I S.wirings) D.paddedRootCoefficients address) =
      match address.2 with
      | .inl emitted => (templateValue S.sharing H.encryption.inputShares output address.1 (.inl emitted)).val
      | .inr scalar => maskValue (ellP := C.scalarTapeWidth I) (W := C.groupW I) (maskWords output (address.1, scalar)) := by
  let q := C.gridLog I
  let ellP := C.scalarTapeWidth I
  let W := C.groupW I
  let h := C.sharingIndex I
  let S₀ := C.formulaBound I
  let XLen := C.extendedWidth I
  let arity := C.generator.arity
  let nG := C.nativeLength I
  let pBits := C.orderBits I
  let rows := C.rows I S.wirings
  have hGrid : (nG : ℝ) = (Routing.M q : ℝ) ^ (1 - alpha C.generator) := by
    have hWidth : Routing.M q = I.matrixWidth C.generator C.compression C.constants := I.routingWidth_eq ..
    rw [hWidth]
    exact (Obfuscation.lem_dims C.generator C.compression C.constants I shape).2.2.2.1
  have hDescent : S.plan.descent = C.descentPlan I rows S.hk := congrArg PublicPlan.descent hPlan
  let D₀ := C.descentPlan I rows S.hk
  have hForms := (@Obfuscation.lem_pattern_forms q ellP W h S₀ XLen arity nG pBits
    (alpha C.generator) S.hk C.alpha_pos C.alpha_lt_one (C.nativeLength_pos I) hGrid
    (constructionAdmissible S.hk C.alpha_pos C.alpha_lt_one)
    (C.pairing.elementLength .one (C.groupIndex I)) (C.pairing.elementLength .two (C.groupIndex I))
    S.sharing rows hArity).2.2.2 H.encryption.seeds H.encryption.inputShares
      (D₀.probeWeights H.encryption.readPointer)
  dsimp only
  rw [hDescent]
  obtain ⟨cell, emitted | scalar⟩ := address
  · exact hForms.2.1 cell emitted
  · exact hForms.2.2 cell scalar

private theorem quadValue_transport {R : Type} [Ring R] {a b a' b' : ℕ}
    (h₁ : a = a') (h₂ : b = b')
    (left : Fin a' → R) (right : Fin b' → R) (coeff : QuadForm R a' b') :
    quadValue (fun i => left (Fin.cast h₁ i)) (fun j => right (Fin.cast h₂ j))
      (fun (i, j) => coeff (Fin.cast h₁ i, Fin.cast h₂ j)) = quadValue left right coeff := by
  subst a b
  rfl

theorem quadOrderRoot_columns (H : OrderHonestState S) (valid : C.Valid) (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hArity : ∀ u i, (C.rows I S.wirings u i).arity = C.generator.arity)
    (j : Fin (S.plan.columns ⟨0, S.hk⟩)) :
    let t : Fin C.levels := ⟨0, S.hk⟩
    let data := H.quadData t
    let order := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
      (C.sharingIndex I) (C.formulaBound I)
    bracketElement C.pairing .two (C.groupIndex I) (S.groups t)
      (quadValue data.z₁ data.z₂ (data.forms j)) = H.rootPowers.columnPower (order.symm (Fin.cast (by rfl) j)) := by
  let t : Fin C.levels := ⟨0, S.hk⟩
  let D := S.plan.descent
  let R := C.pairing.Scalar (C.groupIndex I) (S.groups t)
  let arrays := rootArrays (arity := C.generator.arity) H.encryption.seeds
  let forest := D.numericalForest (D.probeWeights H.encryption.readPointer) arrays
  let left := rootFirstList H.encryption.inputShares (DescentPlan.padValues (D.numericalFirst forest 0))
  let right := DescentPlan.padValues (D.numericalSecond arrays forest 0 true)
  let order := rootColumnOrdinal (C.gridLog I) (C.scalarTapeWidth I) (C.groupW I)
    (C.sharingIndex I) (C.formulaBound I)
  let address := order.symm (Fin.cast (by rfl) j)
  let coeff := rootColumn S.sharing (C.rows I S.wirings) D.paddedRootCoefficients address
  have hInstructions : S.plan.InstructionsCorrect := by
    rw [hPlan]
    exact (Obfuscation.def_instruction_list C I valid shape S.hk S.wirings).1
  let h₁ := rootFirstWidth hInstructions
  let h₂ := rootSecondWidth hInstructions
  have hL : (H.quadData t).z₁ = fun i => (left (Fin.cast h₁ i) : R) := funext (rootFirstList_eq H hInstructions)
  have hR : (H.quadData t).z₂ = fun j => (right (Fin.cast h₂ j) : R) := funext (rootSecondList_eq H hInstructions)
  have hF : (H.quadData t).forms j = fun (i, j) => (coeff (Fin.cast h₁ i, Fin.cast h₂ j) : R) := by
    funext ij
    obtain ⟨i, l⟩ := ij
    have hj : j.val < C.rootColumns I := j.isLt
    have hi : i.val < C.rootBlocks I * max 3 (D.rawFirstCount 0) := (Fin.cast h₁ i).isLt
    have hl : l.val < max 3 (D.rawSecondCount 0) := (Fin.cast h₂ l).isLt
    simp only [quadData, PublicPlan.orderForms, PublicPlan.coefficient, t, ite_true, dite_eq_left hj,
      selectorExtendCoefficient]
    erw [dite_eq_left (show i.val < ((C.sharingIndex I + 1) * C.extendedWidth I + 1) *
      max 3 (S.plan.descent.rawFirstCount 0) ∧ l.val < max 3 (S.plan.descent.rawSecondCount 0) from ⟨hi, hl⟩)]
    rfl
  change bracketElement C.pairing .two (C.groupIndex I) (S.groups t)
    (quadValue (H.quadData t).z₁ (H.quadData t).z₂ ((H.quadData t).forms j)) = H.rootPowers.columnPower address
  rw [hL, hR, hF]
  have hTrans := quadValue_transport h₁ h₂ (fun x => (left x : R)) (fun y => (right y : R))
    (fun ij => (coeff ij : R))
  refine (congrArg (bracketElement C.pairing .two (C.groupIndex I) (S.groups t)) hTrans).trans ?_
  refine (congrArg (bracketElement C.pairing .two (C.groupIndex I) (S.groups t))
    (quadValue_cast_int (R := R) left right coeff)).trans ?_
  have hVal := rootIntegerColumn H shape hPlan hArity address
  change quadValue left right coeff = _ at hVal
  rw [hVal]
  obtain ⟨cell, emitted | scalar⟩ := address
  · simp only [templateValue, rootPowers, RootColumnPowers.ofEmitted, Int.cast_natCast]
    rfl
  · simp only [rootPowers, RootColumnPowers.ofEmitted, maskPower, Int.cast_natCast]
    rfl

end Obfuscation.FE1.OrderHonestState

end
