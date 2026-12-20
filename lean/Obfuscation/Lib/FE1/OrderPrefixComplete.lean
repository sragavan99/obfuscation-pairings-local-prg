module

public import Obfuscation.Lib.FE1.OrderPrefixGroups
public import Obfuscation.Lib.FE1.OrderQuadFairValues
public import Obfuscation.Lib.FE1.OrderQuadInputsCircuit
import Obfuscation.Lib.FE1.OrderQuadCodec

/-!
Checks that one live receiving description leaves the earlier completed
levels, the prepared selector inputs, and the root matrix fixed.
Outside Lean: Lean's dependent equality transport, list lookup and
function extensionality.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o}
variable {groups : C.LevelDescriptions I}

namespace OrderHonestState

variable (H : OrderHonestState S) (K : OrderHonestState (S.suffixWithGroups groups))

private theorem tapeWords_eq (tape : H.encryption.tape = K.encryption.tape) (node : SelectionInstructions) :
    node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape :=
  congrArg _ tape

private theorem fixedSelectorAdvice (old t : Fin C.levels)
    (tail : H.setupTail = K.setupTail) (tape : H.encryption.tape = K.encryption.tape)
    (desc : S.groups old = groups old) (node : SelectionInstructions) :
    H.selectorHonestAdvice old t node = K.selectorHonestAdvice old t node := by
  rw [H.selectorHonestAdvice_onRaw, K.selectorHonestAdvice_onRaw, tail, tape]
  change S.orderHonestAdviceAt old (S.groups old) K.setupTail K.encryption.tape node =
    S.orderHonestAdviceAt old (groups old) K.setupTail K.encryption.tape node
  rw [desc]

private theorem fixedIncoming (prev t : Fin C.levels) (d : C.pairing.Desc (C.groupIndex I))
    (tail : H.setupTail = K.setupTail) (tape : H.encryption.tape = K.encryption.tape)
    (desc : S.groups prev = groups prev) :
    SelectorHonestAdvice.incoming d (S.plan.instructions.levels prev).selectors (H.selectorHonestAdvice prev t) =
      SelectorHonestAdvice.incoming d (S.plan.instructions.levels prev).selectors (K.selectorHonestAdvice prev t) := by
  rw [show H.selectorHonestAdvice prev t = K.selectorHonestAdvice prev t from
    funext (H.fixedSelectorAdvice K prev t tail tape desc)]

private abbrev castScalar {d e : C.pairing.Desc (C.groupIndex I)} (h : d = e)
    (value : C.pairing.Scalar (C.groupIndex I) d) : C.pairing.Scalar (C.groupIndex I) e :=
  cast (congrArg (C.pairing.Scalar (C.groupIndex I)) h) value

private theorem castScalar_family {d e : C.pairing.Desc (C.groupIndex I)} (h : d = e)
    (f : (d : C.pairing.Desc (C.groupIndex I)) → C.pairing.Scalar (C.groupIndex I) d) :
    castScalar h (f d) = f e := by
  cases h
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
/-- A complete word uses only descriptions at or before its own level. -/
theorem completeLevel_congr_across_groups
    (j : Fin C.levels) (descs : ∀ k : Fin C.levels, k ≤ j → S.groups k = groups k)
    (tail : H.setupTail = K.setupTail) (tape : H.encryption.tape = K.encryption.tape)
    (seeds : H.encryption.seeds = K.encryption.seeds) (shares : H.encryption.inputShares = K.encryption.inputShares)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk) (correct : S.plan.InstructionsCorrect) :
    H.completeLevel j = K.completeLevel j := by
  have atJ : S.groups j = groups j := descs j le_rfl
  have hTyped : S.groups j = (S.suffixWithGroups groups).groups j := atJ
  have hDesc (k : Fin C.levels) (h : k.val ≤ j.val) : S.groups k = groups k := descs k h
  have atPrev (k : Fin C.levels) (h : InstructionList.previousLevel j = some k) : S.groups k = groups k := by
    have hs := InstructionList.previousLevel_succ h
    exact hDesc k (by omega)
  have hSums := H.privateSums_congr_across_groups K j.val j le_rfl seeds hPlan hDesc (fun _ _ node _ => H.tapeWords_eq K tape node)
  obtain ⟨hFirst, hSecond⟩ := H.instructionProducts_congr_across_groups K j.val j le_rfl seeds hPlan correct hDesc
    (fun _ _ node _ => H.tapeWords_eq K tape node)
  have left (i : Fin (S.plan.firstWidth j)) :
      castScalar hTyped ((H.quadData j).z₁ i) = (K.quadData j).z₁ i := by
    let base := (S.plan.instructions.levels j).first
    cases prev : InstructionList.previousLevel j with
    | none =>
      have heH := H.rootQuadDataLeft j prev i
      have heK := K.rootQuadDataLeft j prev i
      dsimp only at heH heK
      rw [heH, heK, shares]
      let pick := i.val % max 3 base.size
      let factor := rootLeftFactor K.encryption.inputShares (i.val / max 3 base.size)
      change castScalar hTyped (if factor then (match base[pick]? with
          | some p => selectorBitValue (p.value H.encryption.readPointer)
          | none => 0) else 0) =
        (if factor then (match base[pick]? with
          | some p => selectorBitValue (p.value K.encryption.readPointer)
          | none => 0) else 0)
      by_cases hit : factor = true
      · simp only [hit, ite_true]
        cases hp : base[pick]? with
        | none => exact castScalar_family hTyped (fun _ => 0)
        | some product =>
          change castScalar hTyped (selectorBitValue (product.value H.encryption.readPointer)) = _
          rw [hFirst pick product hp]
          exact castScalar_family hTyped (fun _ => selectorBitValue (product.value K.encryption.readPointer))
      · rw [ite_eq_right hit, ite_eq_right hit]
        exact castScalar_family hTyped (fun _ => 0)
    | some old =>
      have heH := H.positiveQuadDataLeft old j prev i
      have heK := K.positiveQuadDataLeft old j prev i
      dsimp only at heH heK
      rw [heH, heK]
      change castScalar hTyped (match base[i.val]? with | some p => _ | none => _) =
        (match base[i.val]? with | some p => _ | none => _)
      cases hp : base[i.val]? with
      | some product =>
        change castScalar hTyped (selectorBitValue (product.value H.encryption.readPointer)) =
          selectorBitValue (product.value K.encryption.readPointer)
        rw [hFirst i.val product hp]
        exact castScalar_family hTyped (fun _ => selectorBitValue (product.value K.encryption.readPointer))
      | none =>
        change castScalar hTyped ((SelectorHonestAdvice.incoming (S.groups j)
          (S.plan.instructions.levels old).selectors (H.selectorHonestAdvice old j)).1[i.val - base.size]?.getD 0) =
          (SelectorHonestAdvice.incoming ((S.suffixWithGroups groups).groups j)
            (S.plan.instructions.levels old).selectors (K.selectorHonestAdvice old j)).1[i.val - base.size]?.getD 0
        rw [H.fixedIncoming K old j (S.groups j) tail tape (atPrev old prev)]
        exact castScalar_family hTyped (fun d => (SelectorHonestAdvice.incoming d
          (S.plan.instructions.levels old).selectors (K.selectorHonestAdvice old j)).1[i.val - base.size]?.getD 0)
  have right (i : Fin (S.plan.secondWidth j)) :
      castScalar hTyped ((H.quadData j).z₂ i) = (K.quadData j).z₂ i := by
    let base := (S.plan.instructions.levels j).second
    have heH : (H.quadData j).z₂ i = match base[i.val]? with
        | some (some p) => selectorBitValue (p.value H.encryption.readPointer)
        | some none => H.privateSums j i
        | none => (InstructionList.previousLevel j).elim 0 fun old =>
          (SelectorHonestAdvice.incoming (S.groups j) (S.plan.instructions.levels old).selectors
            (H.selectorHonestAdvice old j)).2[i.val - base.size]?.getD 0 := by
      cases prev : InstructionList.previousLevel j with
      | none => exact H.rootQuadDataRight j prev i
      | some old => exact H.quadDataRight_withIncoming old j prev i
    have heK : (K.quadData j).z₂ i = match base[i.val]? with
        | some (some p) => selectorBitValue (p.value K.encryption.readPointer)
        | some none => K.privateSums j i
        | none => (InstructionList.previousLevel j).elim 0 fun old =>
          (SelectorHonestAdvice.incoming ((S.suffixWithGroups groups).groups j) (S.plan.instructions.levels old).selectors
            (K.selectorHonestAdvice old j)).2[i.val - base.size]?.getD 0 := by
      cases prev : InstructionList.previousLevel j with
      | none => exact K.rootQuadDataRight j prev i
      | some old => exact K.quadDataRight_withIncoming old j prev i
    rw [heH, heK]
    cases hp : base[i.val]? with
    | some item =>
      cases item with
      | none =>
        simp only
        rw [congrFun hSums i]
        exact castScalar_family hTyped (fun _ => (K.privateSums j i : _))
      | some product =>
        simp only
        rw [hSecond i.val product hp]
        exact castScalar_family hTyped (fun _ => selectorBitValue (product.value K.encryption.readPointer))
    | none =>
      simp only
      cases prev : InstructionList.previousLevel j with
      | none => exact castScalar_family hTyped (fun _ => 0)
      | some old =>
        simp only [Option.elim_some]
        rw [H.fixedIncoming K old j (S.groups j) tail tape (atPrev old prev)]
        exact castScalar_family hTyped (fun d => (SelectorHonestAdvice.incoming d
          (S.plan.instructions.levels old).selectors (K.selectorHonestAdvice old j)).2[i.val - base.size]?.getD 0)
  rw [H.completeLevel_onRaw, K.completeLevel_onRaw, tail, tape]
  change S.orderCompleteAt j (S.groups j) K.setupTail K.encryption.tape (H.quadData j).z₁ (H.quadData j).z₂ =
    S.orderCompleteAt j ((S.suffixWithGroups groups).groups j) K.setupTail K.encryption.tape
      (K.quadData j).z₁ (K.quadData j).z₂
  rw [S.orderCompleteAt_cast j hTyped]
  exact congrArg₂ (S.orderCompleteAt j ((S.suffixWithGroups groups).groups j) K.setupTail K.encryption.tape)
    (funext left) (funext right)

/-- The root matrix uses only the root group and the shared raw matrix. -/
theorem powerB_congr_across_groups (desc : S.groups ⟨0, S.hk⟩ = groups ⟨0, S.hk⟩)
    (raw : H.encryption.rawB = K.encryption.rawB) : H.encryption.powerB = K.encryption.powerB := by
  let root : Fin C.levels := ⟨0, S.hk⟩
  have hd : S.groups root = (S.suffixWithGroups groups).groups root := desc
  have hg := (H.encodedGroup_eq root).trans ((congrArg (EncodedGroup.ofDescription C.pairing (C.groupIndex I)) hd).trans
    (K.encodedGroup_eq root).symm)
  unfold EncryptionState.powerB
  simp only [dite_eq_left S.hk, raw]
  rw [show (H.encryption.pk.quad ⟨0, S.hk⟩).group = (K.encryption.pk.quad ⟨0, S.hk⟩).group from hg]

end OrderHonestState
end Obfuscation.FE1

end
