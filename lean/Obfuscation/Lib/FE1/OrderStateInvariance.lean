module

public import Obfuscation.Lib.FE1.OrderEncryptionTapeLaw
public import Obfuscation.Lib.FE1.OrderSuffixLaw
import Obfuscation.Lib.FE1.OrderQuadCodec
import Obfuscation.Lib.FE1.OrderRootInput

/-!
Outside Lean: Lean’s `List.exists_of_findSome?_eq_some`, `List.mem_of_find?_eq_some`,
`List.flatMap_congr` and option bind and map equations, and Mathlib’s `ZMod.val_zero`.
Checks which parts of the honest encryption state influence the retained prefix
and the current quadratic instance inputs in lem:order.
-/

public noncomputable section

namespace Obfuscation.FE1.OrderHonestState

open Cslib.Probability Bilinear ExpGarbling

variable {F : def_pairing} {κ : ℕ} {C : Configuration} {I : Instance} {o n : ℕ} {S : SetupPlan C I o}
variable (H K : OrderHonestState S)

private theorem instructions_issue : H.encryption.pk.instructions = S.plan.instructions := by
  exact congrArg (fun pk : PublicKey C I => pk.instructions) H.publicKey_eq

private theorem instructions_eq : H.encryption.pk.instructions = K.encryption.pk.instructions :=
  (H.instructions_issue).trans K.instructions_issue.symm

private theorem groups_eq (t : Fin C.levels) :
    (H.encryption.pk.quad t).group = (K.encryption.pk.quad t).group :=
  (H.encodedGroup_eq t).trans (K.encodedGroup_eq t).symm

private theorem selectorAt_eq (node : ℕ) :
    H.encryption.selectorAt node = K.encryption.selectorAt node := by
  unfold EncryptionState.selectorAt
  rw [H.instructions_eq K]

set_option maxHeartbeats 800000 in
theorem weight_eq_of_selectorWords (node invocation item bit : ℕ) (grid : Bool)
    (readWords : ∀ (old : Fin C.levels) (sel : SelectionInstructions),
      H.encryption.selectorAt node = some (old, sel) →
      sel.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
        sel.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape) :
    H.encryption.weight node invocation item bit grid =
      K.encryption.weight node invocation item bit grid := by
  cases h : H.encryption.selectorAt node with
  | none =>
    have hk : K.encryption.selectorAt node = none := (H.selectorAt_eq K node).symm.trans h
    simp only [EncryptionState.weight, h, hk, bind, Option.bind_none]
  | some value =>
    obtain ⟨old, sel⟩ := value
    have hk : K.encryption.selectorAt node = some (old, sel) := (H.selectorAt_eq K node).symm.trans h
    simp only [EncryptionState.weight, h, hk, bind, Option.bind_some]
    split
    · rename_i hnext
      rw [H.groups_eq K ⟨old.val + 1, hnext⟩, readWords old sel h]
    · rfl

theorem readPointer_eq_of_selectorWords (seeds : H.encryption.seeds = K.encryption.seeds)
    (readWords : ∀ (old : Fin C.levels) (sel : SelectionInstructions),
      sel ∈ (S.plan.instructions.levels old).selectors →
      sel.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
        sel.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape) :
    H.encryption.readPointer = K.encryption.readPointer := by
  have source (node : ℕ) (old : Fin C.levels) (sel : SelectionInstructions)
      (h : H.encryption.selectorAt node = some (old, sel)) :
      sel ∈ (S.plan.instructions.levels old).selectors := by
    unfold EncryptionState.selectorAt at h
    obtain ⟨level, _, eq⟩ := List.exists_of_findSome?_eq_some h
    change (Option.map (fun found : SelectionInstructions => (level, found))
      ((H.encryption.pk.instructions.levels level).selectors.find? (fun p => p.node == node))) =
      some (old, sel) at eq
    have picked := Option.map_eq_some_iff.mp eq
    obtain ⟨n, hn, heq⟩ := picked
    cases heq
    rw [H.instructions_issue] at hn
    exact List.mem_of_find?_eq_some hn
  funext p
  cases p with
  | seed share typ col addr pos => simp only [EncryptionState.readPointer, seeds]
  | gridWeight node invocation item bit =>
    exact H.weight_eq_of_selectorWords K node invocation item bit true
      (fun old sel h => readWords old sel (source node old sel h))
  | matchingWeight node invocation item bit =>
    exact H.weight_eq_of_selectorWords K node invocation item bit false
      (fun old sel h => readWords old sel (source node old sel h))


theorem privateSums_congr (t : Fin C.levels) (seeds : H.encryption.seeds = K.encryption.seeds)
    (pointers : H.encryption.readPointer = K.encryption.readPointer) : H.privateSums t = K.privateSums t := by
  unfold privateSums
  rw [seeds, pointers]

private def selectorEntriesNat (H : OrderHonestState S) (old t : Fin C.levels)
    (node : SelectionInstructions) : List ℕ × List ℕ :=
  let out := H.encryption.selectorEntriesAt old t node
  let m := (H.encryption.pk.quad t).group.order
  (out.1.map (@ZMod.val m), out.2.map (@ZMod.val m))

private def selectorEntriesNat_fromWords (S : SetupPlan C I o) (old t : Fin C.levels)
    (node : SelectionInstructions)
    (pk : QuadEncodedPublicKey C.pairing (C.groupIndex I) (S.plan.firstWidth old) (S.plan.secondWidth old))
    (tape : List Bool) : List ℕ × List ℕ :=
  let receive := EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups t)
  let rows := quadDrawRows pk.group (C.scalarTapeWidth I) (S.plan.instructions.levels old).rowStart tape
  let out := selectorEncodedEntries pk.group receive node
    (node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) tape)
    (fun pair => if h : node.position pair.1 pair.2 < S.plan.secondWidth old then
      quadEncodedBase pk rows ⟨_, h⟩ else (pk.group.zero .two, fun _ => pk.group.zero .one)) rows.r₁
  (out.1.map (@ZMod.val receive.order), out.2.map (@ZMod.val receive.order))

private theorem selectorEntriesNat_eq_words (H : OrderHonestState S) (old t : Fin C.levels)
    (node : SelectionInstructions) :
    selectorEntriesNat H old t node = selectorEntriesNat_fromWords S old t node
      (quadPublicKeyWords (S.quadMaster old H.setupTail).publicKey) H.encryption.tape := by
  have group := H.encodedGroup_eq t
  obtain ⟨tail, ⟨pk, rawB, shares, seeds, tape⟩, eq⟩ := H
  dsimp only at eq
  subst pk
  simp only [selectorEntriesNat, selectorEntriesNat_fromWords, EncryptionState.selectorEntriesAt, EncryptionState.rows]
  rw [show (PublicKey.quad (S.issue tail).publicKey old) =
    quadPublicKeyWords (S.quadMaster old tail).publicKey from quadSplitPublicKey_encode _]
  rw [show (PublicKey.quad (S.issue tail).publicKey t).group =
    EncodedGroup.ofDescription C.pairing (C.groupIndex I) (S.groups t) from group]
  rfl

private theorem quadDrawRows_eq_of_words {G : EncodedGroup F κ} {ellP start : ℕ} {first second : List Bool}
    (h : ∀ i : Fin 6, tapeWord ellP (start + i.val * ellP) first = tapeWord ellP (start + i.val * ellP) second) :
    quadDrawRows G ellP start first = quadDrawRows G ellP start second := by
  have read (r : Fin 3) (j : Fin 2) :
      G.draw (tapeWord ellP (start + (2 * r.val + j.val) * ellP) first) =
      G.draw (tapeWord ellP (start + (2 * r.val + j.val) * ellP) second) := by
    have idx : (finProdFinEquiv (r, j)).val = 2 * r.val + j.val := by
      simp only [finProdFinEquiv_apply_val, Nat.add_comm]
    rw [← idx, h]
  apply (QuadEncTape.mk.injEq ..).mpr
  exact ⟨funext (read 0), funext (read 1), funext (read 2)⟩

private theorem selectorOutput_cast_eq (t old : Fin C.levels) (node : SelectionInstructions)
    (masters : S.quadMaster old H.setupTail = S.quadMaster old K.setupTail)
    (rows : ∀ i : Fin 6,
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels old).rowStart + i.val * C.scalarTapeWidth I)
        H.encryption.tape =
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels old).rowStart + i.val * C.scalarTapeWidth I)
        K.encryption.tape)
    (words : node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape) :
    selectorEntriesNat H old t node = selectorEntriesNat K old t node := by
  rw [selectorEntriesNat_eq_words, selectorEntriesNat_eq_words, masters]
  simp only [selectorEntriesNat_fromWords, words, quadDrawRows_eq_of_words rows]


private def incomingNat (H : OrderHonestState S) (t : Fin C.levels) : List ℕ × List ℕ :=
  let out := H.encryption.incoming t
  let m := (H.encryption.pk.quad t).group.order
  (out.1.map (@ZMod.val m), out.2.map (@ZMod.val m))

private theorem incomingNat_congr (t : Fin C.levels)
    (masters : ∀ old, InstructionList.previousLevel t = some old →
      S.quadMaster old H.setupTail = S.quadMaster old K.setupTail)
    (rows : ∀ old, InstructionList.previousLevel t = some old → ∀ i : Fin 6,
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels old).rowStart + i.val * C.scalarTapeWidth I)
        H.encryption.tape =
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels old).rowStart + i.val * C.scalarTapeWidth I)
        K.encryption.tape)
    (words : ∀ old, InstructionList.previousLevel t = some old →
      ∀ node ∈ (S.plan.instructions.levels old).selectors,
        node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
          node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape) :
    incomingNat H t = incomingNat K t := by
  cases hprev : InstructionList.previousLevel t with
  | none => simp only [incomingNat, EncryptionState.incoming, hprev, Option.elim_none, List.map_nil]
  | some old =>
    simp only [incomingNat, EncryptionState.incoming, hprev, Option.elim_some,
      H.instructions_issue, K.instructions_issue, List.map_flatMap, List.flatMap_map]
    apply Prod.ext
    · apply List.flatMap_congr
      intro node hn
      exact congrArg Prod.fst (H.selectorOutput_cast_eq K t old node
        (masters old hprev) (rows old hprev) (words old hprev node hn))
    · apply List.flatMap_congr
      intro node hn
      exact congrArg Prod.snd (H.selectorOutput_cast_eq K t old node
        (masters old hprev) (rows old hprev) (words old hprev node hn))


private theorem mapped_getD {m : ℕ} (xs : List (ZMod m)) (j : ℕ) :
    (xs[j]?.getD 0).val = (xs.map ZMod.val)[j]?.getD 0 := by
  rw [List.getElem?_map]
  cases xs[j]? <;> simp [ZMod.val_zero]

private def firstListNat (H : OrderHonestState S) (t : Fin C.levels) (i : Fin (S.plan.firstWidth t)) : ℕ :=
  (H.encryption.firstList t (H.encryption.incoming t).1.toArray (Fin.cast (by rw [H.instructions_issue]) i)).val

private def secondListNat (H : OrderHonestState S) (t : Fin C.levels) (i : Fin (S.plan.secondWidth t)) : Option ℕ :=
  (H.encryption.secondList t (H.encryption.incoming t).2.toArray (Fin.cast (by rw [H.instructions_issue]) i)).map ZMod.val

private def firstListNatFrom (S : SetupPlan C I o) (t : Fin C.levels) (i : Fin (S.plan.firstWidth t))
    (m : ℕ) (shares : SharingInputShares (C.extendedWidth I) (C.shares I))
    (pointers : BitPointer → Bool) (incoming : List ℕ) : ℕ :=
  let base := (S.plan.instructions.levels t).first
  let read := fun j => match base[j]? with
    | some product => (if product.value pointers then (1 : ZMod m) else 0).val
    | none => incoming[j - base.size]?.getD 0
  if t.val = 0 then
    let n := max 3 base.size
    let pos := i.val % n
    let block := i.val / n
    if block = 0 then read pos else
      (rootInputPointer (C.shares I) (C.extendedWidth I) block).elim 0 fun (s, j) =>
        if shares s j = 1 then read pos else 0
  else read i.val

private theorem firstListNat_formula (H : OrderHonestState S) (t : Fin C.levels) (i : Fin (S.plan.firstWidth t)) :
    firstListNat H t i = firstListNatFrom S t i (H.encryption.pk.quad t).group.order
      H.encryption.inputShares H.encryption.readPointer (incomingNat H t).1 := by
  unfold firstListNat firstListNatFrom EncryptionState.firstList
  simp only [Fin.val_cast, H.instructions_issue]
  have read (j : ℕ) :
      (match (S.plan.instructions.levels t).first[j]? with
        | some product => if product.value H.encryption.readPointer then
            (1 : (H.encryption.pk.quad t).group.Scalar) else 0
        | none => (H.encryption.incoming t).1.toArray[j - (S.plan.instructions.levels t).first.size]?.getD 0).val =
      match (S.plan.instructions.levels t).first[j]? with
        | some product => (if product.value H.encryption.readPointer then
            (1 : (H.encryption.pk.quad t).group.Scalar) else 0).val
        | none => (incomingNat H t).1[j - (S.plan.instructions.levels t).first.size]?.getD 0 := by
    split <;> rename_i h
    · rfl
    · simp only [incomingNat, List.getElem?_toArray, mapped_getD]
  split
  · split
    · apply read
    · cases h : rootInputPointer (C.shares I) (C.extendedWidth I)
        (i.val / max 3 (S.plan.instructions.levels t).first.size) with
      | none => simp [ZMod.val_zero]
      | some p =>
        obtain ⟨s, j⟩ := p
        simp only [Option.elim_some]
        split
        · apply read
        · exact ZMod.val_zero
  · apply read

private def secondListNatFrom (S : SetupPlan C I o) (t : Fin C.levels) (i : Fin (S.plan.secondWidth t))
    (m : ℕ) (pointers : BitPointer → Bool) (incoming : List ℕ) : Option ℕ :=
  let base := (S.plan.instructions.levels t).second
  match base[i.val]? with
  | some entry => entry.map fun product => (if product.value pointers then (1 : ZMod m) else 0).val
  | none => some (incoming[i.val - base.size]?.getD 0)

private theorem secondListNat_formula (H : OrderHonestState S) (t : Fin C.levels) (i : Fin (S.plan.secondWidth t)) :
    secondListNat H t i = secondListNatFrom S t i (H.encryption.pk.quad t).group.order
      H.encryption.readPointer (incomingNat H t).2 := by
  unfold secondListNat secondListNatFrom EncryptionState.secondList
  simp only [Fin.val_cast, H.instructions_issue]
  split <;> rename_i h
  · simp only [h, Option.map_map, Function.comp_def]
  · simp only [h, incomingNat, Option.map_some, List.getElem?_toArray, mapped_getD]


private theorem quadData_z₂ (H : OrderHonestState S) (t : Fin C.levels) (j : Fin (S.plan.secondWidth t)) :
    (H.quadData t).z₂ j = match secondListNat H t j with
      | some z => z
      | none => H.privateSums t j := by
  unfold quadData secondListNat
  dsimp only
  cases H.encryption.secondList t (H.encryption.incoming t).2.toArray (Fin.cast (by rw [H.instructions_issue]) j) <;> rfl

private theorem quadData_congr_of_lists (H K : OrderHonestState S) (t : Fin C.levels)
    (hincoming : incomingNat H t = incomingNat K t)
    (hshares : H.encryption.inputShares = K.encryption.inputShares)
    (hseed : H.encryption.seeds = K.encryption.seeds)
    (hpointers : H.encryption.readPointer = K.encryption.readPointer) : H.quadData t = K.quadData t := by
  have group := congrArg EncodedGroup.order (H.groups_eq K t)
  have left (i : Fin (S.plan.firstWidth t)) : firstListNat H t i = firstListNat K t i := by
    simp only [firstListNat_formula, hshares, hpointers, hincoming, group]
  have right (j : Fin (S.plan.secondWidth t)) : secondListNat H t j = secondListNat K t j := by
    simp only [secondListNat_formula, hpointers, hincoming, group]
  have leftField : (H.quadData t).z₁ = (K.quadData t).z₁ := by
    funext i
    exact congrArg (fun val : ℕ => (val : C.pairing.Scalar (C.groupIndex I) (S.groups t))) (left i)
  have rightField : (H.quadData t).z₂ = (K.quadData t).z₂ := by
    funext i
    rw [quadData_z₂, quadData_z₂, right, H.privateSums_congr K t hseed hpointers]
  apply (QuadAuxData.mk.injEq ..).mpr
  exact ⟨rfl, leftField, rightField, rfl⟩

theorem quadData_congr (H K : OrderHonestState S) (t : Fin C.levels)
    (masters : ∀ old, InstructionList.previousLevel t = some old →
      S.quadMaster old H.setupTail = S.quadMaster old K.setupTail)
    (rows : ∀ old, InstructionList.previousLevel t = some old → ∀ i : Fin 6,
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels old).rowStart + i.val * C.scalarTapeWidth I)
        H.encryption.tape =
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels old).rowStart + i.val * C.scalarTapeWidth I)
        K.encryption.tape)
    (prevWords : ∀ old, InstructionList.previousLevel t = some old →
      ∀ node ∈ (S.plan.instructions.levels old).selectors,
        node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
          node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape)
    (hshares : H.encryption.inputShares = K.encryption.inputShares)
    (hseed : H.encryption.seeds = K.encryption.seeds)
    (hpointers : H.encryption.readPointer = K.encryption.readPointer) : H.quadData t = K.quadData t :=
  H.quadData_congr_of_lists K t (H.incomingNat_congr K t masters rows prevWords) hshares hseed hpointers




private def evalSecondProduct (value : Option (Option BitProduct)) (fallback m : ℕ)
    (read : BitPointer → Bool) : Option ℕ :=
  match value with
  | some entry => entry.map fun product => (if product.value read then (1 : ZMod m) else 0).val
  | none => some fallback

private theorem evaluateSecondProduct_eq (value : Option (Option BitProduct)) (fallback m : ℕ)
    (left right : BitPointer → Bool)
    (same : ∀ p, value = some (some p) → p.value left = p.value right) :
    evalSecondProduct value fallback m left = evalSecondProduct value fallback m right := by
  cases value with
  | none => rfl
  | some entry =>
    cases entry with
    | none => rfl
    | some product => simp only [evalSecondProduct, Option.map_some, same product rfl]

theorem quadData_congr_of_products (H K : OrderHonestState S) (t : Fin C.levels)
    (masters : ∀ old, InstructionList.previousLevel t = some old →
      S.quadMaster old H.setupTail = S.quadMaster old K.setupTail)
    (rows : ∀ old, InstructionList.previousLevel t = some old → ∀ i : Fin 6,
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels old).rowStart + i.val * C.scalarTapeWidth I)
        H.encryption.tape =
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels old).rowStart + i.val * C.scalarTapeWidth I)
        K.encryption.tape)
    (words : ∀ old, InstructionList.previousLevel t = some old →
      ∀ node ∈ (S.plan.instructions.levels old).selectors,
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape)
    (shares : H.encryption.inputShares = K.encryption.inputShares)
    (sums : H.privateSums t = K.privateSums t)
    (first : ∀ (i : ℕ) (product : BitProduct), (S.plan.instructions.levels t).first[i]? = some product →
      product.value H.encryption.readPointer = product.value K.encryption.readPointer)
    (second : ∀ (i : ℕ) (product : BitProduct), (S.plan.instructions.levels t).second[i]? = some (some product) →
      product.value H.encryption.readPointer = product.value K.encryption.readPointer) :
    H.quadData t = K.quadData t := by
  have group := congrArg EncodedGroup.order (H.groups_eq K t)
  have incoming := H.incomingNat_congr K t masters rows words
  have left (i : Fin (S.plan.firstWidth t)) : firstListNat H t i = firstListNat K t i := by
    simp only [firstListNat_formula, shares, incoming, group]
    unfold firstListNatFrom
    have productAt (j : ℕ) :
        (match (S.plan.instructions.levels t).first[j]? with
          | some product => (if product.value H.encryption.readPointer then
              (1 : ZMod (K.encryption.pk.quad t).group.order) else 0).val
          | none => (incomingNat K t).1[j - (S.plan.instructions.levels t).first.size]?.getD 0) =
        (match (S.plan.instructions.levels t).first[j]? with
          | some product => (if product.value K.encryption.readPointer then
              (1 : ZMod (K.encryption.pk.quad t).group.order) else 0).val
          | none => (incomingNat K t).1[j - (S.plan.instructions.levels t).first.size]?.getD 0) := by
      cases hit : (S.plan.instructions.levels t).first[j]? with
      | none => rfl
      | some product => simp only [first j product hit]
    simp only [productAt]
  have right (i : Fin (S.plan.secondWidth t)) : secondListNat H t i = secondListNat K t i := by
    rw [secondListNat_formula, secondListNat_formula, incoming, group]
    let base := (S.plan.instructions.levels t).second
    exact evaluateSecondProduct_eq base[i.val]? ((incomingNat K t).2[i.val - base.size]?.getD 0)
      (K.encryption.pk.quad t).group.order _ _ (second i.val)
  apply (QuadAuxData.mk.injEq ..).mpr
  refine ⟨rfl, ?_, ?_, rfl⟩
  · funext i
    exact congrArg (fun val : ℕ => (val : C.pairing.Scalar (C.groupIndex I) (S.groups t))) (left i)
  · funext j
    change (H.quadData t).z₂ j = (K.quadData t).z₂ j
    rw [quadData_z₂, quadData_z₂, right, sums]

private def fieldRowsFrom (S : SetupPlan C I o) (t : Fin C.levels)
    (G : EncodedGroup C.pairing (C.groupIndex I)) (tape : List Bool) :
    QuadEncTape (C.pairing.Scalar (C.groupIndex I) (S.groups t)) :=
  let r := quadDrawRows G (C.scalarTapeWidth I) (S.plan.instructions.levels t).rowStart tape
  ⟨fun i => (r.r₀ i).val, fun i => (r.r₁ i).val, fun i => (r.r₂ i).val⟩

private theorem fieldRows_eq_from (H : OrderHonestState S) (t : Fin C.levels) :
    H.fieldRows t = fieldRowsFrom S t (H.encryption.pk.quad t).group H.encryption.tape := by
  simp only [fieldRows, fieldRowsFrom, EncryptionState.rows, H.instructions_issue]

theorem fieldRows_congr (H K : OrderHonestState S) (t : Fin C.levels)
    (rows : ∀ i : Fin 6,
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels t).rowStart + i.val * C.scalarTapeWidth I)
        H.encryption.tape =
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels t).rowStart + i.val * C.scalarTapeWidth I)
        K.encryption.tape) : H.fieldRows t = K.fieldRows t := by
  rw [fieldRows_eq_from, fieldRows_eq_from, H.groups_eq K t]
  simp only [fieldRowsFrom, quadDrawRows_eq_of_words rows]

theorem completeLevel_congr (H K : OrderHonestState S) (t : Fin C.levels)
    (master : S.quadMaster t H.setupTail = S.quadMaster t K.setupTail)
    (rows : H.fieldRows t = K.fieldRows t) (data : H.quadData t = K.quadData t) :
    H.completeLevel t = K.completeLevel t := by
  simp only [completeLevel, master, rows, data]

theorem finishOrderLevel_congr (H K : OrderHonestState S) (t : Fin C.levels)
    (rawB : H.encryption.rawB = K.encryption.rawB)
    (prior : ∀ i : Fin C.levels, i < t → H.completeLevel i = K.completeLevel i) :
    H.finishOrderLevel (n := n) t = K.finishOrderLevel t := by
  classical
  have power : H.encryption.powerB = K.encryption.powerB := by
    rw [H.powerB_eq_sentB, K.powerB_eq_sentB, rawB]
  funext result
  cases result with
  | none => rfl
  | some word =>
    simp only [finishOrderLevel, power]
    apply congrArg (PMF.map _)
    apply S.plan.simulateOrderSuffix_congr
    intro i hi
    by_cases hit : i = t
    · subst i
      simp only [Function.update_self]
    · rw [Function.update_of_ne hit, Function.update_of_ne hit]
      apply prior
      have hne : i.val ≠ t.val := fun h => hit (Fin.ext h)
      change i.val < t.val
      omega


theorem quadPrefix_congr (H K : OrderHonestState S) (t : Fin C.levels)
    (master : ∀ j < t, S.quadMaster j H.setupTail = S.quadMaster j K.setupTail)
    (readRows : ∀ j < t, ∀ i : Fin 6,
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels j).rowStart + i.val * C.scalarTapeWidth I)
        H.encryption.tape =
      tapeWord (C.scalarTapeWidth I) ((S.plan.instructions.levels j).rowStart + i.val * C.scalarTapeWidth I)
        K.encryption.tape)
    (words : ∀ j < t, ∀ node ∈ (S.plan.instructions.levels j).selectors,
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) H.encryption.tape =
      node.selectorDrawWords C.pairing (C.groupIndex I) (C.scalarTapeWidth I) K.encryption.tape)
    (shares : H.encryption.inputShares = K.encryption.inputShares)
    (seeds : H.encryption.seeds = K.encryption.seeds)
    (raw : H.encryption.rawB = K.encryption.rawB)
    (pointers : H.encryption.readPointer = K.encryption.readPointer) :
    H.quadData t = K.quadData t ∧ H.finishOrderLevel (n := n) t = K.finishOrderLevel t := by
  have data (j : Fin C.levels) (hj : j ≤ t) : H.quadData j = K.quadData j := by
    have prior (old : Fin C.levels) (hprev : InstructionList.previousLevel j = some old) : old < t :=
      lt_of_lt_of_le (Nat.lt_of_succ_le (InstructionList.previousLevel_succ hprev).le) hj
    exact H.quadData_congr K j (fun old hprev => master old (prior old hprev))
      (fun old hprev => readRows old (prior old hprev))
      (fun old hprev => words old (prior old hprev)) shares seeds pointers
  refine ⟨data t le_rfl, H.finishOrderLevel_congr K t raw (fun j hj => ?_)⟩
  exact H.completeLevel_congr K j (master j hj) (H.fieldRows_congr K j (readRows j hj)) (data j hj.le)
end Obfuscation.FE1.OrderHonestState

end
