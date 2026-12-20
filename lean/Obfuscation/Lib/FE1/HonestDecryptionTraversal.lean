module

public import Obfuscation.Lib.FE1.SelectorColumnRecovery
import Obfuscation.Lib.FE1.PublicWorkForestWidth

/-!
Outside Lean: Mathlib's `finProdFinEquiv`, `Equiv.apply_symm_apply`, `Finset.mem_filter` and
Lean's `List.finRange_succ_last`, `List.foldlM_map`, and list search and indexing laws.
Checks completion of every level of the native ciphertext in descending order,
starting with the deepest level, which has no private omissions.
-/

@[expose] public noncomputable section

namespace Obfuscation.FE1

private theorem mapM_option_eq {A B : Type} (xs : List A) (read : A → Option B) (f : A → B)
    (h : ∀ a ∈ xs, read a = some (f a)) : xs.mapM read = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, h a (List.mem_cons_self), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

private theorem selectorTriple_mem {g m : ℕ} (p : Fin g × Fin m) :
    p ∈ selectorTripleOrder (List.finRange g) (List.finRange m) := by
  apply List.mem_flatMap.mpr
  exact ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

private theorem selectorPosition_covers (node : SelectionInstructions)
    (size : node.omissions.size = node.triples) {j : ℕ} (hj : j ∈ node.omissions.toList) :
    ∃ pair : node.Omission, node.position pair.1 pair.2 = j := by
  obtain ⟨rank, hRank⟩ := List.mem_iff_get.mp hj
  let p : node.Omission := finProdFinEquiv.symm (rank.cast (by simpa only [Array.length_toList, SelectionInstructions.triples] using size))
  have hp : (finProdFinEquiv p).val = rank.val := by
    simp only [p, Equiv.apply_symm_apply, Fin.val_cast]
  have index : p.1.val * node.matchings + p.2.val = rank.val := by
    simpa only [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm] using hp
  have fit : rank.val < node.omissions.size := by simpa only [Array.length_toList] using rank.isLt
  refine ⟨p, ?_⟩
  simp only [SelectionInstructions.position, index, Array.getElem?_eq_getElem fit, Option.getD_some]
  simpa only [List.get_eq_getElem, Array.getElem_toList] using hRank

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o} (H : OrderHonestState S)

set_option maxHeartbeats 1200000 in
theorem recoverLevel_correct (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hIns : S.plan.InstructionsCorrect)
    (hGroup : ∀ t, 4 * C.matrixSide I < C.pairing.order (C.groupIndex I) (S.groups t) ∧
      C.pairing.order (C.groupIndex I) (S.groups t) < 2 ^ C.orderBits I)
    {old t : Fin C.levels} (hp : InstructionList.previousLevel t = some old) :
    let pk := (S.issue H.setupTail).publicKey
    let G := (pk.quad t).group
    ∃ recovered,
      recoverLevel (pk.quad old).group G (pk.instructions.levels old).selectors
        (fun i => (H.targetColumns t)[i]?.getD (G.zero .target)) = some recovered ∧
      H.RecoveryCorrect old recovered := by
  classical
  let F := C.pairing
  let κ := C.groupIndex I
  let pk := (S.issue H.setupTail).publicKey
  let oldG := (pk.quad old).group
  let G := (pk.quad t).group
  let selectors := (S.plan.instructions.levels old).selectors
  let read (i : ℕ) := (H.targetColumns t)[i]?.getD (G.zero .target)
  let pairs (node : SelectionInstructions) :=
    selectorTripleOrder (List.finRange node.grids) (List.finRange node.matchings)
  let atPair (node : SelectionInstructions) (pair : node.Omission) : ℕ × SelectorEncodedTriple F κ :=
    let addr := node.position pair.1 pair.2
    ⟨addr, if h : addr < S.plan.secondWidth old then
      selectorEncodeOmitted (quadOmittedAt (H.fullCiphertext old) ⟨addr, h⟩)
      else (oldG.zero .two, fun _ => oldG.zero .one)⟩
  let block (node : SelectionInstructions) := (pairs node).map (atPair node)
  let recovered := selectors.flatMap block
  have hread (node : SelectionInstructions) (hn : node ∈ selectors) (pair : node.Omission) :
      (do
        let (_, triple) ← selectorRecoverEncoded oldG G node.matchingCap
          (fun guess bit out => read (node.outputColumn pair guess bit out))
        pure (node.position pair.1 pair.2, triple) : Option (ℕ × SelectorEncodedTriple F κ)) =
      some (atPair node pair) := by
    obtain ⟨good, hGood⟩ := H.recoverSelectorPair shape hPlan hIns hp (hGroup old).1 (hGroup t).1
      (hGroup t).2 node hn pair
    change selectorRecoverEncoded oldG G node.matchingCap
        (fun guess bit out => read (node.outputColumn pair guess bit out)) = _ at hGood
    rw [hGood]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, atPair,
      dite_eq_left (H.selectorPosition_lt old t hPlan hIns node hn pair)]
  have hblock (node : SelectionInstructions) (hn : node ∈ selectors) :
      (pairs node).mapM (fun pair => do
        let (_, triple) ← selectorRecoverEncoded oldG G node.matchingCap
          (fun guess bit out => read (node.outputColumn pair guess bit out))
        pure (node.position pair.1 pair.2, triple)) = some (block node) :=
    mapM_option_eq _ _ _ fun pair _ => hread node hn pair
  refine ⟨recovered, ?_, ?_⟩
  · unfold recoverLevel
    change ((selectors.mapM fun node => (pairs node).mapM _) >>= fun blocks => pure blocks.flatten) = _
    rw [mapM_option_eq selectors _ block hblock]
    rfl
  · intro j hj
    have omitted : S.plan.instructions.isOmitted old j.val = true := (Finset.mem_filter.mp hj).2
    have any := (hIns.2.1 old).2.2.2.2.2.1 j.val
    rw [omitted] at any
    obtain ⟨node, hn, hmem⟩ := List.any_eq_true.mp any.symm
    have size := ((hIns.2.1 old).2.2.2.2.2.2.1 node hn).1
    obtain ⟨pair, eq⟩ := selectorPosition_covers node size (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hmem))
    have inRec : atPair node pair ∈ recovered := List.mem_flatMap.mpr
      ⟨node, hn, List.mem_map.mpr ⟨pair, selectorTriple_mem pair, rfl⟩⟩
    let test := fun prev : ℕ × SelectorEncodedTriple F κ => prev.1 == j.val
    have found : (recovered.find? test).isSome :=
      List.find?_isSome.mpr ⟨atPair node pair, inRec, beq_iff_eq.mpr eq⟩
    change ((recovered.find? test).map Prod.snd) = _
    cases h : recovered.find? test with
    | none => simp [h] at found
    | some entry =>
      have hTest : test entry = true := List.find?_some h
      have posEq : entry.1 = j.val := beq_iff_eq.mp hTest
      obtain ⟨readNode, hNode, hIn⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
      obtain ⟨readPair, _, rfl⟩ := List.mem_map.mp hIn
      have le : readNode.position readPair.1 readPair.2 < S.plan.secondWidth old :=
        H.selectorPosition_lt old t hPlan hIns readNode hNode readPair
      have same : (⟨readNode.position readPair.1 readPair.2, le⟩ : Fin (S.plan.secondWidth old)) = j :=
        Fin.ext posEq
      simp only [Option.map_some, atPair, dite_eq_left le, same]

private theorem empty_at_deepest (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hIns : S.plan.InstructionsCorrect) (t : Fin C.levels) (last : t.val + 1 = C.levels) :
    H.RecoveryCorrect t [] := by
  intro j hj
  have omitted : S.plan.instructions.isOmitted t j.val = true := (Finset.mem_filter.mp hj).2
  have any := (hIns.2.1 t).2.2.2.2.2.1 j.val
  rw [omitted] at any
  obtain ⟨node, hn, _⟩ := List.any_eq_true.mp any.symm
  obtain ⟨src, hSrc, _, _⟩ := planSelector_node hPlan hn
  have := S.plan.descent.selectionNode_level_succ_lt hSrc
  omega

end OrderHonestState

/-- A success invariant indexed by adjacent levels suffices for a decreasing finite pass. -/
private theorem reverse_finRange_fold {A : Type} {k : ℕ} (positive : 0 < k)
    (step : A → Fin k → Option A) (initial : A) (after : Fin k → A)
    (top : step initial ⟨k - 1, Nat.sub_lt positive (by decide)⟩ = some (after ⟨k - 1, Nat.sub_lt positive (by decide)⟩))
    (adjacent : ∀ (a b : Fin k), a.val + 1 = b.val → step (after b) a = some (after a)) :
    (List.finRange k).reverse.foldlM step initial = some (after ⟨0, positive⟩) := by
  induction k generalizing initial with
  | zero => omega
  | succ k ih =>
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse, List.reverse_singleton,
      List.singleton_append, List.foldlM_cons]
    have hlast : (⟨k + 1 - 1, Nat.sub_lt positive (by decide)⟩ : Fin (k + 1)) = Fin.last k := by
      apply Fin.ext
      simp
    rw [hlast] at top
    rw [top]
    simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_map]
    cases k with
    | zero => rfl
    | succ m =>
      let penultimate : Fin (m + 1 + 1) := (Fin.last m).castSucc
      have hprev : penultimate.val + 1 = (Fin.last (m + 1)).val := rfl
      exact ih (Nat.succ_pos _) (fun a i => step a i.castSucc) (after (Fin.last (m + 1)))
        (fun i => after i.castSucc) (adjacent penultimate _ hprev)
        (fun a b eq => adjacent a.castSucc b.castSucc eq)

namespace OrderHonestState

variable {C : Configuration} {I : Instance} {o : ℕ} {S : SetupPlan C I o} (H : OrderHonestState S)

set_option maxHeartbeats 1200000 in
theorem rootOutputs_eq_targetColumns (shape : C.ValidInstance I)
    (hPlan : S.plan = publicPlan C I (C.rows I S.wirings) S.hk)
    (hIns : S.plan.InstructionsCorrect)
    (hGroup : ∀ t, 4 * C.matrixSide I < C.pairing.order (C.groupIndex I) (S.groups t) ∧
      C.pairing.order (C.groupIndex I) (S.groups t) < 2 ^ C.orderBits I) :
    (S.issue H.setupTail).rootOutputs S.plan S.sharing H.issuedCiphertext =
      some (H.targetColumns ⟨0, S.hk⟩) := by
  classical
  let key := S.issue H.setupTail
  let pk := key.publicKey
  let ct := H.issuedCiphertext
  let State := FunctionalKey.Recovered (C := C) (I := I) × Array (FunctionalKey.TargetWord (C := C) (I := I))
  let step (ready : State) (t : Fin C.levels) : Option State := do
    let columns ← key.levelOutputs S.plan S.sharing t (ct.2 t) ready.1
    match InstructionList.previousLevel t with
    | none => pure ([], columns)
    | some previous =>
      let next := (pk.quad t).group
      let recovered ← recoverLevel (pk.quad previous).group next (pk.instructions.levels previous).selectors
        (fun i => columns[i]?.getD (next.zero .target))
      pure (recovered, #[])
  let chosen (old t : Fin C.levels) (hp : InstructionList.previousLevel t = some old) :=
    Classical.choose (H.recoverLevel_correct shape hPlan hIns hGroup hp)
  let after (t : Fin C.levels) : State :=
    if h : ∃ old, InstructionList.previousLevel t = some old then
      (chosen (Classical.choose h) t (Classical.choose_spec h), #[])
    else ([], H.targetColumns t)
  have afterNone (t : Fin C.levels) (h : InstructionList.previousLevel t = none) :
      after t = ([], H.targetColumns t) := by
    have bad : ¬ ∃ old, InstructionList.previousLevel t = some old := by simp [h]
    exact dite_eq_right bad
  have afterSome (t old : Fin C.levels) (h : InstructionList.previousLevel t = some old) :
      after t = (chosen old t h, #[]) := by
    let existsOld : ∃ x, InstructionList.previousLevel t = some x := ⟨old, h⟩
    have same : Classical.choose existsOld = old :=
      Option.some.inj ((Classical.choose_spec existsOld).symm.trans h)
    unfold after
    rw [dite_eq_left existsOld]
    congr
    exact Classical.choose_spec existsOld
  have go (ready : State) (t : Fin C.levels) (correct : H.RecoveryCorrect t ready.1) :
      step ready t = some (after t) := by
    unfold step
    rw [show key.levelOutputs S.plan S.sharing t (ct.2 t) ready.1 = _ from
      H.levelOutputs_eq_targetColumns t ready.1 correct]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hprev : InstructionList.previousLevel t with
    | none => rw [afterNone t hprev]; rfl
    | some old =>
      rw [afterSome t old hprev]
      dsimp only
      rw [show recoverLevel (pk.quad old).group (pk.quad t).group (pk.instructions.levels old).selectors
          (fun i => (H.targetColumns t)[i]?.getD ((pk.quad t).group.zero .target)) = some (chosen old t hprev) from
        (Classical.choose_spec (H.recoverLevel_correct shape hPlan hIns hGroup hprev)).1]
      rfl
  have next (a b : Fin C.levels) (adj : a.val + 1 = b.val) : H.RecoveryCorrect a (after b).1 := by
    have prev : InstructionList.previousLevel b = some a := by
      unfold InstructionList.previousLevel
      rw [dite_eq_left (show 0 < b.val by omega)]
      congr 1
      apply Fin.ext
      change b.val - 1 = a.val
      omega
    rw [afterSome b a prev]
    exact (Classical.choose_spec (H.recoverLevel_correct shape hPlan hIns hGroup prev)).2
  have base : (after ⟨0, S.hk⟩).2 = H.targetColumns ⟨0, S.hk⟩ := by
    rw [afterNone _ (show InstructionList.previousLevel ⟨0, S.hk⟩ = none from rfl)]
  let top : Fin C.levels := ⟨C.levels - 1, Nat.sub_lt S.hk (by decide)⟩
  have fold := reverse_finRange_fold S.hk step ([], #[]) after
    (go ([], #[]) top (H.empty_at_deepest hPlan hIns top (by have positive := S.hk; dsimp [top]; omega)))
    (fun a b adj => go (after b) a (next a b adj))
  change (do let (_, root) ← (List.finRange C.levels).reverse.foldlM step ([], #[])
             pure root : Option _) = _
  rw [fold]
  exact congrArg some base

end OrderHonestState

end Obfuscation.FE1

end
